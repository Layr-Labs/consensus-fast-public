import Consensus.Model.Distributions
import Consensus.Model.Config
import Mathlib.Data.Finmap
import Mathlib.Tactic.FieldSimp

/-!
# Threshold ranking oracle

Port of `specs/TRO.v` (sections `TRO` and `TROProps`).

The threshold ranking oracle (TRO) is the abstract functionality implemented by one round of the
Das protocol. Nodes vote for (validate) values and propose values. The adversary fixes a core set of
proposals, of at least `coreSize` distinct proposers, and a cover set of proposals that contains the
core (and may later shrink, as long as it contains the core and every output). The proposers of the
cover are ranked uniformly at random in `[0, rankLim)`. Each honest node then outputs a list of
`(proposer, value, rank)` triples that includes the core, is included in the cover, only contains
values the node voted for, and carries the actual ranks.

Since the functionality is used for many rounds, `TroState` runs one instance (`TroInst`) per round
(`TroId`).

Differences from the Rocq development:
* `tro_info_t`, `tro_info_valid`, the `tro_infos` field and the `info` argument of `tro_deliver`
  and `tro_deliver_pre` are dropped: the Das protocol instantiates them with `unit` / `True`. The
  lemmas `tro_output_none_info_none` and `tro_info_mono` are therefore not ported.
* `dedup` is `List.dedup`, `NatMap` is `Finmap`, `list_up_to_n` is `List.range`, and `incl` is
  `⊆`.
* Output entries are `ℕ × ConsensusVal × ℕ`, which in Lean associates to the right
  (`ℕ × (ConsensusVal × ℕ)`), whereas the Rocq `nat * consensus_val_t * nat` associates to the
  left. Hence Rocq `fst (fst e)`, `snd (fst e)`, `snd e` and `map fst output` are `e.1`, `e.2.1`,
  `e.2.2` and `output.map fun e => (e.1, e.2.1)`.
* The Rocq lemmas `tro_prob_sem` / `tro_prob_l_sem` are the bundled `ProbSemantics` structures
  `troInstProbSem` / `troInstProbLSem`. The uniform rank distribution is named `TroInst.rankDist`.
* The multi-instance layer `TroState` (one instance per round, with lifted steps and batched
  requests `activateAll` / `voteAll` / `proposeAll`) is new. As in `ConsensusCandidate.Specs.ICG`, an
  honest node only takes part in (votes in, proposes in, or delivers the output of) an instance
  after explicitly activating it; the batched requests drop the requests for instances the node has
  not activated.
* The `Permutation`-based `tro_impl_refine_l_step` and the sections `TROImpl` and `TROApp` are not
  part of this file.
-/

open Semantics

class TroConfig [ConsensusParticipant] where
  coreSize : ℕ
  coreSize_le : coreSize ≤ participants.dedup.length
  rankLim : ℕ
  rankLim_pos : 0 < rankLim

export TroConfig (coreSize coreSize_le rankLim rankLim_pos)

section TRO

variable [ConsensusInputConfig]

/-- The output of a node: a list of `(proposer, value, rank)` triples. -/
abbrev TroOutput := List (ℕ × ConsensusVal × ℕ)

structure TroInst where
  /-- `(nid, v)`: node `nid` considers `v` a valid value. -/
  validVotes : List (ℕ × ConsensusVal)
  /-- `(nid, v)`: node `nid` has proposed `v`. -/
  proposals : List (ℕ × ConsensusVal)
  /-- The core set of proposals, once fixed by the adversary. -/
  core : Option (List (ℕ × ConsensusVal))
  /-- The cover set of proposals, once fixed by the adversary. -/
  cover : Option (List (ℕ × ConsensusVal))
  /-- The ranks of the proposers revealed so far. -/
  ranks : Finmap fun _ : ℕ => ℕ
  /-- The outputs delivered so far, by node. -/
  outputs : Finmap fun _ : ℕ => TroOutput

namespace TroInst

def init : TroInst := ⟨[], [], none, none, ∅, ∅⟩

def addValidVote (nid : ℕ) (v : ConsensusVal) (st : TroInst) : TroInst :=
  { st with validVotes := (nid, v) :: st.validVotes }

def propose (nid : ℕ) (v : ConsensusVal) (st : TroInst) : TroInst :=
  { st with proposals := (nid, v) :: st.proposals }

def setCoreCover (core cover : List (ℕ × ConsensusVal)) (st : TroInst) : TroInst :=
  { st with core := some core, cover := some cover }

/-- For shrinking the cover set. -/
def setCover (cover : List (ℕ × ConsensusVal)) (st : TroInst) : TroInst :=
  { st with cover := some cover }

def setRank (nid r : ℕ) (st : TroInst) : TroInst :=
  { st with ranks := st.ranks.insert nid r }

def deliver (nid : ℕ) (out : TroOutput) (st : TroInst) : TroInst :=
  { st with outputs := st.outputs.insert nid out }

theorem ranks_setRank (st : TroInst) (nid r n : ℕ) :
    (st.setRank nid r).ranks.lookup n = if n = nid then some r else st.ranks.lookup n := by
  simp only [setRank]
  split_ifs with h
  · rw [h, Finmap.lookup_insert]
  · rw [Finmap.lookup_insert_of_ne _ h]

theorem outputs_deliver (st : TroInst) (nid : ℕ) (out : TroOutput) (n : ℕ) :
    (st.deliver nid out).outputs.lookup n = if n = nid then some out else st.outputs.lookup n := by
  simp only [deliver]
  split_ifs with h
  · rw [h, Finmap.lookup_insert]
  · rw [Finmap.lookup_insert_of_ne _ h]

section Pre

variable [ConsensusParticipant] [TroConfig]

def ProposePre (proposer : ℕ) (st : TroInst) : Prop :=
  proposer ∈ participants ∧ proposer ∉ st.proposals.map Prod.fst

instance (proposer : ℕ) (st : TroInst) : Decidable (ProposePre proposer st) :=
  inferInstanceAs (Decidable (_ ∧ _))

def SetCoreCoverPre (core cover : List (ℕ × ConsensusVal)) (st : TroInst) : Prop :=
  st.core = none ∧ cover ⊆ st.proposals ∧ core ⊆ cover ∧
    coreSize ≤ (core.map Prod.fst).dedup.length

def SetRankPre (cover : List (ℕ × ConsensusVal)) (nid r : ℕ) (st : TroInst) : Prop :=
  nid ∈ cover.map Prod.fst ∧ st.ranks.lookup nid = none ∧ r < rankLim

def DeliverPre (nid : ℕ) (out : TroOutput) (core cover : List (ℕ × ConsensusVal))
    (st : TroInst) : Prop :=
  st.outputs.lookup nid = none ∧
    core ⊆ out.map (fun e => (e.1, e.2.1)) ∧
    out.map (fun e => (e.1, e.2.1)) ⊆ cover ∧
    (∀ e ∈ out, (nid, e.2.1) ∈ st.validVotes) ∧
    (∀ e ∈ out, st.ranks.lookup e.1 = some e.2.2)

def ShrinkCoverPre (core oldCover cover : List (ℕ × ConsensusVal)) (st : TroInst) : Prop :=
  core ⊆ cover ∧ cover ⊆ oldCover ∧
    ∀ nid out, st.outputs.lookup nid = some out → out.map (fun e => (e.1, e.2.1)) ⊆ cover

end Pre

section Steps

variable [ConsensusParticipant] [ConsensusParticipantIsByz] [TroConfig]

/-- The operations of honest nodes. -/
inductive OpStep : TroInst → TroInst → Prop
  | addValidVote {nid v st} : nid ∈ participants → nodeIsByz nid = false →
      OpStep st (st.addValidVote nid v)
  | propose {nid v st} : ProposePre nid st → nodeIsByz nid = false →
      OpStep st (st.propose nid v)
  | deliver {nid core cover out st} : nid ∈ participants → nodeIsByz nid = false →
      st.core = some core → st.cover = some cover → DeliverPre nid out core cover st →
      OpStep st (st.deliver nid out)

/-- The deterministic local (adversary-controlled) steps. -/
inductive LDetStep : TroInst → TroInst → Prop
  | setCoreCover {core cover st} : SetCoreCoverPre core cover st →
      LDetStep st (st.setCoreCover core cover)
  | shrinkCover {core oldCover cover st} : st.core = some core → st.cover = some oldCover →
      ShrinkCoverPre core oldCover cover st → LDetStep st (st.setCover cover)
  | byzPropose {nid v st} : ProposePre nid st → nodeIsByz nid = true →
      LDetStep st (st.propose nid v)

/-- The revelation of a rank. -/
inductive LRankStep : TroInst → TroInst → Prop
  | reveal {cover nid r st} : st.cover = some cover → SetRankPre cover nid r st →
      LRankStep st (st.setRank nid r)

def LStep (st st' : TroInst) : Prop := LDetStep st st' ∨ LRankStep st st'

def Step (st st' : TroInst) : Prop := OpStep st st' ∨ LStep st st'

end Steps

end TroInst

section Sem

variable [ConsensusParticipant] [ConsensusParticipantIsByz] [TroConfig]

def troInstSem : Semantics TroInst := ⟨TroInst.init, TroInst.Step⟩

theorem TroInst.step_cases {st st' : TroInst} (h : troInstSem.step st st') :
    OpStep st st' ∨ LDetStep st st' ∨ LRankStep st st' := h

namespace TroInst

/-- Case analysis on the steps of an instance, with one case per step constructor. -/
@[elab_as_elim]
theorem step_cases' {st : TroInst} {motive : (st' : TroInst) → troInstSem.step st st' → Prop}
    {st' : TroInst} (h : troInstSem.step st st')
    (addValidVote : ∀ nid v (h1 : nid ∈ participants) (h2 : nodeIsByz nid = false),
      motive (st.addValidVote nid v) (Or.inl (.addValidVote h1 h2)))
    (propose : ∀ nid v (h1 : ProposePre nid st) (h2 : nodeIsByz nid = false),
      motive (st.propose nid v) (Or.inl (.propose h1 h2)))
    (deliver : ∀ nid core cover out (h1 : nid ∈ participants) (h2 : nodeIsByz nid = false)
      (h3 : st.core = some core) (h4 : st.cover = some cover)
      (h5 : DeliverPre nid out core cover st),
      motive (st.deliver nid out) (Or.inl (.deliver h1 h2 h3 h4 h5)))
    (setCoreCover : ∀ core cover (h1 : SetCoreCoverPre core cover st),
      motive (st.setCoreCover core cover) (Or.inr (Or.inl (.setCoreCover h1))))
    (shrinkCover : ∀ core oldCover cover (h1 : st.core = some core)
      (h2 : st.cover = some oldCover) (h3 : ShrinkCoverPre core oldCover cover st),
      motive (st.setCover cover) (Or.inr (Or.inl (.shrinkCover h1 h2 h3))))
    (byzPropose : ∀ nid v (h1 : ProposePre nid st) (h2 : nodeIsByz nid = true),
      motive (st.propose nid v) (Or.inr (Or.inl (.byzPropose h1 h2))))
    (reveal : ∀ cover nid r (h1 : st.cover = some cover) (h2 : SetRankPre cover nid r st),
      motive (st.setRank nid r) (Or.inr (Or.inr (.reveal h1 h2)))) :
    motive st' h := by
  change OpStep st st' ∨ LDetStep st st' ∨ LRankStep st st' at h
  rcases h with h | h | h
  · cases h with
    | addValidVote h1 h2 => exact addValidVote _ _ h1 h2
    | propose h1 h2 => exact propose _ _ h1 h2
    | deliver h1 h2 h3 h4 h5 => exact deliver _ _ _ _ h1 h2 h3 h4 h5
  · cases h with
    | setCoreCover h1 => exact setCoreCover _ _ h1
    | shrinkCover h1 h2 h3 => exact shrinkCover _ _ _ h1 h2 h3
    | byzPropose h1 h2 => exact byzPropose _ _ h1 h2
  · cases h with
    | reveal h1 h2 => exact reveal _ _ _ h1 h2

/-- Revealing the rank of `nid` samples it uniformly in `[0, rankLim)`. -/
def rankDist (nid : ℕ) (st : TroInst) : Dist TroInst :=
  (List.range rankLim).map fun n => (st.setRank nid n, (1 : ℚ) / rankLim)

/-- The probabilistic local (adversary-controlled) steps: the deterministic ones (with probability
`1`), and the random revelation of ranks. -/
inductive ProbLStep : TroInst → Dist TroInst → Prop
  | det {st st'} : LDetStep st st' → ProbLStep st [(st', 1)]
  | rank {cover nid st} : st.cover = some cover → nid ∈ cover.map Prod.fst →
      st.ranks.lookup nid = none → ProbLStep st (rankDist nid st)

/-- All probabilistic steps: the local ones, and the operations (with probability `1`). -/
inductive ProbStep : TroInst → Dist TroInst → Prop
  | internal {st d} : ProbLStep st d → ProbStep st d
  | op {st st'} : OpStep st st' → ProbStep st [(st', 1)]

end TroInst

open TroInst

omit [ConsensusParticipantIsByz] in
theorem tro_rank_dist_valid (nid : ℕ) (st : TroInst) : DistProbValid (rankDist nid st) := by
  have hpos : (0 : ℚ) < rankLim := by exact_mod_cast rankLim_pos
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
    exact div_nonneg zero_le_one hpos.le
  · simp only [rankDist, List.map_map, Function.comp_def, List.map_const', List.length_range,
      List.sum_replicate, nsmul_eq_mul]
    field_simp

theorem tro_rank_dist_reachable {cover : List (ℕ × ConsensusVal)} {nid : ℕ} {st : TroInst}
    (h1 : st.cover = some cover) (h2 : nid ∈ cover.map Prod.fst)
    (h3 : st.ranks.lookup nid = none) :
    ∀ x ∈ rankDist nid st, troInstSem.step st x.1 := by
  intro x hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
  exact Or.inr (Or.inr (LRankStep.reveal h1 ⟨h2, h3, List.mem_range.1 hr⟩))

theorem tro_prob_l_sem_valid {st : TroInst} {d : Dist TroInst} (h : ProbLStep st d) :
    DistProbValid d := by
  cases h with
  | det => exact dist_prob_valid_single _
  | rank => exact tro_rank_dist_valid _ _

theorem tro_prob_sem_valid {st : TroInst} {d : Dist TroInst} (h : ProbStep st d) :
    DistProbValid d := by
  cases h with
  | internal h => exact tro_prob_l_sem_valid h
  | op => exact dist_prob_valid_single _

/-- Every state in the distribution of a local probabilistic step is one step away. -/
theorem tro_prob_l_sem_step {st : TroInst} {d : Dist TroInst} (h : ProbLStep st d) :
    ∀ e ∈ d, troInstSem.step st e.1 := by
  cases h with
  | det h =>
    simp only [List.mem_singleton, forall_eq]
    exact Or.inr (Or.inl h)
  | rank h1 h2 h3 => exact tro_rank_dist_reachable h1 h2 h3

/-- Every state in the distribution of a probabilistic step is one step away. -/
theorem tro_prob_sem_step {st : TroInst} {d : Dist TroInst} (h : ProbStep st d) :
    ∀ e ∈ d, troInstSem.step st e.1 := by
  cases h with
  | internal h => exact tro_prob_l_sem_step h
  | op h =>
    simp only [List.mem_singleton, forall_eq]
    exact Or.inl h

theorem tro_prob_l_sem_reachable {st : TroInst} {d : Dist TroInst} (h : ProbLStep st d) :
    ∀ e ∈ d, troInstSem.Reachable st e.1 :=
  fun e he => .single (tro_prob_l_sem_step h e he)

theorem tro_prob_sem_reachable {st : TroInst} {d : Dist TroInst} (h : ProbStep st d) :
    ∀ e ∈ d, troInstSem.Reachable st e.1 :=
  fun e he => .single (tro_prob_sem_step h e he)

def troInstProbSem : ProbSemantics troInstSem where
  transition := ProbStep
  transition_valid _ _ h := tro_prob_sem_valid h
  transition_reachable _ _ h := tro_prob_sem_reachable h

def troInstProbLSem : ProbSemantics troInstSem where
  transition := ProbLStep
  transition_valid _ _ h := tro_prob_l_sem_valid h
  transition_reachable _ _ h := tro_prob_l_sem_reachable h

end Sem

/-! ### Multiple instances -/

/-- A TRO instance is identified by its round. -/
abbrev TroId := ℕ

structure TroState where
  /-- `(nid, r)`: honest node `nid` has activated (decided to participate in) the instance of round
  `r`. -/
  activations : List (ℕ × TroId)
  /-- The instances started so far, by round. -/
  insts : Finmap fun _ : TroId => TroInst

namespace TroState

def init : TroState := ⟨[], ∅⟩

/-- Node `nid` activates the instance of round `r`: it will participate in it. -/
def activate (nid : ℕ) (r : TroId) (st : TroState) : TroState :=
  { st with activations := (nid, r) :: st.activations }

/-- The instance of round `r` (the initial instance if it has not been started). -/
def inst (st : TroState) (r : TroId) : TroInst := (st.insts.lookup r).getD TroInst.init

def update (st : TroState) (r : TroId) (i : TroInst) : TroState :=
  { st with insts := st.insts.insert r i }

theorem inst_update_ne (st : TroState) (r r' : TroId) (i : TroInst) (h : r' ≠ r) :
    (st.update r i).inst r' = st.inst r' := by
  simp only [inst, update, Finmap.lookup_insert_of_ne _ h]

theorem inst_update_eq (st : TroState) (r : TroId) (i : TroInst) : (st.update r i).inst r = i := by
  simp only [inst, update, Finmap.lookup_insert, Option.getD_some]

theorem inst_init (r : TroId) : TroState.init.inst r = TroInst.init := rfl

@[simp] theorem inst_activate (st : TroState) (nid : ℕ) (r r' : TroId) :
    (st.activate nid r).inst r' = st.inst r' := rfl

@[simp] theorem activations_update (st : TroState) (r : TroId) (i : TroInst) :
    (st.update r i).activations = st.activations := rfl

/-! Batched requests of node `nid`, as issued by an implementation. Requests whose precondition does
not hold are dropped. -/

/-- Node `nid` activates the instances of the rounds `rs`. -/
def activateAll (nid : ℕ) (rs : List TroId) (st : TroState) : TroState :=
  rs.foldl (fun st r => st.activate nid r) st

theorem inst_activateAll (st : TroState) (nid : ℕ) (rs : List TroId) (r : TroId) :
    (st.activateAll nid rs).inst r = st.inst r := by
  induction rs generalizing st with
  | nil => rfl
  | cons r' rs ih => exact ih _

theorem mem_activateAll (st : TroState) (nid : ℕ) (rs : List TroId) (n : ℕ) (r : TroId) :
    (n, r) ∈ (st.activateAll nid rs).activations ↔
      (n = nid ∧ r ∈ rs) ∨ (n, r) ∈ st.activations := by
  induction rs generalizing st with
  | nil => simp [activateAll]
  | cons r' rs ih =>
    simp only [activateAll, List.foldl_cons] at ih ⊢
    rw [ih]
    simp only [activate, List.mem_cons, Prod.mk.injEq]
    tauto

/-- Node `nid` votes, for each `(r, v)` in `reqs`, for `v` in round `r`, if it has activated the
instance of round `r`. -/
def voteAll (nid : ℕ) (reqs : List (TroId × ConsensusVal)) (st : TroState) : TroState :=
  reqs.foldl (fun st q =>
    if (nid, q.1) ∈ st.activations then st.update q.1 ((st.inst q.1).addValidVote nid q.2)
    else st) st

/-- Node `nid` proposes, for each `(r, v)` in `reqs`, the value `v` in round `r`, if it has
activated the instance of round `r` and may still propose in it. -/
def proposeAll [ConsensusParticipant] [TroConfig] (nid : ℕ) (reqs : List (TroId × ConsensusVal))
    (st : TroState) : TroState :=
  reqs.foldl (fun st q =>
    if (nid, q.1) ∈ st.activations ∧ TroInst.ProposePre nid (st.inst q.1) then
      st.update q.1 ((st.inst q.1).propose nid q.2)
    else st) st

section Steps

variable [ConsensusParticipant] [ConsensusParticipantIsByz] [TroConfig]

/-- The steps of TRO with multiple instances: the steps of each instance, where an honest node only
takes part in (votes in, proposes in, or delivers the output of) an instance after activating it.
The adversary-controlled steps (`TroInst.LStep`) are not restricted. -/
inductive Step : TroState → TroState → Prop
  | activate {nid r st} : nid ∈ participants → nodeIsByz nid = false →
      Step st (st.activate nid r)
  | addValidVote {nid r v st} : nid ∈ participants → nodeIsByz nid = false →
      (nid, r) ∈ st.activations → Step st (st.update r ((st.inst r).addValidVote nid v))
  | propose {nid r v st} : TroInst.ProposePre nid (st.inst r) → nodeIsByz nid = false →
      (nid, r) ∈ st.activations → Step st (st.update r ((st.inst r).propose nid v))
  | deliver {nid r core cover out st} : nid ∈ participants → nodeIsByz nid = false →
      (nid, r) ∈ st.activations → (st.inst r).core = some core → (st.inst r).cover = some cover →
      TroInst.DeliverPre nid out core cover (st.inst r) →
      Step st (st.update r ((st.inst r).deliver nid out))
  | adversary {st r i'} : TroInst.LStep (st.inst r) i' → Step st (st.update r i')

/-- The probabilistic steps: all steps (with probability `1`), and the probabilistic local steps of
the instances. -/
inductive ProbStep : TroState → Dist TroState → Prop
  | det {st st'} : Step st st' → ProbStep st [(st', 1)]
  | inst {st r d} : TroInst.ProbLStep (st.inst r) d →
      ProbStep st (d.map fun e => (st.update r e.1, e.2))

/-- A local probabilistic step of the instance of some round. -/
inductive ProbLStep : TroState → Dist TroState → Prop
  | inst {st r d} : TroInst.ProbLStep (st.inst r) d →
      ProbLStep st (d.map fun e => (st.update r e.1, e.2))

end Steps

end TroState

section StateSem

variable [ConsensusParticipant] [ConsensusParticipantIsByz] [TroConfig]

def troSem : Semantics TroState := ⟨TroState.init, TroState.Step⟩

/-- Every state in the distribution of a local probabilistic step of an instance is one local step
away. -/
theorem tro_prob_l_sem_lstep {st : TroInst} {d : Dist TroInst} (h : TroInst.ProbLStep st d) :
    ∀ e ∈ d, TroInst.LStep st e.1 := by
  cases h with
  | det h =>
    simp only [List.mem_singleton, forall_eq]
    exact Or.inl h
  | rank h1 h2 h3 =>
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    exact Or.inr (TroInst.LRankStep.reveal h1 ⟨h2, h3, List.mem_range.1 hr⟩)

theorem tro_state_step_lift {st : TroState} {r : TroId} {d : Dist TroInst}
    (h : ∀ e ∈ d, TroInst.LStep (st.inst r) e.1) :
    ∀ e ∈ d.map (fun e => (st.update r e.1, e.2)), troSem.Reachable st e.1 := by
  intro e he
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
  exact .single (TroState.Step.adversary (h e0 he0))

def troProbSem : ProbSemantics troSem where
  transition := TroState.ProbStep
  transition_valid _ _ h := by
    cases h with
    | det h => exact (single_transition_valid (sem := troSem) h).1
    | inst h => exact dist_prob_valid_map_fst _ (tro_prob_l_sem_valid h)
  transition_reachable _ _ h := by
    cases h with
    | det h => exact (single_transition_valid (sem := troSem) h).2
    | inst h => exact tro_state_step_lift (tro_prob_l_sem_lstep h)

def troProbLSem : ProbSemantics troSem where
  transition := TroState.ProbLStep
  transition_valid _ _ h := by
    cases h with
    | inst h => exact dist_prob_valid_map_fst _ (tro_prob_l_sem_valid h)
  transition_reachable _ _ h := by
    cases h with
    | inst h => exact tro_state_step_lift (tro_prob_l_sem_lstep h)

/-- A step of the instance of round `r0` leaves the other instances unchanged. -/
private theorem tro_state_update_reachable {st : TroState} {r0 : TroId} {i' : TroInst}
    (h : troInstSem.step (st.inst r0) i') (r : TroId) :
    troInstSem.Reachable (st.inst r) ((st.update r0 i').inst r) := by
  by_cases hr : r = r0
  · subst hr
    rw [TroState.inst_update_eq]
    exact .single h
  · rw [TroState.inst_update_ne _ _ _ _ hr]

theorem tro_state_step_inst {st st' : TroState} (hstep : troSem.step st st') (r : TroId) :
    troInstSem.Reachable (st.inst r) (st'.inst r) := by
  cases hstep with
  | activate => exact .refl
  | addValidVote h1 h2 => exact tro_state_update_reachable (Or.inl (.addValidVote h1 h2)) r
  | propose h1 h2 => exact tro_state_update_reachable (Or.inl (.propose h1 h2)) r
  | deliver h1 h2 _ h4 h5 h6 =>
    exact tro_state_update_reachable (Or.inl (.deliver h1 h2 h4 h5 h6)) r
  | adversary h => exact tro_state_update_reachable (Or.inr h) r

theorem tro_state_reachable_inst {st st' : TroState} (hreach : troSem.Reachable st st')
    (r : TroId) : troInstSem.Reachable (st.inst r) (st'.inst r) := by
  induction hreach with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.trans (tro_state_step_inst hstep r)

theorem tro_state_valid_inst {st : TroState} (hval : troSem.ValidState st) (r : TroId) :
    troInstSem.ValidState (st.inst r) := by
  induction hval with
  | init => exact .init
  | step _ hstep ih => exact valid_reach_valid ih (tro_state_step_inst hstep r)

end StateSem

/-! ### Properties of TRO -/

section TROProps

variable [ConsensusParticipant] [ConsensusParticipantIsByz] [TroConfig]

open TroInst

theorem tro_vote_valid {st : TroInst} (hval : troInstSem.ValidState st) :
    ∀ nid d, (nid, d) ∈ st.validVotes → nid ∈ participants := by
  induction hval with
  | init => simp [troInstSem, TroInst.init]
  | step _ hstep ih =>
    cases hstep using step_cases' with
    | addValidVote nid v h1 _ =>
      intro n d hd
      rcases List.mem_cons.1 hd with h | hd
      · cases h
        exact h1
      · exact ih n d hd
    | _ => exact ih

theorem tro_vote_mono {st st' : TroInst} (hreach : troInstSem.Reachable st st') :
    st.validVotes ⊆ st'.validVotes := by
  induction hreach with
  | refl => exact List.Subset.refl _
  | tail _ hstep ih =>
    refine List.Subset.trans ih ?_
    cases hstep using step_cases' with
    | addValidVote => exact List.subset_cons_self _ _
    | _ => exact List.Subset.refl _

theorem tro_propose_valid {st : TroInst} (hval : troInstSem.ValidState st) :
    ∀ nid d, (nid, d) ∈ st.proposals → nid ∈ participants := by
  induction hval with
  | init => simp [troInstSem, TroInst.init]
  | step _ hstep ih =>
    cases hstep using step_cases' with
    | propose nid v h1 _ | byzPropose nid v h1 _ =>
      intro n d hd
      rcases List.mem_cons.1 hd with h | hd
      · cases h
        exact h1.1
      · exact ih n d hd
    | _ => exact ih

theorem tro_propose_mono {st st' : TroInst} (hreach : troInstSem.Reachable st st') :
    st.proposals ⊆ st'.proposals := by
  induction hreach with
  | refl => exact List.Subset.refl _
  | tail _ hstep ih =>
    refine List.Subset.trans ih ?_
    cases hstep using step_cases' with
    | propose | byzPropose => exact List.subset_cons_self _ _
    | _ => exact List.Subset.refl _

theorem tro_propose_uniq {st : TroInst} (hval : troInstSem.ValidState st) :
    ∀ nid d d', (nid, d) ∈ st.proposals → (nid, d') ∈ st.proposals → d = d' := by
  induction hval with
  | init => simp [troInstSem, TroInst.init]
  | step _ hstep ih =>
    cases hstep using step_cases' with
    | propose nid v h1 _ | byzPropose nid v h1 _ =>
      intro n d d' hd hd'
      simp only [TroInst.propose, List.mem_cons, Prod.mk.injEq] at hd hd'
      rcases hd with ⟨rfl, rfl⟩ | hd <;> rcases hd' with ⟨h, rfl⟩ | hd'
      · rfl
      · exact absurd (List.mem_map_of_mem (f := Prod.fst) hd') h1.2
      · subst h
        exact absurd (List.mem_map_of_mem (f := Prod.fst) hd) h1.2
      · exact ih n d d' hd hd'
    | _ => exact ih

theorem tro_core_none_cover_none {st : TroInst} (hval : troInstSem.ValidState st) :
    st.core = none ↔ st.cover = none := by
  induction hval with
  | init => simp [troInstSem, TroInst.init]
  | step _ hstep ih =>
    cases hstep using step_cases' with
    | setCoreCover => simp [TroInst.setCoreCover]
    | shrinkCover _ _ _ h1 => simp [TroInst.setCover, h1]
    | _ => exact ih

theorem tro_proposal_incl_cover {st : TroInst} (hval : troInstSem.ValidState st) :
    ∀ cover, st.cover = some cover → cover ⊆ st.proposals := by
  induction hval with
  | init => simp [troInstSem, TroInst.init]
  | step _ hstep ih =>
    cases hstep using step_cases' with
    | propose | byzPropose =>
      intro cover h
      exact List.Subset.trans (ih cover h) (List.subset_cons_self _ _)
    | setCoreCover core cover h =>
      intro c hc
      simp only [TroInst.setCoreCover, Option.some.injEq] at hc
      subst hc
      exact h.2.1
    | shrinkCover core oldCover cover _ h2 h3 =>
      intro c hc
      simp only [TroInst.setCover, Option.some.injEq] at hc
      subst hc
      exact List.Subset.trans h3.2.1 (ih _ h2)
    | _ => exact ih

theorem tro_cover_incl_core {st : TroInst} (hval : troInstSem.ValidState st) :
    ∀ core cover, st.core = some core → st.cover = some cover → core ⊆ cover := by
  induction hval with
  | init => simp [troInstSem, TroInst.init]
  | step _ hstep ih =>
    cases hstep using step_cases' with
    | setCoreCover core cover h =>
      intro c c' hc hc'
      simp only [TroInst.setCoreCover, Option.some.injEq] at hc hc'
      subst hc hc'
      exact h.2.2.1
    | shrinkCover core oldCover cover h1 _ h3 =>
      intro c c' hc hc'
      simp only [TroInst.setCover, h1, Option.some.injEq] at hc hc'
      subst hc hc'
      exact h3.1
    | _ => exact ih

theorem tro_proposal_incl_core {st : TroInst} (hval : troInstSem.ValidState st) :
    ∀ core, st.core = some core → core ⊆ st.proposals := by
  intro core hcore
  cases hc : st.cover with
  | none =>
    rw [(tro_core_none_cover_none hval).2 hc] at hcore
    cases hcore
  | some cover =>
    exact List.Subset.trans (tro_cover_incl_core hval core cover hcore hc)
      (tro_proposal_incl_cover hval cover hc)

theorem tro_core_size_ge {st : TroInst} (hval : troInstSem.ValidState st) :
    ∀ core, st.core = some core → coreSize ≤ (core.map Prod.fst).dedup.length := by
  induction hval with
  | init => simp [troInstSem, TroInst.init]
  | step _ hstep ih =>
    cases hstep using step_cases' with
    | setCoreCover core cover h =>
      intro c hc
      simp only [TroInst.setCoreCover, Option.some.injEq] at hc
      subst hc
      exact h.2.2.2
    | _ => exact ih

theorem tro_output_member {st : TroInst} (hval : troInstSem.ValidState st) :
    ∀ nid, st.outputs.lookup nid ≠ none → nid ∈ participants := by
  induction hval with
  | init => simp [troInstSem, TroInst.init]
  | step _ hstep ih =>
    cases hstep using step_cases' with
    | deliver nid _ _ _ h1 =>
      intro n hn
      rw [outputs_deliver] at hn
      split_ifs at hn with h
      · exact h ▸ h1
      · exact ih n hn
    | _ => exact ih

theorem tro_output_has_core_cover {st : TroInst} (hval : troInstSem.ValidState st) :
    ∀ nid, st.outputs.lookup nid ≠ none → st.core ≠ none ∧ st.cover ≠ none := by
  induction hval with
  | init => simp [troInstSem, TroInst.init]
  | step _ hstep ih =>
    cases hstep using step_cases' with
    | deliver nid _ _ _ _ _ h3 h4 =>
      intro n hn
      rw [outputs_deliver] at hn
      split_ifs at hn with h
      · simp [TroInst.deliver, h3, h4]
      · exact ih n hn
    | setCoreCover => intro _ _; simp [TroInst.setCoreCover]
    | shrinkCover =>
      intro n hn
      exact ⟨(ih n hn).1, by simp [TroInst.setCover]⟩
    | _ => exact ih

theorem tro_cover_incl_output {st : TroInst} (hval : troInstSem.ValidState st) :
    ∀ cover nid output, st.cover = some cover → st.outputs.lookup nid = some output →
      output.map (fun e => (e.1, e.2.1)) ⊆ cover := by
  induction hval with
  | init => simp [troInstSem, TroInst.init]
  | step hval hstep ih =>
    cases hstep using step_cases' with
    | deliver nid core cover out _ _ _ h4 h5 =>
      intro c n o hc ho
      have hc' : cover = c := by simpa [TroInst.deliver, h4] using hc
      subst hc'
      rw [outputs_deliver] at ho
      split_ifs at ho with h
      · cases ho
        exact h5.2.2.1
      · exact ih _ n o h4 ho
    | setCoreCover core cover h =>
      intro c n o _ ho
      simp only [TroInst.setCoreCover] at ho
      exact absurd h.1 (tro_output_has_core_cover hval n (by simp [ho])).1
    | shrinkCover core oldCover cover _ _ h3 =>
      intro c n o hc ho
      have : cover = c := by simpa [TroInst.setCover] using hc
      subst this
      exact h3.2.2 n o ho
    | _ => exact ih

theorem tro_output_incl_core {st : TroInst} (hval : troInstSem.ValidState st) :
    ∀ core nid output, st.core = some core → st.outputs.lookup nid = some output →
      core ⊆ output.map (fun e => (e.1, e.2.1)) := by
  induction hval with
  | init => simp [troInstSem, TroInst.init]
  | step hval hstep ih =>
    cases hstep using step_cases' with
    | deliver nid core cover out _ _ h3 _ h5 =>
      intro c n o hc ho
      have hc' : core = c := by simpa [TroInst.deliver, h3] using hc
      subst hc'
      rw [outputs_deliver] at ho
      split_ifs at ho with h
      · cases ho
        exact h5.2.1
      · exact ih _ n o h3 ho
    | setCoreCover core cover h =>
      intro c n o _ ho
      simp only [TroInst.setCoreCover] at ho
      exact absurd h.1 (tro_output_has_core_cover hval n (by simp [ho])).1
    | _ => exact ih

theorem tro_output_voted {st : TroInst} (hval : troInstSem.ValidState st) :
    ∀ nid output, st.outputs.lookup nid = some output →
      ∀ e ∈ output, (nid, e.2.1) ∈ st.validVotes := by
  induction hval with
  | init => simp [troInstSem, TroInst.init]
  | step _ hstep ih =>
    cases hstep using step_cases' with
    | addValidVote =>
      intro n o ho e he
      exact List.mem_cons_of_mem _ (ih n o ho e he)
    | deliver nid _ _ _ _ _ _ _ h5 =>
      intro n o ho
      rw [outputs_deliver] at ho
      split_ifs at ho with h
      · subst h
        cases ho
        exact h5.2.2.2.1
      · exact ih n o ho
    | _ => exact ih

theorem tro_rank_has_core_cover {st : TroInst} (hval : troInstSem.ValidState st) :
    ∀ nid, st.ranks.lookup nid ≠ none → st.core ≠ none ∧ st.cover ≠ none := by
  induction hval with
  | init => simp [troInstSem, TroInst.init]
  | step hval hstep ih =>
    cases hstep using step_cases' with
    | setCoreCover => intro _ _; simp [TroInst.setCoreCover]
    | shrinkCover =>
      intro n hn
      exact ⟨(ih n hn).1, by simp [TroInst.setCover]⟩
    | reveal cover nid r h1 =>
      intro n hn
      rw [ranks_setRank] at hn
      split_ifs at hn with h
      · exact ⟨(tro_core_none_cover_none hval).not.2 (by simp [h1]),
          by simp [TroInst.setRank, h1]⟩
      · exact ih n hn
    | _ => exact ih

theorem tro_core_mono {st st' : TroInst} (hreach : troInstSem.Reachable st st') :
    ∀ core, st.core = some core → st'.core = some core := by
  induction hreach with
  | refl => exact fun _ h => h
  | tail _ hstep ih =>
    intro core hc
    have := ih core hc
    cases hstep using step_cases' with
    | setCoreCover _ _ h =>
      rw [h.1] at this
      cases this
    | _ => exact this

theorem tro_cover_mono {st st' : TroInst} (hval : troInstSem.ValidState st)
    (hreach : troInstSem.Reachable st st') :
    ∀ cover cover', st.cover = some cover → st'.cover = some cover' → cover' ⊆ cover := by
  induction hreach with
  | refl =>
    intro c c' h h'
    rw [h] at h'
    cases h'
    exact List.Subset.refl _
  | @tail s1 s2 hreach hstep ih =>
    intro c c' hc hc'
    have hval1 := valid_reach_valid hval hreach
    obtain ⟨core, hcore⟩ : ∃ core, st.core = some core :=
      Option.ne_none_iff_exists'.1 fun h => by
        rw [(tro_core_none_cover_none hval).1 h] at hc
        cases hc
    have hcore1 := tro_core_mono hreach core hcore
    obtain ⟨c1, hc1⟩ : ∃ c1, s1.cover = some c1 :=
      Option.ne_none_iff_exists'.1 fun h => by
        rw [(tro_core_none_cover_none hval1).2 h] at hcore1
        cases hcore1
    have ih1 := ih c c1 hc hc1
    revert hc'
    cases hstep using step_cases' with
    | setCoreCover _ _ h =>
      rw [h.1] at hcore1
      cases hcore1
    | shrinkCover _ oldCover cover _ h2 h3 =>
      intro hc'
      have : cover = c' := by simpa [TroInst.setCover] using hc'
      subst this
      rw [h2] at hc1
      cases hc1
      exact List.Subset.trans h3.2.1 ih1
    | _ =>
      intro hc'
      have hc'' : s1.cover = some c' := hc'
      rw [hc1] at hc''
      cases hc''
      exact ih1

theorem tro_output_mono {st st' : TroInst} (hreach : troInstSem.Reachable st st') :
    ∀ nid output, st.outputs.lookup nid = some output →
      st'.outputs.lookup nid = some output := by
  induction hreach with
  | refl => exact fun _ _ h => h
  | tail _ hstep ih =>
    intro n o ho
    have := ih n o ho
    cases hstep using step_cases' with
    | deliver _ _ _ _ _ _ _ _ h5 =>
      rw [outputs_deliver]
      split_ifs with h
      · subst h
        rw [h5.1] at this
        cases this
      · exact this
    | _ => exact this

theorem tro_rank_below_lim {st : TroInst} (hval : troInstSem.ValidState st) :
    ∀ nid r, st.ranks.lookup nid = some r → r < rankLim := by
  induction hval with
  | init => simp [troInstSem, TroInst.init]
  | step _ hstep ih =>
    cases hstep using step_cases' with
    | reveal _ _ _ _ h2 =>
      intro n r' hn
      rw [ranks_setRank] at hn
      split_ifs at hn
      · cases hn
        exact h2.2.2
      · exact ih n r' hn
    | _ => exact ih

theorem tro_rank_mono {st st' : TroInst} (hreach : troInstSem.Reachable st st') :
    ∀ nid r, st.ranks.lookup nid = some r → st'.ranks.lookup nid = some r := by
  induction hreach with
  | refl => exact fun _ _ h => h
  | tail _ hstep ih =>
    intro n r' hn
    have := ih n r' hn
    cases hstep using step_cases' with
    | reveal _ _ _ _ h2 =>
      rw [ranks_setRank]
      split_ifs with h
      · subst h
        rw [h2.2.1] at this
        cases this
      · exact this
    | _ => exact this

theorem tro_output_rank_correct {st : TroInst} (hval : troInstSem.ValidState st) :
    ∀ nid output e nid', st.outputs.lookup nid = some output → e ∈ output → e.1 = nid' →
      st.ranks.lookup nid' = some e.2.2 := by
  induction hval with
  | init => simp [troInstSem, TroInst.init]
  | step _ hstep ih =>
    cases hstep using step_cases' with
    | deliver _ _ _ _ _ _ _ _ h5 =>
      intro n o e n' ho he hn
      rw [outputs_deliver] at ho
      split_ifs at ho
      · cases ho
        subst hn
        exact h5.2.2.2.2 e he
      · exact ih n o e n' ho he hn
    | reveal _ _ _ _ h2 =>
      intro n o e n' ho he hn
      have := ih n o e n' ho he hn
      rw [ranks_setRank]
      split_ifs with h
      · subst h
        rw [h2.2.1] at this
        cases this
      · exact this
    | _ => exact ih

theorem tro_rank_proposed {st : TroInst} (hval : troInstSem.ValidState st) :
    ∀ nid, st.ranks.lookup nid ≠ none → nid ∈ st.proposals.map Prod.fst := by
  induction hval with
  | init => simp [troInstSem, TroInst.init]
  | step hval hstep ih =>
    cases hstep using step_cases' with
    | propose | byzPropose =>
      intro n hn
      simp only [TroInst.propose, List.map_cons, List.mem_cons]
      exact Or.inr (ih n hn)
    | reveal cover _ _ h1 h2 =>
      intro n hn
      rw [ranks_setRank] at hn
      split_ifs at hn with h
      · subst h
        exact List.map_subset Prod.fst (tro_proposal_incl_cover hval cover h1) h2.1
      · exact ih n hn
    | _ => exact ih

/-! ### Activations -/

theorem tro_activation_valid {st : TroState} (hval : troSem.ValidState st) :
    ∀ nid r, (nid, r) ∈ st.activations → nid ∈ participants ∧ nodeIsByz nid = false := by
  induction hval with
  | init => simp [troSem, TroState.init]
  | step _ hstep ih =>
    cases hstep with
    | activate h1 h2 =>
      intro nid r ha
      rcases List.mem_cons.1 ha with h' | ha
      · cases h'
        exact ⟨h1, h2⟩
      · exact ih nid r ha
    | _ => exact ih

theorem tro_activation_mono {st st' : TroState} (hreach : troSem.Reachable st st') :
    st.activations ⊆ st'.activations := by
  induction hreach with
  | refl => exact List.Subset.refl _
  | tail _ hstep ih =>
    refine List.Subset.trans ih ?_
    cases hstep with
    | activate => exact List.subset_cons_self _ _
    | _ => exact List.Subset.refl _

/-- An honest node only votes in the instances it has activated. -/
theorem tro_vote_activated {st : TroState} (hval : troSem.ValidState st) :
    ∀ r nid v, (nid, v) ∈ (st.inst r).validVotes → (nid, r) ∈ st.activations := by
  induction hval with
  | init => simp [troSem, TroState.init, TroState.inst, TroInst.init]
  | step _ hstep ih =>
    cases hstep with
    | activate =>
      intro r nid v hv
      exact List.mem_cons_of_mem _ (ih r nid v (by simpa using hv))
    | @addValidVote n0 r0 v0 _ _ _ h3 =>
      intro r nid v hv
      rw [TroState.activations_update]
      by_cases hr : r = r0
      · subst hr
        rw [TroState.inst_update_eq] at hv
        rcases List.mem_cons.1 hv with h' | hv
        · cases h'
          exact h3
        · exact ih r nid v hv
      · rw [TroState.inst_update_ne _ _ _ _ hr] at hv
        exact ih r nid v hv
    | @adversary _ r0 i' h =>
      intro r nid v hv
      rw [TroState.activations_update]
      by_cases hr : r = r0
      · subst hr
        rw [TroState.inst_update_eq] at hv
        rcases h with h | h
        · cases h <;> exact ih r nid v hv
        · cases h
          exact ih r nid v hv
      · rw [TroState.inst_update_ne _ _ _ _ hr] at hv
        exact ih r nid v hv
    | @propose _ r0 _ _ _ _ _ =>
      intro r nid v hv
      rw [TroState.activations_update]
      by_cases hr : r = r0
      · subst hr
        rw [TroState.inst_update_eq] at hv
        exact ih r nid v hv
      · rw [TroState.inst_update_ne _ _ _ _ hr] at hv
        exact ih r nid v hv
    | @deliver _ r0 _ _ _ _ _ _ _ _ _ _ =>
      intro r nid v hv
      rw [TroState.activations_update]
      by_cases hr : r = r0
      · subst hr
        rw [TroState.inst_update_eq] at hv
        exact ih r nid v hv
      · rw [TroState.inst_update_ne _ _ _ _ hr] at hv
        exact ih r nid v hv

/-- An honest node only proposes in the instances it has activated. -/
theorem tro_propose_activated {st : TroState} (hval : troSem.ValidState st) :
    ∀ r nid v, nodeIsByz nid = false → (nid, v) ∈ (st.inst r).proposals →
      (nid, r) ∈ st.activations := by
  induction hval with
  | init => simp [troSem, TroState.init, TroState.inst, TroInst.init]
  | step _ hstep ih =>
    cases hstep with
    | activate =>
      intro r nid v hn hv
      exact List.mem_cons_of_mem _ (ih r nid v hn (by simpa using hv))
    | @addValidVote _ r0 _ _ _ _ _ =>
      intro r nid v hn hv
      rw [TroState.activations_update]
      by_cases hr : r = r0
      · subst hr
        rw [TroState.inst_update_eq] at hv
        exact ih r nid v hn hv
      · rw [TroState.inst_update_ne _ _ _ _ hr] at hv
        exact ih r nid v hn hv
    | @adversary _ r0 i' h =>
      intro r nid v hn hv
      rw [TroState.activations_update]
      by_cases hr : r = r0
      · subst hr
        rw [TroState.inst_update_eq] at hv
        rcases h with h | h
        · cases h with
          | setCoreCover => exact ih r nid v hn hv
          | shrinkCover => exact ih r nid v hn hv
          | @byzPropose n0 v0 _ _ hb =>
            rcases List.mem_cons.1 hv with h' | hv
            · cases h'
              rw [hn] at hb
              cases hb
            · exact ih r nid v hn hv
        · cases h
          exact ih r nid v hn hv
      · rw [TroState.inst_update_ne _ _ _ _ hr] at hv
        exact ih r nid v hn hv
    | @propose n0 r0 v0 _ _ _ h3 =>
      intro r nid v hn hv
      rw [TroState.activations_update]
      by_cases hr : r = r0
      · subst hr
        rw [TroState.inst_update_eq] at hv
        rcases List.mem_cons.1 hv with h' | hv
        · cases h'
          exact h3
        · exact ih r nid v hn hv
      · rw [TroState.inst_update_ne _ _ _ _ hr] at hv
        exact ih r nid v hn hv
    | @deliver _ r0 _ _ _ _ _ _ _ _ _ _ =>
      intro r nid v hn hv
      rw [TroState.activations_update]
      by_cases hr : r = r0
      · subst hr
        rw [TroState.inst_update_eq] at hv
        exact ih r nid v hn hv
      · rw [TroState.inst_update_ne _ _ _ _ hr] at hv
        exact ih r nid v hn hv

/-- An honest node only delivers the outputs of the instances it has activated. -/
theorem tro_output_activated {st : TroState} (hval : troSem.ValidState st) :
    ∀ r nid, (st.inst r).outputs.lookup nid ≠ none → (nid, r) ∈ st.activations := by
  induction hval with
  | init => simp [troSem, TroState.init, TroState.inst, TroInst.init]
  | step _ hstep ih =>
    cases hstep with
    | activate =>
      intro r nid ho
      exact List.mem_cons_of_mem _ (ih r nid (by simpa using ho))
    | @deliver n0 r0 _ _ _ _ _ _ h3 =>
      intro r nid ho
      rw [TroState.activations_update]
      by_cases hr : r = r0
      · subst hr
        rw [TroState.inst_update_eq, TroInst.outputs_deliver] at ho
        split_ifs at ho with hn
        · exact hn ▸ h3
        · exact ih r nid ho
      · rw [TroState.inst_update_ne _ _ _ _ hr] at ho
        exact ih r nid ho
    | @adversary _ r0 i' h =>
      intro r nid ho
      rw [TroState.activations_update]
      by_cases hr : r = r0
      · subst hr
        rw [TroState.inst_update_eq] at ho
        rcases h with h | h
        · cases h <;> exact ih r nid ho
        · cases h
          exact ih r nid ho
      · rw [TroState.inst_update_ne _ _ _ _ hr] at ho
        exact ih r nid ho
    | @addValidVote _ r0 _ _ _ _ _ =>
      intro r nid ho
      rw [TroState.activations_update]
      by_cases hr : r = r0
      · subst hr
        rw [TroState.inst_update_eq] at ho
        exact ih r nid ho
      · rw [TroState.inst_update_ne _ _ _ _ hr] at ho
        exact ih r nid ho
    | @propose _ r0 _ _ _ _ _ =>
      intro r nid ho
      rw [TroState.activations_update]
      by_cases hr : r = r0
      · subst hr
        rw [TroState.inst_update_eq] at ho
        exact ih r nid ho
      · rw [TroState.inst_update_ne _ _ _ _ hr] at ho
        exact ih r nid ho

/-! ### Batched requests are valid -/

section Batched

variable {nid : ℕ} (hnid : nid ∈ participants) (hhonest : nodeIsByz nid = false)
include hnid hhonest

theorem TroState.activateAll_reachable (rs : List TroId) (st : TroState) :
    troSem.Reachable st (st.activateAll nid rs) := by
  induction rs generalizing st with
  | nil => exact .refl
  | cons r rs ih =>
    exact (Relation.ReflTransGen.single (TroState.Step.activate hnid hhonest)).trans (ih _)

theorem TroState.voteAll_reachable (reqs : List (TroId × ConsensusVal)) (st : TroState) :
    troSem.Reachable st (st.voteAll nid reqs) := by
  induction reqs generalizing st with
  | nil => exact .refl
  | cons q reqs ih =>
    simp only [TroState.voteAll, List.foldl_cons]
    split_ifs with h
    · exact (Relation.ReflTransGen.single (TroState.Step.addValidVote hnid hhonest h)).trans
        (ih _)
    · exact ih _

omit hnid in
theorem TroState.proposeAll_reachable (reqs : List (TroId × ConsensusVal)) (st : TroState) :
    troSem.Reachable st (st.proposeAll nid reqs) := by
  induction reqs generalizing st with
  | nil => exact .refl
  | cons q reqs ih =>
    simp only [TroState.proposeAll, List.foldl_cons]
    split_ifs with h
    · exact (Relation.ReflTransGen.single (TroState.Step.propose h.2 hhonest h.1)).trans (ih _)
    · exact ih _

end Batched

end TROProps

end TRO
