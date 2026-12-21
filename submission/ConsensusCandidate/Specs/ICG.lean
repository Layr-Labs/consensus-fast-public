import Consensus.Model.Distributions
import Consensus.Model.ConfigByzantine
import Mathlib.Data.Finmap

/-!
# Index cover gather

Port of `specs/das/IndexCoverGatherSpec.v` (sections `IndexCoverGatherSpec` and `ICGProps`).

Index cover gather (ICG) is like index gather, except that the adversary must also determine a
"cover set", so that every output is contained in the cover set. Honest nodes vote for (validate)
indices. The adversary fixes a core set and a cover set, each a quorum of indices that have
received a valid vote, with the core contained in the cover. Each honest node then outputs a list
of indices that includes the core, is included in the cover, and only contains indices the node
voted for. Since we do not verify the implementation of ICG, it is a black box (an ideal
functionality).

Since the functionality is used for many rounds, `IcgState` runs one instance (`IcgInst`) per
`IcgId`.

Differences from the Rocq development:
* `NatMap` is `Finmap`, `incl` is `⊆`, and `Forall P l` is `∀ x ∈ l, P x`.
* The Rocq lemmas `icg_prob_sem` / `icg_prob_l_sem` are the bundled `ProbSemantics` structures
  `icgInstProbSem` / `icgInstProbLSem`.
* The multi-instance layer `IcgState` (one instance per `IcgId`, with lifted steps and the batched
  requests `activateAll` / `voteAll`) is new. As in `Consensus.Crypto.SecretSharing` and
  `ConsensusCandidate.Specs.RBC`, an honest node only takes part in (votes in, or outputs in) an instance
  after explicitly activating it. `voteAll` drops the requests for instances the node has not
  activated, and those whose voted index is not a participant.
* The section `ICGImpl` is not part of this file; see `ConsensusCandidate.Specs.ICGImpl`.
-/

open Semantics

structure IcgInst where
  /-- `(nid, nid')`: node `nid` considers the index `nid'` valid. -/
  validVotes : List (ℕ × ℕ)
  /-- The core set of indices, once fixed by the adversary. -/
  core : Option (List ℕ)
  /-- The cover set of indices, once fixed by the adversary. -/
  cover : Option (List ℕ)
  /-- The outputs delivered so far, by node. -/
  outputs : Finmap fun _ : ℕ => List ℕ

namespace IcgInst

def init : IcgInst := ⟨[], none, none, ∅⟩

def addValidVote (nid nid' : ℕ) (st : IcgInst) : IcgInst :=
  { st with validVotes := (nid, nid') :: st.validVotes }

def setCore (core : List ℕ) (st : IcgInst) : IcgInst :=
  { st with core := some core }

def setCover (cover : List ℕ) (st : IcgInst) : IcgInst :=
  { st with cover := some cover }

def setOutput (nid : ℕ) (out : List ℕ) (st : IcgInst) : IcgInst :=
  { st with outputs := st.outputs.insert nid out }

theorem outputs_setOutput (st : IcgInst) (nid : ℕ) (out : List ℕ) (n : ℕ) :
    (st.setOutput nid out).outputs.lookup n =
      if n = nid then some out else st.outputs.lookup n := by
  simp only [setOutput]
  split_ifs with h
  · rw [h, Finmap.lookup_insert]
  · rw [Finmap.lookup_insert_of_ne _ h]

section Steps

variable [ConsensusParticipant] [Byzantine.ConsensusCommittee] [Byzantine.ConsensusNodeAssump]

inductive Step : IcgInst → IcgInst → Prop
  | addValidVote {nid nid' st} : nid ∈ participants → Byzantine.nodeAssump nid = .honest →
      nid' ∈ participants → Step st (st.addValidVote nid nid')
  | setCore {core st} : st.core = none → Byzantine.IsQuorum core →
      (match st.cover with | none => True | some cover => core ⊆ cover) →
      (∀ nid ∈ core, nid ∈ st.validVotes.map Prod.snd) → Step st (st.setCore core)
  | setCover {cover st} : st.cover = none → Byzantine.IsQuorum cover →
      (match st.core with | none => True | some core => core ⊆ cover) →
      (∀ nid ∈ cover, nid ∈ st.validVotes.map Prod.snd) → Step st (st.setCover cover)
  | output {core cover nid out st} : st.core = some core → st.cover = some cover →
      nid ∈ participants → Byzantine.nodeAssump nid = .honest → st.outputs.lookup nid = none →
      core ⊆ out → out ⊆ cover → (∀ nid' ∈ out, (nid, nid') ∈ st.validVotes) →
      Step st (st.setOutput nid out)

/-- All steps, with probability `1`. -/
inductive ProbStep : IcgInst → Dist IcgInst → Prop
  | det {st st'} : Step st st' → ProbStep st [(st', 1)]

/-- The local (adversary-controlled) steps: fixing the core and cover sets. -/
inductive ProbLStep : IcgInst → Dist IcgInst → Prop
  | setCore {core st} : st.core = none → Byzantine.IsQuorum core →
      (match st.cover with | none => True | some cover => core ⊆ cover) →
      (∀ nid ∈ core, nid ∈ st.validVotes.map Prod.snd) → ProbLStep st [(st.setCore core, 1)]
  | setCover {cover st} : st.cover = none → Byzantine.IsQuorum cover →
      (match st.core with | none => True | some core => core ⊆ cover) →
      (∀ nid ∈ cover, nid ∈ st.validVotes.map Prod.snd) → ProbLStep st [(st.setCover cover, 1)]

end Steps

end IcgInst

section Sem

variable [ConsensusParticipant] [Byzantine.ConsensusCommittee] [Byzantine.ConsensusNodeAssump]

def icgInstSem : Semantics IcgInst := ⟨IcgInst.init, IcgInst.Step⟩

theorem icg_prob_sem_valid {st : IcgInst} {d : Dist IcgInst} (h : IcgInst.ProbStep st d) :
    DistProbValid d := by
  cases h with
  | det => exact dist_prob_valid_single _

theorem icg_prob_sem_step {st : IcgInst} {d : Dist IcgInst} (h : IcgInst.ProbStep st d) :
    ∀ e ∈ d, icgInstSem.step st e.1 := by
  cases h with
  | det h =>
    simp only [List.mem_singleton, forall_eq]
    exact h

omit [ConsensusParticipant] [Byzantine.ConsensusNodeAssump] in
theorem icg_prob_l_sem_valid {st : IcgInst} {d : Dist IcgInst} (h : IcgInst.ProbLStep st d) :
    DistProbValid d := by
  cases h <;> exact dist_prob_valid_single _

theorem icg_prob_l_sem_step {st : IcgInst} {d : Dist IcgInst} (h : IcgInst.ProbLStep st d) :
    ∀ e ∈ d, icgInstSem.step st e.1 := by
  cases h with
  | setCore h1 h2 h3 h4 =>
    simp only [List.mem_singleton, forall_eq]
    exact .setCore h1 h2 h3 h4
  | setCover h1 h2 h3 h4 =>
    simp only [List.mem_singleton, forall_eq]
    exact .setCover h1 h2 h3 h4

def icgInstProbSem : ProbSemantics icgInstSem where
  transition := IcgInst.ProbStep
  transition_valid _ _ h := icg_prob_sem_valid h
  transition_reachable _ _ h e he := .single (icg_prob_sem_step h e he)

def icgInstProbLSem : ProbSemantics icgInstSem where
  transition := IcgInst.ProbLStep
  transition_valid _ _ h := icg_prob_l_sem_valid h
  transition_reachable _ _ h e he := .single (icg_prob_l_sem_step h e he)

end Sem

/-! ### Multiple instances -/

abbrev IcgId := ℕ

structure IcgState where
  /-- `(nid, i)`: honest node `nid` has activated (decided to participate in) instance `i`. -/
  activations : List (ℕ × IcgId)
  /-- The instances started so far, by identifier. -/
  insts : Finmap fun _ : IcgId => IcgInst

namespace IcgState

def init : IcgState := ⟨[], ∅⟩

/-- Node `nid` activates instance `i`: it will participate in it. -/
def activate (nid : ℕ) (i : IcgId) (st : IcgState) : IcgState :=
  { st with activations := (nid, i) :: st.activations }

/-- The instance `i` (the initial instance if it has not been started). -/
def inst (st : IcgState) (i : IcgId) : IcgInst := (st.insts.lookup i).getD IcgInst.init

def update (st : IcgState) (i : IcgId) (s : IcgInst) : IcgState :=
  { st with insts := st.insts.insert i s }

theorem inst_update_ne (st : IcgState) (i i' : IcgId) (s : IcgInst) (h : i' ≠ i) :
    (st.update i s).inst i' = st.inst i' := by
  simp only [inst, update, Finmap.lookup_insert_of_ne _ h]

theorem inst_update_eq (st : IcgState) (i : IcgId) (s : IcgInst) : (st.update i s).inst i = s := by
  simp only [inst, update, Finmap.lookup_insert, Option.getD_some]

theorem inst_update (st : IcgState) (i : IcgId) (s : IcgInst) (i' : IcgId) :
    (st.update i s).inst i' = if i' = i then s else st.inst i' := by
  split_ifs with h
  · rw [h, inst_update_eq]
  · exact inst_update_ne st i i' s h

@[simp] theorem inst_activate (st : IcgState) (nid : ℕ) (i i' : IcgId) :
    (st.activate nid i).inst i' = st.inst i' := rfl

@[simp] theorem activations_update (st : IcgState) (i : IcgId) (s : IcgInst) :
    (st.update i s).activations = st.activations := rfl

/-- Node `nid` votes for the index `nid'` in instance `i`. -/
def vote (nid : ℕ) (i : IcgId) (nid' : ℕ) (st : IcgState) : IcgState :=
  st.update i ((st.inst i).addValidVote nid nid')

/-- Node `nid` outputs `out` in instance `i`. -/
def output (nid : ℕ) (i : IcgId) (out : List ℕ) (st : IcgState) : IcgState :=
  st.update i ((st.inst i).setOutput nid out)

/-! Batched requests of node `nid`, as issued by an implementation. Requests whose precondition does
not hold are dropped. -/

/-- Node `nid` activates the instances `is`. -/
def activateAll (nid : ℕ) (is : List IcgId) (st : IcgState) : IcgState :=
  is.foldl (fun st i => st.activate nid i) st

/-- Node `nid` votes, for each `(i, nid')` in `reqs`, for the index `nid'` in instance `i`, if it
has activated instance `i` and `nid'` is a participant. -/
def voteAll [ConsensusParticipant] (nid : ℕ) (reqs : List (IcgId × ℕ)) (st : IcgState) :
    IcgState :=
  reqs.foldl (fun st q =>
    if (nid, q.1) ∈ st.activations ∧ q.2 ∈ participants then st.vote nid q.1 q.2 else st) st

section Steps

variable [ConsensusParticipant] [Byzantine.ConsensusCommittee] [Byzantine.ConsensusNodeAssump]

/-- The steps of ICG with multiple instances: the steps of each instance, where an honest node only
takes part in (votes in, or outputs in) an instance after activating it. -/
inductive Step : IcgState → IcgState → Prop
  | activate {nid i st} : nid ∈ participants → Byzantine.nodeAssump nid = .honest →
      Step st (st.activate nid i)
  | addValidVote {nid i nid' st} : nid ∈ participants → Byzantine.nodeAssump nid = .honest →
      nid' ∈ participants → (nid, i) ∈ st.activations → Step st (st.vote nid i nid')
  | setCore {i core st} : (st.inst i).core = none → Byzantine.IsQuorum core →
      (match (st.inst i).cover with | none => True | some cover => core ⊆ cover) →
      (∀ nid ∈ core, nid ∈ (st.inst i).validVotes.map Prod.snd) →
      Step st (st.update i ((st.inst i).setCore core))
  | setCover {i cover st} : (st.inst i).cover = none → Byzantine.IsQuorum cover →
      (match (st.inst i).core with | none => True | some core => core ⊆ cover) →
      (∀ nid ∈ cover, nid ∈ (st.inst i).validVotes.map Prod.snd) →
      Step st (st.update i ((st.inst i).setCover cover))
  | output {i core cover nid out st} : (st.inst i).core = some core →
      (st.inst i).cover = some cover → nid ∈ participants →
      Byzantine.nodeAssump nid = .honest → (nid, i) ∈ st.activations →
      (st.inst i).outputs.lookup nid = none → core ⊆ out → out ⊆ cover →
      (∀ nid' ∈ out, (nid, nid') ∈ (st.inst i).validVotes) → Step st (st.output nid i out)

/-- All steps, with probability `1`. -/
inductive ProbStep : IcgState → Dist IcgState → Prop
  | det {st st'} : Step st st' → ProbStep st [(st', 1)]

/-- A local (adversary-controlled) probabilistic step of some instance. -/
inductive ProbLStep : IcgState → Dist IcgState → Prop
  | inst {st i d} : IcgInst.ProbLStep (st.inst i) d →
      ProbLStep st (d.map fun e => (st.update i e.1, e.2))

end Steps

end IcgState

section StateSem

variable [ConsensusParticipant] [Byzantine.ConsensusCommittee] [Byzantine.ConsensusNodeAssump]

def icgSem : Semantics IcgState := ⟨IcgState.init, IcgState.Step⟩

theorem icg_state_lstep_step {st : IcgState} {i : IcgId} {d : Dist IcgInst}
    (h : IcgInst.ProbLStep (st.inst i) d) : ∀ e ∈ d, icgSem.step st (st.update i e.1) := by
  cases h with
  | setCore h1 h2 h3 h4 =>
    simp only [List.mem_singleton, forall_eq]
    exact .setCore h1 h2 h3 h4
  | setCover h1 h2 h3 h4 =>
    simp only [List.mem_singleton, forall_eq]
    exact .setCover h1 h2 h3 h4

def icgProbSem : ProbSemantics icgSem where
  transition := IcgState.ProbStep
  transition_valid _ _ h := by
    cases h with
    | det h => exact (single_transition_valid (sem := icgSem) h).1
  transition_reachable _ _ h := by
    cases h with
    | det h => exact (single_transition_valid (sem := icgSem) h).2

def icgProbLSem : ProbSemantics icgSem where
  transition := IcgState.ProbLStep
  transition_valid _ _ h := by
    cases h with
    | inst h => exact dist_prob_valid_map_fst _ (icg_prob_l_sem_valid h)
  transition_reachable _ _ h := by
    cases h with
    | inst h =>
      intro e he
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
      exact .single (icg_state_lstep_step h e0 he0)

/-- A step of the instance `i0` leaves the other instances unchanged. -/
private theorem icg_state_update_reachable {st : IcgState} {i0 : IcgId} {s : IcgInst}
    (h : icgInstSem.step (st.inst i0) s) (i : IcgId) :
    icgInstSem.Reachable (st.inst i) ((st.update i0 s).inst i) := by
  rw [IcgState.inst_update]
  split_ifs with hi
  · subst hi
    exact .single h
  · exact .refl

theorem icg_state_step_inst {st st' : IcgState} (hstep : icgSem.step st st') (i : IcgId) :
    icgInstSem.Reachable (st.inst i) (st'.inst i) := by
  cases hstep with
  | activate => exact .refl
  | addValidVote h1 h2 h3 => exact icg_state_update_reachable (.addValidVote h1 h2 h3) i
  | setCore h1 h2 h3 h4 => exact icg_state_update_reachable (.setCore h1 h2 h3 h4) i
  | setCover h1 h2 h3 h4 => exact icg_state_update_reachable (.setCover h1 h2 h3 h4) i
  | output h1 h2 h3 h4 _ h6 h7 h8 h9 =>
    exact icg_state_update_reachable (.output h1 h2 h3 h4 h6 h7 h8 h9) i

theorem icg_state_reachable_inst {st st' : IcgState} (hreach : icgSem.Reachable st st')
    (i : IcgId) : icgInstSem.Reachable (st.inst i) (st'.inst i) := by
  induction hreach with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.trans (icg_state_step_inst hstep i)

theorem icg_state_valid_inst {st : IcgState} (hval : icgSem.ValidState st) (i : IcgId) :
    icgInstSem.ValidState (st.inst i) := by
  induction hval with
  | init => exact .init
  | step _ hstep ih => exact valid_reach_valid ih (icg_state_step_inst hstep i)

end StateSem

/-! ### Properties of ICG -/

section ICGProps

variable [ConsensusParticipant] [Byzantine.ConsensusCommittee] [Byzantine.ConsensusNodeAssump]

open IcgInst

theorem icg_vote_valid {st : IcgInst} (hval : icgInstSem.ValidState st) :
    ∀ nid nid', (nid, nid') ∈ st.validVotes →
      nid ∈ participants ∧ Byzantine.nodeAssump nid = .honest ∧ nid' ∈ participants := by
  induction hval with
  | init => simp [icgInstSem, IcgInst.init]
  | step _ hstep ih =>
    cases hstep with
    | addValidVote h1 h2 h3 =>
      intro n n' hv
      rcases List.mem_cons.1 hv with h | hv
      · cases h
        exact ⟨h1, h2, h3⟩
      · exact ih n n' hv
    | _ => exact ih

theorem icg_vote_incl_cover {st : IcgInst} (hval : icgInstSem.ValidState st) :
    ∀ s, st.cover = some s → s ⊆ st.validVotes.map Prod.snd := by
  induction hval with
  | init => simp [icgInstSem, IcgInst.init]
  | step _ hstep ih =>
    cases hstep with
    | addValidVote =>
      intro s hs
      exact List.Subset.trans (ih s hs) (List.subset_cons_self _ _)
    | setCover _ _ _ h4 =>
      intro s hs
      simp only [IcgInst.setCover, Option.some.injEq] at hs
      subst hs
      exact h4
    | _ => exact ih

theorem icg_vote_incl_core {st : IcgInst} (hval : icgInstSem.ValidState st) :
    ∀ s, st.core = some s → s ⊆ st.validVotes.map Prod.snd := by
  induction hval with
  | init => simp [icgInstSem, IcgInst.init]
  | step _ hstep ih =>
    cases hstep with
    | addValidVote =>
      intro s hs
      exact List.Subset.trans (ih s hs) (List.subset_cons_self _ _)
    | setCore _ _ _ h4 =>
      intro s hs
      simp only [IcgInst.setCore, Option.some.injEq] at hs
      subst hs
      exact h4
    | _ => exact ih

theorem icg_cover_incl_core {st : IcgInst} (hval : icgInstSem.ValidState st) :
    ∀ s s', st.core = some s → st.cover = some s' → s ⊆ s' := by
  induction hval with
  | init => simp [icgInstSem, IcgInst.init]
  | step _ hstep ih =>
    cases hstep with
    | setCore _ _ h3 =>
      intro s s' hs hs'
      simp only [IcgInst.setCore, Option.some.injEq] at hs hs'
      rw [hs'] at h3
      exact hs ▸ h3
    | setCover _ _ h3 =>
      intro s s' hs hs'
      simp only [IcgInst.setCover, Option.some.injEq] at hs hs'
      rw [hs] at h3
      exact hs' ▸ h3
    | _ => exact ih

theorem icg_core_quorum {st : IcgInst} (hval : icgInstSem.ValidState st) :
    ∀ s, st.core = some s → Byzantine.IsQuorum s := by
  induction hval with
  | init => simp [icgInstSem, IcgInst.init]
  | step _ hstep ih =>
    cases hstep with
    | setCore _ h2 =>
      intro s hs
      simp only [IcgInst.setCore, Option.some.injEq] at hs
      exact hs ▸ h2
    | _ => exact ih

theorem icg_cover_quorum {st : IcgInst} (hval : icgInstSem.ValidState st) :
    ∀ s, st.cover = some s → Byzantine.IsQuorum s := by
  induction hval with
  | init => simp [icgInstSem, IcgInst.init]
  | step _ hstep ih =>
    cases hstep with
    | setCover _ h2 =>
      intro s hs
      simp only [IcgInst.setCover, Option.some.injEq] at hs
      exact hs ▸ h2
    | _ => exact ih

theorem icg_output_has_core {st : IcgInst} (hval : icgInstSem.ValidState st) :
    ∀ nid, st.outputs.lookup nid ≠ none → st.core ≠ none := by
  induction hval with
  | init => simp [icgInstSem, IcgInst.init]
  | step _ hstep ih =>
    cases hstep with
    | setCore => intro _ _; simp [IcgInst.setCore]
    | output h1 => intro _ _; simp [IcgInst.setOutput, h1]
    | _ => exact ih

theorem icg_output_has_cover {st : IcgInst} (hval : icgInstSem.ValidState st) :
    ∀ nid, st.outputs.lookup nid ≠ none → st.cover ≠ none := by
  induction hval with
  | init => simp [icgInstSem, IcgInst.init]
  | step _ hstep ih =>
    cases hstep with
    | setCover => intro _ _; simp [IcgInst.setCover]
    | output _ h2 => intro _ _; simp [IcgInst.setOutput, h2]
    | _ => exact ih

theorem icg_output_incl_core {st : IcgInst} (hval : icgInstSem.ValidState st) :
    ∀ nid s s', st.outputs.lookup nid = some s → st.core = some s' → s' ⊆ s := by
  induction hval with
  | init => simp [icgInstSem, IcgInst.init]
  | step hval hstep ih =>
    cases hstep with
    | setCore h1 =>
      intro n s _ hs
      exact absurd h1 (icg_output_has_core hval n (by simp [IcgInst.setCore] at hs; simp [hs]))
    | @output core _ _ _ _ h1 _ _ _ _ h6 =>
      intro n s s' hs hs'
      have : core = s' := by simpa [IcgInst.setOutput, h1] using hs'
      subst this
      rw [outputs_setOutput] at hs
      split_ifs at hs
      · cases hs
        exact h6
      · exact ih n s _ hs h1
    | _ => exact ih

theorem icg_cover_incl_output {st : IcgInst} (hval : icgInstSem.ValidState st) :
    ∀ nid s s', st.outputs.lookup nid = some s → st.cover = some s' → s ⊆ s' := by
  induction hval with
  | init => simp [icgInstSem, IcgInst.init]
  | step hval hstep ih =>
    cases hstep with
    | setCover h1 =>
      intro n s _ hs
      exact absurd h1 (icg_output_has_cover hval n (by simp [IcgInst.setCover] at hs; simp [hs]))
    | @output _ cover _ _ _ _ h2 _ _ _ _ h7 =>
      intro n s s' hs hs'
      have : cover = s' := by simpa [IcgInst.setOutput, h2] using hs'
      subst this
      rw [outputs_setOutput] at hs
      split_ifs at hs
      · cases hs
        exact h7
      · exact ih n s _ hs h2
    | _ => exact ih

/-! ### Activations -/

theorem icg_activation_valid {st : IcgState} (hval : icgSem.ValidState st) :
    ∀ nid i, (nid, i) ∈ st.activations →
      nid ∈ participants ∧ Byzantine.nodeAssump nid = .honest := by
  induction hval with
  | init => simp [icgSem, IcgState.init]
  | step _ hstep ih =>
    cases hstep with
    | activate h1 h2 =>
      intro nid i ha
      rcases List.mem_cons.1 ha with h' | ha
      · cases h'
        exact ⟨h1, h2⟩
      · exact ih nid i ha
    | _ => exact ih

theorem icg_activation_mono {st st' : IcgState} (hreach : icgSem.Reachable st st') :
    st.activations ⊆ st'.activations := by
  induction hreach with
  | refl => exact List.Subset.refl _
  | tail _ hstep ih =>
    refine List.Subset.trans ih ?_
    cases hstep with
    | activate => exact List.subset_cons_self _ _
    | _ => exact List.Subset.refl _

/-- A node only votes in the instances it has activated. -/
theorem icg_vote_activated {st : IcgState} (hval : icgSem.ValidState st) :
    ∀ i nid nid', (nid, nid') ∈ (st.inst i).validVotes → (nid, i) ∈ st.activations := by
  induction hval with
  | init => simp [icgSem, IcgState.init, IcgState.inst, IcgInst.init]
  | step _ hstep ih =>
    cases hstep with
    | activate =>
      intro i nid nid' hv
      exact List.mem_cons_of_mem _ (ih i nid nid' (by simpa using hv))
    | @addValidVote n0 i0 n0' _ _ _ _ h4 =>
      intro i nid nid' hv
      simp only [IcgState.vote, IcgState.inst_update, IcgState.activations_update] at hv ⊢
      split_ifs at hv with hi
      · subst hi
        rcases List.mem_cons.1 hv with h' | hv
        · cases h'
          exact h4
        · exact ih _ nid nid' hv
      · exact ih i nid nid' hv
    | setCore | setCover | output =>
      intro i nid nid' hv
      simp only [IcgState.output, IcgState.inst_update, IcgState.activations_update] at hv ⊢
      split_ifs at hv with hi
      · subst hi
        exact ih _ nid nid' hv
      · exact ih i nid nid' hv

/-- A node only outputs in the instances it has activated. -/
theorem icg_output_activated {st : IcgState} (hval : icgSem.ValidState st) :
    ∀ i nid, (st.inst i).outputs.lookup nid ≠ none → (nid, i) ∈ st.activations := by
  induction hval with
  | init => simp [icgSem, IcgState.init, IcgState.inst, IcgInst.init]
  | step _ hstep ih =>
    cases hstep with
    | activate =>
      intro i nid ho
      exact List.mem_cons_of_mem _ (ih i nid (by simpa using ho))
    | @output i0 _ _ n0 _ _ _ _ _ _ h5 =>
      intro i nid ho
      simp only [IcgState.output, IcgState.inst_update, IcgState.activations_update] at ho ⊢
      split_ifs at ho with hi
      · subst hi
        rw [IcgInst.outputs_setOutput] at ho
        split_ifs at ho with hn
        · exact hn ▸ h5
        · exact ih _ nid ho
      · exact ih i nid ho
    | addValidVote | setCore | setCover =>
      intro i nid ho
      simp only [IcgState.vote, IcgState.inst_update, IcgState.activations_update] at ho ⊢
      split_ifs at ho with hi
      · subst hi
        exact ih _ nid ho
      · exact ih i nid ho

/-! ### Batched requests are valid -/

section Batched

variable {nid : ℕ} (hnid : nid ∈ participants) (hhonest : Byzantine.nodeAssump nid = .honest)
include hnid hhonest

theorem IcgState.activateAll_reachable (is : List IcgId) (st : IcgState) :
    icgSem.Reachable st (st.activateAll nid is) := by
  induction is generalizing st with
  | nil => exact .refl
  | cons i is ih =>
    exact (Relation.ReflTransGen.single (IcgState.Step.activate hnid hhonest)).trans (ih _)

theorem IcgState.voteAll_reachable (reqs : List (IcgId × ℕ)) (st : IcgState) :
    icgSem.Reachable st (st.voteAll nid reqs) := by
  induction reqs generalizing st with
  | nil => exact .refl
  | cons q reqs ih =>
    simp only [IcgState.voteAll, List.foldl_cons]
    split_ifs with h
    · exact (Relation.ReflTransGen.single
        (IcgState.Step.addValidVote hnid hhonest h.2 h.1)).trans (ih _)
    · exact ih _

end Batched

end ICGProps
