import ConsensusCandidate.Specs.RBCImpl
import ConsensusCandidate.Specs.TRO
import ConsensusCandidate.Specs.TroImpl
import ConsensusCandidate.Specs.ICGImpl

/-!
# MVA implementations using reliable broadcast and the threshold ranking oracle

Port of `specs/TRO.v` (sections `TROApp` and `TROAppProps`) and `specs/das/Das.v` (sections
`TRO_RBC_App` and `TRO_RBC_AppProps`).

This file contains:
1. `MvaImplWithRbcTro`: an MVA implementation that may use the threshold ranking oracle
   (`ConsensusCandidate.Specs.TRO`), one instance per round, in addition to the reliable broadcast, secret
   sharing and hash functionalities. It stacks the TRO functionality on top of `MvaImplWithRBC`,
   the way `MvaImplWithRBC` stacks reliable broadcast on top of `MvaImpl`.
2. The projections of its steps onto the functionalities: they evolve according to their
   specifications (`step_tro_reachable`, `probStep_tro_prob_reachable`, `step_rbc_reachable`,
   `step_asks_reachable`, ...).
3. `MvaWithRbcTroRefinement`: a refinement from such an implementation to MVA.
4. `MvaImplWithRbcTro.withTro`: the `MvaImplWithRbcIcg` obtained by implementing the TRO
   functionality with a `TroImpl`, running one instance of it per activated round. The TRO instance
   of round `r` uses the ICG instance `r`, which is activated together with it.

Differences from the Rocq development:
* The Rocq `tro_app` / `tro_rbc_app` records, with `Prop`-valued transitions and handler
  preconditions, are replaced by handlers in the style of `MvaImplWithRBC`: honest nodes vote and
  propose through `troAddValidVote` / `troPropose`, which return the new node state and a batch of
  `(round, value)` requests (run with `TroState.voteAll` / `TroState.proposeAll`, which skip the
  proposals whose precondition fails), and handle outputs with `troHandleDeliver`. The output of a
  `deliver` step is still chosen by the functionality (`LocalProbStep.troDeliver`).
* The two `NatMap rbc_state` of `Das.v` (RBC1 and RBC2, one instance per round each) are a single
  `RbcState`, inherited from `MvaImplWithRBC`, whose instances are identified by `RbcId`. Hence the
  pairs of lemmas `tro_rbc_app_*_rbc1_*` / `tro_rbc_app_*_rbc2_*` collapse into one
  (`step_rbc_reachable`, `reachable_rbc_reachable`, `rbc_valid_of_valid`). The probabilistic RBC
  projections are represented by `probStep_rbc_prob_reachable`, projecting a step to a reachable
  distribution over the global tagged RBC state.
* The `NatMap tro_state` of `Das.v` is `TroState`. The TRO projection lemmas are stated for the
  whole `TroState` rather than for the instance of a given round `r`; the per-round statements
  follow from `tro_state_reachable_inst` and `tro_state_valid_inst`.
* The adversary-controlled TRO steps (`tro_rbc_app_step_tro_det`, `ftro_rbc_app_step_rank`,
  `tro_rbc_app_prob_step_rank`) are the single constructor `LocalProbStep.troAdversary`, taking a
  `TroState.ProbLStep`.
* `step_asks_reachable` / `asks_valid_of_valid` (no Rocq counterpart in `Das.v`) project onto the
  secret sharing functionality. The projections of `MvaImplWithRBC` onto reliable broadcast and
  secret sharing, which the TRO-level ones are lifted from, are new (`RBCImpl.lean` does not state
  them).
* The parent projection of `MvaImplWithRbcTro` is named `rbcBase`, since `MvaImplWithRBC` already
  has a field `base` (its `MvaImpl`). Hence `J.rbcBase : MvaImplWithRBC` and `J.base : MvaImpl`.
* The `tro_info_t` argument of `tro_deliver` is dropped, as in `ConsensusCandidate.Specs.TRO`.
* Nodes activate TRO instances explicitly (`troActivate`), as in `ConsensusCandidate.Specs.TRO`, and only
  deliver the outputs of the instances they have activated.
* `markReturned` is inherited from `MvaImpl`, whose implementations all have an explicit return
  step.
* Returning is an explicit top-level operation: after `tryReturn` succeeds, `markReturned` updates
  the local implementation state while the MVA specification records the return.
-/

open Semantics

/-! ### Projections of `MvaImplWithRBC` onto its functionalities -/

namespace MvaImplWithRBC

variable [ConsensusInputConfig] [ConsensusParticipant] [ConsensusParticipantIsByz] [AsksConfig]
variable (J : MvaImplWithRBC)

theorem step_rbc_reachable {st st' : J.State} (h : J.Step st st') :
    rbcSem.Reachable st.2 st'.2 := by
  cases h with
  | addValidVote => exact .refl
  | propose => exact .refl
  | «return» => exact .refl
  | ofLocal h he =>
    cases h with
    | base =>
      obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
      exact .refl
    | rbcActivate h1 h2 =>
      rw [List.mem_singleton.1 he]
      exact RbcState.activateAll_reachable h1 h2 _ _
    | rbcBroadcast h1 h2 =>
      rw [List.mem_singleton.1 he]
      exact RbcState.broadcastAll_reachable h1 h2 _ _
    | rbcDeliver h1 h2 h3 h4 =>
      rw [List.mem_singleton.1 he]
      exact .single (RbcStep.deliver h1 h2 h3 (by simp [h4]))
    | rbcAdversary h =>
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
      exact rbcProbLSem.transition_reachable _ _ h e0 he0

theorem step_asks_reachable {st st' : J.State} (h : J.Step st st') :
    asksSem.Reachable st.1.asks st'.1.asks := by
  cases h with
  | addValidVote h1 h2 => exact J.base.step_asks_reachable (.addValidVote h1 h2)
  | propose h1 h2 => exact J.base.step_asks_reachable (.propose h1 h2)
  | «return» h1 h2 h3 => exact J.base.step_asks_reachable (.return h1 h2 h3)
  | ofLocal h he =>
    cases h with
    | base h =>
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
      exact J.base.step_asks_reachable (.ofLocal h he0)
    | rbcAdversary =>
      obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
      exact .refl
    | _ =>
      rw [List.mem_singleton.1 he]
      exact .refl

/-- In a valid state, the reliable broadcast functionality is in a valid state. -/
theorem rbc_valid_of_valid {st : J.State} (h : J.sem.ValidState st) : rbcSem.ValidState st.2 := by
  induction h with
  | init => exact .init
  | step _ hs ih => exact valid_reach_valid ih (J.step_rbc_reachable hs)

/-- In a valid state, the secret sharing functionality is in a valid state. -/
theorem asks_valid_of_valid {st : J.State} (h : J.sem.ValidState st) :
    asksSem.ValidState st.1.asks := by
  induction h with
  | init => exact .init
  | step _ hs ih => exact valid_reach_valid ih (J.step_asks_reachable hs)

end MvaImplWithRBC

/-! ### Batched TRO requests as probabilistic steps -/

section TroProb

variable [ConsensusInputConfig] [ConsensusParticipant] [ConsensusParticipantIsByz] [TroConfig]

/-- A distribution with all states equal to `s` is reachable from `s`, by splitting. -/
private theorem tro_prob_reachable_split {α : Type*} (s : TroState) {D : Dist α}
    (hD : DistProbValid D) : troProbSem.Reachable [(s, 1)] (D.map fun e => (s, e.2)) := by
  have := ProbSemantics.Step.split (P := troProbSem) (d := [(s, 1)]) (d1 := []) (d2 := [])
    (s := (s, 1)) (l := D.map Prod.snd) rfl
    (fun x hx => by obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx; exact hD.1 e he) hD.2
  simpa [Function.comp_def] using Relation.ReflTransGen.single this

/-- A distribution with all RBC states equal to `s` is reachable from `s`, by splitting. -/
private theorem rbc_prob_reachable_split {α : Type*} (s : RbcState) {D : Dist α}
    (hD : DistProbValid D) : rbcProbSem.Reachable [(s, 1)] (D.map fun e => (s, e.2)) := by
  have := ProbSemantics.Step.split (P := rbcProbSem) (d := [(s, 1)]) (d1 := []) (d2 := [])
    (s := (s, 1)) (l := D.map Prod.snd) rfl
    (fun x hx => by obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx; exact hD.1 e he) hD.2
  simpa [Function.comp_def] using Relation.ReflTransGen.single this

/-- Deterministic RBC reachability lifts to probabilistic reachability between point masses. -/
private theorem rbc_prob_reachable_of_reachable {st st' : RbcState}
    (h : rbcSem.Reachable st st') : rbcProbSem.Reachable [(st, 1)] [(st', 1)] := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    have ha := ProbSemantics.Step.action (P := rbcProbSem) (d := [(_, 1)]) (d1 := [])
      (d2 := []) (s := (_, 1)) rfl (RbcProbStep.det hs)
    exact ih.tail (by simpa using ha)

/-- A step of TRO is a probabilistic step with a single outcome. -/
private theorem tro_prob_reachable_det {st st' : TroState} (h : TroState.Step st st') :
    troProbSem.Reachable [(st, 1)] [(st', 1)] := by
  have := ProbSemantics.Step.action (P := troProbSem) (d := [(st, 1)]) (d1 := []) (d2 := [])
    (s := (st, 1)) rfl (TroState.ProbStep.det h)
  simpa using Relation.ReflTransGen.single this

/-- Deterministic TRO reachability lifts to probabilistic reachability between point masses. -/
private theorem tro_prob_reachable_of_reachable {st st' : TroState}
    (h : troSem.Reachable st st') : troProbSem.Reachable [(st, 1)] [(st', 1)] := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.trans (tro_prob_reachable_det hs)

end TroProb

/-! ### MVA implementations using reliable broadcast and TRO -/

section MvaImplWithTRO

variable [ConsensusInputConfig]

/-- An MVA implementation that may also use the reliable broadcast functionality and the threshold
ranking oracle: on top of the handlers of `MvaImplWithRBC`, a node can vote for values and propose
values in TRO instances (each `(r, v)` votes for, resp. proposes, `v` in round `r`), and handle the
outputs delivered by the functionality. -/
structure MvaImplWithRbcTro extends rbcBase : MvaImplWithRBC where
  /-- The TRO instances (rounds) the node activates. -/
  troActivate : ℕ → NodeState → NodeState × List TroId
  troAddValidVote : ℕ → NodeState → NodeState × List (TroId × ConsensusVal)
  troPropose : ℕ → NodeState → NodeState × List (TroId × ConsensusVal)
  troHandleDeliver : ℕ → TroId → TroOutput → NodeState → NodeState

namespace MvaImplWithRbcTro

variable (J : MvaImplWithRbcTro)

/-- The global state: the global state of the underlying `MvaImplWithRBC`, and the state of the
TRO functionality. -/
abbrev State := J.rbcBase.State × TroState

def init : J.State := (J.rbcBase.init, TroState.init)

/-- The local state of node `nid`. -/
abbrev node (st : J.State) (nid : ℕ) : J.NodeState := J.rbcBase.node st.1 nid

/-- Lift a step of the underlying implementation. -/
def lift (st : J.State) (st' : J.rbcBase.State) : J.State := (st', st.2)

def doTroActivate (nid : ℕ) (st : J.State) : J.State :=
  let r := J.troActivate nid (J.node st nid)
  ((J.base.setNode st.1.1 nid r.1, st.1.2), st.2.activateAll nid r.2)

def doTroVote (nid : ℕ) (st : J.State) : J.State :=
  let r := J.troAddValidVote nid (J.node st nid)
  ((J.base.setNode st.1.1 nid r.1, st.1.2), st.2.voteAll nid r.2)

def doTroPropose [ConsensusParticipant] [TroConfig] (nid : ℕ) (st : J.State) : J.State :=
  let r := J.troPropose nid (J.node st nid)
  ((J.base.setNode st.1.1 nid r.1, st.1.2), st.2.proposeAll nid r.2)

/-- Node `nid` delivers the output `out` of the instance of round `r`. -/
def doTroDeliver (nid : ℕ) (r : TroId) (out : TroOutput) (st : J.State) : J.State :=
  ((J.base.updateNode st.1.1 nid (J.troHandleDeliver nid r out), st.1.2),
    st.2.update r ((st.2.inst r).deliver nid out))

/-- The TRO functionality takes an adversary-controlled step, with outcomes `D`. -/
def troAdversaryDist (D : Dist TroState) (st : J.State) : Dist J.State :=
  D.map fun e => ((st.1, e.1), e.2)

variable [ConsensusParticipant] [ConsensusParticipantIsByz] [AsksConfig] [TroConfig]

/-- The local steps: those of the underlying implementation, and those involving the TRO
functionality. -/
inductive LocalProbStep : J.State → Dist J.State → Prop
  | base {st D} : J.rbcBase.LocalProbStep st.1 D →
      LocalProbStep st (D.map fun e => (J.lift st e.1, e.2))
  | troActivate {nid st} : nid ∈ participants → nodeIsByz nid = false →
      LocalProbStep st [(J.doTroActivate nid st, 1)]
  | troVote {nid st} : nid ∈ participants → nodeIsByz nid = false →
      LocalProbStep st [(J.doTroVote nid st, 1)]
  | troPropose {nid st} : nid ∈ participants → nodeIsByz nid = false →
      LocalProbStep st [(J.doTroPropose nid st, 1)]
  | troDeliver {nid r core cover out st} : nid ∈ participants → nodeIsByz nid = false →
      (st.2.inst r).core = some core → (st.2.inst r).cover = some cover →
      TroInst.DeliverPre nid out core cover (st.2.inst r) → (nid, r) ∈ st.2.activations →
      LocalProbStep st [(J.doTroDeliver nid r out st, 1)]
  | troAdversary {D st} : TroState.ProbLStep st.2 D → LocalProbStep st (J.troAdversaryDist D st)

def doAddValidVote (nid : ℕ) (v : ConsensusVal) (st : J.State) : J.State :=
  J.lift st (J.rbcBase.doAddValidVote nid v st.1)

def doPropose (nid : ℕ) (v : ConsensusVal) (st : J.State) : J.State :=
  J.lift st (J.rbcBase.doPropose nid v st.1)

/-- Mark node `nid` as returned, without changing any functionality state. -/
def doReturn (nid : ℕ) (st : J.State) : J.State :=
  ((J.base.updateNode st.1.1 nid (J.markReturned nid), st.1.2), st.2)

omit [ConsensusParticipant] [ConsensusParticipantIsByz] [AsksConfig] [TroConfig] in
theorem node_doReturn (nid n : ℕ) (st : J.State) :
    J.node (J.doReturn nid st) n =
      if n = nid then J.markReturned nid (J.node st nid) else J.node st n := by
  change J.base.node (J.base.updateNode st.1.1 nid (J.markReturned nid)) n = _
  simp [MvaImpl.updateNode, MvaImpl.node_setNode]

omit [ConsensusParticipant] [ConsensusParticipantIsByz] [AsksConfig] [TroConfig] in
@[simp] theorem node_doReturn_self (nid : ℕ) (st : J.State) :
    J.node (J.doReturn nid st) nid = J.markReturned nid (J.node st nid) := by
  rw [node_doReturn, ite_eq_left rfl]

omit [ConsensusParticipant] [ConsensusParticipantIsByz] [AsksConfig] [TroConfig] in
theorem node_doReturn_of_ne {nid n : ℕ} (h : n ≠ nid) (st : J.State) :
    J.node (J.doReturn nid st) n = J.node st n := by
  rw [node_doReturn, ite_eq_right h]

omit [ConsensusParticipant] [ConsensusParticipantIsByz] [AsksConfig] [TroConfig] in
@[simp] theorem doReturn_rbc (nid : ℕ) (st : J.State) :
    (J.doReturn nid st).1.2 = st.1.2 := rfl

omit [ConsensusParticipant] [ConsensusParticipantIsByz] [AsksConfig] [TroConfig] in
@[simp] theorem doReturn_tro (nid : ℕ) (st : J.State) :
    (J.doReturn nid st).2 = st.2 := rfl

inductive Step : J.State → J.State → Prop
  | addValidVote {nid v st} : nid ∈ participants → nodeIsByz nid = false →
      Step st (J.doAddValidVote nid v st)
  | propose {nid v st} : nid ∈ participants → nodeIsByz nid = false →
      Step st (J.doPropose nid v st)
  | «return» {nid v st} : nid ∈ participants → nodeIsByz nid = false →
      J.tryReturn nid (J.node st nid) = some v → Step st (J.doReturn nid st)
  | ofLocal {st D e} : J.LocalProbStep st D → e ∈ D → Step st e.1

def sem : Semantics J.State := ⟨J.init, J.Step⟩

inductive ProbStep : J.State → Dist J.State → Prop
  | addValidVote {nid v st} : nid ∈ participants → nodeIsByz nid = false →
      ProbStep st [(J.doAddValidVote nid v st, 1)]
  | propose {nid v st} : nid ∈ participants → nodeIsByz nid = false →
      ProbStep st [(J.doPropose nid v st, 1)]
  | «return» {nid v st} : nid ∈ participants → nodeIsByz nid = false →
      J.tryReturn nid (J.node st nid) = some v → ProbStep st [(J.doReturn nid st, 1)]
  | ofLocal {st D} : J.LocalProbStep st D → ProbStep st D

theorem localProbStep_valid {st : J.State} {D : Dist J.State} (h : J.LocalProbStep st D) :
    DistProbValid D := by
  cases h with
  | base h => exact dist_prob_valid_map_fst _ (J.rbcBase.localProbStep_valid h)
  | troAdversary h =>
    exact dist_prob_valid_map_fst (fun r => (st.1, r)) (troProbLSem.transition_valid _ _ h)
  | _ => exact dist_prob_valid_single _

def probSem : ProbSemantics J.sem where
  transition := J.ProbStep
  transition_valid st d h := by
    cases h with
    | addValidVote h1 h2 =>
      exact (single_transition_valid (sem := J.sem) (.addValidVote h1 h2)).1
    | propose h1 h2 => exact (single_transition_valid (sem := J.sem) (.propose h1 h2)).1
    | «return» h1 h2 h3 => exact (single_transition_valid (sem := J.sem) (.return h1 h2 h3)).1
    | ofLocal h => exact J.localProbStep_valid h
  transition_reachable st d h := by
    cases h with
    | addValidVote h1 h2 =>
      exact (single_transition_valid (sem := J.sem) (.addValidVote h1 h2)).2
    | propose h1 h2 => exact (single_transition_valid (sem := J.sem) (.propose h1 h2)).2
    | «return» h1 h2 h3 => exact (single_transition_valid (sem := J.sem) (.return h1 h2 h3)).2
    | ofLocal h => exact fun e he => Relation.ReflTransGen.single (Step.ofLocal h he)

/-! #### The functionalities evolve according to their specifications -/

/-- Port of `tro_rbc_app_step_tro_step` (and `tro_app_step_tro_step`). -/
theorem step_tro_reachable {st st' : J.State} (h : J.Step st st') :
    troSem.Reachable st.2 st'.2 := by
  cases h with
  | addValidVote => exact .refl
  | propose => exact .refl
  | «return» => exact .refl
  | ofLocal h he =>
    cases h with
    | base =>
      obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
      exact .refl
    | troActivate h1 h2 =>
      rw [List.mem_singleton.1 he]
      exact TroState.activateAll_reachable h1 h2 _ _
    | troVote h1 h2 =>
      rw [List.mem_singleton.1 he]
      exact TroState.voteAll_reachable h1 h2 _ _
    | troPropose _ h2 =>
      rw [List.mem_singleton.1 he]
      exact TroState.proposeAll_reachable h2 _ _
    | troDeliver h1 h2 h3 h4 h5 h6 =>
      rw [List.mem_singleton.1 he]
      exact .single (TroState.Step.deliver h1 h2 h6 h3 h4 h5)
    | troAdversary h =>
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
      exact troProbLSem.transition_reachable _ _ h e0 he0

/-- Port of `tro_rbc_app_reachable_tro_reachable` (and `tro_app_reachable_tro_reachable`). -/
theorem reachable_tro_reachable {st st' : J.State} (h : J.sem.Reachable st st') :
    troSem.Reachable st.2 st'.2 := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.trans (J.step_tro_reachable hs)

/-- Port of `tro_rbc_app_valid_tro_valid` (and `tro_app_valid_tro_valid`). -/
theorem tro_valid_of_valid {st : J.State} (h : J.sem.ValidState st) : troSem.ValidState st.2 := by
  induction h with
  | init => exact .init
  | step _ hs ih => exact valid_reach_valid ih (J.step_tro_reachable hs)

/-- Port of `tro_rbc_app_prob_step_tro_prob_step` (and `tro_app_prob_step_tro_prob_step`). -/
theorem probStep_tro_prob_reachable {st : J.State} {D : Dist J.State} (h : J.ProbStep st D) :
    troProbSem.Reachable [(st.2, 1)] (D.map fun e => (e.1.2, e.2)) := by
  cases h with
  | addValidVote => exact .refl
  | propose => exact .refl
  | «return» => exact .refl
  | ofLocal h =>
    cases h with
    | base h =>
      simpa [Function.comp_def, lift] using
        tro_prob_reachable_split st.2 (J.rbcBase.localProbStep_valid h)
    | troActivate h1 h2 =>
      exact tro_prob_reachable_of_reachable (TroState.activateAll_reachable h1 h2 _ _)
    | troVote h1 h2 => exact tro_prob_reachable_of_reachable (TroState.voteAll_reachable h1 h2 _ _)
    | troPropose _ h2 =>
      exact tro_prob_reachable_of_reachable (TroState.proposeAll_reachable h2 _ _)
    | troDeliver h1 h2 h3 h4 h5 h6 =>
      exact tro_prob_reachable_det (TroState.Step.deliver h1 h2 h6 h3 h4 h5)
    | troAdversary h =>
      cases h with
      | inst h =>
        have hs := ProbSemantics.Step.action (P := troProbSem) (d := [(st.2, 1)]) (d1 := [])
          (d2 := []) (s := (st.2, 1)) rfl (TroState.ProbStep.inst h)
        simpa [troAdversaryDist, Function.comp_def] using Relation.ReflTransGen.single hs

/-- Port of `tro_rbc_app_step_rbc1_step` and `tro_rbc_app_step_rbc2_step`. -/
theorem step_rbc_reachable {st st' : J.State} (h : J.Step st st') :
    rbcSem.Reachable st.1.2 st'.1.2 := by
  cases h with
  | addValidVote h1 h2 => exact J.rbcBase.step_rbc_reachable (.addValidVote h1 h2)
  | propose h1 h2 => exact J.rbcBase.step_rbc_reachable (.propose h1 h2)
  | «return» => exact .refl
  | ofLocal h he =>
    cases h with
    | base h =>
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
      exact J.rbcBase.step_rbc_reachable (.ofLocal h he0)
    | troAdversary =>
      obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
      exact .refl
    | _ =>
      rw [List.mem_singleton.1 he]
      exact .refl

/-- Port of `tro_rbc_app_reachable_rbc1_reachable` and `tro_rbc_app_reachable_rbc2_reachable`. -/
theorem reachable_rbc_reachable {st st' : J.State} (h : J.sem.Reachable st st') :
    rbcSem.Reachable st.1.2 st'.1.2 := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.trans (J.step_rbc_reachable hs)

/-- Port of `tro_rbc_app_valid_rbc1_valid` and `tro_rbc_app_valid_rbc2_valid`. -/
theorem rbc_valid_of_valid {st : J.State} (h : J.sem.ValidState st) :
    rbcSem.ValidState st.1.2 := by
  induction h with
  | init => exact .init
  | step _ hs ih => exact valid_reach_valid ih (J.step_rbc_reachable hs)

/-- Probabilistic projection onto the reliable-broadcast functionality. -/
theorem probStep_rbc_prob_reachable {st : J.State} {D : Dist J.State} (h : J.ProbStep st D) :
    rbcProbSem.Reachable [(st.1.2, 1)] (D.map fun e => (e.1.1.2, e.2)) := by
  cases h with
  | addValidVote => exact .refl
  | propose => exact .refl
  | «return» => exact .refl
  | ofLocal h =>
    cases h with
    | base h =>
      cases h with
      | base h =>
        simpa [Function.comp_def, lift, MvaImplWithRBC.lift] using
          rbc_prob_reachable_split st.1.2 (J.base.localProbStep_valid h)
      | rbcActivate h1 h2 =>
        exact rbc_prob_reachable_of_reachable
          (RbcState.activateAll_reachable h1 h2 _ _)
      | rbcBroadcast h1 h2 =>
        exact rbc_prob_reachable_of_reachable
          (RbcState.broadcastAll_reachable h1 h2 _ _)
      | rbcDeliver h1 h2 h3 h4 =>
        exact rbc_prob_reachable_of_reachable
          (.single (RbcStep.deliver h1 h2 h3 (by simp [h4])))
      | rbcAdversary h =>
        cases h with
        | broadcastByz h1 h2 h3 =>
          exact rbc_prob_reachable_of_reachable
            (.single (RbcStep.broadcastByz h1 h2 h3))
    | troAdversary h =>
      simpa [troAdversaryDist, Function.comp_def] using
        rbc_prob_reachable_split st.1.2 (troProbLSem.transition_valid _ _ h)
    | troActivate | troVote | troPropose | troDeliver => exact .refl

theorem step_asks_reachable {st st' : J.State} (h : J.Step st st') :
    asksSem.Reachable st.1.1.asks st'.1.1.asks := by
  cases h with
  | addValidVote h1 h2 => exact J.rbcBase.step_asks_reachable (.addValidVote h1 h2)
  | propose h1 h2 => exact J.rbcBase.step_asks_reachable (.propose h1 h2)
  | «return» => exact .refl
  | ofLocal h he =>
    cases h with
    | base h =>
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
      exact J.rbcBase.step_asks_reachable (.ofLocal h he0)
    | troAdversary =>
      obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
      exact .refl
    | _ =>
      rw [List.mem_singleton.1 he]
      exact .refl

/-- In a valid state, the secret sharing functionality is in a valid state. -/
theorem asks_valid_of_valid {st : J.State} (h : J.sem.ValidState st) :
    asksSem.ValidState st.1.1.asks := by
  induction h with
  | init => exact .init
  | step _ hs ih => exact valid_reach_valid ih (J.step_asks_reachable hs)

end MvaImplWithRbcTro

variable [ConsensusParticipant] [ConsensusParticipantIsByz] [AsksConfig] [TroConfig]

/-- A refinement relation from `J` to the MVA specification, with the same obligations as
`MvaRefinement`. -/
structure MvaWithRbcTroRefinement (J : MvaImplWithRbcTro) where
  refine : J.State → MvaState → Prop
  refine_init : refine J.init MvaState.init
  refine_add_valid_vote : ∀ nid v st st_mva,
    J.sem.ValidState st → mvaSem.ValidState st_mva → refine st st_mva →
    nid ∈ participants → nodeIsByz nid = false →
    refine (J.doAddValidVote nid v st) (st_mva.addValidVote nid v)
  refine_propose : ∀ nid v st st_mva,
    J.sem.ValidState st → mvaSem.ValidState st_mva → refine st st_mva →
    nid ∈ participants → nodeIsByz nid = false →
    refine (J.doPropose nid v st)
      (if nid ∈ st_mva.proposals.map Prod.fst then st_mva else st_mva.propose nid v)
  refine_local : ∀ st st_mva D,
    J.sem.ValidState st → mvaSem.ValidState st_mva → refine st st_mva →
    J.LocalProbStep st D → RefinesLocalSteps refine st_mva D
  refine_try_return : ∀ nid v st st_mva,
    J.sem.ValidState st → mvaSem.ValidState st_mva → refine st st_mva →
    nid ∈ participants → nodeIsByz nid = false → J.tryReturn nid (J.node st nid) = some v →
    st_mva.value = some v ∧ (nid, v) ∈ st_mva.validVotes ∧
      refine (J.doReturn nid st) (st_mva.addReturn nid)

end MvaImplWithTRO

/-! ### Implementing TRO with a `TroImpl` -/

/-! In `withTro`, `J` and the TRO instances share the reliable broadcast and secret sharing
functionalities. Their identifiers (`RbcId`, `DealId`) are made disjoint by framing their tags as
the payloads of `withIcg`: the tags of `J` are framed by `protoFrame`, and the tags of the TRO
instance of round `r` by `instFrame r`. The outputs of the functionalities are routed back
accordingly (and discarded if their tag cannot be parsed). -/

/-- The identifier (`RbcId` or `DealId`) `x` of `J`. -/
def protoId (x : ℕ × ByteString) : ℕ × ByteString := (x.1, protoFrame x.2)

/-- The identifier (`RbcId` or `DealId`) `x` of the TRO instance of round `r`. -/
def troInstId (r : TroId) (x : ℕ × ByteString) : ℕ × ByteString := (x.1, instFrame r x.2)

namespace TroImpl

variable [ConsensusInputConfig] (T : TroImpl)

/-- The local state of node `nid` in the TRO instance of round `r`. -/
abbrev instOf (nid : ℕ) (w : Instances T.NodeState) (r : TroId) : T.NodeState :=
  w.inst (T.nodeInit nid) r

/-- Node `nid` calls `call` in each activated instance; the requests of round `r` are framed by
`frame r`. -/
def callAll {α β : Type} (call : ℕ → T.NodeState → T.NodeState × List α) (frame : TroId → α → β)
    (nid : ℕ) (w : Instances T.NodeState) : Instances T.NodeState × List β :=
  w.activated.foldl (fun p r =>
    let x := call nid (T.instOf nid p.1 r)
    (p.1.setInst r x.1, p.2 ++ x.2.map (frame r))) (w, [])

/-- Node `nid` votes, for each `(r, v)` in `reqs`, for `v` in the instance of round `r`, if it has
activated it (as `TroState.voteAll`). -/
def voteAll (nid : ℕ) (reqs : List (TroId × ConsensusVal)) (w : Instances T.NodeState) :
    Instances T.NodeState :=
  reqs.foldl (fun w q =>
    if q.1 ∈ w.activated then w.setInst q.1 (T.addValidVote nid q.2 (T.instOf nid w q.1))
    else w) w

/-- Node `nid` proposes, for each `(r, v)` in `reqs`, the value `v` in the instance of round `r`, if
it has activated it and not proposed in it yet (as `TroState.proposeAll`). -/
def proposeAll (nid : ℕ) (reqs : List (TroId × ConsensusVal)) (w : Instances T.NodeState) :
    Instances T.NodeState :=
  reqs.foldl (fun w q =>
    if q.1 ∈ w.activated ∧ T.hasProposed nid (T.instOf nid w q.1) = false then
      w.setInst q.1 (T.propose nid q.2 (T.instOf nid w q.1))
    else w) w

/-- Every activated instance of node `nid` takes a local step. -/
def localStepAll (nid : ℕ) (w : Instances T.NodeState) : Instances T.NodeState :=
  w.activated.foldl (fun w r => w.setInst r (T.localStep nid (T.instOf nid w r))) w

end TroImpl

namespace MvaImplWithRbcTro

variable [ConsensusInputConfig] (J : MvaImplWithRbcTro) (T : TroImpl)

/-- The local state of a node of `J.withTro T`: its state in `J`, and its states in the TRO
instances. -/
abbrev TroNodeState := J.NodeState × Instances T.NodeState

/-- A call of `J` and of the activated TRO instances to a functionality: the requests of `J` are
framed by `frameJ`, those of the instance of round `r` by `frameT r`. -/
def liftTroCall {α β : Type} (callJ : ℕ → J.NodeState → J.NodeState × List α) (frameJ : α → β)
    (callT : ℕ → T.NodeState → T.NodeState × List α) (frameT : TroId → α → β) (nid : ℕ)
    (s : J.TroNodeState T) : J.TroNodeState T × List β :=
  let r1 := callJ nid s.1
  let r2 := T.callAll callT frameT nid s.2
  ((r1.1, r2.1), r1.2.map frameJ ++ r2.2)

/-- A call of `J` alone to a functionality. -/
def liftCallJ {α : Type} (call : ℕ → J.NodeState → J.NodeState × List α) (nid : ℕ)
    (s : J.TroNodeState T) : J.TroNodeState T × List α :=
  let r := call nid s.1
  ((r.1, s.2), r.2)

/-- Route an output of a functionality with identifier `x` (`RbcId` or `DealId`): to the TRO
instance in its tag (handled by `fT`), or to `J` (handled by `fJ`), or discard it if its tag cannot
be parsed. -/
def routeId (nid : ℕ) (x : ℕ × ByteString) (fJ : ℕ × ByteString → J.NodeState → J.NodeState)
    (fT : ℕ × ByteString → T.NodeState → T.NodeState) (s : J.TroNodeState T) :
    J.TroNodeState T :=
  match instPayload x.2, protoPayload x.2 with
  | some (r, tag), _ => (s.1, s.2.setInst r (fT (x.1, tag) (T.instOf nid s.2 r)))
  | none, some tag => (fJ (x.1, tag) s.1, s.2)
  | none, none => s

/-- Activating TRO instances: `J` activates the instances of some rounds, and the ICG instances of
the same rounds are activated simultaneously. -/
def troIcgActivate (nid : ℕ) (s : J.TroNodeState T) : J.TroNodeState T × List IcgId :=
  let r := J.troActivate nid s.1
  ((r.1, s.2.activateAll r.2), r.2)

/-- Voting in ICG: `J` votes and proposes in the TRO instances, which then vote in their ICG
instances (the ICG instance `r` for the TRO instance of round `r`). -/
def troIcgVote (nid : ℕ) (s : J.TroNodeState T) : J.TroNodeState T × List (IcgId × ℕ) :=
  let r1 := J.troAddValidVote nid s.1
  let r2 := J.troPropose nid r1.1
  let w := T.proposeAll nid r2.2 (T.voteAll nid r1.2 s.2)
  let r3 := T.callAll T.icgVote (fun r j => (r, j)) nid w
  ((r2.1, r3.1), r3.2)

/-- Hand the outputs of the activated TRO instances to `J`: for each activated instance that can
deliver `out`, `J` handles `out`, and the instance is informed of its delivery. -/
def collectTroOutputs (nid : ℕ) (s : J.TroNodeState T) : J.TroNodeState T :=
  s.2.activated.foldl (fun p r =>
    match T.tryDeliver nid (T.instOf nid p.2 r) with
    | some out =>
      (J.troHandleDeliver nid r out p.1, p.2.setInst r (T.markDelivered nid (T.instOf nid p.2 r)))
    | none => p) s

/-- A local step of node `nid`: `J` takes a local step, then every activated TRO instance takes a
local step, and finally the outputs of the TRO instances are handed to `J`. -/
def troLocalStep (nid : ℕ) (s : J.TroNodeState T) : Dist (J.TroNodeState T) :=
  (J.localStep nid s.1).map fun e =>
    (J.collectTroOutputs T nid (e.1, T.localStepAll nid s.2), e.2)

theorem troLocalStep_valid (nid : ℕ) (s : J.TroNodeState T) :
    DistProbValid (J.troLocalStep T nid s) :=
  dist_prob_valid_map_fst (fun s1 => J.collectTroOutputs T nid (s1, T.localStepAll nid s.2))
    (J.localStep_valid nid s.1)

/-- The implementation of MVA with reliable broadcast and ICG obtained by implementing the TRO
functionality with `T`. The TRO instance of round `r` uses the ICG instance `r`. -/
@[reducible] def withTro : MvaImplWithRbcIcg where
  NodeState := J.TroNodeState T
  nodeInit nid := (J.nodeInit nid, Instances.init)
  addValidVote nid v s := (J.addValidVote nid v s.1, s.2)
  propose nid v s := (J.propose nid v s.1, s.2)
  handleMsg nid msg s := (J.handleMsg nid msg s.1, s.2)
  localStep := J.troLocalStep T
  localStep_valid := J.troLocalStep_valid T
  send := J.liftCallJ T J.send
  asksActivate := J.liftTroCall T J.asksActivate protoId T.asksActivate troInstId
  asksDeal := J.liftTroCall T J.asksDeal protoFrame T.asksDeal instFrame
  asksReconstruct := J.liftTroCall T J.asksReconstruct protoId T.asksReconstruct troInstId
  asksCallEval := J.liftTroCall T J.asksCallEval (fun e => (protoId e.1, e.2)) T.asksCallEval
    (fun r e => (troInstId r e.1, e.2))
  crhCallEval := J.liftCallJ T J.crhCallEval
  asksHandleDelivDeal nid d :=
    J.routeId T nid d (J.asksHandleDelivDeal nid) (T.asksHandleDelivDeal nid)
  asksHandleDelivEval nid e v :=
    J.routeId T nid e.1 (fun d => J.asksHandleDelivEval nid (d, e.2) v)
      (fun d => T.asksHandleDelivEval nid (d, e.2) v)
  crhHandleDelivEval nid str h s := (J.crhHandleDelivEval nid str h s.1, s.2)
  tryReturn nid s := J.tryReturn nid s.1
  markReturned nid s := (J.markReturned nid s.1, s.2)
  rbcActivate := J.liftTroCall T J.rbcActivate protoId T.rbcActivate troInstId
  rbcBroadcast := J.liftTroCall T J.rbcBroadcast (fun b => (protoFrame b.1, b.2)) T.rbcBroadcast
    (fun r b => (instFrame r b.1, b.2))
  rbcHandleDeliver nid i v :=
    J.routeId T nid i (fun i => J.rbcHandleDeliver nid i v) (fun i => T.rbcHandleDeliver nid i v)
  icgActivate := J.troIcgActivate T
  icgAddValidVote := J.troIcgVote T
  icgHandleOutput nid r out s :=
    (s.1, s.2.setInst r (T.icgHandleOutput nid out (T.instOf nid s.2 r)))

end MvaImplWithRbcTro

/-! ### Correctness of `withTro` -/

section TroProjection

/-! #### Owners of the identifiers of the shared functionalities

The identifiers of `J` and of the TRO instances in the shared functionalities are framed by
`ownerFrame`. A tag is owned by `J` (`none`) or the TRO instance of round `r` (`some r`) if it is
exactly the frame of some tag (`tagOwner`); other tags (which byzantine nodes may use) are owned by
nobody. -/

/-- The frame of the tags of owner `o`. -/
def ownerFrame : Option TroId → ByteString → ByteString
  | none, t => protoFrame t
  | some r, t => instFrame r t

/-- The identifier (`RbcId` or `DealId`) `x` of owner `o`. -/
def ownId (o : Option TroId) (x : ℕ × ByteString) : ℕ × ByteString := (x.1, ownerFrame o x.2)

theorem protoId_eq_ownId (x : ℕ × ByteString) : protoId x = ownId none x := rfl

theorem troInstId_eq_ownId (r : TroId) (x : ℕ × ByteString) : troInstId r x = ownId (some r) x :=
  rfl

/-- The owner of a tag, and the tag it frames. -/
def tagOwner : ByteString → Option (Option TroId × ByteString)
  | [] => some (none, [])
  | b :: t =>
    if b = 254 then
      match instPayload (b :: t) with
      | some (r, t') => if instFrame r t' = b :: t then some (some r, t') else none
      | none => none
    else if b = 255 then
      if protoFrame t = 255 :: t then some (none, t) else none
    else some (none, b :: t)

theorem tagOwner_ownerFrame (o : Option TroId) (t : ByteString) :
    tagOwner (ownerFrame o t) = some (o, t) := by
  cases o with
  | none =>
    cases t with
    | nil => simp [ownerFrame, protoFrame, tagOwner]
    | cons b r =>
      simp only [ownerFrame, protoFrame]
      split_ifs with h
      · simp [tagOwner, protoFrame, h]
      · have hb0 : b ≠ 254 := fun h0 => h (.inl h0)
        have hb1 : b ≠ 255 := fun h1 => h (.inr h1)
        simp [tagOwner, hb0, hb1]
  | some r =>
    have h := instPayload_instFrame r t
    simp only [ownerFrame, instFrame] at h ⊢
    simp [tagOwner, instFrame, h]

theorem ownerFrame_of_tagOwner {tag : ByteString} {o : Option TroId} {t : ByteString}
    (h : tagOwner tag = some (o, t)) : tag = ownerFrame o t := by
  match tag with
  | [] =>
    simp only [tagOwner, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | b :: rest =>
    simp only [tagOwner] at h
    split_ifs at h with hb0 hb1 he
    · split at h
      · split_ifs at h with he'
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact he'.symm
      · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [hb1]
      exact he.symm
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [ownerFrame, protoFrame, hb0, hb1]

theorem ownerFrame_inj {o o' : Option TroId} {t t' : ByteString}
    (h : ownerFrame o t = ownerFrame o' t') : o = o' ∧ t = t' := by
  have := tagOwner_ownerFrame o t
  rw [h, tagOwner_ownerFrame] at this
  simp only [Option.some.injEq, Prod.mk.injEq] at this
  exact ⟨this.1.symm, this.2.symm⟩

theorem ownId_inj {o o' : Option TroId} {x x' : ℕ × ByteString} (h : ownId o x = ownId o' x') :
    o = o' ∧ x = x' := by
  simp only [ownId, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := ownerFrame_inj h.2
  exact ⟨h1, Prod.ext h.1 h2⟩

/-- The tag framed by `tag` for owner `o`, if any. -/
def unownTag (o : Option TroId) (tag : ByteString) : Option ByteString :=
  match tagOwner tag with
  | some (o', t) => if o' = o then some t else none
  | none => none

/-- The identifier framed by `y` for owner `o`, if any. -/
def unown (o : Option TroId) (y : ℕ × ByteString) : Option (ℕ × ByteString) :=
  (unownTag o y.2).map (y.1, ·)

theorem unownTag_ownerFrame (o o' : Option TroId) (t : ByteString) :
    unownTag o (ownerFrame o' t) = if o' = o then some t else none := by
  simp [unownTag, tagOwner_ownerFrame]

theorem unown_ownId (o o' : Option TroId) (x : ℕ × ByteString) :
    unown o (ownId o' x) = if o' = o then some x else none := by
  simp only [unown, ownId, unownTag_ownerFrame]
  split_ifs <;> simp

theorem eq_of_unownTag {o : Option TroId} {tag t : ByteString} (h : unownTag o tag = some t) :
    tag = ownerFrame o t := by
  simp only [unownTag] at h
  split at h
  · rename_i o' t' ht
    split_ifs at h with ho
    cases h
    subst ho
    exact ownerFrame_of_tagOwner ht
  · cases h

theorem ne_of_unownTag {o : Option TroId} {tag : ByteString} (h : unownTag o tag = none)
    (t : ByteString) : ownerFrame o t ≠ tag := by
  rintro rfl
  rw [unownTag_ownerFrame, ite_eq_left rfl] at h
  cases h

theorem eq_of_unown {o : Option TroId} {y x : ℕ × ByteString} (h : unown o y = some x) :
    y = ownId o x := by
  simp only [unown, Option.map_eq_some_iff] at h
  obtain ⟨t, ht, rfl⟩ := h
  simp [ownId, ← eq_of_unownTag ht]

theorem ne_of_unown {o : Option TroId} {y : ℕ × ByteString} (h : unown o y = none)
    (x : ℕ × ByteString) : ownId o x ≠ y := by
  rintro rfl
  rw [unown_ownId, ite_eq_left rfl] at h
  cases h

/-! #### Relations between the states of a functionality seen by an owner and the shared state -/

/-- The secret sharing state `small` of owner `o` is the part of the shared state `big` with the
identifiers of `o`. -/
structure AsksRel (o : Option TroId) (small big : AsksState) : Prop where
  act : ∀ n d, (n, d) ∈ small.activations ↔ (n, ownId o d) ∈ big.activations
  deals : ∀ d, d ∈ small.deals ↔ ownId o d ∈ big.deals
  delivDeals : ∀ n d, (n, d) ∈ small.delivDeals ↔ (n, ownId o d) ∈ big.delivDeals
  recons : ∀ n d, (n, d) ∈ small.recons ↔ (n, ownId o d) ∈ big.recons
  evalCalls : ∀ n d x, (n, (d, x)) ∈ small.evalCalls ↔ (n, (ownId o d, x)) ∈ big.evalCalls
  evals : ∀ d x, small.evalOf (d, x) = big.evalOf (ownId o d, x)
  evalDelivs : ∀ n d x, (n, (d, x)) ∈ small.evalDelivs ↔ (n, (ownId o d, x)) ∈ big.evalDelivs

/-- The reliable broadcast state `small` of owner `o` is the part of the shared state `big` with
the identifiers of `o`. -/
structure RbcRel (o : Option TroId) (small big : RbcState) : Prop where
  act : ∀ n i, (n, i) ∈ small.activations ↔ (n, ownId o i) ∈ big.activations
  value : ∀ i, small.valueOf i = big.valueOf (ownId o i)
  delivs : ∀ n i, (n, i) ∈ small.delivs ↔ (n, ownId o i) ∈ big.delivs

theorem mem_cons_ownId {α : Type} {o : Option TroId} {a n : α} {y : ℕ × ByteString}
    {L : List (α × (ℕ × ByteString))} (x : ℕ × ByteString) :
    (n, ownId o x) ∈ (a, y) :: L ↔
      (n = a ∧ unown o y = some x) ∨ (n, ownId o x) ∈ L := by
  simp only [List.mem_cons, Prod.mk.injEq]
  constructor
  · rintro (⟨rfl, rfl⟩ | h)
    · exact .inl ⟨rfl, by rw [unown_ownId, ite_eq_left rfl]⟩
    · exact .inr h
  · rintro (⟨rfl, h⟩ | h)
    · exact .inl ⟨rfl, (eq_of_unown h).symm⟩
    · exact .inr h

theorem ownId_eq_iff {o o' : Option TroId} {x x' : ℕ × ByteString} :
    ownId o x = ownId o' x' ↔ o = o' ∧ x = x' :=
  ⟨ownId_inj, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩

theorem ownId_ne_of_unown {o : Option TroId} {y : ℕ × ByteString} (h : unown o y = none) :
    ∀ x, (ownId o x = y) = False := fun x => eq_false (ne_of_unown h x)

namespace AsksRel

variable {o : Option TroId} {small big : AsksState}

theorem activate_own (h : AsksRel o small big) (nid : ℕ) (x : DealId) :
    AsksRel o (small.activate nid x) (big.activate nid (ownId o x)) :=
  ⟨fun n d => by simp [AsksState.activate, h.act, ownId_eq_iff], h.deals, h.delivDeals, h.recons,
    h.evalCalls, h.evals, h.evalDelivs⟩

theorem activate_other (h : AsksRel o small big) (nid : ℕ) {y : DealId} (hy : unown o y = none) :
    AsksRel o small (big.activate nid y) :=
  ⟨fun n d => by simp [AsksState.activate, h.act, ownId_ne_of_unown hy], h.deals, h.delivDeals,
    h.recons, h.evalCalls, h.evals, h.evalDelivs⟩

theorem deal_own (h : AsksRel o small big) (x : DealId) :
    AsksRel o (small.deal x) (big.deal (ownId o x)) :=
  ⟨h.act, fun d => by simp [AsksState.deal, h.deals, ownId_eq_iff], h.delivDeals, h.recons,
    h.evalCalls, h.evals, h.evalDelivs⟩

theorem deal_other (h : AsksRel o small big) {y : DealId} (hy : unown o y = none) :
    AsksRel o small (big.deal y) :=
  ⟨h.act, fun d => by simp [AsksState.deal, h.deals, ownId_ne_of_unown hy], h.delivDeals,
    h.recons, h.evalCalls, h.evals, h.evalDelivs⟩

theorem dealByz_own (h : AsksRel o small big) (x : DealId) (vmap : Finmap fun _ : ByteString => ℕ) :
    AsksRel o (small.dealByz x vmap) (big.dealByz (ownId o x) vmap) := by
  refine ⟨h.act, fun d => ?_, h.delivDeals, h.recons, h.evalCalls, fun d e => ?_, h.evalDelivs⟩
  · simp [AsksState.dealByz, h.deals, ownId_eq_iff]
  · rw [AsksState.evalOf_dealByz, AsksState.evalOf_dealByz]
    simp only [ownId_eq_iff, true_and]
    split_ifs
    · rfl
    · exact h.evals d e

theorem dealByz_other (h : AsksRel o small big) {y : DealId} (hy : unown o y = none)
    (vmap : Finmap fun _ : ByteString => ℕ) : AsksRel o small (big.dealByz y vmap) := by
  refine ⟨h.act, fun d => ?_, h.delivDeals, h.recons, h.evalCalls, fun d e => ?_, h.evalDelivs⟩
  · simp [AsksState.dealByz, h.deals, ownId_ne_of_unown hy]
  · rw [AsksState.evalOf_dealByz, ite_eq_right (ne_of_unown hy d)]
    exact h.evals d e

theorem delivDeal_own (h : AsksRel o small big) (nid : ℕ) (x : DealId) :
    AsksRel o (small.delivDeal nid x) (big.delivDeal nid (ownId o x)) :=
  ⟨h.act, h.deals, fun n d => by simp [AsksState.delivDeal, h.delivDeals, ownId_eq_iff], h.recons,
    h.evalCalls, h.evals, h.evalDelivs⟩

theorem delivDeal_other (h : AsksRel o small big) (nid : ℕ) {y : DealId}
    (hy : unown o y = none) : AsksRel o small (big.delivDeal nid y) :=
  ⟨h.act, h.deals, fun n d => by simp [AsksState.delivDeal, h.delivDeals, ownId_ne_of_unown hy],
    h.recons, h.evalCalls, h.evals, h.evalDelivs⟩

theorem reconstruct_own (h : AsksRel o small big) (nid : ℕ) (x : DealId) :
    AsksRel o (small.reconstruct nid x) (big.reconstruct nid (ownId o x)) :=
  ⟨h.act, h.deals, h.delivDeals, fun n d => by simp [AsksState.reconstruct, h.recons, ownId_eq_iff],
    h.evalCalls, h.evals, h.evalDelivs⟩

theorem reconstruct_other (h : AsksRel o small big) (nid : ℕ) {y : DealId}
    (hy : unown o y = none) : AsksRel o small (big.reconstruct nid y) :=
  ⟨h.act, h.deals, h.delivDeals,
    fun n d => by simp [AsksState.reconstruct, h.recons, ownId_ne_of_unown hy], h.evalCalls,
    h.evals, h.evalDelivs⟩

theorem callEval_own (h : AsksRel o small big) (nid : ℕ) (x : DealId) (data : ByteString) :
    AsksRel o (small.callEval nid (x, data)) (big.callEval nid (ownId o x, data)) :=
  ⟨h.act, h.deals, h.delivDeals, h.recons,
    fun n d e => by simp [AsksState.callEval, h.evalCalls, ownId_eq_iff], h.evals, h.evalDelivs⟩

theorem callEval_other (h : AsksRel o small big) (nid : ℕ) {y : EvalId}
    (hy : unown o y.1 = none) : AsksRel o small (big.callEval nid y) :=
  ⟨h.act, h.deals, h.delivDeals, h.recons, fun n d e => by
    obtain ⟨y1, y2⟩ := y
    simp only at hy
    simp [AsksState.callEval, h.evalCalls, ownId_ne_of_unown hy], h.evals, h.evalDelivs⟩

theorem reveal_own (h : AsksRel o small big) (x : DealId) (data : ByteString) (val : ℕ) :
    AsksRel o (small.reveal (x, data) val) (big.reveal (ownId o x, data) val) := by
  refine ⟨h.act, h.deals, h.delivDeals, h.recons, h.evalCalls, fun d e => ?_, h.evalDelivs⟩
  rw [AsksState.evalOf_reveal, AsksState.evalOf_reveal]
  simp only [Prod.mk.injEq, ownId_eq_iff, true_and]
  split_ifs
  · rfl
  · exact h.evals d e

theorem reveal_other (h : AsksRel o small big) {y : EvalId} (hy : unown o y.1 = none)
    (val : ℕ) : AsksRel o small (big.reveal y val) := by
  refine ⟨h.act, h.deals, h.delivDeals, h.recons, h.evalCalls, fun d e => ?_, h.evalDelivs⟩
  rw [AsksState.evalOf_reveal, ite_eq_right fun he => ne_of_unown hy d (congrArg Prod.fst he)]
  exact h.evals d e

theorem delivEval_own (h : AsksRel o small big) (nid : ℕ) (x : DealId) (data : ByteString) :
    AsksRel o (small.delivEval nid (x, data)) (big.delivEval nid (ownId o x, data)) :=
  ⟨h.act, h.deals, h.delivDeals, h.recons, h.evalCalls, h.evals,
    fun n d e => by simp [AsksState.delivEval, h.evalDelivs, ownId_eq_iff]⟩

theorem delivEval_other (h : AsksRel o small big) (nid : ℕ) {y : EvalId}
    (hy : unown o y.1 = none) : AsksRel o small (big.delivEval nid y) :=
  ⟨h.act, h.deals, h.delivDeals, h.recons, h.evalCalls, h.evals, fun n d e => by
    obtain ⟨y1, y2⟩ := y
    simp only at hy
    simp [AsksState.delivEval, h.evalDelivs, ownId_ne_of_unown hy]⟩

/-! Batched requests: the owner `o` makes the requests with its identifiers. -/

theorem activateAll (nid : ℕ) (L : List DealId) :
    ∀ {small big : AsksState}, AsksRel o small big →
      AsksRel o (small.activateAll nid (L.filterMap (unown o))) (big.activateAll nid L) := by
  induction L with
  | nil => exact fun h => h
  | cons y L ih =>
    intro small big h
    simp only [AsksState.activateAll, List.foldl_cons, List.filterMap_cons] at ih ⊢
    cases hu : unown o y with
    | none => exact ih (h.activate_other nid hu)
    | some x =>
      rw [eq_of_unown hu]
      exact ih (h.activate_own nid x)

theorem dealAll (nid : ℕ) (L : List ByteString) :
    ∀ {small big : AsksState}, AsksRel o small big →
      AsksRel o (small.dealAll nid (L.filterMap (unownTag o))) (big.dealAll nid L) := by
  induction L with
  | nil => exact fun h => h
  | cons tag L ih =>
    intro small big h
    simp only [AsksState.dealAll, List.foldl_cons, List.filterMap_cons] at ih ⊢
    cases hu : unownTag o tag with
    | none =>
      have hy : unown o (nid, tag) = none := by simp [unown, hu]
      split_ifs
      · exact ih (h.deal_other hy)
      · exact ih h
    | some t =>
      have ht := eq_of_unownTag hu
      subst ht
      simp only [List.foldl_cons]
      have hc : ((nid, (nid, ownerFrame o t)) ∈ big.activations ∧
          (nid, ownerFrame o t) ∉ big.deals) ↔
          ((nid, (nid, t)) ∈ small.activations ∧ (nid, t) ∉ small.deals) := by
        rw [h.act, h.deals]
        rfl
      by_cases hcs : (nid, (nid, t)) ∈ small.activations ∧ (nid, t) ∉ small.deals
      · rw [ite_eq_left (hc.2 hcs), ite_eq_left hcs]
        exact ih (h.deal_own (nid, t))
      · rw [ite_eq_right (mt hc.1 hcs), ite_eq_right hcs]
        exact ih h

theorem reconstructAll (nid : ℕ) (L : List DealId) :
    ∀ {small big : AsksState}, AsksRel o small big →
      AsksRel o (small.reconstructAll nid (L.filterMap (unown o))) (big.reconstructAll nid L) := by
  induction L with
  | nil => exact fun h => h
  | cons y L ih =>
    intro small big h
    simp only [AsksState.reconstructAll, List.foldl_cons, List.filterMap_cons] at ih ⊢
    cases hu : unown o y with
    | none =>
      split_ifs
      · exact ih (h.reconstruct_other nid hu)
      · exact ih h
    | some x =>
      have hy := eq_of_unown hu
      subst hy
      simp only [List.foldl_cons]
      have hc : ((nid, ownId o x) ∈ big.activations ∧ (nid, ownId o x) ∈ big.delivDeals) ↔
          ((nid, x) ∈ small.activations ∧ (nid, x) ∈ small.delivDeals) := by
        rw [h.act, h.delivDeals]
      by_cases hcs : (nid, x) ∈ small.activations ∧ (nid, x) ∈ small.delivDeals
      · rw [ite_eq_left (hc.2 hcs), ite_eq_left hcs]
        exact ih (h.reconstruct_own nid x)
      · rw [ite_eq_right (mt hc.1 hcs), ite_eq_right hcs]
        exact ih h

/-- The evaluation request framed by `e` for owner `o`, if any. -/
def unownE (o : Option TroId) (e : EvalId) : Option EvalId := (unown o e.1).map (·, e.2)

theorem callEvalAll (nid : ℕ) (L : List EvalId) :
    ∀ {small big : AsksState}, AsksRel o small big →
      AsksRel o (small.callEvalAll nid (L.filterMap (unownE o))) (big.callEvalAll nid L) := by
  induction L with
  | nil => exact fun h => h
  | cons e L ih =>
    intro small big h
    simp only [AsksState.callEvalAll, List.foldl_cons, List.filterMap_cons] at ih ⊢
    cases hu : unown o e.1 with
    | none =>
      have hE : unownE o e = none := by simp [unownE, hu]
      rw [hE]
      split_ifs
      · exact ih (h.callEval_other nid hu)
      · exact ih h
    | some x =>
      have hE : unownE o e = some (x, e.2) := by simp [unownE, hu]
      rw [hE]
      obtain ⟨e1, e2⟩ := e
      have hy := eq_of_unown hu
      simp only at hy
      subst hy
      simp only [List.foldl_cons]
      by_cases hcs : (nid, x) ∈ small.recons
      · rw [ite_eq_left ((h.recons nid x).1 hcs), ite_eq_left hcs]
        exact ih (h.callEval_own nid x e2)
      · rw [ite_eq_right (mt (h.recons nid x).2 hcs), ite_eq_right hcs]
        exact ih h

end AsksRel

namespace RbcRel

variable {o : Option TroId} {small big : RbcState}

theorem activate_own (h : RbcRel o small big) (nid : ℕ) (x : RbcId) :
    RbcRel o (small.activate nid x) (big.activate nid (ownId o x)) :=
  ⟨fun n i => by simp [RbcState.activate, h.act, ownId_eq_iff], h.value, h.delivs⟩

theorem activate_other (h : RbcRel o small big) (nid : ℕ) {y : RbcId} (hy : unown o y = none) :
    RbcRel o small (big.activate nid y) :=
  ⟨fun n i => by simp [RbcState.activate, h.act, ownId_ne_of_unown hy], h.value, h.delivs⟩

theorem broadcast_own (h : RbcRel o small big) (x : RbcId) (v : ByteString) :
    RbcRel o (small.broadcast x v) (big.broadcast (ownId o x) v) := by
  refine ⟨h.act, fun i => ?_, h.delivs⟩
  rw [RbcState.valueOf_broadcast, RbcState.valueOf_broadcast]
  simp only [ownId_eq_iff, true_and]
  split_ifs
  · rfl
  · exact h.value i

theorem broadcast_other (h : RbcRel o small big) {y : RbcId} (hy : unown o y = none)
    (v : ByteString) : RbcRel o small (big.broadcast y v) := by
  refine ⟨h.act, fun i => ?_, h.delivs⟩
  rw [RbcState.valueOf_broadcast, ite_eq_right (ne_of_unown hy i)]
  exact h.value i

theorem deliver_own (h : RbcRel o small big) (nid : ℕ) (x : RbcId) :
    RbcRel o (small.deliver nid x) (big.deliver nid (ownId o x)) :=
  ⟨h.act, h.value, fun n i => by simp [RbcState.deliver, h.delivs, ownId_eq_iff]⟩

theorem deliver_other (h : RbcRel o small big) (nid : ℕ) {y : RbcId} (hy : unown o y = none) :
    RbcRel o small (big.deliver nid y) :=
  ⟨h.act, h.value, fun n i => by simp [RbcState.deliver, h.delivs, ownId_ne_of_unown hy]⟩

theorem activateAll (nid : ℕ) (L : List RbcId) :
    ∀ {small big : RbcState}, RbcRel o small big →
      RbcRel o (small.activateAll nid (L.filterMap (unown o))) (big.activateAll nid L) := by
  induction L with
  | nil => exact fun h => h
  | cons y L ih =>
    intro small big h
    simp only [RbcState.activateAll, List.foldl_cons, List.filterMap_cons] at ih ⊢
    cases hu : unown o y with
    | none => exact ih (h.activate_other nid hu)
    | some x =>
      rw [eq_of_unown hu]
      exact ih (h.activate_own nid x)

/-- The broadcast request framed by `b` for owner `o`, if any. -/
def unownB (o : Option TroId) (b : ByteString × ByteString) : Option (ByteString × ByteString) :=
  (unownTag o b.1).map (·, b.2)

theorem broadcastAll (nid : ℕ) (L : List (ByteString × ByteString)) :
    ∀ {small big : RbcState}, RbcRel o small big →
      RbcRel o (small.broadcastAll nid (L.filterMap (unownB o))) (big.broadcastAll nid L) := by
  induction L with
  | nil => exact fun h => h
  | cons b L ih =>
    intro small big h
    simp only [RbcState.broadcastAll, List.foldl_cons, List.filterMap_cons] at ih ⊢
    cases hu : unownTag o b.1 with
    | none =>
      have hB : unownB o b = none := by simp [unownB, hu]
      have hy : unown o (nid, b.1) = none := by simp [unown, hu]
      rw [hB]
      split_ifs
      · exact ih (h.broadcast_other hy _)
      · exact ih h
    | some t =>
      have hB : unownB o b = some (t, b.2) := by simp [unownB, hu]
      rw [hB]
      obtain ⟨b1, b2⟩ := b
      have ht := eq_of_unownTag hu
      simp only at ht
      subst ht
      simp only [List.foldl_cons]
      have hc : ((nid, (nid, ownerFrame o t)) ∈ big.activations ∧
          big.valueOf (nid, ownerFrame o t) = none) ↔
          ((nid, (nid, t)) ∈ small.activations ∧ small.valueOf (nid, t) = none) := by
        rw [h.act, h.value]
        rfl
      by_cases hcs : (nid, (nid, t)) ∈ small.activations ∧ small.valueOf (nid, t) = none
      · rw [ite_eq_left (hc.2 hcs), ite_eq_left hcs]
        exact ih (h.broadcast_own (nid, t) b2)
      · rw [ite_eq_right (mt hc.1 hcs), ite_eq_right hcs]
        exact ih h

end RbcRel

theorem mvaProbLSem_single [ConsensusInputConfig] [ConsensusParticipant]
    [ConsensusParticipantIsByz] : ∀ s d, mvaProbLSem.transition s d → ∃ s', d = [(s', 1)] := by
  intro s d h
  cases h <;> exact ⟨_, rfl⟩

/-! #### Lifting steps of the TRO functionality to local steps of `J` -/

open Byzantine

namespace MvaImplWithRbcTro

variable [ConsensusInputConfig] [ConsensusParticipant] [ConsensusNodeAssump] [ConsensusCommittee]
  [AsksConfig] [TroConfig]

/-- The local probabilistic steps of `J`, as a probabilistic semantics. -/
def localProbSem (J : MvaImplWithRbcTro) : ProbSemantics J.sem where
  transition := J.LocalProbStep
  transition_valid _ _ h := J.localProbStep_valid h
  transition_reachable _ _ h _ he := .single (Step.ofLocal h he)

variable {J : MvaImplWithRbcTro}

omit [ConsensusCommittee] in
theorem reach_step {a : J.State} {D : Dist J.State} (h : J.LocalProbStep a D) :
    J.localProbSem.Reachable [(a, 1)] D := by
  have := ProbSemantics.Step.action (P := J.localProbSem) (d := [(a, 1)]) (d1 := []) (d2 := [])
    (s := (a, 1)) rfl h
  simpa using Relation.ReflTransGen.single this

/-- The relation between a state of instance `r` of the TRO functionality and a state of `J` in
which instance `r` is in that state, and which agrees with `stJ` otherwise. -/
def TroAt (stJ : J.State) (r : TroId) (x : TroInst) (y : J.State) : Prop :=
  y.1 = stJ.1 ∧ y.2.activations = stJ.2.activations ∧ y.2.inst r = x ∧
    ∀ r', r' ≠ r → y.2.inst r' = stJ.2.inst r'

omit [ConsensusCommittee] in
/-- Local steps of instance `r` of the TRO functionality are local steps of `J`. -/
theorem tro_lift {stJ : J.State} {r : TroId} {D' : Dist TroInst}
    (h : troInstProbLSem.Reachable [(stJ.2.inst r, 1)] D') :
    ∃ DJ, J.localProbSem.Reachable [(stJ, 1)] DJ ∧
      List.Forall₂ (fun x y => TroAt stJ r x.1 y.1 ∧ x.2 = y.2) D' DJ :=
  ProbSemantics.reachable_sim troInstProbLSem J.localProbSem (TroAt stJ r)
    (fun x sj dx hG hx => by
      obtain ⟨g1, g2, g3, g4⟩ := hG
      refine ⟨J.troAdversaryDist (dx.map fun e => (sj.2.update r e.1, e.2)) sj,
        reach_step (LocalProbStep.troAdversary (TroState.ProbLStep.inst (g3 ▸ hx))), ?_⟩
      simp only [troAdversaryDist, List.map_map]
      refine List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun e _ => ⟨⟨g1, g2, ?_, ?_⟩, rfl⟩)
      · exact TroState.inst_update_eq _ _ _
      · intro r' hr'
        simp only [Function.comp_apply]
        rw [TroState.inst_update_ne _ _ _ _ hr', g4 r' hr'])
    h (.cons ⟨⟨rfl, rfl, rfl, fun _ _ => rfl⟩, rfl⟩ .nil)

variable {T : TroImpl} (RT : TroRefinement T)

/-- A local step of the implementation `T` of instance `r` of TRO, refined by `RT`, is simulated by
local steps of `J` (up to a permutation of the outcomes). -/
theorem tro_inst_step {stJ : J.State} (hv : J.sem.ValidState stJ) {r : TroId} {σr : T.State}
    (hσ : T.sem.ValidState σr) (hr : RT.refine σr (stJ.2.inst r)) {DT : Dist T.State}
    (hstep : T.LocalProbStep σr DT) :
    ∃ DJ0 DJ, J.localProbSem.Reachable [(stJ, 1)] DJ0 ∧ DJ0.Perm DJ ∧
      List.Forall₂ (fun t y => ((y.1.1 = stJ.1 ∧ y.1.2.activations = stJ.2.activations ∧
        ∀ r', r' ≠ r → y.1.2.inst r' = stJ.2.inst r') ∧ RT.refine t.1 (y.1.2.inst r) ∧
        T.sem.ValidState t.1 ∧ J.sem.ValidState y.1) ∧ t.2 = y.2) DT DJ := by
  obtain ⟨D', D'', hreach, hperm, hcoup⟩ := RT.refine_local σr (stJ.2.inst r) DT hσ
    (tro_state_valid_inst (J.tro_valid_of_valid hv) r) hr hstep
  have hF := (troJointCoupling_iff_forall₂ _ _ _).1 hcoup
  obtain ⟨DJ0, hJ, hG⟩ := tro_lift hreach
  obtain ⟨DJ, hp, hG'⟩ := forall₂_perm_left hG hperm
  refine ⟨DJ0, DJ, hJ, hp, ?_⟩
  have hc := hF.trans_mem hG' fun a b c _ hab hbc =>
    (⟨hbc.1.1, hbc.1.2.1, hbc.1.2.2.2, hbc.1.2.2.1 ▸ hab.1⟩ : _ ∧ _ ∧ _ ∧ _)
  refine forall₂_imp_mem (hF.trans_mem hG' fun a b c _ hab hbc =>
    (⟨⟨hbc.1.1, hbc.1.2.1, hbc.1.2.2.2⟩, hbc.1.2.2.1 ▸ hab.1, hab.2.trans hbc.2⟩ :
      (_ ∧ _ ∧ _) ∧ _ ∧ _)) fun a ha c hc' hac => ⟨⟨hac.1, hac.2.1, ?_, ?_⟩, hac.2.2⟩
  · exact .step hσ (TroImpl.Step.ofLocal hstep ha)
  · exact valid_reach_valid hv
      (ProbSemantics.reachable_dist_single_root hJ _ (hp.mem_iff.2 hc'))

/-- A deterministic local step of the implementation of instance `r`. -/
theorem tro_inst_det {stJ : J.State} (hv : J.sem.ValidState stJ) {r : TroId} {σr σr' : T.State}
    (hσ : T.sem.ValidState σr) (hr : RT.refine σr (stJ.2.inst r))
    (hstep : T.LocalProbStep σr [(σr', 1)]) :
    ∃ stJ', J.localProbSem.Reachable [(stJ, 1)] [(stJ', 1)] ∧ stJ'.1 = stJ.1 ∧
      stJ'.2.activations = stJ.2.activations ∧ (∀ r', r' ≠ r → stJ'.2.inst r' = stJ.2.inst r') ∧
      RT.refine σr' (stJ'.2.inst r) ∧ T.sem.ValidState σr' ∧ J.sem.ValidState stJ' := by
  obtain ⟨DJ0, DJ, hJ, hp, hF⟩ := tro_inst_step RT hv hσ hr hstep
  cases hF with
  | @cons a b _ _ hab hrest =>
    cases hrest
    obtain ⟨y, q⟩ := b
    obtain ⟨⟨⟨h1, h2, h3⟩, h4, h5, h6⟩, hq⟩ := hab
    simp only at hq h1 h2 h3 h4 h5 h6
    subst hq
    rw [List.perm_singleton] at hp
    subst hp
    exact ⟨y, hJ, h1, h2, h3, h4, h5, h6⟩

/-- Deterministic local steps `F r` of the implementations of the instances `l`. -/
theorem tro_fold (F : TroId → T.State → T.State) (hF : ∀ r σr, T.LocalProbStep σr [(F r σr, 1)])
    (l : List TroId) (hnd : l.Nodup) :
    ∀ (stJ : J.State) (σ : TroId → T.State), J.sem.ValidState stJ →
      (∀ r, T.sem.ValidState (σ r) ∧ RT.refine (σ r) (stJ.2.inst r)) →
      ∃ (stJ' : J.State) (σ' : TroId → T.State),
        J.localProbSem.Reachable [(stJ, 1)] [(stJ', 1)] ∧ stJ'.1 = stJ.1 ∧
        stJ'.2.activations = stJ.2.activations ∧
        (∀ r, σ' r = if r ∈ l then F r (σ r) else σ r) ∧
        (∀ r, T.sem.ValidState (σ' r) ∧ RT.refine (σ' r) (stJ'.2.inst r)) ∧
        J.sem.ValidState stJ' := by
  induction l with
  | nil => exact fun stJ σ hv hσ => ⟨stJ, σ, .refl, rfl, rfl, fun _ => rfl, hσ, hv⟩
  | cons r l ih =>
    intro stJ σ hv hσ
    obtain ⟨hrl, hnd'⟩ := List.nodup_cons.1 hnd
    obtain ⟨stJ1, hr1, h1, h2, h3, h4, h5, hv1⟩ :=
      tro_inst_det RT hv (hσ r).1 (hσ r).2 (hF r (σ r))
    set σ1 := Function.update σ r (F r (σ r))
    have hσ1 : ∀ r', T.sem.ValidState (σ1 r') ∧ RT.refine (σ1 r') (stJ1.2.inst r') := by
      intro r'
      by_cases hr' : r' = r
      · subst hr'
        simp only [σ1, Function.update_self]
        exact ⟨h5, h4⟩
      · simp only [σ1, Function.update_of_ne hr']
        rw [h3 r' hr']
        exact hσ r'
    obtain ⟨stJ2, σ2, hr2, g1, g2, g3, g4, hv2⟩ := ih hnd' stJ1 σ1 hv1 hσ1
    refine ⟨stJ2, σ2, hr1.trans hr2, g1.trans h1, g2.trans h2, fun r' => ?_, g4, hv2⟩
    rw [g3 r']
    by_cases hr' : r' = r
    · subst hr'
      simp [σ1, hrl]
    · simp [σ1, hr']

end MvaImplWithRbcTro

namespace MvaWithRbcTroRefinement

open MvaImplWithRbcTro

variable [ConsensusInputConfig] [ConsensusParticipant] [ConsensusNodeAssump] [ConsensusCommittee]
  [AsksConfig] [TroConfig] {J : MvaImplWithRbcTro} (R : MvaWithRbcTroRefinement J)

omit [ConsensusCommittee] in
/-- Every distribution reachable by local steps of `J` refines zero or more local steps of MVA. -/
theorem refines_of_reach {stJ : J.State} {m : MvaState} (hv : J.sem.ValidState stJ)
    (hm : mvaSem.ValidState m) (hr : R.refine stJ m) {DJ : Dist J.State}
    (hreach : J.localProbSem.Reachable [(stJ, 1)] DJ) :
    ∃ D', mvaProbLSem.Reachable [(m, 1)] D' ∧
      List.Forall₂ (fun e e' => (J.sem.ValidState e.1 ∧ mvaSem.ValidState e'.1 ∧
        R.refine e.1 e'.1) ∧ e.2 = e'.2) DJ D' := by
  refine ProbSemantics.reachable_sim J.localProbSem mvaProbLSem
    (fun a b => J.sem.ValidState a ∧ mvaSem.ValidState b ∧ R.refine a b)
    (fun a b da hG hstep => ?_) hreach (.cons ⟨⟨hv, hm, hr⟩, rfl⟩ .nil)
  obtain ⟨va, vb, rab⟩ := hG
  obtain ⟨D', hD', hF⟩ := R.refine_local a b da va vb rab hstep
  refine ⟨D', hD', forall₂_imp_mem hF fun x hx y hy hxy => ⟨⟨?_, ?_, hxy.1⟩, hxy.2⟩⟩
  · exact .step va (Step.ofLocal hstep hx)
  · exact valid_reach_valid vb (ProbSemantics.reachable_dist_single_root hD' _ hy)

omit [ConsensusCommittee] in
/-- A distribution reachable by local steps of `J`, up to a permutation, refines zero or more local
steps of MVA. -/
theorem refines_of_reach_perm {stJ : J.State} {m : MvaState} (hv : J.sem.ValidState stJ)
    (hm : mvaSem.ValidState m) (hr : R.refine stJ m) {DJ0 DJ : Dist J.State}
    (hreach : J.localProbSem.Reachable [(stJ, 1)] DJ0) (hp : DJ0.Perm DJ) :
    ∃ D', mvaProbLSem.Reachable [(m, 1)] D' ∧
      List.Forall₂ (fun e e' => (J.sem.ValidState e.1 ∧ mvaSem.ValidState e'.1 ∧
        R.refine e.1 e'.1) ∧ e.2 = e'.2) DJ D' := by
  obtain ⟨D0, hD0, hF0⟩ := R.refines_of_reach hv hm hr hreach
  obtain ⟨D', hp', hF'⟩ := forall₂_perm_left hF0 hp
  exact ⟨D', mvaProbLSem.reachable_perm mvaProbLSem_single hD0 hp', hF'⟩

end MvaWithRbcTroRefinement

/-! #### The handlers of `withTro` on the instances -/

theorem map_filterMap {α β : Type} (L : List α) (frame : α → β) (u : β → Option α)
    (hu : ∀ x, u (frame x) = some x) : (L.map frame).filterMap u = L := by
  induction L with
  | nil => rfl
  | cons x L ih => simp [hu, ih]

theorem map_filterMap_nil {α β γ : Type} (L : List α) (frame : α → β) (u : β → Option γ)
    (hu : ∀ x, u (frame x) = none) : (L.map frame).filterMap u = [] := by
  induction L with
  | nil => rfl
  | cons x L ih => simp [hu, ih]

theorem flatMap_filterMap {α β : Type} (l : List TroId) (hnd : l.Nodup) (g : TroId → List α)
    (frame : TroId → α → β) (u : β → Option α) (r0 : TroId)
    (hu : ∀ r x, u (frame r x) = if r = r0 then some x else none) :
    (l.flatMap fun r => (g r).map (frame r)).filterMap u = if r0 ∈ l then g r0 else [] := by
  induction l with
  | nil => simp
  | cons r l ih =>
    obtain ⟨hrl, hnd'⟩ := List.nodup_cons.1 hnd
    rw [List.flatMap_cons, List.filterMap_append, ih hnd']
    by_cases h : r = r0
    · subst h
      rw [map_filterMap _ _ _ fun x => by rw [hu, ite_eq_left rfl]]
      simp [hrl]
    · rw [map_filterMap_nil _ _ _ fun x => by rw [hu, ite_eq_right h]]
      simp [Ne.symm h]

namespace TroImpl

variable [ConsensusInputConfig] {T : TroImpl}

/-- A step of `callAll`. -/
def callStep {α β : Type} (call : ℕ → T.NodeState → T.NodeState × List α)
    (frame : TroId → α → β) (nid : ℕ) (p : Instances T.NodeState × List β) (r : TroId) :
    Instances T.NodeState × List β :=
  (p.1.setInst r (call nid (T.instOf nid p.1 r)).1,
    p.2 ++ (call nid (T.instOf nid p.1 r)).2.map (frame r))

theorem callAll_eq {α β : Type} (call : ℕ → T.NodeState → T.NodeState × List α)
    (frame : TroId → α → β) (nid : ℕ) (w : Instances T.NodeState) :
    T.callAll call frame nid w = w.activated.foldl (callStep call frame nid) (w, []) := rfl

theorem callAll_spec {α β : Type} (call : ℕ → T.NodeState → T.NodeState × List α)
    (frame : TroId → α → β) (nid : ℕ) :
    ∀ (l : List TroId) (p : Instances T.NodeState × List β), l.Nodup →
      (l.foldl (callStep call frame nid) p).1.activated = p.1.activated ∧
      (∀ s0 r, (l.foldl (callStep call frame nid) p).1.inst s0 r =
        if r ∈ l then (call nid (T.instOf nid p.1 r)).1 else p.1.inst s0 r) ∧
      (l.foldl (callStep call frame nid) p).2 =
        p.2 ++ l.flatMap fun r => (call nid (T.instOf nid p.1 r)).2.map (frame r) := by
  intro l
  induction l with
  | nil => exact fun p _ => ⟨rfl, fun _ _ => rfl, by simp⟩
  | cons r l ih =>
    intro p hnd
    obtain ⟨hrl, hnd'⟩ := List.nodup_cons.1 hnd
    rw [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := ih (callStep call frame nid p r) hnd'
    have hsame : ∀ r', r' ∈ l →
        T.instOf nid (p.1.setInst r (call nid (T.instOf nid p.1 r)).1) r' = T.instOf nid p.1 r' :=
      fun r' hr' => by
        simp only [Instances.inst_setInst,
          ite_eq_right (fun h : r' = r => hrl (h ▸ hr'))]
    refine ⟨h1, fun s0 r' => ?_, ?_⟩
    · rw [h2 s0 r']
      by_cases hr' : r' ∈ l
      · rw [ite_eq_left hr', ite_eq_left (List.mem_cons_of_mem _ hr')]
        exact congrArg (fun x => (call nid x).1) (hsame r' hr')
      · rw [ite_eq_right hr']
        simp only [callStep, Instances.inst_setInst, List.mem_cons]
        by_cases he : r' = r
        · subst he
          simp
        · simp [he, hr']
    · rw [h3, List.flatMap_cons]
      change (p.2 ++ _) ++ _ = _
      rw [List.append_assoc]
      congr 2
      exact List.flatMap_congr fun r' hr' => by
        change List.map (frame r') (call nid (T.instOf nid
          (p.1.setInst r (call nid (T.instOf nid p.1 r)).1) r')).2 = _
        rw [hsame r' hr']

end TroImpl

theorem flatMap_filterMap_nil {α β γ : Type} (l : List TroId) (g : TroId → List α)
    (frame : TroId → α → β) (u : β → Option γ) (hu : ∀ r x, u (frame r x) = none) :
    (l.flatMap fun r => (g r).map (frame r)).filterMap u = [] := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    rw [List.flatMap_cons, List.filterMap_append, ih, map_filterMap_nil _ _ _ (hu r)]
    rfl

namespace TroImpl

variable [ConsensusInputConfig] {T : TroImpl}

/-- The requests of owner `o` in the requests of a call of `liftTroCall`. -/
theorem callList_filterMap {α β : Type} (LJ : List α) (fJ : α → β)
    (callT : ℕ → T.NodeState → T.NodeState × List α) (fT : TroId → α → β)
    (u : Option TroId → β → Option α) (huJ : ∀ o x, u o (fJ x) = if o = none then some x else none)
    (huT : ∀ o r x, u o (fT r x) = if o = some r then some x else none) (nid : ℕ)
    (w : Instances T.NodeState) (hnd : w.activated.Nodup) (o : Option TroId) :
    (LJ.map fJ ++ (T.callAll callT fT nid w).2).filterMap (u o) =
      match o with
      | none => LJ
      | some r => if r ∈ w.activated then (callT nid (T.instOf nid w r)).2 else [] := by
  obtain ⟨-, -, h3⟩ := callAll_spec callT fT nid w.activated (w, []) hnd
  rw [callAll_eq, h3, List.nil_append, List.filterMap_append]
  cases o with
  | none =>
    rw [map_filterMap _ _ _ fun x => by rw [huJ, ite_eq_left rfl],
      flatMap_filterMap_nil _ _ _ _ fun r x => by rw [huT]; simp]
    simp
  | some r =>
    rw [map_filterMap_nil _ _ _ fun x => by rw [huJ]; simp,
      flatMap_filterMap _ hnd _ _ _ r fun r' x => by rw [huT]; simp [eq_comm]]
    simp

theorem mem_callList {α β : Type} {LJ : List α} {fJ : α → β}
    {callT : ℕ → T.NodeState → T.NodeState × List α} {fT : TroId → α → β} {nid : ℕ}
    {w : Instances T.NodeState} (hnd : w.activated.Nodup) {d : β}
    (h : d ∈ LJ.map fJ ++ (T.callAll callT fT nid w).2) :
    (∃ x, d = fJ x) ∨ ∃ r x, d = fT r x := by
  obtain ⟨-, -, h3⟩ := callAll_spec callT fT nid w.activated (w, []) hnd
  rw [callAll_eq, h3, List.nil_append] at h
  rcases List.mem_append.1 h with h | h
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 h
    exact .inl ⟨x, rfl⟩
  · obtain ⟨r, -, h⟩ := List.mem_flatMap.1 h
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 h
    exact .inr ⟨r, x, rfl⟩

end TroImpl

theorem AsksState.mem_activateAll (st : AsksState) (nid : ℕ) (L : List DealId) (n : ℕ)
    (d : DealId) : (n, d) ∈ (st.activateAll nid L).activations ↔
      (n = nid ∧ d ∈ L) ∨ (n, d) ∈ st.activations := by
  induction L generalizing st with
  | nil => simp [AsksState.activateAll]
  | cons y L ih =>
    simp only [AsksState.activateAll, List.foldl_cons] at ih ⊢
    rw [ih]
    simp only [AsksState.activate, List.mem_cons, Prod.mk.injEq]
    tauto

theorem AsksState.mem_evalCalls_callEvalAll (st : AsksState) (nid : ℕ) (L : List EvalId) (n : ℕ)
    (e : EvalId) (h : (n, e) ∈ (st.callEvalAll nid L).evalCalls) :
    (n = nid ∧ e ∈ L) ∨ (n, e) ∈ st.evalCalls := by
  induction L generalizing st with
  | nil => exact .inr h
  | cons y L ih =>
    simp only [AsksState.callEvalAll, List.foldl_cons] at ih h
    rcases ih _ h with ⟨h1, h2⟩ | h
    · exact .inl ⟨h1, List.mem_cons_of_mem _ h2⟩
    · split_ifs at h
      · rcases List.mem_cons.1 h with h | h
        · simp only [Prod.mk.injEq] at h
          exact .inl ⟨h.1, h.2 ▸ List.mem_cons_self⟩
        · exact .inr h
      · exact .inr h

theorem AsksState.evalCalls_activateAll (st : AsksState) (nid : ℕ) (L : List DealId) :
    (st.activateAll nid L).evalCalls = st.evalCalls := by
  induction L generalizing st with
  | nil => rfl
  | cons y L ih => exact ih _

theorem AsksState.activations_dealAll (st : AsksState) (nid : ℕ) (L : List ByteString) :
    (st.dealAll nid L).activations = st.activations ∧ (st.dealAll nid L).evalCalls =
        st.evalCalls := by
  induction L generalizing st with
  | nil => exact ⟨rfl, rfl⟩
  | cons y L ih =>
    simp only [AsksState.dealAll, List.foldl_cons] at ih ⊢
    split_ifs
    · exact ih _
    · exact ih _

theorem AsksState.activations_reconstructAll (st : AsksState) (nid : ℕ) (L : List DealId) :
    (st.reconstructAll nid L).activations = st.activations ∧
      (st.reconstructAll nid L).evalCalls = st.evalCalls := by
  induction L generalizing st with
  | nil => exact ⟨rfl, rfl⟩
  | cons y L ih =>
    simp only [AsksState.reconstructAll, List.foldl_cons] at ih ⊢
    split_ifs
    · exact ih _
    · exact ih _

theorem AsksState.activations_callEvalAll (st : AsksState) (nid : ℕ) (L : List EvalId) :
    (st.callEvalAll nid L).activations = st.activations := by
  induction L generalizing st with
  | nil => rfl
  | cons y L ih =>
    simp only [AsksState.callEvalAll, List.foldl_cons] at ih ⊢
    split_ifs
    · exact ih _
    · exact ih _

theorem RbcState.activations_broadcastAll (st : RbcState) (nid : ℕ)
    (L : List (ByteString × ByteString)) : (st.broadcastAll nid L).activations = st.activations :=
        by
  induction L generalizing st with
  | nil => rfl
  | cons y L ih =>
    simp only [RbcState.broadcastAll, List.foldl_cons] at ih ⊢
    split_ifs
    · exact ih _
    · exact ih _

theorem RbcState.mem_activateAll' (st : RbcState) (nid : ℕ) (L : List RbcId) (n : ℕ)
    (i : RbcId) : (n, i) ∈ (st.activateAll nid L).activations ↔
      (n = nid ∧ i ∈ L) ∨ (n, i) ∈ st.activations := by
  rw [RbcState.mem_activateAll]

namespace IcgState

variable [ConsensusParticipant]

theorem inst_voteAll_of_mem (nid : ℕ) (L : List (IcgId × ℕ)) (r : IcgId) :
    ∀ G : IcgState, (nid, r) ∈ G.activations →
      (G.voteAll nid L).inst r =
        (G.inst r).voteAll nid (L.filterMap fun q => if q.1 = r then some q.2 else none) := by
  induction L with
  | nil => exact fun _ _ => rfl
  | cons q L ih =>
    intro G hG
    simp only [voteAll, List.foldl_cons, List.filterMap_cons] at ih ⊢
    have hact : (if (nid, q.1) ∈ G.activations ∧ q.2 ∈ participants then G.vote nid q.1 q.2
        else G).activations = G.activations := by split_ifs <;> rfl
    rw [ih _ (by rw [hact]; exact hG)]
    by_cases hr : q.1 = r
    · subst hr
      simp only [ite_true, IcgInst.voteAll, List.foldl_cons]
      by_cases hp : q.2 ∈ participants
      · rw [ite_eq_left ⟨hG, hp⟩, ite_eq_left hp]
        simp [vote, inst_update_eq]
      · rw [ite_eq_right fun h => hp h.2, ite_eq_right hp]
    · rw [ite_eq_right hr]
      congr 1
      split_ifs
      · exact inst_update_ne _ _ _ _ (Ne.symm hr)
      · rfl

theorem inst_voteAll_of_not_mem (nid : ℕ) (L : List (IcgId × ℕ)) (r : IcgId) :
    ∀ G : IcgState, (nid, r) ∉ G.activations → (G.voteAll nid L).inst r = G.inst r := by
  induction L with
  | nil => exact fun _ _ => rfl
  | cons q L ih =>
    intro G hG
    simp only [voteAll, List.foldl_cons] at ih ⊢
    have hact : (if (nid, q.1) ∈ G.activations ∧ q.2 ∈ participants then G.vote nid q.1 q.2
        else G).activations = G.activations := by split_ifs <;> rfl
    rw [ih _ (by rw [hact]; exact hG)]
    split_ifs with h
    · have hr : q.1 ≠ r := fun he => hG (he ▸ h.1)
      exact inst_update_ne _ _ _ _ (Ne.symm hr)
    · rfl

end IcgState

/-! #### The simulation -/

namespace MvaImplWithRbcTro

variable [ConsensusInputConfig] {J : MvaImplWithRbcTro} {T : TroImpl}

theorem routeId_none (nid : ℕ) (x : ℕ × ByteString)
    (fJ : ℕ × ByteString → J.NodeState → J.NodeState)
    (fT : ℕ × ByteString → T.NodeState → T.NodeState) (s : J.TroNodeState T) :
    J.routeId T nid (ownId none x) fJ fT s = (fJ x s.1, s.2) := by
  simp [routeId, ownId, ownerFrame, instPayload_protoFrame, protoPayload_protoFrame]

theorem routeId_some (nid : ℕ) (r : TroId) (x : ℕ × ByteString)
    (fJ : ℕ × ByteString → J.NodeState → J.NodeState)
    (fT : ℕ × ByteString → T.NodeState → T.NodeState) (s : J.TroNodeState T) :
    J.routeId T nid (ownId (some r) x) fJ fT s =
      (s.1, s.2.setInst r (fT x (T.instOf nid s.2 r))) := by
  simp [routeId, ownId, ownerFrame, instPayload_instFrame]

variable [ConsensusParticipant] [ConsensusNodeAssump] [ConsensusCommittee] [AsksConfig]
  [TroConfig] (RT : TroRefinement T)

/-- The relation between the states of `J.withTro T` and of `J`, given the states `σ` of the
implementations of the TRO instances:
* the protocol states of the nodes agree, the messages and the hash functionality are those of `J`;
* the parts of the shared secret sharing and reliable broadcast functionalities with the
  identifiers of `J` (resp. of the TRO instance of round `r`) are the states of `J` (resp. of
  `σ r`), and the honest nodes only use identifiers of `J` and of the TRO instances;
* the activations of TRO instances (by the nodes, in the ICG functionality, and in the TRO
  functionality of `J`) agree;
* for each round `r`, `σ r` is a valid state of `T` refining the TRO instance of round `r`, whose
  node states are those of the nodes in instance `r`, and whose ICG functionality is the ICG
  instance `r`. -/
structure TroSim (st : (J.withTro T).State) (stJ : J.State) (σ : TroId → T.State) : Prop where
  node : ∀ n, ((J.withTro T).node st n).1 = J.node stJ n
  sent : ∀ m, m ∈ st.1.1.sent → m ∈ stJ.1.1.sent
  crh : st.1.1.crh = stJ.1.1.crh
  asksJ : AsksRel none stJ.1.1.asks st.1.1.asks
  rbcJ : RbcRel none stJ.1.2 st.1.2
  actT : ∀ n r, r ∈ ((J.withTro T).node st n).2.activated ↔ (n, r) ∈ stJ.2.activations
  actI : ∀ n r, (n, r) ∈ st.2.activations ↔ (n, r) ∈ stJ.2.activations
  nodup : ∀ n, ((J.withTro T).node st n).2.activated.Nodup
  canonA : ∀ n d, (n, d) ∈ st.1.1.asks.activations → ∃ o x, d = ownId o x
  canonE : ∀ n e, (n, e) ∈ st.1.1.asks.evalCalls → ∃ o x, e.1 = ownId o x
  canonR : ∀ n i, (n, i) ∈ st.1.2.activations → ∃ o x, i = ownId o x
  valid : ∀ r, T.sem.ValidState (σ r)
  refine : ∀ r, RT.refine (σ r) (stJ.2.inst r)
  inode : ∀ r n, T.node (σ r) n = T.instOf n ((J.withTro T).node st n).2 r
  iasks : ∀ r, AsksRel (some r) (σ r).asks st.1.1.asks
  irbc : ∀ r, RbcRel (some r) (σ r).rbc st.1.2
  iicg : ∀ r, (σ r).icg = st.2.inst r

variable {RT}

/-- A step of `J` alone, which does not change the shared functionalities nor the activations. -/
theorem TroSim.jstep {st st' : (J.withTro T).State} {stJ stJ' : J.State} {σ : TroId → T.State}
    (h : TroSim RT st stJ σ)
    (hn : ∀ n, (J.withTro T).node st' n = (J.node stJ' n, ((J.withTro T).node st n).2))
    (hsent : ∀ m, m ∈ st'.1.1.sent → m ∈ stJ'.1.1.sent) (hcrh : st'.1.1.crh = stJ'.1.1.crh)
    (hasks : st'.1.1.asks = st.1.1.asks) (hasksJ : stJ'.1.1.asks = stJ.1.1.asks)
    (hrbc : st'.1.2 = st.1.2) (hrbcJ : stJ'.1.2 = stJ.1.2) (hicg : st'.2 = st.2)
    (hg : stJ'.2 = stJ.2) : TroSim RT st' stJ' σ where
  node n := by rw [hn]
  sent := hsent
  crh := hcrh
  asksJ := by rw [hasks, hasksJ]; exact h.asksJ
  rbcJ := by rw [hrbc, hrbcJ]; exact h.rbcJ
  actT n r := by rw [hn, hg]; exact h.actT n r
  actI n r := by rw [hicg, hg]; exact h.actI n r
  nodup n := by rw [hn]; exact h.nodup n
  canonA := by rw [hasks]; exact h.canonA
  canonE := by rw [hasks]; exact h.canonE
  canonR := by rw [hrbc]; exact h.canonR
  valid := h.valid
  refine r := by rw [hg]; exact h.refine r
  inode r n := by rw [hn]; exact h.inode r n
  iasks r := by rw [hasks]; exact h.iasks r
  irbc r := by rw [hrbc]; exact h.irbc r
  iicg r := by rw [hicg]; exact h.iicg r

/-- A step of `J` alone, which may change the shared functionalities but not the activations of
TRO instances. -/
theorem TroSim.jgen {st st' : (J.withTro T).State} {stJ stJ' : J.State} {σ : TroId → T.State}
    (h : TroSim RT st stJ σ)
    (hn : ∀ n, (J.withTro T).node st' n = (J.node stJ' n, ((J.withTro T).node st n).2))
    (hsent : ∀ m, m ∈ st'.1.1.sent → m ∈ stJ'.1.1.sent) (hcrh : st'.1.1.crh = stJ'.1.1.crh)
    (hasksJ : AsksRel none stJ'.1.1.asks st'.1.1.asks) (hrbcJ : RbcRel none stJ'.1.2 st'.1.2)
    (hiasks : ∀ r, AsksRel (some r) (σ r).asks st'.1.1.asks)
    (hirbc : ∀ r, RbcRel (some r) (σ r).rbc st'.1.2)
    (hcA : ∀ n d, (n, d) ∈ st'.1.1.asks.activations → ∃ o x, d = ownId o x)
    (hcE : ∀ n e, (n, e) ∈ st'.1.1.asks.evalCalls → ∃ o x, e.1 = ownId o x)
    (hcR : ∀ n i, (n, i) ∈ st'.1.2.activations → ∃ o x, i = ownId o x)
    (hicg : st'.2 = st.2) (hg : stJ'.2 = stJ.2) : TroSim RT st' stJ' σ where
  node n := by rw [hn]
  sent := hsent
  crh := hcrh
  asksJ := hasksJ
  rbcJ := hrbcJ
  actT n r := by rw [hn, hg]; exact h.actT n r
  actI n r := by rw [hicg, hg]; exact h.actI n r
  nodup n := by rw [hn]; exact h.nodup n
  canonA := hcA
  canonE := hcE
  canonR := hcR
  valid := h.valid
  refine r := by rw [hg]; exact h.refine r
  inode r n := by rw [hn]; exact h.inode r n
  iasks := hiasks
  irbc := hirbc
  iicg r := by rw [hicg]; exact h.iicg r

/-- A deterministic step of the implementation of instance `r` alone (`J` takes adversarial steps of
TRO instance `r`). -/
theorem TroSim.istep {st st' : (J.withTro T).State} {stJ stJ' : J.State} {σ : TroId → T.State}
    (h : TroSim RT st stJ σ) {r : TroId} {σr : T.State}
    (hn1 : ∀ n, ((J.withTro T).node st' n).1 = ((J.withTro T).node st n).1)
    (hact : ∀ n, ((J.withTro T).node st' n).2.activated = ((J.withTro T).node st n).2.activated)
    (hinst : ∀ n r', r' ≠ r →
      T.instOf n ((J.withTro T).node st' n).2 r' = T.instOf n ((J.withTro T).node st n).2 r')
    (hσn : ∀ n, T.node σr n = T.instOf n ((J.withTro T).node st' n).2 r)
    (hsent : ∀ m, m ∈ st'.1.1.sent → m ∈ st.1.1.sent) (hcrh : st'.1.1.crh = st.1.1.crh)
    (hasksJ : AsksRel none stJ.1.1.asks st'.1.1.asks) (hrbcJ : RbcRel none stJ.1.2 st'.1.2)
    (hiasks : ∀ r', r' ≠ r → AsksRel (some r') (σ r').asks st'.1.1.asks)
    (hiasksr : AsksRel (some r) σr.asks st'.1.1.asks)
    (hirbc : ∀ r', r' ≠ r → RbcRel (some r') (σ r').rbc st'.1.2)
    (hirbcr : RbcRel (some r) σr.rbc st'.1.2)
    (hicg : ∀ r', r' ≠ r → st'.2.inst r' = st.2.inst r') (hicgr : σr.icg = st'.2.inst r)
    (hiact : st'.2.activations = st.2.activations)
    (hcA : ∀ n d, (n, d) ∈ st'.1.1.asks.activations → ∃ o x, d = ownId o x)
    (hcE : ∀ n e, (n, e) ∈ st'.1.1.asks.evalCalls → ∃ o x, e.1 = ownId o x)
    (hcR : ∀ n i, (n, i) ∈ st'.1.2.activations → ∃ o x, i = ownId o x)
    (hJ1 : stJ'.1 = stJ.1) (hJact : stJ'.2.activations = stJ.2.activations)
    (hJinst : ∀ r', r' ≠ r → stJ'.2.inst r' = stJ.2.inst r') (hr : RT.refine σr (stJ'.2.inst r))
    (hvσ : T.sem.ValidState σr) : TroSim RT st' stJ' (Function.update σ r σr) where
  node n := by
    rw [hn1, h.node]
    simp only [MvaImplWithRbcTro.node, MvaImplWithRBC.node, hJ1]
  sent m hm := by rw [hJ1]; exact h.sent m (hsent m hm)
  crh := by rw [hcrh, h.crh, hJ1]
  asksJ := by rw [hJ1]; exact hasksJ
  rbcJ := by rw [hJ1]; exact hrbcJ
  actT n r' := by rw [hact, hJact]; exact h.actT n r'
  actI n r' := by rw [hiact, hJact]; exact h.actI n r'
  nodup n := by rw [hact]; exact h.nodup n
  canonA := hcA
  canonE := hcE
  canonR := hcR
  valid r' := by
    by_cases hr' : r' = r
    · subst hr'
      rw [Function.update_self]
      exact hvσ
    · rw [Function.update_of_ne hr']
      exact h.valid r'
  refine r' := by
    by_cases hr' : r' = r
    · subst hr'
      rw [Function.update_self]
      exact hr
    · rw [Function.update_of_ne hr', hJinst r' hr']
      exact h.refine r'
  inode r' n := by
    by_cases hr' : r' = r
    · subst hr'
      rw [Function.update_self]
      exact hσn n
    · rw [Function.update_of_ne hr', hinst n r' hr']
      exact h.inode r' n
  iasks r' := by
    by_cases hr' : r' = r
    · subst hr'
      rw [Function.update_self]
      exact hiasksr
    · rw [Function.update_of_ne hr']
      exact hiasks r' hr'
  irbc r' := by
    by_cases hr' : r' = r
    · subst hr'
      rw [Function.update_self]
      exact hirbcr
    · rw [Function.update_of_ne hr']
      exact hirbc r' hr'
  iicg r' := by
    by_cases hr' : r' = r
    · subst hr'
      rw [Function.update_self]
      exact hicgr
    · rw [Function.update_of_ne hr', hicg r' hr']
      exact h.iicg r'

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] [TroConfig] in
theorem _root_.AsksRel.revealable {o : Option TroId} {small big : AsksState}
    (h : AsksRel o small big)
    {x : DealId} {e2 : ByteString} (hr : AsksRevealable big (ownId o x, e2)) :
    AsksRevealable small (x, e2) := by
  obtain ⟨h1, h2⟩ := hr
  refine ⟨(h.deals x).2 h1, h2.imp id fun hq => isReconsQuorum_superset hq fun n hn => ?_⟩
  simp only [AsksState.reconstructors, List.mem_map, List.mem_filter, decide_eq_true_eq] at hn ⊢
  obtain ⟨⟨n', d⟩, ⟨hm, rfl⟩, rfl⟩ := hn
  exact ⟨(n', x), ⟨(h.recons n' x).2 hm, rfl⟩, rfl⟩

omit [ConsensusCommittee] in
/-- A distribution with all states equal to `stJ` is reachable from `stJ`, by splitting. -/
theorem reach_split {α : Type*} (stJ : J.State) {D : Dist α} (hD : DistProbValid D) :
    J.localProbSem.Reachable [(stJ, 1)] (D.map fun e => (stJ, e.2)) := by
  have := ProbSemantics.Step.split (P := J.localProbSem) (d := [(stJ, 1)]) (d1 := []) (d2 := [])
    (s := (stJ, 1)) (l := D.map Prod.snd) rfl
    (fun x hx => by obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx; exact hD.1 e he) hD.2
  simpa [Function.comp_def] using Relation.ReflTransGen.single this

/-- The result of a deterministic simulation. -/
theorem sim_point {X : (J.withTro T).State} {stJ Y : J.State} {σ' : TroId → T.State}
    (hr : J.localProbSem.Reachable [(stJ, 1)] [(Y, 1)]) (h : TroSim RT X Y σ') :
    ∃ DJ0 DJ, J.localProbSem.Reachable [(stJ, 1)] DJ0 ∧ DJ0.Perm DJ ∧
      List.Forall₂ (fun e e' => (∃ σ', TroSim RT e.1 e'.1 σ') ∧ e.2 = e'.2) [(X, 1)] DJ :=
  ⟨_, _, hr, .refl _, .cons ⟨⟨σ', h⟩, rfl⟩ .nil⟩

/-- A deterministic step of the underlying `MvaImpl` of `J`, simulating a step of `J.withTro T`
that only involves `J`. -/
theorem sim_base {st : (J.withTro T).State} {stJ : J.State} {σ : TroId → T.State}
    (h : TroSim RT st stJ σ) {X0 : (J.withTro T).base.State} {Y0 : J.base.State}
    (hY : J.base.LocalProbStep stJ.1.1 [(Y0, 1)])
    (hn : ∀ n, (J.withTro T).base.node X0 n =
      (J.base.node Y0 n, ((J.withTro T).base.node st.1.1 n).2))
    (hsent : ∀ m, m ∈ X0.sent → m ∈ Y0.sent) (hcrh : X0.crh = Y0.crh)
    (hasks : X0.asks = st.1.1.asks) (hasksJ : Y0.asks = stJ.1.1.asks) :
    ∃ DJ0 DJ, J.localProbSem.Reachable [(stJ, 1)] DJ0 ∧ DJ0.Perm DJ ∧
      List.Forall₂ (fun e e' => (∃ σ', TroSim RT e.1 e'.1 σ') ∧ e.2 = e'.2)
        (([(X0, 1)].map fun e => ((J.withTro T).rbcBase.lift st.1 e.1, e.2)).map
          fun e => ((J.withTro T).lift st e.1, e.2)) DJ := by
  simp only [List.map_cons, List.map_nil]
  have hJ := LocalProbStep.base (J := J) (MvaImplWithRBC.LocalProbStep.base hY)
  simp only [List.map_cons, List.map_nil] at hJ
  exact sim_point (reach_step hJ) (h.jstep hn hsent hcrh hasks hasksJ rfl rfl rfl rfl)

/-- A call of node `nid` to a functionality: `J` takes a step, and then every activated instance
takes the step `F r` (`callT` in the instance), simulating the step of `J.withTro T`. -/
theorem sim_call {α β : Type} (callJ : ℕ → J.NodeState → J.NodeState × List α)
    (callT : ℕ → T.NodeState → T.NodeState × List α) (frameT : TroId → α → β)
    (F : TroId → T.State → T.State) (hF : ∀ r σr, T.LocalProbStep σr [(F r σr, 1)])
    {st : (J.withTro T).State} {stJ : J.State} {σ : TroId → T.State}
    (h : TroSim RT st stJ σ) (hv : J.sem.ValidState stJ) {nid : ℕ}
    {X : (J.withTro T).State} {Y : J.State} (hY : J.LocalProbStep stJ [(Y, 1)])
    (hXn : ∀ n, (J.withTro T).node X n = if n = nid then
      ((callJ nid ((J.withTro T).node st nid).1).1,
        (T.callAll callT frameT nid ((J.withTro T).node st nid).2).1)
      else (J.withTro T).node st n)
    (hYn : ∀ n, J.node Y n = if n = nid then (callJ nid (J.node stJ nid)).1 else J.node stJ n)
    (hFn : ∀ r σr n, T.node (F r σr) n =
      if n = nid then (callT nid (T.node σr nid)).1 else T.node σr n)
    (hFicg : ∀ r σr, (F r σr).icg = σr.icg)
    (hsent : ∀ m, m ∈ X.1.1.sent → m ∈ Y.1.1.sent) (hcrh : X.1.1.crh = Y.1.1.crh)
    (hX2 : X.2 = st.2) (hY2 : Y.2 = stJ.2)
    (hfun : AsksRel none Y.1.1.asks X.1.1.asks ∧ RbcRel none Y.1.2 X.1.2 ∧ ∀ r,
      AsksRel (some r) (if r ∈ ((J.withTro T).node st nid).2.activated then F r (σ r)
        else σ r).asks X.1.1.asks ∧
      RbcRel (some r) (if r ∈ ((J.withTro T).node st nid).2.activated then F r (σ r)
        else σ r).rbc X.1.2)
    (hcA : ∀ n d, (n, d) ∈ X.1.1.asks.activations → ∃ o x, d = ownId o x)
    (hcE : ∀ n e, (n, e) ∈ X.1.1.asks.evalCalls → ∃ o x, e.1 = ownId o x)
    (hcR : ∀ n i, (n, i) ∈ X.1.2.activations → ∃ o x, i = ownId o x) :
    ∃ DJ0 DJ, J.localProbSem.Reachable [(stJ, 1)] DJ0 ∧ DJ0.Perm DJ ∧
      List.Forall₂ (fun e e' => (∃ σ', TroSim RT e.1 e'.1 σ') ∧ e.2 = e'.2) [(X, 1)] DJ := by
  set s := (J.withTro T).node st nid with hs
  have hJn : J.node stJ nid = s.1 := (h.node nid).symm
  have hvY : J.sem.ValidState Y := .step hv (Step.ofLocal hY List.mem_cons_self)
  obtain ⟨stJ', σ', hr, hJ1, hJact, hσ', hσv, hv'⟩ := tro_fold RT F hF s.2.activated (h.nodup nid)
    Y σ hvY (fun r => ⟨h.valid r, by rw [hY2]; exact h.refine r⟩)
  obtain ⟨hc1, hc2, hc3⟩ := TroImpl.callAll_spec callT frameT nid s.2.activated (s.2, [])
    (h.nodup nid)
  rw [← TroImpl.callAll_eq] at hc1 hc2 hc3
  have hJnode : ∀ n, J.node stJ' n = J.node Y n := fun n => by
    simp only [MvaImplWithRbcTro.node, MvaImplWithRBC.node, hJ1]
  refine sim_point ((reach_step hY).trans hr) (σ' := σ') ⟨fun n => ?_, fun m hm => ?_, ?_, ?_, ?_,
    fun n r => ?_, fun n r => ?_, fun n => ?_, hcA, hcE, hcR, fun r => (hσv r).1,
    fun r => (hσv r).2, fun r n => ?_, fun r => ?_, fun r => ?_, fun r => ?_⟩
  · rw [hXn, hJnode, hYn]
    split_ifs with hn
    · subst hn
      rw [hJn]
    · exact h.node n
  · rw [hJ1]
    exact hsent m hm
  · rw [hJ1]
    exact hcrh
  · rw [hJ1]
    exact hfun.1
  · rw [hJ1]
    exact hfun.2.1
  · rw [hXn, hJact, hY2]
    split_ifs with hn
    · subst hn
      rw [hc1]
      exact h.actT n r
    · exact h.actT n r
  · rw [hX2, hJact, hY2]
    exact h.actI n r
  · rw [hXn]
    split_ifs with hn
    · subst hn
      rw [hc1]
      exact h.nodup n
    · exact h.nodup n
  · rw [hσ' r, hXn]
    by_cases hr' : r ∈ s.2.activated
    · rw [ite_eq_left hr', hFn]
      split_ifs with hn
      · subst hn
        rw [h.inode r n]
        simp only [TroImpl.instOf, hc2, ite_eq_left hr']
        rfl
      · exact h.inode r n
    · rw [ite_eq_right hr']
      split_ifs with hn
      · subst hn
        rw [h.inode r n]
        simp only [TroImpl.instOf, hc2, ite_eq_right hr']
        rfl
      · exact h.inode r n
  · rw [hσ' r]
    exact (hfun.2.2 r).1
  · rw [hσ' r]
    exact (hfun.2.2 r).2
  · rw [hσ' r, hX2]
    split_ifs
    · rw [hFicg]
      exact h.iicg r
    · exact h.iicg r

/-- The state `st` in which node `nid` is in state `s`. -/
def vst (st : (J.withTro T).State) (nid : ℕ) (s : J.TroNodeState T) : (J.withTro T).State :=
  (((J.withTro T).base.setNode st.1.1 nid s, st.1.2), st.2)

omit [ConsensusParticipant] [ConsensusNodeAssump] [ConsensusCommittee] [AsksConfig] [TroConfig] in
theorem node_vst (st : (J.withTro T).State) (nid : ℕ) (s : J.TroNodeState T) (n : ℕ) :
    (J.withTro T).node (vst st nid s) n = if n = nid then s else (J.withTro T).node st n :=
  MvaImpl.node_setNode _ _ _ _ _

/-- States with the same views are related in the same way. -/
theorem TroSim.congrK {st st' : (J.withTro T).State} {stJ : J.State} {σ : TroId → T.State}
    (h : TroSim RT st stJ σ) (hn : ∀ n, (J.withTro T).node st' n = (J.withTro T).node st n)
    (hs : st'.1.1.sent = st.1.1.sent) (hc : st'.1.1.crh = st.1.1.crh)
    (ha : st'.1.1.asks = st.1.1.asks) (hb : st'.1.2 = st.1.2) (hi : st'.2 = st.2) :
    TroSim RT st' stJ σ where
  node n := by rw [hn]; exact h.node n
  sent m hm := h.sent m (hs ▸ hm)
  crh := hc.trans h.crh
  asksJ := by rw [ha]; exact h.asksJ
  rbcJ := by rw [hb]; exact h.rbcJ
  actT n r := by rw [hn]; exact h.actT n r
  actI n r := by rw [hi]; exact h.actI n r
  nodup n := by rw [hn]; exact h.nodup n
  canonA := by rw [ha]; exact h.canonA
  canonE := by rw [ha]; exact h.canonE
  canonR := by rw [hb]; exact h.canonR
  valid := h.valid
  refine := h.refine
  inode r n := by rw [hn]; exact h.inode r n
  iasks r := by rw [ha]; exact h.iasks r
  irbc r := by rw [hb]; exact h.irbc r
  iicg r := by rw [hi]; exact h.iicg r

/-- The instances `l` of node `nid` take local steps. -/
theorem sim_localStepAll {st : (J.withTro T).State} {nid : ℕ} (hp : nid ∈ participants)
    (hh : nodeIsByz nid = false) (sJ : J.NodeState) (l : List TroId) :
    ∀ (w : Instances T.NodeState) (stJ : J.State) (σ : TroId → T.State),
      TroSim RT (vst st nid (sJ, w)) stJ σ → J.sem.ValidState stJ →
      ∃ stJ' σ', J.localProbSem.Reachable [(stJ, 1)] [(stJ', 1)] ∧
        TroSim RT (vst st nid (sJ, l.foldl (fun w r => w.setInst r (T.localStep nid
          (T.instOf nid w r))) w)) stJ' σ' ∧ J.sem.ValidState stJ' := by
  induction l with
  | nil => exact fun w stJ σ h hv => ⟨stJ, σ, .refl, h, hv⟩
  | cons r l ih =>
    intro w stJ σ h hv
    have hI : T.LocalProbStep (σ r) [(T.doLocalStep nid (σ r), 1)] := .localStep hp hh
    obtain ⟨stJ1, hr1, hJ1, hJact, hJinst, href, hvσ, hv1⟩ :=
      tro_inst_det RT hv (h.valid r) (h.refine r) hI
    have h1 : TroSim RT (vst st nid (sJ, w.setInst r (T.localStep nid (T.instOf nid w r))))
        stJ1 (Function.update σ r (T.doLocalStep nid (σ r))) := by
      refine h.istep (fun n => ?_) (fun n => ?_) (fun n r' hr' => ?_) (fun n => ?_)
        (fun m hm => hm) rfl h.asksJ h.rbcJ (fun r' _ => h.iasks r') (h.iasks r)
        (fun r' _ => h.irbc r') (h.irbc r) (fun _ _ => rfl) (h.iicg r) rfl h.canonA h.canonE
        h.canonR hJ1 hJact hJinst href hvσ
      · rw [node_vst, node_vst]
        split_ifs <;> rfl
      · rw [node_vst, node_vst]
        split_ifs <;> rfl
      · rw [node_vst, node_vst]
        split_ifs
        · simp only [TroImpl.instOf, Instances.inst_setInst, ite_eq_right hr']
        · rfl
      · have := h.inode r n
        rw [node_vst] at this
        rw [TroImpl.node_doLocalStep, node_vst]
        split_ifs with hn
        · subst hn
          rw [ite_eq_left rfl] at this
          simp only [TroImpl.instOf, Instances.inst_setInst, ite_true]
          rw [this]
        · rw [ite_eq_right hn] at this
          exact this
    obtain ⟨stJ2, σ2, hr2, h2, hv2⟩ := ih _ stJ1 _ h1 hv1
    exact ⟨stJ2, σ2, hr1.trans hr2, h2, hv2⟩

/-- The outputs of the instances `l` of node `nid` are handed to `J`. -/
theorem sim_collect {st : (J.withTro T).State} {nid : ℕ} (hp : nid ∈ participants)
    (hh : nodeIsByz nid = false) (l : List TroId) :
    ∀ (p : J.TroNodeState T) (stJ : J.State) (σ : TroId → T.State),
      (∀ r ∈ l, r ∈ p.2.activated) → TroSim RT (vst st nid p) stJ σ → J.sem.ValidState stJ →
      ∃ stJ' σ', J.localProbSem.Reachable [(stJ, 1)] [(stJ', 1)] ∧
        TroSim RT (vst st nid (l.foldl (fun p r =>
          match T.tryDeliver nid (T.instOf nid p.2 r) with
          | some out =>
            (J.troHandleDeliver nid r out p.1, p.2.setInst r
                (T.markDelivered nid (T.instOf nid p.2 r)))
          | none => p) p)) stJ' σ' ∧ J.sem.ValidState stJ' := by
  induction l with
  | nil => exact fun p stJ σ _ h hv => ⟨stJ, σ, .refl, h, hv⟩
  | cons r l ih =>
    intro p stJ σ hact h hv
    have hσr : T.node (σ r) nid = T.instOf nid p.2 r := by
      have := h.inode r nid
      rwa [node_vst, ite_eq_left rfl] at this
    have hJn : J.node stJ nid = p.1 := by
      have := h.node nid
      rw [node_vst, ite_eq_left rfl] at this
      exact this.symm
    have hia : r ∈ p.2.activated := hact r List.mem_cons_self
    have hact' : ∀ j ∈ l, j ∈ p.2.activated := fun j hj => hact j (List.mem_cons_of_mem _ hj)
    simp only [List.foldl_cons]
    cases ht : T.tryDeliver nid (T.instOf nid p.2 r) with
    | none => exact ih p stJ σ hact' h hv
    | some out =>
      have hvt := tro_state_valid_inst (J.tro_valid_of_valid hv) r
      obtain ⟨core, cover, hcore, hcover, hpre⟩ := RT.deliver_allowed nid out (σ r) (stJ.2.inst r)
        (h.valid r) hvt (h.refine r) hp hh (by rw [hσr]; exact ht)
      have href := RT.refine_deliver nid out (σ r) (stJ.2.inst r) (h.valid r) hvt (h.refine r) hp
        hh (by rw [hσr]; exact ht)
      have hacti : (nid, r) ∈ stJ.2.activations :=
        (h.actT nid r).1 (by rw [node_vst, ite_eq_left rfl]; exact hia)
      have hstepJ : J.LocalProbStep stJ [(J.doTroDeliver nid r out stJ, 1)] :=
        .troDeliver hp hh hcore hcover hpre hacti
      set p' : J.TroNodeState T := (J.troHandleDeliver nid r out p.1,
        p.2.setInst r (T.markDelivered nid (T.instOf nid p.2 r))) with hp'
      have hJnode : ∀ n, J.node (J.doTroDeliver nid r out stJ) n =
          if n = nid then J.troHandleDeliver nid r out (J.node stJ nid) else J.node stJ n :=
        fun n => MvaImpl.node_updateNode _ _ _ _ n
      have h' : TroSim RT (vst st nid p') (J.doTroDeliver nid r out stJ)
          (Function.update σ r (T.doDeliver nid (σ r))) := by
        refine ⟨fun n => ?_, h.sent, h.crh, h.asksJ, h.rbcJ, fun n j => ?_, h.actI, fun n => ?_,
          h.canonA, h.canonE, h.canonR, fun j => ?_, fun j => ?_, fun j n => ?_, fun j => ?_,
          fun j => ?_, fun j => ?_⟩
        · have := h.node n
          rw [node_vst] at this ⊢
          rw [hJnode]
          split_ifs with hn
          · subst hn
            rw [hJn]
          · rw [ite_eq_right hn] at this
            exact this
        · have := h.actT n j
          rw [node_vst] at this ⊢
          split_ifs at this ⊢ with hn
          · exact this
          · exact this
        · have := h.nodup n
          rw [node_vst] at this ⊢
          split_ifs at this ⊢ with hn
          · exact this
          · exact this
        · by_cases hj : j = r
          · subst hj
            rw [Function.update_self]
            exact .step (h.valid j) (TroImpl.Step.deliver hp hh (by rw [hσr]; exact ht))
          · rw [Function.update_of_ne hj]
            exact h.valid j
        · by_cases hj : j = r
          · subst hj
            rw [Function.update_self]
            change RT.refine _ ((stJ.2.update j _).inst j)
            rw [TroState.inst_update_eq]
            exact href
          · rw [Function.update_of_ne hj]
            change RT.refine _ ((stJ.2.update r _).inst j)
            rw [TroState.inst_update_ne _ _ _ _ hj]
            exact h.refine j
        · have := h.inode j n
          rw [node_vst] at this ⊢
          by_cases hj : j = r
          · subst hj
            rw [Function.update_self, TroImpl.node_doDeliver]
            split_ifs with hn
            · subst hn
              simp only [hp', TroImpl.instOf, Instances.inst_setInst, ite_true]
              rw [hσr]
            · rw [ite_eq_right hn] at this
              exact this
          · rw [Function.update_of_ne hj]
            split_ifs at this ⊢ with hn
            · simp only [hp', TroImpl.instOf, Instances.inst_setInst, ite_eq_right hj]
              exact this
            · exact this
        · by_cases hj : j = r
          · subst hj
            rw [Function.update_self]
            exact h.iasks j
          · rw [Function.update_of_ne hj]
            exact h.iasks j
        · by_cases hj : j = r
          · subst hj
            rw [Function.update_self]
            exact h.irbc j
          · rw [Function.update_of_ne hj]
            exact h.irbc j
        · by_cases hj : j = r
          · subst hj
            rw [Function.update_self]
            exact h.iicg j
          · rw [Function.update_of_ne hj]
            exact h.iicg j
      obtain ⟨stJ2, σ2, hr2, h2, hv2⟩ := ih p' _ _ hact' h'
        (valid_reach_valid hv (ProbSemantics.reachable_dist_single_root (reach_step hstepJ) _
          List.mem_cons_self))
      exact ⟨stJ2, σ2, (reach_step hstepJ).trans hr2, h2, hv2⟩

/-- Node `nid` votes in the TRO instances (`addValidVote` steps of their implementations). -/
theorem sim_troVoteAll {st : (J.withTro T).State} {nid : ℕ} (hp : nid ∈ participants)
    (hh : nodeIsByz nid = false) (sJ : J.NodeState) (Y1 : J.base.State × RbcState)
    (L : List (TroId × ConsensusVal)) :
    ∀ (w : Instances T.NodeState) (G : TroState) (σ : TroId → T.State),
      TroSim RT (vst st nid (sJ, w)) (Y1, G) σ → (∀ r, troInstSem.ValidState (G.inst r)) →
      ∃ σ', TroSim RT (vst st nid (sJ, T.voteAll nid L w)) (Y1, G.voteAll nid L) σ' ∧
        ∀ r, troInstSem.ValidState ((G.voteAll nid L).inst r) := by
  induction L with
  | nil => exact fun w G σ h hG => ⟨σ, h, hG⟩
  | cons q L ih =>
    intro w G σ h hG
    obtain ⟨r, v⟩ := q
    have hσr : T.node (σ r) nid = T.instOf nid w r := by
      have := h.inode r nid
      rwa [node_vst, ite_eq_left rfl] at this
    have hact : r ∈ w.activated ↔ (nid, r) ∈ G.activations := by
      have := h.actT nid r
      rwa [node_vst, ite_eq_left rfl] at this
    simp only [TroImpl.voteAll, TroState.voteAll, List.foldl_cons]
    by_cases ha : r ∈ w.activated
    · rw [ite_eq_left ha, ite_eq_left (hact.1 ha)]
      have h1 : TroSim RT (vst st nid (sJ, w.setInst r (T.addValidVote nid v (T.instOf nid w r))))
          (Y1, G.update r ((G.inst r).addValidVote nid v))
          (Function.update σ r (T.doAddValidVote nid v (σ r))) := by
        refine h.istep (fun n => ?_) (fun n => ?_) (fun n r' hr' => ?_) (fun n => ?_)
          (fun m hm => hm) rfl h.asksJ h.rbcJ (fun r' _ => h.iasks r') (h.iasks r)
          (fun r' _ => h.irbc r') (h.irbc r) (fun _ _ => rfl) (h.iicg r) rfl h.canonA h.canonE
          h.canonR rfl rfl (fun r' hr' => TroState.inst_update_ne _ _ _ _ hr') ?_
          (.step (h.valid r) (.addValidVote hp hh))
        · rw [node_vst, node_vst]
          split_ifs <;> rfl
        · rw [node_vst, node_vst]
          split_ifs <;> rfl
        · rw [node_vst, node_vst]
          split_ifs
          · simp only [TroImpl.instOf, Instances.inst_setInst, ite_eq_right hr']
          · rfl
        · have := h.inode r n
          rw [node_vst] at this
          rw [TroImpl.node_doAddValidVote, node_vst]
          split_ifs with hn
          · subst hn
            simp only [TroImpl.instOf, Instances.inst_setInst, ite_true]
            rw [hσr]
          · rw [ite_eq_right hn] at this
            exact this
        · rw [TroState.inst_update_eq]
          exact RT.refine_add_valid_vote nid v (σ r) (G.inst r) (h.valid r) (hG r) (h.refine r)
            hp hh
      refine ih _ _ _ h1 fun r' => ?_
      by_cases hr' : r' = r
      · subst hr'
        rw [TroState.inst_update_eq]
        exact .step (hG r') (Or.inl (.addValidVote hp hh))
      · rw [TroState.inst_update_ne _ _ _ _ hr']
        exact hG r'
    · rw [ite_eq_right ha, ite_eq_right (fun h' => ha (hact.2 h'))]
      exact ih w G σ h hG

/-- Node `nid` proposes in the TRO instances (`propose` steps of their implementations). -/
theorem sim_troProposeAll {st : (J.withTro T).State} {nid : ℕ} (hp : nid ∈ participants)
    (hh : nodeIsByz nid = false) (sJ : J.NodeState) (Y1 : J.base.State × RbcState)
    (L : List (TroId × ConsensusVal)) :
    ∀ (w : Instances T.NodeState) (G : TroState) (σ : TroId → T.State),
      TroSim RT (vst st nid (sJ, w)) (Y1, G) σ → (∀ r, troInstSem.ValidState (G.inst r)) →
      ∃ σ', TroSim RT (vst st nid (sJ, T.proposeAll nid L w)) (Y1, G.proposeAll nid L) σ' ∧
        ∀ r, troInstSem.ValidState ((G.proposeAll nid L).inst r) := by
  induction L with
  | nil => exact fun w G σ h hG => ⟨σ, h, hG⟩
  | cons q L ih =>
    intro w G σ h hG
    obtain ⟨r, v⟩ := q
    have hσr : T.node (σ r) nid = T.instOf nid w r := by
      have := h.inode r nid
      rwa [node_vst, ite_eq_left rfl] at this
    have hact : r ∈ w.activated ↔ (nid, r) ∈ G.activations := by
      have := h.actT nid r
      rwa [node_vst, ite_eq_left rfl] at this
    have hpre := RT.propose_pre_iff nid (σ r) (G.inst r) (h.valid r) (hG r) (h.refine r) hp hh
    rw [hσr] at hpre
    simp only [TroImpl.proposeAll, TroState.proposeAll, List.foldl_cons]
    by_cases ha : r ∈ w.activated ∧ T.hasProposed nid (T.instOf nid w r) = false
    · rw [ite_eq_left ha, ite_eq_left ⟨hact.1 ha.1, hpre.1 ha.2⟩]
      have hhp : T.hasProposed nid (T.node (σ r) nid) = false := by rw [hσr]; exact ha.2
      have h1 : TroSim RT (vst st nid (sJ, w.setInst r (T.propose nid v (T.instOf nid w r))))
          (Y1, G.update r ((G.inst r).propose nid v))
          (Function.update σ r (T.doPropose nid v (σ r))) := by
        refine h.istep (fun n => ?_) (fun n => ?_) (fun n r' hr' => ?_) (fun n => ?_)
          (fun m hm => hm) rfl h.asksJ h.rbcJ (fun r' _ => h.iasks r') (h.iasks r)
          (fun r' _ => h.irbc r') (h.irbc r) (fun _ _ => rfl) (h.iicg r) rfl h.canonA h.canonE
          h.canonR rfl rfl (fun r' hr' => TroState.inst_update_ne _ _ _ _ hr') ?_
          (.step (h.valid r) (.propose hp hh hhp))
        · rw [node_vst, node_vst]
          split_ifs <;> rfl
        · rw [node_vst, node_vst]
          split_ifs <;> rfl
        · rw [node_vst, node_vst]
          split_ifs
          · simp only [TroImpl.instOf, Instances.inst_setInst, ite_eq_right hr']
          · rfl
        · have := h.inode r n
          rw [node_vst] at this
          rw [TroImpl.node_doPropose, node_vst]
          split_ifs with hn
          · subst hn
            simp only [TroImpl.instOf, Instances.inst_setInst, ite_true]
            rw [hσr]
          · rw [ite_eq_right hn] at this
            exact this
        · rw [TroState.inst_update_eq]
          exact RT.refine_propose nid v (σ r) (G.inst r) (h.valid r) (hG r) (h.refine r) hp hh hhp
      refine ih _ _ _ h1 fun r' => ?_
      by_cases hr' : r' = r
      · subst hr'
        rw [TroState.inst_update_eq]
        exact .step (hG r') (Or.inl (.propose (hpre.1 ha.2) hh))
      · rw [TroState.inst_update_ne _ _ _ _ hr']
        exact hG r'
    · rw [ite_eq_right ha, ite_eq_right (fun h' => ha ⟨hact.2 h'.1, hpre.2 h'.2⟩)]
      exact ih w G σ h hG

theorem sim_local {st : (J.withTro T).State} {stJ : J.State} {σ : TroId → T.State}
    {D : Dist (J.withTro T).State} (h : TroSim RT st stJ σ) (hv : J.sem.ValidState stJ)
    (hstep : (J.withTro T).LocalProbStep st D) :
    ∃ DJ0 DJ, J.localProbSem.Reachable [(stJ, 1)] DJ0 ∧ DJ0.Perm DJ ∧
      List.Forall₂ (fun e e' => (∃ σ', TroSim RT e.1 e'.1 σ') ∧ e.2 = e'.2) D DJ := by
  have hnode : ∀ n, ((J.withTro T).base.node st.1.1 n).1 = J.base.node stJ.1.1 n := h.node
  have hDv := (J.withTro T).localProbStep_valid hstep
  cases hstep with
  | base hb =>
    cases hb with
    | base hb =>
      cases hb with
      | @deliver nid msg _ h1 h2 hmsg =>
        refine sim_base h (X0 := (J.withTro T).base.doDeliver nid msg st.1.1)
          (.deliver h1 h2 (h.sent _ hmsg)) (fun n => ?_) h.sent h.crh rfl rfl
        rw [MvaImpl.node_doDeliver, MvaImpl.node_doDeliver]
        split_ifs with hn
        · subst hn
          exact Prod.ext (congrArg (J.handleMsg n msg) (hnode n)) rfl
        · exact Prod.ext (hnode n) rfl
      | @send nid _ h1 h2 =>
        refine sim_base h (X0 := (J.withTro T).base.doSend nid st.1.1) (.send h1 h2)
          (fun n => ?_) (fun m hm => ?_) h.crh rfl rfl
        · rw [MvaImpl.node_doSend, MvaImpl.node_doSend]
          split_ifs with hn
          · subst hn
            exact Prod.ext (congrArg (fun x => (J.send n x).1) (hnode n)) rfl
          · exact Prod.ext (hnode n) rfl
        · change m ∈ (J.send nid ((J.withTro T).base.node st.1.1 nid).1).2.map (nid, ·) ++
            st.1.1.sent at hm
          change m ∈ (J.send nid (J.base.node stJ.1.1 nid)).2.map (nid, ·) ++ stJ.1.1.sent
          rw [hnode nid] at hm
          rcases List.mem_append.1 hm with hm | hm
          · exact List.mem_append_left _ hm
          · exact List.mem_append_right _ (h.sent _ hm)
      | @crhCallEval nid _ h1 h2 =>
        refine sim_base h (X0 := (J.withTro T).base.doCrhCallEval nid st.1.1)
          (.crhCallEval h1 h2) (fun n => ?_) h.sent ?_ rfl rfl
        · rw [MvaImpl.node_doCrhCallEval, MvaImpl.node_doCrhCallEval]
          split_ifs with hn
          · subst hn
            exact Prod.ext (congrArg (fun x => (J.crhCallEval n x).1) (hnode n)) rfl
          · exact Prod.ext (hnode n) rfl
        · change st.1.1.crh.callEvalAll nid
            (J.crhCallEval nid ((J.withTro T).base.node st.1.1 nid).1).2 = _
          rw [h.crh, hnode]
          rfl
      | @crhDelivEval nid str hh _ h1 h2 h3 h4 =>
        rw [h.crh] at h3 h4
        refine sim_base h (X0 := (J.withTro T).base.doCrhDelivEval nid str hh st.1.1)
          (.crhDelivEval h1 h2 h3 h4) (fun n => ?_) h.sent ?_ rfl rfl
        · rw [MvaImpl.node_doCrhDelivEval, MvaImpl.node_doCrhDelivEval]
          split_ifs with hn
          · subst hn
            exact Prod.ext (congrArg (J.crhHandleDelivEval n str hh) (hnode n)) rfl
          · exact Prod.ext (hnode n) rfl
        · change st.1.1.crh.delivEval nid str = _
          rw [h.crh]
          rfl
      | @crhByzCall nid str _ h1 h2 =>
        refine sim_base h (X0 := (J.withTro T).base.doCrhByzCall nid str st.1.1)
          (.crhByzCall (str := str) h1 h2) (fun n => Prod.ext (hnode n) rfl) h.sent ?_ rfl rfl
        change st.1.1.crh.byzCall nid str = _
        rw [h.crh]
        rfl
      | @crhFix str hh _ hfix =>
        rw [h.crh] at hfix
        refine sim_base h (X0 := (J.withTro T).base.doCrhFix str hh st.1.1) (.crhFix hfix)
          (fun n => Prod.ext (hnode n) rfl) h.sent ?_ rfl rfl
        change st.1.1.crh.fix str hh = _
        rw [h.crh]
        rfl
      | @pollReturn nid _ h1 h2 h3 =>
        have h3' : J.tryReturn nid (J.base.node stJ.1.1 nid) = none := by
          rw [← hnode]
          exact h3
        exact sim_base h (X0 := (J.withTro T).base.doPollReturn nid st.1.1)
          (.pollReturn h1 h2 h3') (fun n => Prod.ext (hnode n) rfl) h.sent h.crh rfl rfl
      | @byzSend nid payload _ h1 h2 =>
        refine sim_base h (X0 := (J.withTro T).base.doByzSend nid payload st.1.1)
          (Y0 := J.base.doByzSend nid payload stJ.1.1) (.byzSend h1 h2)
          (fun n => Prod.ext (hnode n) rfl) (fun m hm => ?_) h.crh rfl rfl
        rcases List.mem_cons.1 hm with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (h.sent _ hm)
      | @asksActivate nid _ h1 h2 =>
        have hY := LocalProbStep.base (J := J) (MvaImplWithRBC.LocalProbStep.base
          (MvaImpl.LocalProbStep.asksActivate (I := J.base) (st := stJ.1.1) h1 h2))
        simp only [List.map_cons, List.map_nil] at hY ⊢
        set s := (J.withTro T).node st nid with hs
        have hJn : J.node stJ nid = s.1 := (h.node nid).symm
        have hnd := h.nodup nid
        have hL := TroImpl.callList_filterMap (J.asksActivate nid s.1).2 protoId T.asksActivate
          troInstId unown (fun o x => by rw [protoId_eq_ownId, unown_ownId]; simp [eq_comm])
          (fun o r x => by rw [troInstId_eq_ownId, unown_ownId]; simp [eq_comm]) nid s.2 hnd
        refine sim_call J.asksActivate T.asksActivate troInstId
          (fun _ σr => T.doAsksActivate nid σr) (fun _ _ => .asksActivate h1 h2) h hv hY
          (fun n => ?_) (fun n => ?_) (fun _ σr n => T.node_doAsksActivate nid σr n)
          (fun _ _ => rfl) (fun m hm => h.sent m hm) h.crh rfl rfl
          ⟨?_, h.rbcJ, fun r => ⟨?_, by split_ifs <;> exact h.irbc r⟩⟩ (fun n d hd => ?_)
          (fun n e he => h.canonE n e (by
            rwa [show st.1.1.asks.evalCalls = _ from (AsksState.evalCalls_activateAll _ _ _).symm]))
          h.canonR
        · change (J.withTro T).base.node ((J.withTro T).base.doAsksActivate nid st.1.1) n = _
          rw [MvaImpl.node_doAsksActivate]
          rfl
        · change J.base.node (J.base.doAsksActivate nid stJ.1.1) n = _
          rw [MvaImpl.node_doAsksActivate]
        · have := AsksRel.activateAll nid ((J.asksActivate nid s.1).2.map protoId ++
            (T.callAll T.asksActivate troInstId nid s.2).2) h.asksJ
          rw [hL none] at this
          change AsksRel none (stJ.1.1.asks.activateAll nid
              (J.asksActivate nid (J.node stJ nid)).2) _
          rw [hJn]
          exact this
        · have := AsksRel.activateAll nid ((J.asksActivate nid s.1).2.map protoId ++
            (T.callAll T.asksActivate troInstId nid s.2).2) (h.iasks r)
          rw [hL (some r)] at this
          dsimp only at this
          split_ifs at this ⊢ with hr
          · change AsksRel (some r)
              ((σ r).asks.activateAll nid (T.asksActivate nid (T.node (σ r) nid)).2) _
            rw [h.inode r nid]
            exact this
          · exact this
        · change (n, d) ∈ (st.1.1.asks.activateAll nid ((J.asksActivate nid s.1).2.map protoId ++
            (T.callAll T.asksActivate troInstId nid s.2).2)).activations at hd
          rcases (AsksState.mem_activateAll _ _ _ _ _).1 hd with ⟨-, hd⟩ | hd
          · rcases TroImpl.mem_callList hnd hd with ⟨x, rfl⟩ | ⟨r, x, rfl⟩
            · exact ⟨none, x, rfl⟩
            · exact ⟨some r, x, rfl⟩
          · exact h.canonA n d hd
      | @asksDeal nid _ h1 h2 =>
        have hY := LocalProbStep.base (J := J) (MvaImplWithRBC.LocalProbStep.base
          (MvaImpl.LocalProbStep.asksDeal (I := J.base) (st := stJ.1.1) h1 h2))
        simp only [List.map_cons, List.map_nil] at hY ⊢
        set s := (J.withTro T).node st nid with hs
        have hJn : J.node stJ nid = s.1 := (h.node nid).symm
        have hnd := h.nodup nid
        have hL := TroImpl.callList_filterMap (J.asksDeal nid s.1).2 protoFrame T.asksDeal
          instFrame unownTag
          (fun o x => by
            rw [show protoFrame x = ownerFrame none x from rfl, unownTag_ownerFrame]
            simp [eq_comm])
          (fun o r x => by
            rw [show instFrame r x = ownerFrame (some r) x from rfl, unownTag_ownerFrame]
            simp [eq_comm])
          nid s.2 hnd
        refine sim_call J.asksDeal T.asksDeal instFrame
          (fun _ σr => T.doAsksDeal nid σr) (fun _ _ => .asksDeal h1 h2) h hv hY
          (fun n => ?_) (fun n => ?_) (fun _ σr n => T.node_doAsksDeal nid σr n)
          (fun _ _ => rfl) (fun m hm => h.sent m hm) h.crh rfl rfl
          ⟨?_, h.rbcJ, fun r => ⟨?_, by split_ifs <;> exact h.irbc r⟩⟩
              (fun n d hd => h.canonA n d (by
            change (n, d) ∈ (st.1.1.asks.dealAll nid _).activations at hd
            rwa [(AsksState.activations_dealAll _ _ _).1] at hd)) (fun n e he => h.canonE n e (by
            change (n, e) ∈ (st.1.1.asks.dealAll nid _).evalCalls at he
            rwa [(AsksState.activations_dealAll _ _ _).2] at he)) h.canonR
        · change (J.withTro T).base.node ((J.withTro T).base.doAsksDeal nid st.1.1) n = _
          rw [MvaImpl.node_doAsksDeal]
          rfl
        · change J.base.node (J.base.doAsksDeal nid stJ.1.1) n = _
          rw [MvaImpl.node_doAsksDeal]
        · have := AsksRel.dealAll nid ((J.asksDeal nid s.1).2.map (protoFrame) ++
            (T.callAll T.asksDeal (instFrame) nid s.2).2) h.asksJ
          rw [hL none] at this
          change AsksRel none (stJ.1.1.asks.dealAll nid (J.asksDeal nid (J.node stJ nid)).2) _
          rw [hJn]
          exact this
        · have := AsksRel.dealAll nid ((J.asksDeal nid s.1).2.map (protoFrame) ++
            (T.callAll T.asksDeal (instFrame) nid s.2).2) (h.iasks r)
          rw [hL (some r)] at this
          dsimp only at this
          split_ifs at this ⊢ with hr
          · change AsksRel (some r)
              ((σ r).asks.dealAll nid (T.asksDeal nid (T.node (σ r) nid)).2) _
            rw [h.inode r nid]
            exact this
          · exact this
      | @asksReconstruct nid _ h1 h2 =>
        have hY := LocalProbStep.base (J := J) (MvaImplWithRBC.LocalProbStep.base
          (MvaImpl.LocalProbStep.asksReconstruct (I := J.base) (st := stJ.1.1) h1 h2))
        simp only [List.map_cons, List.map_nil] at hY ⊢
        set s := (J.withTro T).node st nid with hs
        have hJn : J.node stJ nid = s.1 := (h.node nid).symm
        have hnd := h.nodup nid
        have hL := TroImpl.callList_filterMap (J.asksReconstruct nid s.1).2 protoId
            T.asksReconstruct
          troInstId unown (fun o x => by rw [protoId_eq_ownId, unown_ownId]; simp [eq_comm])
          (fun o r x => by rw [troInstId_eq_ownId, unown_ownId]; simp [eq_comm]) nid s.2 hnd
        refine sim_call J.asksReconstruct T.asksReconstruct troInstId
          (fun _ σr => T.doAsksReconstruct nid σr) (fun _ _ => .asksReconstruct h1 h2) h hv hY
          (fun n => ?_) (fun n => ?_) (fun _ σr n => T.node_doAsksReconstruct nid σr n)
          (fun _ _ => rfl) (fun m hm => h.sent m hm) h.crh rfl rfl
          ⟨?_, h.rbcJ, fun r => ⟨?_, by split_ifs <;> exact h.irbc r⟩⟩
              (fun n d hd => h.canonA n d (by
            change (n, d) ∈ (st.1.1.asks.reconstructAll nid _).activations at hd
            rwa [(AsksState.activations_reconstructAll _ _ _).1] at hd))
                (fun n e he => h.canonE n e (by
            change (n, e) ∈ (st.1.1.asks.reconstructAll nid _).evalCalls at he
            rwa [(AsksState.activations_reconstructAll _ _ _).2] at he)) h.canonR
        · change (J.withTro T).base.node ((J.withTro T).base.doAsksReconstruct nid st.1.1) n = _
          rw [MvaImpl.node_doAsksReconstruct]
          rfl
        · change J.base.node (J.base.doAsksReconstruct nid stJ.1.1) n = _
          rw [MvaImpl.node_doAsksReconstruct]
        · have := AsksRel.reconstructAll nid ((J.asksReconstruct nid s.1).2.map (protoId) ++
            (T.callAll T.asksReconstruct (troInstId) nid s.2).2) h.asksJ
          rw [hL none] at this
          change AsksRel none (stJ.1.1.asks.reconstructAll nid
              (J.asksReconstruct nid (J.node stJ nid)).2) _
          rw [hJn]
          exact this
        · have := AsksRel.reconstructAll nid ((J.asksReconstruct nid s.1).2.map (protoId) ++
            (T.callAll T.asksReconstruct (troInstId) nid s.2).2) (h.iasks r)
          rw [hL (some r)] at this
          dsimp only at this
          split_ifs at this ⊢ with hr
          · change AsksRel (some r)
              ((σ r).asks.reconstructAll nid (T.asksReconstruct nid (T.node (σ r) nid)).2) _
            rw [h.inode r nid]
            exact this
          · exact this
      | @asksCallEval nid _ h1 h2 =>
        have hY := LocalProbStep.base (J := J) (MvaImplWithRBC.LocalProbStep.base
          (MvaImpl.LocalProbStep.asksCallEval (I := J.base) (st := stJ.1.1) h1 h2))
        simp only [List.map_cons, List.map_nil] at hY ⊢
        set s := (J.withTro T).node st nid with hs
        have hJn : J.node stJ nid = s.1 := (h.node nid).symm
        have hnd := h.nodup nid
        have hL := TroImpl.callList_filterMap (J.asksCallEval nid s.1).2
            (fun e => (protoId e.1, e.2))
          T.asksCallEval (fun r e => (troInstId r e.1, e.2)) AsksRel.unownE
          (fun o x => by cases o <;> simp [AsksRel.unownE, protoId_eq_ownId, unown_ownId])
          (fun o r x => by
            cases o <;> simp [AsksRel.unownE, troInstId_eq_ownId, unown_ownId, eq_comm])
          nid s.2 hnd
        refine sim_call J.asksCallEval T.asksCallEval (fun r e => (troInstId r e.1, e.2))
          (fun _ σr => T.doAsksCallEval nid σr) (fun _ _ => .asksCallEval h1 h2) h hv hY
          (fun n => ?_) (fun n => ?_) (fun _ σr n => T.node_doAsksCallEval nid σr n)
          (fun _ _ => rfl) (fun m hm => h.sent m hm) h.crh rfl rfl
          ⟨?_, h.rbcJ, fun r => ⟨?_, by split_ifs <;> exact h.irbc r⟩⟩
              (fun n d hd => h.canonA n d (by
            change (n, d) ∈ (st.1.1.asks.callEvalAll nid _).activations at hd
            rwa [AsksState.activations_callEvalAll] at hd)) (fun n e he => ?_) h.canonR
        · change (J.withTro T).base.node ((J.withTro T).base.doAsksCallEval nid st.1.1) n = _
          rw [MvaImpl.node_doAsksCallEval]
          rfl
        · change J.base.node (J.base.doAsksCallEval nid stJ.1.1) n = _
          rw [MvaImpl.node_doAsksCallEval]
        · have := AsksRel.callEvalAll nid
            ((J.asksCallEval nid s.1).2.map (fun e => (protoId e.1, e.2)) ++
            (T.callAll T.asksCallEval (fun r e => (troInstId r e.1, e.2)) nid s.2).2) h.asksJ
          rw [hL none] at this
          change AsksRel none (stJ.1.1.asks.callEvalAll nid
              (J.asksCallEval nid (J.node stJ nid)).2) _
          rw [hJn]
          exact this
        · have := AsksRel.callEvalAll nid
            ((J.asksCallEval nid s.1).2.map (fun e => (protoId e.1, e.2)) ++
            (T.callAll T.asksCallEval (fun r e => (troInstId r e.1, e.2)) nid s.2).2) (h.iasks r)
          rw [hL (some r)] at this
          dsimp only at this
          split_ifs at this ⊢ with hr
          · change AsksRel (some r)
              ((σ r).asks.callEvalAll nid (T.asksCallEval nid (T.node (σ r) nid)).2) _
            rw [h.inode r nid]
            exact this
          · exact this
        · change (n, e) ∈ (st.1.1.asks.callEvalAll nid ((J.asksCallEval nid s.1).2.map
            (fun e => (protoId e.1, e.2)) ++ (T.callAll T.asksCallEval
              (fun r e => (troInstId r e.1, e.2)) nid s.2).2)).evalCalls at he
          rcases AsksState.mem_evalCalls_callEvalAll _ _ _ _ _ he with ⟨-, he⟩ | he
          · rcases TroImpl.mem_callList hnd he with ⟨x, rfl⟩ | ⟨r, x, rfl⟩
            · exact ⟨none, x.1, rfl⟩
            · exact ⟨some r, x.1, rfl⟩
          · exact h.canonE n e he
      | @asksDelivDeal nid d _ h1 h2 h3 h4 =>
        obtain ⟨o, x, rfl⟩ := h.canonA nid d h3
        simp only [List.map_cons, List.map_nil]
        set s := (J.withTro T).node st nid with hs
        have hK : ∀ n, (J.withTro T).node ((J.withTro T).lift st ((J.withTro T).rbcBase.lift st.1
            ((J.withTro T).base.doAsksDelivDeal nid (ownId o x) st.1.1))) n =
            if n = nid then J.routeId T nid (ownId o x) (J.asksHandleDelivDeal nid)
              (T.asksHandleDelivDeal nid) s else (J.withTro T).node st n :=
          fun n => MvaImpl.node_doAsksDelivDeal _ _ _ _ _
        cases o with
        | none =>
          have hY := LocalProbStep.base (J := J) (MvaImplWithRBC.LocalProbStep.base
            (MvaImpl.LocalProbStep.asksDelivDeal (I := J.base) (st := stJ.1.1) (d := x) h1 h2
              ((h.asksJ.act nid x).2 h3) ((h.asksJ.deals x).2 h4)))
          simp only [List.map_cons, List.map_nil] at hY
          refine sim_point (reach_step hY) (σ' := σ) (h.jgen (fun n => ?_) h.sent h.crh
            (h.asksJ.delivDeal_own nid x) h.rbcJ
            (fun r => (h.iasks r).delivDeal_other nid (by rw [unown_ownId]; simp)) h.irbc
            h.canonA h.canonE h.canonR rfl rfl)
          rw [hK]
          change _ = (J.base.node (J.base.doAsksDelivDeal nid x stJ.1.1) n, _)
          rw [MvaImpl.node_doAsksDelivDeal]
          split_ifs with hn
          · subst hn
            rw [routeId_none]
            exact Prod.ext (congrArg (J.asksHandleDelivDeal n x) (hnode n)) rfl
          · exact Prod.ext (hnode n) rfl
        | some r =>
          have hI : T.LocalProbStep (σ r) [(T.doAsksDelivDeal nid x (σ r), 1)] :=
            .asksDelivDeal h1 h2 (((h.iasks r).act nid x).2 h3) (((h.iasks r).deals x).2 h4)
          obtain ⟨stJ', hreach, hJ1, hJact, hJinst, href, hvσ, -⟩ :=
            tro_inst_det RT hv (h.valid r) (h.refine r) hI
          refine sim_point hreach (h.istep (σr := T.doAsksDelivDeal nid x (σ r)) (fun n => ?_)
            (fun n => ?_) (fun n r' hr' => ?_) (fun n => ?_) (fun m hm => hm) rfl
            (h.asksJ.delivDeal_other nid (by rw [unown_ownId]; simp)) h.rbcJ
            (fun r' hr' => (h.iasks r').delivDeal_other nid
              (by rw [unown_ownId, ite_eq_right (by simpa using Ne.symm hr')]))
            ((h.iasks r).delivDeal_own nid x) (fun r' _ => h.irbc r') (h.irbc r)
            (fun _ _ => rfl) (h.iicg r) rfl h.canonA h.canonE h.canonR hJ1 hJact hJinst href hvσ)
          · rw [hK]
            split_ifs with hn
            · rw [hn, routeId_some]
            · rfl
          · rw [hK]
            split_ifs with hn
            · rw [hn, routeId_some]
              rfl
            · rfl
          · rw [hK]
            split_ifs with hn
            · rw [hn, routeId_some]
              simp only [TroImpl.instOf, Instances.inst_setInst, ite_eq_right hr']
              rfl
            · rfl
          · rw [TroImpl.node_doAsksDelivDeal, hK]
            split_ifs with hn
            · subst hn
              rw [routeId_some, h.inode r n]
              simp only [TroImpl.instOf, Instances.inst_setInst]
              rfl
            · exact h.inode r n
      | @asksDelivEval nid e v _ h1 h2 h3 h4 =>
        obtain ⟨o, x, he⟩ := h.canonE nid e h3
        obtain ⟨e1, e2⟩ := e
        simp only at he
        subst he
        simp only [List.map_cons, List.map_nil]
        set s := (J.withTro T).node st nid with hs
        have hK : ∀ n, (J.withTro T).node ((J.withTro T).lift st ((J.withTro T).rbcBase.lift st.1
            ((J.withTro T).base.doAsksDelivEval nid (ownId o x, e2) v st.1.1))) n =
            if n = nid then J.routeId T nid (ownId o x)
                (fun d => J.asksHandleDelivEval nid (d, e2) v)
              (fun d => T.asksHandleDelivEval nid (d, e2) v) s else (J.withTro T).node st n :=
          fun n => MvaImpl.node_doAsksDelivEval _ _ _ _ _ _
        cases o with
        | none =>
          have hY := LocalProbStep.base (J := J) (MvaImplWithRBC.LocalProbStep.base
            (MvaImpl.LocalProbStep.asksDelivEval (I := J.base) (st := stJ.1.1) (e := (x, e2))
              h1 h2 ((h.asksJ.evalCalls nid x e2).2 h3) (by rw [h.asksJ.evals]; exact h4)))
          simp only [List.map_cons, List.map_nil] at hY
          refine sim_point (reach_step hY) (σ' := σ) (h.jgen (fun n => ?_) h.sent h.crh
            (h.asksJ.delivEval_own nid x e2) h.rbcJ
            (fun r => (h.iasks r).delivEval_other nid (by simp [unown_ownId])) h.irbc
            h.canonA h.canonE h.canonR rfl rfl)
          rw [hK]
          change _ = (J.base.node (J.base.doAsksDelivEval nid (x, e2) v stJ.1.1) n, _)
          rw [MvaImpl.node_doAsksDelivEval]
          split_ifs with hn
          · subst hn
            rw [routeId_none]
            exact Prod.ext (congrArg (J.asksHandleDelivEval n (x, e2) v) (hnode n)) rfl
          · exact Prod.ext (hnode n) rfl
        | some r =>
          have hI : T.LocalProbStep (σ r) [(T.doAsksDelivEval nid (x, e2) v (σ r), 1)] :=
            .asksDelivEval h1 h2 (((h.iasks r).evalCalls nid x e2).2 h3)
              (by rw [(h.iasks r).evals]; exact h4)
          obtain ⟨stJ', hreach, hJ1, hJact, hJinst, href, hvσ, -⟩ :=
            tro_inst_det RT hv (h.valid r) (h.refine r) hI
          refine sim_point hreach (h.istep (σr := T.doAsksDelivEval nid (x, e2) v (σ r))
            (fun n => ?_) (fun n => ?_) (fun n r' hr' => ?_) (fun n => ?_) (fun m hm => hm) rfl
            (h.asksJ.delivEval_other nid (by simp [unown_ownId])) h.rbcJ
            (fun r' hr' => (h.iasks r').delivEval_other nid
              (by simp only; rw [unown_ownId, ite_eq_right (by simpa using Ne.symm hr')]))
            ((h.iasks r).delivEval_own nid x e2) (fun r' _ => h.irbc r') (h.irbc r)
            (fun _ _ => rfl) (h.iicg r) rfl h.canonA h.canonE h.canonR hJ1 hJact hJinst href hvσ)
          · rw [hK]
            split_ifs with hn
            · rw [hn, routeId_some]
            · rfl
          · rw [hK]
            split_ifs with hn
            · rw [hn, routeId_some]
              rfl
            · rfl
          · rw [hK]
            split_ifs with hn
            · rw [hn, routeId_some]
              simp only [TroImpl.instOf, Instances.inst_setInst, ite_eq_right hr']
              rfl
            · rfl
          · rw [TroImpl.node_doAsksDelivEval, hK]
            split_ifs with hn
            · subst hn
              rw [routeId_some, h.inode r n]
              simp only [TroImpl.instOf, Instances.inst_setInst]
              rfl
            · exact h.inode r n
      | @asksAdversary Dp _ hD =>
        cases hD with
        | @dealByz nid tag vmap _ h1 h2 h3 h4 =>
          simp only [MvaImpl.asksAdversaryDist, List.map_cons, List.map_nil]
          cases hto : tagOwner tag with
          | none =>
            have hu : ∀ o, unown o (nid, tag) = none := fun o => by simp [unown, unownTag, hto]
            exact sim_point .refl (σ' := σ) (h.jgen (fun n => Prod.ext (hnode n) rfl) h.sent h.crh
              (h.asksJ.dealByz_other (hu none) vmap) h.rbcJ
              (fun r => (h.iasks r).dealByz_other (hu (some r)) vmap) h.irbc h.canonA h.canonE
              h.canonR rfl rfl)
          | some ot =>
            obtain ⟨o, t⟩ := ot
            have htag := ownerFrame_of_tagOwner hto
            subst htag
            cases o with
            | none =>
              have hY := LocalProbStep.base (J := J) (MvaImplWithRBC.LocalProbStep.base
                (MvaImpl.LocalProbStep.asksAdversary (I := J.base) (st := stJ.1.1)
                  (AsksProbLStep.dealByz (tag := t) (vmap := vmap) h1 h2
                    (fun hd => h3 ((h.asksJ.deals (nid, t)).1 hd)) h4)))
              simp only [MvaImpl.asksAdversaryDist, List.map_cons, List.map_nil] at hY
              exact sim_point (reach_step hY) (σ' := σ) (h.jgen (fun n => Prod.ext (hnode n) rfl)
                h.sent h.crh (h.asksJ.dealByz_own (nid, t) vmap) h.rbcJ
                (fun r => (h.iasks r).dealByz_other (by simp [unown, unownTag_ownerFrame]) vmap)
                    h.irbc h.canonA h.canonE h.canonR
                rfl rfl)
            | some r =>
              have hI : T.LocalProbStep (σ r)
                  [({ σ r with asks := (σ r).asks.dealByz (nid, t) vmap }, 1)] := by
                simpa [TroImpl.asksAdversaryDist] using TroImpl.LocalProbStep.asksAdversary (I := T)
                  (st := σ r) (AsksProbLStep.dealByz (tag := t) (vmap := vmap) h1 h2
                    (fun hd => h3 (((h.iasks r).deals (nid, t)).1 hd)) h4)
              obtain ⟨stJ', hreach, hJ1, hJact, hJinst, href, hvσ, -⟩ :=
                tro_inst_det RT hv (h.valid r) (h.refine r) hI
              exact sim_point hreach
                  (h.istep (σr := { σ r with asks := (σ r).asks.dealByz (nid, t) vmap })
                (fun n => rfl) (fun n => rfl) (fun n r' _ => rfl) (fun n => h.inode r n)
                (fun m hm => hm) rfl (h.asksJ.dealByz_other (by simp [unown, unownTag_ownerFrame])
                    vmap) h.rbcJ
                (fun r' hr' => (h.iasks r').dealByz_other
                    (by simp [unown, unownTag_ownerFrame, Ne.symm hr']) vmap)
                ((h.iasks r).dealByz_own (nid, t) vmap) (fun r' _ => h.irbc r') (h.irbc r)
                (fun _ _ => rfl) (h.iicg r) rfl h.canonA h.canonE h.canonR hJ1 hJact hJinst href
                hvσ)
        | @reconsByz nid d _ h1 h2 h3 =>
          simp only [MvaImpl.asksAdversaryDist, List.map_cons, List.map_nil]
          obtain ⟨d1, d2⟩ := d
          cases hto : tagOwner d2 with
          | none =>
            have hu : ∀ o, unown o (d1, d2) = none := fun o => by simp [unown, unownTag, hto]
            exact sim_point .refl (σ' := σ) (h.jgen (fun n => Prod.ext (hnode n) rfl) h.sent h.crh
              (h.asksJ.reconstruct_other nid (hu none)) h.rbcJ
              (fun r => (h.iasks r).reconstruct_other nid (hu (some r))) h.irbc h.canonA h.canonE
              h.canonR rfl rfl)
          | some ot =>
            obtain ⟨o, t⟩ := ot
            have htag := ownerFrame_of_tagOwner hto
            subst htag
            cases o with
            | none =>
              have hY := LocalProbStep.base (J := J) (MvaImplWithRBC.LocalProbStep.base
                (MvaImpl.LocalProbStep.asksAdversary (I := J.base) (st := stJ.1.1)
                  (AsksProbLStep.reconsByz (d := (d1, t)) h1 h2 h3)))
              simp only [MvaImpl.asksAdversaryDist, List.map_cons, List.map_nil] at hY
              exact sim_point (reach_step hY) (σ' := σ) (h.jgen (fun n => Prod.ext (hnode n) rfl)
                h.sent h.crh (h.asksJ.reconstruct_own nid (d1, t)) h.rbcJ
                (fun r => (h.iasks r).reconstruct_other nid (by simp [unown, unownTag_ownerFrame]))
                    h.irbc h.canonA h.canonE
                h.canonR rfl rfl)
            | some r =>
              have hI : T.LocalProbStep (σ r)
                  [({ σ r with asks := (σ r).asks.reconstruct nid (d1, t) }, 1)] := by
                simpa [TroImpl.asksAdversaryDist] using TroImpl.LocalProbStep.asksAdversary (I := T)
                  (st := σ r) (AsksProbLStep.reconsByz (d := (d1, t)) h1 h2 h3)
              obtain ⟨stJ', hreach, hJ1, hJact, hJinst, href, hvσ, -⟩ :=
                tro_inst_det RT hv (h.valid r) (h.refine r) hI
              exact sim_point hreach
                  (h.istep (σr := { σ r with asks := (σ r).asks.reconstruct nid (d1, t) })
                (fun n => rfl) (fun n => rfl) (fun n r' _ => rfl) (fun n => h.inode r n)
                (fun m hm => hm) rfl (h.asksJ.reconstruct_other nid
                    (by simp [unown, unownTag_ownerFrame])) h.rbcJ
                (fun r' hr' => (h.iasks r').reconstruct_other nid
                    (by simp [unown, unownTag_ownerFrame, Ne.symm hr']))
                ((h.iasks r).reconstruct_own nid (d1, t)) (fun r' _ => h.irbc r') (h.irbc r)
                (fun _ _ => rfl) (h.iicg r) rfl h.canonA h.canonE h.canonR hJ1 hJact hJinst href
                hvσ)
        | @reveal e _ h1 h2 =>
          obtain ⟨⟨d1, d2⟩, e2⟩ := e
          cases hto : tagOwner d2 with
          | none =>
            have hu : ∀ o, unown o (d1, d2) = none := fun o => by simp [unown, unownTag, hto]
            refine ⟨_, _, reach_split stJ hDv, .refl _, ?_⟩
            refine List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun x hx => ⟨?_, rfl⟩)
            simp only [MvaImpl.asksAdversaryDist, asksRevealDist, List.map_map, List.mem_map,
              Function.comp_apply] at hx
            obtain ⟨v, -, rfl⟩ := hx
            exact ⟨σ, h.jgen (fun n => Prod.ext (hnode n) rfl) h.sent h.crh
              (h.asksJ.reveal_other (hu none) v) h.rbcJ
              (fun r => (h.iasks r).reveal_other (hu (some r)) v) h.irbc h.canonA h.canonE
              h.canonR rfl rfl⟩
          | some ot =>
            obtain ⟨o, t⟩ := ot
            have htag := ownerFrame_of_tagOwner hto
            subst htag
            cases o with
            | none =>
              have hY := LocalProbStep.base (J := J) (MvaImplWithRBC.LocalProbStep.base
                (MvaImpl.LocalProbStep.asksAdversary (I := J.base) (st := stJ.1.1)
                  (AsksProbLStep.reveal (e := ((d1, t), e2)) (h.asksJ.revealable h1)
                    (by rw [h.asksJ.evals]; exact h2))))
              refine ⟨_, _, reach_step hY, .refl _, ?_⟩
              simp only [MvaImpl.asksAdversaryDist, asksRevealDist, List.map_map,
                Function.comp_def]
              exact List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
                (List.forall₂_same.2 fun v _ => ⟨⟨σ, h.jgen (fun n => Prod.ext (hnode n) rfl) h.sent
                  h.crh (h.asksJ.reveal_own (d1, t) e2 v) h.rbcJ
                  (fun r => (h.iasks r).reveal_other (by simp [unown, unownTag_ownerFrame]) v)
                      h.irbc h.canonA h.canonE h.canonR rfl
                  rfl⟩, rfl⟩))
            | some r =>
              have hI := TroImpl.LocalProbStep.asksAdversary (I := T) (st := σ r)
                (AsksProbLStep.reveal (e := ((d1, t), e2)) ((h.iasks r).revealable h1)
                  (by rw [(h.iasks r).evals]; exact h2))
              obtain ⟨DJ0, DJ, hJ, hp, hF⟩ := tro_inst_step RT hv (h.valid r) (h.refine r) hI
              refine ⟨DJ0, DJ, hJ, hp, ?_⟩
              simp only [TroImpl.asksAdversaryDist, MvaImpl.asksAdversaryDist, asksRevealDist,
                List.map_map, Function.comp_def] at hF ⊢
              rw [List.forall₂_map_left_iff] at hF ⊢
              refine forall₂_imp_mem hF fun v _ y _ hvy => ⟨⟨_, h.istep
                (σr := { σ r with asks := (σ r).asks.reveal ((d1, t), e2) v })
                (fun n => rfl) (fun n => rfl) (fun n r' _ => rfl) (fun n => h.inode r n)
                (fun m hm => hm) rfl (h.asksJ.reveal_other (by simp [unown, unownTag_ownerFrame])
                    v) h.rbcJ
                (fun r' hr' => (h.iasks r').reveal_other
                    (by simp [unown, unownTag_ownerFrame, Ne.symm hr']) v)
                ((h.iasks r).reveal_own (d1, t) e2 v) (fun r' _ => h.irbc r') (h.irbc r)
                (fun _ _ => rfl) (h.iicg r) rfl h.canonA h.canonE h.canonR hvy.1.1.1 hvy.1.1.2.1
                hvy.1.1.2.2 hvy.1.2.1 hvy.1.2.2.1⟩, hvy.2⟩
      | @localStep nid _ h1 h2 =>
        set s := (J.withTro T).base.node st.1.1 nid with hs
        have hsJ : J.base.node stJ.1.1 nid = s.1 := (hnode nid).symm
        have hJ := LocalProbStep.base (J := J) (MvaImplWithRBC.LocalProbStep.base
          (MvaImpl.LocalProbStep.localStep (I := J.base) (st := stJ.1.1) h1 h2))
        let Jout : J.NodeState → J.State := fun x =>
          J.lift stJ (J.rbcBase.lift stJ.1 (J.base.doLocalStep nid x stJ.1.1))
        let Kout : J.NodeState → (J.withTro T).State := fun x => (J.withTro T).lift st
          ((J.withTro T).rbcBase.lift st.1 ((J.withTro T).base.doLocalStep nid
            (J.collectTroOutputs T nid (x, T.localStepAll nid s.2)) st.1.1))
        have hDJ : ((J.base.localStepDist nid stJ.1.1).map
            fun e => (J.rbcBase.lift stJ.1 e.1, e.2)).map (fun e => (J.lift stJ e.1, e.2)) =
            (J.localStep nid s.1).map fun e => (Jout e.1, e.2) := by
          simp only [MvaImpl.localStepDist, List.map_map]
          rw [hsJ]
          rfl
        have hD : (((J.withTro T).base.localStepDist nid st.1.1).map
            fun e => ((J.withTro T).rbcBase.lift st.1 e.1, e.2)).map
              (fun e => ((J.withTro T).lift st e.1, e.2)) =
            (J.localStep nid s.1).map fun e => (Kout e.1, e.2) := by
          change ((((J.localStep nid s.1).map fun e =>
            (J.collectTroOutputs T nid (e.1, T.localStepAll nid s.2), e.2)).map fun e =>
              ((J.withTro T).base.doLocalStep nid e.1 st.1.1, e.2)).map
                (fun e => ((J.withTro T).rbcBase.lift st.1 e.1, e.2))).map
                  (fun e => ((J.withTro T).lift st e.1, e.2)) = _
          simp only [List.map_map]
          rfl
        have hper : ∀ e ∈ J.localStep nid s.1,
            ∃ y, J.localProbSem.Reachable [(Jout e.1, 1)] [(y, 1)] ∧
            ∃ σ', TroSim RT (Kout e.1) y σ' := by
          intro e he
          set x := e.1
          have hvx : J.sem.ValidState (Jout x) := valid_reach_valid hv
            (ProbSemantics.reachable_dist_single_root (reach_step hJ) _
              (by rw [hDJ]; exact List.mem_map.2 ⟨e, he, rfl⟩))
          have hJx : ∀ n, J.node (Jout x) n = if n = nid then x else J.node stJ n :=
            fun n => MvaImpl.node_doLocalStep _ _ _ _ n
          have h0 : TroSim RT (vst st nid (x, s.2)) (Jout x) σ := by
            refine h.jstep (fun n => ?_) (fun m hm => h.sent m hm) h.crh rfl rfl rfl rfl rfl rfl
            rw [node_vst, hJx]
            split_ifs with hn
            · subst hn
              rfl
            · exact Prod.ext (h.node n) rfl
          obtain ⟨stJa, σa, hra, ha, hva⟩ :=
            sim_localStepAll h1 h2 x s.2.activated s.2 (Jout x) σ h0 hvx
          obtain ⟨stJb, σb, hrb, hb', hvb⟩ := sim_collect h1 h2
            (T.localStepAll nid s.2).activated (x, T.localStepAll nid s.2) stJa σa
            (fun i hi => hi) ha hva
          refine ⟨stJb, hra.trans hrb, σb, hb'.congrK (fun n => ?_) rfl rfl rfl rfl rfl⟩
          change (J.withTro T).base.node ((J.withTro T).base.doLocalStep nid _ st.1.1) n = _
          rw [MvaImpl.node_doLocalStep, node_vst]
          rfl
        rw [hD]
        obtain ⟨db, hdb, hF⟩ := ProbSemantics.reachable_pointwise J.localProbSem Jout
          (fun x y => ∃ σ', TroSim RT (Kout x) y σ') (J.localStep nid s.1) hper
        exact ⟨db, db, (reach_step hJ).trans (by rw [hDJ]; exact hdb), .refl _,
          List.forall₂_map_left_iff.2 hF⟩
    | @rbcActivate nid _ h1 h2 =>
      have hY := LocalProbStep.base (J := J)
        (MvaImplWithRBC.LocalProbStep.rbcActivate (J := J.rbcBase) (st := stJ.1) h1 h2)
      simp only [List.map_cons, List.map_nil] at hY ⊢
      set s := (J.withTro T).node st nid with hs
      have hJn : J.node stJ nid = s.1 := (h.node nid).symm
      have hnd := h.nodup nid
      have hL := TroImpl.callList_filterMap (J.rbcActivate nid s.1).2 (protoId) T.rbcActivate
        (troInstId) unown (fun o x => by rw [protoId_eq_ownId, unown_ownId]; simp [eq_comm])
            (fun o r x => by rw [troInstId_eq_ownId, unown_ownId]; simp [eq_comm]) nid s.2 hnd
      refine sim_call J.rbcActivate T.rbcActivate (troInstId)
        (fun _ σr => T.doRbcActivate nid σr) (fun _ _ => .rbcActivate h1 h2) h hv hY
        (fun n => ?_) (fun n => ?_) (fun _ σr n => T.node_doRbcActivate nid σr n)
        (fun _ _ => rfl) (fun m hm => h.sent m hm) h.crh rfl rfl
        ⟨h.asksJ, ?_, fun r => ⟨by split_ifs <;> exact h.iasks r, ?_⟩⟩ h.canonA h.canonE
            (fun n i hi => ?_)
      · change (J.withTro T).rbcBase.node ((J.withTro T).rbcBase.doRbcActivate nid st.1) n = _
        rw [MvaImplWithRBC.node_doRbcActivate]
        rfl
      · change J.rbcBase.node (J.rbcBase.doRbcActivate nid stJ.1) n = _
        rw [MvaImplWithRBC.node_doRbcActivate]
      · have := RbcRel.activateAll nid ((J.rbcActivate nid s.1).2.map (protoId) ++
          (T.callAll T.rbcActivate (troInstId) nid s.2).2) h.rbcJ
        rw [hL none] at this
        change RbcRel none (stJ.1.2.activateAll nid (J.rbcActivate nid (J.node stJ nid)).2) _
        rw [hJn]
        exact this
      · have := RbcRel.activateAll nid ((J.rbcActivate nid s.1).2.map (protoId) ++
          (T.callAll T.rbcActivate (troInstId) nid s.2).2) (h.irbc r)
        rw [hL (some r)] at this
        dsimp only at this
        split_ifs at this ⊢ with hr
        · change RbcRel (some r)
            ((σ r).rbc.activateAll nid (T.rbcActivate nid (T.node (σ r) nid)).2) _
          rw [h.inode r nid]
          exact this
        · exact this
      · change (n, i) ∈ (st.1.2.activateAll nid ((J.rbcActivate nid s.1).2.map protoId ++
          (T.callAll T.rbcActivate troInstId nid s.2).2)).activations at hi
        rcases (RbcState.mem_activateAll' _ _ _ _ _).1 hi with ⟨-, hi⟩ | hi
        · rcases TroImpl.mem_callList hnd hi with ⟨x, rfl⟩ | ⟨r, x, rfl⟩
          · exact ⟨none, x, rfl⟩
          · exact ⟨some r, x, rfl⟩
        · exact h.canonR n i hi
    | @rbcBroadcast nid _ h1 h2 =>
      have hY := LocalProbStep.base (J := J)
        (MvaImplWithRBC.LocalProbStep.rbcBroadcast (J := J.rbcBase) (st := stJ.1) h1 h2)
      simp only [List.map_cons, List.map_nil] at hY ⊢
      set s := (J.withTro T).node st nid with hs
      have hJn : J.node stJ nid = s.1 := (h.node nid).symm
      have hnd := h.nodup nid
      have hL := TroImpl.callList_filterMap (J.rbcBroadcast nid s.1).2
          (fun b => (protoFrame b.1, b.2)) T.rbcBroadcast
        (fun r b => (instFrame r b.1, b.2)) RbcRel.unownB
        (fun o x => by
          cases o <;> simp [RbcRel.unownB, show protoFrame x.1 = ownerFrame none x.1 from rfl,
            unownTag_ownerFrame])
        (fun o r x => by
          cases o <;> simp [RbcRel.unownB, show instFrame r x.1 = ownerFrame (some r) x.1 from rfl,
            unownTag_ownerFrame, eq_comm])
        nid s.2 hnd
      refine sim_call J.rbcBroadcast T.rbcBroadcast (fun r b => (instFrame r b.1, b.2))
        (fun _ σr => T.doRbcBroadcast nid σr) (fun _ _ => .rbcBroadcast h1 h2) h hv hY
        (fun n => ?_) (fun n => ?_) (fun _ σr n => T.node_doRbcBroadcast nid σr n)
        (fun _ _ => rfl) (fun m hm => h.sent m hm) h.crh rfl rfl
        ⟨h.asksJ, ?_, fun r => ⟨by split_ifs <;> exact h.iasks r, ?_⟩⟩ h.canonA h.canonE
            (fun n i hi => h.canonR n i (by
          change (n, i) ∈ (st.1.2.broadcastAll nid _).activations at hi
          rwa [RbcState.activations_broadcastAll] at hi))
      · change (J.withTro T).rbcBase.node ((J.withTro T).rbcBase.doRbcBroadcast nid st.1) n = _
        rw [MvaImplWithRBC.node_doRbcBroadcast]
        rfl
      · change J.rbcBase.node (J.rbcBase.doRbcBroadcast nid stJ.1) n = _
        rw [MvaImplWithRBC.node_doRbcBroadcast]
      · have := RbcRel.broadcastAll nid
          ((J.rbcBroadcast nid s.1).2.map (fun b => (protoFrame b.1, b.2)) ++
          (T.callAll T.rbcBroadcast (fun r b => (instFrame r b.1, b.2)) nid s.2).2) h.rbcJ
        rw [hL none] at this
        change RbcRel none (stJ.1.2.broadcastAll nid (J.rbcBroadcast nid (J.node stJ nid)).2) _
        rw [hJn]
        exact this
      · have := RbcRel.broadcastAll nid
          ((J.rbcBroadcast nid s.1).2.map (fun b => (protoFrame b.1, b.2)) ++
          (T.callAll T.rbcBroadcast (fun r b => (instFrame r b.1, b.2)) nid s.2).2) (h.irbc r)
        rw [hL (some r)] at this
        dsimp only at this
        split_ifs at this ⊢ with hr
        · change RbcRel (some r)
            ((σ r).rbc.broadcastAll nid (T.rbcBroadcast nid (T.node (σ r) nid)).2) _
          rw [h.inode r nid]
          exact this
        · exact this
    | @rbcDeliver nid i v _ h1 h2 h3 h4 =>
      obtain ⟨o, x, rfl⟩ := h.canonR nid i h3
      simp only [List.map_cons, List.map_nil]
      set s := (J.withTro T).node st nid with hs
      have hK : ∀ n, (J.withTro T).node ((J.withTro T).lift st
          ((J.withTro T).rbcBase.doRbcDeliver nid (ownId o x) v st.1)) n =
          if n = nid then J.routeId T nid (ownId o x) (fun i => J.rbcHandleDeliver nid i v)
            (fun i => T.rbcHandleDeliver nid i v) s else (J.withTro T).node st n :=
        fun n => MvaImplWithRBC.node_doRbcDeliver _ _ _ _ _ _
      cases o with
      | none =>
        have hY := LocalProbStep.base (J := J)
          (MvaImplWithRBC.LocalProbStep.rbcDeliver (J := J.rbcBase) (st := stJ.1) (i := x) h1 h2
            ((h.rbcJ.act nid x).2 h3) (by rw [h.rbcJ.value]; exact h4))
        simp only [List.map_cons, List.map_nil] at hY
        refine sim_point (reach_step hY) (σ' := σ) (h.jgen (fun n => ?_) h.sent h.crh h.asksJ
          (h.rbcJ.deliver_own nid x) h.iasks
          (fun r => (h.irbc r).deliver_other nid (by rw [unown_ownId]; simp))
          h.canonA h.canonE h.canonR rfl rfl)
        rw [hK]
        change _ = (J.rbcBase.node (J.rbcBase.doRbcDeliver nid x v stJ.1) n, _)
        rw [MvaImplWithRBC.node_doRbcDeliver]
        split_ifs with hn
        · subst hn
          rw [routeId_none]
          exact Prod.ext (congrArg (J.rbcHandleDeliver n x v) (hnode n)) rfl
        · exact Prod.ext (hnode n) rfl
      | some r =>
        have hI : T.LocalProbStep (σ r) [(T.doRbcDeliver nid x v (σ r), 1)] :=
          .rbcDeliver h1 h2 (((h.irbc r).act nid x).2 h3) (by rw [(h.irbc r).value]; exact h4)
        obtain ⟨stJ', hreach, hJ1, hJact, hJinst, href, hvσ, -⟩ :=
          tro_inst_det RT hv (h.valid r) (h.refine r) hI
        refine sim_point hreach (h.istep (σr := T.doRbcDeliver nid x v (σ r)) (fun n => ?_)
          (fun n => ?_) (fun n r' hr' => ?_) (fun n => ?_) (fun m hm => hm) rfl h.asksJ
          (h.rbcJ.deliver_other nid (by rw [unown_ownId]; simp)) (fun r' _ => h.iasks r')
          (h.iasks r)
          (fun r' hr' => (h.irbc r').deliver_other nid
            (by rw [unown_ownId, ite_eq_right (by simpa using Ne.symm hr')]))
          ((h.irbc r).deliver_own nid x)
          (fun _ _ => rfl) (h.iicg r) rfl h.canonA h.canonE h.canonR hJ1 hJact hJinst href hvσ)
        · rw [hK]
          split_ifs with hn
          · rw [hn, routeId_some]
          · rfl
        · rw [hK]
          split_ifs with hn
          · rw [hn, routeId_some]
            rfl
          · rfl
        · rw [hK]
          split_ifs with hn
          · rw [hn, routeId_some]
            simp only [TroImpl.instOf, Instances.inst_setInst, ite_eq_right hr']
            rfl
          · rfl
        · rw [TroImpl.node_doRbcDeliver, hK]
          split_ifs with hn
          · subst hn
            rw [routeId_some, h.inode r n]
            simp only [TroImpl.instOf, Instances.inst_setInst]
            rfl
          · exact h.inode r n
    | @rbcAdversary Dp _ hD =>
      cases hD with
      | @broadcastByz nid tag v _ h1 h2 h3 =>
        simp only [MvaImplWithRBC.rbcAdversaryDist, List.map_cons, List.map_nil]
        cases hto : tagOwner tag with
        | none =>
          have hu : ∀ o, unown o (nid, tag) = none := fun o => by simp [unown, unownTag, hto]
          exact sim_point .refl (σ' := σ) (h.jgen (fun n => Prod.ext (hnode n) rfl) h.sent h.crh
            h.asksJ (h.rbcJ.broadcast_other (hu none) v) h.iasks
            (fun r => (h.irbc r).broadcast_other (hu (some r)) v) h.canonA h.canonE
            h.canonR rfl rfl)
        | some ot =>
          obtain ⟨o, t⟩ := ot
          have htag := ownerFrame_of_tagOwner hto
          subst htag
          cases o with
          | none =>
            have hY := LocalProbStep.base (J := J) (MvaImplWithRBC.LocalProbStep.rbcAdversary
              (J := J.rbcBase) (st := stJ.1) (RbcProbLStep.broadcastByz (tag := t) (v := v) h1 h2
                (by rw [h.rbcJ.value]; exact h3)))
            simp only [MvaImplWithRBC.rbcAdversaryDist, List.map_cons, List.map_nil] at hY
            exact sim_point (reach_step hY) (σ' := σ) (h.jgen (fun n => Prod.ext (hnode n) rfl)
              h.sent h.crh h.asksJ (h.rbcJ.broadcast_own (nid, t) v) h.iasks
              (fun r => (h.irbc r).broadcast_other (by simp [unown, unownTag_ownerFrame]) v)
              h.canonA h.canonE h.canonR rfl rfl)
          | some r =>
            have hI : T.LocalProbStep (σ r)
                [({ σ r with rbc := (σ r).rbc.broadcast (nid, t) v }, 1)] := by
              simpa [TroImpl.rbcAdversaryDist] using TroImpl.LocalProbStep.rbcAdversary (I := T)
                (st := σ r) (RbcProbLStep.broadcastByz (tag := t) (v := v) h1 h2
                  (by rw [(h.irbc r).value]; exact h3))
            obtain ⟨stJ', hreach, hJ1, hJact, hJinst, href, hvσ, -⟩ :=
              tro_inst_det RT hv (h.valid r) (h.refine r) hI
            exact sim_point hreach (h.istep
              (σr := { σ r with rbc := (σ r).rbc.broadcast (nid, t) v })
              (fun n => rfl) (fun n => rfl) (fun n r' _ => rfl) (fun n => h.inode r n)
              (fun m hm => hm) rfl h.asksJ
              (h.rbcJ.broadcast_other (by simp [unown, unownTag_ownerFrame]) v)
              (fun r' _ => h.iasks r') (h.iasks r)
              (fun r' hr' => (h.irbc r').broadcast_other
                (by simp [unown, unownTag_ownerFrame, Ne.symm hr']) v)
              ((h.irbc r).broadcast_own (nid, t) v)
              (fun _ _ => rfl) (h.iicg r) rfl h.canonA h.canonE h.canonR hJ1 hJact hJinst href
              hvσ)
  | @icgVote nid _ h1 h2 =>
    have hh := (node_is_byz_false nid).1 h2
    set s := (J.withTro T).node st nid with hs
    have hJn : J.node stJ nid = s.1 := (h.node nid).symm
    set r1 := J.troAddValidVote nid s.1 with hr1
    set r2 := J.troPropose nid r1.1 with hr2
    set w := T.proposeAll nid r2.2 (T.voteAll nid r1.2 s.2) with hw
    have hY1 : J.LocalProbStep stJ [(J.doTroVote nid stJ, 1)] := .troVote h1 h2
    have hv1 : J.sem.ValidState (J.doTroVote nid stJ) := valid_reach_valid hv
      (ProbSemantics.reachable_dist_single_root (reach_step hY1) _ List.mem_cons_self)
    have hT1 : J.doTroVote nid stJ =
        ((J.base.setNode stJ.1.1 nid r1.1, stJ.1.2), stJ.2.voteAll nid r1.2) := by
      change ((J.base.setNode stJ.1.1 nid (J.troAddValidVote nid (J.node stJ nid)).1, stJ.1.2),
        stJ.2.voteAll nid (J.troAddValidVote nid (J.node stJ nid)).2) = _
      rw [hJn]
    have h0 : TroSim RT (vst st nid (r1.1, s.2))
        ((J.base.setNode stJ.1.1 nid r1.1, stJ.1.2), stJ.2) σ := by
      refine h.jstep (fun n => ?_) (fun m hm => h.sent m hm) h.crh rfl rfl rfl rfl rfl rfl
      rw [node_vst]
      change _ = (J.base.node (J.base.setNode stJ.1.1 nid r1.1) n, _)
      rw [MvaImpl.node_setNode]
      split_ifs with hn
      · subst hn
        rfl
      · exact Prod.ext (h.node n) rfl
    obtain ⟨σ1, hs1, -⟩ := sim_troVoteAll h1 h2 r1.1 _ r1.2 s.2 stJ.2 σ h0
      (tro_state_valid_inst (J.tro_valid_of_valid hv))
    rw [← hT1] at hs1
    set stJ1 := J.doTroVote nid stJ with hstJ1
    have hJn1 : J.node stJ1 nid = r1.1 := by
      have := hs1.node nid
      rw [node_vst, ite_eq_left rfl] at this
      exact this.symm
    have hY2 : J.LocalProbStep stJ1 [(J.doTroPropose nid stJ1, 1)] := .troPropose h1 h2
    have hv2 : J.sem.ValidState (J.doTroPropose nid stJ1) := valid_reach_valid hv1
      (ProbSemantics.reachable_dist_single_root (reach_step hY2) _ List.mem_cons_self)
    have hT2 : J.doTroPropose nid stJ1 =
        ((J.base.setNode stJ1.1.1 nid r2.1, stJ1.1.2), stJ1.2.proposeAll nid r2.2) := by
      change ((J.base.setNode stJ1.1.1 nid (J.troPropose nid (J.node stJ1 nid)).1, stJ1.1.2),
        stJ1.2.proposeAll nid (J.troPropose nid (J.node stJ1 nid)).2) = _
      rw [hJn1]
    have h0' : TroSim RT (vst st nid (r2.1, T.voteAll nid r1.2 s.2))
        ((J.base.setNode stJ1.1.1 nid r2.1, stJ1.1.2), stJ1.2) σ1 := by
      refine hs1.jstep (fun n => ?_) (fun m hm => hs1.sent m hm) hs1.crh rfl rfl rfl rfl rfl rfl
      rw [node_vst, node_vst]
      change _ = (J.base.node (J.base.setNode stJ1.1.1 nid r2.1) n, _)
      rw [MvaImpl.node_setNode]
      split_ifs with hn
      · rfl
      · refine Prod.ext ?_ rfl
        have := hs1.node n
        rwa [node_vst, ite_eq_right hn] at this
    obtain ⟨σ2, hs2, -⟩ := sim_troProposeAll h1 h2 r2.1 _ r2.2 _ stJ1.2 σ1 h0'
      (tro_state_valid_inst (J.tro_valid_of_valid hv1))
    rw [← hT2] at hs2
    set stJ2 := J.doTroPropose nid stJ1 with hstJ2
    have hnd : w.activated.Nodup := by
      have := hs2.nodup nid
      rwa [node_vst, ite_eq_left rfl] at this
    obtain ⟨stJ3, σ3, hr3, g1, g2, g3, g4, -⟩ := tro_fold RT (fun _ σr => T.doIcgVote nid σr)
      (fun _ _ => .icgVote h1 hh) w.activated hnd stJ2 σ2 hv2
      (fun r => ⟨hs2.valid r, hs2.refine r⟩)
    have hspec := TroImpl.callAll_spec T.icgVote (fun r j => (r, j)) nid w.activated (w, []) hnd
    rw [← TroImpl.callAll_eq] at hspec
    set r3 := T.callAll T.icgVote (fun r j => (r, j)) nid w with hr3'
    have hXn : ∀ n, (J.withTro T).node ((J.withTro T).doIcgVote nid st) n =
        if n = nid then (r2.1, r3.1) else (J.withTro T).node st n :=
      fun n => MvaImpl.node_setNode _ _ _ _ _
    have hX2 : ((J.withTro T).doIcgVote nid st).2 = st.2.voteAll nid r3.2 := rfl
    have hJ3 : ∀ n, J.node stJ3 n = J.node stJ2 n := fun n => by
      simp only [MvaImplWithRbcTro.node, MvaImplWithRBC.node, g1]
    have hσ2 : ∀ r, T.node (σ2 r) nid = T.instOf nid w r := fun r => by
      have := hs2.inode r nid
      rwa [node_vst, ite_eq_left rfl] at this
    refine sim_point ((reach_step hY1).trans ((reach_step hY2).trans hr3)) (σ' := σ3)
      ⟨fun n => ?_, fun m hm => ?_, by rw [g1]; exact hs2.crh, by rw [g1]; exact hs2.asksJ,
        by rw [g1]; exact hs2.rbcJ, fun n r => ?_, fun n r => ?_, fun n => ?_, hs2.canonA,
        hs2.canonE, hs2.canonR, fun r => (g4 r).1, fun r => (g4 r).2, fun r n => ?_,
        fun r => ?_, fun r => ?_, fun r => ?_⟩
    · rw [hXn, hJ3]
      have := hs2.node n
      rw [node_vst] at this
      split_ifs at this ⊢ with hn
      · exact this
      · exact this
    · rw [g1]
      exact hs2.sent m hm
    · rw [hXn, g2]
      have := hs2.actT n r
      rw [node_vst] at this
      split_ifs at this ⊢ with hn
      · rw [hspec.1]
        exact this
      · exact this
    · rw [hX2, MvaImplWithRbcIcg.activations_voteAll, g2]
      exact hs2.actI n r
    · rw [hXn]
      split_ifs with hn
      · rw [hspec.1]
        exact hnd
      · exact h.nodup n
    · rw [g3 r, hXn]
      have := hs2.inode r n
      rw [node_vst] at this
      split_ifs at this ⊢ with hrl hn hn
      · subst hn
        rw [TroImpl.node_doIcgVote, ite_eq_left rfl, hσ2 r]
        simp only [TroImpl.instOf, hspec.2.1, ite_eq_left hrl]
      · rw [TroImpl.node_doIcgVote, ite_eq_right hn]
        exact this
      · subst hn
        simp only [TroImpl.instOf, hspec.2.1, ite_eq_right hrl]
        exact this
      · exact this
    · rw [g3 r]
      split_ifs
      · exact hs2.iasks r
      · exact hs2.iasks r
    · rw [g3 r]
      split_ifs
      · exact hs2.irbc r
      · exact hs2.irbc r
    · have hiff : r ∈ w.activated ↔ (nid, r) ∈ st.2.activations := by
        have := hs2.actT nid r
        rw [node_vst, ite_eq_left rfl] at this
        exact this.trans (hs2.actI nid r).symm
      rw [g3 r, hX2]
      split_ifs with hrl
      · change (σ2 r).icg.voteAll nid (T.icgVote nid (T.node (σ2 r) nid)).2 = _
        have hic : (σ2 r).icg = st.2.inst r := hs2.iicg r
        rw [IcgState.inst_voteAll_of_mem _ _ _ _ (hiff.1 hrl), ← hic, hspec.2.2,
          List.nil_append, flatMap_filterMap _ hnd _ _ _ r (fun r' x => by simp),
          ite_eq_left hrl, hσ2 r]
      · rw [IcgState.inst_voteAll_of_not_mem _ _ _ _ (fun hm => hrl (hiff.2 hm))]
        exact hs2.iicg r
  | @icgActivate nid _ h1 h2 =>
    set s := (J.withTro T).node st nid with hs
    have hJn : J.node stJ nid = s.1 := (h.node nid).symm
    have hY : J.LocalProbStep stJ [(J.doTroActivate nid stJ, 1)] := .troActivate h1 h2
    have hYn : ∀ n, J.node (J.doTroActivate nid stJ) n =
        if n = nid then (J.troActivate nid s.1).1 else J.node stJ n := by
      intro n
      change J.base.node (J.base.setNode stJ.1.1 nid (J.troActivate nid (J.node stJ nid)).1) n = _
      rw [hJn, MvaImpl.node_setNode]
    have hY2 : (J.doTroActivate nid stJ).2 = stJ.2.activateAll nid (J.troActivate nid s.1).2 := by
      change stJ.2.activateAll nid (J.troActivate nid (J.node stJ nid)).2 = _
      rw [hJn]
    have hXn : ∀ n, (J.withTro T).node ((J.withTro T).doIcgActivate nid st) n =
        if n = nid then ((J.troActivate nid s.1).1, s.2.activateAll (J.troActivate nid s.1).2)
        else (J.withTro T).node st n := fun n => MvaImpl.node_setNode _ _ _ _ _
    have hX2 : ((J.withTro T).doIcgActivate nid st).2 =
        st.2.activateAll nid (J.troActivate nid s.1).2 := rfl
    refine sim_point (reach_step hY) (σ' := σ) ⟨fun n => ?_, h.sent, h.crh, h.asksJ, h.rbcJ,
      fun n r => ?_, fun n r => ?_, fun n => ?_, h.canonA, h.canonE, h.canonR, h.valid,
      fun r => ?_, fun r n => ?_, h.iasks, h.irbc, fun r => ?_⟩
    · rw [hXn, hYn]
      split_ifs with hn
      · rfl
      · exact h.node n
    · rw [hXn, hY2, TroState.mem_activateAll]
      split_ifs with hn
      · subst hn
        rw [Instances.mem_activateAll, h.actT n r]
        simp
      · simp only [hn, false_and, false_or]
        exact h.actT n r
    · rw [hX2, hY2, IcgState.mem_activateAll, TroState.mem_activateAll, h.actI]
    · rw [hXn]
      split_ifs with hn
      · exact Instances.nodup_activateAll _ _ (h.nodup nid)
      · exact h.nodup n
    · rw [hY2, TroState.inst_activateAll]
      exact h.refine r
    · rw [hXn]
      split_ifs with hn
      · subst hn
        exact h.inode r n
      · exact h.inode r n
    · rw [hX2, IcgState.inst_activateAll]
      exact h.iicg r
  | @icgOutput nid i core cover out _ h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    have hh := (node_is_byz_false nid).1 h2
    rw [← h.iicg i] at h4 h5 h6 h9
    have hI : T.LocalProbStep (σ i) [(T.doIcgOutput nid out (σ i), 1)] :=
      .icgOutput h4 h5 h1 hh h6 h7 h8 h9
    obtain ⟨stJ', hreach, hJ1, hJact, hJinst, href, hvσ, -⟩ :=
      tro_inst_det RT hv (h.valid i) (h.refine i) hI
    set s := (J.withTro T).node st nid with hs
    have hXn : ∀ n, (J.withTro T).node ((J.withTro T).doIcgOutput nid i out st) n =
        if n = nid then (s.1, s.2.setInst i (T.icgHandleOutput nid out (T.instOf nid s.2 i)))
        else (J.withTro T).node st n := fun n => MvaImpl.node_updateNode _ _ _ _ _
    refine sim_point hreach (h.istep (σr := T.doIcgOutput nid out (σ i)) (fun n => ?_)
      (fun n => ?_) (fun n r' hr' => ?_) (fun n => ?_) (fun m hm => hm) rfl h.asksJ h.rbcJ
      (fun r' _ => h.iasks r') (h.iasks i) (fun r' _ => h.irbc r') (h.irbc i)
      (fun r' hr' => IcgState.inst_update_ne _ _ _ _ hr') ?_ rfl h.canonA h.canonE h.canonR hJ1
      hJact hJinst href hvσ)
    · rw [hXn]
      split_ifs with hn
      · subst hn
        rfl
      · rfl
    · rw [hXn]
      split_ifs with hn
      · subst hn
        rfl
      · rfl
    · rw [hXn]
      split_ifs with hn
      · subst hn
        simp only [TroImpl.instOf, Instances.inst_setInst, ite_eq_right hr']
        rfl
      · rfl
    · rw [TroImpl.node_doIcgOutput, hXn]
      split_ifs with hn
      · subst hn
        rw [h.inode i n]
        simp only [TroImpl.instOf, Instances.inst_setInst]
        rfl
      · exact h.inode i n
    · change (σ i).icg.setOutput nid out = (st.2.update i ((st.2.inst i).setOutput nid out)).inst i
      rw [IcgState.inst_update_eq, h.iicg]
  | @icgAdversary D _ hD =>
    cases hD with
    | @inst r d hd =>
      rw [← h.iicg r] at hd
      have hI : T.LocalProbStep (σ r) (T.icgAdversaryDist d (σ r)) := .icgAdversary hd
      obtain ⟨DJ0, DJ, hJ, hp, hF⟩ := tro_inst_step RT hv (h.valid r) (h.refine r) hI
      refine ⟨DJ0, DJ, hJ, hp, ?_⟩
      simp only [MvaImplWithRbcIcg.icgAdversaryDist, TroImpl.icgAdversaryDist, List.map_map,
        Function.comp_def] at hF ⊢
      rw [List.forall₂_map_left_iff] at hF ⊢
      refine forall₂_imp_mem hF fun e _ y _ hey => ⟨⟨Function.update σ r { σ r with icg := e.1 },
        h.istep (σr := { σ r with icg := e.1 }) (fun n => rfl) (fun n => rfl)
          (fun n r' _ => rfl) (fun n => h.inode r n) (fun m hm => hm) rfl h.asksJ h.rbcJ
          (fun r' _ => h.iasks r') (h.iasks r) (fun r' _ => h.irbc r') (h.irbc r)
          (fun r' hr' => IcgState.inst_update_ne _ _ _ _ hr') (IcgState.inst_update_eq _ _ _).symm
          rfl h.canonA h.canonE h.canonR hey.1.1.1 hey.1.1.2.1 hey.1.1.2.2 hey.1.2.1
          hey.1.2.2.1⟩, hey.2⟩

omit [ConsensusParticipant] [ConsensusNodeAssump] [ConsensusCommittee] [AsksConfig] [TroConfig] in
theorem node_init_withTro (n : ℕ) :
    (J.withTro T).node (J.withTro T).init n = (J.nodeInit n, Instances.init) := by
  simp [MvaImplWithRbcIcg.init, MvaImplWithRBC.init, MvaImpl.node, MvaImpl.init]

omit [ConsensusNodeAssump] [ConsensusCommittee] [AsksConfig] [TroConfig] [ConsensusParticipant] in
theorem node_init (n : ℕ) : J.node J.init n = J.nodeInit n := by
  simp [MvaImplWithRbcTro.init, MvaImplWithRBC.init, MvaImpl.node, MvaImpl.init]

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusNodeAssump] [ConsensusCommittee]
  [AsksConfig] [TroConfig] in
theorem _root_.AsksRel.init (o : Option TroId) : AsksRel o AsksState.init AsksState.init :=
  ⟨by simp [AsksState.init], by simp [AsksState.init], by simp [AsksState.init],
    by simp [AsksState.init], by simp [AsksState.init],
    by simp [AsksState.init, AsksState.evalOf, AsksState.valMap], by simp [AsksState.init]⟩

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusNodeAssump] [ConsensusCommittee]
  [AsksConfig] [TroConfig] in
theorem _root_.RbcRel.init (o : Option TroId) : RbcRel o RbcState.init RbcState.init :=
  ⟨by simp [RbcState.init], by simp [RbcState.init, RbcState.valueOf], by simp [RbcState.init]⟩

theorem sim_init : TroSim RT (J.withTro T).init J.init (fun _ => T.init) where
  node n := by rw [node_init_withTro, node_init]
  sent _ hm := by simp [MvaImplWithRbcIcg.init, MvaImplWithRBC.init, MvaImpl.init] at hm
  crh := rfl
  asksJ := AsksRel.init none
  rbcJ := RbcRel.init none
  actT n r := by
    rw [node_init_withTro]
    simp [Instances.init, MvaImplWithRbcTro.init, TroState.init]
  actI n r := by simp [MvaImplWithRbcIcg.init, MvaImplWithRbcTro.init, IcgState.init, TroState.init]
  nodup n := by
    rw [node_init_withTro]
    exact List.nodup_nil
  canonA _ _ h := by simp [MvaImplWithRbcIcg.init, MvaImplWithRBC.init, MvaImpl.init,
    AsksState.init] at h
  canonE _ _ h := by simp [MvaImplWithRbcIcg.init, MvaImplWithRBC.init, MvaImpl.init,
    AsksState.init] at h
  canonR _ _ h := by simp [MvaImplWithRbcIcg.init, MvaImplWithRBC.init, RbcState.init] at h
  valid _ := .init
  refine r := by
    change RT.refine T.init (TroState.init.inst r)
    rw [TroState.inst_init]
    exact RT.refine_init
  inode r n := by
    rw [node_init_withTro]
    simp [TroImpl.instOf, Instances.inst_init, TroImpl.node, TroImpl.init]
  iasks _ := AsksRel.init _
  irbc _ := RbcRel.init _
  iicg r := (IcgState.inst_init r).symm

end MvaImplWithRbcTro

namespace MvaWithRbcTroRefinement

open MvaImplWithRbcTro

variable [ConsensusInputConfig] [ConsensusParticipant] [ConsensusNodeAssump] [ConsensusCommittee]
  [AsksConfig] [TroConfig] {J : MvaImplWithRbcTro} (R : MvaWithRbcTroRefinement J) {T : TroImpl}

/-- The refinement relation from `J.withTro T` to MVA: some valid state of `J`, related to the
state of `J.withTro T` (given some states of the implementations of the TRO instances), refines the
MVA state. -/
def troRefine (RT : TroRefinement T) (st : (J.withTro T).State) (m : MvaState) : Prop :=
  ∃ stJ σ, J.sem.ValidState stJ ∧ TroSim RT st stJ σ ∧ R.refine stJ m

/-- A refinement of `J` to MVA and a refinement of `T` to (a single instance of) TRO yield a
refinement of `J.withTro T` (where the TRO functionality is implemented by `T`, on top of ICG) to
MVA. -/
def toIcgRefinement (RT : TroRefinement T) : MvaWithRbcIcgRefinement (J.withTro T) where
  refine := R.troRefine RT
  refine_init := ⟨J.init, fun _ => T.init, .init, sim_init (RT := RT), R.refine_init⟩
  refine_add_valid_vote nid v st m _ hm := by
    rintro ⟨stJ, σ, hv, h, hr⟩ h1 h2
    refine ⟨J.doAddValidVote nid v stJ, σ, .step hv (.addValidVote h1 h2),
      h.jstep (fun n => ?_) (fun m hm => h.sent m hm) h.crh rfl rfl rfl rfl rfl rfl,
      R.refine_add_valid_vote nid v stJ m hv hm hr h1 h2⟩
    change (J.withTro T).base.node ((J.withTro T).base.doAddValidVote nid v st.1.1) n =
      (J.base.node (J.base.doAddValidVote nid v stJ.1.1) n, _)
    rw [MvaImpl.node_doAddValidVote, MvaImpl.node_doAddValidVote]
    split_ifs with hn
    · subst hn
      exact Prod.ext (congrArg (J.addValidVote n v) (h.node n)) rfl
    · exact Prod.ext (h.node n) rfl
  refine_propose nid v st m _ hm := by
    rintro ⟨stJ, σ, hv, h, hr⟩ h1 h2
    refine ⟨J.doPropose nid v stJ, σ, .step hv (.propose h1 h2),
      h.jstep (fun n => ?_) (fun m hm => h.sent m hm) h.crh rfl rfl rfl rfl rfl rfl,
      R.refine_propose nid v stJ m hv hm hr h1 h2⟩
    change (J.withTro T).base.node ((J.withTro T).base.doPropose nid v st.1.1) n =
      (J.base.node (J.base.doPropose nid v stJ.1.1) n, _)
    rw [MvaImpl.node_doPropose, MvaImpl.node_doPropose]
    split_ifs with hn
    · subst hn
      exact Prod.ext (congrArg (J.propose n v) (h.node n)) rfl
    · exact Prod.ext (h.node n) rfl
  refine_local st m D _ hm := by
    rintro ⟨stJ, σ, hv, h, hr⟩ hstep
    obtain ⟨DJ0, DJ, hreach, hp, hF⟩ := sim_local h hv hstep
    obtain ⟨D', hD', hF'⟩ := R.refines_of_reach_perm hv hm hr hreach hp
    exact ⟨D', hD', hF.trans_mem hF' fun _ b _ _ hab hbc =>
      ⟨by obtain ⟨σ', hs⟩ := hab.1; exact ⟨b.1, σ', hbc.1.1, hs, hbc.1.2.2⟩, hab.2.trans hbc.2⟩⟩
  refine_try_return nid v st m _ hm := by
    rintro ⟨stJ, σ, hv, h, hr⟩ h1 h2 hret
    have hret' : J.tryReturn nid (J.node stJ nid) = some v := by
      rw [← h.node]
      exact hret
    obtain ⟨h3, h4, h5⟩ := R.refine_try_return nid v stJ m hv hm hr h1 h2 hret'
    refine ⟨h3, h4, J.doReturn nid stJ, σ, .step hv (.return h1 h2 hret'),
      h.jstep (fun n => ?_) (fun m hm => h.sent m hm) h.crh rfl rfl rfl rfl rfl rfl, h5⟩
    change (J.withTro T).base.node ((J.withTro T).base.doReturn nid st.1.1) n =
      (J.base.node (J.base.doReturn nid stJ.1.1) n, _)
    rw [MvaImpl.node_doReturn, MvaImpl.node_doReturn]
    split_ifs with hn
    · subst hn
      exact Prod.ext (congrArg (J.markReturned n) (h.node n)) rfl
    · exact Prod.ext (h.node n) rfl

end MvaWithRbcTroRefinement

end TroProjection
