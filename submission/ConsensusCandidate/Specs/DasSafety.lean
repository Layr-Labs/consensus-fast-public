import ConsensusCandidate.Specs.Das
import ConsensusCandidate.Specs.DasEarlyCore

/-!
# Invariants of the Das protocol

Port of `specs/das/Das.v` (section `DasProps`, lines 757–1470: from `das_valid_vote_mono` to
`das_committed_maybecommitted`). The rest of the section, up to the safety theorem `das_safety`,
is in `ConsensusCandidate.Specs.DasSafety2`.

The invariants are stated over the valid states of `Das.impl f`, the Das protocol as an
`MvaImplWithRbcTro`. Their proofs go through `StepCases`: the effect of a step on the node states,
the RBC state and the TRO state.

Differences from the Rocq development:
* The Rocq case analysis on steps (`das_step_case`, with one case per `tro_rbc_app` step and per
  `das_l_transition` rule) is `step_cases`, whose result `StepCases` has one constructor per kind of
  step, with the new node states and functionality states as equations.
* The node handlers make all decisions at once (`Node.decideAll`). `Node.decideAll_decision_cases`
  shows that the decision of each round after `decideAll` is the decision of `s`, or the result of
  one Rocq decision step (`das_step_decide_*`) from `s`. Hence the decision-step cases of the Rocq
  proofs are done from the (valid) state before the local step. The inductions of
  `das_committed_prop`, `das_maybecommitted_prop`, `das_maybecommit_weak_quorum'` and
  `das_uncommitted_prop` share the induction principle `das_node_decision_induction`.
* RBC values are byte strings. The Rocq `NatMap_find nid' (rbc_inputs ...) = Some val` (of RBC1 or
  RBC2 of round `r`) is `rbcValue st.1.2 (rbc1Id nid' r) = some val`, where `rbcValue` decodes the
  broadcast value (`rbc2Id` for RBC2).
* `das_node_rbc1_received` / `das_node_rbc2_received`: Rocq's `In (nid, nid') rbc_outputs` is
  `(nid, rbc1Id nid' r) ∈ st.1.2.delivs ∧ rbcValue st.1.2 (rbc1Id nid' r) ≠ none`, since nodes
  ignore deliveries that cannot be decoded. The proof uses the new invariant
  `das_rbc_activation_das_id` (honest nodes only activate the instances `rbc1Id s r` and
  `rbc2Id s r`): an instance tag may decode to a round without being its canonical encoding.
* The filters of the Rocq statements, `match ... with Some x => if decide (val = x) ... | None =>
  false end` and `... decide (val <> x) ...`, are written `decide (lookup = some v)` and
  `decide (lookup ≠ none ∧ lookup ≠ some v)`. `Node.commitPre_iff`, `Node.maybeCommitPre_iff` and
  `Node.uncommittedPre_iff` restate the decision preconditions with these filters.
* The section hypotheses `honest_node_2f_plus_1` and `assump := standard_assump f ...` are the
  instance `[ConsensusAssump]` (given by `standard_assump f honest_node_2f_plus_1`), and
  `tro_config := das_tro_config f` is an arbitrary `[TroConfig]` (the proofs do not depend on it; it
  is `Das.troConfig f` for the Das protocol). The lemmas about a node state that use the standard
  configuration (`quorum_split_weak_quorum`) take `f` as an explicit argument.
* The statements quantify over the arguments before the colon, and take the hypotheses as named
  arguments.
-/

open Semantics Byzantine

-- Several `simp` calls are shared between cases that each use only some of the arguments.
set_option linter.unusedSimpArgs false

attribute [local instance_reducible] Das.impl

/-! ### Helpers on the functionalities -/

namespace RbcState

theorem valueOf_activateAll (st : RbcState) (nid : ℕ) (is : List RbcId) (i : RbcId) :
    (st.activateAll nid is).valueOf i = st.valueOf i := by
  simp [valueOf, inputs_activateAll]

theorem activations_delivs_broadcastAll (st : RbcState) (nid : ℕ)
    (bs : List (ByteString × ByteString)) :
    (st.broadcastAll nid bs).activations = st.activations ∧
      (st.broadcastAll nid bs).delivs = st.delivs := by
  induction bs generalizing st with
  | nil => exact ⟨rfl, rfl⟩
  | cons b bs ih =>
    simp only [broadcastAll, List.foldl_cons] at ih ⊢
    split_ifs
    · exact ih _
    · exact ih _

/-- Broadcasting never changes a value. -/
theorem valueOf_broadcastAll_of_some {st : RbcState} {nid : ℕ}
    {bs : List (ByteString × ByteString)} {i : RbcId} {p : ByteString}
    (h : st.valueOf i = some p) : (st.broadcastAll nid bs).valueOf i = some p := by
  induction bs generalizing st with
  | nil => exact h
  | cons b bs ih =>
    simp only [broadcastAll, List.foldl_cons] at ih ⊢
    split_ifs with hb
    · apply ih
      rw [valueOf_broadcast]
      split_ifs with hi
      · subst hi
        rw [hb.2] at h
        cases h
      · exact h
    · exact ih h

/-- A new value of an instance `i` is broadcast by its sender, as requested. -/
theorem valueOf_broadcastAll {st : RbcState} {nid : ℕ} {bs : List (ByteString × ByteString)}
    {i : RbcId} {p : ByteString} (h : (st.broadcastAll nid bs).valueOf i = some p) :
    st.valueOf i = some p ∨ (i.1 = nid ∧ (i.2, p) ∈ bs) := by
  induction bs generalizing st with
  | nil => exact .inl h
  | cons b bs ih =>
    simp only [broadcastAll, List.foldl_cons] at ih h
    split_ifs at h with hb
    · rcases ih h with h' | ⟨h1, h2⟩
      · rw [valueOf_broadcast] at h'
        split_ifs at h' with hi
        · subst hi
          cases h'
          exact .inr ⟨rfl, List.mem_cons_self⟩
        · exact .inl h'
      · exact .inr ⟨h1, List.mem_cons_of_mem _ h2⟩
    · rcases ih h with h' | ⟨h1, h2⟩
      · exact .inl h'
      · exact .inr ⟨h1, List.mem_cons_of_mem _ h2⟩

end RbcState

section Functionalities

variable [ConsensusInputConfig]

namespace TroInst

theorem LStep.fields [ConsensusParticipant] [ConsensusParticipantIsByz] [TroConfig]
    {i i' : TroInst} (h : LStep i i') :
    i'.validVotes = i.validVotes ∧ i'.outputs = i.outputs ∧
      ∀ n v, (n, v) ∈ i'.proposals → (n, v) ∈ i.proposals ∨ nodeIsByz n = true := by
  rcases h with h | h
  · cases h with
    | setCoreCover => exact ⟨rfl, rfl, fun _ _ h => .inl h⟩
    | shrinkCover => exact ⟨rfl, rfl, fun _ _ h => .inl h⟩
    | @byzPropose nid v _ _ h2 =>
      refine ⟨rfl, rfl, fun n v' h => ?_⟩
      rcases List.mem_cons.1 h with h | h
      · cases h
        exact .inr h2
      · exact .inl h
  · cases h with
    | reveal => exact ⟨rfl, rfl, fun _ _ h => .inl h⟩

end TroInst

namespace TroState

theorem voteAll_inst (st : TroState) (nid : ℕ) (reqs : List (TroId × ConsensusVal)) (r : TroId) :
    ((st.voteAll nid reqs).inst r).proposals = (st.inst r).proposals ∧
    ((st.voteAll nid reqs).inst r).outputs = (st.inst r).outputs ∧
    ∀ n v, (n, v) ∈ ((st.voteAll nid reqs).inst r).validVotes ↔
      (n = nid ∧ (r, v) ∈ reqs ∧ (nid, r) ∈ st.activations) ∨
        (n, v) ∈ (st.inst r).validVotes := by
  induction reqs generalizing st with
  | nil => simp [voteAll]
  | cons q reqs ih =>
    obtain ⟨r0, v0⟩ := q
    simp only [voteAll, List.foldl_cons] at ih ⊢
    split_ifs with ha
    · obtain ⟨e1, e2, e3⟩ := ih (st.update r0 ((st.inst r0).addValidVote nid v0))
      simp only [activations_update] at e3
      by_cases hr : r = r0
      · subst hr
        rw [inst_update_eq] at e1 e2 e3
        refine ⟨e1, e2, fun n v => ?_⟩
        rw [e3]
        simp only [TroInst.addValidVote, List.mem_cons, Prod.mk.injEq, true_and]
        tauto
      · rw [inst_update_ne _ _ _ _ hr] at e1 e2 e3
        refine ⟨e1, e2, fun n v => ?_⟩
        rw [e3]
        simp only [List.mem_cons, Prod.mk.injEq, hr, false_and, false_or]
    · obtain ⟨e1, e2, e3⟩ := ih st
      refine ⟨e1, e2, fun n v => ?_⟩
      rw [e3]
      simp only [List.mem_cons, Prod.mk.injEq]
      constructor
      · rintro (⟨h1, h2, h3⟩ | h)
        · exact .inl ⟨h1, .inr h2, h3⟩
        · exact .inr h
      · rintro (⟨h1, ⟨rfl, rfl⟩ | h2, h3⟩ | h)
        · exact absurd h3 ha
        · exact .inl ⟨h1, h2, h3⟩
        · exact .inr h

theorem proposeAll_inst [ConsensusParticipant] [TroConfig] (st : TroState) (nid : ℕ)
    (reqs : List (TroId × ConsensusVal)) (r : TroId) :
    ((st.proposeAll nid reqs).inst r).validVotes = (st.inst r).validVotes ∧
    ((st.proposeAll nid reqs).inst r).outputs = (st.inst r).outputs ∧
    ∀ n v, (n, v) ∈ ((st.proposeAll nid reqs).inst r).proposals →
      (n = nid ∧ (r, v) ∈ reqs) ∨ (n, v) ∈ (st.inst r).proposals := by
  induction reqs generalizing st with
  | nil => simp [proposeAll]
  | cons q reqs ih =>
    simp only [proposeAll, List.foldl_cons] at ih ⊢
    split_ifs with hq
    · obtain ⟨e1, e2, e3⟩ := ih (st.update q.1 ((st.inst q.1).propose nid q.2))
      by_cases hr : r = q.1
      · subst hr
        simp only [inst_update_eq, TroInst.propose] at e1 e2 e3
        refine ⟨e1, e2, fun n v h => ?_⟩
        rcases e3 n v h with ⟨h1, h2⟩ | h
        · exact .inl ⟨h1, List.mem_cons_of_mem _ h2⟩
        · rcases List.mem_cons.1 h with h | h
          · cases h
            exact .inl ⟨rfl, List.mem_cons_self⟩
          · exact .inr h
      · rw [inst_update_ne _ _ _ _ hr] at e1 e2 e3
        refine ⟨e1, e2, fun n v h => ?_⟩
        rcases e3 n v h with ⟨h1, h2⟩ | h
        · exact .inl ⟨h1, List.mem_cons_of_mem _ h2⟩
        · exact .inr h
    · obtain ⟨e1, e2, e3⟩ := ih st
      refine ⟨e1, e2, fun n v h => ?_⟩
      rcases e3 n v h with ⟨h1, h2⟩ | h
      · exact .inl ⟨h1, List.mem_cons_of_mem _ h2⟩
      · exact .inr h

end TroState

end Functionalities

namespace Das

/-! ### Helpers on the requests of the handlers -/

section Requests

/-- The instances used by the Das protocol. -/
def IsDasId (i : RbcId) : Prop := ∃ s r, i = rbc1Id s r ∨ i = rbc2Id s r

theorem rbc1Id_tag_inj {s s' r r' : ℕ} : (rbc1Id s r).2 = (rbc1Id s' r').2 ↔ r = r' := by
  simp only [rbc1Id, List.cons.injEq, true_and]
  exact encodeNat_injective.eq_iff

theorem rbc2Id_tag_inj {s s' r r' : ℕ} : (rbc2Id s r).2 = (rbc2Id s' r').2 ↔ r = r' := by
  simp only [rbc2Id, List.cons.injEq, true_and]
  exact encodeNat_injective.eq_iff

theorem rbc1Id_tag_ne_rbc2Id {s s' r r' : ℕ} : (rbc1Id s r).2 ≠ (rbc2Id s' r').2 := by
  simp [rbc1Id, rbc2Id]

theorem rbc1Id_eq_iff {s s' r r' : ℕ} : rbc1Id s r = rbc1Id s' r' ↔ s = s' ∧ r = r' := by
  constructor
  · intro h
    have := rbc1Id_injective (a₁ := (s, r)) (a₂ := (s', r')) h
    simpa using this
  · rintro ⟨rfl, rfl⟩
    rfl

theorem rbc2Id_eq_iff {s s' r r' : ℕ} : rbc2Id s r = rbc2Id s' r' ↔ s = s' ∧ r = r' := by
  constructor
  · intro h
    have := rbc2Id_injective (a₁ := (s, r)) (a₂ := (s', r')) h
    simpa using this
  · rintro ⟨rfl, rfl⟩
    rfl

theorem rbc1Id_fst (s r : ℕ) : (rbc1Id s r).1 = s := rfl

theorem rbc2Id_fst (s r : ℕ) : (rbc2Id s r).1 = s := rfl

variable [ConsensusInputConfig] [ConsensusValSerial]

namespace Node

omit [ConsensusValSerial] in
theorem propose_ite (s : Node) (v : ConsensusVal) :
    (if s.proposal = none then s.propose v else s) =
      { s with proposal := if s.proposal = none then some v else s.proposal } := by
  split_ifs <;> rfl

theorem recvRbcOutput_fields (s : Node) (i : RbcId) (p : ByteString) :
    (s.recvRbcOutput i p).validVotes = s.validVotes ∧
    (s.recvRbcOutput i p).proposal = s.proposal ∧
    (s.recvRbcOutput i p).troOutputs = s.troOutputs ∧
    (s.recvRbcOutput i p).decisions = s.decisions := by
  unfold recvRbcOutput
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl, rfl⟩

@[simp] theorem recvRbcOutput_validVotes (s : Node) (i : RbcId) (p : ByteString) :
    (s.recvRbcOutput i p).validVotes = s.validVotes := (recvRbcOutput_fields s i p).1

@[simp] theorem recvRbcOutput_proposal (s : Node) (i : RbcId) (p : ByteString) :
    (s.recvRbcOutput i p).proposal = s.proposal := (recvRbcOutput_fields s i p).2.1

@[simp] theorem recvRbcOutput_troOutputs (s : Node) (i : RbcId) (p : ByteString) :
    (s.recvRbcOutput i p).troOutputs = s.troOutputs := (recvRbcOutput_fields s i p).2.2.1

@[simp] theorem recvRbcOutput_decision (s : Node) (i : RbcId) (p : ByteString) (r : ℕ) :
    (s.recvRbcOutput i p).decision r = s.decision r := by
  simp [decision, (recvRbcOutput_fields s i p).2.2.2]

theorem recvRbcOutput_rbc1Outputs (s : Node) {i : RbcId} (hi : IsDasId i) (p : ByteString)
    (r n : ℕ) :
    (s.recvRbcOutput i p).rbc1Outputs.lookup (r, n) =
      if i = rbc1Id n r then (ConsensusValSerial.decode p).or (s.rbc1Outputs.lookup (r, n))
      else s.rbc1Outputs.lookup (r, n) := by
  obtain ⟨a, b, rfl | rfl⟩ := hi
  · cases hp : ConsensusValSerial.decode p with
    | none => simp [recvRbcOutput, hp]
    | some w =>
      simp only [recvRbcOutput, decodeTag_rbc1Id, hp, ↓reduceIte, recvRbc1Output, rbc1Id_fst,
        rbc1Id_eq_iff]
      by_cases h : a = n ∧ b = r
      · obtain ⟨rfl, rfl⟩ := h
        simp
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h), Finmap.lookup_insert_of_ne]
        rintro ⟨⟩
        exact h ⟨rfl, rfl⟩
  · have : rbc2Id a b ≠ rbc1Id n r := fun h => rbc1Id_ne_rbc2Id _ _ _ _ h.symm
    rw [ite_eq_right_of_eq_false _ _ (eq_false this)]
    cases hp : ConsensusValSerial.decode p with
    | none => simp [recvRbcOutput, hp]
    | some w => simp [recvRbcOutput, decodeTag_rbc2Id, hp, recvRbc2Output]

theorem recvRbcOutput_rbc2Outputs (s : Node) {i : RbcId} (hi : IsDasId i) (p : ByteString)
    (r n : ℕ) :
    (s.recvRbcOutput i p).rbc2Outputs.lookup (r, n) =
      if i = rbc2Id n r then (ConsensusValSerial.decode p).or (s.rbc2Outputs.lookup (r, n))
      else s.rbc2Outputs.lookup (r, n) := by
  obtain ⟨a, b, rfl | rfl⟩ := hi
  · have : rbc1Id a b ≠ rbc2Id n r := rbc1Id_ne_rbc2Id _ _ _ _
    rw [ite_eq_right_of_eq_false _ _ (eq_false this)]
    cases hp : ConsensusValSerial.decode p with
    | none => simp [recvRbcOutput, hp]
    | some w => simp [recvRbcOutput, decodeTag_rbc1Id, hp, recvRbc1Output]
  · cases hp : ConsensusValSerial.decode p with
    | none => simp [recvRbcOutput, hp]
    | some w =>
      simp only [recvRbcOutput, decodeTag_rbc2Id, hp, recvRbc2Output, rbc2Id_fst,
        rbc2Id_eq_iff]
      simp only [show ((2 : UInt8) = 1) ↔ False by decide, ↓reduceIte]
      by_cases h : a = n ∧ b = r
      · obtain ⟨rfl, rfl⟩ := h
        simp
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h), Finmap.lookup_insert_of_ne]
        rintro ⟨⟩
        exact h ⟨rfl, rfl⟩

end Node

end Requests

end Das

namespace Das

/-! ### Helpers on node states -/

section NodeHelpers

variable [ConsensusInputConfig]

namespace Node

section Decide

variable [ConsensusParticipant] [ConsensusCommittee]

variable [ConsensusValSerial] in
theorem decideRound_eq (r : ℕ) (s : Node) :
    s.decideRound r = s ∨ ∃ d, s.decideRound r = s.setDecision r d := by
  unfold decideRound decideRoundAdopt
  rw [decideRoundFree_eq]
  unfold decideRoundFreeSpec
  repeat' split
  all_goals first | exact .inl rfl | exact .inr ⟨_, rfl⟩

variable [ConsensusValSerial] in
theorem decideRoundFree_cases (r : ℕ) (s : Node) :
    s.decideRoundFree r = s ∨
    (∃ v, s.CommitPre r v ∧ s.decideRoundFree r = s.setDecision r (.committed v)) ∨
    (∃ v, s.MaybeCommitPre r v ∧ s.decision r ≠ .committed v ∧
      s.decideRoundFree r = s.setDecision r (.maybeCommitted v)) ∨
    (s.UncommittedPre r ∧ s.decideRoundFree r = s.setDecision r .uncommitted) := by
  rcases h1 : (s.rbc2Values r).find? (fun v => decide (s.CommitPre r v)) with _ | v
  · rcases h2 : (s.rbc2Values r).find? (fun v => decide (s.MaybeCommitPre r v)) with _ | v
    · by_cases h3 : s.UncommittedPre r
      · exact .inr (.inr (.inr ⟨h3,
          by simp [decideRoundFree_eq, decideRoundFreeSpec, h1, h2, h3]⟩))
      · exact .inl (by simp [decideRoundFree_eq, decideRoundFreeSpec, h1, h2, h3])
    · have hv := List.find?_some h2
      by_cases h3 : s.decision r = .committed v
      · exact .inl (by simp [decideRoundFree_eq, decideRoundFreeSpec, h1, h2, h3])
      · exact .inr (.inr (.inl ⟨v, by simpa using hv, h3,
          by simp [decideRoundFree_eq, decideRoundFreeSpec, h1, h2, h3]⟩))
  · have hv := List.find?_some h1
    exact .inr (.inl ⟨v, by simpa using hv,
      by simp [decideRoundFree_eq, decideRoundFreeSpec, h1]⟩)

variable [ConsensusValSerial] in
theorem decideRound_cases (r : ℕ) (s : Node) :
    s.decideRound r = s ∨
    (∃ v, s.CommitPre r v ∧ s.decideRound r = s.setDecision r (.committed v)) ∨
    (∃ v, s.MaybeCommitPre r v ∧ s.decision r ≠ .committed v ∧
      s.decideRound r = s.setDecision r (.maybeCommitted v)) ∨
    (s.UncommittedPre r ∧ s.decideRound r = s.setDecision r .uncommitted) := by
  by_cases hp : s.prevDecided r
  swap
  · exact .inl (by simp [decideRound, hp])
  rcases ha : s.adopted r with _ | x
  · have hs : s.decideRound r = s.decideRoundFree r := by
      simp [decideRound, decideRoundAdopt, hp, ha]
    rw [hs]
    exact decideRoundFree_cases r s
  · by_cases hc : s.CommitPre r x
    · exact .inr (.inl ⟨x, hc, by simp [decideRound, decideRoundAdopt, hp, ha, hc]⟩)
    · exact .inl (by simp [decideRound, decideRoundAdopt, hp, ha, hc])

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decision_setDecision_ne {s : Node} {r r' : ℕ} (d : Decision) (h : r ≠ r') :
    (s.setDecision r d).decision r' = s.decision r' := by
  simp [decision, setDecision, Finmap.lookup_insert_of_ne _ h.symm]

variable [ConsensusValSerial] in
theorem decision_decideRound_ne {s : Node} {r r' : ℕ} (h : r ≠ r') :
    (s.decideRound r).decision r' = s.decision r' := by
  rcases decideRound_eq r s with e | ⟨d, e⟩ <;> rw [e]
  exact decision_setDecision_ne d h

variable [ConsensusValSerial] in
theorem rbc2Outputs_decideRound (r : ℕ) (s : Node) :
    (s.decideRound r).rbc2Outputs = s.rbc2Outputs := by
  rcases decideRound_eq r s with e | ⟨d, e⟩ <;> rw [e]
  rfl

variable [ConsensusValSerial] in
/-- The decision of round `r` after deciding the rounds `L` is the result of one decision step of
round `r` from a node with the same RBC2 outputs and decision of round `r` (the decisions of the
other rounds, and hence the value adopted in round `r`, may have changed). -/
theorem foldl_decideRound_decision (r : ℕ) (L : List ℕ) (hL : L.Nodup) (s : Node) :
    ∃ t : Node, t.rbc2Outputs = s.rbc2Outputs ∧ t.decision r = s.decision r ∧
      (L.foldl (fun s r => s.decideRound r) s).decision r =
        if r ∈ L then (t.decideRound r).decision r else s.decision r := by
  induction L generalizing s with
  | nil => exact ⟨s, rfl, rfl, by simp⟩
  | cons a L ih =>
    obtain ⟨ha, hL⟩ := List.nodup_cons.1 hL
    rw [List.foldl_cons]
    obtain ⟨t, ht1, ht2, ht3⟩ := ih hL (s.decideRound a)
    rw [rbc2Outputs_decideRound] at ht1
    by_cases hra : r = a
    · subst hra
      refine ⟨s, rfl, rfl, ?_⟩
      rw [ht3]
      simp [ha]
    · rw [decision_decideRound_ne (Ne.symm hra)] at ht2 ht3
      refine ⟨t, ht1, ht2, ?_⟩
      rw [ht3]
      by_cases hr : r ∈ L <;> simp [hr, hra]

variable [ConsensusValSerial] in
theorem decision_decideAll (s : Node) (r : ℕ) :
    ∃ t : Node, t.rbc2Outputs = s.rbc2Outputs ∧ t.decision r = s.decision r ∧
      s.decideAll.decision r =
        if r < s.actRound + 1 then (t.decideRound r).decision r else s.decision r := by
  obtain ⟨t, h1, h2, h3⟩ := foldl_decideRound_decision r _ List.nodup_range s
  exact ⟨t, h1, h2, by rw [decideAll, h3]; simp⟩

variable [ConsensusValSerial] in
/-- The decision of round `r` after `decideAll` is the result of one decision step of round `r`
(`das_step_decide_*`) from `s`, or the decision of `s`. -/
theorem decideAll_decision_cases (s : Node) (r : ℕ) :
    s.decideAll.decision r = s.decision r ∨
    (∃ v, s.CommitPre r v ∧ s.decideAll.decision r = .committed v) ∨
    (∃ v, s.MaybeCommitPre r v ∧ s.decision r ≠ .committed v ∧
      s.decideAll.decision r = .maybeCommitted v) ∨
    (s.UncommittedPre r ∧ s.decideAll.decision r = .uncommitted) := by
  obtain ⟨t, ht1, ht2, ht3⟩ := decision_decideAll s r
  have hC : ∀ v, t.CommitPre r v → s.CommitPre r v := fun v h => by
    unfold CommitPre at h ⊢
    rwa [ht1] at h
  have hM : ∀ v, t.MaybeCommitPre r v → s.MaybeCommitPre r v := fun v h => by
    unfold MaybeCommitPre at h ⊢
    rwa [ht1] at h
  have hU : t.UncommittedPre r → s.UncommittedPre r := fun h => by
    unfold UncommittedPre UncommittedAt at h ⊢
    rwa [ht1] at h
  rw [ht3]
  split_ifs
  · rcases decideRound_cases r t with e | ⟨v, h1, e⟩ | ⟨v, h1, h2, e⟩ | ⟨h1, e⟩ <;> rw [e]
    · exact .inl ht2
    · exact .inr (.inl ⟨v, hC v h1, by simp⟩)
    · exact .inr (.inr (.inl ⟨v, hM v h1, ht2 ▸ h2, by simp⟩))
    · exact .inr (.inr (.inr ⟨hU h1, by simp⟩))
  · exact .inl rfl

variable [ConsensusValSerial] in
/-- `decideAll` only changes the decisions. -/
theorem decideAll_fields (s : Node) :
    s.decideAll.validVotes = s.validVotes ∧ s.decideAll.proposal = s.proposal ∧
    s.decideAll.troOutputs = s.troOutputs ∧ s.decideAll.rbc1Outputs = s.rbc1Outputs ∧
    s.decideAll.rbc2Outputs = s.rbc2Outputs ∧ s.decideAll.troMaxRound = s.troMaxRound := by
  have key : ∀ (L : List ℕ) (t : Node), (L.foldl (fun s r => s.decideRound r) t).validVotes =
      t.validVotes ∧ (L.foldl (fun s r => s.decideRound r) t).proposal = t.proposal ∧
      (L.foldl (fun s r => s.decideRound r) t).troOutputs = t.troOutputs ∧
      (L.foldl (fun s r => s.decideRound r) t).rbc1Outputs = t.rbc1Outputs ∧
      (L.foldl (fun s r => s.decideRound r) t).rbc2Outputs = t.rbc2Outputs ∧
      (L.foldl (fun s r => s.decideRound r) t).troMaxRound = t.troMaxRound := by
    intro L
    induction L with
    | nil => intro t; simp
    | cons a L ih =>
      intro t
      rw [List.foldl_cons]
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ih (t.decideRound a)
      rw [e1, e2, e3, e4, e5, e6]
      rcases decideRound_eq a t with e | ⟨d, e⟩ <;> rw [e] <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact key _ s

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Handling a message only records `Activated` messages and messages of the fast choice. -/
theorem handleMsg_eq (msg : Message) (s : Node) :
    s.handleMsg msg = { s with
      actRound := s.actRound, actMsgs := (s.handleMsg msg).actMsgs,
      fast := (s.handleMsg msg).fast } := by
  unfold Node.handleMsg
  split <;> rfl

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Handling a message only adds `Activated` messages. -/
theorem handleMsg_actMsgs (msg : Message) (s : Node) : s.actMsgs ⊆ (s.handleMsg msg).actMsgs := by
  unfold Node.handleMsg
  split
  · exact List.subset_cons_self _ _
  · exact List.Subset.refl _

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.recvVote_inMsgs (src : ℕ) (o : Option ConsensusVal) (F : Fast) :
    (F.recvVote src o).inMsgs = F.inMsgs := by
  unfold Fast.recvVote
  split_ifs <;> rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.recvInput_voteMsgs (src : ℕ) (v : ConsensusVal) (F : Fast) :
    (F.recvInput src v).voteMsgs = F.voteMsgs := by
  unfold Fast.recvInput
  split_ifs <;> rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.mem_recvVote {src : ℕ} {o : Option ConsensusVal} {F : Fast}
    {e : ℕ × Option ConsensusVal} (h : e ∈ (F.recvVote src o).voteMsgs) :
    e ∈ F.voteMsgs ∨ e = (src, o) := by
  unfold Fast.recvVote at h
  split_ifs at h
  · exact .inl h
  · exact (List.mem_append.1 h).imp id List.mem_singleton.1

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.recvVote_subset (src : ℕ) (o : Option ConsensusVal) (F : Fast) :
    F.voteMsgs ⊆ (F.recvVote src o).voteMsgs := by
  unfold Fast.recvVote
  split_ifs
  · exact List.Subset.refl _
  · exact List.subset_append_left _ _

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Early.recv_own (src : ℕ) (o : Option ConsensusVal) (E : Early) :
    (E.recv src o).own = E.own := by
  unfold Early.recv
  split_ifs <;> rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Early.mem_recv {src : ℕ} {o : Option ConsensusVal} {E : Early}
    {e : ℕ × Option ConsensusVal} (h : e ∈ (E.recv src o).msgs) :
    e ∈ E.msgs ∨ e = (src, o) := by
  unfold Early.recv at h
  split_ifs at h
  · exact .inl h
  · exact (List.mem_append.1 h).imp id List.mem_singleton.1

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Early.recv_subset (src : ℕ) (o : Option ConsensusVal) (E : Early) :
    E.msgs ⊆ (E.recv src o).msgs := by
  unfold Early.recv
  split_ifs
  · exact List.Subset.refl _
  · exact List.subset_append_left _ _

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Early.addSelfPending_fields (src : ℕ) (E : Early) :
    (E.addSelfPending src).own = E.own ∧
    (E.addSelfPending src).msgs = E.msgs ∧
    E.selfPending ⊆ (E.addSelfPending src).selfPending ∧
    src ∈ (E.addSelfPending src).selfPending ∧
    ∀ j ∈ (E.addSelfPending src).selfPending, j ∈ E.selfPending ∨ j = src := by
  unfold Early.addSelfPending
  split_ifs with h
  · exact ⟨rfl, rfl, List.Subset.refl _, (inNats_iff _ _).1 h, fun _ hj => .inl hj⟩
  · exact ⟨rfl, rfl, List.subset_cons_of_subset _ (List.Subset.refl _), List.mem_cons_self,
      fun _ hj => (List.mem_cons.1 hj).symm⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Group.addCommitPending_fields (src : ℕ) (G : Group) :
    (G.addCommitPending src).ballot = G.ballot ∧
    (G.addCommitPending src).ballotMsgs = G.ballotMsgs ∧
    (G.addCommitPending src).state = G.state ∧
    (G.addCommitPending src).stateMsgs = G.stateMsgs ∧
    G.commitPending ⊆ (G.addCommitPending src).commitPending ∧
    src ∈ (G.addCommitPending src).commitPending ∧
    ∀ j ∈ (G.addCommitPending src).commitPending, j ∈ G.commitPending ∨ j = src := by
  unfold Group.addCommitPending
  split_ifs with h
  · exact ⟨rfl, rfl, rfl, rfl, List.Subset.refl _, (inNats_iff _ _).1 h, fun _ hj => .inl hj⟩
  · exact ⟨rfl, rfl, rfl, rfl, List.subset_cons_of_subset _ (List.Subset.refl _), List.mem_cons_self,
      fun _ hj => (List.mem_cons.1 hj).symm⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Lock.recvMark_fields (src : ℕ) (o : Option ConsensusVal) (L : Lock) :
    (L.recvMark src o).cand = L.cand ∧
    (L.recvMark src o).candMsgs = L.candMsgs ∧
    (L.recvMark src o).mark = L.mark ∧
    (L.recvMark src o).value = L.value ∧
    (L.recvMark src o).markPending = L.markPending ∧
    (L.recvMark src o).candBallotPending = L.candBallotPending ∧
    (L.recvMark src o).candVotePending = L.candVotePending ∧
    L.markMsgs ⊆ (L.recvMark src o).markMsgs ∧
    ∀ e ∈ (L.recvMark src o).markMsgs, e ∈ L.markMsgs ∨ e = (src, o) := by
  unfold Lock.recvMark
  split_ifs
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.subset_append_left _ _, fun _ h =>
      (List.mem_append.1 h).imp id List.mem_singleton.1⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Lock.resolveMark_fields (src : ℕ) (L : Lock) :
    (L.resolveMark src).cand = L.cand ∧
    (L.resolveMark src).candMsgs = L.candMsgs ∧
    (L.resolveMark src).mark = L.mark ∧
    (L.resolveMark src).value = L.value ∧
    (L.resolveMark src).markPending = L.markPending ∧
    (L.resolveMark src).candBallotPending = L.candBallotPending ∧
    (L.resolveMark src).candVotePending = L.candVotePending ∧
    L.markMsgs ⊆ (L.resolveMark src).markMsgs ∧
    ∀ e ∈ (L.resolveMark src).markMsgs, e ∈ L.markMsgs ∨
      ∃ v, e = (src, some v) ∧ src ∈ L.markPending ∧ (src, v) ∈ L.candMsgs := by
  unfold Lock.resolveMark
  split_ifs with hp
  · cases hf : L.candMsgs.find? fun m => decide (m.1 = src) with
    | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h⟩
    | some m =>
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := Lock.recvMark_fields src (some m.2) L
      refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun e he => ?_⟩
      rcases h9 e he with he | rfl
      · exact .inl he
      · have hm1 := List.find?_some hf
        simp only [decide_eq_true_eq] at hm1
        have hm2 := List.mem_of_find?_eq_some hf
        rw [← hm1]
        exact .inr ⟨m.2, rfl, (inNats_iff _ _).1 (hm1.symm ▸ hp), hm2⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Lock.recvCand_fields (src : ℕ) (v : ConsensusVal) (L : Lock) :
    (L.recvCand src v).cand = L.cand ∧
    (L.recvCand src v).mark = L.mark ∧
    (L.recvCand src v).value = L.value ∧
    (L.recvCand src v).markPending = L.markPending ∧
    (L.recvCand src v).candBallotPending = L.candBallotPending ∧
    (L.recvCand src v).candVotePending = L.candVotePending ∧
    L.candMsgs ⊆ (L.recvCand src v).candMsgs ∧
    L.markMsgs ⊆ (L.recvCand src v).markMsgs ∧
    (∀ e ∈ (L.recvCand src v).candMsgs, e ∈ L.candMsgs ∨ e = (src, v)) ∧
    ∀ e ∈ (L.recvCand src v).markMsgs, e ∈ L.markMsgs ∨
      ∃ w, e = (src, some w) ∧ src ∈ L.markPending ∧ (src, w) ∈ (L.recvCand src v).candMsgs := by
  unfold Lock.recvCand
  split_ifs
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := Lock.resolveMark_fields src L
    exact ⟨h1, h3, h4, h5, h6, h7, by rw [h2], h8, fun _ h => .inl (h2 ▸ h),
      fun e he => (h9 e he).imp id fun ⟨w, hw1, hw2, hw3⟩ => ⟨w, hw1, hw2, h2.symm ▸ hw3⟩⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      Lock.resolveMark_fields src { L with candMsgs := L.candMsgs ++ [(src, v)] }
    exact ⟨h1, h3, h4, h5, h6, h7, by rw [h2]; exact List.subset_append_left _ _, h8,
      fun e he => by rw [h2] at he; exact (List.mem_append.1 he).imp id List.mem_singleton.1,
      fun e he => (h9 e he).imp id fun ⟨w, hw1, hw2, hw3⟩ => ⟨w, hw1, hw2, h2.symm ▸ hw3⟩⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Lock.addMarkPending_fields (src : ℕ) (L : Lock) :
    (L.addMarkPending src).cand = L.cand ∧
    (L.addMarkPending src).candMsgs = L.candMsgs ∧
    (L.addMarkPending src).mark = L.mark ∧
    (L.addMarkPending src).markMsgs = L.markMsgs ∧
    (L.addMarkPending src).value = L.value ∧
    (L.addMarkPending src).candBallotPending = L.candBallotPending ∧
    (L.addMarkPending src).candVotePending = L.candVotePending ∧
    L.markPending ⊆ (L.addMarkPending src).markPending ∧
    src ∈ (L.addMarkPending src).markPending ∧
    ∀ j ∈ (L.addMarkPending src).markPending, j ∈ L.markPending ∨ j = src := by
  unfold Lock.addMarkPending
  split_ifs with h
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, (inNats_iff _ _).1 h, fun _ hj => .inl hj⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.subset_cons_of_subset _ (List.Subset.refl _),
      List.mem_cons_self, fun _ hj => (List.mem_cons.1 hj).symm⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Lock.addCandBallotPending_fields (src : ℕ) (L : Lock) :
    (L.addCandBallotPending src).cand = L.cand ∧
    (L.addCandBallotPending src).candMsgs = L.candMsgs ∧
    (L.addCandBallotPending src).mark = L.mark ∧
    (L.addCandBallotPending src).markMsgs = L.markMsgs ∧
    (L.addCandBallotPending src).value = L.value ∧
    (L.addCandBallotPending src).markPending = L.markPending ∧
    (L.addCandBallotPending src).candVotePending = L.candVotePending ∧
    L.candBallotPending ⊆ (L.addCandBallotPending src).candBallotPending ∧
    src ∈ (L.addCandBallotPending src).candBallotPending ∧
    ∀ j ∈ (L.addCandBallotPending src).candBallotPending, j ∈ L.candBallotPending ∨ j = src := by
  unfold Lock.addCandBallotPending
  split_ifs with h
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, (inNats_iff _ _).1 h, fun _ hj => .inl hj⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.subset_cons_of_subset _ (List.Subset.refl _),
      List.mem_cons_self, fun _ hj => (List.mem_cons.1 hj).symm⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Lock.addCandVotePending_fields (src : ℕ) (L : Lock) :
    (L.addCandVotePending src).cand = L.cand ∧
    (L.addCandVotePending src).candMsgs = L.candMsgs ∧
    (L.addCandVotePending src).mark = L.mark ∧
    (L.addCandVotePending src).markMsgs = L.markMsgs ∧
    (L.addCandVotePending src).value = L.value ∧
    (L.addCandVotePending src).markPending = L.markPending ∧
    (L.addCandVotePending src).candBallotPending = L.candBallotPending ∧
    L.candVotePending ⊆ (L.addCandVotePending src).candVotePending ∧
    src ∈ (L.addCandVotePending src).candVotePending ∧
    ∀ j ∈ (L.addCandVotePending src).candVotePending, j ∈ L.candVotePending ∨ j = src := by
  unfold Lock.addCandVotePending
  split_ifs with h
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, (inNats_iff _ _).1 h, fun _ hj => .inl hj⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.subset_cons_of_subset _ (List.Subset.refl _),
      List.mem_cons_self, fun _ hj => (List.mem_cons.1 hj).symm⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.resolveEarly_fields (src : ℕ) (F : Fast) :
    (F.resolveEarly src).inMsgs = F.inMsgs ∧
    (F.resolveEarly src).supMsgs = F.supMsgs ∧
    (F.resolveEarly src).inSent = F.inSent ∧
    (F.resolveEarly src).supSent = F.supSent ∧
    (F.resolveEarly src).pick = F.pick ∧
    (F.resolveEarly src).vote = F.vote ∧
    (F.resolveEarly src).voteMsgs = F.voteMsgs ∧
    (F.resolveEarly src).grp = F.grp ∧
    (F.resolveEarly src).lock = F.lock ∧
    (F.resolveEarly src).wait = F.wait ∧
    (F.resolveEarly src).early.own = F.early.own ∧
    (F.resolveEarly src).early.selfPending = F.early.selfPending ∧
    F.early.msgs ⊆ (F.resolveEarly src).early.msgs ∧
    ∀ e ∈ (F.resolveEarly src).early.msgs, e ∈ F.early.msgs ∨
      ∃ v, e = (src, some v) ∧ src ∈ F.early.selfPending ∧ (src, v) ∈ F.inMsgs := by
  unfold Fast.resolveEarly
  split_ifs with hp
  · cases hf : F.inMsgs.find? fun m => decide (m.1 = src) with
    | none =>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        List.Subset.refl _, fun _ h => .inl h⟩
    | some m =>
      have hm1 := List.find?_some hf
      simp only [decide_eq_true_eq] at hm1
      have hm2 := List.mem_of_find?_eq_some hf
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Early.recv_own _ _ _, ?_,
        Early.recv_subset _ _ _, fun e he => ?_⟩
      · unfold Early.recv; split_ifs <;> rfl
      · rcases Early.mem_recv he with he | rfl
        · exact .inl he
        · rw [← hm1]
          exact .inr ⟨m.2, rfl, (inNats_iff _ _).1 (hm1.symm ▸ hp), hm2⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      List.Subset.refl _, fun _ h => .inl h⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.resolveBallot_fields (src : ℕ) (F : Fast) :
    (F.resolveBallot src).inMsgs = F.inMsgs ∧
    (F.resolveBallot src).supMsgs = F.supMsgs ∧
    (F.resolveBallot src).inSent = F.inSent ∧
    (F.resolveBallot src).supSent = F.supSent ∧
    (F.resolveBallot src).pick = F.pick ∧
    (F.resolveBallot src).vote = F.vote ∧
    (F.resolveBallot src).voteMsgs = F.voteMsgs ∧
    (F.resolveBallot src).early = F.early ∧
    (F.resolveBallot src).wait = F.wait ∧
    (F.resolveBallot src).grp.ballot = F.grp.ballot ∧
    (F.resolveBallot src).grp.ballotMsgs = F.grp.ballotMsgs ∧
    (F.resolveBallot src).grp.state = F.grp.state ∧
    (F.resolveBallot src).grp.commitPending = F.grp.commitPending ∧
    F.grp.stateMsgs ⊆ (F.resolveBallot src).grp.stateMsgs ∧
    (F.resolveBallot src).lock.cand = F.lock.cand ∧
    (F.resolveBallot src).lock.mark = F.lock.mark ∧
    (F.resolveBallot src).lock.value = F.lock.value ∧
    (F.resolveBallot src).lock.markPending = F.lock.markPending ∧
    (F.resolveBallot src).lock.candBallotPending = F.lock.candBallotPending ∧
    (F.resolveBallot src).lock.candVotePending = F.lock.candVotePending ∧
    F.lock.candMsgs ⊆ (F.resolveBallot src).lock.candMsgs ∧
    F.lock.markMsgs ⊆ (F.resolveBallot src).lock.markMsgs := by
  unfold Fast.resolveBallot
  cases hf : F.grp.ballotMsgs.find? fun m => decide (m.1 = src) with
  | none =>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _,
      rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, List.Subset.refl _⟩
  | some m =>
    dsimp only
    have hG : (if inNats src F.grp.commitPending then F.grp.recvState src (some m.2) else F.grp).ballot = F.grp.ballot ∧
        (if inNats src F.grp.commitPending then F.grp.recvState src (some m.2) else F.grp).ballotMsgs = F.grp.ballotMsgs ∧
        (if inNats src F.grp.commitPending then F.grp.recvState src (some m.2) else F.grp).state = F.grp.state ∧
        (if inNats src F.grp.commitPending then F.grp.recvState src (some m.2) else F.grp).commitPending = F.grp.commitPending ∧
        F.grp.stateMsgs ⊆ (if inNats src F.grp.commitPending then F.grp.recvState src (some m.2) else F.grp).stateMsgs := by
      split_ifs
      · unfold Group.recvState; split_ifs
        · exact ⟨rfl, rfl, rfl, rfl, List.Subset.refl _⟩
        · exact ⟨rfl, rfl, rfl, rfl, List.subset_append_left _ _⟩
      · exact ⟨rfl, rfl, rfl, rfl, List.Subset.refl _⟩
    have hL : (if inNats src F.grp.commitPending || inNats src F.lock.candBallotPending then
          F.lock.recvCand src m.2.2 else F.lock).cand = F.lock.cand ∧
        (if inNats src F.grp.commitPending || inNats src F.lock.candBallotPending then
          F.lock.recvCand src m.2.2 else F.lock).mark = F.lock.mark ∧
        (if inNats src F.grp.commitPending || inNats src F.lock.candBallotPending then
          F.lock.recvCand src m.2.2 else F.lock).value = F.lock.value ∧
        (if inNats src F.grp.commitPending || inNats src F.lock.candBallotPending then
          F.lock.recvCand src m.2.2 else F.lock).markPending = F.lock.markPending ∧
        (if inNats src F.grp.commitPending || inNats src F.lock.candBallotPending then
          F.lock.recvCand src m.2.2 else F.lock).candBallotPending = F.lock.candBallotPending ∧
        (if inNats src F.grp.commitPending || inNats src F.lock.candBallotPending then
          F.lock.recvCand src m.2.2 else F.lock).candVotePending = F.lock.candVotePending ∧
        F.lock.candMsgs ⊆ (if inNats src F.grp.commitPending || inNats src F.lock.candBallotPending then
          F.lock.recvCand src m.2.2 else F.lock).candMsgs ∧
        F.lock.markMsgs ⊆ (if inNats src F.grp.commitPending || inNats src F.lock.candBallotPending then
          F.lock.recvCand src m.2.2 else F.lock).markMsgs := by
      split_ifs
      · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, -⟩ := Lock.recvCand_fields src m.2.2 F.lock
        exact ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, List.Subset.refl _⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      hG.1, hG.2.1, hG.2.2.1, hG.2.2.2.1, hG.2.2.2.2,
      hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2.1, hL.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.resolveVote_fields (src : ℕ) (F : Fast) :
    (F.resolveVote src).inMsgs = F.inMsgs ∧
    (F.resolveVote src).supMsgs = F.supMsgs ∧
    (F.resolveVote src).inSent = F.inSent ∧
    (F.resolveVote src).supSent = F.supSent ∧
    (F.resolveVote src).pick = F.pick ∧
    (F.resolveVote src).vote = F.vote ∧
    (F.resolveVote src).voteMsgs = F.voteMsgs ∧
    (F.resolveVote src).grp = F.grp ∧
    (F.resolveVote src).early = F.early ∧
    (F.resolveVote src).wait = F.wait ∧
    (F.resolveVote src).lock.cand = F.lock.cand ∧
    (F.resolveVote src).lock.mark = F.lock.mark ∧
    (F.resolveVote src).lock.value = F.lock.value ∧
    (F.resolveVote src).lock.markPending = F.lock.markPending ∧
    (F.resolveVote src).lock.candBallotPending = F.lock.candBallotPending ∧
    (F.resolveVote src).lock.candVotePending = F.lock.candVotePending ∧
    F.lock.candMsgs ⊆ (F.resolveVote src).lock.candMsgs ∧
    F.lock.markMsgs ⊆ (F.resolveVote src).lock.markMsgs := by
  unfold Fast.resolveVote
  split_ifs
  · cases hf : F.voteMsgs.find? fun m => decide (m.1 = src) with
    | none =>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, List.Subset.refl _⟩
    | some m =>
      obtain ⟨a, o⟩ := m
      cases o with
      | none =>
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, List.Subset.refl _⟩
      | some v =>
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, -⟩ := Lock.recvCand_fields src v F.lock
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, a1, a2, a3, a4, a5, a6, a7, a8⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, List.Subset.refl _⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.recvInput_find {src j : ℕ} {w v : ConsensusVal} {F : Fast}
    (h : (F.inMsgs.find? fun m => decide (m.1 = j)) = some (j, v)) :
    ((F.recvInput src w).inMsgs.find? fun m => decide (m.1 = j)) = some (j, v) := by
  unfold Fast.recvInput
  split_ifs
  · exact h
  · simp only [List.find?_append, h, Option.or]

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.recvInput_unique (src : ℕ) (v : ConsensusVal) (F : Fast)
    (h : (F.inMsgs.map Prod.fst).Nodup) :
    ((F.recvInput src v).inMsgs.map Prod.fst).Nodup := by
  unfold Fast.recvInput
  split_ifs with hs
  · exact h
  · simp only [List.map_append, List.map_cons, List.map_nil, Prod.fst]
    exact List.nodup_append.2 ⟨h, List.nodup_singleton _,
      by simpa using fun a ha (he : a = src) => hs ((inNats_iff _ _).2 (he ▸ ha))⟩

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- An input recorded when handling a message was recorded before, or is the content of the
message. -/
theorem handleMsg_inMsgs {msg : Message} {s : Node} {e : ℕ × ConsensusVal}
    (h : e ∈ (s.handleMsg msg).fast.inMsgs) :
    e ∈ s.fast.inMsgs ∨
      ∃ q, msg = (e.1, 0 :: 1 :: q) ∧ ConsensusValSerial.decode q = some e.2 := by
  obtain ⟨src, p⟩ := msg
  unfold Node.handleMsg at h
  split at h
  · exact .inl h
  · simp only [Fast.recv] at h
    split at h
    · split at h
      · next v hv =>
        rw [(Fast.resolveEarly_fields src _).1] at h
        unfold Fast.recvInput at h
        split_ifs at h
        · exact .inl h
        · rcases List.mem_append.1 h with h | h
          · exact .inl h
          · rw [List.mem_singleton.1 h]
            exact .inr ⟨_, rfl, hv⟩
      · exact .inl h
    · exact .inl h
    · rw [Fast.recvVote_inMsgs] at h
      exact .inl h
    · split at h
      · rw [(Fast.resolveVote_fields src _).1, Fast.recvVote_inMsgs] at h
        exact .inl h
      · exact .inl h
    · split at h <;> exact .inl h
    · exact .inl h
    · split at h <;> exact .inl h
    · split at h
      · rw [(Fast.resolveBallot_fields src _).1] at h
        change e ∈ (Fast.recvVote _ _ _).inMsgs at h
        rw [Fast.recvVote_inMsgs] at h
        exact .inl h
      · exact .inl h
    · exact .inl h
    · rw [(Fast.resolveBallot_fields src _).1] at h
      exact .inl h
    · exact .inl h
    · split at h
      · split at h <;> exact .inl h
      · exact .inl h
    · rw [(Fast.resolveEarly_fields src _).1] at h
      exact .inl h
    · exact .inl h
    · rw [(Fast.resolveBallot_fields src _).1] at h
      exact .inl h
    · rw [(Fast.resolveVote_fields src _).1] at h
      exact .inl h
    · exact .inl h

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- A vote recorded when handling a message was recorded before, or is the content of the
message. -/
theorem handleMsg_voteMsgs {msg : Message} {s : Node} {e : ℕ × Option ConsensusVal}
    (h : e ∈ (s.handleMsg msg).fast.voteMsgs) :
    e ∈ s.fast.voteMsgs ∨ (msg = (e.1, [0, 3]) ∧ e.2 = none) ∨
      (∃ q v, msg = (e.1, 0 :: 4 :: q) ∧ ConsensusValSerial.decode q = some v ∧ e.2 = some v) ∨
      ∃ q, msg = (e.1, 0 :: 8 :: q) ∧ e.2 = none := by
  obtain ⟨src, p⟩ := msg
  unfold Node.handleMsg at h
  split at h
  · exact .inl h
  · simp only [Fast.recv] at h
    split at h
    · split at h
      · rw [(Fast.resolveEarly_fields src _).2.2.2.2.2.2.1, Fast.recvInput_voteMsgs] at h
        exact .inl h
      · exact .inl h
    · exact .inl h
    · rcases Fast.mem_recvVote h with h | rfl
      · exact .inl h
      · exact .inr (.inl ⟨rfl, rfl⟩)
    · split at h
      · next v hv =>
        rw [(Fast.resolveVote_fields src _).2.2.2.2.2.2.1] at h
        rcases Fast.mem_recvVote h with h | rfl
        · exact .inl h
        · exact .inr (.inr (.inl ⟨_, v, rfl, hv, rfl⟩))
      · exact .inl h
    · split at h <;> exact .inl h
    · exact .inl h
    · split at h <;> exact .inl h
    · split at h
      · rw [(Fast.resolveBallot_fields src _).2.2.2.2.2.2.1] at h
        rcases Fast.mem_recvVote h with h | rfl
        · exact .inl h
        · exact .inr (.inr (.inr ⟨_, rfl, rfl⟩))
      · exact .inl h
    · exact .inl h
    · rw [(Fast.resolveBallot_fields src _).2.2.2.2.2.2.1] at h
      exact .inl h
    · exact .inl h
    · split at h
      · split at h <;> exact .inl h
      · exact .inl h
    · rw [(Fast.resolveEarly_fields src _).2.2.2.2.2.2.1] at h
      exact .inl h
    · exact .inl h
    · rw [(Fast.resolveBallot_fields src _).2.2.2.2.2.2.1] at h
      exact .inl h
    · rw [(Fast.resolveVote_fields src _).2.2.2.2.2.2.1] at h
      exact .inl h
    · exact .inl h

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Handling a message does not change the choice and the vote, and keeps the recorded votes. -/
theorem handleMsg_fast (msg : Message) (s : Node) :
    (s.handleMsg msg).fast.pick = s.fast.pick ∧ (s.handleMsg msg).fast.vote = s.fast.vote ∧
      s.fast.voteMsgs ⊆ (s.handleMsg msg).fast.voteMsgs := by
  have hV : ∀ (src : ℕ) (o : Option ConsensusVal) (F : Fast),
      (F.recvVote src o).pick = F.pick ∧ (F.recvVote src o).vote = F.vote := fun src o F => by
    unfold Fast.recvVote
    split_ifs <;> exact ⟨rfl, rfl⟩
  unfold Node.handleMsg
  split
  · exact ⟨rfl, rfl, List.Subset.refl _⟩
  · simp only [Fast.recv]
    split
    · split
      · rw [(Fast.resolveEarly_fields _ _).2.2.2.2.1, (Fast.resolveEarly_fields _ _).2.2.2.2.2.1,
            (Fast.resolveEarly_fields _ _).2.2.2.2.2.2.1]
        unfold Fast.recvInput
        split_ifs <;> exact ⟨rfl, rfl, List.Subset.refl _⟩
      · exact ⟨rfl, rfl, List.Subset.refl _⟩
    · exact ⟨rfl, rfl, List.Subset.refl _⟩
    · exact ⟨(hV _ _ _).1, (hV _ _ _).2, Fast.recvVote_subset _ _ _⟩
    · split
      · rw [(Fast.resolveVote_fields _ _).2.2.2.2.1, (Fast.resolveVote_fields _ _).2.2.2.2.2.1,
            (Fast.resolveVote_fields _ _).2.2.2.2.2.2.1]
        exact ⟨(hV _ _ _).1, (hV _ _ _).2, Fast.recvVote_subset _ _ _⟩
      · exact ⟨rfl, rfl, List.Subset.refl _⟩
    · split <;> exact ⟨rfl, rfl, List.Subset.refl _⟩
    · exact ⟨rfl, rfl, List.Subset.refl _⟩
    · split <;> exact ⟨rfl, rfl, List.Subset.refl _⟩
    · split
      · rw [(Fast.resolveBallot_fields _ _).2.2.2.2.1, (Fast.resolveBallot_fields _ _).2.2.2.2.2.1,
            (Fast.resolveBallot_fields _ _).2.2.2.2.2.2.1]
        exact ⟨(hV _ _ _).1, (hV _ _ _).2, Fast.recvVote_subset _ _ _⟩
      · exact ⟨rfl, rfl, List.Subset.refl _⟩
    · exact ⟨rfl, rfl, List.Subset.refl _⟩
    · rw [(Fast.resolveBallot_fields _ _).2.2.2.2.1, (Fast.resolveBallot_fields _ _).2.2.2.2.2.1,
          (Fast.resolveBallot_fields _ _).2.2.2.2.2.2.1]
      exact ⟨rfl, rfl, List.Subset.refl _⟩
    · exact ⟨rfl, rfl, List.Subset.refl _⟩
    · split
      · split <;> exact ⟨rfl, rfl, List.Subset.refl _⟩
      · exact ⟨rfl, rfl, List.Subset.refl _⟩
    · rw [(Fast.resolveEarly_fields _ _).2.2.2.2.1, (Fast.resolveEarly_fields _ _).2.2.2.2.2.1,
          (Fast.resolveEarly_fields _ _).2.2.2.2.2.2.1]
      exact ⟨rfl, rfl, List.Subset.refl _⟩
    · exact ⟨rfl, rfl, List.Subset.refl _⟩
    · rw [(Fast.resolveBallot_fields _ _).2.2.2.2.1, (Fast.resolveBallot_fields _ _).2.2.2.2.2.1,
          (Fast.resolveBallot_fields _ _).2.2.2.2.2.2.1]
      exact ⟨rfl, rfl, List.Subset.refl _⟩
    · rw [(Fast.resolveVote_fields _ _).2.2.2.2.1, (Fast.resolveVote_fields _ _).2.2.2.2.2.1,
          (Fast.resolveVote_fields _ _).2.2.2.2.2.2.1]
      exact ⟨rfl, rfl, List.Subset.refl _⟩
    · exact ⟨rfl, rfl, List.Subset.refl _⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.mem_of_isValid {votes : List ConsensusVal} {v : ConsensusVal}
    (h : isValid votes v = true) : v ∈ votes := by
  simp only [isValid, List.any_eq_true, bytesEqual_eq, decide_eq_true_eq] at h
  obtain ⟨w, hw, hwe⟩ := h
  exact encode_inj_iff.1 hwe ▸ hw

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.isVoteFor_iff {v : ConsensusVal} {o : Option ConsensusVal} :
    isVoteFor v o = true ↔ o = some v := by
  cases o with
  | none => simp [isVoteFor]
  | some w => simp [isVoteFor, bytesEqual_eq, encode_inj_iff]

variable [ConsensusValSerial] in
/-- A supported input is a valid vote, and the recorded input of a participant. -/
theorem _root_.Das.Fast.supported_spec {votes : List ConsensusVal} {F : Fast} {v : ConsensusVal}
    (h : F.supported votes = some v) : v ∈ votes ∧ ∃ j ∈ participants, (j, v) ∈ F.inMsgs := by
  unfold Fast.supported at h
  dsimp only at h
  split_ifs at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
  have hm := List.mem_of_find?_eq_some he
  obtain ⟨j, hj, hb⟩ := List.mem_filterMap.1 hm
  obtain ⟨m, hm1, hm2⟩ := Option.bind_eq_some_iff.1 hb
  have h1 := List.mem_of_find?_eq_some hm1
  have h2 := List.find?_some hm1
  simp only [decide_eq_true_eq] at h2
  dsimp only at hm2
  split_ifs at hm2 with hc
  cases hm2
  rw [Bool.and_eq_true] at hc
  refine ⟨mem_of_isValid hc.2, j, hj, ?_⟩
  rw [← h2]
  exact h1

/-- The participants that have voted otherwise than for `v`, as far as the node knows. -/
abbrev _root_.Das.Fast.Against [ConsensusValSerial] (F : Fast) (v : ConsensusVal) : Prop :=
  IsWeakQuorum (F.voters fun o => !isVoteFor v o)

omit [ConsensusCommittee] in
theorem _root_.Das.Fast.mem_voters {F : Fast} {p : Option ConsensusVal → Bool} {n : ℕ} :
    n ∈ F.voters p ↔ n ∈ participants ∧ ∃ o, (n, o) ∈ F.voteMsgs ∧ p o = true := by
  simp only [Fast.voters, List.mem_filter, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨⟨a, o⟩, h1, rfl, h2⟩
    exact ⟨o, h1, h2⟩
  · rintro ⟨o, h1, h2⟩
    exact ⟨_, h1, rfl, h2⟩

omit [ConsensusCommittee] in
theorem _root_.Das.Early.mem_voters {E : Early} {p : Option ConsensusVal → Bool} {n : ℕ} :
    n ∈ E.voters p ↔ n ∈ participants ∧ ∃ o, (n, o) ∈ E.msgs ∧ p o = true := by
  simp only [Early.voters, List.mem_filter, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨⟨a, o⟩, h1, rfl, h2⟩
    exact ⟨o, h1, h2⟩
  · rintro ⟨o, h1, h2⟩
    exact ⟨_, h1, rfl, h2⟩

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.Early.unanimous_spec {E : Early} {v : ConsensusVal}
    (h : E.unanimous = some v) : ∀ n ∈ participants, (n, some v) ∈ E.msgs := by
  intro n hn
  have h1 := List.find?_some h
  simp only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨⟨a, o⟩, h2, rfl, h3⟩ := h1 n hn
  rw [isVoteFor_iff] at h3
  exact h3 ▸ h2

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.Against.mono {F F' : Fast} {v : ConsensusVal} (h : F.Against v)
    (hs : F.voteMsgs ⊆ F'.voteMsgs) : F'.Against v := by
  obtain ⟨q, hq, hsub⟩ := h
  refine ⟨q, hq, fun n hn => ?_⟩
  obtain ⟨h1, o, h2, h3⟩ := Fast.mem_voters.1 (hsub hn)
  exact Fast.mem_voters.2 ⟨h1, o, hs h2, h3⟩

variable [ConsensusValSerial] in
/-- The chosen value is the vote of the node, or a valid vote that is the recorded input or the
recorded vote of a participant. If the node has voted for `w`, then it chooses `w`, unless a weak
quorum has voted otherwise. -/
theorem _root_.Das.Fast.choice_spec {votes : List ConsensusVal} {F : Fast}
    {o : Option ConsensusVal} {v : ConsensusVal} (h : F.choice votes o = some v) :
    (o = some v ∨ (v ∈ votes ∧ ((∃ j ∈ participants, (j, v) ∈ F.inMsgs) ∨
      ∃ j ∈ participants, (j, some v) ∈ F.voteMsgs))) ∧
    ∀ w, o = some w → v = w ∨ F.Against w := by
  unfold Fast.choice at h
  split at h
  · next w =>
    split_ifs at h with hc
    · obtain ⟨h1, h2⟩ := Fast.supported_spec h
      refine ⟨.inr ⟨h1, .inl h2⟩, fun w' hw' => .inr ?_⟩
      cases hw'
      rwa [isWeakQuorumB_eq, decide_eq_true_iff] at hc
    · cases h
      exact ⟨.inl rfl, fun w' hw' => .inl (Option.some.inj hw')⟩
  · refine ⟨.inr ?_, fun w hw => by cases hw⟩
    split at h
    · next w hw =>
      cases h
      have h1 := List.find?_some hw
      rw [Bool.and_eq_true] at h1
      refine ⟨mem_of_isValid h1.2, .inr ?_⟩
      obtain ⟨j, hj, hb⟩ := List.mem_filterMap.1 (List.mem_of_find?_eq_some hw)
      obtain ⟨m, hm1, hm2⟩ := Option.bind_eq_some_iff.1 hb
      have h2 := List.find?_some hm1
      simp only [decide_eq_true_eq] at h2
      refine ⟨j, hj, ?_⟩
      rw [← h2, ← hm2]
      exact List.mem_of_find?_eq_some hm1
    · obtain ⟨h1, h2⟩ := Fast.supported_spec h
      exact ⟨h1, .inl h2⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.sendInput_fields (o : Option ConsensusVal) [ConsensusValSerial] (F : Fast) :
    (F.sendInput o).1 = { F with inSent := (F.sendInput o).1.inSent } := by
  unfold Fast.sendInput
  split <;> rfl

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.sendSupport_fields (nid : ℕ) (votes : List ConsensusVal) (F : Fast) :
    (F.sendSupport nid votes).1 = { F with supSent := (F.sendSupport nid votes).1.supSent, early := (F.sendSupport nid votes).1.early } := by
  unfold Fast.sendSupport
  dsimp only
  split_ifs <;> rfl

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.sendSupport_early_msgs (nid : ℕ) (votes : List ConsensusVal) (F : Fast) :
    (F.sendSupport nid votes).1.early.msgs = F.early.msgs := by
  unfold Fast.sendSupport
  dsimp only
  split_ifs <;> rfl

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.sendSupport_early_mono {nid : ℕ} {votes : List ConsensusVal} {F : Fast}
    (h : F.supSent.isEmpty = false) : (F.sendSupport nid votes).1.early.own = F.early.own := by
  unfold Fast.sendSupport
  dsimp only
  simp only [h, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.sendSupport_early {nid : ℕ} {votes : List ConsensusVal} {F : Fast}
    {v : ConsensusVal} (h : (F.sendSupport nid votes).1.early.own = some (some v)) :
    F.early.own = some (some v) ∨ (F.supSent = [] ∧ F.vote = none ∧ v ∈ votes ∧
      ∃ j, participants.head? = some j ∧ (j, v) ∈ F.inMsgs) := by
  unfold Fast.sendSupport at h
  dsimp only at h
  by_cases hc : !((F.inMsgs.filter fun m => isValid votes m.2)).isEmpty && F.supSent.isEmpty &&
      (decide (2 ≤ (F.inMsgs.filter fun m => isValid votes m.2).length) || F.ready votes)
  · simp only [hc, ite_true] at h
    by_cases hv : F.vote.isNone && F.lock.cand.isNone
    · simp only [hv, ite_true] at h
      have hMap := Option.some.inj h
      obtain ⟨⟨j, w⟩, hFind, hEq⟩ := Option.map_eq_some_iff.1 hMap
      change w = v at hEq
      subst v
      have hMem := List.mem_of_find?_eq_some hFind
      have hValid := (List.mem_filter.1 hMem).2
      have hj := List.find?_some hFind
      simp only [decide_eq_true_eq] at hj
      rw [Bool.and_eq_true, Bool.and_eq_true] at hc
      rw [Bool.and_eq_true] at hv
      exact .inr ⟨by simpa using hc.1.2, by simpa using hv.1,
        mem_of_isValid hValid, j, hj, (List.mem_filter.1 hMem).1⟩
    · simp only [hv] at h; cases h
  · simp only [hc] at h; exact .inl h

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.sendSupport_early_cand {nid : ℕ} {votes : List ConsensusVal} {F : Fast}
    {v : ConsensusVal} (h : (F.sendSupport nid votes).1.early.own = some (some v))
    (hn : F.early.own ≠ some (some v)) : F.lock.cand = none := by
  unfold Fast.sendSupport at h
  dsimp only at h
  by_cases hc : !((F.inMsgs.filter fun m => isValid votes m.2)).isEmpty && F.supSent.isEmpty &&
      (decide (2 ≤ (F.inMsgs.filter fun m => isValid votes m.2).length) || F.ready votes)
  · simp only [hc, ite_true] at h
    by_cases hv : F.vote.isNone && F.lock.cand.isNone
    · rw [Bool.and_eq_true] at hv
      simpa using hv.2
    · simp only [hv] at h; cases h
  · simp only [hc] at h; exact False.elim (hn h)

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.mem_sendSupport {nid : ℕ} {votes : List ConsensusVal} {F : Fast}
    {p : ByteString} (h : p ∈ (F.sendSupport nid votes).2) :
    (∃ l, p = encodeSupport l) ∨
      (∃ o l, (F.sendSupport nid votes).1.early.own = some o ∧ p = encodeEarly o l) ∨
      ∃ v l, (F.sendSupport nid votes).1.early.own = some (some v) ∧ (nid, v) ∈ F.inMsgs ∧
        p = encodeEarlySelf l := by
  unfold Fast.sendSupport at h ⊢
  dsimp only at h ⊢
  by_cases hc : !((F.inMsgs.filter fun m => isValid votes m.2)).isEmpty && F.supSent.isEmpty &&
      (decide (2 ≤ (F.inMsgs.filter fun m => isValid votes m.2).length) || F.ready votes)
  · simp only [hc, ite_true] at h ⊢
    generalize ho : (if F.vote.isNone && F.lock.cand.isNone then
      ((F.inMsgs.filter fun m => isValid votes m.2).find? fun m =>
        decide (participants.head? = some m.1)).map Prod.snd else none) = o at h ⊢
    cases o with
    | none => exact .inr (.inl ⟨none, _, rfl, List.mem_singleton.1 h⟩)
    | some v =>
      dsimp only at h
      split_ifs at h with hnid
      · right; right
        simp only [decide_eq_true_eq] at hnid
        by_cases hv : (F.vote.isNone && F.lock.cand.isNone) = true
        · simp only [hv, ite_true] at ho
          obtain ⟨⟨j, w⟩, hf, he⟩ := Option.map_eq_some_iff.1 ho
          dsimp only at he
          subst w
          have hj := List.find?_some hf
          simp only [decide_eq_true_eq] at hj
          have hjn : j = nid := Option.some.inj (hj.symm.trans hnid)
          subst hjn
          exact ⟨v, _, rfl, (List.mem_filter.1 (List.mem_of_find?_eq_some hf)).1, List.mem_singleton.1 h⟩
        · simp only [hv, ite_false] at ho
          cases ho
      · exact .inr (.inl ⟨some v, _, rfl, List.mem_singleton.1 h⟩)
  · simp only [hc] at h
    cases h

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.castVote_fields (nid : ℕ) (votes : List ConsensusVal) (tro : Bool)
    (F : Fast) :
    (F.castVote nid votes tro).1 = { F with
      vote := (F.castVote nid votes tro).1.vote
      grp := { F.grp with ballot := (F.castVote nid votes tro).1.grp.ballot } } := by
  unfold Fast.castVote
  split
  · rfl
  · dsimp only
    split_ifs
    · rfl
    · rfl
    · split <;> rfl
    · rfl

variable [ConsensusValSerial] in
/-- A new ballot is cast together with a blank vote, by a node without the TRO output of round `0`. Its
value is a valid vote and the recorded input of a participant. -/
theorem _root_.Das.Fast.castVote_ballot {nid : ℕ} {votes : List ConsensusVal} {tro : Bool} {F : Fast}
    {b : Ballot} (h : (F.castVote nid votes tro).1.grp.ballot = some b) :
    F.grp.ballot = some b ∨ ((F.castVote nid votes tro).1.vote = some none ∧ F.vote = none ∧
      b.1.length ≤ participants.length ∧ b.2 ∈ votes ∧
      ∃ j ∈ participants, (j, b.2) ∈ F.inMsgs) := by
  unfold Fast.castVote at h ⊢
  split at h
  · exact .inl h
  · next h0 =>
    dsimp only at h ⊢
    split_ifs at h ⊢ with h1 h2 h3
    · exact .inl h
    · exact .inl h
    · split at h
      · next m hm =>
        cases h
        refine .inr ⟨rfl, h0, ?_, ?_⟩
        · rw [List.length_map]
          exact List.length_filterMap_le _ _
        obtain ⟨j', hj, hb⟩ := List.mem_filterMap.1 (List.mem_of_head? hm)
        obtain ⟨m', hm1, hm2⟩ := Option.bind_eq_some_iff.1 hb
        have h4 := List.find?_some hm1
        simp only [decide_eq_true_eq] at h4
        split_ifs at hm2 with hc
        cases hm2
        refine ⟨mem_of_isValid hc, j', hj, ?_⟩
        rw [← h4]
        exact List.mem_of_find?_eq_some hm1
      · exact .inl h
    · exact .inl h

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.castVote_ballot_mono {nid : ℕ} {votes : List ConsensusVal} {tro : Bool}
    {F : Fast} (hv : ∀ b, F.grp.ballot = some b → F.vote ≠ none) {b : Ballot}
    (h : F.grp.ballot = some b) : (F.castVote nid votes tro).1.grp.ballot = some b := by
  unfold Fast.castVote
  split
  · exact h
  · next h0 => exact absurd h0 (hv b h)

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.choose_fields (nid : ℕ) (votes : List ConsensusVal) (F : Fast) :
    F.choose nid votes = { F with pick := (F.choose nid votes).pick } := by
  unfold Fast.choose
  split
  · dsimp only
    split_ifs <;> rfl
  · rfl

variable [ConsensusValSerial] in
/-- A new choice is made by a node that has voted, if no ballot can be decided without it. -/
theorem _root_.Das.Fast.choose_pick {nid : ℕ} {votes : List ConsensusVal} {F : Fast}
    {v : ConsensusVal} (h : (F.choose nid votes).pick = some v) :
    F.pick = some v ∨ (F.clear nid = true ∧ ∃ o, F.vote = some o ∧ F.choiceE votes o = some v) := by
  unfold Fast.choose at h
  split at h
  · next o _ ho =>
    dsimp only at h
    split_ifs at h with hc
    · rw [Bool.and_eq_true, Bool.and_eq_true] at hc
      exact .inr ⟨hc.1.1, o, ho, h⟩
    · exact .inl h
  · exact .inl h

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.choose_pick_mono {nid : ℕ} {votes : List ConsensusVal} {F : Fast}
    {v : ConsensusVal} (h : F.pick = some v) : (F.choose nid votes).pick = some v := by
  unfold Fast.choose
  split
  · next h0 _ =>
    rw [h0] at h
    cases h
  · exact h

variable [ConsensusValSerial] in
/-- A new vote is blank, or for a valid vote that is the recorded input of a participant; in the
second case the node does not have the TRO output of round `0`. -/
theorem _root_.Das.Fast.castVote_vote {nid : ℕ} {votes : List ConsensusVal} {tro : Bool} {F : Fast}
    {v : ConsensusVal} (h : (F.castVote nid votes tro).1.vote = some (some v)) :
    F.vote = some (some v) ∨ (F.vote = none ∧ tro = false ∧ v ∈ votes ∧
      ∃ j ∈ participants, (j, v) ∈ F.inMsgs) := by
  unfold Fast.castVote at h
  split at h
  · exact .inl h
  · next h0 =>
    dsimp only at h
    split_ifs at h with h1 h2 h3
    · cases h
    · refine .inr ⟨h0, by simpa using h1, ?_⟩
      obtain ⟨⟨j, w⟩, he, hw⟩ := Option.map_eq_some_iff.1 (Option.some.inj h)
      dsimp only at hw
      subst hw
      obtain ⟨j', hj, hb⟩ := List.mem_filterMap.1 (List.mem_of_head? he)
      obtain ⟨m, hm1, hm2⟩ := Option.bind_eq_some_iff.1 hb
      have h4 := List.find?_some hm1
      simp only [decide_eq_true_eq] at h4
      split_ifs at hm2 with hc
      cases hm2
      refine ⟨mem_of_isValid hc, j, hj, ?_⟩
      rw [← h4]
      exact List.mem_of_find?_eq_some hm1
    · split at h <;> cases h
    · rw [h0] at h
      cases h

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.castVote_mono {nid : ℕ} {votes : List ConsensusVal} {tro : Bool} {F : Fast}
    {o : Option ConsensusVal} (h : F.vote = some o) :
    (F.castVote nid votes tro).1.vote = some o := by
  unfold Fast.castVote
  rw [h]
  exact h

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.mem_castVote {nid : ℕ} {votes : List ConsensusVal} {tro : Bool} {F : Fast}
    {p : ByteString} (h : p ∈ (F.castVote nid votes tro).2) :
    (∃ o, (F.castVote nid votes tro).1.vote = some o ∧ p = encodeVote o) ∨
      ∃ b, (F.castVote nid votes tro).1.grp.ballot = some b ∧
        (F.castVote nid votes tro).1.vote = some none ∧ p = encodeCast b := by
  unfold Fast.castVote at h ⊢
  split at h
  · simp at h
  · dsimp only at h ⊢
    split_ifs at h ⊢
    · exact .inl ⟨_, rfl, List.mem_singleton.1 h⟩
    · exact .inl ⟨_, rfl, List.mem_singleton.1 h⟩
    · split at h
      · exact .inr ⟨_, rfl, rfl, List.mem_singleton.1 h⟩
      · exact .inl ⟨_, rfl, List.mem_singleton.1 h⟩
    · simp at h

variable [ConsensusValSerial] in
/-- A new ballot is sent. -/
theorem _root_.Das.Fast.castVote_new {nid : ℕ} {votes : List ConsensusVal} {tro : Bool} {F : Fast}
    {b : Ballot} (h : (F.castVote nid votes tro).1.grp.ballot = some b) :
    F.grp.ballot = some b ∨ encodeCast b ∈ (F.castVote nid votes tro).2 := by
  unfold Fast.castVote at h ⊢
  split at h
  · exact .inl h
  · dsimp only at h ⊢
    split_ifs at h ⊢
    · exact .inl h
    · exact .inl h
    · split at h
      · cases h
        exact .inr (List.mem_singleton_self _)
      · exact .inl h
    · exact .inl h

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.resolveBallot_mem {src : ℕ} {F : Fast} :
    (∀ e ∈ (F.resolveBallot src).grp.stateMsgs, e ∈ F.grp.stateMsgs ∨
      ∃ b, e = (src, some b) ∧ src ∈ F.grp.commitPending ∧ (src, b) ∈ F.grp.ballotMsgs) ∧
    (∀ e ∈ (F.resolveBallot src).lock.candMsgs, e ∈ F.lock.candMsgs ∨
      ∃ b, e = (src, b.2) ∧ (src ∈ F.grp.commitPending ∨ src ∈ F.lock.candBallotPending) ∧
        (src, b) ∈ F.grp.ballotMsgs) ∧
    (∀ e ∈ (F.resolveBallot src).lock.markMsgs, e ∈ F.lock.markMsgs ∨
      ∃ v, e = (src, some v) ∧ src ∈ F.lock.markPending ∧ (src, v) ∈ (F.resolveBallot src).lock.candMsgs) := by
  unfold Fast.resolveBallot
  cases hf : F.grp.ballotMsgs.find? fun m => decide (m.1 = src) with
  | none => exact ⟨fun _ h => .inl h, fun _ h => .inl h, fun _ h => .inl h⟩
  | some m =>
    have hm1 := List.find?_some hf
    simp only [decide_eq_true_eq] at hm1
    have hm2 := List.mem_of_find?_eq_some hf
    dsimp only
    refine ⟨fun e he => ?_, fun e he => ?_, fun e he => ?_⟩
    · split_ifs at he with hp
      · unfold Group.recvState at he
        split_ifs at he
        · exact .inl he
        · rcases List.mem_append.1 he with he | he
          · exact .inl he
          · rw [List.mem_singleton.1 he]
            exact .inr ⟨m.2, rfl, (inNats_iff _ _).1 hp, hm1 ▸ hm2⟩
      · exact .inl he
    · split_ifs at he with hp
      · rcases (Lock.recvCand_fields src m.2.2 F.lock).2.2.2.2.2.2.2.2.1 e he with he | rfl
        · exact .inl he
        · rw [Bool.or_eq_true, inNats_iff, inNats_iff] at hp
          exact .inr ⟨m.2, rfl, hp, hm1 ▸ hm2⟩
      · exact .inl he
    · split_ifs at he with hp
      · rcases (Lock.recvCand_fields src m.2.2 F.lock).2.2.2.2.2.2.2.2.2 e he with he | ⟨w, hw1, hw2, hw3⟩
        · exact .inl he
        · exact .inr ⟨w, hw1, hw2, by simpa [hp] using hw3⟩
      · exact .inl he

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.resolveVote_mem {src : ℕ} {F : Fast} :
    (∀ e ∈ (F.resolveVote src).lock.candMsgs, e ∈ F.lock.candMsgs ∨
      ∃ v, e = (src, v) ∧ src ∈ F.lock.candVotePending ∧ (src, some v) ∈ F.voteMsgs) ∧
    (∀ e ∈ (F.resolveVote src).lock.markMsgs, e ∈ F.lock.markMsgs ∨
      ∃ v, e = (src, some v) ∧ src ∈ F.lock.markPending ∧ (src, v) ∈ (F.resolveVote src).lock.candMsgs) := by
  unfold Fast.resolveVote
  split_ifs with hp
  · cases hf : F.voteMsgs.find? fun m => decide (m.1 = src) with
    | none => exact ⟨fun _ h => .inl h, fun _ h => .inl h⟩
    | some m =>
      have hm1 := List.find?_some hf
      simp only [decide_eq_true_eq] at hm1
      have hm2 := List.mem_of_find?_eq_some hf
      obtain ⟨a, o⟩ := m
      dsimp only at hm1
      cases o with
      | none => exact ⟨fun _ h => .inl h, fun _ h => .inl h⟩
      | some v =>
        refine ⟨fun e he => ?_, fun e he => ?_⟩
        · rcases (Lock.recvCand_fields src v F.lock).2.2.2.2.2.2.2.2.1 e he with he | rfl
          · exact .inl he
          · have hmem : (src, some v) ∈ F.voteMsgs := hm1 ▸ hm2
            exact .inr ⟨v, rfl, (inNats_iff _ _).1 hp, hmem⟩
        · exact (Lock.recvCand_fields src v F.lock).2.2.2.2.2.2.2.2.2 e he
  · exact ⟨fun _ h => .inl h, fun _ h => .inl h⟩

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Handling a message keeps the lock's own fields and grows its message and pending lists. -/
theorem handleMsg_lock_fields (msg : Message) (s : Node) :
    (s.handleMsg msg).fast.lock.cand = s.fast.lock.cand ∧
    (s.handleMsg msg).fast.lock.mark = s.fast.lock.mark ∧
    (s.handleMsg msg).fast.lock.value = s.fast.lock.value ∧
    s.fast.lock.candMsgs ⊆ (s.handleMsg msg).fast.lock.candMsgs ∧
    s.fast.lock.markMsgs ⊆ (s.handleMsg msg).fast.lock.markMsgs ∧
    s.fast.lock.markPending ⊆ (s.handleMsg msg).fast.lock.markPending ∧
    s.fast.lock.candBallotPending ⊆ (s.handleMsg msg).fast.lock.candBallotPending ∧
    s.fast.lock.candVotePending ⊆ (s.handleMsg msg).fast.lock.candVotePending := by
  have hV : ∀ (src : ℕ) (o : Option ConsensusVal) (F : Fast),
      (F.recvVote src o).lock = F.lock := fun src o F => by
    unfold Fast.recvVote; split_ifs <;> rfl
  have hI : ∀ (src : ℕ) (v : ConsensusVal) (F : Fast),
      (F.recvInput src v).lock = F.lock := fun src v F => by
    unfold Fast.recvInput; split_ifs <;> rfl
  have h0 : s.fast.lock.cand = s.fast.lock.cand ∧ s.fast.lock.mark = s.fast.lock.mark ∧
      s.fast.lock.value = s.fast.lock.value ∧ s.fast.lock.candMsgs ⊆ s.fast.lock.candMsgs ∧
      s.fast.lock.markMsgs ⊆ s.fast.lock.markMsgs ∧ s.fast.lock.markPending ⊆ s.fast.lock.markPending ∧
      s.fast.lock.candBallotPending ⊆ s.fast.lock.candBallotPending ∧
      s.fast.lock.candVotePending ⊆ s.fast.lock.candVotePending :=
    ⟨rfl, rfl, rfl, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _,
      List.Subset.refl _⟩
  unfold Node.handleMsg
  split
  · exact h0
  · simp only [Fast.recv]
    split
    · split
      · rw [(Fast.resolveEarly_fields _ _).2.2.2.2.2.2.2.2.1, hI]; exact h0
      · exact h0
    · exact h0
    · rw [hV]; exact h0
    · split
      · obtain ⟨-, -, -, -, -, -, -, -, -, -, a1, a2, a3, a4, a5, a6, a7, a8⟩ :=
          Fast.resolveVote_fields msg.1 (s.fast.recvVote msg.1 (some _))
        rw [hV] at a1 a2 a3 a4 a5 a6 a7 a8
        exact ⟨a1, a2, a3, a7, a8, by rw [a4], by rw [a5], by rw [a6]⟩
      · exact h0
    · split
      · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, -⟩ := Lock.recvCand_fields msg.1 _ s.fast.lock
        exact ⟨a1, a2, a3, a7, a8, by rw [a4], by rw [a5], by rw [a6]⟩
      · exact h0
    · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, -⟩ := Lock.recvMark_fields msg.1 none s.fast.lock
      exact ⟨a1, a3, a4, by rw [a2], a8, by rw [a5], by rw [a6], by rw [a7]⟩
    · split
      · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, -⟩ := Lock.recvMark_fields msg.1 (some _) s.fast.lock
        exact ⟨a1, a3, a4, by rw [a2], a8, by rw [a5], by rw [a6], by rw [a7]⟩
      · exact h0
    · split
      · next b _ =>
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, a1, a2, a3, a4, a5, a6, a7, a8⟩ :=
          Fast.resolveBallot_fields msg.1 { s.fast.recvVote msg.1 none with grp := s.fast.grp.recvBallot msg.1 b }
        have hle : (s.fast.recvVote msg.1 none).lock = s.fast.lock := hV msg.1 none s.fast
        dsimp only at a1 a2 a3 a4 a5 a6 a7 a8 ⊢
        rw [hle] at a1 a2 a3 a4 a5 a6 a7 a8 ⊢
        exact ⟨a1, a2, a3, a7, a8, by rw [a4], by rw [a5], by rw [a6]⟩
      · exact h0
    · exact h0
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, a1, a2, a3, a4, a5, a6, a7, a8⟩ :=
        Fast.resolveBallot_fields msg.1 { s.fast with grp := s.fast.grp.addCommitPending msg.1 }
      exact ⟨a1, a2, a3, a7, a8, by rw [a4], by rw [a5], by rw [a6]⟩
    · exact h0
    · split
      · split <;> exact h0
      · exact h0
    · rw [(Fast.resolveEarly_fields _ _).2.2.2.2.2.2.2.2.1]; exact h0
    · obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, -⟩ := Lock.addMarkPending_fields msg.1 s.fast.lock
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, -⟩ := Lock.resolveMark_fields msg.1 (s.fast.lock.addMarkPending msg.1)
      exact ⟨a1.trans b1, a3.trans b3, a4.trans b5, by rw [a2, b2], by rw [← b4]; exact a8,
        by rw [a5]; exact b8, by rw [a6, b6], by rw [a7, b7]⟩
    · obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, -⟩ := Lock.addCandBallotPending_fields msg.1 s.fast.lock
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, a1, a2, a3, a4, a5, a6, a7, a8⟩ :=
        Fast.resolveBallot_fields msg.1 { s.fast with lock := s.fast.lock.addCandBallotPending msg.1 }
      exact ⟨a1.trans b1, a2.trans b3, a3.trans b5, by rw [← b2]; exact a7, by rw [← b4]; exact a8,
        by rw [a4, b6], by rw [a5]; exact b8, by rw [a6, b7]⟩
    · obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, -⟩ := Lock.addCandVotePending_fields msg.1 s.fast.lock
      obtain ⟨-, -, -, -, -, -, -, -, -, -, a1, a2, a3, a4, a5, a6, a7, a8⟩ :=
        Fast.resolveVote_fields msg.1 { s.fast with lock := s.fast.lock.addCandVotePending msg.1 }
      exact ⟨a1.trans b1, a2.trans b3, a3.trans b5, by rw [← b2]; exact a7, by rw [← b4]; exact a8,
        by rw [a4, b6], by rw [a5, b7], by rw [a6]; exact b8⟩
    · exact h0

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- A new candidate recorded when handling a message comes from `encodeCand`, from a resolved
ballot+commit/ballotCand pair, or from a resolved vote+voteCand pair. -/
theorem handleMsg_lock_candMsgs {msg : Message} {s : Node} {e : ℕ × ConsensusVal}
    (h : e ∈ (s.handleMsg msg).fast.lock.candMsgs) :
    e ∈ s.fast.lock.candMsgs ∨
      (∃ q, msg = (e.1, 0 :: 5 :: q) ∧ ConsensusValSerial.decode q = some e.2) ∨
      (∃ b, (e.1, b) ∈ (s.handleMsg msg).fast.grp.ballotMsgs ∧
        (e.1 ∈ (s.handleMsg msg).fast.grp.commitPending ∨
          e.1 ∈ (s.handleMsg msg).fast.lock.candBallotPending) ∧ b.2 = e.2) ∨
      (e.1, some e.2) ∈ (s.handleMsg msg).fast.voteMsgs ∧
        e.1 ∈ (s.handleMsg msg).fast.lock.candVotePending := by
  have hV : ∀ (src : ℕ) (o : Option ConsensusVal) (F : Fast),
      (F.recvVote src o).lock = F.lock := fun src o F => by
    unfold Fast.recvVote; split_ifs <;> rfl
  have hI : ∀ (src : ℕ) (v : ConsensusVal) (F : Fast),
      (F.recvInput src v).lock = F.lock := fun src v F => by
    unfold Fast.recvInput; split_ifs <;> rfl
  obtain ⟨src, p⟩ := msg
  revert h
  unfold Node.handleMsg
  split
  · intro h; exact .inl h
  · simp only [Fast.recv]
    split
    · split
      · intro h; rw [(Fast.resolveEarly_fields _ _).2.2.2.2.2.2.2.2.1, hI] at h; exact .inl h
      · intro h; exact .inl h
    · intro h; exact .inl h
    · intro h; rw [hV] at h; exact .inl h
    · split
      · next v hv =>
        intro h
        rcases Fast.resolveVote_mem.1 e h with h | ⟨w, rfl, hp, hvm⟩
        · rw [hV] at h; exact .inl h
        · right; right; right
          rw [(Fast.resolveVote_fields _ _).2.2.2.2.2.2.1,
              (Fast.resolveVote_fields _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
          exact ⟨hvm, hp⟩
      · intro h; exact .inl h
    · split
      · next v hv =>
        intro h
        rcases (Lock.recvCand_fields src v s.fast.lock).2.2.2.2.2.2.2.2.1 e h with h | rfl
        · exact .inl h
        · exact .inr (.inl ⟨_, rfl, hv⟩)
      · intro h; exact .inl h
    · intro h; rw [(Lock.recvMark_fields _ _ _).2.1] at h; exact .inl h
    · split
      · intro h; rw [(Lock.recvMark_fields _ _ _).2.1] at h; exact .inl h
      · intro h; exact .inl h
    · split
      · next b hb =>
        intro h
        rcases Fast.resolveBallot_mem.2.1 e h with h | ⟨c, rfl, hp, hbm⟩
        · dsimp only at h; rw [hV] at h; exact .inl h
        · right; right; left
          refine ⟨c, ?_, ?_, rfl⟩
          · rw [(Fast.resolveBallot_fields _ _).2.2.2.2.2.2.2.2.2.2.1]; exact hbm
          · rw [(Fast.resolveBallot_fields _ _).2.2.2.2.2.2.2.2.2.2.2.2.1,
                (Fast.resolveBallot_fields _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
            exact hp
      · intro h; exact .inl h
    · intro h; exact .inl h
    · intro h
      rcases Fast.resolveBallot_mem.2.1 e h with h | ⟨c, rfl, hp, hbm⟩
      · exact .inl h
      · right; right; left
        refine ⟨c, ?_, ?_, rfl⟩
        · rw [(Fast.resolveBallot_fields _ _).2.2.2.2.2.2.2.2.2.2.1]; exact hbm
        · rw [(Fast.resolveBallot_fields _ _).2.2.2.2.2.2.2.2.2.2.2.2.1,
              (Fast.resolveBallot_fields _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
          exact hp
    · intro h; exact .inl h
    · split
      · split <;> (intro h; exact .inl h)
      · intro h; exact .inl h
    · intro h; rw [(Fast.resolveEarly_fields _ _).2.2.2.2.2.2.2.2.1] at h; exact .inl h
    · intro h; rw [(Lock.resolveMark_fields _ _).2.1, (Lock.addMarkPending_fields _ _).2.1] at h; exact .inl h
    · intro h
      rcases Fast.resolveBallot_mem.2.1 e h with h | ⟨c, rfl, hp, hbm⟩
      · rw [(Lock.addCandBallotPending_fields _ _).2.1] at h; exact .inl h
      · right; right; left
        refine ⟨c, ?_, ?_, rfl⟩
        · rw [(Fast.resolveBallot_fields _ _).2.2.2.2.2.2.2.2.2.2.1]; exact hbm
        · rw [(Fast.resolveBallot_fields _ _).2.2.2.2.2.2.2.2.2.2.2.2.1,
              (Fast.resolveBallot_fields _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
          exact hp
    · intro h
      rcases Fast.resolveVote_mem.1 e h with h | ⟨w, rfl, hp, hvm⟩
      · rw [(Lock.addCandVotePending_fields _ _).2.1] at h; exact .inl h
      · right; right; right
        rw [(Fast.resolveVote_fields _ _).2.2.2.2.2.2.1,
            (Fast.resolveVote_fields _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        exact ⟨hvm, hp⟩
    · intro h; exact .inl h

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- A new mark recorded when handling a message comes from `[0, 6]`, `0 :: 7 :: q`, or a resolved
`markPending` reference against the sender's recorded candidate. -/
theorem handleMsg_lock_markMsgs {msg : Message} {s : Node} {e : ℕ × Option ConsensusVal}
    (h : e ∈ (s.handleMsg msg).fast.lock.markMsgs) :
    e ∈ s.fast.lock.markMsgs ∨ (msg = (e.1, [0, 6]) ∧ e.2 = none) ∨
      (∃ q v, msg = (e.1, 0 :: 7 :: q) ∧ ConsensusValSerial.decode q = some v ∧ e.2 = some v) ∨
      ∃ v, e.2 = some v ∧ e.1 ∈ (s.handleMsg msg).fast.lock.markPending ∧
        (e.1, v) ∈ (s.handleMsg msg).fast.lock.candMsgs := by
  have hV : ∀ (src : ℕ) (o : Option ConsensusVal) (F : Fast),
      (F.recvVote src o).lock = F.lock := fun src o F => by
    unfold Fast.recvVote; split_ifs <;> rfl
  have hI : ∀ (src : ℕ) (v : ConsensusVal) (F : Fast),
      (F.recvInput src v).lock = F.lock := fun src v F => by
    unfold Fast.recvInput; split_ifs <;> rfl
  obtain ⟨src, p⟩ := msg
  revert h
  unfold Node.handleMsg
  split
  · intro h; exact .inl h
  · simp only [Fast.recv]
    split
    · split
      · intro h; rw [(Fast.resolveEarly_fields _ _).2.2.2.2.2.2.2.2.1, hI] at h; exact .inl h
      · intro h; exact .inl h
    · intro h; exact .inl h
    · intro h; rw [hV] at h; exact .inl h
    · split
      · intro h
        rcases Fast.resolveVote_mem.2 e h with h | ⟨v, rfl, hp, hc⟩
        · rw [hV] at h; exact .inl h
        · right; right; right
          refine ⟨v, rfl, ?_, hc⟩
          rw [(Fast.resolveVote_fields _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hp
      · intro h; exact .inl h
    · split
      · intro h
        rcases (Lock.recvCand_fields _ _ _).2.2.2.2.2.2.2.2.2 e h with h | ⟨v, rfl, hp, hc⟩
        · exact .inl h
        · right; right; right
          refine ⟨v, rfl, ?_, hc⟩
          rw [(Lock.recvCand_fields _ _ _).2.2.2.1]; exact hp
      · intro h; exact .inl h
    · intro h
      rcases (Lock.recvMark_fields _ _ _).2.2.2.2.2.2.2.2 e h with h | rfl
      · exact .inl h
      · exact .inr (.inl ⟨rfl, rfl⟩)
    · split
      · next v hv =>
        intro h
        rcases (Lock.recvMark_fields _ _ _).2.2.2.2.2.2.2.2 e h with h | rfl
        · exact .inl h
        · exact .inr (.inr (.inl ⟨_, v, rfl, hv, rfl⟩))
      · intro h; exact .inl h
    · split
      · intro h
        rcases Fast.resolveBallot_mem.2.2 e h with h | ⟨v, rfl, hp, hc⟩
        · dsimp only at h; rw [hV] at h; exact .inl h
        · right; right; right
          refine ⟨v, rfl, ?_, hc⟩
          rw [(Fast.resolveBallot_fields _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hp
      · intro h; exact .inl h
    · intro h; exact .inl h
    · intro h
      rcases Fast.resolveBallot_mem.2.2 e h with h | ⟨v, rfl, hp, hc⟩
      · exact .inl h
      · right; right; right
        refine ⟨v, rfl, ?_, hc⟩
        rw [(Fast.resolveBallot_fields _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hp
    · intro h; exact .inl h
    · split
      · split <;> (intro h; exact .inl h)
      · intro h; exact .inl h
    · intro h; rw [(Fast.resolveEarly_fields _ _).2.2.2.2.2.2.2.2.1] at h; exact .inl h
    · intro h
      rcases (Lock.resolveMark_fields _ _).2.2.2.2.2.2.2.2 e h with h | ⟨v, rfl, hp, hc⟩
      · rw [(Lock.addMarkPending_fields _ _).2.2.2.1] at h; exact .inl h
      · right; right; right
        refine ⟨v, rfl, ?_, ?_⟩
        · rw [(Lock.resolveMark_fields _ _).2.2.2.2.1]; exact hp
        · rw [(Lock.resolveMark_fields _ _).2.1]; exact hc
    · intro h
      rcases Fast.resolveBallot_mem.2.2 e h with h | ⟨v, rfl, hp, hc⟩
      · rw [(Lock.addCandBallotPending_fields _ _).2.2.2.1] at h; exact .inl h
      · right; right; right
        refine ⟨v, rfl, ?_, hc⟩
        rw [(Fast.resolveBallot_fields _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hp
    · intro h
      rcases Fast.resolveVote_mem.2 e h with h | ⟨v, rfl, hp, hc⟩
      · rw [(Lock.addCandVotePending_fields _ _).2.2.2.1] at h; exact .inl h
      · right; right; right
        refine ⟨v, rfl, ?_, hc⟩
        rw [(Fast.resolveVote_fields _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hp
    · intro h; exact .inl h

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- New entries in the lock pending lists come only from `[0, 14]`, `[0, 15]`, and `[0, 16]`. -/
theorem handleMsg_lock_pend {msg : Message} {s : Node} :
    (∀ j ∈ (s.handleMsg msg).fast.lock.markPending,
      j ∈ s.fast.lock.markPending ∨ msg = (j, [0, 14])) ∧
    (∀ j ∈ (s.handleMsg msg).fast.lock.candBallotPending,
      j ∈ s.fast.lock.candBallotPending ∨ msg = (j, [0, 15])) ∧
    (∀ j ∈ (s.handleMsg msg).fast.lock.candVotePending,
      j ∈ s.fast.lock.candVotePending ∨ msg = (j, [0, 16])) := by
  have hV : ∀ (src : ℕ) (o : Option ConsensusVal) (F : Fast),
      (F.recvVote src o).lock = F.lock := fun src o F => by
    unfold Fast.recvVote; split_ifs <;> rfl
  have hI : ∀ (src : ℕ) (v : ConsensusVal) (F : Fast),
      (F.recvInput src v).lock = F.lock := fun src v F => by
    unfold Fast.recvInput; split_ifs <;> rfl
  obtain ⟨src, p⟩ := msg
  unfold Node.handleMsg
  split
  · exact ⟨fun _ h => .inl h, fun _ h => .inl h, fun _ h => .inl h⟩
  · simp only [Fast.recv]
    split
    · split
      · rw [(Fast.resolveEarly_fields _ _).2.2.2.2.2.2.2.2.1, hI]
        exact ⟨fun _ h => .inl h, fun _ h => .inl h, fun _ h => .inl h⟩
      · exact ⟨fun _ h => .inl h, fun _ h => .inl h, fun _ h => .inl h⟩
    · exact ⟨fun _ h => .inl h, fun _ h => .inl h, fun _ h => .inl h⟩
    · rw [hV]; exact ⟨fun _ h => .inl h, fun _ h => .inl h, fun _ h => .inl h⟩
    · split
      · rw [(Fast.resolveVote_fields _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            (Fast.resolveVote_fields _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            (Fast.resolveVote_fields _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hV]
        exact ⟨fun _ h => .inl h, fun _ h => .inl h, fun _ h => .inl h⟩
      · exact ⟨fun _ h => .inl h, fun _ h => .inl h, fun _ h => .inl h⟩
    · split
      · rw [(Lock.recvCand_fields _ _ _).2.2.2.1, (Lock.recvCand_fields _ _ _).2.2.2.2.1,
            (Lock.recvCand_fields _ _ _).2.2.2.2.2.1]
        exact ⟨fun _ h => .inl h, fun _ h => .inl h, fun _ h => .inl h⟩
      · exact ⟨fun _ h => .inl h, fun _ h => .inl h, fun _ h => .inl h⟩
    · rw [(Lock.recvMark_fields _ _ _).2.2.2.2.1, (Lock.recvMark_fields _ _ _).2.2.2.2.2.1,
          (Lock.recvMark_fields _ _ _).2.2.2.2.2.2.1]
      exact ⟨fun _ h => .inl h, fun _ h => .inl h, fun _ h => .inl h⟩
    · split
      · rw [(Lock.recvMark_fields _ _ _).2.2.2.2.1, (Lock.recvMark_fields _ _ _).2.2.2.2.2.1,
            (Lock.recvMark_fields _ _ _).2.2.2.2.2.2.1]
        exact ⟨fun _ h => .inl h, fun _ h => .inl h, fun _ h => .inl h⟩
      · exact ⟨fun _ h => .inl h, fun _ h => .inl h, fun _ h => .inl h⟩
    · split
      · rw [(Fast.resolveBallot_fields _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            (Fast.resolveBallot_fields _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            (Fast.resolveBallot_fields _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        dsimp only; rw [hV]
        exact ⟨fun _ h => .inl h, fun _ h => .inl h, fun _ h => .inl h⟩
      · exact ⟨fun _ h => .inl h, fun _ h => .inl h, fun _ h => .inl h⟩
    · exact ⟨fun _ h => .inl h, fun _ h => .inl h, fun _ h => .inl h⟩
    · rw [(Fast.resolveBallot_fields _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          (Fast.resolveBallot_fields _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          (Fast.resolveBallot_fields _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      exact ⟨fun _ h => .inl h, fun _ h => .inl h, fun _ h => .inl h⟩
    · exact ⟨fun _ h => .inl h, fun _ h => .inl h, fun _ h => .inl h⟩
    · split
      · split <;> exact ⟨fun _ h => .inl h, fun _ h => .inl h, fun _ h => .inl h⟩
      · exact ⟨fun _ h => .inl h, fun _ h => .inl h, fun _ h => .inl h⟩
    · rw [(Fast.resolveEarly_fields _ _).2.2.2.2.2.2.2.2.1]
      exact ⟨fun _ h => .inl h, fun _ h => .inl h, fun _ h => .inl h⟩
    · rw [(Lock.resolveMark_fields _ _).2.2.2.2.1, (Lock.resolveMark_fields _ _).2.2.2.2.2.1,
          (Lock.resolveMark_fields _ _).2.2.2.2.2.2.1,
          (Lock.addMarkPending_fields _ _).2.2.2.2.2.1,
          (Lock.addMarkPending_fields _ _).2.2.2.2.2.2.1]
      exact ⟨fun j hj => ((Lock.addMarkPending_fields _ _).2.2.2.2.2.2.2.2.2 j hj).imp id
          (by rintro rfl; rfl), fun _ h => .inl h, fun _ h => .inl h⟩
    · rw [(Fast.resolveBallot_fields _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          (Fast.resolveBallot_fields _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          (Fast.resolveBallot_fields _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      dsimp only
      rw [(Lock.addCandBallotPending_fields _ _).2.2.2.2.2.1,
          (Lock.addCandBallotPending_fields _ _).2.2.2.2.2.2.1]
      exact ⟨fun _ h => .inl h,
        fun j hj => ((Lock.addCandBallotPending_fields _ _).2.2.2.2.2.2.2.2.2 j hj).imp id
          (by rintro rfl; rfl), fun _ h => .inl h⟩
    · rw [(Fast.resolveVote_fields _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          (Fast.resolveVote_fields _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          (Fast.resolveVote_fields _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      dsimp only
      rw [(Lock.addCandVotePending_fields _ _).2.2.2.2.2.1,
          (Lock.addCandVotePending_fields _ _).2.2.2.2.2.2.1]
      exact ⟨fun _ h => .inl h, fun _ h => .inl h,
        fun j hj => ((Lock.addCandVotePending_fields _ _).2.2.2.2.2.2.2.2.2 j hj).imp id
          (by rintro rfl; rfl)⟩
    · exact ⟨fun _ h => .inl h, fun _ h => .inl h, fun _ h => .inl h⟩

omit [ConsensusCommittee] in
theorem _root_.Das.Lock.mem_cands {L : Lock} {p : ConsensusVal → Bool} {n : ℕ} :
    n ∈ L.cands p ↔ n ∈ participants ∧ ∃ v, (n, v) ∈ L.candMsgs ∧ p v = true := by
  simp only [Lock.cands, List.mem_filter, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨⟨a, o⟩, h1, rfl, h2⟩
    exact ⟨o, h1, h2⟩
  · rintro ⟨o, h1, h2⟩
    exact ⟨_, h1, rfl, h2⟩

omit [ConsensusCommittee] in
theorem _root_.Das.Lock.mem_marks {L : Lock} {p : Option ConsensusVal → Bool} {n : ℕ} :
    n ∈ L.marks p ↔ n ∈ participants ∧ ∃ o, (n, o) ∈ L.markMsgs ∧ p o = true := by
  simp only [Lock.marks, List.mem_filter, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨⟨a, o⟩, h1, rfl, h2⟩
    exact ⟨o, h1, h2⟩
  · rintro ⟨o, h1, h2⟩
    exact ⟨_, h1, rfl, h2⟩

/-- The participants known to have the candidate `v`. -/
abbrev _root_.Das.Lock.For [ConsensusValSerial] (L : Lock) (v : ConsensusVal) : List ℕ :=
  L.cands fun w => isVoteFor v (some w)

/-- The participants known to have marked `v`. -/
abbrev _root_.Das.Lock.Marked [ConsensusValSerial] (L : Lock) (v : ConsensusVal) : List ℕ :=
  L.marks (isVoteFor v)

/-- The participants known to have marked another value than `v`, or none. -/
abbrev _root_.Das.Lock.Against [ConsensusValSerial] (L : Lock) (v : ConsensusVal) : List ℕ :=
  L.marks fun o => !isVoteFor v o

omit [ConsensusCommittee] in
theorem _root_.Das.Lock.cands_mono {L L' : Lock} (h : L.candMsgs ⊆ L'.candMsgs)
    (p : ConsensusVal → Bool) : L.cands p ⊆ L'.cands p := fun _ hn =>
  have ⟨h1, v, h2, h3⟩ := Lock.mem_cands.1 hn
  Lock.mem_cands.2 ⟨h1, v, h h2, h3⟩

omit [ConsensusCommittee] in
theorem _root_.Das.Lock.marks_mono {L L' : Lock} (h : L.markMsgs ⊆ L'.markMsgs)
    (p : Option ConsensusVal → Bool) : L.marks p ⊆ L'.marks p := fun _ hn =>
  have ⟨h1, v, h2, h3⟩ := Lock.mem_marks.1 hn
  Lock.mem_marks.2 ⟨h1, v, h h2, h3⟩

variable [ConsensusValSerial] in
theorem _root_.Das.Lock.decided_spec {L : Lock} {v : ConsensusVal} (h : L.decided = some v) :
    IsQuorum (L.Marked v) := by
  have h1 := List.find?_some h
  rwa [isQuorumB_eq, decide_eq_true_iff] at h1

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.Lock.unanimous_spec {L : Lock} {v : ConsensusVal} (h : L.unanimous = some v) :
    ∀ n ∈ participants, (n, v) ∈ L.candMsgs := by
  intro n hn
  have h1 := List.find?_some h
  simp only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨⟨a, w⟩, h2, rfl, h3⟩ := h1 n hn
  rw [← Option.some.inj (isVoteFor_iff.1 h3)]
  exact h2

variable [ConsensusValSerial] in
/-- There is a quorum of marks against a value that is not open. -/
theorem _root_.Das.Lock.against_of_not_open {L : Lock} {w : ConsensusVal}
    (hq : isQuorumB (L.marks fun _ => true) = true) (h : w ∉ L.open) : IsQuorum (L.Against w) := by
  rw [isQuorumB_eq, decide_eq_true_iff] at hq
  by_cases hw : w ∈ L.markMsgs.filterMap Prod.snd
  · by_contra hc
    refine h (List.mem_filter.2 ⟨hw, ?_⟩)
    rw [isQuorumB_eq, decide_eq_false hc]
    rfl
  · refine is_quorum_superset hq fun n hn => ?_
    obtain ⟨h1, o, h2, -⟩ := Lock.mem_marks.1 hn
    refine Lock.mem_marks.2 ⟨h1, o, h2, ?_⟩
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro hv
    rw [isVoteFor_iff] at hv
    exact hw (List.mem_filterMap.2 ⟨_, h2, hv⟩)

variable [ConsensusValSerial] in
/-- A node locks the value it has marked, or its candidate or that of a weak quorum if there is a
quorum of marks against each other value. -/
theorem _root_.Das.Lock.choice_spec {L : Lock} {u : ConsensusVal} (h : L.choice = some u) :
    L.mark = some (some u) ∨ ((L.cand = some u ∨ IsWeakQuorum (L.For u)) ∧
      ∀ w, w ≠ u → IsQuorum (L.Against w)) := by
  unfold Lock.choice at h
  split at h
  · cases h
  · next v hv =>
    cases h
    exact .inl hv
  · split_ifs at h with hq
    split at h
    · next ho =>
      exact .inr ⟨.inl h, fun w _ => Lock.against_of_not_open hq (by rw [ho]; simp)⟩
    · next u' l ho =>
      split_ifs at h with hc
      cases h
      rw [Bool.and_eq_true, isWeakQuorumB_eq, decide_eq_true_iff, List.all_eq_true] at hc
      refine .inr ⟨.inr hc.2, fun w hw => Lock.against_of_not_open hq ?_⟩
      rw [ho]
      intro hm
      rcases List.mem_cons.1 hm with rfl | hm
      · exact hw rfl
      · exact hw (Option.some.inj (isVoteFor_iff.1 (hc.1 w hm)))

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.Lock.sendCand_fields (o : Option ConsensusVal) (mode : CandMode) (L : Lock) :
    (L.sendCand o mode).1 = { L with cand := (L.sendCand o mode).1.cand } := by
  unfold Lock.sendCand
  split <;> rfl

variable [ConsensusValSerial] in
theorem _root_.Das.Lock.sendMark_fields (tro : Bool) (L : Lock) :
    (L.sendMark tro).1 = { L with mark := (L.sendMark tro).1.mark } := by
  unfold Lock.sendMark
  split
  · rfl
  · split
    · rfl
    · split_ifs <;> rfl

variable [ConsensusValSerial] in
theorem _root_.Das.Lock.close_fields (L : Lock) : L.close = { L with value := L.close.value } := by
  unfold Lock.close
  split <;> rfl

variable [ConsensusValSerial] in
/-- The state of the lock after a send. -/
theorem _root_.Das.Lock.send_fields (o : Option ConsensusVal) (mode : CandMode) (tro : Bool) (L : Lock) :
    (L.send o mode tro).1.candMsgs = L.candMsgs ∧ (L.send o mode tro).1.markMsgs = L.markMsgs ∧
      (L.send o mode tro).1.cand = (L.sendCand o mode).1.cand ∧
      (L.send o mode tro).1.mark = ((L.sendCand o mode).1.sendMark tro).1.mark ∧
      (L.send o mode tro).1.markPending = L.markPending ∧
      (L.send o mode tro).1.candBallotPending = L.candBallotPending ∧
      (L.send o mode tro).1.candVotePending = L.candVotePending := by
  unfold Lock.send
  dsimp only
  rw [Lock.close_fields]
  dsimp only
  rw [Lock.sendMark_fields]
  dsimp only
  rw [Lock.sendCand_fields]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

variable [ConsensusValSerial] in
theorem _root_.Das.Lock.send_cand {o : Option ConsensusVal} {mode : CandMode} {tro : Bool} {L : Lock}
    {v : ConsensusVal} (h : (L.send o mode tro).1.cand = some v) :
    L.cand = some v ∨ (L.cand = none ∧ o = some v) := by
  rw [(Lock.send_fields o mode tro L).2.2.1] at h
  unfold Lock.sendCand at h
  split at h
  · next h0 => exact .inr ⟨h0, h⟩
  · exact .inl h

variable [ConsensusValSerial] in
theorem _root_.Das.Lock.send_cand_mono {o : Option ConsensusVal} {mode : CandMode} {tro : Bool} {L : Lock}
    {v : ConsensusVal} (h : L.cand = some v) : (L.send o mode tro).1.cand = some v := by
  rw [(Lock.send_fields o mode tro L).2.2.1]
  unfold Lock.sendCand
  rw [h]
  exact h

variable [ConsensusValSerial] in
theorem _root_.Das.Lock.send_mark {o : Option ConsensusVal} {mode : CandMode} {tro : Bool} {L : Lock}
    {v : ConsensusVal} (h : (L.send o mode tro).1.mark = some (some v)) :
    L.mark = some (some v) ∨ IsQuorum (L.For v) := by
  rw [(Lock.send_fields o mode tro L).2.2.2.1] at h
  rw [Lock.sendCand_fields] at h
  unfold Lock.sendMark at h
  dsimp only at h
  split at h
  · exact .inl h
  · next h0 =>
    split at h
    · next w hw =>
      cases h
      have h1 := List.find?_some hw
      rw [isQuorumB_eq, decide_eq_true_iff] at h1
      exact .inr h1
    · split_ifs at h
      · cases h
      · exact .inl h

variable [ConsensusValSerial] in
theorem _root_.Das.Lock.send_mark_mono {o : Option ConsensusVal} {mode : CandMode} {tro : Bool} {L : Lock}
    {m : Option ConsensusVal} (h : L.mark = some m) : (L.send o mode tro).1.mark = some m := by
  rw [(Lock.send_fields o mode tro L).2.2.2.1, Lock.sendCand_fields]
  unfold Lock.sendMark
  dsimp only
  rw [h]

variable [ConsensusValSerial] in
/-- A newly locked value is given by `Lock.choice`, in the state after the send. -/
theorem _root_.Das.Lock.send_value {o : Option ConsensusVal} {mode : CandMode} {tro : Bool} {L : Lock}
    {u : ConsensusVal} (h : (L.send o mode tro).1.value = some u) :
    L.value = some u ∨ (L.send o mode tro).1.choice = some u := by
  have h1 : ((L.sendCand o mode).1.sendMark tro).1.value = L.value := by
    rw [Lock.sendMark_fields, Lock.sendCand_fields]
  have h2 : ∀ L' : Lock, L'.close.choice = L'.choice := fun L' => by
    rw [Lock.close_fields]
    rfl
  refine Or.imp id (fun h => (h2 _).trans h) ?_
  change ((L.sendCand o mode).1.sendMark tro).1.close.value = some u at h
  unfold Lock.close at h
  split at h
  · rw [h1] at h
    exact .inl h
  · exact .inr h

variable [ConsensusValSerial] in
theorem _root_.Das.Lock.send_value_mono {o : Option ConsensusVal} {mode : CandMode} {tro : Bool} {L : Lock}
    {u : ConsensusVal} (h : L.value = some u) : (L.send o mode tro).1.value = some u := by
  have h1 : ((L.sendCand o mode).1.sendMark tro).1.value = some u := by
    rw [Lock.sendMark_fields, Lock.sendCand_fields]
    exact h
  unfold Lock.send Lock.close
  dsimp only
  rw [h1]
  exact h1

variable [ConsensusValSerial] in
/-- The messages of the lock. -/
theorem _root_.Das.Lock.mem_send {o : Option ConsensusVal} {mode : CandMode} {tro : Bool} {L : Lock}
    {p : ByteString} (h : p ∈ (L.send o mode tro).2) :
    (∃ v, (L.send o mode tro).1.cand = some v ∧
      ((mode = .full ∧ p = encodeCand v) ∨
       (mode = .fromBallot ∧ p = encodeCandBallot) ∨
       (mode = .fromVote ∧ p = encodeCandVote))) ∨
    (∃ m, (L.send o mode tro).1.mark = some m ∧ p = encodeMark m) ∨
    (∃ v, (L.send o mode tro).1.cand = some v ∧ (L.send o mode tro).1.mark = some (some v) ∧
      p = encodeMarkSelf) := by
  rw [(Lock.send_fields o mode tro L).2.2.1, (Lock.send_fields o mode tro L).2.2.2.1]
  rcases List.mem_append.1 h with h | h
  · left
    unfold Lock.sendCand at h ⊢
    split at h
    · cases mode with
      | skip => simp at h
      | full => exact ⟨_, rfl, .inl ⟨rfl, List.mem_singleton.1 h⟩⟩
      | fromBallot => exact ⟨_, rfl, .inr (.inl ⟨rfl, List.mem_singleton.1 h⟩)⟩
      | fromVote => exact ⟨_, rfl, .inr (.inr ⟨rfl, List.mem_singleton.1 h⟩)⟩
    · simp at h
  · right
    generalize (L.sendCand o mode).1 = L' at h ⊢
    unfold Lock.sendMark at h ⊢
    split at h
    · simp at h
    · split at h
      · next v _ =>
        dsimp only at h
        split_ifs at h with hself
        · right
          cases hc : L'.cand with
          | none => simp [hc] at hself
          | some w =>
            simp only [hc, Option.any_some] at hself
            have hvw : v = w := (Option.some.inj (isVoteFor_iff.1 hself)).symm
            subst hvw
            exact ⟨v, rfl, rfl, List.mem_singleton.1 h⟩
        · exact .inl ⟨some v, rfl, List.mem_singleton.1 h⟩
      · split_ifs at h ⊢
        · exact .inl ⟨none, rfl, List.mem_singleton.1 h⟩
        · simp at h

variable [ConsensusValSerial] in
/-- A new candidate and a new mark are sent (in compact or full form). -/
theorem _root_.Das.Lock.send_new {o : Option ConsensusVal} {mode : CandMode} {tro : Bool} {L : Lock} :
    (∀ v, (L.send o mode tro).1.cand = some v →
      L.cand = some v ∨
      (mode = .full ∧ encodeCand v ∈ (L.send o mode tro).2) ∨
      (mode = .fromBallot ∧ encodeCandBallot ∈ (L.send o mode tro).2) ∨
      (mode = .fromVote ∧ encodeCandVote ∈ (L.send o mode tro).2) ∨
      mode = .skip) ∧
    ∀ m, (L.send o mode tro).1.mark = some m →
      L.mark = some m ∨ encodeMark m ∈ (L.send o mode tro).2 ∨
      (∃ v, m = some v ∧ (L.send o mode tro).1.cand = some v ∧
        encodeMarkSelf ∈ (L.send o mode tro).2) := by
  refine ⟨fun v h => ?_, fun m h => ?_⟩
  · rw [(Lock.send_fields o mode tro L).2.2.1] at h
    unfold Lock.sendCand at h
    split at h
    · cases h
      cases mode
      · exact .inr (.inr (.inr (.inr rfl)))
      · exact .inr (.inl ⟨rfl, List.mem_append_left _ (by simp [Lock.sendCand, *])⟩)
      · exact .inr (.inr (.inl ⟨rfl, List.mem_append_left _ (by simp [Lock.sendCand, *])⟩))
      · exact .inr (.inr (.inr (.inl ⟨rfl, List.mem_append_left _ (by simp [Lock.sendCand, *])⟩)))
    · exact .inl h
  · rw [(Lock.send_fields o mode tro L).2.2.1]
    rw [(Lock.send_fields o mode tro L).2.2.2.1] at h
    have h0 : (L.sendCand o mode).1.mark = L.mark := by rw [Lock.sendCand_fields]
    rw [← h0]
    change (L.sendCand o mode).1.mark = some m ∨
      encodeMark m ∈ (L.sendCand o mode).2 ++ ((L.sendCand o mode).1.sendMark tro).2 ∨
      (∃ v, m = some v ∧ (L.sendCand o mode).1.cand = some v ∧
        encodeMarkSelf ∈ (L.sendCand o mode).2 ++ ((L.sendCand o mode).1.sendMark tro).2)
    generalize (L.sendCand o mode).1 = L' at h ⊢
    unfold Lock.sendMark at h ⊢
    split at h
    · exact .inl h
    · next hmark =>
      split at h
      · next v hfind =>
        cases h
        simp only [hmark, hfind]
        split_ifs with hself
        · right; right
          cases hc : L'.cand with
          | none => simp [hc] at hself
          | some w =>
            simp only [hc, Option.any_some] at hself
            have hvw : v = w := (Option.some.inj (isVoteFor_iff.1 hself)).symm
            subst hvw
            exact ⟨v, rfl, rfl, List.mem_append_right _ (List.mem_singleton_self _)⟩
        · exact .inr (.inl (List.mem_append_right _ (List.mem_singleton_self _)))
      · next hfind =>
        simp only [hmark, hfind]
        split_ifs at h ⊢
        · cases h
          exact .inr (.inl (List.mem_append_right _ (List.mem_singleton_self _)))
        · dsimp only at h; rw [hmark] at h; cases h

variable [ConsensusValSerial] in
theorem _root_.Das.Lock.send_cand_ne_none {o : Option ConsensusVal} {mode : CandMode} {tro : Bool}
    {L : Lock} (h : o ≠ none) : (L.send o mode tro).1.cand ≠ none := by
  rw [(Lock.send_fields o mode tro L).2.2.1]
  obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists'.1 h
  unfold Lock.sendCand
  cases hc : L.cand with
  | none => simp
  | some w => simp [hc]

variable [ConsensusValSerial] in
/-- A node with the TRO output of round `0` and the candidates of a quorum sends a mark. -/
theorem _root_.Das.Lock.send_mark_ne_none {o : Option ConsensusVal} {mode : CandMode} {L : Lock}
    (h : IsQuorum (L.cands fun _ => true)) : (L.send o mode true).1.mark ≠ none := by
  rw [(Lock.send_fields o mode true L).2.2.2.1, Lock.sendCand_fields]
  unfold Lock.sendMark
  split
  · next h0 =>
    rw [h0]
    simp
  · split
    · simp
    · rw [if_pos]
      · simp
      · rw [Bool.true_and, isQuorumB_eq, decide_eq_true_iff]
        exact h

variable [ConsensusValSerial] in
theorem _root_.Das.Lock.send_value_ne_none {o : Option ConsensusVal} {mode : CandMode} {tro : Bool}
    {L : Lock} (h : (L.send o mode tro).1.choice ≠ none) : (L.send o mode tro).1.value ≠ none := by
  have h2 : ∀ L' : Lock, L'.close.choice = L'.choice := fun L' => by
    rw [Lock.close_fields]
    rfl
  change ((L.sendCand o mode).1.sendMark tro).1.close.value ≠ none
  replace h : ((L.sendCand o mode).1.sendMark tro).1.choice ≠ none := fun h0 => h ((h2 _).trans h0)
  unfold Lock.close
  split
  · next h0 =>
    rw [h0]
    simp
  · exact h

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Handling a full candidate or mark of `src` leaves one recorded; handling compact lock references
records `src` in the corresponding pending list. -/
theorem handleMsg_lock_rec (src : ℕ) (s : Node) :
    (∀ v, ∃ w, (src, w) ∈ (s.handleMsg (src, encodeCand v)).fast.lock.candMsgs) ∧
    (∀ o, ∃ w, (src, w) ∈ (s.handleMsg (src, encodeMark o)).fast.lock.markMsgs) ∧
    src ∈ (s.handleMsg (src, encodeMarkSelf)).fast.lock.markPending ∧
    src ∈ (s.handleMsg (src, encodeCandBallot)).fast.lock.candBallotPending ∧
    src ∈ (s.handleMsg (src, encodeCandVote)).fast.lock.candVotePending := by
  have hC : ∀ v (L : Lock), ∃ w, (src, w) ∈ (L.recvCand src v).candMsgs := fun v L => by
    unfold Lock.recvCand
    rw [(Lock.resolveMark_fields _ _).2.1]
    split_ifs with h
    · rw [inNats_iff] at h
      obtain ⟨⟨a, w⟩, h1, rfl⟩ := List.mem_map.1 h
      exact ⟨w, h1⟩
    · exact ⟨v, List.mem_append_right _ (List.mem_singleton_self _)⟩
  have hM : ∀ o (L : Lock), ∃ w, (src, w) ∈ (L.recvMark src o).markMsgs := fun o L => by
    unfold Lock.recvMark
    split_ifs with h
    · rw [inNats_iff] at h
      obtain ⟨⟨a, w⟩, h1, rfl⟩ := List.mem_map.1 h
      exact ⟨w, h1⟩
    · exact ⟨o, List.mem_append_right _ (List.mem_singleton_self _)⟩
  refine ⟨fun v => ?_, fun o => ?_, ?_, ?_, ?_⟩
  · have h1 : decodeActivated (encodeCand v) = none := by
      simp [encodeCand, decodeActivated, Serialize.decodeNat]
    have h2 : (s.handleMsg (src, encodeCand v)).fast.lock = s.fast.lock.recvCand src v := by
      simp only [Node.handleMsg, h1]
      simp [encodeCand, Fast.recv, ConsensusValSerial.decode_encode]
    rw [h2]
    exact hC v _
  · have h1 : decodeActivated (encodeMark o) = none := by
      cases o <;> simp [encodeMark, decodeActivated, Serialize.decodeNat]
    have h2 : (s.handleMsg (src, encodeMark o)).fast.lock = s.fast.lock.recvMark src o := by
      simp only [Node.handleMsg, h1]
      cases o <;> simp [encodeMark, Fast.recv, ConsensusValSerial.decode_encode]
    rw [h2]
    exact hM o _
  · have h1 : decodeActivated encodeMarkSelf = none := by
      simp [encodeMarkSelf, decodeActivated, Serialize.decodeNat]
    rw [Node.handleMsg, h1]
    simp only [encodeMarkSelf, Fast.recv]
    rw [(Lock.resolveMark_fields _ _).2.2.2.2.1]
    exact (Lock.addMarkPending_fields _ _).2.2.2.2.2.2.2.2.1
  · have h1 : decodeActivated encodeCandBallot = none := by
      simp [encodeCandBallot, decodeActivated, Serialize.decodeNat]
    rw [Node.handleMsg, h1]
    simp only [encodeCandBallot, Fast.recv]
    rw [(Fast.resolveBallot_fields _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact (Lock.addCandBallotPending_fields _ _).2.2.2.2.2.2.2.2.1
  · have h1 : decodeActivated encodeCandVote = none := by
      simp [encodeCandVote, decodeActivated, Serialize.decodeNat]
    rw [Node.handleMsg, h1]
    simp only [encodeCandVote, Fast.recv]
    rw [(Fast.resolveVote_fields _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact (Lock.addCandVotePending_fields _ _).2.2.2.2.2.2.2.2.1

/-! #### The group decision -/

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.Ballot.same_iff {b c : Ballot} : Ballot.same b c = true ↔ b = c := by
  obtain ⟨b1, b2⟩ := b
  obtain ⟨c1, c2⟩ := c
  simp [Ballot.same, bytesEqual_eq, encode_inj_iff]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.isCommitTo_iff {b : Ballot} {o : Option Ballot} :
    isCommitTo b o = true ↔ o = some b := by
  cases o with
  | none => simp [isCommitTo]
  | some c => simp [isCommitTo, Ballot.same_iff]

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.decodeNats_encodeNats (l : List ℕ) (p : ByteString) :
    decodeNats l.length (encodeNats l ++ p) = some (l, p) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h : encodeNats (a :: l) ++ p = Serialize.encodeNat a ++ (encodeNats l ++ p) := by
      simp [encodeNats]
    rw [h, List.length_cons, decodeNats, Serialize.decodeNat_encodeNat]
    simp [ih]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeBallot_encodeBallot {n : ℕ} {b : Ballot} (h : b.1.length ≤ n) :
    decodeBallot n (encodeBallot b) = some b := by
  unfold decodeBallot encodeBallot
  rw [Serialize.decodeNat_encodeNat]
  simp only [Option.bind_some, if_pos h, decodeNats_encodeNats, ConsensusValSerial.decode_encode,
    Option.map_some]

omit [ConsensusCommittee] in
theorem _root_.Das.Group.mem_casters {G : Group} {p : Ballot → Bool} {n : ℕ} :
    n ∈ G.casters p ↔ n ∈ participants ∧ ∃ b, (n, b) ∈ G.ballotMsgs ∧ p b = true := by
  simp only [Group.casters, List.mem_filter, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨⟨a, o⟩, h1, rfl, h2⟩
    exact ⟨o, h1, h2⟩
  · rintro ⟨o, h1, h2⟩
    exact ⟨_, h1, rfl, h2⟩

omit [ConsensusCommittee] in
theorem _root_.Das.Group.mem_states {G : Group} {p : Option Ballot → Bool} {n : ℕ} :
    n ∈ G.states p ↔ n ∈ participants ∧ ∃ o, (n, o) ∈ G.stateMsgs ∧ p o = true := by
  simp only [Group.states, List.mem_filter, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨⟨a, o⟩, h1, rfl, h2⟩
    exact ⟨o, h1, h2⟩
  · rintro ⟨o, h1, h2⟩
    exact ⟨_, h1, rfl, h2⟩

/-- The node knows that the members of `b`, a quorum, have all committed to `b`. -/
def _root_.Das.Group.Decided (G : Group) (b : Ballot) : Prop :=
  IsQuorum b.1 ∧ ∀ j ∈ b.1, (j, some b) ∈ G.stateMsgs

/-- The members of `b` known to have another state than the commit to `b`. -/
abbrev _root_.Das.Group.Others [ConsensusValSerial] (G : Group) (b : Ballot) : List ℕ :=
  (G.states fun o => !isCommitTo b o).filter fun j => inNats j b.1

/-- The node knows that `b` is never decided: a weak quorum of members, or a quorum of nodes, has another
state than the commit to `b`. -/
def _root_.Das.Group.Dead [ConsensusValSerial] (G : Group) (b : Ballot) : Prop :=
  IsWeakQuorum (G.Others b) ∨ IsQuorum (G.states fun o => !isCommitTo b o)

omit [ConsensusCommittee] in
theorem _root_.Das.Group.states_mono {G G' : Group} (h : G.stateMsgs ⊆ G'.stateMsgs)
    (p : Option Ballot → Bool) : G.states p ⊆ G'.states p := fun _ hn =>
  have ⟨h1, v, h2, h3⟩ := Group.mem_states.1 hn
  Group.mem_states.2 ⟨h1, v, h h2, h3⟩

omit [ConsensusCommittee] in
theorem _root_.Das.Group.casters_mono {G G' : Group} (h : G.ballotMsgs ⊆ G'.ballotMsgs)
    (p : Ballot → Bool) : G.casters p ⊆ G'.casters p := fun _ hn =>
  have ⟨h1, v, h2, h3⟩ := Group.mem_casters.1 hn
  Group.mem_casters.2 ⟨h1, v, h h2, h3⟩

variable [ConsensusValSerial] in
theorem _root_.Das.Group.Dead.mono {G G' : Group} {b : Ballot} (hd : G.Dead b)
    (h : G.stateMsgs ⊆ G'.stateMsgs) : G'.Dead b :=
  hd.imp (fun hq => is_weak_quorum_superset hq fun _ hj =>
      List.mem_filter.2 ⟨Group.states_mono h _ (List.mem_filter.1 hj).1, (List.mem_filter.1 hj).2⟩)
    fun hq => is_quorum_superset hq (Group.states_mono h _)

variable [ConsensusValSerial] in
theorem _root_.Das.Group.decided_spec {G : Group} {b : Ballot} (h : G.decided = some b) :
    G.Decided b := by
  have h1 := List.find?_some h
  rw [Bool.and_eq_true, isQuorumB_eq, decide_eq_true_iff, List.all_eq_true] at h1
  refine ⟨h1.1, fun j hj => ?_⟩
  obtain ⟨-, o, h2, h3⟩ := Group.mem_states.1 ((inNats_iff _ _).1 (h1.2 j hj))
  rw [isCommitTo_iff.1 h3] at h2
  exact h2

variable [ConsensusValSerial] in
/-- A ballot of a quorum that is not open is never decided. -/
theorem _root_.Das.Group.dead_of_not_open {G : Group} {b : Ballot}
    (hq : isQuorumB (G.states fun _ => true) = true) (hb : IsQuorum b.1) (h : b ∉ G.open) :
    G.Dead b := by
  rw [isQuorumB_eq, decide_eq_true_iff] at hq
  by_cases hw : b ∈ G.stateMsgs.filterMap Prod.snd
  · left
    by_contra hc
    refine h (List.mem_filter.2 ⟨hw, ?_⟩)
    rw [Bool.and_eq_true, isQuorumB_eq, isWeakQuorumB_eq, decide_eq_false hc]
    exact ⟨decide_eq_true hb, rfl⟩
  · refine .inr (is_quorum_superset hq fun n hn => ?_)
    obtain ⟨h1, o, h2, -⟩ := Group.mem_states.1 hn
    refine Group.mem_states.2 ⟨h1, o, h2, ?_⟩
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro hv
    rw [isCommitTo_iff] at hv
    exact hw (List.mem_filterMap.2 ⟨_, h2, hv⟩)

variable [ConsensusValSerial] in
theorem _root_.Das.Group.fix_fields (free tro : Bool) (G : Group) :
    (G.fix free tro).1 = { G with state := (G.fix free tro).1.state } := by
  unfold Group.fix
  split
  · rfl
  · split
    · rfl
    · split_ifs <;> rfl

variable [ConsensusValSerial] in
/-- A node commits to its ballot, if it has made no choice, the members are a quorum and all have cast
the same. -/
theorem _root_.Das.Group.fix_commit {free tro : Bool} {G : Group} {b : Ballot}
    (h : (G.fix free tro).1.state = some (some b)) :
    G.state = some (some b) ∨ (free = true ∧ G.ballot = some b ∧ IsQuorum b.1 ∧
      ∀ j ∈ b.1, (j, b) ∈ G.ballotMsgs) := by
  unfold Group.fix at h
  split at h
  · exact .inl h
  · next h0 =>
    split at h
    · next c hc =>
      cases h
      obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 hc
      cases free with
      | false => simp at h1
      | true =>
        rw [Bool.and_eq_true, isQuorumB_eq, decide_eq_true_iff, List.all_eq_true] at h2
        refine .inr ⟨rfl, by simpa using h1, h2.1, fun j hj => ?_⟩
        obtain ⟨-, c, h3, h4⟩ := Group.mem_casters.1 ((inNats_iff _ _).1 (h2.2 j hj))
        rw [Ballot.same_iff.1 h4] at h3
        exact h3
    · split_ifs at h
      · cases h
      · exact .inl h

variable [ConsensusValSerial] in
theorem _root_.Das.Group.fix_mono {free tro : Bool} {G : Group} {o : Option Ballot}
    (h : G.state = some o) : (G.fix free tro).1.state = some o := by
  unfold Group.fix
  rw [h]
  exact h

variable [ConsensusValSerial] in
theorem _root_.Das.Group.fix_tro {free : Bool} {G : Group} : (G.fix free true).1.state ≠ none := by
  unfold Group.fix
  split
  · next h0 =>
    rw [h0]
    simp
  · split <;> simp

variable [ConsensusValSerial] in
theorem _root_.Das.Group.mem_fix {free tro : Bool} {G : Group} {p : ByteString}
    (h : p ∈ (G.fix free tro).2) : ∃ o, (G.fix free tro).1.state = some o ∧ p = encodeState o := by
  unfold Group.fix at h ⊢
  split at h
  · simp at h
  · split at h
    · exact ⟨_, rfl, List.mem_singleton.1 h⟩
    · split_ifs at h ⊢
      · exact ⟨_, rfl, List.mem_singleton.1 h⟩
      · simp at h

variable [ConsensusValSerial] in
/-- A new state is sent. -/
theorem _root_.Das.Group.fix_new {free tro : Bool} {G : Group} {o : Option Ballot}
    (h : (G.fix free tro).1.state = some o) :
    G.state = some o ∨ encodeState o ∈ (G.fix free tro).2 := by
  unfold Group.fix at h ⊢
  split at h
  · exact .inl h
  · split at h
    · cases h
      exact .inr (List.mem_singleton_self _)
    · split_ifs at h ⊢
      · cases h
        exact .inr (List.mem_singleton_self _)
      · exact .inl h

/-- The nodes of a quorum have voted for a value, or cast a ballot of which `n` is a member. -/
def _root_.Das.Fast.Clear (n : ℕ) (F : Fast) : Prop :=
  ∃ q, IsQuorum q ∧ ∀ j ∈ q, (∃ w, (j, some w) ∈ F.voteMsgs) ∨
    ∃ b, (j, b) ∈ F.grp.ballotMsgs ∧ n ∈ b.1

theorem _root_.Das.Fast.clear_spec {n : ℕ} {F : Fast} (h : F.clear n = true) :
    F.Clear n ∧ ∀ b, F.grp.state ≠ some (some b) := by
  unfold Fast.clear at h
  rw [Bool.and_eq_true, isQuorumB_eq, decide_eq_true_iff] at h
  refine ⟨⟨_, h.1, fun j hj => ?_⟩, fun b hb => ?_⟩
  · have h1 := (List.mem_filter.1 hj).2
    rw [Bool.or_eq_true, inNats_iff, inNats_iff] at h1
    rcases h1 with h1 | h1
    · obtain ⟨-, o, h2, h3⟩ := Fast.mem_voters.1 h1
      obtain ⟨w, rfl⟩ := Option.isSome_iff_exists.1 h3
      exact .inl ⟨w, h2⟩
    · obtain ⟨-, b, h2, h3⟩ := Group.mem_casters.1 h1
      exact .inr ⟨b, h2, (inNats_iff _ _).1 h3⟩
  · rw [hb] at h
    exact absurd h.2 (by simp)

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Group.recv_fields (src : ℕ) (G : Group) :
    (∀ b, (G.recvBallot src b).ballot = G.ballot ∧ (G.recvBallot src b).state = G.state ∧
      (G.recvBallot src b).stateMsgs = G.stateMsgs ∧ (G.recvBallot src b).commitPending = G.commitPending ∧
      G.ballotMsgs ⊆ (G.recvBallot src b).ballotMsgs ∧
      ∀ e ∈ (G.recvBallot src b).ballotMsgs, e ∈ G.ballotMsgs ∨ e = (src, b)) ∧
    ∀ o, (G.recvState src o).ballot = G.ballot ∧ (G.recvState src o).state = G.state ∧
      (G.recvState src o).ballotMsgs = G.ballotMsgs ∧ (G.recvState src o).commitPending = G.commitPending ∧
      G.stateMsgs ⊆ (G.recvState src o).stateMsgs ∧
      ∀ e ∈ (G.recvState src o).stateMsgs, e ∈ G.stateMsgs ∨ e = (src, o) := by
  refine ⟨fun b => ?_, fun o => ?_⟩
  · unfold Group.recvBallot
    split_ifs
    · exact ⟨rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h⟩
    · exact ⟨rfl, rfl, rfl, rfl, List.subset_append_left _ _, fun _ h =>
        (List.mem_append.1 h).imp id List.mem_singleton.1⟩
  · unfold Group.recvState
    split_ifs
    · exact ⟨rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h⟩
    · exact ⟨rfl, rfl, rfl, rfl, List.subset_append_left _ _, fun _ h =>
        (List.mem_append.1 h).imp id List.mem_singleton.1⟩

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Handling a message keeps the group's own ballot/state and grows its message and pending lists. -/
theorem handleMsg_grp_fields (msg : Message) (s : Node) :
    (s.handleMsg msg).fast.grp.ballot = s.fast.grp.ballot ∧
    (s.handleMsg msg).fast.grp.state = s.fast.grp.state ∧
    s.fast.grp.ballotMsgs ⊆ (s.handleMsg msg).fast.grp.ballotMsgs ∧
    s.fast.grp.stateMsgs ⊆ (s.handleMsg msg).fast.grp.stateMsgs ∧
    s.fast.grp.commitPending ⊆ (s.handleMsg msg).fast.grp.commitPending := by
  have hV : ∀ (src : ℕ) (o : Option ConsensusVal) (F : Fast),
      (F.recvVote src o).grp = F.grp := fun src o F => by
    unfold Fast.recvVote; split_ifs <;> rfl
  have hI : ∀ (src : ℕ) (v : ConsensusVal) (F : Fast),
      (F.recvInput src v).grp = F.grp := fun src v F => by
    unfold Fast.recvInput; split_ifs <;> rfl
  have h0 : s.fast.grp.ballot = s.fast.grp.ballot ∧ s.fast.grp.state = s.fast.grp.state ∧
      s.fast.grp.ballotMsgs ⊆ s.fast.grp.ballotMsgs ∧ s.fast.grp.stateMsgs ⊆ s.fast.grp.stateMsgs ∧
      s.fast.grp.commitPending ⊆ s.fast.grp.commitPending :=
    ⟨rfl, rfl, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
  unfold Node.handleMsg
  split
  · exact h0
  · simp only [Fast.recv]
    split
    · split
      · rw [(Fast.resolveEarly_fields _ _).2.2.2.2.2.2.2.1, hI]; exact h0
      · exact h0
    · exact h0
    · rw [hV]; exact h0
    · split
      · rw [(Fast.resolveVote_fields _ _).2.2.2.2.2.2.2.1, hV]; exact h0
      · exact h0
    · split <;> exact h0
    · exact h0
    · split <;> exact h0
    · split
      · next b _ =>
        obtain ⟨b1, b2, b3, b4, b5, -⟩ := (Group.recv_fields msg.1 s.fast.grp).1 b
        obtain ⟨-, -, -, -, -, -, -, -, -, a1, a2, a3, a4, a5, -⟩ :=
          Fast.resolveBallot_fields msg.1 { s.fast.recvVote msg.1 none with grp := s.fast.grp.recvBallot msg.1 b }
        exact ⟨a1.trans b1, a3.trans b2, by rw [a2]; exact b5, by rw [← b3]; exact a5, by rw [a4, b4]⟩
      · exact h0
    · obtain ⟨b1, b2, b3, b4, b5, -⟩ := (Group.recv_fields msg.1 s.fast.grp).2 none
      exact ⟨b1, b2, by rw [b3], b5, by rw [b4]⟩
    · obtain ⟨b1, b2, b3, b4, b5, -⟩ := Group.addCommitPending_fields msg.1 s.fast.grp
      obtain ⟨-, -, -, -, -, -, -, -, -, a1, a2, a3, a4, a5, -⟩ :=
        Fast.resolveBallot_fields msg.1 { s.fast with grp := s.fast.grp.addCommitPending msg.1 }
      exact ⟨a1.trans b1, a3.trans b3, by rw [a2, b2], by rw [← b4]; exact a5, by rw [a4]; exact b5⟩
    · exact h0
    · split
      · split <;> exact h0
      · exact h0
    · rw [(Fast.resolveEarly_fields _ _).2.2.2.2.2.2.2.1]; exact h0
    · exact h0
    · obtain ⟨-, -, -, -, -, -, -, -, -, a1, a2, a3, a4, a5, -⟩ :=
        Fast.resolveBallot_fields msg.1 { s.fast with lock := s.fast.lock.addCandBallotPending msg.1 }
      exact ⟨a1, a3, by rw [a2], a5, by rw [a4]⟩
    · rw [(Fast.resolveVote_fields _ _).2.2.2.2.2.2.2.1]; exact h0
    · exact h0

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem handleMsg_grp_mem {msg : Message} {s : Node} :
    (∀ e ∈ (s.handleMsg msg).fast.grp.ballotMsgs, e ∈ s.fast.grp.ballotMsgs ∨
      ∃ q, msg = (e.1, 0 :: 8 :: q) ∧ decodeBallot participants.length q = some e.2) ∧
    (∀ e ∈ (s.handleMsg msg).fast.grp.stateMsgs, e ∈ s.fast.grp.stateMsgs ∨
      (msg = (e.1, [0, 9]) ∧ e.2 = none) ∨
      ∃ b, e.2 = some b ∧ e.1 ∈ (s.handleMsg msg).fast.grp.commitPending ∧
        (e.1, b) ∈ (s.handleMsg msg).fast.grp.ballotMsgs) ∧
    (∀ j ∈ (s.handleMsg msg).fast.grp.commitPending,
      j ∈ s.fast.grp.commitPending ∨ msg = (j, [0, 10])) := by
  have hV : ∀ (src : ℕ) (o : Option ConsensusVal) (F : Fast),
      (F.recvVote src o).grp = F.grp := fun src o F => by
    unfold Fast.recvVote; split_ifs <;> rfl
  have hI : ∀ (src : ℕ) (v : ConsensusVal) (F : Fast),
      (F.recvInput src v).grp = F.grp := fun src v F => by
    unfold Fast.recvInput; split_ifs <;> rfl
  have h0 : (∀ e ∈ s.fast.grp.ballotMsgs, e ∈ s.fast.grp.ballotMsgs ∨
        ∃ q, msg = (e.1, 0 :: 8 :: q) ∧ decodeBallot participants.length q = some e.2) ∧
      (∀ e ∈ s.fast.grp.stateMsgs, e ∈ s.fast.grp.stateMsgs ∨
        (msg = (e.1, [0, 9]) ∧ e.2 = none) ∨
        ∃ b, e.2 = some b ∧ e.1 ∈ s.fast.grp.commitPending ∧ (e.1, b) ∈ s.fast.grp.ballotMsgs) ∧
      (∀ j ∈ s.fast.grp.commitPending, j ∈ s.fast.grp.commitPending ∨ msg = (j, [0, 10])) :=
    ⟨fun _ h => .inl h, fun _ h => .inl h, fun _ h => .inl h⟩
  obtain ⟨src, p⟩ := msg
  unfold Node.handleMsg
  split
  · exact h0
  · simp only [Fast.recv]
    split
    · split
      · rw [(Fast.resolveEarly_fields _ _).2.2.2.2.2.2.2.1, hI]; exact h0
      · exact h0
    · exact h0
    · rw [hV]; exact h0
    · split
      · rw [(Fast.resolveVote_fields _ _).2.2.2.2.2.2.2.1, hV]; exact h0
      · exact h0
    · split <;> exact h0
    · exact h0
    · split <;> exact h0
    · split
      · next b hb =>
        refine ⟨fun e he => ?_, fun e he => ?_, fun j hj => ?_⟩
        · rw [(Fast.resolveBallot_fields _ _).2.2.2.2.2.2.2.2.2.2.1] at he
          rcases (Group.recv_fields src s.fast.grp).1 b |>.2.2.2.2.2 e he with he | rfl
          · exact .inl he
          · exact .inr ⟨_, rfl, hb⟩
        · rcases Fast.resolveBallot_mem.1 e he with he | ⟨c, rfl, hp, hbm⟩
          · rw [(Group.recv_fields src s.fast.grp).1 b |>.2.2.1] at he; exact .inl he
          · right; right
            rw [(Fast.resolveBallot_fields _ _).2.2.2.2.2.2.2.2.2.2.1,
                (Fast.resolveBallot_fields _ _).2.2.2.2.2.2.2.2.2.2.2.2.1]
            exact ⟨c, rfl, hp, hbm⟩
        · rw [(Fast.resolveBallot_fields _ _).2.2.2.2.2.2.2.2.2.2.2.2.1] at hj
          rw [(Group.recv_fields src s.fast.grp).1 b |>.2.2.2.1] at hj
          exact .inl hj
      · exact h0
    · refine ⟨fun e he => .inl ((Group.recv_fields src s.fast.grp).2 none |>.2.2.1 ▸ he),
        fun e he => ((Group.recv_fields src s.fast.grp).2 none |>.2.2.2.2.2 e he).imp id
          (by rintro rfl; exact .inl ⟨rfl, rfl⟩),
        fun j hj => .inl ((Group.recv_fields src s.fast.grp).2 none |>.2.2.2.1 ▸ hj)⟩
    · refine ⟨fun e he => ?_, fun e he => ?_, fun j hj => ?_⟩
      · rw [(Fast.resolveBallot_fields _ _).2.2.2.2.2.2.2.2.2.2.1] at he
        exact .inl ((Group.addCommitPending_fields src s.fast.grp).2.1 ▸ he)
      · rcases Fast.resolveBallot_mem.1 e he with he | ⟨c, rfl, hp, hbm⟩
        · exact .inl ((Group.addCommitPending_fields src s.fast.grp).2.2.2.1 ▸ he)
        · right; right
          rw [(Fast.resolveBallot_fields _ _).2.2.2.2.2.2.2.2.2.2.1,
              (Fast.resolveBallot_fields _ _).2.2.2.2.2.2.2.2.2.2.2.2.1]
          exact ⟨c, rfl, hp, hbm⟩
      · rw [(Fast.resolveBallot_fields _ _).2.2.2.2.2.2.2.2.2.2.2.2.1] at hj
        exact ((Group.addCommitPending_fields src s.fast.grp).2.2.2.2.2.2 j hj).imp id
          (by rintro rfl; rfl)
    · exact h0
    · split
      · split <;> exact h0
      · exact h0
    · rw [(Fast.resolveEarly_fields _ _).2.2.2.2.2.2.2.1]; exact h0
    · exact h0
    · refine ⟨fun e he => ?_, fun e he => ?_, fun j hj => ?_⟩
      · rw [(Fast.resolveBallot_fields _ _).2.2.2.2.2.2.2.2.2.2.1] at he; exact .inl he
      · rcases Fast.resolveBallot_mem.1 e he with he | ⟨c, rfl, hp, hbm⟩
        · exact .inl he
        · right; right
          rw [(Fast.resolveBallot_fields _ _).2.2.2.2.2.2.2.2.2.2.1,
              (Fast.resolveBallot_fields _ _).2.2.2.2.2.2.2.2.2.2.2.2.1]
          exact ⟨c, rfl, hp, hbm⟩
      · rw [(Fast.resolveBallot_fields _ _).2.2.2.2.2.2.2.2.2.2.2.2.1] at hj; exact .inl hj
    · rw [(Fast.resolveVote_fields _ _).2.2.2.2.2.2.2.1]; exact h0
    · exact h0

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem handleMsg_early_fields (msg : Message) (s : Node) :
    (s.handleMsg msg).fast.early.own = s.fast.early.own ∧
    s.fast.early.msgs ⊆ (s.handleMsg msg).fast.early.msgs ∧
    s.fast.early.selfPending ⊆ (s.handleMsg msg).fast.early.selfPending := by
  have hV : ∀ (src : ℕ) (o : Option ConsensusVal) (F : Fast),
      (F.recvVote src o).early = F.early := fun src o F => by
    unfold Fast.recvVote; split_ifs <;> rfl
  have hI : ∀ (src : ℕ) (v : ConsensusVal) (F : Fast),
      (F.recvInput src v).early = F.early := fun src v F => by
    unfold Fast.recvInput; split_ifs <;> rfl
  have h0 : s.fast.early.own = s.fast.early.own ∧ s.fast.early.msgs ⊆ s.fast.early.msgs ∧
      s.fast.early.selfPending ⊆ s.fast.early.selfPending :=
    ⟨rfl, List.Subset.refl _, List.Subset.refl _⟩
  unfold Node.handleMsg
  split
  · exact h0
  · simp only [Fast.recv]
    split
    · split
      · obtain ⟨-, -, -, -, -, -, -, -, -, -, a1, a2, a3, -⟩ :=
          Fast.resolveEarly_fields msg.1 (s.fast.recvInput msg.1 _)
        rw [hI] at a1 a2 a3
        exact ⟨a1, a3, by rw [a2]⟩
      · exact h0
    · exact h0
    · rw [hV]; exact h0
    · split
      · rw [(Fast.resolveVote_fields _ _).2.2.2.2.2.2.2.2.1, hV]; exact h0
      · exact h0
    · split <;> exact h0
    · exact h0
    · split <;> exact h0
    · split
      · rw [(Fast.resolveBallot_fields _ _).2.2.2.2.2.2.2.1]; dsimp only; rw [hV]; exact h0
      · exact h0
    · exact h0
    · rw [(Fast.resolveBallot_fields _ _).2.2.2.2.2.2.2.1]; exact h0
    · exact ⟨Early.recv_own _ _ _, Early.recv_subset _ _ _, by unfold Early.recv; split_ifs <;> exact List.Subset.refl _⟩
    · split
      · split
        · exact ⟨Early.recv_own _ _ _, Early.recv_subset _ _ _, by unfold Early.recv; split_ifs <;> exact List.Subset.refl _⟩
        · exact h0
      · exact h0
    · obtain ⟨b1, b2, b3, -⟩ := Early.addSelfPending_fields msg.1 s.fast.early
      obtain ⟨-, -, -, -, -, -, -, -, -, -, a1, a2, a3, -⟩ :=
        Fast.resolveEarly_fields msg.1
          { s.fast.recvSupport msg.1 (decodeSupportIds participants.length _) with
            early := s.fast.early.addSelfPending msg.1 }
      exact ⟨a1.trans b1, by rw [← b2]; exact a3, by rw [a2]; exact b3⟩
    · exact h0
    · rw [(Fast.resolveBallot_fields _ _).2.2.2.2.2.2.2.1]; exact h0
    · rw [(Fast.resolveVote_fields _ _).2.2.2.2.2.2.2.2.1]; exact h0
    · exact h0

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem handleMsg_early_mem {msg : Message} {s : Node} :
    (∀ e ∈ (s.handleMsg msg).fast.early.msgs, e ∈ s.fast.early.msgs ∨
      (∃ q, msg = (e.1, 0 :: 12 :: q) ∧ e.2 = none) ∨
      (∃ q len rest v, msg = (e.1, 0 :: 11 :: q) ∧ Serialize.decodeNat q = some (len, rest) ∧
        ConsensusValSerial.decode (rest.take len) = some v ∧ e.2 = some v) ∨
      ∃ v, e.2 = some v ∧ e.1 ∈ (s.handleMsg msg).fast.early.selfPending ∧
        (e.1, v) ∈ (s.handleMsg msg).fast.inMsgs) ∧
    (∀ j ∈ (s.handleMsg msg).fast.early.selfPending,
      j ∈ s.fast.early.selfPending ∨ ∃ q, msg = (j, 0 :: 13 :: q)) := by
  have hV : ∀ (src : ℕ) (o : Option ConsensusVal) (F : Fast),
      (F.recvVote src o).early = F.early := fun src o F => by
    unfold Fast.recvVote; split_ifs <;> rfl
  have hI : ∀ (src : ℕ) (v : ConsensusVal) (F : Fast),
      (F.recvInput src v).early = F.early := fun src v F => by
    unfold Fast.recvInput; split_ifs <;> rfl
  obtain ⟨src, p⟩ := msg
  unfold Node.handleMsg
  split
  · exact ⟨fun _ h => .inl h, fun _ h => .inl h⟩
  · simp only [Fast.recv]
    split
    · split
      · next v _ =>
        refine ⟨fun e he => ?_, fun j hj => ?_⟩
        · rcases (Fast.resolveEarly_fields src (s.fast.recvInput src v)).2.2.2.2.2.2.2.2.2.2.2.2.2 e he with
              he | ⟨w, rfl, hp, hin⟩
          · rw [hI] at he; exact .inl he
          · right; right; right
            rw [(Fast.resolveEarly_fields src _).1,
                (Fast.resolveEarly_fields src _).2.2.2.2.2.2.2.2.2.2.2.1]
            exact ⟨w, rfl, hp, hin⟩
        · rw [(Fast.resolveEarly_fields src _).2.2.2.2.2.2.2.2.2.2.2.1, hI] at hj; exact .inl hj
      · exact ⟨fun _ h => .inl h, fun _ h => .inl h⟩
    · exact ⟨fun _ h => .inl h, fun _ h => .inl h⟩
    · rw [hV]; exact ⟨fun _ h => .inl h, fun _ h => .inl h⟩
    · split
      · rw [(Fast.resolveVote_fields _ _).2.2.2.2.2.2.2.2.1, hV]
        exact ⟨fun _ h => .inl h, fun _ h => .inl h⟩
      · exact ⟨fun _ h => .inl h, fun _ h => .inl h⟩
    · split <;> exact ⟨fun _ h => .inl h, fun _ h => .inl h⟩
    · exact ⟨fun _ h => .inl h, fun _ h => .inl h⟩
    · split <;> exact ⟨fun _ h => .inl h, fun _ h => .inl h⟩
    · split
      · rw [(Fast.resolveBallot_fields _ _).2.2.2.2.2.2.2.1]; dsimp only; rw [hV]
        exact ⟨fun _ h => .inl h, fun _ h => .inl h⟩
      · exact ⟨fun _ h => .inl h, fun _ h => .inl h⟩
    · exact ⟨fun _ h => .inl h, fun _ h => .inl h⟩
    · rw [(Fast.resolveBallot_fields _ _).2.2.2.2.2.2.2.1]
      exact ⟨fun _ h => .inl h, fun _ h => .inl h⟩
    · refine ⟨fun e he => (Early.mem_recv he).imp id (by rintro rfl; exact .inl ⟨_, rfl, rfl⟩),
        fun j hj => by unfold Early.recv at hj; split_ifs at hj <;> exact .inl hj⟩
    · split
      · next len rest hn =>
        split
        · next v hv =>
          refine ⟨fun e he => (Early.mem_recv he).imp id
              (by rintro rfl; exact .inr (.inl ⟨_, len, rest, v, rfl, hn, hv, rfl⟩)),
            fun j hj => by unfold Early.recv at hj; split_ifs at hj <;> exact .inl hj⟩
        · exact ⟨fun _ h => .inl h, fun _ h => .inl h⟩
      · exact ⟨fun _ h => .inl h, fun _ h => .inl h⟩
    · refine ⟨fun e he => ?_, fun j hj => ?_⟩
      · rcases (Fast.resolveEarly_fields src _).2.2.2.2.2.2.2.2.2.2.2.2.2 e he with
            he | ⟨w, rfl, hp, hin⟩
        · exact .inl ((Early.addSelfPending_fields src s.fast.early).2.1 ▸ he)
        · right; right; right
          rw [(Fast.resolveEarly_fields src _).1,
              (Fast.resolveEarly_fields src _).2.2.2.2.2.2.2.2.2.2.2.1]
          exact ⟨w, rfl, hp, hin⟩
      · rw [(Fast.resolveEarly_fields src _).2.2.2.2.2.2.2.2.2.2.2.1] at hj
        exact ((Early.addSelfPending_fields src s.fast.early).2.2.2.2 j hj).imp id
          (by rintro rfl; exact ⟨_, rfl⟩)
    · exact ⟨fun _ h => .inl h, fun _ h => .inl h⟩
    · rw [(Fast.resolveBallot_fields _ _).2.2.2.2.2.2.2.1]
      exact ⟨fun _ h => .inl h, fun _ h => .inl h⟩
    · rw [(Fast.resolveVote_fields _ _).2.2.2.2.2.2.2.2.1]
      exact ⟨fun _ h => .inl h, fun _ h => .inl h⟩
    · exact ⟨fun _ h => .inl h, fun _ h => .inl h⟩

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Handling a ballot or a blank state of `src` leaves one recorded; handling a compact commit
state `[0, 10]` records `src` in `commitPending`. -/
theorem handleMsg_grp_rec (src : ℕ) (s : Node) :
    (∀ b : Ballot, b.1.length ≤ participants.length →
      ∃ c, (src, c) ∈ (s.handleMsg (src, encodeCast b)).fast.grp.ballotMsgs) ∧
    (∃ c, (src, c) ∈ (s.handleMsg (src, encodeState none)).fast.grp.stateMsgs) ∧
    ∀ b : Ballot, src ∈ (s.handleMsg (src, encodeState (some b))).fast.grp.commitPending := by
  have hC : ∀ b (G : Group), ∃ w, (src, w) ∈ (G.recvBallot src b).ballotMsgs := fun v L => by
    unfold Group.recvBallot
    split_ifs with h
    · rw [inNats_iff] at h
      obtain ⟨⟨a, w⟩, h1, rfl⟩ := List.mem_map.1 h
      exact ⟨w, h1⟩
    · exact ⟨v, List.mem_append_right _ (List.mem_singleton_self _)⟩
  have hM : ∀ o (G : Group), ∃ w, (src, w) ∈ (G.recvState src o).stateMsgs := fun o L => by
    unfold Group.recvState
    split_ifs with h
    · rw [inNats_iff] at h
      obtain ⟨⟨a, w⟩, h1, rfl⟩ := List.mem_map.1 h
      exact ⟨w, h1⟩
    · exact ⟨o, List.mem_append_right _ (List.mem_singleton_self _)⟩
  refine ⟨fun b hb => ?_, ?_, fun b => ?_⟩
  · have h1 : decodeActivated (encodeCast b) = none := by
      simp [encodeCast, decodeActivated, Serialize.decodeNat]
    rw [Node.handleMsg, h1]
    simp only [encodeCast, Fast.recv, decodeBallot_encodeBallot hb]
    rw [(Fast.resolveBallot_fields _ _).2.2.2.2.2.2.2.2.2.2.1]
    exact hC b _
  · have h1 : decodeActivated (encodeState none) = none := by
      simp [encodeState, decodeActivated, Serialize.decodeNat]
    rw [Node.handleMsg, h1]
    simp only [encodeState, Fast.recv]
    exact hM none _
  · have h1 : decodeActivated (encodeState (some b)) = none := by
      simp [encodeState, decodeActivated, Serialize.decodeNat]
    rw [Node.handleMsg, h1]
    simp only [encodeState, Fast.recv]
    rw [(Fast.resolveBallot_fields _ _).2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact (Group.addCommitPending_fields _ _).2.2.2.2.2.1

omit [ConsensusParticipant] [ConsensusCommittee] in
/-- Local consistency of resolved pending compact references in `Fast`. -/
structure _root_.Das.Fast.Resolved (F : Fast) : Prop where
  commitState : ∀ src b, (src, b) ∈ F.grp.ballotMsgs → src ∈ F.grp.commitPending →
    ∃ o, (src, o) ∈ F.grp.stateMsgs
  commitCand : ∀ src b, (src, b) ∈ F.grp.ballotMsgs → src ∈ F.grp.commitPending →
    ∃ w, (src, w) ∈ F.lock.candMsgs
  ballotCand : ∀ src b, (src, b) ∈ F.grp.ballotMsgs → src ∈ F.lock.candBallotPending →
    ∃ w, (src, w) ∈ F.lock.candMsgs
  voteCand : ∀ src v, (src, some v) ∈ F.voteMsgs → src ∈ F.lock.candVotePending →
    ∃ w, (src, w) ∈ F.lock.candMsgs
  markSelf : ∀ src w, (src, w) ∈ F.lock.candMsgs → src ∈ F.lock.markPending →
    ∃ m, (src, m) ∈ F.lock.markMsgs

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem exists_find?_of_mem {α : Type _} {l : List (ℕ × α)} {src : ℕ} {a : α}
    (h : (src, a) ∈ l) : ∃ b, (l.find? fun m => decide (m.1 = src)) = some (src, b) := by
  cases hf : l.find? fun m => decide (m.1 = src) with
  | none =>
    have := List.find?_eq_none.1 hf (src, a) h
    simp at this
  | some m =>
    have hm := List.find?_some hf
    simp only [decide_eq_true_eq] at hm
    obtain ⟨k, b⟩ := m
    dsimp only at hm
    subst hm
    exact ⟨b, rfl⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem recvState_exists (src : ℕ) (o : Option Ballot) (G : Group) :
    ∃ c, (src, c) ∈ (G.recvState src o).stateMsgs := by
  unfold Group.recvState
  split_ifs with h
  · obtain ⟨⟨a, w⟩, h1, rfl⟩ := List.mem_map.1 ((inNats_iff _ _).1 h)
    exact ⟨w, h1⟩
  · exact ⟨o, List.mem_append_right _ (List.mem_singleton_self _)⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem recvCand_exists (src : ℕ) (v : ConsensusVal) (L : Lock) :
    ∃ w, (src, w) ∈ (L.recvCand src v).candMsgs := by
  unfold Lock.recvCand
  rw [(Lock.resolveMark_fields _ _).2.1]
  split_ifs with h
  · obtain ⟨⟨a, w⟩, h1, rfl⟩ := List.mem_map.1 ((inNats_iff _ _).1 h)
    exact ⟨w, h1⟩
  · exact ⟨v, List.mem_append_right _ (List.mem_singleton_self _)⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem recvMark_exists (src : ℕ) (o : Option ConsensusVal) (L : Lock) :
    ∃ m, (src, m) ∈ (L.recvMark src o).markMsgs := by
  unfold Lock.recvMark
  split_ifs with h
  · obtain ⟨⟨a, w⟩, h1, rfl⟩ := List.mem_map.1 ((inNats_iff _ _).1 h)
    exact ⟨w, h1⟩
  · exact ⟨o, List.mem_append_right _ (List.mem_singleton_self _)⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.resolveBallot_resolved {src : ℕ} {F : Fast}
    (hm : ∀ j w, (j, w) ∈ F.lock.candMsgs → j ∈ F.lock.markPending →
      ∃ m, (j, m) ∈ F.lock.markMsgs)
    (hc : ∀ j b, j ≠ src → (j, b) ∈ F.grp.ballotMsgs → j ∈ F.grp.commitPending →
      (∃ o, (j, o) ∈ F.grp.stateMsgs) ∧ (∃ w, (j, w) ∈ F.lock.candMsgs))
    (hb : ∀ j b, j ≠ src → (j, b) ∈ F.grp.ballotMsgs → j ∈ F.lock.candBallotPending →
      ∃ w, (j, w) ∈ F.lock.candMsgs)
    (hv : ∀ j v, (j, some v) ∈ F.voteMsgs → j ∈ F.lock.candVotePending →
      ∃ w, (j, w) ∈ F.lock.candMsgs) :
    (F.resolveBallot src).Resolved := by
  obtain ⟨-, -, -, -, -, -, fvm, -, -, -, fbm, -, fcp, hsm, -, -, -, fmp, fbp, fvp, hcm, hmm⟩ :=
    Fast.resolveBallot_fields src F
  refine ⟨fun j b hjb hjp => ?_, fun j b hjb hjp => ?_, fun j b hjb hjp => ?_,
    fun j v hjv hjp => (hv j v (fvm ▸ hjv) (fvp ▸ hjp)).imp fun _ hx => hcm hx,
    fun j w hjw hjp => ?_⟩
  · rw [fbm] at hjb; rw [fcp] at hjp
    by_cases hjs : j = src
    · subst hjs
      obtain ⟨b', hfind⟩ := exists_find?_of_mem hjb
      unfold Fast.resolveBallot
      rw [hfind]; dsimp only
      rw [if_pos ((inNats_iff _ _).2 hjp)]
      exact recvState_exists j (some b') F.grp
    · exact ((hc j b hjs hjb hjp).1).imp fun _ hx => hsm hx
  · rw [fbm] at hjb; rw [fcp] at hjp
    by_cases hjs : j = src
    · subst hjs
      obtain ⟨b', hfind⟩ := exists_find?_of_mem hjb
      unfold Fast.resolveBallot
      rw [hfind]; dsimp only
      have hor : (inNats j F.grp.commitPending || inNats j F.lock.candBallotPending) = true := by
        rw [Bool.or_eq_true]; exact .inl ((inNats_iff _ _).2 hjp)
      rw [if_pos hor]
      exact recvCand_exists j b'.2 F.lock
    · exact ((hc j b hjs hjb hjp).2).imp fun _ hx => hcm hx
  · rw [fbm] at hjb; rw [fbp] at hjp
    by_cases hjs : j = src
    · subst hjs
      obtain ⟨b', hfind⟩ := exists_find?_of_mem hjb
      unfold Fast.resolveBallot
      rw [hfind]; dsimp only
      have hor : (inNats j F.grp.commitPending || inNats j F.lock.candBallotPending) = true := by
        rw [Bool.or_eq_true]; exact .inr ((inNats_iff _ _).2 hjp)
      rw [if_pos hor]
      exact recvCand_exists j b'.2 F.lock
    · exact (hb j b hjs hjb hjp).imp fun _ hx => hcm hx
  · rw [fmp] at hjp
    rcases Fast.resolveBallot_mem.2.1 (j, w) hjw with hw0 | ⟨b', he, hp', hbm'⟩
    · exact (hm j w hw0 hjp).imp fun _ hx => hmm hx
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      obtain ⟨b0, hfind⟩ := exists_find?_of_mem hbm'
      unfold Fast.resolveBallot
      rw [hfind]; dsimp only
      have hor : (inNats j F.grp.commitPending || inNats j F.lock.candBallotPending) = true := by
        rw [Bool.or_eq_true, inNats_iff, inNats_iff]; exact hp'
      rw [if_pos hor]
      unfold Lock.recvCand Lock.resolveMark
      have hne : ∃ w', (j, w') ∈ (if inNats j (F.lock.candMsgs.map Prod.fst) then F.lock
          else { F.lock with candMsgs := F.lock.candMsgs ++ [(j, b0.2)] }).candMsgs := by
        split_ifs with h0
        · obtain ⟨⟨a, w'⟩, h1, rfl⟩ := List.mem_map.1 ((inNats_iff _ _).1 h0)
          exact ⟨w', h1⟩
        · exact ⟨b0.2, List.mem_append_right _ (List.mem_singleton_self _)⟩
      obtain ⟨w', hw'⟩ := hne
      obtain ⟨w'', hfind2⟩ := exists_find?_of_mem hw'
      have hmp2 : inNats j (if inNats j (F.lock.candMsgs.map Prod.fst) then F.lock
          else { F.lock with candMsgs := F.lock.candMsgs ++ [(j, b0.2)] }).markPending = true := by
        split_ifs <;> exact (inNats_iff _ _).2 hjp
      rw [if_pos hmp2, hfind2]
      exact recvMark_exists j (some w'') _

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.resolveVote_resolved {src : ℕ} {F : Fast}
    (hcs : ∀ j b, (j, b) ∈ F.grp.ballotMsgs → j ∈ F.grp.commitPending →
      ∃ o, (j, o) ∈ F.grp.stateMsgs)
    (hcc : ∀ j b, (j, b) ∈ F.grp.ballotMsgs → j ∈ F.grp.commitPending →
      ∃ w, (j, w) ∈ F.lock.candMsgs)
    (hbc : ∀ j b, (j, b) ∈ F.grp.ballotMsgs → j ∈ F.lock.candBallotPending →
      ∃ w, (j, w) ∈ F.lock.candMsgs)
    (hv : ∀ j v, j ≠ src → (j, some v) ∈ F.voteMsgs → j ∈ F.lock.candVotePending →
      ∃ w, (j, w) ∈ F.lock.candMsgs)
    (hm : ∀ j w, (j, w) ∈ F.lock.candMsgs → j ∈ F.lock.markPending →
      ∃ m, (j, m) ∈ F.lock.markMsgs)
    (hnodup : ∀ v, (src, some v) ∈ F.voteMsgs →
      ∃ v', (F.voteMsgs.find? fun m => decide (m.1 = src)) = some (src, some v')) :
    (F.resolveVote src).Resolved := by
  obtain ⟨-, -, -, -, -, -, fvm, fgrp, -, -, -, -, -, fmp, fbp, fvp, hcm, hmm⟩ :=
    Fast.resolveVote_fields src F
  refine ⟨fun j b hjb hjp => by rw [fgrp] at hjb hjp ⊢; exact hcs j b hjb hjp,
    fun j b hjb hjp => by rw [fgrp] at hjb hjp; exact (hcc j b hjb hjp).imp fun _ hx => hcm hx,
    fun j b hjb hjp => by rw [fgrp] at hjb; rw [fbp] at hjp; exact (hbc j b hjb hjp).imp fun _ hx => hcm hx,
    fun j v hjv hjp => ?_, fun j w hjw hjp => ?_⟩
  · rw [fvm] at hjv; rw [fvp] at hjp
    by_cases hjs : j = src
    · subst hjs
      obtain ⟨v', hfind⟩ := hnodup v hjv
      unfold Fast.resolveVote
      rw [if_pos ((inNats_iff _ _).2 hjp), hfind]
      exact recvCand_exists j v' F.lock
    · exact (hv j v hjs hjv hjp).imp fun _ hx => hcm hx
  · rw [fmp] at hjp
    rcases Fast.resolveVote_mem.1 (j, w) hjw with hw0 | ⟨v, he, hp', hvm'⟩
    · exact (hm j w hw0 hjp).imp fun _ hx => hmm hx
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      obtain ⟨v', hfind⟩ := hnodup w hvm'
      unfold Fast.resolveVote
      rw [if_pos ((inNats_iff _ _).2 hp'), hfind]
      unfold Lock.recvCand Lock.resolveMark
      dsimp only
      have hne : ∃ w', (j, w') ∈ (if inNats j (F.lock.candMsgs.map Prod.fst) then F.lock
          else { F.lock with candMsgs := F.lock.candMsgs ++ [(j, v')] }).candMsgs := by
        split_ifs with h0
        · obtain ⟨⟨a, w'⟩, h1, rfl⟩ := List.mem_map.1 ((inNats_iff _ _).1 h0)
          exact ⟨w', h1⟩
        · exact ⟨v', List.mem_append_right _ (List.mem_singleton_self _)⟩
      obtain ⟨w', hw'⟩ := hne
      obtain ⟨w'', hfind2⟩ := exists_find?_of_mem hw'
      have hmp2 : inNats j (if inNats j (F.lock.candMsgs.map Prod.fst) then F.lock
          else { F.lock with candMsgs := F.lock.candMsgs ++ [(j, v')] }).markPending = true := by
        split_ifs <;> exact (inNats_iff _ _).2 hjp
      rw [if_pos hmp2, hfind2]
      exact recvMark_exists j (some w'') _

/-! #### The send -/

/-- The state of the fast choice in which a node makes its choice at a send. -/
abbrev fixed [ConsensusValSerial] (s : Node) : Fast := s.fast.fix (s.troOutputs.lookup 0).isSome

variable [ConsensusValSerial] in
/-- The fast choice after a send: the recorded messages are kept, the choice is that of `choose`,
the vote and the ballot those of `castVote`, and the state that of `Group.fix`. -/
theorem fastSend_fast (nid : ℕ) (s : Node) :
    (s.fastSend nid).1.fast.inMsgs = s.fast.inMsgs ∧
    (s.fastSend nid).1.fast.voteMsgs = s.fast.voteMsgs ∧
    (s.fastSend nid).1.fast.pick = (s.fixed.choose nid s.validVotes).pick ∧
    (s.fastSend nid).1.fast.vote = (((s.fixed.choose nid s.validVotes).sendInput s.proposal).1.castVote
      nid s.validVotes (s.troOutputs.lookup 0).isSome).1.vote ∧
    (s.fastSend nid).1.fast.grp = { s.fast.grp with
      ballot := (((s.fixed.choose nid s.validVotes).sendInput s.proposal).1.castVote
        nid s.validVotes (s.troOutputs.lookup 0).isSome).1.grp.ballot,
      state := (s.fast.grp.fix (s.fast.pick.isNone && s.fast.lock.cand.isNone)
        (s.troOutputs.lookup 0).isSome).1.state } := by
  unfold Node.fastSend
  dsimp only
  rw [Fast.sendSupport_fields]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · dsimp only
    rw [Fast.castVote_fields]
    dsimp only
    rw [Fast.sendInput_fields]
    dsimp only
    rw [Fast.choose_fields]
    rfl
  · dsimp only
    rw [Fast.castVote_fields]
    dsimp only
    rw [Fast.sendInput_fields]
    dsimp only
    rw [Fast.choose_fields]
    rfl
  · dsimp only
    rw [Fast.castVote_fields]
    dsimp only
    rw [Fast.sendInput_fields]
  · dsimp only
    rw [Fast.castVote_fields]
    dsimp only
    have h : ((s.fixed.choose nid s.validVotes).sendInput s.proposal).1.grp =
        { s.fast.grp with
          state := (s.fast.grp.fix (s.fast.pick.isNone && s.fast.lock.cand.isNone)
            (s.troOutputs.lookup 0).isSome).1.state } := by
      rw [Fast.sendInput_fields]
      dsimp only
      rw [Fast.choose_fields]
      exact Group.fix_fields _ _ _
    rw [h]

variable [ConsensusValSerial] in
/-- The lock after a send. -/
theorem fastSend_lock (nid : ℕ) (s : Node) :
    let mode :=
      match (s.fastSend nid).1.fast.grp.state, (s.fastSend nid).1.candInput with
      | some (some _), _ => CandMode.skip
      | _, some v =>
        if (s.fastSend nid).1.fast.grp.ballot.any (fun b => isVoteFor v (some b.2)) then CandMode.fromBallot
        else if (s.fastSend nid).1.fast.vote.any (fun o => isVoteFor v o) then CandMode.fromVote
        else CandMode.full
      | _, none => CandMode.full
    (s.fastSend nid).1.fast.lock = (s.fast.lock.send (s.fastSend nid).1.candInput
      mode (s.troOutputs.lookup 0).isSome).1 ∧
    (s.fast.lock.send (s.fastSend nid).1.candInput mode (s.troOutputs.lookup 0).isSome).2 ⊆
      (s.fastSend nid).2 := by
  have h : (((s.fixed.choose nid s.validVotes).sendInput s.proposal).1.castVote nid s.validVotes
      (s.troOutputs.lookup 0).isSome).1.lock = s.fast.lock := by
    rw [Fast.castVote_fields]
    dsimp only
    rw [Fast.sendInput_fields]
    dsimp only
    rw [Fast.choose_fields]
    rfl
  have h' : ((((s.fixed.choose nid s.validVotes).sendInput s.proposal).1.castVote nid s.validVotes
      (s.troOutputs.lookup 0).isSome).1.sendSupport nid s.validVotes).1.lock = s.fast.lock := by
    rw [Fast.sendSupport_fields]
    exact h
  intro mode
  rw [← h']
  exact ⟨rfl, List.subset_append_right _ _⟩

variable [ConsensusValSerial] in
theorem fastSend_pick {nid : ℕ} {s : Node} {v : ConsensusVal}
    (h : (s.fastSend nid).1.fast.pick = some v) :
    s.fast.pick = some v ∨ (s.fixed.clear nid = true ∧
      ∃ o, s.fast.vote = some o ∧ s.fast.choiceE s.validVotes o = some v) := by
  rcases Fast.choose_pick ((fastSend_fast nid s).2.2.1.symm.trans h) with hp | ⟨hc, o, ho, hv⟩
  · exact .inl hp
  · refine .inr ⟨hc, o, ho, ?_⟩
    unfold fixed Fast.fix at hv
    rw [Group.fix_fields] at hv
    exact hv

variable [ConsensusValSerial] in
theorem fastSend_pick_mono {nid : ℕ} {s : Node} {v : ConsensusVal} (h : s.fast.pick = some v) :
    (s.fastSend nid).1.fast.pick = some v :=
  (fastSend_fast nid s).2.2.1.trans (Fast.choose_pick_mono (F := s.fixed) h)

variable [ConsensusValSerial] in
theorem sendInput_choose_vote (nid : ℕ) (s : Node) :
    ((s.fixed.choose nid s.validVotes).sendInput s.proposal).1.vote = s.fast.vote ∧
    ((s.fixed.choose nid s.validVotes).sendInput s.proposal).1.inMsgs = s.fast.inMsgs ∧
    ((s.fixed.choose nid s.validVotes).sendInput s.proposal).1.grp.ballot = s.fast.grp.ballot := by
  rw [Fast.sendInput_fields]
  dsimp only
  rw [Fast.choose_fields]
  refine ⟨rfl, rfl, ?_⟩
  change (s.fast.grp.fix _ _).1.ballot = _
  rw [Group.fix_fields]

variable [ConsensusValSerial] in
theorem fastSend_vote {nid : ℕ} {s : Node} {v : ConsensusVal}
    (h : (s.fastSend nid).1.fast.vote = some (some v)) :
    s.fast.vote = some (some v) ∨ (s.fast.vote = none ∧ s.troOutputs.lookup 0 = none ∧
      v ∈ s.validVotes ∧ ∃ j ∈ participants, (j, v) ∈ s.fast.inMsgs) := by
  rw [(fastSend_fast nid s).2.2.2.1] at h
  have h1 := Fast.castVote_vote h
  rw [(sendInput_choose_vote nid s).1, (sendInput_choose_vote nid s).2.1] at h1
  exact h1.imp id fun h => ⟨h.1, by simpa using h.2.1, h.2.2⟩

variable [ConsensusValSerial] in
/-- A node with the TRO output of round `0` votes, and fixes its state in the group decision. -/
theorem fastSend_vote_tro {nid : ℕ} {s : Node} (h : (s.troOutputs.lookup 0).isSome = true) :
    (s.fastSend nid).1.fast.vote ≠ none ∧ (s.fastSend nid).1.fast.grp.state ≠ none := by
  constructor
  · rw [(fastSend_fast nid s).2.2.2.1, h]
    unfold Fast.castVote
    split
    · next h0 =>
      rw [h0]
      simp
    · simp
  · rw [(fastSend_fast nid s).2.2.2.2, h]
    exact Group.fix_tro

/-- A weak quorum has cast a ballot for `v`, and a quorum has voted for a value or cast a ballot for
`v`. -/
def _root_.Das.Fast.Follow [ConsensusValSerial] (v : ConsensusVal) (F : Fast) : Prop :=
  IsWeakQuorum (F.grp.casters fun b => isVoteFor v (some b.2)) ∧ IsQuorum (F.backers v)

theorem _root_.Das.Fast.follow_spec [ConsensusValSerial] {F : Fast} {v : ConsensusVal}
    (h : F.follow = some v) : F.Follow v := by
  have h1 := List.find?_some h
  rw [Bool.and_eq_true, isWeakQuorumB_eq, isQuorumB_eq, decide_eq_true_iff, decide_eq_true_iff] at h1
  exact h1

theorem _root_.Das.Fast.mem_backers [ConsensusValSerial] {F : Fast} {v : ConsensusVal} {j : ℕ}
    (h : j ∈ F.backers v) :
    (∃ w, (j, some w) ∈ F.voteMsgs) ∨ ∃ b : Ballot, (j, b) ∈ F.grp.ballotMsgs ∧ b.2 = v := by
  have h1 := (List.mem_filter.1 h).2
  rw [Bool.or_eq_true, inNats_iff, inNats_iff] at h1
  rcases h1 with h1 | h1
  · obtain ⟨-, o, h2, h3⟩ := Fast.mem_voters.1 h1
    obtain ⟨w, rfl⟩ := Option.isSome_iff_exists.1 h3
    exact .inl ⟨w, h2⟩
  · obtain ⟨-, b, h2, h3⟩ := Group.mem_casters.1 h1
    exact .inr ⟨b, h2, Option.some.inj (isVoteFor_iff.1 h3)⟩

theorem _root_.Das.Fast.Follow.mono [ConsensusValSerial] {F F' : Fast} {v : ConsensusVal}
    (h : F.Follow v) (h1 : F.voteMsgs ⊆ F'.voteMsgs) (h2 : F.grp.ballotMsgs ⊆ F'.grp.ballotMsgs) :
    F'.Follow v := by
  refine ⟨is_weak_quorum_superset h.1 (Group.casters_mono h2 _), is_quorum_superset h.2 fun j hj => ?_⟩
  obtain ⟨hp, hj⟩ := List.mem_filter.1 hj
  refine List.mem_filter.2 ⟨hp, ?_⟩
  rw [Bool.or_eq_true, inNats_iff, inNats_iff] at hj ⊢
  refine hj.imp (fun hj => ?_) fun hj => Group.casters_mono h2 _ hj
  obtain ⟨h3, o, h4, h5⟩ := Fast.mem_voters.1 hj
  exact Fast.mem_voters.2 ⟨h3, o, h1 h4, h5⟩

/-- Where a candidate comes from: the ballot to which the node has committed, its choice, the value of
every ballot that can be decided (`Fast.Follow`), or a ballot
cast by a weak quorum if no other ballot can be decided. If none can be decided, it can also be the vote
of the node, or its TRO output if it has not voted for a value. -/
theorem candInput_spec [ConsensusValSerial] {s : Node} {v : ConsensusVal}
    (h : s.candInput = some v) :
    (∃ b, s.fast.grp.state = some (some b) ∧ b.2 = v) ∨ s.fast.pick = some v ∨ s.fast.Follow v ∨
      (∃ b, b.2 = v ∧ IsWeakQuorum (s.fast.grp.casters fun c => c.same b) ∧
        ∀ c : Ballot, IsQuorum c.1 → c ≠ b → s.fast.grp.Dead c) ∨
      ((∀ c : Ballot, IsQuorum c.1 → s.fast.grp.Dead c) ∧ (s.fast.early.own = some (some v) ∨
        s.fast.vote = some (some v) ∨
        ((∀ w, s.fast.early.own ≠ some (some w)) ∧
          (∀ w, s.fast.vote ≠ some (some w)) ∧ s.troInput 0 = some v))) := by
  unfold candInput at h
  split at h
  · next b hb => exact .inl ⟨b, hb, Option.some.inj h⟩
  · next h0 _ => exact .inr (.inl (h0.trans h))
  · split at h
    · next w hw =>
      cases h
      exact .inr (.inr (.inl (Fast.follow_spec hw)))
    split_ifs at h with hq
    replace hq := (Bool.and_eq_true _ _ ▸ hq).2
    split at h
    · next ho =>
      refine .inr (.inr (.inr (.inr ⟨fun c hc => Group.dead_of_not_open hq hc (by rw [ho]; simp), ?_⟩)))
      unfold fallback at h
      split at h
      · next w hw =>
        obtain ⟨-, -, rfl⟩ := Option.map_eq_some_iff.1 h
        exact .inl hw
      · next w hw _ =>
        obtain ⟨-, -, rfl⟩ := Option.map_eq_some_iff.1 h
        exact .inr (.inl hw)
      · refine .inr (.inr ⟨?_, ?_, h⟩)
        · assumption
        · assumption
    · next b l ho =>
      split_ifs at h with hc
      rw [Bool.and_eq_true, isWeakQuorumB_eq, decide_eq_true_iff, List.all_eq_true] at hc
      refine .inr (.inr (.inr (.inl ⟨b, Option.some.inj h, hc.2, fun c hcq hne =>
        Group.dead_of_not_open hq hcq ?_⟩)))
      rw [ho]
      intro hm
      rcases List.mem_cons.1 hm with rfl | hm
      · exact hne rfl
      · exact hne (Ballot.same_iff.1 (hc.1 c hm))

variable [ConsensusValSerial] in
theorem fastSend_vote_mono {nid : ℕ} {s : Node} {o : Option ConsensusVal}
    (h : s.fast.vote = some o) : (s.fastSend nid).1.fast.vote = some o :=
  (fastSend_fast nid s).2.2.2.1.trans
    (Fast.castVote_mono ((sendInput_choose_vote nid s).1.trans h))

variable [ConsensusValSerial] in
/-- The messages of the fast choice. -/
theorem mem_fastSend {nid : ℕ} {s : Node} {p : ByteString} (h : p ∈ (s.fastSend nid).2) :
    ((∃ v, s.proposal = some v ∧ p = encodeInput v) ∨ (∃ l, p = encodeSupport l) ∨
      ∃ o, (s.fastSend nid).1.fast.vote = some o ∧ p = encodeVote o) ∨
      ((∃ v, (s.fastSend nid).1.fast.lock.cand = some v ∧
        (p = encodeCand v ∨
         (p = encodeCandBallot ∧ ∃ b, (s.fastSend nid).1.fast.grp.ballot = some b ∧ b.2 = v) ∨
         (p = encodeCandVote ∧ (s.fastSend nid).1.fast.vote = some (some v)))) ∨
      ∃ o, (s.fastSend nid).1.fast.lock.mark = some o ∧
        (p = encodeMark o ∨
         (∃ v, o = some v ∧ (s.fastSend nid).1.fast.lock.cand = some v ∧ p = encodeMarkSelf))) ∨
      (∃ b, (s.fastSend nid).1.fast.grp.ballot = some b ∧
        (s.fastSend nid).1.fast.vote = some none ∧ p = encodeCast b) ∨
      (∃ o, (s.fastSend nid).1.fast.grp.state = some o ∧ p = encodeState o) ∨
      ∃ o l, (s.fastSend nid).1.fast.early.own = some o ∧
        (p = encodeEarly o l ∨ (∃ v, o = some v ∧ (nid, v) ∈ s.fast.inMsgs ∧ p = encodeEarlySelf l)) := by
  rcases List.mem_append.1 h with h | h
  swap
  · set F3 := ((((s.fast.fix (s.troOutputs.lookup 0).isSome).choose nid s.validVotes).sendInput
        s.proposal).1.castVote nid s.validVotes (s.troOutputs.lookup 0).isSome).1.sendSupport
        nid s.validVotes |>.1
    set oCand := Node.candInput { s with fast := F3 }
    rcases Lock.mem_send h with ⟨v, hv, hmode⟩ | ⟨m, hm, hp⟩ | ⟨v, hvc, hvm, hp⟩
    · refine .inr (.inl (.inl ⟨v, hv, ?_⟩))
      have ho_eq : (p ≠ encodeMark none ∧ ∀ x, p ≠ encodeMark (some x) ∧ p ≠ encodeMarkSelf) →
          oCand = some v := fun hnp => by
        rcases List.mem_append.1 h with h1 | h1
        · unfold Lock.sendCand at h1
          split at h1
          · next v' hlc ho =>
            have hv' : (s.fastSend nid).1.fast.lock.cand = some v' := by
              change (F3.lock.send oCand _ _).1.cand = some v'
              rw [(Lock.send_fields _ _ _ _).2.2.1]
              unfold Lock.sendCand
              rw [hlc, ho]
            rw [ho, Option.some.inj (hv'.symm.trans hv)]
          · simp at h1
        · exfalso
          unfold Lock.sendMark at h1
          split at h1
          · simp at h1
          · split at h1
            · next x _ =>
              dsimp only at h1; split_ifs at h1
              · exact (hnp.2 x).2 (List.mem_singleton.1 h1)
              · exact (hnp.2 x).1 (List.mem_singleton.1 h1)
            · split_ifs at h1
              · exact hnp.1 (List.mem_singleton.1 h1)
              · simp at h1
      rcases hmode with ⟨_, hp⟩ | ⟨hmode, hp⟩ | ⟨hmode, hp⟩
      · exact .inl hp
      · right; left
        refine ⟨hp, ?_⟩
        have ho : oCand = some v := ho_eq ⟨by rw [hp]; simp [encodeCandBallot, encodeMark],
          fun x => ⟨by rw [hp]; simp [encodeCandBallot, encodeMark],
            by rw [hp]; simp [encodeCandBallot, encodeMarkSelf]⟩⟩
        rw [ho] at hmode
        cases hst : F3.grp.state with
        | some o =>
          cases o with
          | some _ => rw [hst] at hmode; cases hmode
          | none =>
            rw [hst] at hmode; dsimp only at hmode
            split_ifs at hmode with hb hv2 <;> try cases hmode
            cases hgb : F3.grp.ballot with
            | none => simp [hgb] at hb
            | some b =>
              simp only [hgb, Option.any_some] at hb
              exact ⟨b, hgb, Option.some.inj (isVoteFor_iff.1 hb)⟩
        | none =>
          rw [hst] at hmode; dsimp only at hmode
          split_ifs at hmode with hb hv2 <;> try cases hmode
          cases hgb : F3.grp.ballot with
          | none => simp [hgb] at hb
          | some b =>
            simp only [hgb, Option.any_some] at hb
            exact ⟨b, hgb, Option.some.inj (isVoteFor_iff.1 hb)⟩
      · right; right
        refine ⟨hp, ?_⟩
        have ho : oCand = some v := ho_eq ⟨by rw [hp]; simp [encodeCandVote, encodeMark],
          fun x => ⟨by rw [hp]; simp [encodeCandVote, encodeMark],
            by rw [hp]; simp [encodeCandVote, encodeMarkSelf]⟩⟩
        rw [ho] at hmode
        cases hst : F3.grp.state with
        | some o =>
          cases o with
          | some _ => rw [hst] at hmode; cases hmode
          | none =>
            rw [hst] at hmode; dsimp only at hmode
            split_ifs at hmode with hb hv2 <;> try cases hmode
            cases hgv : F3.vote with
            | none => simp [hgv] at hv2
            | some o' =>
              simp only [hgv, Option.any_some] at hv2
              change F3.vote = some (some v)
              rw [hgv, isVoteFor_iff.1 hv2]
        | none =>
          rw [hst] at hmode; dsimp only at hmode
          split_ifs at hmode with hb hv2 <;> try cases hmode
          cases hgv : F3.vote with
          | none => simp [hgv] at hv2
          | some o' =>
            simp only [hgv, Option.any_some] at hv2
            change F3.vote = some (some v)
            rw [hgv, isVoteFor_iff.1 hv2]
    · exact .inr (.inl (.inr ⟨m, hm, .inl hp⟩))
    · exact .inr (.inl (.inr ⟨some v, hvm, .inr ⟨v, rfl, hvc, hp⟩⟩))
  rcases List.mem_append.1 h with h | h
  swap
  · obtain ⟨o, h1, h2⟩ := Group.mem_fix h
    refine .inr (.inr (.inr (.inl ⟨o, ?_, h2⟩)))
    rw [(fastSend_fast nid s).2.2.2.2]
    exact h1
  rcases List.mem_append.1 h with h | h
  · rcases List.mem_append.1 h with h | h
    · unfold Fast.sendInput at h
      split at h
      · next v _ hv =>
        exact .inl (.inl ⟨v, hv, List.mem_singleton.1 h⟩)
      · simp at h
    · rcases Fast.mem_castVote h with ⟨o, h1, h2⟩ | ⟨b, h1, h2, h3⟩
      · exact .inl (.inr (.inr ⟨o, (fastSend_fast nid s).2.2.2.1.trans h1, h2⟩))
      · refine .inr (.inr (.inl ⟨b, ?_, (fastSend_fast nid s).2.2.2.1.trans h2, h3⟩))
        rw [(fastSend_fast nid s).2.2.2.2]
        exact h1
  · rcases Fast.mem_sendSupport h with ⟨l, hp⟩ | ⟨o, l, ho, hp⟩ | ⟨v, l, ho, hin, hp⟩
    · exact .inl (.inr (.inl ⟨l, hp⟩))
    · exact .inr (.inr (.inr (.inr ⟨o, l, ho, .inl hp⟩)))
    · have hin' : (nid, v) ∈ s.fast.inMsgs := by
        rw [Fast.castVote_fields] at hin
        exact (sendInput_choose_vote nid s).2.1 ▸ hin
      exact .inr (.inr (.inr (.inr ⟨some v, l, ho, .inr ⟨v, rfl, hin', hp⟩⟩)))

variable [ConsensusValSerial] in
/-- A new ballot and a new state are sent. -/
theorem fastSend_grp_new {nid : ℕ} {s : Node} :
    (∀ b, (s.fastSend nid).1.fast.grp.ballot = some b →
      s.fast.grp.ballot = some b ∨ encodeCast b ∈ (s.fastSend nid).2) ∧
    ∀ o, (s.fastSend nid).1.fast.grp.state = some o →
      s.fast.grp.state = some o ∨ encodeState o ∈ (s.fastSend nid).2 := by
  rw [(fastSend_fast nid s).2.2.2.2]
  refine ⟨fun b h => ?_, fun o h => ?_⟩
  · have h1 := Fast.castVote_new h
    rw [(sendInput_choose_vote nid s).2.2] at h1
    exact h1.imp id fun h => List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ h)))
  · exact (Group.fix_new h).imp id fun h => List.mem_append_left _ (List.mem_append_right _ h)

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- If all votes known to the node are for `v`, then each participant has voted for `v`. -/
theorem _root_.Das.Fast.unanimous_spec {F : Fast} {v : ConsensusVal} (h : F.unanimous = some v) :
    ∀ n ∈ participants, (n, some v) ∈ F.voteMsgs := by
  intro n hn
  have h1 := List.find?_some h
  simp only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨⟨a, o⟩, h2, rfl, h3⟩ := h1 n hn
  rw [isVoteFor_iff] at h3
  exact h3 ▸ h2

/-- Activating rounds only increases `actRound`. -/
theorem activate_eq (s : Node) :
    s.activate.1 = { s with actRound := s.activate.1.actRound, actMsgs := s.actMsgs } ∧
      s.actRound ≤ s.activate.1.actRound := by
  unfold activate
  split_ifs with h
  · exact ⟨rfl, h.le⟩
  · exact ⟨rfl, le_rfl⟩

variable [ConsensusValSerial] in
/-- A send only changes the activated rounds and the state of the fast choice. -/
theorem activate_fastSend_eq (nid : ℕ) (s : Node) :
    (s.activate.1.fastSend nid).1 = { s with
      actRound := s.activate.1.actRound, actMsgs := s.actMsgs,
      fast := (s.fastSend nid).1.fast } := by
  unfold activate
  split_ifs <;> rfl

/-- Activating rounds sets `actRound` to `targetRound`, if larger. -/
theorem activate_cases (s : Node) :
    s.activate.1.actRound = s.actRound ∨ s.activate.1.actRound = s.targetRound := by
  unfold activate
  split_ifs
  · exact .inr rfl
  · exact .inl rfl

variable [ConsensusValSerial] in
/-- `decideAll` only changes the decisions. -/
theorem decideAll_eq (s : Node) : ∃ ds, s.decideAll = { s with decisions := ds } := by
  have key : ∀ (L : List ℕ) (t : Node), ∃ ds,
      L.foldl (fun s r => s.decideRound r) t = { t with decisions := ds } := by
    intro L
    induction L with
    | nil => exact fun t => ⟨t.decisions, rfl⟩
    | cons a L ih =>
      intro t
      rw [List.foldl_cons]
      obtain ⟨ds, e⟩ := ih (t.decideRound a)
      rw [e]
      rcases decideRound_eq a t with e' | ⟨d, e'⟩ <;> rw [e']
      · exact ⟨ds, rfl⟩
      · exact ⟨ds, rfl⟩
  exact key _ s

variable [ConsensusValSerial] in
@[simp] theorem decideAll_actRound (s : Node) : s.decideAll.actRound = s.actRound := by
  obtain ⟨ds, e⟩ := decideAll_eq s
  rw [e]

variable [ConsensusValSerial] in
@[simp] theorem decideAll_validVotes (s : Node) : s.decideAll.validVotes = s.validVotes :=
  (decideAll_fields s).1

variable [ConsensusValSerial] in
@[simp] theorem decideAll_proposal (s : Node) : s.decideAll.proposal = s.proposal :=
  (decideAll_fields s).2.1

variable [ConsensusValSerial] in
@[simp] theorem decideAll_troOutputs (s : Node) : s.decideAll.troOutputs = s.troOutputs :=
  (decideAll_fields s).2.2.1

variable [ConsensusValSerial] in
@[simp] theorem decideAll_rbc1Outputs (s : Node) : s.decideAll.rbc1Outputs = s.rbc1Outputs :=
  (decideAll_fields s).2.2.2.1

variable [ConsensusValSerial] in
@[simp] theorem decideAll_rbc2Outputs (s : Node) : s.decideAll.rbc2Outputs = s.rbc2Outputs :=
  (decideAll_fields s).2.2.2.2.1

/-! #### The decision preconditions, without `match` -/

theorem commitPre_iff {r : ℕ} {v : ConsensusVal} {s : Node} :
    s.CommitPre r v ↔
      IsQuorum (participants.filter fun n => decide (s.rbc2Outputs.lookup (r, n) = some v)) := by
  unfold CommitPre
  apply Iff.of_eq
  congr 2
  funext n
  cases s.rbc2Outputs.lookup (r, n) <;> simp [eq_comm]

theorem maybeCommitPre_iff {r : ℕ} {v : ConsensusVal} {s : Node} :
    s.MaybeCommitPre r v ↔
      IsQuorum (participants.filter fun n => decide (s.rbc2Outputs.lookup (r, n) ≠ none)) ∧
      ¬ IsWeakQuorum (participants.filter fun n =>
        decide (s.rbc2Outputs.lookup (r, n) ≠ none ∧ s.rbc2Outputs.lookup (r, n) ≠ some v)) := by
  unfold MaybeCommitPre
  apply Iff.of_eq
  congr 3
  · funext n
    cases s.rbc2Outputs.lookup (r, n) <;> simp
  · congr 1
    funext n
    cases s.rbc2Outputs.lookup (r, n) <;> simp [eq_comm]

theorem uncommittedPre_iff {r : ℕ} {s : Node} :
    s.UncommittedPre r ↔
      IsQuorum (participants.filter fun n => decide (s.rbc2Outputs.lookup (r, n) ≠ none)) ∧
      ∀ n ∈ participants, ∀ x, s.rbc2Outputs.lookup (r, n) = some x →
        IsWeakQuorum (participants.filter fun n' => decide
          (s.rbc2Outputs.lookup (r, n') ≠ none ∧ s.rbc2Outputs.lookup (r, n') ≠ some x)) := by
  unfold UncommittedPre UncommittedAt
  apply and_congr
  · apply Iff.of_eq
    congr 2
    funext n
    cases s.rbc2Outputs.lookup (r, n) <;> simp
  · apply forall₂_congr
    intro n _
    cases h : s.rbc2Outputs.lookup (r, n) with
    | none => simp
    | some x =>
      simp only [Option.some.injEq, forall_eq']
      apply Iff.of_eq
      congr 2
      funext n'
      cases s.rbc2Outputs.lookup (r, n') <;> simp

end Decide

end Node

end NodeHelpers

/-! ### Steps of the protocol, seen from the node states and the functionalities -/

section Steps

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] {f : ℕ} [StandardConfig f] [AsksConfig] [TroConfig]

/-- The value of RBC instance `i`, decoded as a consensus value. -/
def rbcValue (R : RbcState) (i : RbcId) : Option ConsensusVal :=
  (R.valueOf i).bind ConsensusValSerial.decode

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [StandardConfig f]
  [AsksConfig] [TroConfig] in
theorem rbcValue_eq_some {R : RbcState} {i : RbcId} {v : ConsensusVal} :
    rbcValue R i = some v ↔ ∃ p, R.valueOf i = some p ∧ ConsensusValSerial.decode p = some v :=
  Option.bind_eq_some_iff

omit [ConsensusCommittee] [ConsensusNodeAssump] [StandardConfig f] [AsksConfig] [TroConfig] in
theorem rbcValue_mono [ConsensusParticipantIsByz] {R R' : RbcState} (h : rbcSem.Reachable R R') :
    ∀ {i : RbcId} {v : ConsensusVal}, rbcValue R i = some v → rbcValue R' i = some v := by
  intro i v hv
  obtain ⟨p, h1, h2⟩ := rbcValue_eq_some.1 hv
  exact rbcValue_eq_some.2 ⟨p, rbc_input_mono h i p h1, h2⟩

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [StandardConfig f]
  [AsksConfig] [TroConfig] in
theorem rbcValue_deliver (R : RbcState) (n : ℕ) (i j : RbcId) :
    rbcValue (R.deliver n i) j = rbcValue R j := rfl

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [StandardConfig f]
  [AsksConfig] [TroConfig] in
theorem rbcValue_encode {R : RbcState} {i : RbcId} {w : ConsensusVal}
    (h : R.valueOf i = some (ConsensusValSerial.encode w)) : rbcValue R i = some w := by
  simp [rbcValue, h, ConsensusValSerial.decode_encode]

/-- How a step changes the node states, the RBC state and the TRO state. -/
inductive StepCases (st st' : (impl f).State) : Prop
  | stutter : (∀ n, (impl f).node st' n = (impl f).node st n) → st'.1.2 = st.1.2 →
      st'.2 = st.2 → StepCases st st'
  | act {nid : ℕ} (a : ℕ) (ms : List (ℕ × ℕ)) (F : Fast) : nid ∈ participants → nodeIsByz nid = false →
      ((impl f).node st nid).actRound ≤ a →
      (impl f).node st' nid = { (impl f).node st nid with actRound := a, actMsgs := ms, fast := F } →
      (∀ n, n ≠ nid → (impl f).node st' n = (impl f).node st n) →
      st'.1.2 = st.1.2 → st'.2 = st.2 → ((impl f).node st nid).actMsgs ⊆ ms →
      ((ms = ((impl f).node st nid).actMsgs ∧ F = (((impl f).node st nid).fastSend nid).1.fast) ∨
        ∃ msg ∈ st.1.1.sent, (impl f).node st' nid = ((impl f).node st nid).handleMsg msg) →
      (a = ((impl f).node st nid).actRound ∨ a = ((impl f).node st nid).targetRound) →
      StepCases st st'
  | addValidVote {nid : ℕ} (v : ConsensusVal) : nid ∈ participants → nodeIsByz nid = false →
      (impl f).node st' nid = ((impl f).node st nid).addValidVote v →
      (∀ n, n ≠ nid → (impl f).node st' n = (impl f).node st n) →
      st'.1.2 = st.1.2 → st'.2 = st.2 → StepCases st st'
  | propose {nid : ℕ} (v : ConsensusVal) : nid ∈ participants → nodeIsByz nid = false →
      (impl f).node st' nid =
        (if ((impl f).node st nid).proposal = none then ((impl f).node st nid).propose v
          else (impl f).node st nid) →
      (∀ n, n ≠ nid → (impl f).node st' n = (impl f).node st n) →
      st'.1.2 = st.1.2 → st'.2 = st.2 → StepCases st st'
  | «return» {nid : ℕ} {v : ConsensusVal} : nid ∈ participants → nodeIsByz nid = false →
      (impl f).tryReturn nid ((impl f).node st nid) = some v →
      (impl f).node st' nid = ((impl f).node st nid).setReturned →
      (∀ n, n ≠ nid → (impl f).node st' n = (impl f).node st n) →
      st'.1.2 = st.1.2 → st'.2 = st.2 → StepCases st st'
  | decide {nid : ℕ} : nid ∈ participants → nodeIsByz nid = false →
      (impl f).node st' nid = ((impl f).node st nid).decideAll →
      (∀ n, n ≠ nid → (impl f).node st' n = (impl f).node st n) →
      st'.1.2 = st.1.2 → st'.2 = st.2 → StepCases st st'
  | rbcActivate {nid : ℕ} : nid ∈ participants → nodeIsByz nid = false →
      (∀ n, (impl f).node st' n = (impl f).node st n) →
      st'.1.2 = st.1.2.activateAll nid ((impl f).rbcActivate nid ((impl f).node st nid)).2 →
      st'.2 = st.2 → StepCases st st'
  | rbcBroadcast {nid : ℕ} : nid ∈ participants → nodeIsByz nid = false →
      (∀ n, (impl f).node st' n = (impl f).node st n) →
      st'.1.2 = st.1.2.broadcastAll nid ((impl f).rbcBroadcast nid ((impl f).node st nid)).2 →
      st'.2 = st.2 → StepCases st st'
  | rbcDeliver {nid : ℕ} {i : RbcId} {p : ByteString} : nid ∈ participants →
      nodeIsByz nid = false → (nid, i) ∈ st.1.2.activations → st.1.2.valueOf i = some p →
      (impl f).node st' nid = ((impl f).node st nid).recvRbcOutput i p →
      (∀ n, n ≠ nid → (impl f).node st' n = (impl f).node st n) →
      st'.1.2 = st.1.2.deliver nid i → st'.2 = st.2 → StepCases st st'
  | rbcByz {nid : ℕ} {tag p : ByteString} : nid ∈ participants → nodeIsByz nid = true →
      st.1.2.valueOf (nid, tag) = none →
      (∀ n, (impl f).node st' n = (impl f).node st n) →
      st'.1.2 = st.1.2.broadcast (nid, tag) p → st'.2 = st.2 → StepCases st st'
  | troActivate {nid : ℕ} : nid ∈ participants → nodeIsByz nid = false →
      (∀ n, (impl f).node st' n = (impl f).node st n) → st'.1.2 = st.1.2 →
      (∀ r, st'.2.inst r = st.2.inst r) →
      st'.2 = st.2.activateAll nid ((impl f).troActivate nid ((impl f).node st nid)).2 →
      StepCases st st'
  | troVote {nid : ℕ} : nid ∈ participants → nodeIsByz nid = false →
      (∀ n, (impl f).node st' n = (impl f).node st n) → st'.1.2 = st.1.2 →
      st'.2 = st.2.voteAll nid ((impl f).troAddValidVote nid ((impl f).node st nid)).2 →
      StepCases st st'
  | troPropose {nid : ℕ} : nid ∈ participants → nodeIsByz nid = false →
      (∀ n, (impl f).node st' n = (impl f).node st n) → st'.1.2 = st.1.2 →
      st'.2 = st.2.proposeAll nid ((impl f).troPropose nid ((impl f).node st nid)).2 →
      StepCases st st'
  | troDeliver {nid r : ℕ} {core cover : List (ℕ × ConsensusVal)} {out : TroOutput} :
      nid ∈ participants → nodeIsByz nid = false →
      (st.2.inst r).core = some core → (st.2.inst r).cover = some cover →
      TroInst.DeliverPre nid out core cover (st.2.inst r) →
      (impl f).node st' nid = ((impl f).node st nid).recvTroOutput r out →
      (∀ n, n ≠ nid → (impl f).node st' n = (impl f).node st n) →
      st'.1.2 = st.1.2 → st'.2 = st.2.update r ((st.2.inst r).deliver nid out) →
      StepCases st st'
  | troAdversary {r : ℕ} {i' : TroInst} : TroInst.LStep (st.2.inst r) i' →
      (∀ n, (impl f).node st' n = (impl f).node st n) → st'.1.2 = st.1.2 →
      st'.2 = st.2.update r i' → StepCases st st'

theorem step_cases {st st' : (impl f).State} (h : (impl f).sem.step st st') : StepCases st st' := by
  have hset : ∀ (x : (impl f).base.State) nid s n, n ≠ nid →
      (impl f).base.node ((impl f).base.setNode x nid s) n = (impl f).base.node x n :=
    fun x nid s n h => by simp only [MvaImpl.node_setNode, h, ↓reduceIte]
  have hset' : ∀ (x : (impl f).base.State) nid s,
      (impl f).base.node ((impl f).base.setNode x nid s) nid = s :=
    fun x nid s => by simp only [MvaImpl.node_setNode, ↓reduceIte]
  have hsame : ∀ (X : (impl f).base.State) nid,
      X.nodes = st.1.1.nodes.insert nid ((impl f).base.node st.1.1 nid) →
      ∀ n, (impl f).base.node X n = (impl f).base.node st.1.1 n := by
    intro X nid hX n
    rw [MvaImpl.node_eq_of_nodes _ hX]
    split_ifs with h
    · rw [h]
    · rfl
  have hsame' : ∀ (X : (impl f).base.State), X.nodes = st.1.1.nodes →
      ∀ n, (impl f).base.node X n = (impl f).base.node st.1.1 n := by
    intro X hX n
    simp only [MvaImpl.node, hX]
  cases h with
  | addValidVote h1 h2 =>
    exact .addValidVote _ h1 h2 (hset' _ _ _) (fun n h => hset _ _ _ n h) rfl rfl
  | propose h1 h2 => exact .propose _ h1 h2 (hset' _ _ _) (fun n h => hset _ _ _ n h) rfl rfl
  | «return» h1 h2 h3 =>
    exact .return h1 h2 h3 (by rw [MvaImplWithRbcTro.node_doReturn_self]; rfl)
      (fun n h => (impl f).node_doReturn_of_ne h _) rfl rfl
  | ofLocal h he =>
    cases h with
    | base h =>
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
      cases h with
      | base h =>
        obtain ⟨e1, he1, rfl⟩ := List.mem_map.1 he0
        cases h with
        | localStep h1 h2 =>
          obtain ⟨e2, he2, rfl⟩ := List.mem_map.1 he1
          change e2 ∈ [(_, 1)] at he2
          rw [List.mem_singleton] at he2
          subst he2
          exact .decide h1 h2 (hset' _ _ _) (fun n h => hset _ _ _ n h) rfl rfl
        | asksAdversary =>
          obtain ⟨e2, -, rfl⟩ := List.mem_map.1 he1
          exact .stutter (hsame' _ rfl) rfl rfl
        | deliver h1 h2 h3 =>
          rw [List.mem_singleton.1 he1]
          exact .act _ _ _ h1 h2 le_rfl ((hset' _ _ _).trans (Node.handleMsg_eq _ _))
            (fun n h => hset _ _ _ n h) rfl rfl (Node.handleMsg_actMsgs _ _)
            (.inr ⟨_, h3, hset' _ _ _⟩) (.inl rfl)
        | send h1 h2 =>
          rw [List.mem_singleton.1 he1]
          exact .act _ _ _ h1 h2 (Node.activate_eq _).2
            ((hset' _ _ _).trans (Node.activate_fastSend_eq _ _))
            (fun n h => hset _ _ _ n h) rfl rfl (List.Subset.refl _) (.inl ⟨rfl, rfl⟩)
            (Node.activate_cases _)
        | asksActivate => rw [List.mem_singleton.1 he1]; exact .stutter (hsame _ _ rfl) rfl rfl
        | asksDeal => rw [List.mem_singleton.1 he1]; exact .stutter (hsame _ _ rfl) rfl rfl
        | asksReconstruct => rw [List.mem_singleton.1 he1]; exact .stutter (hsame _ _ rfl) rfl rfl
        | asksCallEval => rw [List.mem_singleton.1 he1]; exact .stutter (hsame _ _ rfl) rfl rfl
        | crhCallEval => rw [List.mem_singleton.1 he1]; exact .stutter (hsame _ _ rfl) rfl rfl
        | asksDelivDeal => rw [List.mem_singleton.1 he1]; exact .stutter (hsame _ _ rfl) rfl rfl
        | asksDelivEval => rw [List.mem_singleton.1 he1]; exact .stutter (hsame _ _ rfl) rfl rfl
        | crhDelivEval => rw [List.mem_singleton.1 he1]; exact .stutter (hsame _ _ rfl) rfl rfl
        | byzSend => rw [List.mem_singleton.1 he1]; exact .stutter (hsame' _ rfl) rfl rfl
        | crhByzCall => rw [List.mem_singleton.1 he1]; exact .stutter (hsame' _ rfl) rfl rfl
        | crhFix => rw [List.mem_singleton.1 he1]; exact .stutter (hsame' _ rfl) rfl rfl
        | pollReturn => rw [List.mem_singleton.1 he1]; exact .stutter (hsame' _ rfl) rfl rfl
      | rbcActivate h1 h2 =>
        rw [List.mem_singleton.1 he0]
        exact .rbcActivate h1 h2 (hsame _ _ rfl) rfl rfl
      | rbcBroadcast h1 h2 =>
        rw [List.mem_singleton.1 he0]
        exact .rbcBroadcast h1 h2 (hsame _ _ rfl) rfl rfl
      | rbcDeliver h1 h2 h3 h4 =>
        rw [List.mem_singleton.1 he0]
        exact .rbcDeliver h1 h2 h3 h4 (hset' _ _ _) (fun n h => hset _ _ _ n h) rfl rfl
      | rbcAdversary h =>
        cases h with
        | broadcastByz h1 h2 h3 =>
          obtain ⟨e1, he1, rfl⟩ := List.mem_map.1 he0
          rw [List.mem_singleton.1 he1]
          exact .rbcByz h1 h2 h3 (fun _ => rfl) rfl rfl
    | troActivate h1 h2 =>
      rw [List.mem_singleton.1 he]
      exact .troActivate h1 h2 (hsame _ _ rfl) rfl (TroState.inst_activateAll _ _ _) rfl
    | troVote h1 h2 =>
      rw [List.mem_singleton.1 he]
      exact .troVote h1 h2 (hsame _ _ rfl) rfl rfl
    | troPropose h1 h2 =>
      rw [List.mem_singleton.1 he]
      exact .troPropose h1 h2 (hsame _ _ rfl) rfl rfl
    | troDeliver h1 h2 h3 h4 h5 =>
      rw [List.mem_singleton.1 he]
      exact .troDeliver h1 h2 h3 h4 h5 (hset' _ _ _) (fun n h => hset _ _ _ n h) rfl rfl
    | troAdversary h =>
      cases h with
      | inst h =>
        obtain ⟨e1, he1, rfl⟩ := List.mem_map.1 he
        obtain ⟨e2, he2, rfl⟩ := List.mem_map.1 he1
        refine .troAdversary ?_ (fun _ => rfl) rfl rfl
        cases h with
        | det h =>
          rw [List.mem_singleton.1 he2]
          exact .inl h
        | rank h1 h2 h3 =>
          obtain ⟨n, hn, rfl⟩ := List.mem_map.1 he2
          exact .inr (.reveal h1 ⟨h2, h3, List.mem_range.1 hn⟩)


theorem node_init (n : ℕ) : (impl f).node (impl f).sem.init n = Node.init := by
  rfl


omit [TroConfig] in
theorem mem_rbcActivate {nid : ℕ} {s : Node} {i : RbcId}
    (h : i ∈ ((impl f).rbcActivate nid s).2) : IsDasId i := by
  simp only [impl, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨r, -, s', -, h | h⟩ := h
  · exact ⟨s', r, .inl h⟩
  · exact ⟨s', r, .inr h⟩

omit [TroConfig] in
theorem mem_rbcBroadcast {nid : ℕ} {s : Node} {b : ByteString × ByteString}
    (h : b ∈ ((impl f).rbcBroadcast nid s).2) :
    ∃ r w, ((b.1 = (rbc1Id nid r).2 ∧ s.rbc1Input r = some w) ∨
      (b.1 = (rbc2Id nid r).2 ∧ s.rbc2Input r = some w)) ∧ b.2 = ConsensusValSerial.encode w := by
  simp only [impl, List.mem_flatMap, List.mem_append, Option.mem_toList,
    Option.map_eq_some_iff] at h
  obtain ⟨r, -, ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩⟩ := h
  · exact ⟨r, w, .inl ⟨rfl, hw⟩, rfl⟩
  · exact ⟨r, w, .inr ⟨rfl, hw⟩, rfl⟩

omit [TroConfig] in
theorem mem_troAddValidVote {nid : ℕ} {s : Node} {q : TroId × ConsensusVal}
    (h : q ∈ ((impl f).troAddValidVote nid s).2) : s.AddValidVotePre q.1 q.2 := by
  simp only [impl, List.mem_flatMap, List.mem_map, Node.mem_troVotes] at h
  obtain ⟨r, -, v, ⟨-, hv⟩, rfl⟩ := h
  exact hv

omit [TroConfig] in
theorem mem_troPropose {nid : ℕ} {s : Node} {q : TroId × ConsensusVal}
    (h : q ∈ ((impl f).troPropose nid s).2) : s.rbc1Outputs.lookup (q.1, nid) = some q.2 := by
  change q ∈ (if s.findCommitted.isSome then [] else _) at h
  split at h
  · cases h
  simp only [List.mem_filterMap, Option.map_eq_some_iff, Node.troProposal] at h
  obtain ⟨r, -, v, hv, rfl⟩ := h
  exact hv

theorem step_rbcValue {st st' : (impl f).State} (h : (impl f).sem.step st st') {i : RbcId}
    {v : ConsensusVal} (hv : rbcValue st.1.2 i = some v) : rbcValue st'.1.2 i = some v :=
  rbcValue_mono ((impl f).step_rbc_reachable h) hv

end Steps

/-! ### Invariants -/

section DasProps

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [AsksConfig] [TroConfig]

section Mono

variable {f : ℕ} [StandardConfig f]

/-- Port of `das_valid_vote_mono` (`Das.v:774`). -/
theorem das_valid_vote_mono {st st' : (impl f).State} (hreach : (impl f).sem.Reachable st st')
    (nid : ℕ) : ((impl f).node st nid).validVotes ⊆ ((impl f).node st' nid).validVotes := by
  induction hreach with
  | refl => exact List.Subset.refl _
  | tail _ hstep ih =>
    refine List.Subset.trans ih ?_
    cases step_cases hstep with
    | stutter hn | rbcActivate _ _ hn | rbcBroadcast _ _ hn | rbcByz _ _ _ hn
    | troActivate _ _ hn | troVote _ _ hn
    | troPropose _ _ hn | troAdversary _ hn => rw [hn]
    | @addValidVote m v _ _ hn hn' =>
      by_cases h : nid = m
      · subst h
        rw [hn]
        exact List.subset_cons_self _ _
      · rw [hn' _ h]
    | @propose m v _ _ hn hn' =>
      by_cases h : nid = m
      · subst h
        rw [hn]
        split_ifs <;> exact List.Subset.refl _
      · rw [hn' _ h]
    | @«return» m _ _ _ _ hn hn' _ _ =>
      by_cases h : nid = m
      · subst h
        rw [hn]
        exact List.Subset.refl _
      · rw [hn' _ h]
    | @decide m _ _ hn hn' | @rbcDeliver m _ _ _ _ _ _ hn hn' | @act m _ _ _ _ _ _ hn hn'
    | @troDeliver m _ _ _ _ _ _ _ _ _ hn hn' =>
      by_cases h : nid = m
      · subst h
        rw [hn]
        try simp [Node.recvTroOutput]
      · rw [hn' _ h]

/-- Port of `das_propose_mono` (`Das.v:789`). -/
theorem das_propose_mono {st st' : (impl f).State} (hreach : (impl f).sem.Reachable st st')
    (nid : ℕ) (h : ((impl f).node st nid).proposal ≠ none) :
    ((impl f).node st nid).proposal = ((impl f).node st' nid).proposal := by
  induction hreach with
  | refl => rfl
  | tail _ hstep ih =>
    rw [ih]
    rw [ih] at h
    cases step_cases hstep with
    | stutter hn | rbcActivate _ _ hn | rbcBroadcast _ _ hn | rbcByz _ _ _ hn
    | troActivate _ _ hn | troVote _ _ hn
    | troPropose _ _ hn | troAdversary _ hn => rw [hn]
    | @propose m v _ _ hn hn' =>
      by_cases h' : nid = m
      · subst h'
        rw [hn, ite_eq_right h]
      · rw [hn' _ h']
    | @«return» m _ _ _ _ hn hn' _ _ =>
      by_cases h' : nid = m
      · subst h'
        rw [hn]
        rfl
      · rw [hn' _ h']
    | @addValidVote m _ _ _ hn hn' | @decide m _ _ hn hn' | @rbcDeliver m _ _ _ _ _ _ hn hn'
    | @act m _ _ _ _ _ _ hn hn'
    | @troDeliver m _ _ _ _ _ _ _ _ _ hn hn' =>
      by_cases h' : nid = m
      · subst h'
        rw [hn]
        try simp [Node.addValidVote, Node.recvTroOutput]
      · rw [hn' _ h']

/-- Port of `das_node_tro_outputs_correct` (`Das.v:805`). -/
theorem das_node_tro_outputs_correct {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    (r nid : ℕ) :
    ((impl f).node st nid).troOutputs.lookup r = (st.2.inst r).outputs.lookup nid := by
  induction hval with
  | init => rfl
  | step _ hstep ih =>
    cases step_cases hstep with
    | stutter hn _ ht | rbcActivate _ _ hn _ ht | rbcBroadcast _ _ hn _ ht
    | rbcByz _ _ _ hn _ ht => rw [hn, ht]; exact ih
    | @addValidVote m v _ _ hn hn' _ ht | @propose m v _ _ hn hn' _ ht | @decide m _ _ hn hn' _ ht
    | @act m _ _ _ _ _ _ hn hn' _ ht
    | @«return» m _ _ _ _ hn hn' _ ht | @rbcDeliver m _ _ _ _ _ _ hn hn' _ ht =>
      rw [ht, ← ih]
      by_cases h : nid = m
      · subst h
        rw [hn]
        try first
        | (split_ifs <;> simp [Node.addValidVote, Node.propose])
        | simp [Node.addValidVote, Node.propose, Node.setReturned]
      · rw [hn' _ h]
    | troActivate _ _ hn _ hi => rw [hn, hi]; exact ih
    | troVote _ _ hn _ ht => rw [hn, ht, (TroState.voteAll_inst _ _ _ _).2.1]; exact ih
    | troPropose _ _ hn _ ht => rw [hn, ht, (TroState.proposeAll_inst _ _ _ _).2.1]; exact ih
    | @troAdversary r' i' hl hn _ ht =>
      rw [hn, ht, ih]
      by_cases hr : r = r'
      · subst hr
        rw [TroState.inst_update_eq, hl.fields.2.1]
      · rw [TroState.inst_update_ne _ _ _ _ hr]
    | @troDeliver m r' _ _ out _ _ _ _ _ hn hn' _ ht =>
      rw [ht]
      by_cases h : nid = m
      · subst h
        rw [hn]
        by_cases hr : r = r'
        · subst hr
          simp [TroState.inst_update_eq, TroInst.outputs_deliver, Node.recvTroOutput]
        · rw [TroState.inst_update_ne _ _ _ _ hr, ← ih]
          simp [Node.recvTroOutput, Finmap.lookup_insert_of_ne _ hr]
      · rw [hn' _ h]
        by_cases hr : r = r'
        · subst hr
          rw [TroState.inst_update_eq, TroInst.outputs_deliver, ite_eq_right h]
          exact ih
        · rw [TroState.inst_update_ne _ _ _ _ hr]
          exact ih

/-- Honest nodes only activate the RBC instances of the Das protocol. -/
theorem das_rbc_activation_das_id {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    (n : ℕ) (i : RbcId) (h : (n, i) ∈ st.1.2.activations) : IsDasId i := by
  induction hval with
  | init => simp [MvaImplWithRbcTro.sem, MvaImplWithRbcTro.init, MvaImplWithRBC.init,
      RbcState.init] at h
  | step _ hstep ih =>
    cases step_cases hstep with
    | stutter _ hr | addValidVote _ _ _ _ _ hr | propose _ _ _ _ _ hr | decide _ _ _ _ hr
    | act _ _ _ _ _ _ _ _ hr | troActivate _ _ _ hr
    | troVote _ _ _ hr | troPropose _ _ _ hr | troDeliver _ _ _ _ _ _ _ hr | troAdversary _ _ hr =>
      rw [hr] at h
      exact ih h
    | «return» _ _ _ _ _ hr =>
      rw [hr] at h
      exact ih h
    | rbcActivate _ _ _ hr =>
      rw [hr, RbcState.mem_activateAll] at h
      rcases h with ⟨-, h⟩ | h
      · exact mem_rbcActivate h
      · exact ih h
    | rbcBroadcast _ _ _ hr =>
      rw [hr, (RbcState.activations_delivs_broadcastAll _ _ _).1] at h
      exact ih h
    | rbcDeliver _ _ _ _ _ _ hr | rbcByz _ _ _ _ hr =>
      rw [hr] at h
      exact ih h

/-- Port of `das_node_rbc1_outputs_correct` (`Das.v:819`). -/
theorem das_node_rbc1_outputs_correct {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    (r nid nid' : ℕ) (v : ConsensusVal)
    (h : ((impl f).node st nid).rbc1Outputs.lookup (r, nid') = some v) :
    rbcValue st.1.2 (rbc1Id nid' r) = some v := by
  induction hval with
  | init => simp [node_init, Node.init] at h
  | step hv hstep ih =>
    cases step_cases hstep with
    | stutter hn | rbcActivate _ _ hn | rbcBroadcast _ _ hn | rbcByz _ _ _ hn
    | troActivate _ _ hn | troVote _ _ hn
    | troPropose _ _ hn | troAdversary _ hn =>
      rw [hn] at h
      exact step_rbcValue hstep (ih h)
    | @addValidVote m _ _ _ hn hn' | @propose m _ _ _ hn hn' | @decide m _ _ hn hn'
    | @act m _ _ _ _ _ _ hn hn'
    | @«return» m _ _ _ _ hn hn' _ _ | @troDeliver m _ _ _ _ _ _ _ _ _ hn hn' =>
      by_cases e : nid = m
      · subst e
        rw [hn] at h
        refine step_rbcValue hstep (ih ?_)
        simpa [Node.propose_ite, Node.addValidVote, Node.recvTroOutput, Node.setReturned] using h
      · rw [hn' _ e] at h
        exact step_rbcValue hstep (ih h)
    | @rbcDeliver m i p _ _ h3 h4 hn hn' hr =>
      by_cases e : nid = m
      · subst e
        rw [hn, Node.recvRbcOutput_rbc1Outputs _ (das_rbc_activation_das_id hv _ _ h3)] at h
        split_ifs at h with hi
        · cases hp : ConsensusValSerial.decode p with
          | none =>
            rw [hp, Option.none_or] at h
            exact step_rbcValue hstep (ih h)
          | some w =>
            rw [hp, Option.some_or] at h
            cases h
            rw [hr, ← hi, rbcValue_deliver]
            simp [rbcValue, h4, hp]
        · exact step_rbcValue hstep (ih h)
      · rw [hn' _ e] at h
        exact step_rbcValue hstep (ih h)

/-- Port of `das_node_rbc2_outputs_correct` (`Das.v:842`). -/
theorem das_node_rbc2_outputs_correct {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    (r nid nid' : ℕ) (v : ConsensusVal)
    (h : ((impl f).node st nid).rbc2Outputs.lookup (r, nid') = some v) :
    rbcValue st.1.2 (rbc2Id nid' r) = some v := by
  induction hval with
  | init => simp [node_init, Node.init] at h
  | step hv hstep ih =>
    cases step_cases hstep with
    | stutter hn | rbcActivate _ _ hn | rbcBroadcast _ _ hn | rbcByz _ _ _ hn
    | troActivate _ _ hn | troVote _ _ hn
    | troPropose _ _ hn | troAdversary _ hn =>
      rw [hn] at h
      exact step_rbcValue hstep (ih h)
    | @addValidVote m _ _ _ hn hn' | @propose m _ _ _ hn hn' | @decide m _ _ hn hn'
    | @act m _ _ _ _ _ _ hn hn'
    | @«return» m _ _ _ _ hn hn' _ _ | @troDeliver m _ _ _ _ _ _ _ _ _ hn hn' =>
      by_cases e : nid = m
      · subst e
        rw [hn] at h
        refine step_rbcValue hstep (ih ?_)
        simpa [Node.propose_ite, Node.addValidVote, Node.recvTroOutput, Node.setReturned] using h
      · rw [hn' _ e] at h
        exact step_rbcValue hstep (ih h)
    | @rbcDeliver m i p _ _ h3 h4 hn hn' hr =>
      by_cases e : nid = m
      · subst e
        rw [hn, Node.recvRbcOutput_rbc2Outputs _ (das_rbc_activation_das_id hv _ _ h3)] at h
        split_ifs at h with hi
        · cases hp : ConsensusValSerial.decode p with
          | none =>
            rw [hp, Option.none_or] at h
            exact step_rbcValue hstep (ih h)
          | some w =>
            rw [hp, Option.some_or] at h
            cases h
            rw [hr, ← hi, rbcValue_deliver]
            simp [rbcValue, h4, hp]
        · exact step_rbcValue hstep (ih h)
      · rw [hn' _ e] at h
        exact step_rbcValue hstep (ih h)

/-- Steps that do not deliver do not change the delivered instances with a value. -/
theorem delivs_value_iff {st st' : (impl f).State} (hval : (impl f).sem.ValidState st)
    (hstep : (impl f).sem.step st st') (hd : st'.1.2.delivs = st.1.2.delivs) (n : ℕ) (i : RbcId) :
    ((n, i) ∈ st'.1.2.delivs ∧ rbcValue st'.1.2 i ≠ none) ↔
      ((n, i) ∈ st.1.2.delivs ∧ rbcValue st.1.2 i ≠ none) := by
  rw [hd]
  refine and_congr_right fun hi => ?_
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1
    (rbc_deliv_valid ((impl f).rbc_valid_of_valid hval) n i hi).2.2.2
  have := rbc_input_mono ((impl f).step_rbc_reachable hstep) i p hp
  simp [rbcValue, hp, this]

/-- Port of `das_node_rbc1_received` (`Das.v:865`). -/
theorem das_node_rbc1_received {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    (r nid nid' : ℕ) :
    ((impl f).node st nid).rbc1Outputs.lookup (r, nid') ≠ none ↔
      (nid, rbc1Id nid' r) ∈ st.1.2.delivs ∧ rbcValue st.1.2 (rbc1Id nid' r) ≠ none := by
  induction hval with
  | init =>
    rw [node_init]
    simp [Node.init, MvaImplWithRbcTro.sem, MvaImplWithRbcTro.init, MvaImplWithRBC.init,
      RbcState.init]
  | @step s0 s1 hv hstep ih =>
    cases step_cases hstep with
    | stutter hn hr
    | troActivate _ _ hn hr | troVote _ _ hn hr | troPropose _ _ hn hr | troAdversary _ hn hr =>
      rw [hn, delivs_value_iff hv hstep (by rw [hr])]
      exact ih
    | rbcActivate _ _ hn hr =>
      rw [hn, delivs_value_iff hv hstep (by rw [hr, RbcState.delivs_activateAll])]
      exact ih
    | rbcBroadcast _ _ hn hr =>
      rw [hn, delivs_value_iff hv hstep
        (by rw [hr, (RbcState.activations_delivs_broadcastAll _ _ _).2])]
      exact ih
    | rbcByz _ _ _ hn hr =>
      rw [hn, delivs_value_iff hv hstep (by rw [hr]; rfl)]
      exact ih
    | @addValidVote m _ _ _ hn hn' hr | @propose m _ _ _ hn hn' hr | @decide m _ _ hn hn' hr
    | @act m _ _ _ _ _ _ hn hn' hr
    | @«return» m _ _ _ _ hn hn' hr _ | @troDeliver m _ _ _ _ _ _ _ _ _ hn hn' hr =>
      rw [delivs_value_iff hv hstep (by rw [hr]), ← ih]
      by_cases e : nid = m
      · subst e
        rw [hn]
        try simp [Node.propose_ite, Node.addValidVote, Node.recvTroOutput, Node.setReturned]
      · rw [hn' _ e]
    | @rbcDeliver m j p _ _ h3 h4 hn hn' hr =>
      rw [hr, rbcValue_deliver]
      by_cases e : nid = m
      · subst e
        rw [hn, Node.recvRbcOutput_rbc1Outputs _ (das_rbc_activation_das_id hv _ _ h3)]
        split_ifs with hj
        · subst hj
          have hval : rbcValue s0.1.2 (rbc1Id nid' r) = ConsensusValSerial.decode p := by
            simp [rbcValue, h4]
          rw [hval]
          simp only [RbcState.deliver, List.mem_cons, true_or, true_and]
          constructor
          · intro h h'
            rw [h', Option.none_or] at h
            exact (ih.1 h).2 (hval.trans h')
          · intro h
            cases hp : ConsensusValSerial.decode p with
            | none => exact absurd hp h
            | some w => simp
        · rw [ih]
          simp only [RbcState.deliver, List.mem_cons, Prod.mk.injEq, true_and]
          constructor
          · rintro ⟨h, h'⟩
            exact ⟨.inr h, h'⟩
          · rintro ⟨h | h, h'⟩
            · exact absurd h.symm hj
            · exact ⟨h, h'⟩
      · rw [hn' _ e, ih]
        simp [RbcState.deliver, e]

/-- Port of `das_node_rbc2_received` (`Das.v:893`). -/
theorem das_node_rbc2_received {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    (r nid nid' : ℕ) :
    ((impl f).node st nid).rbc2Outputs.lookup (r, nid') ≠ none ↔
      (nid, rbc2Id nid' r) ∈ st.1.2.delivs ∧ rbcValue st.1.2 (rbc2Id nid' r) ≠ none := by
  induction hval with
  | init =>
    rw [node_init]
    simp [Node.init, MvaImplWithRbcTro.sem, MvaImplWithRbcTro.init, MvaImplWithRBC.init,
      RbcState.init]
  | @step s0 s1 hv hstep ih =>
    cases step_cases hstep with
    | stutter hn hr
    | troActivate _ _ hn hr | troVote _ _ hn hr | troPropose _ _ hn hr | troAdversary _ hn hr =>
      rw [hn, delivs_value_iff hv hstep (by rw [hr])]
      exact ih
    | rbcActivate _ _ hn hr =>
      rw [hn, delivs_value_iff hv hstep (by rw [hr, RbcState.delivs_activateAll])]
      exact ih
    | rbcBroadcast _ _ hn hr =>
      rw [hn, delivs_value_iff hv hstep
        (by rw [hr, (RbcState.activations_delivs_broadcastAll _ _ _).2])]
      exact ih
    | rbcByz _ _ _ hn hr =>
      rw [hn, delivs_value_iff hv hstep (by rw [hr]; rfl)]
      exact ih
    | @addValidVote m _ _ _ hn hn' hr | @propose m _ _ _ hn hn' hr | @decide m _ _ hn hn' hr
    | @act m _ _ _ _ _ _ hn hn' hr
    | @«return» m _ _ _ _ hn hn' hr _ | @troDeliver m _ _ _ _ _ _ _ _ _ hn hn' hr =>
      rw [delivs_value_iff hv hstep (by rw [hr]), ← ih]
      by_cases e : nid = m
      · subst e
        rw [hn]
        try simp [Node.propose_ite, Node.addValidVote, Node.recvTroOutput, Node.setReturned]
      · rw [hn' _ e]
    | @rbcDeliver m j p _ _ h3 h4 hn hn' hr =>
      rw [hr, rbcValue_deliver]
      by_cases e : nid = m
      · subst e
        rw [hn, Node.recvRbcOutput_rbc2Outputs _ (das_rbc_activation_das_id hv _ _ h3)]
        split_ifs with hj
        · subst hj
          have hval : rbcValue s0.1.2 (rbc2Id nid' r) = ConsensusValSerial.decode p := by
            simp [rbcValue, h4]
          rw [hval]
          simp only [RbcState.deliver, List.mem_cons, true_or, true_and]
          constructor
          · intro h h'
            rw [h', Option.none_or] at h
            exact (ih.1 h).2 (hval.trans h')
          · intro h
            cases hp : ConsensusValSerial.decode p with
            | none => exact absurd hp h
            | some w => simp
        · rw [ih]
          simp only [RbcState.deliver, List.mem_cons, Prod.mk.injEq, true_and]
          constructor
          · rintro ⟨h, h'⟩
            exact ⟨.inr h, h'⟩
          · rintro ⟨h | h, h'⟩
            · exact absurd h.symm hj
            · exact ⟨h, h'⟩
      · rw [hn' _ e, ih]
        simp [RbcState.deliver, e]

/-- Port of `das_node_rbc1_mono` (`Das.v:921`). -/
theorem das_node_rbc1_mono {st st' : (impl f).State} (hval : (impl f).sem.ValidState st)
    (hreach : (impl f).sem.Reachable st st') (r nid nid' : ℕ)
    (h : ((impl f).node st nid).rbc1Outputs.lookup (r, nid') ≠ none) :
    ((impl f).node st nid).rbc1Outputs.lookup (r, nid') =
      ((impl f).node st' nid).rbc1Outputs.lookup (r, nid') := by
  have hval' := valid_reach_valid hval hreach
  have hrbc := (impl f).reachable_rbc_reachable hreach
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨hd, -⟩ := (das_node_rbc1_received hval r nid nid').1 h
  have h1 := das_node_rbc1_outputs_correct hval r nid nid' v hv
  obtain ⟨p, hp, -⟩ := rbcValue_eq_some.1 h1
  have h2 : rbcValue st'.1.2 (rbc1Id nid' r) ≠ none := by
    rw [rbcValue_mono hrbc h1]
    simp
  obtain ⟨v', hv'⟩ := Option.ne_none_iff_exists'.1
    ((das_node_rbc1_received hval' r nid nid').2 ⟨rbc_deliv_mono hrbc hd, h2⟩)
  have h3 := das_node_rbc1_outputs_correct hval' r nid nid' v' hv'
  rw [rbcValue_mono hrbc h1] at h3
  rw [hv, hv', h3]

/-- Port of `das_node_rbc2_mono` (`Das.v:947`). -/
theorem das_node_rbc2_mono {st st' : (impl f).State} (hval : (impl f).sem.ValidState st)
    (hreach : (impl f).sem.Reachable st st') (r nid nid' : ℕ)
    (h : ((impl f).node st nid).rbc2Outputs.lookup (r, nid') ≠ none) :
    ((impl f).node st nid).rbc2Outputs.lookup (r, nid') =
      ((impl f).node st' nid).rbc2Outputs.lookup (r, nid') := by
  have hval' := valid_reach_valid hval hreach
  have hrbc := (impl f).reachable_rbc_reachable hreach
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨hd, -⟩ := (das_node_rbc2_received hval r nid nid').1 h
  have h1 := das_node_rbc2_outputs_correct hval r nid nid' v hv
  obtain ⟨p, hp, -⟩ := rbcValue_eq_some.1 h1
  have h2 : rbcValue st'.1.2 (rbc2Id nid' r) ≠ none := by
    rw [rbcValue_mono hrbc h1]
    simp
  obtain ⟨v', hv'⟩ := Option.ne_none_iff_exists'.1
    ((das_node_rbc2_received hval' r nid nid').2 ⟨rbc_deliv_mono hrbc hd, h2⟩)
  have h3 := das_node_rbc2_outputs_correct hval' r nid nid' v' hv'
  rw [rbcValue_mono hrbc h1] at h3
  rw [hv, hv', h3]

/-- A step changes the decisions of a node only by `decideAll`. -/
theorem step_decision {st st' : (impl f).State} (hstep : (impl f).sem.step st st') (n : ℕ) :
    (∀ r, ((impl f).node st' n).decision r = ((impl f).node st n).decision r) ∨
      (impl f).node st' n = ((impl f).node st n).decideAll := by
  cases step_cases hstep with
  | stutter hn | rbcActivate _ _ hn | rbcBroadcast _ _ hn | rbcByz _ _ _ hn
  | troActivate _ _ hn | troVote _ _ hn
  | troPropose _ _ hn | troAdversary _ hn => exact .inl fun r => by rw [hn]
  | @decide m _ _ hn hn' =>
    by_cases e : n = m
    · subst e
      exact .inr hn
    · exact .inl fun r => by rw [hn' _ e]
  | @addValidVote m _ _ _ hn hn' | @propose m _ _ _ hn hn' | @rbcDeliver m _ _ _ _ _ _ hn hn'
  | @act m _ _ _ _ _ _ hn hn'
  | @«return» m _ _ _ _ hn hn' _ _ | @troDeliver m _ _ _ _ _ _ _ _ _ hn hn' =>
    refine .inl fun r => ?_
    by_cases e : n = m
    · subst e
      rw [hn]
      first
      | rfl
      | exact Node.recvRbcOutput_decision _ _ _ _
      | (rw [Node.propose_ite]; rfl)
    · rw [hn' _ e]

/-- A step only adds RBC2 outputs to a node. -/
theorem step_rbc2_grow {st st' : (impl f).State} (hval : (impl f).sem.ValidState st)
    (hstep : (impl f).sem.step st st') (n : ℕ) (k : ℕ × ℕ) (x : ConsensusVal)
    (h : ((impl f).node st n).rbc2Outputs.lookup k = some x) :
    ((impl f).node st' n).rbc2Outputs.lookup k = some x := by
  cases step_cases hstep with
  | stutter hn | rbcActivate _ _ hn | rbcBroadcast _ _ hn | rbcByz _ _ _ hn
  | troActivate _ _ hn | troVote _ _ hn
  | troPropose _ _ hn | troAdversary _ hn => rw [hn]; exact h
  | @addValidVote m _ _ _ hn hn' | @propose m _ _ _ hn hn' | @decide m _ _ hn hn'
  | @act m _ _ _ _ _ _ hn hn'
  | @«return» m _ _ _ _ hn hn' _ _ | @troDeliver m _ _ _ _ _ _ _ _ _ hn hn' =>
    by_cases e : n = m
    · subst e
      rw [hn]
      simpa [Node.propose_ite, Node.addValidVote, Node.recvTroOutput, Node.setReturned] using h
    · rw [hn' _ e]
      exact h
  | @rbcDeliver m i p _ _ h3 h4 hn hn' =>
    by_cases e : n = m
    · subst e
      obtain ⟨r, s'⟩ := k
      rw [hn, Node.recvRbcOutput_rbc2Outputs _ (das_rbc_activation_das_id hval _ _ h3)]
      split_ifs with hi
      · subst hi
        have := das_node_rbc2_outputs_correct hval r n s' x h
        simp only [rbcValue, h4, Option.bind_some] at this
        rw [this, h]
        rfl
      · exact h
    · rw [hn' _ e]
      exact h

/-- Induction principle for properties of a node that are preserved when RBC2 outputs are added,
and by the decision steps. -/
theorem das_node_decision_induction {P : Node → Prop} (h0 : P Node.init)
    (hgrow : ∀ s s' : Node, (∀ r, s'.decision r = s.decision r) →
      (∀ k x, s.rbc2Outputs.lookup k = some x → s'.rbc2Outputs.lookup k = some x) → P s → P s')
    (hdec : ∀ s : Node, P s → P s.decideAll) {st : (impl f).State}
    (hval : (impl f).sem.ValidState st) (n : ℕ) : P ((impl f).node st n) := by
  induction hval with
  | init => rw [node_init]; exact h0
  | step hv hstep ih =>
    rcases step_decision hstep n with h | h
    · exact hgrow _ _ h (step_rbc2_grow hv hstep n) ih
    · rw [h]
      exact hdec _ ih

end Mono

variable [ConsensusAssump]

/-! #### Decisions -/

omit [ConsensusValSerial] [AsksConfig] [TroConfig] in
/-- Port of `das_commit_implies_maybecommit` (`Das.v:974`): `CommitPre` implies
`MaybeCommitPre`, which is why a maybe-commit requires the round not to be committed. -/
theorem das_commit_implies_maybecommit {r : ℕ} {v : ConsensusVal} {s : Node}
    (h : s.CommitPre r v) : s.MaybeCommitPre r v := by
  rw [Node.commitPre_iff] at h
  rw [Node.maybeCommitPre_iff]
  refine ⟨is_quorum_superset h fun x hx => ?_, fun hw => ?_⟩
  · simp only [List.mem_filter, decide_eq_true_eq] at hx ⊢
    exact ⟨hx.1, by simp [hx.2]⟩
  · obtain ⟨n, h1, h2⟩ := quorum_weak_quorum_overlap h hw
    simp only [List.mem_filter, decide_eq_true_eq] at h1 h2
    exact h2.2.2 h1.2

omit [ConsensusValSerial] [ConsensusNodeAssump] [AsksConfig] [TroConfig] [ConsensusAssump] in
/-- Port of `das_maybecommit_weak_quorum` (`Das.v:999`). -/
theorem das_maybecommit_weak_quorum (f : ℕ) [StandardConfig f] {r : ℕ} {v : ConsensusVal}
    {s : Node} (h : s.MaybeCommitPre r v) :
    IsWeakQuorum (participants.filter fun n => decide (s.rbc2Outputs.lookup (r, n) = some v)) := by
  rw [Node.maybeCommitPre_iff] at h
  obtain ⟨h1, h2⟩ := h
  refine (quorum_split_weak_quorum f _ _ (is_quorum_superset h1 fun x hx => ?_)).resolve_left h2
  simp only [List.mem_filter, decide_eq_true_eq, List.mem_append] at hx ⊢
  by_cases hv : s.rbc2Outputs.lookup (r, x) = some v
  · exact .inr ⟨hx.1, hv⟩
  · exact .inl ⟨hx.1, hx.2, hv⟩

section Global

variable {f : ℕ} [StandardConfig f]

omit [ConsensusAssump] in
/-- Port of `das_maybecommit_weak_quorum'` (`Das.v:1026`). -/
theorem das_maybecommit_weak_quorum' {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    (r nid : ℕ) (v : ConsensusVal)
    (h : ((impl f).node st nid).decision r = .maybeCommitted v) :
    IsWeakQuorum (participants.filter fun n =>
      decide (((impl f).node st nid).rbc2Outputs.lookup (r, n) = some v)) := by
  revert h
  refine das_node_decision_induction (P := fun s => s.decision r = .maybeCommitted v →
    IsWeakQuorum (participants.filter fun n => decide (s.rbc2Outputs.lookup (r, n) = some v)))
    ?_ ?_ ?_ hval nid
  · simp [Node.init, Node.decision]
  · intro s s' hd hg hP h
    rw [hd] at h
    refine is_weak_quorum_superset (hP h) fun x hx => ?_
    simp only [List.mem_filter, decide_eq_true_eq] at hx ⊢
    exact ⟨hx.1, hg _ _ hx.2⟩
  · intro s hP h
    rcases s.decideAll_decision_cases r with e | ⟨w, -, e⟩ | ⟨w, h1, -, e⟩ | ⟨-, e⟩ <;>
      rw [e] at h
    · simpa using hP h
    · cases h
    · cases h
      simpa using das_maybecommit_weak_quorum f h1
    · cases h

end Global

omit [ConsensusValSerial] [AsksConfig] [TroConfig] in
/-- Port of `das_commit_implies_maybecommit'` (`Das.v:1057`). -/
theorem das_commit_implies_maybecommit' (f : ℕ) [StandardConfig f] {r : ℕ} {v v' : ConsensusVal}
    {s : Node} (h1 : s.CommitPre r v) (h2 : s.MaybeCommitPre r v') : v = v' := by
  rw [Node.commitPre_iff] at h1
  obtain ⟨n, hn1, hn2⟩ := quorum_weak_quorum_overlap h1 (das_maybecommit_weak_quorum f h2)
  simp only [List.mem_filter, decide_eq_true_eq] at hn1 hn2
  rw [hn1.2] at hn2
  exact Option.some.inj hn2.2

omit [ConsensusValSerial] [AsksConfig] [TroConfig] in
/-- Port of `das_commit_implies_commit` (`Das.v:1073`). -/
theorem das_commit_implies_commit {r : ℕ} {v v' : ConsensusVal} {s : Node}
    (h1 : s.CommitPre r v) (h2 : s.CommitPre r v') : v = v' := by
  rw [Node.commitPre_iff] at h1 h2
  obtain ⟨n, hn1, hn2, -⟩ := quorum_overlap_exists_honest h1 h2
  simp only [List.mem_filter, decide_eq_true_eq] at hn1 hn2
  rw [hn1.2] at hn2
  exact Option.some.inj hn2.2

section Global

variable {f : ℕ} [StandardConfig f]

omit [ConsensusAssump] in
/-- Port of `das_committed_prop` (`Das.v:1088`). -/
theorem das_committed_prop {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    (r nid : ℕ) (v : ConsensusVal) (h : ((impl f).node st nid).decision r = .committed v) :
    ((impl f).node st nid).CommitPre r v := by
  revert h
  refine das_node_decision_induction
    (P := fun s => s.decision r = .committed v → s.CommitPre r v) ?_ ?_ ?_ hval nid
  · simp [Node.init, Node.decision]
  · intro s s' hd hg hP h
    rw [hd] at h
    have := hP h
    rw [Node.commitPre_iff] at this ⊢
    refine is_quorum_superset this fun x hx => ?_
    simp only [List.mem_filter, decide_eq_true_eq] at hx ⊢
    exact ⟨hx.1, hg _ _ hx.2⟩
  · intro s hP h
    rcases s.decideAll_decision_cases r with e | ⟨w, h1, e⟩ | ⟨w, -, -, e⟩ | ⟨-, e⟩ <;>
      rw [e] at h
    · rw [Node.commitPre_iff] at hP ⊢
      simpa using hP h
    · cases h
      rw [Node.commitPre_iff] at h1 ⊢
      simpa using h1
    · cases h
    · cases h

omit [ConsensusAssump] in
/-- Port of `das_maybecommitted_prop` (`Das.v:1110`). -/
theorem das_maybecommitted_prop {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    (r nid : ℕ) (v : ConsensusVal) (h : ((impl f).node st nid).decision r = .maybeCommitted v) :
    ∃ q, IsQuorum q ∧ (∀ n ∈ q, ((impl f).node st nid).rbc2Outputs.lookup (r, n) ≠ none) ∧
      ¬ IsWeakQuorum (q.filter fun n =>
        decide (((impl f).node st nid).rbc2Outputs.lookup (r, n) ≠ none ∧
          ((impl f).node st nid).rbc2Outputs.lookup (r, n) ≠ some v)) := by
  revert h
  refine das_node_decision_induction (P := fun s => s.decision r = .maybeCommitted v →
    ∃ q, IsQuorum q ∧ (∀ n ∈ q, s.rbc2Outputs.lookup (r, n) ≠ none) ∧
      ¬ IsWeakQuorum (q.filter fun n =>
        decide (s.rbc2Outputs.lookup (r, n) ≠ none ∧ s.rbc2Outputs.lookup (r, n) ≠ some v)))
    ?_ ?_ ?_ hval nid
  · simp [Node.init, Node.decision]
  · intro s s' hd hg hP h
    rw [hd] at h
    obtain ⟨q, hq, hq1, hq2⟩ := hP h
    have heq : ∀ n ∈ q, s'.rbc2Outputs.lookup (r, n) = s.rbc2Outputs.lookup (r, n) := by
      intro n hn
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (hq1 n hn)
      rw [hx, hg _ _ hx]
    refine ⟨q, hq, fun n hn => by rw [heq n hn]; exact hq1 n hn, fun hw => hq2 ?_⟩
    refine is_weak_quorum_superset hw fun x hx => ?_
    simp only [List.mem_filter, decide_eq_true_eq] at hx ⊢
    rw [heq x hx.1] at hx
    exact hx
  · intro s hP h
    rcases s.decideAll_decision_cases r with e | ⟨w, -, e⟩ | ⟨w, h1, -, e⟩ | ⟨-, e⟩ <;>
      rw [e] at h
    · simpa using hP h
    · cases h
    · cases h
      rw [Node.maybeCommitPre_iff] at h1
      refine ⟨_, h1.1, fun n hn => ?_, fun hw => h1.2 ?_⟩
      · simp only [List.mem_filter, decide_eq_true_eq] at hn
        simpa using hn.2
      · refine is_weak_quorum_superset hw fun x hx => ?_
        simp only [List.mem_filter, decide_eq_true_eq, Node.decideAll_rbc2Outputs] at hx ⊢
        exact ⟨hx.1.1, hx.2⟩
    · cases h

end Global

omit [ConsensusValSerial] [ConsensusNodeAssump] [AsksConfig] [TroConfig] [ConsensusAssump] in
/-- Port of `das_maybecommitted_uniq_1` (`Das.v:1170`). -/
theorem das_maybecommitted_uniq_1 (f : ℕ) [StandardConfig f] {r : ℕ} {v v' : ConsensusVal}
    {s : Node} (h1 : s.MaybeCommitPre r v) (h2 : s.MaybeCommitPre r v') : v = v' := by
  have hw := das_maybecommit_weak_quorum f h1
  rw [Node.maybeCommitPre_iff] at h2
  by_contra hne
  refine h2.2 (is_weak_quorum_superset hw fun x hx => ?_)
  simp only [List.mem_filter, decide_eq_true_eq] at hx ⊢
  exact ⟨hx.1, by simp [hx.2], by simp [hx.2, hne]⟩

section Global

variable {f : ℕ} [StandardConfig f]

omit [ConsensusAssump] in
/-- Port of `das_maybecommitted_uniq_2` (`Das.v:1188`). -/
theorem das_maybecommitted_uniq_2 {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {r nid : ℕ} {v v' : ConsensusVal}
    (h1 : ((impl f).node st nid).decision r = .maybeCommitted v)
    (h2 : ((impl f).node st nid).MaybeCommitPre r v') : v = v' := by
  have hw := das_maybecommit_weak_quorum' hval r nid v h1
  rw [Node.maybeCommitPre_iff] at h2
  by_contra hne
  refine h2.2 (is_weak_quorum_superset hw fun x hx => ?_)
  simp only [List.mem_filter, decide_eq_true_eq] at hx ⊢
  exact ⟨hx.1, by simp [hx.2], by simp [hx.2, hne]⟩

/-- Port of `das_maybecommitted_uniq_3` (`Das.v:1208`). -/
theorem das_maybecommitted_uniq_3 {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {r nid : ℕ} {v v' : ConsensusVal}
    (h1 : ((impl f).node st nid).decision r = .maybeCommitted v)
    (h2 : ((impl f).node st nid).CommitPre r v') : v = v' := by
  have hw := das_maybecommit_weak_quorum' hval r nid v h1
  rw [Node.commitPre_iff] at h2
  obtain ⟨n, hn1, hn2⟩ := quorum_weak_quorum_overlap h2 hw
  simp only [List.mem_filter, decide_eq_true_eq] at hn1 hn2
  rw [hn1.2] at hn2
  exact (Option.some.inj hn2.2).symm

/-- Port of `das_uncommitted_prop` (`Das.v:1229`). -/
theorem das_uncommitted_prop {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    (r nid : ℕ) (h : ((impl f).node st nid).decision r = .uncommitted) :
    IsQuorum (participants.filter fun n =>
      decide (((impl f).node st nid).rbc2Outputs.lookup (r, n) ≠ none)) ∧
    ∀ v, IsWeakQuorum (participants.filter fun n =>
      decide (((impl f).node st nid).rbc2Outputs.lookup (r, n) ≠ none ∧
        ((impl f).node st nid).rbc2Outputs.lookup (r, n) ≠ some v)) := by
  revert h
  refine das_node_decision_induction (P := fun s => s.decision r = .uncommitted →
    IsQuorum (participants.filter fun n => decide (s.rbc2Outputs.lookup (r, n) ≠ none)) ∧
    ∀ v, IsWeakQuorum (participants.filter fun n =>
      decide (s.rbc2Outputs.lookup (r, n) ≠ none ∧ s.rbc2Outputs.lookup (r, n) ≠ some v)))
    ?_ ?_ ?_ hval nid
  · simp [Node.init, Node.decision]
  · intro s s' hd hg hP h
    rw [hd] at h
    obtain ⟨hq, hw⟩ := hP h
    refine ⟨is_quorum_superset hq fun x hx => ?_, fun v => is_weak_quorum_superset (hw v)
      fun x hx => ?_⟩
    · simp only [List.mem_filter, decide_eq_true_eq] at hx ⊢
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hx.2
      exact ⟨hx.1, by simp [hg _ _ hy]⟩
    · simp only [List.mem_filter, decide_eq_true_eq] at hx ⊢
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hx.2.1
      rw [hy] at hx
      exact ⟨hx.1, by simp [hg _ _ hy], by rw [hg _ _ hy]; exact hx.2.2⟩
  · intro s hP h
    rcases s.decideAll_decision_cases r with e | ⟨w, -, e⟩ | ⟨w, -, -, e⟩ | ⟨h1, e⟩ <;>
      rw [e] at h
    · simpa using hP h
    · cases h
    · cases h
    · rw [Node.uncommittedPre_iff] at h1
      simp only [Node.decideAll_rbc2Outputs]
      refine ⟨h1.1, fun v => ?_⟩
      by_cases hex : ∃ n ∈ participants, s.rbc2Outputs.lookup (r, n) = some v
      · obtain ⟨n, hn, hv⟩ := hex
        exact h1.2 n hn v hv
      · simp only [not_exists, not_and] at hex
        refine is_weak_quorum_superset (quorum_is_weak_quorum h1.1) fun x hx => ?_
        simp only [List.mem_filter, decide_eq_true_eq] at hx ⊢
        exact ⟨hx.1, hx.2, hex x hx.1⟩

end Global

omit [ConsensusValSerial] [AsksConfig] [TroConfig] in
/-- Port of `das_uncommitted_no_maybecommit` (`Das.v:1289`). -/
theorem das_uncommitted_no_maybecommit (f : ℕ) [StandardConfig f] {r : ℕ} {v : ConsensusVal}
    {s : Node} (h : s.UncommittedPre r) : ¬ s.MaybeCommitPre r v := by
  intro h2
  obtain ⟨x, hx, -⟩ := weak_quorum_exists_honest (das_maybecommit_weak_quorum f h2)
  simp only [List.mem_filter, decide_eq_true_eq] at hx
  rw [Node.uncommittedPre_iff] at h
  rw [Node.maybeCommitPre_iff] at h2
  exact h2.2 (h.2 x hx.1 v hx.2)

omit [ConsensusValSerial] [AsksConfig] [TroConfig] in
/-- Port of `das_uncommitted_no_commit` (`Das.v:1314`). -/
theorem das_uncommitted_no_commit {r : ℕ} {v : ConsensusVal} {s : Node}
    (h : s.UncommittedPre r) : ¬ s.CommitPre r v := by
  intro h2
  rw [Node.commitPre_iff] at h2
  rw [Node.uncommittedPre_iff] at h
  obtain ⟨x, hx, -⟩ := quorum_exists_honest h2
  simp only [List.mem_filter, decide_eq_true_eq] at hx
  obtain ⟨y, hy1, hy2⟩ := quorum_weak_quorum_overlap h2 (h.2 x hx.1 v hx.2)
  simp only [List.mem_filter, decide_eq_true_eq] at hy1 hy2
  exact hy2.2.2 hy1.2

section Global

variable {f : ℕ} [StandardConfig f]

/-- Port of `das_uncommitted_no_maybecommit'` (`Das.v:1337`). -/
theorem das_uncommitted_no_maybecommit' {st : (impl f).State}
    (hval : (impl f).sem.ValidState st) (r nid : ℕ) (v : ConsensusVal)
    (h : ((impl f).node st nid).decision r = .uncommitted) :
    ¬ ((impl f).node st nid).MaybeCommitPre r v := by
  intro h2
  rw [Node.maybeCommitPre_iff] at h2
  exact h2.2 ((das_uncommitted_prop hval r nid h).2 v)

/-- Port of `das_uncommitted_no_commit'` (`Das.v:1358`). -/
theorem das_uncommitted_no_commit' {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    (r nid : ℕ) (v : ConsensusVal) (h : ((impl f).node st nid).decision r = .uncommitted) :
    ¬ ((impl f).node st nid).CommitPre r v := by
  intro h2
  rw [Node.commitPre_iff] at h2
  obtain ⟨x, hx1, hx2⟩ := quorum_weak_quorum_overlap h2 ((das_uncommitted_prop hval r nid h).2 v)
  simp only [List.mem_filter, decide_eq_true_eq] at hx1 hx2
  exact hx2.2.2 hx1.2

omit [ConsensusAssump] in
/-- Port of `das_undecided_mono` (`Das.v:1377`). -/
theorem das_undecided_mono {st st' : (impl f).State} (hreach : (impl f).sem.Reachable st st')
    (r nid : ℕ) (h : ((impl f).node st nid).decision r ≠ .undecided) :
    ((impl f).node st' nid).decision r ≠ .undecided := by
  induction hreach with
  | refl => exact h
  | tail _ hstep ih =>
    rcases step_decision hstep nid with e | e
    · rw [e]
      exact ih
    · rw [e]
      rcases Node.decideAll_decision_cases _ r with e' | ⟨w, -, e'⟩ | ⟨w, -, -, e'⟩ | ⟨-, e'⟩ <;>
        rw [e'] <;> simp [ih]

/-- Port of `das_committed_mono` (`Das.v:1391`). -/
theorem das_committed_mono {st st' : (impl f).State} (hval : (impl f).sem.ValidState st)
    (hreach : (impl f).sem.Reachable st st') (r nid : ℕ) (v : ConsensusVal)
    (h : ((impl f).node st nid).decision r = .committed v) :
    ((impl f).node st' nid).decision r = .committed v := by
  induction hreach with
  | refl => exact h
  | @tail s1 s2 hreach hstep ih =>
    have hv1 := valid_reach_valid hval hreach
    rcases step_decision hstep nid with e | e
    · rw [e]
      exact ih
    · rw [e]
      rcases Node.decideAll_decision_cases _ r with
        e' | ⟨w, h1, e'⟩ | ⟨w, h1, h2, e'⟩ | ⟨h1, e'⟩ <;> rw [e']
      · exact ih
      · rw [das_commit_implies_commit h1 (das_committed_prop hv1 r nid v ih)]
      · rw [← das_commit_implies_maybecommit' f (das_committed_prop hv1 r nid v ih) h1] at h2
        exact absurd ih h2
      · exact absurd (das_committed_prop hv1 r nid v ih) (das_uncommitted_no_commit h1)

/-- Port of `das_committed_maybecommitted` (`Das.v:1417`). -/
theorem das_committed_maybecommitted {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    (r nid nid' : ℕ) (v : ConsensusVal) (h : ((impl f).node st nid).decision r = .committed v) :
    ((impl f).node st nid').decision r = .undecided ∨
      ((impl f).node st nid').decision r = .committed v ∨
      ((impl f).node st nid').decision r = .maybeCommitted v := by
  have hc := das_committed_prop hval r nid v h
  rw [Node.commitPre_iff] at hc
  -- two nodes agree on the RBC2 outputs they both received
  have hagree : ∀ x a b, ((impl f).node st nid).rbc2Outputs.lookup (r, x) = some a →
      ((impl f).node st nid').rbc2Outputs.lookup (r, x) = some b → a = b := by
    intro x a b ha hb
    have := (das_node_rbc2_outputs_correct hval r nid x a ha).symm.trans
      (das_node_rbc2_outputs_correct hval r nid' x b hb)
    exact Option.some.inj this
  rcases hd : ((impl f).node st nid').decision r with _ | _ | w | w
  · exact .inl rfl
  · exfalso
    obtain ⟨x, hx1, hx2⟩ :=
      quorum_weak_quorum_overlap hc ((das_uncommitted_prop hval r nid' hd).2 v)
    simp only [List.mem_filter, decide_eq_true_eq] at hx1 hx2
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hx2.2.1
    rw [hy] at hx2
    exact hx2.2.2 (by rw [hagree x v y hx1.2 hy])
  · obtain ⟨x, hx1, hx2⟩ :=
      quorum_weak_quorum_overlap hc (das_maybecommit_weak_quorum' hval r nid' w hd)
    simp only [List.mem_filter, decide_eq_true_eq] at hx1 hx2
    rw [hagree x v w hx1.2 hx2.2]
    exact .inr (.inr rfl)
  · have hc' := das_committed_prop hval r nid' w hd
    rw [Node.commitPre_iff] at hc'
    obtain ⟨x, hx1, hx2, -⟩ := quorum_overlap_exists_honest hc hc'
    simp only [List.mem_filter, decide_eq_true_eq] at hx1 hx2
    rw [hagree x v w hx1.2 hx2.2]
    exact .inr (.inl rfl)

end Global

end DasProps

/-! ### The fast choice -/

section FastInv

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [AsksConfig] [TroConfig] {f : ℕ} [StandardConfig f]

omit [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
theorem decodeActivated_input (q : ByteString) : decodeActivated (0 :: 1 :: q) = none := by
  simp [decodeActivated, Serialize.decodeNat]

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
theorem decodeActivated_encodeInput (v : ConsensusVal) :
    decodeActivated (encodeInput v) = none := decodeActivated_input _

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
theorem decodeActivated_encodeSupport (l : List (ℕ × ConsensusVal)) :
    decodeActivated (encodeSupport l) = none := by
  simp [encodeSupport, decodeActivated, Serialize.decodeNat]

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
theorem decodeActivated_encodeEarly (o : Option ConsensusVal) (l : List (ℕ × ConsensusVal)) :
    decodeActivated (encodeEarly o l) = none := by
  cases o <;> simp [encodeEarly, decodeActivated, Serialize.decodeNat]

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
theorem decodeActivated_encodeVote (o : Option ConsensusVal) :
    decodeActivated (encodeVote o) = none := by
  cases o <;> simp [encodeVote, decodeActivated, Serialize.decodeNat]

/-- The messages of `J`: a send by an honest node broadcasts `<Activated, r>` for the newly
activated rounds, its input, its support for received inputs and its vote, and byzantine nodes send
anything. -/
theorem step_sent {st st' : (impl f).State} (h : (impl f).sem.step st st') :
    ∀ msg ∈ st'.1.1.sent, msg ∈ st.1.1.sent ∨ nodeIsByz msg.1 = true ∨
      (∃ r ∈ ((impl f).node st msg.1).activate.2, msg.2 = encodeActivated r ∧
        (impl f).node st' msg.1 = (((impl f).node st msg.1).activate.1.fastSend msg.1).1) ∨
      (∃ v, ((impl f).node st msg.1).proposal = some v ∧ msg.2 = encodeInput v) ∨
      (∃ l, msg.2 = encodeSupport l) ∨
      (∃ o, ((impl f).node st' msg.1).fast.vote = some o ∧ msg.2 = encodeVote o) ∨
      (∃ v, ((impl f).node st' msg.1).fast.lock.cand = some v ∧
        (msg.2 = encodeCand v ∨
         (msg.2 = encodeCandBallot ∧ ∃ b, ((impl f).node st' msg.1).fast.grp.ballot = some b ∧ b.2 = v) ∨
         (msg.2 = encodeCandVote ∧ ((impl f).node st' msg.1).fast.vote = some (some v)))) ∨
      (∃ o, ((impl f).node st' msg.1).fast.lock.mark = some o ∧
        (msg.2 = encodeMark o ∨
         (∃ v, o = some v ∧ ((impl f).node st' msg.1).fast.lock.cand = some v ∧ msg.2 = encodeMarkSelf))) ∨
      (∃ b, ((impl f).node st' msg.1).fast.grp.ballot = some b ∧
        ((impl f).node st' msg.1).fast.vote = some none ∧ msg.2 = encodeCast b) ∨
      (∃ o, ((impl f).node st' msg.1).fast.grp.state = some o ∧ msg.2 = encodeState o) ∨
      ∃ o l, ((impl f).node st' msg.1).fast.early.own = some o ∧
        (msg.2 = encodeEarly o l ∨
         (∃ v, o = some v ∧ (msg.1, v) ∈ ((impl f).node st msg.1).fast.inMsgs ∧
           msg.2 = encodeEarlySelf l)) := by
  intro msg hm
  cases h with
  | addValidVote | propose | «return» => exact .inl hm
  | ofLocal h he =>
    cases h with
    | base h =>
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
      cases h with
      | base h =>
        obtain ⟨e1, he1, rfl⟩ := List.mem_map.1 he0
        cases h with
        | localStep =>
          obtain ⟨e2, -, rfl⟩ := List.mem_map.1 he1
          exact .inl hm
        | asksAdversary =>
          obtain ⟨e2, -, rfl⟩ := List.mem_map.1 he1
          exact .inl hm
        | @send nid _ h1 h2 =>
          rw [List.mem_singleton.1 he1] at hm
          change msg ∈ ((impl f).send nid ((impl f).node st nid)).2.map (nid, ·) ++ st.1.1.sent
            at hm
          rcases List.mem_append.1 hm with hm | hm
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
            have hnode : (impl f).node ((impl f).lift st ((impl f).rbcBase.lift st.1 e1.1)) nid =
                (((impl f).node st nid).activate.1.fastSend nid).1 := by
              rw [List.mem_singleton.1 he1]
              change (impl f).base.node ((impl f).base.doSend nid st.1.1) nid = _
              rw [MvaImpl.node_doSend, ite_eq_left rfl]
              rfl
            rcases List.mem_append.1 hp with hp | hp
            · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
              exact .inr (.inr (.inl ⟨r, hr, rfl, hnode⟩))
            · rcases Node.mem_fastSend hp with (⟨v, hv, rfl⟩ | ⟨l, rfl⟩ | ⟨o, ho, rfl⟩) |
                (⟨v, hv, hcp⟩ | ⟨o, ho, hmp⟩) | ⟨b, hb, hv, rfl⟩ | (⟨o, ho, rfl⟩ | ⟨o, l, ho, hep⟩)
              · rw [(Node.activate_eq _).1] at hv
                exact .inr (.inr (.inr (.inl ⟨v, hv, rfl⟩)))
              · exact .inr (.inr (.inr (.inr (.inl ⟨l, rfl⟩))))
              · refine .inr (.inr (.inr (.inr (.inr (.inl ⟨o, ?_, rfl⟩)))))
                exact (congrArg (fun x : Node => x.fast.vote) hnode).trans ho
              · refine .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨v,
                  (congrArg (fun x : Node => x.fast.lock.cand) hnode).trans hv, ?_⟩))))))
                rcases hcp with rfl | ⟨rfl, b, hb, hbv⟩ | ⟨rfl, hvo⟩
                · exact .inl rfl
                · exact .inr (.inl ⟨rfl, b, (congrArg (fun x : Node => x.fast.grp.ballot) hnode).trans hb, hbv⟩)
                · exact .inr (.inr ⟨rfl, (congrArg (fun x : Node => x.fast.vote) hnode).trans hvo⟩)
              · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨o,
                  (congrArg (fun x : Node => x.fast.lock.mark) hnode).trans ho, ?_⟩)))))))
                rcases hmp with rfl | ⟨v, rfl, hvc, rfl⟩
                · exact .inl rfl
                · exact .inr ⟨v, rfl, (congrArg (fun x : Node => x.fast.lock.cand) hnode).trans hvc, rfl⟩
              · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨b, ?_, ?_, rfl⟩))))))))
                · exact (congrArg (fun x : Node => x.fast.grp.ballot) hnode).trans hb
                · exact (congrArg (fun x : Node => x.fast.vote) hnode).trans hv
              · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨o, ?_, rfl⟩)))))))))
                exact (congrArg (fun x : Node => x.fast.grp.state) hnode).trans ho
              · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨o, l,
                  (congrArg (fun x : Node => x.fast.early.own) hnode).trans ho, ?_⟩)))))))))
                rcases hep with rfl | ⟨v, rfl, hin, rfl⟩
                · exact .inl rfl
                · rw [(Node.activate_eq _).1] at hin
                  exact .inr ⟨v, rfl, hin, rfl⟩
          · exact .inl hm
        | @byzSend nid _ _ h1 h2 =>
          rw [List.mem_singleton.1 he1] at hm
          rcases List.mem_cons.1 hm with rfl | hm
          · exact .inr (.inl h2)
          · exact .inl hm
        | _ => rw [List.mem_singleton.1 he1] at hm; exact .inl hm
      | rbcAdversary h =>
        cases h with
        | broadcastByz =>
          obtain ⟨e1, he1, rfl⟩ := List.mem_map.1 he0
          rw [List.mem_singleton.1 he1] at hm
          exact .inl hm
      | _ => rw [List.mem_singleton.1 he0] at hm; exact .inl hm
    | troAdversary h =>
      cases h with
      | inst h =>
        obtain ⟨e1, he1, rfl⟩ := List.mem_map.1 he
        obtain ⟨e2, -, rfl⟩ := List.mem_map.1 he1
        exact .inl hm
    | _ => rw [List.mem_singleton.1 he] at hm; exact .inl hm

theorem step_sent_mono {st st' : (impl f).State} (h : (impl f).sem.step st st') :
    st.1.1.sent ⊆ st'.1.1.sent := by
  intro msg hm
  cases h with
  | addValidVote | propose | «return» => exact hm
  | ofLocal h he =>
    cases h with
    | base h =>
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
      cases h with
      | base h =>
        obtain ⟨e1, he1, rfl⟩ := List.mem_map.1 he0
        cases h with
        | localStep =>
          obtain ⟨e2, -, rfl⟩ := List.mem_map.1 he1
          exact hm
        | asksAdversary =>
          obtain ⟨e2, -, rfl⟩ := List.mem_map.1 he1
          exact hm
        | @send nid _ h1 h2 =>
          rw [List.mem_singleton.1 he1]
          exact List.mem_append_right _ hm
        | @byzSend nid _ _ h1 h2 =>
          rw [List.mem_singleton.1 he1]
          exact List.mem_cons_of_mem _ hm
        | _ => rw [List.mem_singleton.1 he1]; exact hm
      | rbcAdversary h =>
        cases h with
        | broadcastByz =>
          obtain ⟨e1, he1, rfl⟩ := List.mem_map.1 he0
          rw [List.mem_singleton.1 he1]
          exact hm
      | _ => rw [List.mem_singleton.1 he0]; exact hm
    | troAdversary h =>
      cases h with
      | inst h =>
        obtain ⟨e1, he1, rfl⟩ := List.mem_map.1 he
        obtain ⟨e2, -, rfl⟩ := List.mem_map.1 he1
        exact hm
    | _ => rw [List.mem_singleton.1 he]; exact hm

/-- The state of the fast choice of a node changes only by deliveries and sends. -/
theorem step_fast {st st' : (impl f).State} (hstep : (impl f).sem.step st st') (n : ℕ) :
    ((impl f).node st' n).fast = ((impl f).node st n).fast ∨ (n ∈ participants ∧
      (((impl f).node st' n).fast = (((impl f).node st n).fastSend n).1.fast ∨
        ∃ msg ∈ st.1.1.sent, (impl f).node st' n = ((impl f).node st n).handleMsg msg)) := by
  cases step_cases hstep with
  | stutter hn | rbcActivate _ _ hn | rbcBroadcast _ _ hn | rbcByz _ _ _ hn
  | troActivate _ _ hn | troVote _ _ hn | troPropose _ _ hn | troAdversary _ hn =>
    rw [hn]
    exact .inl rfl
  | @act m _ _ _ h1 _ _ hn hn' _ _ _ hms =>
    by_cases e : n = m
    · subst e
      rcases hms with ⟨-, hF⟩ | h
      · refine .inr ⟨h1, .inl ?_⟩
        rw [hn]
        exact hF
      · exact .inr ⟨h1, .inr h⟩
    · rw [hn' _ e]
      exact .inl rfl
  | @addValidVote m _ _ _ hn hn' _ _ | @propose m _ _ _ hn hn' _ _ | @decide m _ _ hn hn' _ _
  | @«return» m _ _ _ _ hn hn' _ _ | @rbcDeliver m _ _ _ _ _ _ hn hn' _ _
  | @troDeliver m _ _ _ _ _ _ _ _ _ hn hn' _ _ =>
    refine .inl ?_
    by_cases e : n = m
    · subst e
      rw [hn]
      first
      | rfl
      | (split_ifs <;> rfl)
      | (obtain ⟨ds, e'⟩ := Node.decideAll_eq ((impl f).node st n)
         rw [e'])
      | (unfold Node.recvRbcOutput; split <;> (try split_ifs) <;> rfl)
    · rw [hn' _ e]

/-- The state of the lock of a node changes only by deliveries and sends. -/
theorem step_lock {st st' : (impl f).State} (hstep : (impl f).sem.step st st') (n : ℕ) :
    ((impl f).node st' n).fast.lock = ((impl f).node st n).fast.lock ∨ (n ∈ participants ∧
      ((((impl f).node st' n).fast = (((impl f).node st n).fastSend n).1.fast ∧
        ∃ mode, ((impl f).node st' n).fast.lock = (((impl f).node st n).fast.lock.send
          (((impl f).node st n).fastSend n).1.candInput mode
          (((impl f).node st n).troOutputs.lookup 0).isSome).1) ∨
        ∃ msg ∈ st.1.1.sent, (impl f).node st' n = ((impl f).node st n).handleMsg msg)) := by
  rcases step_fast hstep n with e1 | ⟨hn, e1 | ⟨msg, hm, e1⟩⟩
  · rw [e1]
    exact .inl rfl
  · exact .inr ⟨hn, .inl ⟨e1, _, by rw [e1]; exact (Node.fastSend_lock _ _).1⟩⟩
  · exact .inr ⟨hn, .inr ⟨msg, hm, e1⟩⟩

/-- The candidate, the mark, the locked value and the recorded messages of a node are kept. -/
theorem step_lock_mono {st st' : (impl f).State} (hstep : (impl f).sem.step st st') (n : ℕ) :
    (∀ v, ((impl f).node st n).fast.lock.cand = some v →
      ((impl f).node st' n).fast.lock.cand = some v) ∧
    (∀ m, ((impl f).node st n).fast.lock.mark = some m →
      ((impl f).node st' n).fast.lock.mark = some m) ∧
    (∀ u, ((impl f).node st n).fast.lock.value = some u →
      ((impl f).node st' n).fast.lock.value = some u) ∧
    ((impl f).node st n).fast.lock.candMsgs ⊆ ((impl f).node st' n).fast.lock.candMsgs ∧
    ((impl f).node st n).fast.lock.markMsgs ⊆ ((impl f).node st' n).fast.lock.markMsgs ∧
    ((impl f).node st n).fast.lock.markPending ⊆ ((impl f).node st' n).fast.lock.markPending ∧
    ((impl f).node st n).fast.lock.candBallotPending ⊆ ((impl f).node st' n).fast.lock.candBallotPending ∧
    ((impl f).node st n).fast.lock.candVotePending ⊆ ((impl f).node st' n).fast.lock.candVotePending := by
  rcases step_lock hstep n with e1 | ⟨-, ⟨-, _, e1⟩ | ⟨msg, -, e1⟩⟩
  · rw [e1]
    exact ⟨fun _ h => h, fun _ h => h, fun _ h => h, List.Subset.refl _, List.Subset.refl _,
      List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
  · rw [e1]
    obtain ⟨f1, f2, -, -, f5, f6, f7⟩ := Lock.send_fields _ _ _ ((impl f).node st n).fast.lock
    exact ⟨fun _ h => Lock.send_cand_mono h, fun _ h => Lock.send_mark_mono h,
      fun _ h => Lock.send_value_mono h, by rw [f1], by rw [f2], by rw [f5], by rw [f6], by rw [f7]⟩
  · rw [e1]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := Node.handleMsg_lock_fields msg ((impl f).node st n)
    exact ⟨fun _ h => h1.trans h, fun _ h => h2.trans h, fun _ h => h3.trans h, h4, h5, h6, h7, h8⟩

/-- A choice, once made, is kept. -/
theorem step_pick_mono {st st' : (impl f).State} (hstep : (impl f).sem.step st st') {n : ℕ}
    {v : ConsensusVal} (h : ((impl f).node st n).fast.pick = some v) :
    ((impl f).node st' n).fast.pick = some v := by
  rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, -, e1⟩⟩
  · rw [e1]
    exact h
  · rw [e1]
    exact Node.fastSend_pick_mono h
  · rw [e1, (Node.handleMsg_fast _ _).1]
    exact h

/-- A vote, once cast, is kept. -/
theorem step_vote_mono {st st' : (impl f).State} (hstep : (impl f).sem.step st st') {n : ℕ}
    {o : Option ConsensusVal} (h : ((impl f).node st n).fast.vote = some o) :
    ((impl f).node st' n).fast.vote = some o := by
  rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, -, e1⟩⟩
  · rw [e1]
    exact h
  · rw [e1]
    exact Node.fastSend_vote_mono h
  · rw [e1, (Node.handleMsg_fast _ _).2.1]
    exact h

/-- The recorded votes are kept. -/
theorem step_voteMsgs_mono {st st' : (impl f).State} (hstep : (impl f).sem.step st st') (n : ℕ) :
    ((impl f).node st n).fast.voteMsgs ⊆ ((impl f).node st' n).fast.voteMsgs := by
  rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, -, e1⟩⟩
  · rw [e1]
  · rw [e1, (Node.fastSend_fast _ _).2.1]
  · rw [e1]
    exact (Node.handleMsg_fast _ _).2.2

/-- A new vote for a value is cast by a participant without the TRO output of round `0`. -/
theorem step_vote_new {st st' : (impl f).State} (hstep : (impl f).sem.step st st') {n : ℕ}
    {v : ConsensusVal} (h : ((impl f).node st' n).fast.vote = some (some v)) :
    ((impl f).node st n).fast.vote = some (some v) ∨ (n ∈ participants ∧
      ((impl f).node st n).fast.vote = none ∧ ((impl f).node st n).troOutputs.lookup 0 = none ∧
      v ∈ ((impl f).node st n).validVotes ∧
      ∃ j ∈ participants, (j, v) ∈ ((impl f).node st n).fast.inMsgs) := by
  rcases step_fast hstep n with e1 | ⟨hn, e1 | ⟨msg, -, e1⟩⟩
  · rw [e1] at h
    exact .inl h
  · rw [e1] at h
    exact (Node.fastSend_vote h).imp id fun h => ⟨hn, h⟩
  · rw [e1, (Node.handleMsg_fast _ _).2.1] at h
    exact .inl h

/-- Local invariants linking the first support to later votes, ballots and choices. -/
structure EarlyLocal (F : Fast) (votes : List ConsensusVal) : Prop where
  unique : (F.inMsgs.map Prod.fst).Nodup
  empty : F.supSent = [] → F.early.own = none
  own : ∀ v, F.early.own = some (some v) →
    v ∈ votes ∧ ∃ j, participants.head? = some j ∧ (j, v) ∈ F.inMsgs
  vote : ∀ v, F.early.own = some (some v) → ∀ w, F.vote = some (some w) → w = v
  ballot : ∀ v, F.early.own = some (some v) → ∀ b, F.grp.ballot = some b → b.2 = v
  pick : ∀ v, F.early.own = some (some v) → ∀ w, F.pick = some w →
    w = v ∨ IsWeakQuorum (F.early.voters fun o => !isVoteFor v o)
  pickVote : ∀ w, F.pick = some w → F.vote ≠ none
  ballotVote : ∀ b, F.grp.ballot = some b → F.vote = some none

namespace EarlyLocal

theorem mono {F : Fast} {vs ws : List ConsensusVal} (h : EarlyLocal F vs) (hm : vs ⊆ ws) :
    EarlyLocal F ws := by
  refine ⟨h.unique, h.empty, ?_, h.vote, h.ballot, h.pick, h.pickVote, h.ballotVote⟩
  exact fun v hv => ⟨hm (h.own v hv).1, (h.own v hv).2⟩

theorem sendInput {F : Fast} {vs : List ConsensusVal} (h : EarlyLocal F vs)
    (o : Option ConsensusVal) : EarlyLocal (F.sendInput o).1 vs := by
  rw [Fast.sendInput_fields]
  exact ⟨h.unique, h.empty, h.own, h.vote, h.ballot, h.pick, h.pickVote, h.ballotVote⟩

theorem fix {F : Fast} {vs : List ConsensusVal} (h : EarlyLocal F vs) (tro : Bool) :
    EarlyLocal (F.fix tro) vs := by
  unfold Fast.fix
  rw [Group.fix_fields]
  exact ⟨h.unique, h.empty, h.own, h.vote, h.ballot, h.pick, h.pickVote, h.ballotVote⟩

theorem lock {F : Fast} {vs : List ConsensusVal} (h : EarlyLocal F vs) (L : Lock) (w : ℕ) :
    EarlyLocal { F with lock := L, wait := w } vs := ⟨h.unique, h.empty, h.own, h.vote, h.ballot, h.pick, h.pickVote, h.ballotVote⟩

theorem choose {F : Fast} {vs : List ConsensusVal} (h : EarlyLocal F vs) (nid : ℕ) :
    EarlyLocal (F.choose nid vs) vs := by
  rw [Fast.choose_fields]
  refine ⟨h.unique, h.empty, h.own, h.vote, h.ballot, ?_, ?_, h.ballotVote⟩
  · intro v he w hp
    rcases Fast.choose_pick hp with hp | ⟨-, o, ho, hc⟩
    · exact h.pick v he w hp
    · unfold Fast.choiceE at hc
      rw [he] at hc
      dsimp only at hc
      split_ifs at hc with ha
      · refine .inr ?_
        rwa [isWeakQuorumB_eq, decide_eq_true_eq] at ha
      · exact .inl (Option.some.inj hc).symm
  · intro w hp
    rcases Fast.choose_pick hp with hp | ⟨-, o, ho, -⟩
    · exact h.pickVote w hp
    · rw [ho]
      simp

theorem transfer {F G : Fast} {vs : List ConsensusVal} (h : EarlyLocal F vs)
    (hu : (G.inMsgs.map Prod.fst).Nodup) (hi : F.inMsgs ⊆ G.inMsgs)
    (hs : G.supSent = F.supSent) (hv : G.vote = F.vote)
    (hb : G.grp.ballot = F.grp.ballot) (hp : G.pick = F.pick)
    (he : G.early.own = F.early.own) (hm : F.early.msgs ⊆ G.early.msgs) :
    EarlyLocal G vs := by
  refine ⟨hu, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    rw [he]
    exact h.empty (hs.symm.trans h0)
  · intro v h0
    rw [he] at h0
    obtain ⟨h1, j, h2, h3⟩ := h.own v h0
    exact ⟨h1, j, h2, hi h3⟩
  · intro v h0 w h1
    rw [he] at h0
    rw [hv] at h1
    exact h.vote v h0 w h1
  · intro v h0 b h1
    rw [he] at h0
    rw [hb] at h1
    exact h.ballot v h0 b h1
  · intro v h0 w h1
    rw [he] at h0
    rw [hp] at h1
    rcases h.pick v h0 w h1 with h2 | h2
    · exact .inl h2
    · refine .inr (is_weak_quorum_superset h2 fun j hj => ?_)
      obtain ⟨hj, o, ho, hp⟩ := Early.mem_voters.1 hj
      exact Early.mem_voters.2 ⟨hj, o, hm ho, hp⟩
  · intro w hw
    rw [hv]
    exact h.pickVote w (hp ▸ hw)
  · intro b h0
    rw [hv]
    exact h.ballotVote b (hb ▸ h0)

theorem recvInput {F : Fast} {vs : List ConsensusVal} (h : EarlyLocal F vs)
    (src : ℕ) (v : ConsensusVal) : EarlyLocal (F.recvInput src v) vs := by
  apply transfer h (Fast.recvInput_unique src v F h.unique)
  · unfold Fast.recvInput
    split_ifs
    · exact List.Subset.refl _
    · exact List.subset_append_left _ _
  all_goals unfold Fast.recvInput; split_ifs <;> first | rfl | exact List.Subset.refl _

theorem recv (F : Fast) (vs : List ConsensusVal) (h : EarlyLocal F vs)
    (n src : ℕ) (p : ByteString) : EarlyLocal (F.recv n src p) vs := by
  have hV : ∀ o, EarlyLocal (F.recvVote src o) vs := fun o => by
    unfold Fast.recvVote
    split_ifs <;> exact ⟨h.unique, h.empty, h.own, h.vote, h.ballot, h.pick, h.pickVote, h.ballotVote⟩
  have hRE : ∀ G : Fast, EarlyLocal G vs → EarlyLocal (G.resolveEarly src) vs := fun G hG => by
    obtain ⟨f1, -, -, f4, f5, f6, -, f8, -, -, f11, -, f13, -⟩ := Fast.resolveEarly_fields src G
    exact transfer hG (f1.symm ▸ hG.unique) (by rw [f1]) f4 f6 (by rw [f8]) f5 f11 f13
  have hRB : ∀ G : Fast, EarlyLocal G vs → EarlyLocal (G.resolveBallot src) vs := fun G hG => by
    obtain ⟨f1, -, -, f4, f5, f6, -, f8, -, f10, -⟩ := Fast.resolveBallot_fields src G
    exact transfer hG (f1.symm ▸ hG.unique) (by rw [f1]) f4 f6 f10 f5 (by rw [f8]) (by rw [f8])
  have hRV : ∀ G : Fast, EarlyLocal G vs → EarlyLocal (G.resolveVote src) vs := fun G hG => by
    obtain ⟨f1, -, -, f4, f5, f6, -, f8, f9, -⟩ := Fast.resolveVote_fields src G
    exact transfer hG (f1.symm ▸ hG.unique) (by rw [f1]) f4 f6 (by rw [f8]) f5 (by rw [f9]) (by rw [f9])
  unfold Fast.recv
  split
  · split
    · exact hRE _ (h.recvInput _ _)
    · exact h
  · exact ⟨h.unique, h.empty, h.own, h.vote, h.ballot, h.pick, h.pickVote, h.ballotVote⟩
  · exact hV _
  · split
    · exact hRV _ (hV _)
    · exact h
  · split
    · exact ⟨h.unique, h.empty, h.own, h.vote, h.ballot, h.pick, h.pickVote, h.ballotVote⟩
    · exact h
  · exact ⟨h.unique, h.empty, h.own, h.vote, h.ballot, h.pick, h.pickVote, h.ballotVote⟩
  · split
    · exact ⟨h.unique, h.empty, h.own, h.vote, h.ballot, h.pick, h.pickVote, h.ballotVote⟩
    · exact h
  · split
    · apply hRB
      unfold Fast.recvVote Group.recvBallot
      split_ifs <;> exact ⟨h.unique, h.empty, h.own, h.vote, h.ballot, h.pick, h.pickVote, h.ballotVote⟩
    · exact h
  · unfold Group.recvState
    split_ifs <;> exact ⟨h.unique, h.empty, h.own, h.vote, h.ballot, h.pick, h.pickVote, h.ballotVote⟩
  · apply hRB
    unfold Group.addCommitPending
    split_ifs <;> exact ⟨h.unique, h.empty, h.own, h.vote, h.ballot, h.pick, h.pickVote, h.ballotVote⟩
  · exact transfer h h.unique (List.Subset.refl _) rfl rfl rfl rfl
      (Early.recv_own _ _ _) (Early.recv_subset _ _ _)
  · split
    · split
      · exact transfer h h.unique (List.Subset.refl _) rfl rfl rfl rfl
          (Early.recv_own _ _ _) (Early.recv_subset _ _ _)
      · exact h
    · exact h
  · apply hRE
    exact transfer h h.unique (List.Subset.refl _) rfl rfl rfl rfl
      (Early.addSelfPending_fields _ _).1 (by rw [(Early.addSelfPending_fields _ _).2.1])
  · exact ⟨h.unique, h.empty, h.own, h.vote, h.ballot, h.pick, h.pickVote, h.ballotVote⟩
  · exact hRB _ ⟨h.unique, h.empty, h.own, h.vote, h.ballot, h.pick, h.pickVote, h.ballotVote⟩
  · exact hRV _ ⟨h.unique, h.empty, h.own, h.vote, h.ballot, h.pick, h.pickVote, h.ballotVote⟩
  · exact h

theorem handleMsg {s : Node} {vs : List ConsensusVal} (h : EarlyLocal s.fast vs)
    (msg : Message) : EarlyLocal (s.handleMsg msg).fast vs := by
  unfold Node.handleMsg
  split
  · exact h
  · exact recv _ _ h _ _ _

theorem sendSupport {F : Fast} {vs : List ConsensusVal} (h : EarlyLocal F vs) (nid : ℕ) :
    EarlyLocal (F.sendSupport nid vs).1 vs := by
  have hI : (F.sendSupport nid vs).1.inMsgs = F.inMsgs := by rw [Fast.sendSupport_fields]
  have hV : (F.sendSupport nid vs).1.vote = F.vote := by rw [Fast.sendSupport_fields]
  have hB : (F.sendSupport nid vs).1.grp.ballot = F.grp.ballot := by rw [Fast.sendSupport_fields]
  have hP : (F.sendSupport nid vs).1.pick = F.pick := by rw [Fast.sendSupport_fields]
  refine ⟨hI.symm ▸ h.unique, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hs
    unfold Fast.sendSupport at hs ⊢
    dsimp only at hs ⊢
    by_cases hc : (!((F.inMsgs.filter fun m => isValid vs m.2).isEmpty) && F.supSent.isEmpty &&
        (decide (2 ≤ (F.inMsgs.filter fun m => isValid vs m.2).length) || F.ready vs)) = true
    · simp only [hc, ite_true] at hs ⊢
      have hn := List.map_eq_nil_iff.1 hs
      simp [hn] at hc
    · simp only [hc, ite_false] at hs ⊢
      exact h.empty hs
  · intro v hv
    rcases Fast.sendSupport_early hv with hv | ⟨_, _, hValid, j, hj, hm⟩
    · obtain ⟨hValid, j, hj, hm⟩ := h.own v hv
      exact ⟨hValid, j, hj, hI.symm ▸ hm⟩
    · exact ⟨hValid, j, hj, hI.symm ▸ hm⟩
  · intro v hv w hw
    rw [hV] at hw
    rcases Fast.sendSupport_early hv with hv | ⟨_, hn, _⟩
    · exact h.vote v hv w hw
    · rw [hn] at hw
      cases hw
  · intro v hv b hb
    rw [hB] at hb
    rcases Fast.sendSupport_early hv with hv | ⟨_, hn, _⟩
    · exact h.ballot v hv b hb
    · have hb' := h.ballotVote b hb
      rw [hn] at hb'
      cases hb'
  · intro v hv w hw
    rw [hP] at hw
    rcases Fast.sendSupport_early hv with hv | ⟨_, hn, _⟩
    · rcases h.pick v hv w hw with he | hq
      · exact .inl he
      · refine .inr (is_weak_quorum_superset hq fun j hj => ?_)
        obtain ⟨hj, o, ho, hp⟩ := Early.mem_voters.1 hj
        exact Early.mem_voters.2 ⟨hj, o, by simpa only [Fast.sendSupport_early_msgs] using ho, hp⟩
    · exact False.elim (h.pickVote w hw hn)
  · intro w hw
    rw [hV]
    exact h.pickVote w (hP ▸ hw)
  · intro b hb
    rw [hV]
    exact h.ballotVote b (hB ▸ hb)

end EarlyLocal

namespace EarlyLocal

theorem castVote {F : Fast} {vs : List ConsensusVal} (h : EarlyLocal F vs)
    (nid : ℕ) (tro : Bool) : EarlyLocal (F.castVote nid vs tro).1 vs := by
  rw [Fast.castVote_fields]
  refine ⟨h.unique, h.empty, h.own, ?_, ?_, h.pick, ?_, ?_⟩
  · intro v he w hw
    obtain ⟨hv, j, hj, hm⟩ := h.own v he
    have hh := Fast.validInputs_head_of_input h.unique hm hj hv
    exact (Fast.castVote_preserves_head_value hh (h.vote v he) (h.ballot v he)).1 w hw
  · intro v he b hb
    obtain ⟨hv, j, hj, hm⟩ := h.own v he
    have hh := Fast.validInputs_head_of_input h.unique hm hj hv
    exact (Fast.castVote_preserves_head_value hh (h.vote v he) (h.ballot v he)).2 b hb
  · intro w hw
    have hn := h.pickVote w hw
    obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 hn
    change (F.castVote nid vs tro).1.vote ≠ none
    rw [Fast.castVote_mono ho]
    simp
  · intro b hb
    rcases Fast.castVote_ballot hb with hb | ⟨hb, -⟩
    · exact Fast.castVote_mono (h.ballotVote b hb)
    · exact hb

end EarlyLocal

namespace EarlyLocal

theorem support_own_mono {F : Fast} {vs : List ConsensusVal} (h : EarlyLocal F vs)
    {o : Option ConsensusVal} (he : F.early.own = some o) (nid : ℕ) :
    (F.sendSupport nid vs).1.early.own = some o := by
  have hs : F.supSent.isEmpty = false := by
    cases hsup : F.supSent with
    | nil => rw [h.empty hsup] at he; cases he
    | cons a l => rfl
  exact (Fast.sendSupport_early_mono hs).trans he

theorem fastSend {s : Node} (h : EarlyLocal s.fast s.validVotes) (nid : ℕ) :
    EarlyLocal (s.fastSend nid).1.fast s.validVotes := by
  unfold Node.fastSend
  dsimp only
  exact (((((h.fix _).choose nid).sendInput s.proposal).castVote nid _).sendSupport nid).lock _ _

end EarlyLocal

theorem das_earlyLocal {st : (impl f).State} (hval : (impl f).sem.ValidState st) :
    ∀ n, EarlyLocal ((impl f).node st n).fast ((impl f).node st n).validVotes := by
  induction hval with
  | init =>
    intro n
    rw [node_init]
    refine ⟨by simp [Node.init], fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [Node.init]
  | @step st st' hv hstep ih =>
    intro n
    have hm := das_valid_vote_mono (.single hstep) n
    rcases step_fast hstep n with he | ⟨-, he | ⟨msg, -, he⟩⟩
    · rw [he]
      exact (ih n).mono hm
    · rw [he]
      exact ((ih n).fastSend n).mono hm
    · have hlocal := (ih n).handleMsg msg
      have hefast := congrArg Node.fast he
      rw [hefast]
      exact hlocal.mono hm

theorem fastSend_early_pre (nid : ℕ) (s : Node) :
    (((s.fixed.choose nid s.validVotes).sendInput s.proposal).1.castVote nid s.validVotes
      (s.troOutputs.lookup 0).isSome).1.early = s.fast.early := by
  rw [Fast.castVote_fields]
  dsimp only
  rw [Fast.sendInput_fields]
  dsimp only
  rw [Fast.choose_fields]
  rfl

theorem fastSend_early_msgs (nid : ℕ) (s : Node) :
    (s.fastSend nid).1.fast.early.msgs = s.fast.early.msgs := by
  change (((((s.fixed.choose nid s.validVotes).sendInput s.proposal).1.castVote nid s.validVotes
    (s.troOutputs.lookup 0).isSome).1.sendSupport nid s.validVotes).1.early.msgs) = _
  rw [Fast.sendSupport_early_msgs, fastSend_early_pre]

theorem fastSend_early_selfPending (nid : ℕ) (s : Node) :
    (s.fastSend nid).1.fast.early.selfPending = s.fast.early.selfPending := by
  have h1 : ∀ (F : Fast), (F.sendSupport nid s.validVotes).1.early.selfPending = F.early.selfPending := fun F => by
    unfold Fast.sendSupport; dsimp only; split_ifs <;> rfl
  change (((((s.fixed.choose nid s.validVotes).sendInput s.proposal).1.castVote nid s.validVotes
    (s.troOutputs.lookup 0).isSome).1.sendSupport nid s.validVotes).1.early.selfPending) = _
  rw [h1, fastSend_early_pre]

theorem step_early_msgs_mono {st st' : (impl f).State} (hs : (impl f).sem.step st st') (n : ℕ) :
    ((impl f).node st n).fast.early.msgs ⊆ ((impl f).node st' n).fast.early.msgs := by
  rcases step_fast hs n with he | ⟨-, he | ⟨msg, -, he⟩⟩
  · rw [he]
  · rw [he, fastSend_early_msgs]
  · rw [he]
    exact (Node.handleMsg_early_fields msg _).2.1

theorem step_early_own_mono {st st' : (impl f).State} (hv : (impl f).sem.ValidState st)
    (hs : (impl f).sem.step st st') {n : ℕ} {o : Option ConsensusVal}
    (he : ((impl f).node st n).fast.early.own = some o) :
    ((impl f).node st' n).fast.early.own = some o := by
  rcases step_fast hs n with hF | ⟨-, hF | ⟨msg, -, hF⟩⟩
  · rwa [hF]
  · rw [hF]
    let s := (impl f).node st n
    have hp := ((((das_earlyLocal hv n).fix (s.troOutputs.lookup 0).isSome).choose n).sendInput s.proposal).castVote n
      (s.troOutputs.lookup 0).isSome
    change (((((s.fixed.choose n s.validVotes).sendInput s.proposal).1.castVote n s.validVotes
      (s.troOutputs.lookup 0).isSome).1.sendSupport n s.validVotes).1.early.own) = _
    apply hp.support_own_mono
    rwa [fastSend_early_pre]
  · rw [hF, (Node.handleMsg_early_fields _ _).1]
    exact he

theorem step_early_own_of_vote {st st' : (impl f).State} (hs : (impl f).sem.step st st')
    {n : ℕ} {v : ConsensusVal} (hv : ((impl f).node st n).fast.vote ≠ none)
    (he : ((impl f).node st' n).fast.early.own = some (some v)) :
    ((impl f).node st n).fast.early.own = some (some v) := by
  rcases step_fast hs n with hF | ⟨-, hF | ⟨msg, -, hF⟩⟩
  · rwa [hF] at he
  · rw [hF] at he
    let s := (impl f).node st n
    let B := (((s.fixed.choose n s.validVotes).sendInput s.proposal).1.castVote n s.validVotes
      (s.troOutputs.lookup 0).isSome).1
    change (B.sendSupport n s.validVotes).1.early.own = some (some v) at he
    rcases Fast.sendSupport_early he with he | ⟨-, hnone, -⟩
    · change (((s.fixed.choose n s.validVotes).sendInput s.proposal).1.castVote n s.validVotes
        (s.troOutputs.lookup 0).isSome).1.early.own = _ at he
      rwa [fastSend_early_pre] at he
    · obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 hv
      have hc : B.vote = some o := Fast.castVote_mono ((Node.sendInput_choose_vote n s).1.trans ho)
      rw [hc] at hnone
      cases hnone
  · rwa [hF, (Node.handleMsg_early_fields _ _).1] at he

/-- Honest inputs sent and recorded match the sender's proposal. -/
structure InputNetInv (st : (impl f).State) : Prop where
  sent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ q, msg.2 = 0 :: 1 :: q →
    ∃ v, ((impl f).node st msg.1).proposal = some v ∧ q = ConsensusValSerial.encode v
  recv : ∀ n, ∀ e ∈ ((impl f).node st n).fast.inMsgs, nodeIsByz e.1 = false →
    ((impl f).node st e.1).proposal = some e.2

theorem das_inputNetInv {st : (impl f).State} (hv : (impl f).sem.ValidState st) : InputNetInv st := by
  induction hv with
  | init =>
    refine ⟨fun msg hm => ?_, fun n e h => ?_⟩
    · simp [MvaImplWithRbcTro.sem, MvaImplWithRbcTro.init, MvaImplWithRBC.init, MvaImpl.init] at hm
    · simp [node_init, Node.init] at h
  | @step st st' _ hs ih =>
    have hpm : ∀ j v, ((impl f).node st j).proposal = some v →
        ((impl f).node st' j).proposal = some v := fun j v h => by
      rw [← das_propose_mono (.single hs) j (by simp [h])]; exact h
    refine ⟨fun msg hm hh q hq => ?_, fun n e h hh => ?_⟩
    · rcases step_sent hs msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, hp, he⟩ | ⟨l, he⟩ |
          ⟨o, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ | ⟨o, -, he⟩ | ⟨o, l, -, he⟩
      · obtain ⟨v, h1, h2⟩ := ih.sent msg hm hh q hq
        exact ⟨v, hpm _ _ h1, h2⟩
      · rw [hh] at hb; cases hb
      · have := decodeActivated_encodeActivated r
        rw [← he, hq, decodeActivated_input] at this; cases this
      · rw [hq] at he; simp only [encodeInput, List.cons.injEq, true_and] at he
        exact ⟨v, hpm _ _ hp, he⟩
      · rw [hq] at he; simp [encodeSupport] at he
      · rw [hq] at he; cases o <;> simp [encodeVote] at he
      · rcases he with he | ⟨he, -⟩ | ⟨he, -⟩ <;> rw [hq] at he <;>
          simp [encodeCand, encodeCandBallot, encodeCandVote] at he
      · rcases he with he | ⟨_, _, _, he⟩ <;> rw [hq] at he
        · cases o <;> simp [encodeMark] at he
        · simp [encodeMarkSelf] at he
      · rw [hq] at he; simp [encodeCast] at he
      · rw [hq] at he; cases o <;> simp [encodeState] at he
      · rcases he with he | ⟨_, _, _, he⟩ <;> rw [hq] at he
        · cases o <;> simp [encodeEarly] at he
        · simp [encodeEarlySelf] at he
    · have hold : e ∈ ((impl f).node st n).fast.inMsgs →
          ((impl f).node st' e.1).proposal = some e.2 := fun h => hpm _ _ (ih.recv n e h hh)
      rcases step_fast hs n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · rw [e1, (Node.fastSend_fast _ _).1] at h; exact hold h
      · rw [e1] at h
        rcases Node.handleMsg_inMsgs h with h | ⟨q, rfl, hd⟩
        · exact hold h
        · obtain ⟨v, h1, rfl⟩ := ih.sent _ hm hh q rfl
          rw [ConsensusValSerial.decode_encode] at hd; rw [← hd]
          exact hpm _ _ h1

/-- Honest first supports carry the retained early vote, including compact self-early references. -/
structure EarlyNetInv (st : (impl f).State) : Prop where
  sent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ o,
    Early.decodeVote msg.2 = some o → ((impl f).node st msg.1).fast.early.own = some o
  selfSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ q, msg.2 = 0 :: 13 :: q →
    ∃ v, ((impl f).node st msg.1).fast.early.own = some (some v) ∧
      ((impl f).node st msg.1).proposal = some v
  selfPend : ∀ n, ∀ j ∈ ((impl f).node st n).fast.early.selfPending, nodeIsByz j = false →
    ∃ v, ((impl f).node st j).fast.early.own = some (some v) ∧
      ((impl f).node st j).proposal = some v
  recv : ∀ n, ∀ e ∈ ((impl f).node st n).fast.early.msgs, nodeIsByz e.1 = false →
    ((impl f).node st e.1).fast.early.own = some e.2

theorem das_earlyNetInv {st : (impl f).State} (hv : (impl f).sem.ValidState st) : EarlyNetInv st := by
  induction hv with
  | init =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro msg hm
      simp [MvaImplWithRbcTro.sem, MvaImplWithRbcTro.init, MvaImplWithRBC.init, MvaImpl.init] at hm
    · intro msg hm
      simp [MvaImplWithRbcTro.sem, MvaImplWithRbcTro.init, MvaImplWithRBC.init, MvaImpl.init] at hm
    · intro n j hj; simp [node_init, Node.init] at hj
    · intro n e hm; simp [node_init, Node.init] at hm
  | @step st st' hv hs ih =>
    have I0 := das_inputNetInv hv
    have I1 := das_inputNetInv (hv.step hs)
    have hpm : ∀ j v, ((impl f).node st j).proposal = some v →
        ((impl f).node st' j).proposal = some v := fun j v h => by
      rw [← das_propose_mono (.single hs) j (by simp [h])]; exact h
    have hsp : ∀ n, ∀ j ∈ ((impl f).node st' n).fast.early.selfPending, nodeIsByz j = false →
        ∃ v, ((impl f).node st' j).fast.early.own = some (some v) ∧
          ((impl f).node st' j).proposal = some v := by
      intro n j hj hh
      have hold : j ∈ ((impl f).node st n).fast.early.selfPending →
          ∃ v, ((impl f).node st' j).fast.early.own = some (some v) ∧
            ((impl f).node st' j).proposal = some v := fun h0 =>
        let ⟨v, hv1, hv2⟩ := ih.selfPend n j h0 hh
        ⟨v, step_early_own_mono hv hs hv1, hpm j v hv2⟩
      rcases step_fast hs n with he | ⟨-, he | ⟨msg, hmsg, he⟩⟩
      · rw [he] at hj; exact hold hj
      · rw [he, fastSend_early_selfPending] at hj; exact hold hj
      · rw [he] at hj
        rcases Node.handleMsg_early_mem.2 j hj with hj | ⟨q, rfl⟩
        · exact hold hj
        · obtain ⟨v, hv1, hv2⟩ := ih.selfSent _ hmsg hh q rfl
          exact ⟨v, step_early_own_mono hv hs hv1, hpm j v hv2⟩
    refine ⟨?_, ?_, hsp, ?_⟩
    · intro msg hm hh o hd
      rcases step_sent hs msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | ⟨l, he⟩ |
          ⟨o', -, he⟩ | ⟨v, -, he⟩ | ⟨o', -, he⟩ | ⟨b, -, -, he⟩ | ⟨o', -, he⟩ | ⟨o', l, ho, he⟩
      · exact step_early_own_mono hv hs (ih.sent msg hm hh o hd)
      · rw [hh] at hb; cases hb
      · rw [he, Early.decodeVote_encodeActivated] at hd; cases hd
      · simp [he, Early.decodeVote, encodeInput] at hd
      · simp [he, Early.decodeVote, encodeSupport] at hd
      · cases o' <;> simp [he, Early.decodeVote, encodeVote] at hd
      · rcases he with he | ⟨he, -⟩ | ⟨he, -⟩ <;>
          simp [he, Early.decodeVote, encodeCand, encodeCandBallot, encodeCandVote] at hd
      · rcases he with he | ⟨_, _, _, he⟩
        · cases o' <;> simp [he, Early.decodeVote, encodeMark] at hd
        · simp [he, Early.decodeVote, encodeMarkSelf] at hd
      · simp [he, Early.decodeVote, encodeCast] at hd
      · cases o' <;> simp [he, Early.decodeVote, encodeState] at hd
      · rcases he with he | ⟨_, _, _, he⟩
        · rw [he, Early.decodeVote_encodeEarly] at hd; cases hd; exact ho
        · simp [he, Early.decodeVote, encodeEarlySelf] at hd
    · intro msg hm hh q hq
      rcases step_sent hs msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | ⟨l, he⟩ |
          ⟨o', -, he⟩ | ⟨v, -, he⟩ | ⟨o', -, he⟩ | ⟨b, -, -, he⟩ | ⟨o', -, he⟩ | ⟨o', l, ho, he⟩
      · obtain ⟨v, hv1, hv2⟩ := ih.selfSent msg hm hh q hq
        exact ⟨v, step_early_own_mono hv hs hv1, hpm _ _ hv2⟩
      · rw [hh] at hb; cases hb
      · have := decodeActivated_encodeActivated r
        rw [← he, hq] at this; simp [decodeActivated, Serialize.decodeNat] at this
      · rw [hq] at he; simp [encodeInput] at he
      · rw [hq] at he; simp [encodeSupport] at he
      · rw [hq] at he; cases o' <;> simp [encodeVote] at he
      · rcases he with he | ⟨he, -⟩ | ⟨he, -⟩ <;> rw [hq] at he <;>
          simp [encodeCand, encodeCandBallot, encodeCandVote] at he
      · rcases he with he | ⟨_, _, _, he⟩ <;> rw [hq] at he
        · cases o' <;> simp [encodeMark] at he
        · simp [encodeMarkSelf] at he
      · rw [hq] at he; simp [encodeCast] at he
      · rw [hq] at he; cases o' <;> simp [encodeState] at he
      · rcases he with he | ⟨v, rfl, hin, he⟩
        · rw [hq] at he; cases o' <;> simp [encodeEarly] at he
        · exact ⟨v, ho, hpm _ _ (I0.recv msg.1 (msg.1, v) hin hh)⟩
    · intro n e hm hh
      have hold : e ∈ ((impl f).node st n).fast.early.msgs →
          ((impl f).node st' e.1).fast.early.own = some e.2 :=
        fun hm => step_early_own_mono hv hs (ih.recv n e hm hh)
      rcases step_fast hs n with he | ⟨-, he | ⟨msg, hmsg, he⟩⟩
      · rw [he] at hm; exact hold hm
      · rw [he, fastSend_early_msgs] at hm; exact hold hm
      · rw [he] at hm
        rcases Node.handleMsg_early_mem.1 e hm with hm | ⟨q, rfl, he2⟩ |
            ⟨q, len, rest, v, rfl, hd, hvd, he2⟩ | ⟨v, he2, hp, hin⟩
        · exact hold hm
        · rw [he2]
          apply step_early_own_mono hv hs
          apply ih.sent _ hmsg hh none
          simp [Early.decodeVote]
        · rw [he2]
          apply step_early_own_mono hv hs
          apply ih.sent _ hmsg hh (some v)
          simp [Early.decodeVote, hd, hvd]
        · rw [← he] at hp hin
          obtain ⟨v', hv1, hv2⟩ := hsp n e.1 hp hh
          have hv3 := I1.recv n (e.1, v) hin hh
          have hveq : v' = v := Option.some.inj (hv2.symm.trans hv3)
          subst hveq
          rw [he2]
          exact hv1

/-- The early vote restricts future votes, ballots and choices. -/
structure EarlyInv (st : (impl f).State) : Prop where
  own : ∀ n v, ((impl f).node st n).fast.early.own = some (some v) →
    v ∈ ((impl f).node st n).validVotes ∧
      ∃ j ∈ participants, (j, v) ∈ ((impl f).node st n).fast.inMsgs
  vote : ∀ n v, ((impl f).node st n).fast.early.own = some (some v) →
    ∀ w, ((impl f).node st n).fast.vote = some (some w) → w = v
  ballot : ∀ n v, ((impl f).node st n).fast.early.own = some (some v) →
    ∀ b, ((impl f).node st n).fast.grp.ballot = some b → b.2 = v
  pick : ∀ n v, ((impl f).node st n).fast.early.own = some (some v) →
    ∀ w, ((impl f).node st n).fast.pick = some w →
      w = v ∨ IsWeakQuorum (((impl f).node st n).fast.early.voters fun o => !isVoteFor v o)
  recv : ∀ n, ∀ e ∈ ((impl f).node st n).fast.early.msgs, nodeIsByz e.1 = false →
    ((impl f).node st e.1).fast.early.own = some e.2

theorem das_earlyInv {st : (impl f).State} (hv : (impl f).sem.ValidState st) : EarlyInv st := by
  have L := das_earlyLocal hv
  refine ⟨?_, fun n => (L n).vote, fun n => (L n).ballot, fun n => (L n).pick,
    (das_earlyNetInv hv).recv⟩
  intro n v he
  obtain ⟨hvalid, j, hj, hm⟩ := (L n).own v he
  exact ⟨hvalid, j, List.mem_of_head? hj, hm⟩

variable (f) in
/-- The value `v` is the proposal of an honest node, or there is a byzantine participant, which may
have proposed it. -/
def FastProposed (st : (impl f).State) (v : ConsensusVal) : Prop :=
  (∃ j, nodeIsByz j = false ∧ ((impl f).node st j).proposal = some v) ∨
    ∃ j ∈ participants, nodeIsByz j = true

/-- Invariants of the fast choice. Honest nodes send their proposal as input and their vote as vote,
and the recorded inputs and votes of honest nodes are their proposals and votes. The value of a vote
or of a choice is a valid vote and has been proposed. A node chooses after it has voted, and if it
has voted for `w`, it chooses `w` unless a weak quorum has voted otherwise. -/
theorem _root_.Das.Fast.choiceE_spec {votes : List ConsensusVal} {F : Fast}
    {o : Option ConsensusVal} {v : ConsensusVal} (h : F.choiceE votes o = some v) :
    F.choice votes o = some v ∨ F.early.own = some (some v) := by
  cases he : F.early.own with
  | none => exact .inl (by simpa [Fast.choiceE, he] using h)
  | some o' =>
    cases o' with
    | none => exact .inl (by simpa [Fast.choiceE, he] using h)
    | some u =>
      by_cases ha : isWeakQuorumB (F.early.voters fun o' => !isVoteFor u o') = true
      · exact .inl (by simpa [Fast.choiceE, he, ha] using h)
      · have huv : u = v := Option.some.inj (by simpa [Fast.choiceE, he, ha] using h)
        subst u
        exact .inr rfl

structure FastInv (st : (impl f).State) : Prop where
  sent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ q, msg.2 = 0 :: 1 :: q →
    ∃ v, ((impl f).node st msg.1).proposal = some v ∧ q = ConsensusValSerial.encode v
  recv : ∀ n, ∀ e ∈ ((impl f).node st n).fast.inMsgs, nodeIsByz e.1 = false →
    ((impl f).node st e.1).proposal = some e.2
  blankSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → msg.2 = [0, 3] →
    ((impl f).node st msg.1).fast.vote = some none
  voteSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ q, msg.2 = 0 :: 4 :: q →
    ∃ v, ((impl f).node st msg.1).fast.vote = some (some v) ∧ q = ConsensusValSerial.encode v
  castSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ q, msg.2 = 0 :: 8 :: q →
    ((impl f).node st msg.1).fast.vote = some none
  voteRecv : ∀ n, ∀ e ∈ ((impl f).node st n).fast.voteMsgs, nodeIsByz e.1 = false →
    ((impl f).node st e.1).fast.vote = some e.2
  vote : ∀ n v, ((impl f).node st n).fast.vote = some (some v) →
    n ∈ participants ∧ v ∈ ((impl f).node st n).validVotes ∧ FastProposed f st v
  pick : ∀ n v, ((impl f).node st n).fast.pick = some v →
    n ∈ participants ∧ v ∈ ((impl f).node st n).validVotes ∧ FastProposed f st v
  pickVote : ∀ n v, ((impl f).node st n).fast.pick = some v →
    ∃ o, ((impl f).node st n).fast.vote = some o ∧
      ∀ w, o = some w → v = w ∨ ((impl f).node st n).fast.Against w

theorem das_fastInv {st : (impl f).State} (hval : (impl f).sem.ValidState st) : FastInv st := by
  induction hval with
  | init =>
    refine ⟨fun msg hm => ?_, fun n e h => ?_, fun msg hm => ?_, fun msg hm => ?_, fun msg hm => ?_,
      fun n e h => ?_, fun n v h => ?_, fun n v h => ?_, fun n v h => ?_⟩
    all_goals first
      | simp [MvaImplWithRbcTro.sem, MvaImplWithRbcTro.init, MvaImplWithRBC.init,
          MvaImpl.init] at hm
      | simp [node_init, Node.init] at h
  | @step st st' hv0 hstep ih =>
    have hpm : ∀ j v, ((impl f).node st j).proposal = some v →
        ((impl f).node st' j).proposal = some v := fun j v h => by
      rw [← das_propose_mono (.single hstep) j (by simp [h])]
      exact h
    have hfp : ∀ v, FastProposed f st v → FastProposed f st' v := fun v h =>
      h.imp (fun ⟨j, h1, h2⟩ => ⟨j, h1, hpm j v h2⟩) id
    have hvm := fun n => das_valid_vote_mono (.single hstep) n
    have hin : ∀ n v, (∃ j ∈ participants, (j, v) ∈ ((impl f).node st n).fast.inMsgs) →
        FastProposed f st' v := by
      rintro n v ⟨j, hj, h2⟩
      refine hfp v ?_
      cases hb : nodeIsByz j with
      | true => exact .inr ⟨j, hj, hb⟩
      | false => exact .inl ⟨j, hb, ih.recv n _ h2 hb⟩
    refine ⟨fun msg hm hh q hq => ?_, fun n e h hh => ?_, fun msg hm hh hq => ?_,
      fun msg hm hh q hq => ?_, fun msg hm hh q hq => ?_, fun n e h hh => ?_, fun n v h => ?_,
      fun n v h => ?_, fun n v h => ?_⟩
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, hv, he⟩ | ⟨l, he⟩ |
          ⟨o, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ | ⟨o, -, he⟩ | ⟨o, l, -, he⟩
      · obtain ⟨v, h1, h2⟩ := ih.sent msg hm hh q hq
        exact ⟨v, hpm _ _ h1, h2⟩
      · rw [hh] at hb
        cases hb
      · have := decodeActivated_encodeActivated r
        rw [← he, hq, decodeActivated_input] at this
        cases this
      · rw [hq] at he
        simp only [encodeInput, List.cons.injEq, true_and] at he
        exact ⟨v, hpm _ _ hv, he⟩
      · rw [hq] at he
        simp [encodeSupport] at he
      · rw [hq] at he
        cases o <;> simp [encodeVote] at he
      · rcases he with he | ⟨he, -⟩ | ⟨he, -⟩ <;> rw [hq] at he <;>
          simp [encodeCand, encodeCandBallot, encodeCandVote] at he
      · rcases he with he | ⟨_, _, _, he⟩ <;> rw [hq] at he
        · cases o <;> simp [encodeMark] at he
        · simp [encodeMarkSelf] at he
      · rw [hq] at he
        simp [encodeCast] at he
      · rw [hq] at he
        cases o <;> simp [encodeState] at he
      · rcases he with he | ⟨_, _, _, he⟩ <;> rw [hq] at he
        · cases o <;> simp [encodeEarly] at he
        · simp [encodeEarlySelf] at he
    · have hold : e ∈ ((impl f).node st n).fast.inMsgs →
          ((impl f).node st' e.1).proposal = some e.2 := fun h => hpm _ _ (ih.recv n e h hh)
      rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h
        exact hold h
      · rw [e1, (Node.fastSend_fast _ _).1] at h
        exact hold h
      · rw [e1] at h
        rcases Node.handleMsg_inMsgs h with h | ⟨q, rfl, hd⟩
        · exact hold h
        · obtain ⟨v, h1, rfl⟩ := ih.sent _ hm hh q rfl
          rw [ConsensusValSerial.decode_encode] at hd
          rw [← hd]
          exact hpm _ _ h1
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, hv, he⟩ | ⟨l, he⟩ |
          ⟨o, ho, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ | ⟨o, -, he⟩ | ⟨o, l, -, he⟩
      · exact step_vote_mono hstep (ih.blankSent msg hm hh hq)
      · rw [hh] at hb
        cases hb
      · have := decodeActivated_encodeActivated r
        rw [← he, hq, show ([0, 3] : ByteString) = encodeVote none from rfl,
          decodeActivated_encodeVote] at this
        cases this
      · rw [hq] at he
        simp [encodeInput] at he
      · rw [hq] at he
        simp [encodeSupport] at he
      · rw [hq] at he
        cases o with
        | none => exact ho
        | some v => simp [encodeVote] at he
      · rcases he with he | ⟨he, -⟩ | ⟨he, -⟩ <;> rw [hq] at he <;>
          simp [encodeCand, encodeCandBallot, encodeCandVote] at he
      · rcases he with he | ⟨_, _, _, he⟩ <;> rw [hq] at he
        · cases o <;> simp [encodeMark] at he
        · simp [encodeMarkSelf] at he
      · rw [hq] at he
        simp [encodeCast] at he
      · rw [hq] at he
        cases o <;> simp [encodeState] at he
      · rcases he with he | ⟨_, _, _, he⟩ <;> rw [hq] at he
        · cases o <;> simp [encodeEarly] at he
        · simp [encodeEarlySelf] at he
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, hv, he⟩ | ⟨l, he⟩ |
          ⟨o, ho, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ | ⟨o, -, he⟩ | ⟨o, l, -, he⟩
      · obtain ⟨v, h1, h2⟩ := ih.voteSent msg hm hh q hq
        exact ⟨v, step_vote_mono hstep h1, h2⟩
      · rw [hh] at hb
        cases hb
      · have := decodeActivated_encodeActivated r
        rw [← he, hq] at this
        simp [decodeActivated, Serialize.decodeNat] at this
      · rw [hq] at he
        simp [encodeInput] at he
      · rw [hq] at he
        simp [encodeSupport] at he
      · rw [hq] at he
        cases o with
        | none => simp [encodeVote] at he
        | some v =>
          simp only [encodeVote, List.cons.injEq, true_and] at he
          exact ⟨v, ho, he⟩
      · rcases he with he | ⟨he, -⟩ | ⟨he, -⟩ <;> rw [hq] at he <;>
          simp [encodeCand, encodeCandBallot, encodeCandVote] at he
      · rcases he with he | ⟨_, _, _, he⟩ <;> rw [hq] at he
        · cases o <;> simp [encodeMark] at he
        · simp [encodeMarkSelf] at he
      · rw [hq] at he
        simp [encodeCast] at he
      · rw [hq] at he
        cases o <;> simp [encodeState] at he
      · rcases he with he | ⟨_, _, _, he⟩ <;> rw [hq] at he
        · cases o <;> simp [encodeEarly] at he
        · simp [encodeEarlySelf] at he
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, hv, he⟩ | ⟨l, he⟩ |
          ⟨o, ho, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, hv, he⟩ | ⟨o, -, he⟩ | ⟨o, l, -, he⟩
      · exact step_vote_mono hstep (ih.castSent msg hm hh q hq)
      · rw [hh] at hb
        cases hb
      · have := decodeActivated_encodeActivated r
        rw [← he, hq] at this
        simp [decodeActivated, Serialize.decodeNat] at this
      · rw [hq] at he
        simp [encodeInput] at he
      · rw [hq] at he
        simp [encodeSupport] at he
      · rw [hq] at he
        cases o <;> simp [encodeVote] at he
      · rcases he with he | ⟨he, -⟩ | ⟨he, -⟩ <;> rw [hq] at he <;>
          simp [encodeCand, encodeCandBallot, encodeCandVote] at he
      · rcases he with he | ⟨_, _, _, he⟩ <;> rw [hq] at he
        · cases o <;> simp [encodeMark] at he
        · simp [encodeMarkSelf] at he
      · exact hv
      · rw [hq] at he
        cases o <;> simp [encodeState] at he
      · rcases he with he | ⟨_, _, _, he⟩ <;> rw [hq] at he
        · cases o <;> simp [encodeEarly] at he
        · simp [encodeEarlySelf] at he
    · have hold : e ∈ ((impl f).node st n).fast.voteMsgs →
          ((impl f).node st' e.1).fast.vote = some e.2 := fun h =>
        step_vote_mono hstep (ih.voteRecv n e h hh)
      rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h
        exact hold h
      · rw [e1, (Node.fastSend_fast _ _).2.1] at h
        exact hold h
      · rw [e1] at h
        rcases Node.handleMsg_voteMsgs h with h | ⟨rfl, hd⟩ | ⟨q, v, rfl, hd, hv⟩ | ⟨q, rfl, hd⟩
        · exact hold h
        · rw [hd]
          exact step_vote_mono hstep (ih.blankSent _ hm hh rfl)
        · obtain ⟨w, h1, rfl⟩ := ih.voteSent _ hm hh q rfl
          rw [ConsensusValSerial.decode_encode] at hd
          rw [hv, ← hd]
          exact step_vote_mono hstep h1
        · rw [hd]
          exact step_vote_mono hstep (ih.castSent _ hm hh q rfl)
    · rcases step_vote_new hstep h with h | ⟨h1, -, -, h2, h3⟩
      · obtain ⟨h1, h2, h3⟩ := ih.vote n v h
        exact ⟨h1, hvm n h2, hfp v h3⟩
      · exact ⟨h1, hvm n h2, hin n v h3⟩
    · have hold : ((impl f).node st n).fast.pick = some v → n ∈ participants ∧
          v ∈ ((impl f).node st' n).validVotes ∧ FastProposed f st' v := fun h =>
        ⟨(ih.pick n v h).1, hvm n (ih.pick n v h).2.1, hfp v (ih.pick n v h).2.2⟩
      rcases step_fast hstep n with e1 | ⟨hn, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h
        exact hold h
      · rw [e1] at h
        rcases Node.fastSend_pick h with h | ⟨-, o, ho, hc⟩
        · exact hold h
        · rcases Fast.choiceE_spec hc with hc | he
          · rcases (Fast.choice_spec hc).1 with rfl | ⟨h1, h2 | ⟨j, hj, h2⟩⟩
            · obtain ⟨-, h1, h2⟩ := ih.vote n v ho
              exact ⟨hn, hvm n h1, hfp v h2⟩
            · exact ⟨hn, hvm n h1, hin n v h2⟩
            · refine ⟨hn, hvm n h1, hfp v ?_⟩
              cases hb : nodeIsByz j with
              | true => exact .inr ⟨j, hj, hb⟩
              | false => exact (ih.vote j v (ih.voteRecv n _ h2 hb)).2.2
          · obtain ⟨h1, h2⟩ := (das_earlyInv hv0).own n v he
            exact ⟨hn, hvm n h1, hin n v h2⟩
      · rw [e1, (Node.handleMsg_fast _ _).1] at h
        exact hold h
    · have hold : (∃ o, ((impl f).node st n).fast.vote = some o ∧
            ∀ w, o = some w → v = w ∨ ((impl f).node st n).fast.Against w) →
          ∃ o, ((impl f).node st' n).fast.vote = some o ∧
            ∀ w, o = some w → v = w ∨ ((impl f).node st' n).fast.Against w :=
        fun ⟨o, h1, h2⟩ => ⟨o, step_vote_mono hstep h1, fun w hw =>
          (h2 w hw).imp id fun h => h.mono (step_voteMsgs_mono hstep n)⟩
      refine hold ?_
      rcases step_fast hstep n with e1 | ⟨hn, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h
        exact ih.pickVote n v h
      · rw [e1] at h
        rcases Node.fastSend_pick h with h | ⟨-, o, ho, hc⟩
        · exact ih.pickVote n v h
        · rcases Fast.choiceE_spec hc with hc | he
          · exact ⟨o, ho, (Fast.choice_spec hc).2⟩
          · refine ⟨o, ho, fun w hw => .inl ?_⟩
            exact ((das_earlyInv hv0).vote n v he w (hw ▸ ho)).symm
      · rw [e1, (Node.handleMsg_fast _ _).1] at h
        exact ih.pickVote n v h

/-! ### The group decision -/

/-- The state of the group decision of a node changes only by deliveries and sends. -/
theorem step_grp {st st' : (impl f).State} (hstep : (impl f).sem.step st st') (n : ℕ) :
    ((impl f).node st' n).fast.grp = ((impl f).node st n).fast.grp ∨ (n ∈ participants ∧
      (((impl f).node st' n).fast = (((impl f).node st n).fastSend n).1.fast ∨
        ∃ msg ∈ st.1.1.sent, (impl f).node st' n = ((impl f).node st n).handleMsg msg)) :=
  (step_fast hstep n).imp (fun h => by rw [h]) id

/-- Invariants of the group decision. Honest nodes send their ballot and their state, and the recorded
ballots and states of honest nodes are theirs. A ballot goes with a blank vote; its value is a valid vote
and has been proposed. A node commits only to its own ballot, which all members have cast, and it has made
no choice. A node makes its choice only if a quorum of nodes has voted for a value or cast a ballot of
which it is a member. -/
structure GroupInv (st : (impl f).State) : Prop where
  castSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ q, msg.2 = 0 :: 8 :: q →
    ∃ b, ((impl f).node st msg.1).fast.grp.ballot = some b ∧ q = encodeBallot b
  castRecv : ∀ n, ∀ e ∈ ((impl f).node st n).fast.grp.ballotMsgs, nodeIsByz e.1 = false →
    ((impl f).node st e.1).fast.grp.ballot = some e.2
  noneSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → msg.2 = [0, 9] →
    ((impl f).node st msg.1).fast.grp.state = some none
  commitSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → msg.2 = [0, 10] →
    ∃ b, ((impl f).node st msg.1).fast.grp.state = some (some b)
  commitPend : ∀ n, ∀ j ∈ ((impl f).node st n).fast.grp.commitPending, nodeIsByz j = false →
    ∃ b, ((impl f).node st j).fast.grp.state = some (some b)
  stateRecv : ∀ n, ∀ e ∈ ((impl f).node st n).fast.grp.stateMsgs, nodeIsByz e.1 = false →
    ((impl f).node st e.1).fast.grp.state = some e.2
  ballot : ∀ n b, ((impl f).node st n).fast.grp.ballot = some b →
    ((impl f).node st n).fast.vote = some none ∧ b.1.length ≤ participants.length ∧
      n ∈ participants ∧ b.2 ∈ ((impl f).node st n).validVotes ∧ FastProposed f st b.2
  commit : ∀ n b, ((impl f).node st n).fast.grp.state = some (some b) →
    ((impl f).node st n).fast.pick = none ∧ ((impl f).node st n).fast.grp.ballot = some b ∧
      IsQuorum b.1 ∧ ∀ j ∈ b.1, (j, b) ∈ ((impl f).node st n).fast.grp.ballotMsgs
  clear : ∀ n v, ((impl f).node st n).fast.pick = some v → ((impl f).node st n).fast.Clear n

/-- The ballot and the state of a node, and the recorded ones, are kept. -/
theorem step_grp_mono {st st' : (impl f).State} (hstep : (impl f).sem.step st st') (n : ℕ)
    (hv : ∀ b, ((impl f).node st n).fast.grp.ballot = some b →
      ((impl f).node st n).fast.vote ≠ none) :
    (∀ b, ((impl f).node st n).fast.grp.ballot = some b →
      ((impl f).node st' n).fast.grp.ballot = some b) ∧
    (∀ o, ((impl f).node st n).fast.grp.state = some o →
      ((impl f).node st' n).fast.grp.state = some o) ∧
    ((impl f).node st n).fast.grp.ballotMsgs ⊆ ((impl f).node st' n).fast.grp.ballotMsgs ∧
    ((impl f).node st n).fast.grp.stateMsgs ⊆ ((impl f).node st' n).fast.grp.stateMsgs ∧
    ((impl f).node st n).fast.grp.commitPending ⊆ ((impl f).node st' n).fast.grp.commitPending := by
  rcases step_grp hstep n with e1 | ⟨-, e1 | ⟨msg, -, e1⟩⟩
  · rw [e1]
    exact ⟨fun _ h => h, fun _ h => h, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
  · rw [e1, (Node.fastSend_fast _ _).2.2.2.2]
    refine ⟨fun b h => ?_, fun o h => Group.fix_mono h, List.Subset.refl _, List.Subset.refl _,
      List.Subset.refl _⟩
    obtain ⟨h1, -, h2⟩ := Node.sendInput_choose_vote n ((impl f).node st n)
    refine Fast.castVote_ballot_mono (fun b hb => ?_) (h2.trans h)
    rw [h1]
    exact hv b (h2.symm.trans hb)
  · rw [e1]
    obtain ⟨h1, h2, h3, h4, h5⟩ := Node.handleMsg_grp_fields msg ((impl f).node st n)
    exact ⟨fun _ h => h1.trans h, fun _ h => h2.trans h, h3, h4, h5⟩

omit [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
/-- Messages do not change the ballot and the state of a node. -/
theorem handleMsg_grp_own (msg : Message) (s : Node) :
    (s.handleMsg msg).fast.grp.ballot = s.fast.grp.ballot ∧
      (s.handleMsg msg).fast.grp.state = s.fast.grp.state :=
  ⟨(Node.handleMsg_grp_fields msg s).1, (Node.handleMsg_grp_fields msg s).2.1⟩

theorem das_groupInv {st : (impl f).State} (hval : (impl f).sem.ValidState st) : GroupInv st := by
  induction hval with
  | init =>
    refine ⟨fun msg hm => ?_, fun n e h => ?_, fun msg hm => ?_, fun msg hm => ?_, fun n j h => ?_,
      fun n e h => ?_, fun n v h => ?_, fun n v h => ?_, fun n v h => ?_⟩
    all_goals first
      | simp [MvaImplWithRbcTro.sem, MvaImplWithRbcTro.init, MvaImplWithRBC.init,
          MvaImpl.init] at hm
      | simp [node_init, Node.init] at h
  | @step st st' hv0 hstep ih =>
    have F := das_fastInv hv0
    have M := fun n => step_grp_mono hstep n fun b hb => by rw [(ih.ballot n b hb).1]; simp
    have hpm : ∀ j v, ((impl f).node st j).proposal = some v →
        ((impl f).node st' j).proposal = some v := fun j v h => by
      rw [← das_propose_mono (.single hstep) j (by simp [h])]
      exact h
    have hfp : ∀ v, FastProposed f st v → FastProposed f st' v := fun v h =>
      h.imp (fun ⟨j, h1, h2⟩ => ⟨j, h1, hpm j v h2⟩) id
    have hvm := fun n => das_valid_vote_mono (.single hstep) n
    have hlen : ∀ {q : ByteString} {b c : Ballot}, b.1.length ≤ participants.length →
        q = encodeBallot b → decodeBallot participants.length q = some c → b = c :=
      fun {q b c} h1 h2 h3 => by
        rw [h2, decodeBallot_encodeBallot h1] at h3
        exact Option.some.inj h3
    have hcr : ∀ n, ∀ e ∈ ((impl f).node st' n).fast.grp.ballotMsgs, nodeIsByz e.1 = false →
        ((impl f).node st' e.1).fast.grp.ballot = some e.2 := by
      intro n e h hh
      have hold : e ∈ ((impl f).node st n).fast.grp.ballotMsgs →
          ((impl f).node st' e.1).fast.grp.ballot = some e.2 := fun h =>
        (M _).1 _ (ih.castRecv n e h hh)
      rcases step_grp hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · rw [e1, (Node.fastSend_fast _ _).2.2.2.2] at h; exact hold h
      · rw [e1] at h
        rcases Node.handleMsg_grp_mem.1 e h with h | ⟨q, rfl, hd⟩
        · exact hold h
        · obtain ⟨c, h1, h2⟩ := ih.castSent _ hm hh q rfl
          rw [← hlen (ih.ballot _ _ h1).2.1 h2 hd]
          exact (M _).1 _ h1
    have hcp : ∀ n, ∀ j ∈ ((impl f).node st' n).fast.grp.commitPending, nodeIsByz j = false →
        ∃ b, ((impl f).node st j).fast.grp.state = some (some b) := by
      intro n j h hh
      rcases step_grp hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact ih.commitPend n j h hh
      · rw [e1, (Node.fastSend_fast _ _).2.2.2.2] at h; exact ih.commitPend n j h hh
      · rw [e1] at h
        rcases Node.handleMsg_grp_mem.2.2 j h with h | rfl
        · exact ih.commitPend n j h hh
        · exact ih.commitSent _ hm hh rfl
    refine ⟨fun msg hm hh q hq => ?_, hcr, fun msg hm hh hq => ?_,
      fun msg hm hh hq => ?_, fun n j h hh => (hcp n j h hh).imp fun _ => (M _).2.1 _,
      fun n e h hh => ?_, fun n b h => ?_, fun n b h => ?_, fun n v h => ?_⟩
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | ⟨l, he⟩ |
          ⟨o, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, hb, -, he⟩ | ⟨o, -, he⟩ | ⟨o, l, -, he⟩
      · obtain ⟨b, h1, h2⟩ := ih.castSent msg hm hh q hq
        exact ⟨b, (M _).1 _ h1, h2⟩
      · rw [hh] at hb; cases hb
      · have := decodeActivated_encodeActivated r
        rw [← he, hq] at this; simp [decodeActivated, Serialize.decodeNat] at this
      · rw [hq] at he; simp [encodeInput] at he
      · rw [hq] at he; simp [encodeSupport] at he
      · rw [hq] at he; cases o <;> simp [encodeVote] at he
      · rcases he with he | ⟨he, -⟩ | ⟨he, -⟩ <;> rw [hq] at he <;>
          simp [encodeCand, encodeCandBallot, encodeCandVote] at he
      · rcases he with he | ⟨_, _, _, he⟩ <;> rw [hq] at he
        · cases o <;> simp [encodeMark] at he
        · simp [encodeMarkSelf] at he
      · rw [hq] at he
        simp only [encodeCast, List.cons.injEq, true_and] at he
        exact ⟨b, hb, he⟩
      · rw [hq] at he; cases o <;> simp [encodeState] at he
      · rcases he with he | ⟨_, _, _, he⟩ <;> rw [hq] at he
        · cases o <;> simp [encodeEarly] at he
        · simp [encodeEarlySelf] at he
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | ⟨l, he⟩ |
          ⟨o, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ | ⟨o, ho, he⟩ | ⟨o, l, -, he⟩
      · exact (M _).2.1 _ (ih.noneSent msg hm hh hq)
      · rw [hh] at hb; cases hb
      · have := decodeActivated_encodeActivated r
        rw [← he, hq] at this; simp [decodeActivated, Serialize.decodeNat] at this
      · rw [hq] at he; simp [encodeInput] at he
      · rw [hq] at he; simp [encodeSupport] at he
      · rw [hq] at he; cases o <;> simp [encodeVote] at he
      · rcases he with he | ⟨he, -⟩ | ⟨he, -⟩ <;> rw [hq] at he <;>
          simp [encodeCand, encodeCandBallot, encodeCandVote] at he
      · rcases he with he | ⟨_, _, _, he⟩ <;> rw [hq] at he
        · cases o <;> simp [encodeMark] at he
        · simp [encodeMarkSelf] at he
      · rw [hq] at he; simp [encodeCast] at he
      · rw [hq] at he
        cases o with
        | none => exact ho
        | some v => simp [encodeState] at he
      · rcases he with he | ⟨_, _, _, he⟩ <;> rw [hq] at he
        · cases o <;> simp [encodeEarly] at he
        · simp [encodeEarlySelf] at he
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | ⟨l, he⟩ |
          ⟨o, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ | ⟨o, ho, he⟩ | ⟨o, l, -, he⟩
      · obtain ⟨b, h1⟩ := ih.commitSent msg hm hh hq
        exact ⟨b, (M _).2.1 _ h1⟩
      · rw [hh] at hb; cases hb
      · have := decodeActivated_encodeActivated r
        rw [← he, hq] at this; simp [decodeActivated, Serialize.decodeNat] at this
      · rw [hq] at he; simp [encodeInput] at he
      · rw [hq] at he; simp [encodeSupport] at he
      · rw [hq] at he; cases o <;> simp [encodeVote] at he
      · rcases he with he | ⟨he, -⟩ | ⟨he, -⟩ <;> rw [hq] at he <;>
          simp [encodeCand, encodeCandBallot, encodeCandVote] at he
      · rcases he with he | ⟨_, _, _, he⟩ <;> rw [hq] at he
        · cases o <;> simp [encodeMark] at he
        · simp [encodeMarkSelf] at he
      · rw [hq] at he; simp [encodeCast] at he
      · rw [hq] at he
        cases o with
        | none => simp [encodeState] at he
        | some b => exact ⟨b, ho⟩
      · rcases he with he | ⟨_, _, _, he⟩ <;> rw [hq] at he
        · cases o <;> simp [encodeEarly] at he
        · simp [encodeEarlySelf] at he
    · have hold : e ∈ ((impl f).node st n).fast.grp.stateMsgs →
          ((impl f).node st' e.1).fast.grp.state = some e.2 := fun h =>
        (M _).2.1 _ (ih.stateRecv n e h hh)
      rcases step_grp hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · rw [e1, (Node.fastSend_fast _ _).2.2.2.2] at h; exact hold h
      · rw [e1] at h
        rcases Node.handleMsg_grp_mem.2.1 e h with h | ⟨rfl, he2⟩ | ⟨b, he2, hp, hbm⟩
        · exact hold h
        · rw [he2]
          exact (M _).2.1 _ (ih.noneSent _ hm hh rfl)
        · rw [← e1] at hp hbm
          obtain ⟨c, hc⟩ := hcp n e.1 hp hh
          have hbc : ((impl f).node st' e.1).fast.grp.ballot = some c :=
            (M _).1 _ (ih.commit _ _ hc).2.1
          have hbb : ((impl f).node st' e.1).fast.grp.ballot = some b := hcr n (e.1, b) hbm hh
          have hceq : c = b := Option.some.inj (hbc.symm.trans hbb)
          subst hceq
          rw [he2]
          exact (M _).2.1 _ hc
    · have hold : ((impl f).node st n).fast.grp.ballot = some b →
          ((impl f).node st' n).fast.vote = some none ∧ b.1.length ≤ participants.length ∧
            n ∈ participants ∧ b.2 ∈ ((impl f).node st' n).validVotes ∧ FastProposed f st' b.2 :=
        fun h => by
          obtain ⟨h1, h2, h3, h4, h5⟩ := ih.ballot n b h
          exact ⟨step_vote_mono hstep h1, h2, h3, hvm n h4, hfp _ h5⟩
      rcases step_grp hstep n with e1 | ⟨hn, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · have h' := h
        rw [e1, (Node.fastSend_fast _ _).2.2.2.2] at h'
        obtain ⟨g1, g2, g3⟩ := Node.sendInput_choose_vote n ((impl f).node st n)
        rcases Fast.castVote_ballot h' with h1 | ⟨h1, -, h2, h3, j, hj, h4⟩
        · rw [g3] at h1; exact hold h1
        · rw [g2] at h4
          refine ⟨?_, h2, hn, hvm n h3, hfp _ ?_⟩
          · rw [e1, (Node.fastSend_fast _ _).2.2.2.1]; exact h1
          · cases hb : nodeIsByz j with
            | true => exact .inr ⟨j, hj, hb⟩
            | false => exact .inl ⟨j, hb, F.recv n _ h4 hb⟩
      · rw [e1, (handleMsg_grp_own _ _).1] at h; exact hold h
    · have hold : ((impl f).node st n).fast.grp.state = some (some b) →
          ((impl f).node st' n).fast.pick = none →
          ((impl f).node st' n).fast.pick = none ∧ ((impl f).node st' n).fast.grp.ballot = some b ∧
            IsQuorum b.1 ∧ ∀ j ∈ b.1, (j, b) ∈ ((impl f).node st' n).fast.grp.ballotMsgs :=
        fun h hp => by
          obtain ⟨-, h2, h3, h4⟩ := ih.commit n b h
          exact ⟨hp, (M n).1 _ h2, h3, fun j hj => (M n).2.2.1 (h4 j hj)⟩
      rcases step_fast hstep n with e1 | ⟨hn, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h
        refine hold h ?_
        rw [e1]; exact (ih.commit n b h).1
      · have hp : ((impl f).node st' n).fast.pick = none := by
          by_contra hne
          obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hne
          rw [e1] at hv h
          rw [(Node.fastSend_fast _ _).2.2.2.2] at h
          rcases Node.fastSend_pick hv with hv | ⟨hc, -⟩
          · rcases Group.fix_commit h with h | ⟨h, -⟩
            · rw [(ih.commit n b h).1] at hv; cases hv
            · rw [Bool.and_eq_true] at h; rw [hv] at h; cases h.1
          · exact (Fast.clear_spec hc).2 b h
        have h' := h
        rw [e1, (Node.fastSend_fast _ _).2.2.2.2] at h'
        rcases Group.fix_commit h' with h1 | ⟨-, h2, h3, h4⟩
        · exact hold h1 hp
        · exact ⟨hp, (M n).1 _ h2, h3, fun j hj => (M n).2.2.1 (h4 j hj)⟩
      · rw [e1, (handleMsg_grp_own _ _).2] at h
        refine hold h ?_
        rw [e1, (Node.handleMsg_fast _ _).1]; exact (ih.commit n b h).1
    · have hold : ((impl f).node st n).fast.Clear n → ((impl f).node st' n).fast.Clear n :=
        fun ⟨q, hq, h⟩ => ⟨q, hq, fun j hj => (h j hj).imp
          (fun ⟨w, hw⟩ => ⟨w, step_voteMsgs_mono hstep n hw⟩)
          fun ⟨b, hb, hn⟩ => ⟨b, (M n).2.2.1 hb, hn⟩⟩
      refine hold ?_
      rcases step_fast hstep n with e1 | ⟨hn, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact ih.clear n v h
      · rw [e1] at h
        rcases Node.fastSend_pick h with h | ⟨hc, -⟩
        · exact ih.clear n v h
        · have h1 := (Fast.clear_spec hc).1
          have h2 : ((impl f).node st n).fixed.grp.ballotMsgs =
              ((impl f).node st n).fast.grp.ballotMsgs := by
            change (Group.fix _ _ _).1.ballotMsgs = _; rw [Group.fix_fields]
          unfold Fast.Clear at h1 ⊢; rw [h2] at h1; exact h1
      · rw [e1, (Node.handleMsg_fast _ _).1] at h; exact ih.clear n v h

omit [ConsensusParticipant] [ConsensusCommittee] in
private theorem recvVote_nodup (src : ℕ) (o : Option ConsensusVal) (F : Fast)
    (h : (F.voteMsgs.map Prod.fst).Nodup) : ((F.recvVote src o).voteMsgs.map Prod.fst).Nodup := by
  unfold Fast.recvVote
  split_ifs with hs
  · exact h
  · simp only [List.map_append, List.map_cons, List.map_nil, Prod.fst]
    exact List.nodup_append.2 ⟨h, List.nodup_singleton _,
      by simpa using fun a ha (he : a = src) => hs ((inNats_iff _ _).2 (he ▸ ha))⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
private theorem find?_of_nodup_mem {α : Type _} {l : List (ℕ × α)} {src : ℕ} {a : α}
    (hn : (l.map Prod.fst).Nodup) (hm : (src, a) ∈ l) :
    (l.find? fun m => decide (m.1 = src)) = some (src, a) := by
  induction l with
  | nil => cases hm
  | cons m l ih =>
    have hnd := List.nodup_cons.1 hn
    rcases List.mem_cons.1 hm with rfl | hm
    · simp
    · have hne : m.1 ≠ src := fun he => hnd.1 (he.symm ▸ List.mem_map.2 ⟨(src, a), hm, rfl⟩)
      simpa [List.find?_cons, hne] using ih hnd.2 hm

/-- Every valid node state satisfies `Fast.Resolved` and keeps `voteMsgs` unique by sender. -/
theorem das_resolved {st : (impl f).State} (hv : (impl f).sem.ValidState st) :
    ∀ n, ((impl f).node st n).fast.Resolved ∧
      (((impl f).node st n).fast.voteMsgs.map Prod.fst).Nodup := by
  have hRE : ∀ src (F : Fast), F.Resolved → (F.resolveEarly src).Resolved := fun src F hR => by
    obtain ⟨-, -, -, -, -, -, fvm, fgrp, flock, -⟩ := Fast.resolveEarly_fields src F
    exact ⟨fun j b h1 h2 => by rw [fgrp] at h1 h2 ⊢; exact hR.commitState j b h1 h2,
      fun j b h1 h2 => by rw [fgrp] at h1 h2; rw [flock]; exact hR.commitCand j b h1 h2,
      fun j b h1 h2 => by rw [fgrp] at h1; rw [flock] at h2 ⊢; exact hR.ballotCand j b h1 h2,
      fun j v h1 h2 => by rw [fvm] at h1; rw [flock] at h2 ⊢; exact hR.voteCand j v h1 h2,
      fun j w h1 h2 => by rw [flock] at h1 h2 ⊢; exact hR.markSelf j w h1 h2⟩
  have hLcand : ∀ src v (F : Fast), F.Resolved →
      ({ F with lock := F.lock.recvCand src v } : Fast).Resolved := fun src v F hR => by
    obtain ⟨-, -, -, fmp, fbp, fvp, hcm, hmm, hcm_mem, -⟩ := Lock.recvCand_fields src v F.lock
    refine ⟨hR.commitState,
      fun j b h1 h2 => (hR.commitCand j b h1 h2).imp fun _ hx => hcm hx,
      fun j b h1 h2 => (hR.ballotCand j b h1 (fbp ▸ h2)).imp fun _ hx => hcm hx,
      fun j w h1 h2 => (hR.voteCand j w h1 (fvp ▸ h2)).imp fun _ hx => hcm hx,
      fun j w h1 h2 => ?_⟩
    rw [fmp] at h2
    rcases hcm_mem (j, w) h1 with h1 | he
    · exact (hR.markSelf j w h1 h2).imp fun _ hx => hmm hx
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      unfold Lock.recvCand Lock.resolveMark
      dsimp only
      have hne : ∃ w', (j, w') ∈ (if inNats j (F.lock.candMsgs.map Prod.fst) then F.lock
          else { F.lock with candMsgs := F.lock.candMsgs ++ [(j, w)] }).candMsgs := by
        split_ifs with h0
        · obtain ⟨⟨a, w'⟩, h1', rfl⟩ := List.mem_map.1 ((inNats_iff _ _).1 h0); exact ⟨w', h1'⟩
        · exact ⟨w, List.mem_append_right _ (List.mem_singleton_self _)⟩
      obtain ⟨w', hw'⟩ := hne
      obtain ⟨w'', hfind⟩ := Node.exists_find?_of_mem hw'
      have hmp2 : inNats j (if inNats j (F.lock.candMsgs.map Prod.fst) then F.lock
          else { F.lock with candMsgs := F.lock.candMsgs ++ [(j, w)] }).markPending = true := by
        split_ifs <;> exact (inNats_iff _ _).2 h2
      rw [if_pos hmp2, hfind]
      exact Node.recvMark_exists j (some w'') _
  have hLmark : ∀ src o (F : Fast), F.Resolved →
      ({ F with lock := F.lock.recvMark src o } : Fast).Resolved := fun src o F hR => by
    obtain ⟨-, fcm, -, -, fmp, fbp, fvp, hmm, -⟩ := Lock.recvMark_fields src o F.lock
    exact ⟨hR.commitState, fun j b h1 h2 => by rw [fcm]; exact hR.commitCand j b h1 h2,
      fun j b h1 h2 => by rw [fcm]; exact hR.ballotCand j b h1 (fbp ▸ h2),
      fun j v h1 h2 => by rw [fcm]; exact hR.voteCand j v h1 (fvp ▸ h2),
      fun j w h1 h2 => (hR.markSelf j w (fcm ▸ h1) (fmp ▸ h2)).imp fun _ hx => hmm hx⟩
  induction hv with
  | init =>
    intro n
    rw [node_init]
    exact ⟨⟨by simp [Node.init], by simp [Node.init], by simp [Node.init],
      by simp [Node.init], by simp [Node.init]⟩, by simp [Node.init]⟩
  | @step st st' _ hstep ih =>
    intro n
    obtain ⟨hR, hN⟩ := ih n
    rcases step_fast hstep n with he | ⟨-, he | ⟨msg, -, he⟩⟩
    · rw [he]; exact ⟨hR, hN⟩
    · rw [he]
      have hf := Node.fastSend_fast n ((impl f).node st n)
      have hl := (Node.fastSend_lock n ((impl f).node st n)).1
      obtain ⟨l1, l2, -, -, l5, l6, l7⟩ := Lock.send_fields _ _ _ ((impl f).node st n).fast.lock
      refine ⟨⟨fun j b h1 h2 => by rw [hf.2.2.2.2] at h1 h2 ⊢; exact hR.commitState j b h1 h2,
        fun j b h1 h2 => by rw [hf.2.2.2.2] at h1 h2; rw [hl, l1]; exact hR.commitCand j b h1 h2,
        fun j b h1 h2 => by rw [hf.2.2.2.2] at h1; rw [hl, l6] at h2; rw [hl, l1]; exact hR.ballotCand j b h1 h2,
        fun j v h1 h2 => by rw [hf.2.1] at h1; rw [hl, l7] at h2; rw [hl, l1]; exact hR.voteCand j v h1 h2,
        fun j w h1 h2 => by rw [hl, l1] at h1; rw [hl, l5] at h2; rw [hl, l2]; exact hR.markSelf j w h1 h2⟩,
        by rw [hf.2.1]; exact hN⟩
    · rw [he]
      generalize ((impl f).node st n) = s at hR hN ⊢
      obtain ⟨src, p⟩ := msg
      unfold Node.handleMsg
      split
      · exact ⟨hR, hN⟩
      · simp only [Fast.recv]
        split
        · split
          · refine ⟨hRE src _ ?_, ?_⟩
            · unfold Fast.recvInput
              split_ifs <;> exact ⟨hR.commitState, hR.commitCand, hR.ballotCand, hR.voteCand, hR.markSelf⟩
            · rw [(Fast.resolveEarly_fields _ _).2.2.2.2.2.2.1, Fast.recvInput_voteMsgs]; exact hN
          · exact ⟨hR, hN⟩
        · exact ⟨⟨hR.commitState, hR.commitCand, hR.ballotCand, hR.voteCand, hR.markSelf⟩, hN⟩
        · refine ⟨?_, recvVote_nodup src none s.fast hN⟩
          unfold Fast.recvVote
          split_ifs
          · exact hR
          · exact ⟨hR.commitState, hR.commitCand, hR.ballotCand,
              fun j v h1 h2 => by
                rcases List.mem_append.1 h1 with h1 | h1
                · exact hR.voteCand j v h1 h2
                · simp at h1, hR.markSelf⟩
        · split
          · next v _ =>
            have hN' : ((s.fast.recvVote src (some v)).voteMsgs.map Prod.fst).Nodup :=
              recvVote_nodup src (some v) s.fast hN
            have hl : (s.fast.recvVote src (some v)).lock = s.fast.lock := by
              unfold Fast.recvVote; split_ifs <;> rfl
            have hg : (s.fast.recvVote src (some v)).grp = s.fast.grp := by
              unfold Fast.recvVote; split_ifs <;> rfl
            refine ⟨?_, by rw [(Fast.resolveVote_fields _ _).2.2.2.2.2.2.1]; exact hN'⟩
            refine Fast.resolveVote_resolved
              (by rw [hg]; exact hR.commitState)
              (by rw [hg, hl]; exact hR.commitCand)
              (by rw [hg, hl]; exact hR.ballotCand)
              (fun j w hne h1 h2 => ?_)
              (by rw [hl]; exact hR.markSelf)
              (fun w hw => ⟨w, find?_of_nodup_mem hN' hw⟩)
            rcases Fast.mem_recvVote h1 with h1 | h1
            · rw [hl] at h2 ⊢; exact hR.voteCand j w h1 h2
            · exact absurd (Prod.mk.inj h1).1 hne
          · exact ⟨hR, hN⟩
        · split
          · exact ⟨hLcand _ _ _ hR, hN⟩
          · exact ⟨hR, hN⟩
        · exact ⟨hLmark _ _ _ hR, hN⟩
        · split
          · exact ⟨hLmark _ _ _ hR, hN⟩
          · exact ⟨hR, hN⟩
        · split
          · next b _ =>
            have hN' : ((s.fast.recvVote src none).voteMsgs.map Prod.fst).Nodup :=
              recvVote_nodup src none s.fast hN
            have hl : (s.fast.recvVote src none).lock = s.fast.lock := by
              unfold Fast.recvVote; split_ifs <;> rfl
            obtain ⟨-, -, gs, gcp, -, gbm⟩ := (Group.recv_fields src s.fast.grp).1 b
            refine ⟨?_, by rw [(Fast.resolveBallot_fields _ _).2.2.2.2.2.2.1]; exact hN'⟩
            refine Fast.resolveBallot_resolved
              (fun j w h1 h2 => by dsimp only at h1 h2 ⊢; rw [hl] at h1 h2 ⊢; exact hR.markSelf j w h1 h2)
              (fun j c hne h1 h2 => ?_)
              (fun j c hne h1 h2 => ?_)
              (fun j w h1 h2 => ?_)
            · dsimp only at h1 h2 ⊢; rw [gs, hl]; rw [gcp] at h2
              rcases gbm (j, c) h1 with h1 | h1
              · exact ⟨hR.commitState j c h1 h2, hR.commitCand j c h1 h2⟩
              · exact absurd (Prod.mk.inj h1).1 hne
            · dsimp only at h1 h2 ⊢; rw [hl] at h2 ⊢
              rcases gbm (j, c) h1 with h1 | h1
              · exact hR.ballotCand j c h1 h2
              · exact absurd (Prod.mk.inj h1).1 hne
            · dsimp only at h1 h2 ⊢; rw [hl] at h2 ⊢
              rcases Fast.mem_recvVote h1 with h1 | h1
              · exact hR.voteCand j w h1 h2
              · cases (Prod.mk.inj h1).2
          · exact ⟨hR, hN⟩
        · obtain ⟨-, -, gbm, gcp, hsm, -⟩ := (Group.recv_fields src s.fast.grp).2 none
          exact ⟨⟨fun j b h1 h2 => (hR.commitState j b (gbm ▸ h1) (gcp ▸ h2)).imp fun _ hx => hsm hx,
            fun j b h1 h2 => hR.commitCand j b (gbm ▸ h1) (gcp ▸ h2),
            fun j b h1 h2 => hR.ballotCand j b (gbm ▸ h1) h2, hR.voteCand, hR.markSelf⟩, hN⟩
        · obtain ⟨-, gbm, -, gsm, -, -, gcp⟩ := Group.addCommitPending_fields src s.fast.grp
          refine ⟨?_, by rw [(Fast.resolveBallot_fields _ _).2.2.2.2.2.2.1]; exact hN⟩
          refine Fast.resolveBallot_resolved hR.markSelf
            (fun j c hne h1 h2 => ?_)
            (fun j c _ h1 h2 => hR.ballotCand j c (gbm ▸ h1) h2)
            hR.voteCand
          dsimp only at h1 h2 ⊢; rw [gbm] at h1; rw [gsm]
          rcases gcp j h2 with h2 | rfl
          · exact ⟨hR.commitState j c h1 h2, hR.commitCand j c h1 h2⟩
          · exact absurd rfl hne
        · exact ⟨⟨hR.commitState, hR.commitCand, hR.ballotCand, hR.voteCand, hR.markSelf⟩, hN⟩
        · split
          · split
            · exact ⟨⟨hR.commitState, hR.commitCand, hR.ballotCand, hR.voteCand, hR.markSelf⟩, hN⟩
            · exact ⟨hR, hN⟩
          · exact ⟨hR, hN⟩
        · exact ⟨hRE src _ ⟨hR.commitState, hR.commitCand, hR.ballotCand, hR.voteCand, hR.markSelf⟩,
            by rw [(Fast.resolveEarly_fields _ _).2.2.2.2.2.2.1]; exact hN⟩
        · obtain ⟨-, lcm, -, lmm, -, lbp, lvp, -, -, lmp⟩ := Lock.addMarkPending_fields src s.fast.lock
          obtain ⟨-, rcm, -, -, rmp, rbp, rvp, rmm, -⟩ := Lock.resolveMark_fields src (s.fast.lock.addMarkPending src)
          refine ⟨⟨hR.commitState,
            fun j b h1 h2 => by dsimp only; rw [rcm, lcm]; exact hR.commitCand j b h1 h2,
            fun j b h1 h2 => by dsimp only at h2 ⊢; rw [rbp, lbp] at h2; rw [rcm, lcm]; exact hR.ballotCand j b h1 h2,
            fun j v h1 h2 => by dsimp only at h2 ⊢; rw [rvp, lvp] at h2; rw [rcm, lcm]; exact hR.voteCand j v h1 h2,
            fun j w h1 h2 => ?_⟩, hN⟩
          dsimp only at h1 h2 ⊢; rw [rcm, lcm] at h1; rw [rmp] at h2
          rcases lmp j h2 with h2 | rfl
          · exact (hR.markSelf j w h1 h2).imp fun _ hm => rmm (lmm ▸ hm)
          · obtain ⟨w', hfind⟩ := Node.exists_find?_of_mem h1
            unfold Lock.resolveMark
            rw [if_pos ((inNats_iff _ _).2 (Lock.addMarkPending_fields j s.fast.lock).2.2.2.2.2.2.2.2.1),
              lcm, hfind]
            exact Node.recvMark_exists j (some w') _
        · obtain ⟨-, lcm, -, lmm, -, lmp, lvp, -, -, lbp⟩ := Lock.addCandBallotPending_fields src s.fast.lock
          refine ⟨?_, by rw [(Fast.resolveBallot_fields _ _).2.2.2.2.2.2.1]; exact hN⟩
          refine Fast.resolveBallot_resolved
            (fun j w h1 h2 => by dsimp only at h1 h2 ⊢; rw [lcm] at h1; rw [lmp] at h2; rw [lmm]; exact hR.markSelf j w h1 h2)
            (fun j c _ h1 h2 => by dsimp only at h1 h2 ⊢; rw [lcm]; exact ⟨hR.commitState j c h1 h2, hR.commitCand j c h1 h2⟩)
            (fun j c hne h1 h2 => ?_)
            (fun j v h1 h2 => by dsimp only at h1 h2 ⊢; rw [lvp] at h2; rw [lcm]; exact hR.voteCand j v h1 h2)
          dsimp only at h1 h2 ⊢; rw [lcm]
          rcases lbp j h2 with h2 | rfl
          · exact hR.ballotCand j c h1 h2
          · exact absurd rfl hne
        · obtain ⟨-, lcm, -, lmm, -, lmp, lbp, -, -, lvp⟩ := Lock.addCandVotePending_fields src s.fast.lock
          refine ⟨?_, by rw [(Fast.resolveVote_fields _ _).2.2.2.2.2.2.1]; exact hN⟩
          refine Fast.resolveVote_resolved
            hR.commitState
            (fun j b h1 h2 => by dsimp only; rw [lcm]; exact hR.commitCand j b h1 h2)
            (fun j b h1 h2 => by dsimp only at h2 ⊢; rw [lbp] at h2; rw [lcm]; exact hR.ballotCand j b h1 h2)
            (fun j v hne h1 h2 => ?_)
            (fun j w h1 h2 => by dsimp only at h1 h2 ⊢; rw [lcm] at h1; rw [lmp] at h2; rw [lmm]; exact hR.markSelf j w h1 h2)
            (fun w hw => ⟨w, find?_of_nodup_mem hN hw⟩)
          dsimp only at h1 h2 ⊢; rw [lcm]
          rcases lvp j h2 with h2 | rfl
          · exact hR.voteCand j v h1 h2
          · exact absurd rfl hne
        · exact ⟨hR, hN⟩

end FastInv

end Das
