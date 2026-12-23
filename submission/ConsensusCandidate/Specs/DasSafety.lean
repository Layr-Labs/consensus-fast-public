import ConsensusCandidate.Specs.Strict
import ConsensusCandidate.Specs.Symbolic
import ConsensusCandidate.Specs.Das
import ConsensusCandidate.Specs.DasHints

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
  unfold Node.handleMsg Node.ordinaryMsg
  split <;> rfl

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Handling a message only adds `Activated` messages. -/
theorem handleMsg_actMsgs (msg : Message) (s : Node) : s.actMsgs ⊆ (s.handleMsg msg).actMsgs := by
  unfold Node.handleMsg Node.ordinaryMsg
  split
  · exact List.subset_cons_self _ _
  · exact List.Subset.refl _

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.recvVote_inMsgs (src : ℕ) (o : Option ConsensusVal) (F : Fast) :
    (F.recvVote src o).inMsgs = F.inMsgs := by
  unfold Fast.recvVote
  split_ifs <;> rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.recvVote_fields (src : ℕ) (o : Option ConsensusVal) (F : Fast) :
    (F.recvVote src o).inMsgs = F.inMsgs ∧
    (F.recvVote src o).inSent = F.inSent ∧
    (F.recvVote src o).pingSent = F.pingSent ∧
    (F.recvVote src o).pingMsgs = F.pingMsgs ∧
    (F.recvVote src o).vote = F.vote ∧
    (F.recvVote src o).voteOwnMsgs = F.voteOwnMsgs ∧
    (F.recvVote src o).grp = F.grp ∧
    (F.recvVote src o).lock = F.lock := by
  unfold Fast.recvVote
  split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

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
theorem _root_.Das.Fast.recvInput_fields (src : ℕ) (v : ConsensusVal) (F : Fast) :
    (F.recvInput src v).inSent = F.inSent ∧
    (F.recvInput src v).pingSent = F.pingSent ∧
    (F.recvInput src v).pingMsgs = F.pingMsgs ∧
    (F.recvInput src v).vote = F.vote ∧
    (F.recvInput src v).voteOwnMsgs = F.voteOwnMsgs ∧
    (F.recvInput src v).lock = F.lock ∧
    F.voteMsgs ⊆ (F.recvInput src v).voteMsgs ∧
    (∀ e ∈ (F.recvInput src v).voteMsgs, e ∈ F.voteMsgs ∨ (src ∈ F.voteOwnMsgs ∧ e = (src, some v))) := by
  unfold Fast.recvInput
  dsimp only
  split_ifs with h1 hd h2
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h⟩
  · refine ⟨(Fast.recvVote_fields _ _ _).2.1, (Fast.recvVote_fields _ _ _).2.2.1,
      (Fast.recvVote_fields _ _ _).2.2.2.1, (Fast.recvVote_fields _ _ _).2.2.2.2.1,
      (Fast.recvVote_fields _ _ _).2.2.2.2.2.1, (Fast.recvVote_fields _ _ _).2.2.2.2.2.2.2,
      fun x hx => Fast.recvVote_subset _ _ _ hx, fun e he => ?_⟩
    rcases Fast.mem_recvVote he with he | rfl
    · exact .inl he
    · exact .inr ⟨(inNats_iff _ _).1 h2, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.recvInput_inMsgs (src : ℕ) (v : ConsensusVal) (F : Fast) :
    (F.recvInput src v).inMsgs =
      if inNats src (F.inMsgs.map Prod.fst) then F.inMsgs else F.inMsgs ++ [(src, v)] := by
  unfold Fast.recvInput
  dsimp only
  split_ifs
  · rfl
  · rfl
  · exact Fast.recvVote_inMsgs _ _ _
  · rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.recvVoteOwn_fields (src : ℕ) (F : Fast) :
    (F.recvVoteOwn src).inMsgs = F.inMsgs ∧
    (F.recvVoteOwn src).inSent = F.inSent ∧
    (F.recvVoteOwn src).pingSent = F.pingSent ∧
    (F.recvVoteOwn src).pingMsgs = F.pingMsgs ∧
    (F.recvVoteOwn src).vote = F.vote ∧
    (F.recvVoteOwn src).grp = F.grp ∧
    (F.recvVoteOwn src).lock = F.lock ∧
    F.voteOwnMsgs ⊆ (F.recvVoteOwn src).voteOwnMsgs ∧
    (∀ j ∈ (F.recvVoteOwn src).voteOwnMsgs, j ∈ F.voteOwnMsgs ∨ j = src) ∧
    src ∈ (F.recvVoteOwn src).voteOwnMsgs ∧
    F.voteMsgs ⊆ (F.recvVoteOwn src).voteMsgs ∧
    (∀ e ∈ (F.recvVoteOwn src).voteMsgs, e ∈ F.voteMsgs ∨
      ∃ v, (src, v) ∈ F.inMsgs ∧ e = (src, some v)) := by
  have h1 : ∀ (F' : Fast),
      F'.voteOwnMsgs = (if inNats src F.voteOwnMsgs then F.voteOwnMsgs else F.voteOwnMsgs ++ [src]) →
      F.voteOwnMsgs ⊆ F'.voteOwnMsgs ∧
      (∀ j ∈ F'.voteOwnMsgs, j ∈ F.voteOwnMsgs ∨ j = src) ∧
      src ∈ F'.voteOwnMsgs := by
    intro F' hF'
    rw [hF']
    split_ifs with hs
    · exact ⟨List.Subset.refl _, fun _ h => .inl h, (inNats_iff _ _).1 hs⟩
    · exact ⟨List.subset_append_left _ _, fun _ h => (List.mem_append.1 h).imp id List.mem_singleton.1,
        List.mem_append_right _ (List.mem_singleton_self _)⟩
  unfold Fast.recvVoteOwn
  dsimp only
  have hin : (if inNats src F.voteOwnMsgs then F else { F with voteOwnMsgs := F.voteOwnMsgs ++ [src] }).inMsgs =
      F.inMsgs := by split_ifs <;> rfl
  have hvo : (if inNats src F.voteOwnMsgs then F else { F with voteOwnMsgs := F.voteOwnMsgs ++ [src] }).voteOwnMsgs =
      if inNats src F.voteOwnMsgs then F.voteOwnMsgs else F.voteOwnMsgs ++ [src] := by split_ifs <;> rfl
  have hvm : (if inNats src F.voteOwnMsgs then F else { F with voteOwnMsgs := F.voteOwnMsgs ++ [src] }).voteMsgs =
      F.voteMsgs := by split_ifs <;> rfl
  have hrest :
      (if inNats src F.voteOwnMsgs then F else { F with voteOwnMsgs := F.voteOwnMsgs ++ [src] }).inSent = F.inSent ∧
      (if inNats src F.voteOwnMsgs then F else { F with voteOwnMsgs := F.voteOwnMsgs ++ [src] }).pingSent = F.pingSent ∧
      (if inNats src F.voteOwnMsgs then F else { F with voteOwnMsgs := F.voteOwnMsgs ++ [src] }).pingMsgs = F.pingMsgs ∧
      (if inNats src F.voteOwnMsgs then F else { F with voteOwnMsgs := F.voteOwnMsgs ++ [src] }).vote = F.vote ∧
      (if inNats src F.voteOwnMsgs then F else { F with voteOwnMsgs := F.voteOwnMsgs ++ [src] }).grp = F.grp ∧
      (if inNats src F.voteOwnMsgs then F else { F with voteOwnMsgs := F.voteOwnMsgs ++ [src] }).lock = F.lock := by
    split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [hin]
  cases hf : F.inMsgs.find? fun m => decide (m.1 = src) with
  | none =>
    obtain ⟨hs1, hs2, hs3⟩ := h1 _ hvo
    exact ⟨hin, hrest.1, hrest.2.1, hrest.2.2.1, hrest.2.2.2.1, hrest.2.2.2.2.1, hrest.2.2.2.2.2,
      hs1, hs2, hs3, by rw [hvm], fun _ h => .inl (hvm ▸ h)⟩
  | some p =>
    have hp1 : p.1 = src := by have := List.find?_some hf; simpa using this
    have hpm : (src, p.2) ∈ F.inMsgs := hp1 ▸ List.mem_of_find?_eq_some hf
    have hV := Fast.recvVote_fields src (some p.2)
      (if inNats src F.voteOwnMsgs then F else { F with voteOwnMsgs := F.voteOwnMsgs ++ [src] })
    obtain ⟨hs1, hs2, hs3⟩ := h1 _ (hV.2.2.2.2.2.1.trans hvo)
    refine ⟨hV.1.trans hin, hV.2.1.trans hrest.1, hV.2.2.1.trans hrest.2.1,
      hV.2.2.2.1.trans hrest.2.2.1, hV.2.2.2.2.1.trans hrest.2.2.2.1,
      hV.2.2.2.2.2.2.1.trans hrest.2.2.2.2.1, hV.2.2.2.2.2.2.2.trans hrest.2.2.2.2.2,
      hs1, hs2, hs3, fun x hx => Fast.recvVote_subset _ _ _ (hvm.symm ▸ hx), fun e he => ?_⟩
    rcases Fast.mem_recvVote he with he | rfl
    · exact .inl (hvm ▸ he)
    · exact .inr ⟨p.2, hpm, rfl⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.recvInput_find {src j : ℕ} {w v : ConsensusVal} {F : Fast}
    (h : (F.inMsgs.find? fun m => decide (m.1 = j)) = some (j, v)) :
    ((F.recvInput src w).inMsgs.find? fun m => decide (m.1 = j)) = some (j, v) := by
  rw [Fast.recvInput_inMsgs]
  split_ifs
  · exact h
  · simp only [List.find?_append, h, Option.or]

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.recvInput_unique (src : ℕ) (v : ConsensusVal) (F : Fast)
    (h : (F.inMsgs.map Prod.fst).Nodup) :
    ((F.recvInput src v).inMsgs.map Prod.fst).Nodup := by
  rw [Fast.recvInput_inMsgs]
  split_ifs with hs
  · exact h
  · simp only [List.map_append, List.map_cons, List.map_nil, Prod.fst]
    exact List.nodup_append.2 ⟨h, List.nodup_singleton _,
      by simpa using fun a ha (he : a = src) => hs ((inNats_iff _ _).2 (he ▸ ha))⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.recvOwnRow_fields (src : ℕ) (b : FullRow) (F : Fast) :
    (F.recvOwnRow src b).inMsgs = F.inMsgs ∧
    (F.recvOwnRow src b).inSent = F.inSent ∧
    (F.recvOwnRow src b).pingSent = F.pingSent ∧
    (F.recvOwnRow src b).pingMsgs = F.pingMsgs ∧
    (F.recvOwnRow src b).vote = F.vote ∧
    (F.recvOwnRow src b).lock = F.lock ∧
    (F.recvOwnRow src b).voteMsgs = (F.recvVote src none).voteMsgs ∧
    (F.recvOwnRow src b).voteOwnMsgs = F.voteOwnMsgs := by
  unfold Fast.recvOwnRow Fast.recvVote
  split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.recvVotePreNom_fields (src : ℕ) (F : Fast) :
    (F.recvVotePreNom src).inMsgs = F.inMsgs ∧
    (F.recvVotePreNom src).inSent = F.inSent ∧
    (F.recvVotePreNom src).pingSent = F.pingSent ∧
    (F.recvVotePreNom src).pingMsgs = F.pingMsgs ∧
    (F.recvVotePreNom src).vote = F.vote ∧
    (F.recvVotePreNom src).voteOwnMsgs = F.voteOwnMsgs ∧
    (F.recvVotePreNom src).grp = F.grp ∧
    (F.recvVotePreNom src).lock = F.lock ∧
    (F.recvVotePreNom src).preNomOut = F.preNomOut ∧
    (F.recvVotePreNom src).preNomMsgs = F.preNomMsgs ∧
    F.voteMsgs ⊆ (F.recvVotePreNom src).voteMsgs ∧
    (∀ e ∈ (F.recvVotePreNom src).voteMsgs, e ∈ F.voteMsgs ∨
      ∃ v, (src, v) ∈ F.preNomMsgs ∧ e = (src, some v)) := by
  unfold Fast.recvVotePreNom
  cases hf : F.preNomMsgs.find? fun e => decide (e.1 = src) with
  | none =>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h⟩
  | some p =>
    have hp1 : p.1 = src := by have := List.find?_some hf; simpa using this
    have hpm : (src, p.2) ∈ F.preNomMsgs := hp1 ▸ List.mem_of_find?_eq_some hf
    have hV := Fast.recvVote_fields src (some p.2) F
    have hpno : (F.recvVote src (some p.2)).preNomOut = F.preNomOut := by
      unfold Fast.recvVote; split_ifs <;> rfl
    have hpnm : (F.recvVote src (some p.2)).preNomMsgs = F.preNomMsgs := by
      unfold Fast.recvVote; split_ifs <;> rfl
    refine ⟨hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1, hV.2.2.2.2.1, hV.2.2.2.2.2.1, hV.2.2.2.2.2.2.1,
      hV.2.2.2.2.2.2.2, hpno, hpnm, Fast.recvVote_subset _ _ _, fun e he => ?_⟩
    rcases Fast.mem_recvVote he with he | rfl
    · exact .inl he
    · exact .inr ⟨p.2, hpm, rfl⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.recvVotePreNom_same (src : ℕ) (F : Fast) :
    Fast.SameHints F (F.recvVotePreNom src) := by
  unfold Fast.recvVotePreNom
  cases F.preNomMsgs.find? fun e => decide (e.1 = src) with
  | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | some p => exact Fast.recvVote_same src (some p.2) F

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.recvInputTag_eq_fields (src : ℕ) (isFb : Bool) (v : ConsensusVal) (F : Fast) :
    (F.recvInputTag src isFb v).inMsgs = (F.recvInput src v).inMsgs ∧
    (F.recvInputTag src isFb v).inSent = (F.recvInput src v).inSent ∧
    (F.recvInputTag src isFb v).pingSent = (F.recvInput src v).pingSent ∧
    (F.recvInputTag src isFb v).pingMsgs = (F.recvInput src v).pingMsgs ∧
    (F.recvInputTag src isFb v).vote = (F.recvInput src v).vote ∧
    (F.recvInputTag src isFb v).voteMsgs = (F.recvInput src v).voteMsgs ∧
    (F.recvInputTag src isFb v).voteOwnMsgs = (F.recvInput src v).voteOwnMsgs ∧
    (F.recvInputTag src isFb v).grp = (F.recvInput src v).grp ∧
    (F.recvInputTag src isFb v).lock = (F.recvInput src v).lock ∧
    (F.recvInputTag src isFb v).preNomOut = (F.recvInput src v).preNomOut ∧
    (F.recvInputTag src isFb v).preNomMsgs = (F.recvInput src v).preNomMsgs := by
  unfold Fast.recvInputTag
  dsimp only
  split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Handling any message accepted by `decodeInputMsg` reduces directly to `Fast.recvInputTag`. -/
theorem ordinaryMsg_decodeInputMsg {src : ℕ} {p : ByteString} {v : ConsensusVal} (s : Node)
    (h : decodeInputMsg p = some v) :
    ∃ isFb, (s.ordinaryMsg (src, p)).fast = s.fast.recvInputTag src isFb v := by
  cases p with
  | nil => simp [decodeInputMsg] at h
  | cons b q =>
    by_cases h248 : b = 248
    · subst h248
      simp only [decodeInputMsg] at h
      split_ifs at h with hlen
      have hne_nil : q.isEmpty = false := List.isEmpty_eq_false_iff.2 (fun he => by rw [he] at hlen; simp at hlen)
      have hact : decodeActivated (248 :: q) = none := rfl
      have hvs : decodeVoteSome (248 :: q) = none := by
        cases q <;> simp [decodeVoteSome]
      have hrow : decodeRow participants.length (248 :: q) = none := by simp [decodeRow]
      have hown : decodeOwnRow participants.length (248 :: q) = none := by simp [decodeOwnRow]
      have hbal : decodeBallot participants.length (248 :: q) = none := by simp [decodeBallot]
      have hack : decodeAck participants.length (248 :: q) = none := by simp [decodeAck, hne_nil]
      exact ⟨false, by simp [Node.ordinaryMsg, hact, Fast.recv, hvs, hrow, hown, hbal, hack, hne_nil, hlen, h]⟩
    · by_cases h247 : b = 247
      · subst h247
        simp only [decodeInputMsg] at h
        split_ifs at h with hlen
        have hne_nil : q.isEmpty = false := List.isEmpty_eq_false_iff.2 (fun he => by rw [he] at hlen; simp at hlen)
        have hact : decodeActivated (247 :: q) = none := rfl
        have hvs : decodeVoteSome (247 :: q) = none := by
          cases q <;> simp [decodeVoteSome]
        have hrow : decodeRow participants.length (247 :: q) = none := by simp [decodeRow]
        have hown : decodeOwnRow participants.length (247 :: q) = none := by simp [decodeOwnRow]
        have hbal : decodeBallot participants.length (247 :: q) = none := by simp [decodeBallot]
        have hack : decodeAck participants.length (247 :: q) = none := by simp [decodeAck, hne_nil]
        exact ⟨true, by simp [Node.ordinaryMsg, hact, Fast.recv, hvs, hrow, hown, hbal, hack, hne_nil, hlen, h]⟩
      · cases q with
        | nil => simp [decodeInputMsg, h248, h247] at h
        | cons c r =>
          by_cases h253 : b = 253
          · subst h253
            by_cases h1 : c = 1
            · subst h1
              simp only [decodeInputMsg] at h
              have hact : decodeActivated (253 :: 1 :: r) = none := rfl
              exact ⟨false, by simp only [Node.ordinaryMsg, hact, Fast.recv, ite_true, h, Fast.recvInputTag, Bool.false_and, Bool.false_eq_true, ite_false]⟩
            · unfold decodeInputMsg at h; simp [h1] at h
          · unfold decodeInputMsg at h; simp [h248, h247, h253] at h

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem ordinary_votes (msg : Message) (s : Node) :
    (s.ordinaryMsg msg).fast.voteMsgs ⊆ (s.handleMsg msg).fast.voteMsgs :=
  fun _ h => List.mem_append_right _ h

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem handleMsg_reports (msg : Message) (s : Node) :
    s.fast.endorsements.reports ⊆ (s.handleMsg msg).fast.endorsements.reports :=
  fun _ h => List.mem_append_right _ h

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem handleMsg_terminal (src : ℕ) (o : Option ConsensusVal) (s : Node) :
    (s.handleMsg (src, terminalPacket o)).fast.signal src o := by
  change (src, o) ∈ ((readTerminal (terminalPacket o)).map fun v => (src, v)).toList ++ _
  cases o <;> simp [terminalPacket, readTerminal, ConsensusValSerial.decode_encode]

variable [ConsensusValSerial] in
theorem fastSend_reports (nid : ℕ) (s : Node) :
    (s.fastSend nid).1.fast.endorsements.reports = s.fast.endorsements.reports := rfl

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem handleMsg_decodeInputMsg {src : ℕ} {p : ByteString} {v : ConsensusVal} (s : Node)
    (h : decodeInputMsg p = some v) :
    ∃ isFb, (s.handleMsg (src, p)).fast = s.fast.recvInputTag src isFb v := by
  obtain ⟨fb, ho⟩ := ordinaryMsg_decodeInputMsg (src := src) s h
  have hs : p ≠ symbolPacket := by intro he; rw [he] at h; cases h
  have hn : ∀ op : UInt8, p.take 3 ≠ [253,23,op] := by
    intro op hq
    have hh := List.take_append_drop 3 p
    rw [hq] at hh
    rw [← hh] at h
    cases h
  have hm : readMarked p = none := by rw [readMarked, if_neg (hn _)]
  have hr : readTerminal p = none := by
    rw [readTerminal, if_neg (by intro he; subst p; cases h), if_neg (hn _)]
  have he : (s.fast.recvInputTag src fb v).endorsements = s.fast.endorsements := by
    unfold Fast.recvInputTag Fast.recvInput Fast.recvVote
    dsimp only
    split_ifs <;> rfl
  refine ⟨fb, ?_⟩
  have h1 : s.fast.additional (src,p) = [] := by
    simp [Fast.additional, Fast.readPositive, hs, hm]
  have h2 : s.fast.endorsements.observe (src,p) = s.fast.endorsements := by
    have ho : p ≠ offerPacket := by intro he; subst p; cases h
    have hc : readClosure p = none := by
      rw [readClosure, if_neg (by intro he; subst p; cases h), if_neg (hn _)]
    simp [Endorsements.observe, hs, hm, hr, ho, hc]
  simp only [handleMsg, h1, h2, ho, List.nil_append]
  rw [← he]

variable [ConsensusValSerial] in
omit [ConsensusCommittee] in
theorem handleMsg_rowResent (msg : Message) (s : Node) :
    (s.handleMsg msg).fast.rowResent = s.fast.rowResent := by
  have hv (src : ℕ) (o : Option ConsensusVal) (F : Fast) :
      (F.recvVote src o).rowResent = F.rowResent := by
    unfold Fast.recvVote
    split_ifs <;> rfl
  have ho (src : ℕ) (b : FullRow) :
      (s.fast.recvOwnRow src b).rowResent = s.fast.rowResent := by
    unfold Fast.recvOwnRow
    exact hv src none s.fast
  have hvo (src : ℕ) :
      (s.fast.recvVoteOwn src).rowResent = s.fast.rowResent := by
    unfold Fast.recvVoteOwn
    dsimp only
    have h1 : (if inNats src s.fast.voteOwnMsgs then s.fast
        else { s.fast with voteOwnMsgs := s.fast.voteOwnMsgs ++ [src] }).rowResent = s.fast.rowResent := by
      split_ifs <;> rfl
    cases (if inNats src s.fast.voteOwnMsgs then s.fast
        else { s.fast with voteOwnMsgs := s.fast.voteOwnMsgs ++ [src] }).inMsgs.find?
        fun m => decide (m.1 = src) with
    | none => exact h1
    | some p => exact (hv src (some p.2) _).trans h1
  have hi (src : ℕ) (v : ConsensusVal) :
      (s.fast.recvInput src v).rowResent = s.fast.rowResent := by
    unfold Fast.recvInput
    dsimp only
    split_ifs
    · rfl
    · rfl
    · exact hv src (some v) _
    · rfl
  have hvpn (src : ℕ) : (s.fast.recvVotePreNom src).rowResent = s.fast.rowResent := by
    unfold Fast.recvVotePreNom
    cases s.fast.preNomMsgs.find? fun e => decide (e.1 = src) with
    | none => rfl
    | some p => exact hv src (some p.2) s.fast
  unfold Node.handleMsg Node.ordinaryMsg
  split
  · rfl
  · simp only [Fast.recv]
    split
    · split_ifs
      · exact hvpn _
      · exact hvo _
      · exact hv _ _ _
      · rfl
      · rfl
    · split
      · split
        · split
          · exact hi _ _
          · rfl
        · rfl
        · exact hv _ _ _
        · split
          · exact hv _ _ _
          · rfl
        · rfl
        · split
          · exact hv _ _ _
          · split
            · rfl
            · split
              · rfl
              · exact (Fast.recvHints_spec _ _ _ _).1.rowResent
      · split
        · exact hv _ _ _
        · split
          · exact hvo _
          · split
            · exact hv _ _ _
            · split
              · exact ho _ _
              · split
                · rfl
                · split
                  · rfl
                  · split_ifs
                    · rfl
                    · split
                      · unfold Fast.recvInputTag; dsimp only; split_ifs <;> exact hi _ _
                      · rfl
                    · exact (Fast.recvHints_spec _ _ _ _).1.rowResent



omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- An input recorded when handling a message was recorded before, or is the content of the
message. -/
theorem handleMsg_inMsgs {msg : Message} {s : Node} {e : ℕ × ConsensusVal}
    (h : e ∈ (s.handleMsg msg).fast.inMsgs) :
    e ∈ s.fast.inMsgs ∨ (msg.1 = e.1 ∧ decodeInputMsg msg.2 = some e.2) := by
  obtain ⟨src, p⟩ := msg
  unfold Node.handleMsg Node.ordinaryMsg at h
  split at h
  · exact .inl h
  · simp only [Fast.recv] at h
    split at h
    · split_ifs at h
      · rw [(Fast.recvVotePreNom_fields _ _).1] at h; exact .inl h
      · rw [(Fast.recvVoteOwn_fields _ _).1] at h; exact .inl h
      · change e ∈ (Fast.recvVote _ _ _).inMsgs at h
        rw [Fast.recvVote_inMsgs] at h; exact .inl h
      · exact .inl h
      · exact .inl h
    · split at h
      · next hb =>
        subst hb
        split at h
        · split at h
          · next v hv =>
            rw [Fast.recvInput_inMsgs] at h
            split_ifs at h
            · exact .inl h
            · rcases List.mem_append.1 h with h | h
              · exact .inl h
              · rw [List.mem_singleton.1 h]
                exact .inr ⟨rfl, by simp [decodeInputMsg, hv]⟩
          · exact .inl h
        · exact .inl h
        · rw [Fast.recvVote_inMsgs] at h; exact .inl h
        · split at h
          · rw [Fast.recvVote_inMsgs] at h; exact .inl h
          · exact .inl h
        · exact .inl h
        · split at h
          · change e ∈ (Fast.recvVote _ _ _).inMsgs at h
            rw [Fast.recvVote_inMsgs] at h; exact .inl h
          · split at h
            · exact .inl h
            · split at h
              · exact .inl h
              · rw [(Fast.recvHints_spec _ _ _ _).1.inMsgs] at h; exact .inl h
      · split at h
        · rw [Fast.recvVote_inMsgs] at h; exact .inl h
        · split at h
          · rw [(Fast.recvVoteOwn_fields _ _).1] at h; exact .inl h
          · split at h
            · change e ∈ (Fast.recvVote _ _ _).inMsgs at h
              rw [Fast.recvVote_inMsgs] at h; exact .inl h
            · split at h
              · rw [(Fast.recvOwnRow_fields _ _ _).1] at h; exact .inl h
              · split at h
                · exact .inl h
                · split at h
                  · exact .inl h
                  · split_ifs at h with h80 h248
                    · exact .inl h
                    · rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq,
                        decide_eq_true_eq] at h248
                      rcases h248 with ⟨rfl | rfl, hlen⟩ <;>
                      · split at h
                        · next v hv =>
                          rw [(Fast.recvInputTag_eq_fields _ _ _ _).1, Fast.recvInput_inMsgs] at h
                          split_ifs at h
                          · exact .inl h
                          · rcases List.mem_append.1 h with h | h
                            · exact .inl h
                            · rw [List.mem_singleton.1 h]
                              exact .inr ⟨rfl, by simp [decodeInputMsg, hlen, hv]⟩
                        · exact .inl h
                    · rw [(Fast.recvHints_spec _ _ _ _).1.inMsgs] at h; exact .inl h

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- A vote recorded when handling a message was recorded before, or is the content of the
message (including own-proposal votes resolved immediately or upon input arrival). -/
theorem handleMsg_voteMsgs {msg : Message} {s : Node} {e : ℕ × Option ConsensusVal}
    (h : e ∈ (s.ordinaryMsg msg).fast.voteMsgs) :
    e ∈ s.fast.voteMsgs ∨ (msg = (e.1, [253, 3]) ∧ e.2 = none) ∨
      (∃ v, msg.1 = e.1 ∧ decodeVoteSome msg.2 = some v ∧ e.2 = some v) ∨
      (∃ b, msg.1 = e.1 ∧ decodeRow participants.length msg.2 = some b ∧ e.2 = none) ∨
      (∃ b, msg.1 = e.1 ∧ decodeOwnRow participants.length msg.2 = some b ∧ e.2 = none) ∨
      (∃ v, msg.1 = e.1 ∧ isVoteOwn msg.1 msg.2 = true ∧ (e.1, v) ∈ s.fast.inMsgs ∧ e.2 = some v) ∨
      (∃ v, msg.1 = e.1 ∧ decodeInputMsg msg.2 = some v ∧
        e.1 ∈ s.fast.voteOwnMsgs ∧ e.2 = some v) ∨
        (∃ b, msg.1 = e.1 ∧ decodeHintRow participants.length msg.1 msg.2 = some b ∧ e.2 = none) ∨
        (∃ k h w, msg.1 = e.1 ∧ decodeHintVote msg.2 = some k ∧ h ∈ s.fast.hintMsgs ∧ h.1 = e.1 ∧
          hintVoteAt h.2 k = some w ∧ e.2 = some w) ∨
        (∃ w, msg = (e.1, []) ∧ isZeroPreNom e.1 = true ∧ (e.1, w) ∈ s.fast.preNomMsgs ∧ e.2 = some w) ∨
        (msg = (e.1, []) ∧ isZeroStubRow e.1 = true ∧ e.2 = none) := by
  obtain ⟨src, p⟩ := msg
  unfold Node.ordinaryMsg at h
  split at h
  · exact .inl h
  · simp only [Fast.recv] at h
    split at h
    · split_ifs at h with hs0 hzv hzs h5
      · rcases (Fast.recvVotePreNom_fields src s.fast).2.2.2.2.2.2.2.2.2.2.2 e h with h | ⟨v, hpn, rfl⟩
        · exact .inl h
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨v, rfl, hs0, hpn, rfl⟩)))))))))
      · rcases (Fast.recvVoteOwn_fields src s.fast).2.2.2.2.2.2.2.2.2.2.2 e h with h | ⟨v, hinv, rfl⟩
        · exact .inl h
        · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨v, rfl, by simp [isVoteOwn, hzv], hinv, rfl⟩)))))
      · change e ∈ (Fast.recvVote _ _ _).voteMsgs at h
        rcases Fast.mem_recvVote h with h | rfl
        · exact .inl h
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, hzs, rfl⟩)))))))))
      · exact .inl h
      · exact .inl h
    · split at h
      · next hb =>
        subst hb
        split at h
        · next q _ =>
          split at h
          · next v hv =>
            rcases (Fast.recvInput_fields src v s.fast).2.2.2.2.2.2.2 e h with h | ⟨hvo, rfl⟩
            · exact .inl h
            · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨v, rfl, by simp [decodeInputMsg, hv], hvo, rfl⟩))))))
          · exact .inl h
        · exact .inl h
        · rcases Fast.mem_recvVote h with h | rfl
          · exact .inl h
          · exact .inr (.inl ⟨rfl, rfl⟩)
        · next r _ =>
          split at h
          · next v hv =>
            rcases Fast.mem_recvVote h with h | rfl
            · exact .inl h
            · exact .inr (.inr (.inl ⟨v, rfl, by simp [decodeVoteSome, hv], rfl⟩))
          · exact .inl h
        · exact .inl h
        · split at h
          · next b hb =>
            rcases Fast.mem_recvVote h with h | rfl
            · exact .inl h
            · exact .inr (.inr (.inr (.inl ⟨b, rfl, hb, rfl⟩)))
          · split at h
            · exact .inl h
            · split at h
              · exact .inl h
              · rcases (Fast.recvHints_spec _ _ _ _).2.1 e h with h | ⟨rfl, b, hb⟩ |
                    ⟨k, hk, hh, hhm, w, hsrc, hw, rfl⟩
                · exact .inl h
                · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨b, rfl, hb, rfl⟩)))))))
                · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
                    ⟨k, hh, w, rfl, hk, hhm, hsrc, hw, rfl⟩))))))))
      · split at h
        · next v hv =>
          rcases Fast.mem_recvVote h with h | rfl
          · exact .inl h
          · exact .inr (.inr (.inl ⟨v, rfl, hv, rfl⟩))
        · split at h
          · next hvo =>
            rw [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hvo
            rcases hvo with ⟨rfl, rfl⟩
            rcases (Fast.recvVoteOwn_fields src s.fast).2.2.2.2.2.2.2.2.2.2.2 e h with h | ⟨v, hinv, rfl⟩
            · exact .inl h
            · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨v, rfl, by simp [isVoteOwn, encodeVoteOwn], hinv, rfl⟩)))))
          · split at h
            · next b hb =>
              rcases Fast.mem_recvVote h with h | rfl
              · exact .inl h
              · exact .inr (.inr (.inr (.inl ⟨b, rfl, hb, rfl⟩)))
            · split at h
              · next b hb =>
                rw [(Fast.recvOwnRow_fields _ _ _).2.2.2.2.2.2.1] at h
                rcases Fast.mem_recvVote h with h | rfl
                · exact .inl h
                · exact .inr (.inr (.inr (.inr (.inl ⟨b, rfl, hb, rfl⟩))))
              · split at h
                · exact .inl h
                · split at h
                  · exact .inl h
                  · split_ifs at h with h80 h248
                    · exact .inl h
                    · rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq,
                        decide_eq_true_eq] at h248
                      rcases h248 with ⟨rfl | rfl, hlen⟩ <;>
                      · split at h
                        · next v hv =>
                          rw [(Fast.recvInputTag_eq_fields _ _ _ _).2.2.2.2.2.1] at h
                          rcases (Fast.recvInput_fields src v s.fast).2.2.2.2.2.2.2 e h with h | ⟨hvo, rfl⟩
                          · exact .inl h
                          · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨v, rfl, by simp [decodeInputMsg, hlen, hv], hvo, rfl⟩))))))
                        · exact .inl h
                    · rcases (Fast.recvHints_spec _ _ _ _).2.1 e h with h | ⟨rfl, b, hb⟩ |
                          ⟨k, hk, hh, hhm, w, hsrc, hw, rfl⟩
                      · exact .inl h
                      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨b, rfl, hb, rfl⟩)))))))
                      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
                          ⟨k, hh, w, rfl, hk, hhm, hsrc, hw, rfl⟩))))))))

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Handling a message keeps `voteOwnMsgs` and adds `msg.1` only on `isVoteOwn`. -/
theorem handleMsg_voteOwnMsgs (msg : Message) (s : Node) :
    s.fast.voteOwnMsgs ⊆ (s.handleMsg msg).fast.voteOwnMsgs ∧
      ∀ j ∈ (s.handleMsg msg).fast.voteOwnMsgs,
        j ∈ s.fast.voteOwnMsgs ∨ (msg.1 = j ∧ isVoteOwn msg.1 msg.2 = true) := by
  have h0 : s.fast.voteOwnMsgs ⊆ s.fast.voteOwnMsgs ∧
      ∀ j ∈ s.fast.voteOwnMsgs,
        j ∈ s.fast.voteOwnMsgs ∨ (msg.1 = j ∧ isVoteOwn msg.1 msg.2 = true) :=
    ⟨List.Subset.refl _, fun _ h => .inl h⟩
  obtain ⟨src, p⟩ := msg
  unfold Node.handleMsg Node.ordinaryMsg
  split
  · exact h0
  · simp only [Fast.recv]
    split
    · split_ifs with hs0 hzv
      · rw [(Fast.recvVotePreNom_fields _ _).2.2.2.2.2.1]; exact h0
      · have hF := Fast.recvVoteOwn_fields src s.fast
        exact ⟨hF.2.2.2.2.2.2.2.1, fun j hj => (hF.2.2.2.2.2.2.2.2.1 j hj).imp id fun h =>
          ⟨h.symm, by simp [isVoteOwn, hzv]⟩⟩
      · change s.fast.voteOwnMsgs ⊆ (Fast.recvVote _ _ _).voteOwnMsgs ∧ _
        rw [(Fast.recvVote_fields _ _ _).2.2.2.2.2.1]; exact h0
      · exact h0
      · exact h0
    · split
      · next hb =>
        subst hb
        split
        · split
          · rw [(Fast.recvInput_fields _ _ _).2.2.2.2.1]; exact h0
          · exact h0
        · exact h0
        · rw [(Fast.recvVote_fields _ _ _).2.2.2.2.2.1]; exact h0
        · split
          · rw [(Fast.recvVote_fields _ _ _).2.2.2.2.2.1]; exact h0
          · exact h0
        · exact h0
        · split
          · change s.fast.voteOwnMsgs ⊆ (Fast.recvVote _ _ _).voteOwnMsgs ∧ _
            rw [(Fast.recvVote_fields _ _ _).2.2.2.2.2.1]; exact h0
          · split
            · exact h0
            · split
              · exact h0
              · rw [(Fast.recvHints_spec _ _ _ _).1.voteOwnMsgs]; exact h0
      · split
        · rw [(Fast.recvVote_fields _ _ _).2.2.2.2.2.1]; exact h0
        · split
          · next hvo =>
            rw [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hvo
            rcases hvo with ⟨rfl, rfl⟩
            have hF := Fast.recvVoteOwn_fields src s.fast
            exact ⟨hF.2.2.2.2.2.2.2.1, fun j hj => (hF.2.2.2.2.2.2.2.2.1 j hj).imp id fun h =>
              ⟨h.symm, by simp [isVoteOwn, encodeVoteOwn]⟩⟩
          · split
            · change s.fast.voteOwnMsgs ⊆ (Fast.recvVote _ _ _).voteOwnMsgs ∧ _
              rw [(Fast.recvVote_fields _ _ _).2.2.2.2.2.1]; exact h0
            · split
              · rw [(Fast.recvOwnRow_fields _ _ _).2.2.2.2.2.2.2]; exact h0
              · split
                · exact h0
                · split
                  · exact h0
                  · split_ifs
                    · exact h0
                    · split
                      · rw [(Fast.recvInputTag_eq_fields _ _ _ _).2.2.2.2.2.2.1,
                          (Fast.recvInput_fields _ _ _).2.2.2.2.1]; exact h0
                      · exact h0
                    · rw [(Fast.recvHints_spec _ _ _ _).1.voteOwnMsgs]; exact h0

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Handling a message keeps the early candidate values sent, and records only those of the message. -/
theorem handleMsg_hints (msg : Message) (s : Node) :
    (s.handleMsg msg).fast.hintOut = s.fast.hintOut ∧
    (s.handleMsg msg).fast.hintCount = s.fast.hintCount ∧
    (s.handleMsg msg).fast.hintFinalSent = s.fast.hintFinalSent ∧
    (∀ e ∈ (s.handleMsg msg).fast.hintMsgs, e ∈ s.fast.hintMsgs ∨
      ∃ h, decodeHint msg.2 = some h ∧ Fast.HintOf msg.1 h.2.1 h.2.2 s.fast e) ∧
    (∀ e ∈ (s.handleMsg msg).fast.hintFinalMsgs, e ∈ s.fast.hintFinalMsgs ∨
      ∃ h, decodeHint msg.2 = some h ∧ h.1 = true ∧ Fast.HintOf msg.1 h.2.1 h.2.2 s.fast e) ∧
    (∀ e ∈ (s.handleMsg msg).fast.hintRowMsgs, e ∈ s.fast.hintRowMsgs ∨
      ∃ h, decodeHintRow participants.length msg.1 msg.2 = some h ∧ e = (msg.1, h)) ∧
    s.fast.hintMsgs ⊆ (s.handleMsg msg).fast.hintMsgs ∧
    s.fast.hintFinalMsgs ⊆ (s.handleMsg msg).fast.hintFinalMsgs ∧
    s.fast.hint0Recv ⊆ (s.handleMsg msg).fast.hint0Recv ∧
    s.fast.hint1Recv ⊆ (s.handleMsg msg).fast.hint1Recv ∧
    s.fast.hintRowMsgs ⊆ (s.handleMsg msg).fast.hintRowMsgs ∧
    (∀ e ∈ (s.handleMsg msg).fast.hintChunkMsgs, e ∈ s.fast.hintChunkMsgs ∨
      ∃ h, decodeHint msg.2 = some h ∧ e.1 = msg.1 ∧ e.2.1 = h.2.1 ∧
        Fast.HintOf msg.1 h.2.1 h.2.2 s.fast (e.1, e.2.2)) := by
  have key : ∀ F' : Fast, Fast.SameHints s.fast F' →
      F'.hintOut = s.fast.hintOut ∧ F'.hintCount = s.fast.hintCount ∧
      F'.hintFinalSent = s.fast.hintFinalSent ∧
      (∀ e ∈ F'.hintMsgs, e ∈ s.fast.hintMsgs ∨
        ∃ h, decodeHint msg.2 = some h ∧ Fast.HintOf msg.1 h.2.1 h.2.2 s.fast e) ∧
      (∀ e ∈ F'.hintFinalMsgs, e ∈ s.fast.hintFinalMsgs ∨
        ∃ h, decodeHint msg.2 = some h ∧ h.1 = true ∧ Fast.HintOf msg.1 h.2.1 h.2.2 s.fast e) ∧
      (∀ e ∈ F'.hintRowMsgs, e ∈ s.fast.hintRowMsgs ∨
        ∃ h, decodeHintRow participants.length msg.1 msg.2 = some h ∧ e = (msg.1, h)) ∧
      s.fast.hintMsgs ⊆ F'.hintMsgs ∧ s.fast.hintFinalMsgs ⊆ F'.hintFinalMsgs ∧
      s.fast.hint0Recv ⊆ F'.hint0Recv ∧ s.fast.hint1Recv ⊆ F'.hint1Recv ∧
      s.fast.hintRowMsgs ⊆ F'.hintRowMsgs ∧
      (∀ e ∈ F'.hintChunkMsgs, e ∈ s.fast.hintChunkMsgs ∨
        ∃ h, decodeHint msg.2 = some h ∧ e.1 = msg.1 ∧ e.2.1 = h.2.1 ∧
          Fast.HintOf msg.1 h.2.1 h.2.2 s.fast (e.1, e.2.2)) := by
    rintro F' ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]
    exact ⟨rfl, rfl, rfl, fun e h => .inl h, fun e h => .inl h, fun e h => .inl h,
      List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _,
      List.Subset.refl _, fun e h => .inl h⟩
  have leaf : ∀ F0 : Fast, Fast.SameHints s.fast F0 →
      (F0.recvHints participants.length msg.1 msg.2).hintOut = s.fast.hintOut ∧
      (F0.recvHints participants.length msg.1 msg.2).hintCount = s.fast.hintCount ∧
      (F0.recvHints participants.length msg.1 msg.2).hintFinalSent = s.fast.hintFinalSent ∧
      (∀ e ∈ (F0.recvHints participants.length msg.1 msg.2).hintMsgs, e ∈ s.fast.hintMsgs ∨
        ∃ h, decodeHint msg.2 = some h ∧ Fast.HintOf msg.1 h.2.1 h.2.2 s.fast e) ∧
      (∀ e ∈ (F0.recvHints participants.length msg.1 msg.2).hintFinalMsgs, e ∈ s.fast.hintFinalMsgs ∨
        ∃ h, decodeHint msg.2 = some h ∧ h.1 = true ∧ Fast.HintOf msg.1 h.2.1 h.2.2 s.fast e) ∧
      (∀ e ∈ (F0.recvHints participants.length msg.1 msg.2).hintRowMsgs, e ∈ s.fast.hintRowMsgs ∨
        ∃ h, decodeHintRow participants.length msg.1 msg.2 = some h ∧ e = (msg.1, h)) ∧
      s.fast.hintMsgs ⊆ (F0.recvHints participants.length msg.1 msg.2).hintMsgs ∧
      s.fast.hintFinalMsgs ⊆ (F0.recvHints participants.length msg.1 msg.2).hintFinalMsgs ∧
      s.fast.hint0Recv ⊆ (F0.recvHints participants.length msg.1 msg.2).hint0Recv ∧
      s.fast.hint1Recv ⊆ (F0.recvHints participants.length msg.1 msg.2).hint1Recv ∧
      s.fast.hintRowMsgs ⊆ (F0.recvHints participants.length msg.1 msg.2).hintRowMsgs ∧
      (∀ e ∈ (F0.recvHints participants.length msg.1 msg.2).hintChunkMsgs, e ∈ s.fast.hintChunkMsgs ∨
        ∃ h, decodeHint msg.2 = some h ∧ e.1 = msg.1 ∧ e.2.1 = h.2.1 ∧
          Fast.HintOf msg.1 h.2.1 h.2.2 s.fast (e.1, e.2.2)) := by
    rintro F0 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    have hS := Fast.recvHints_spec participants.length msg.1 msg.2 F0
    have a1 := hS.1.hintOut
    have a2 := hS.1.hintCount
    have a3 := hS.1.hintFinalSent
    have b := hS.2.2.2.1
    have bf := hS.2.2.2.2.1
    have c := hS.2.2.1
    have d := hS.1.hintSub
    have df := hS.1.hintFinalSub
    have d0 := hS.1.hint0Sub
    have d1 := hS.1.hint1Sub
    have e' := hS.1.hintRowSub
    have hc' := hS.2.2.2.2.2.2
    unfold Fast.HintOf at b bf hc' ⊢
    rw [h1] at a1; rw [h2] at a2; rw [h3] at a3
    rw [h4] at b d
    rw [h5] at bf df
    rw [h6] at d0; rw [h7] at d1
    rw [h8] at c e'
    rw [h9] at b bf hc'
    exact ⟨a1, a2, a3, b, bf, c, d, df, d0, d1, e', hc'⟩
  obtain ⟨src, p⟩ := msg
  unfold Node.handleMsg Node.ordinaryMsg
  split
  · exact key _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [Fast.recv]
    split
    · split_ifs
      · exact key _ (Fast.recvVotePreNom_same _ _)
      · exact key _ (Fast.recvVoteOwn_same _ _)
      · exact key _ (Fast.recvVote_same _ _ _)
      · exact key _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact key _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · split
      · next hb =>
        subst hb
        split
        · split
          · exact key _ (Fast.recvInput_same _ _ _)
          · exact key _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · exact key _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · exact key _ (Fast.recvVote_same _ _ _)
        · split
          · exact key _ (Fast.recvVote_same _ _ _)
          · exact key _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · exact key _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · split
          · exact key _ (Fast.recvVote_same _ _ _)
          · split
            · exact key _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            · split
              · exact key _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              · exact leaf _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · split
        · exact key _ (Fast.recvVote_same _ _ _)
        · split
          · exact key _ (Fast.recvVoteOwn_same _ _)
          · split
            · exact key _ (Fast.recvVote_same _ _ _)
            · split
              · exact key _ (Fast.recvOwnRow_same _ _ _)
              · split
                · exact key _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                · split
                  · exact key _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                  · split_ifs
                    · exact key _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                    · split
                      · exact key _ (Fast.recvInputTag_same _ _ _ _)
                      · exact key _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                    · exact leaf _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Handling a message keeps `preNomOut`, preserves `preNomMsgs`, and adds entries only from
`decodePreNomVal` or `decodePreNomHint`. -/
theorem handleMsg_preNom (msg : Message) (s : Node) :
    (s.handleMsg msg).fast.preNomOut = s.fast.preNomOut ∧
    s.fast.preNomMsgs ⊆ (s.handleMsg msg).fast.preNomMsgs ∧
    ∀ e ∈ (s.handleMsg msg).fast.preNomMsgs, e ∈ s.fast.preNomMsgs ∨
      (∃ v, decodePreNomVal msg.2 = some v ∧ e = (msg.1, v)) ∨
      ∃ k, decodePreNomHint msg.2 = some k ∧ ∃ h ∈ s.fast.hintMsgs, ∃ w, h.1 = msg.1 ∧
        h.2[k]? = some w ∧ e = (msg.1, w) := by
  have h0 : ∀ F' : Fast, F'.preNomOut = s.fast.preNomOut → F'.preNomMsgs = s.fast.preNomMsgs →
      F'.preNomOut = s.fast.preNomOut ∧ s.fast.preNomMsgs ⊆ F'.preNomMsgs ∧
      ∀ e ∈ F'.preNomMsgs, e ∈ s.fast.preNomMsgs ∨
        (∃ v, decodePreNomVal msg.2 = some v ∧ e = (msg.1, v)) ∨
        ∃ k, decodePreNomHint msg.2 = some k ∧ ∃ h ∈ s.fast.hintMsgs, ∃ w, h.1 = msg.1 ∧
          h.2[k]? = some w ∧ e = (msg.1, w) := fun F' h1 h2 =>
    ⟨h1, h2 ▸ List.Subset.refl _, fun _ h => .inl (h2 ▸ h)⟩
  have hV : ∀ (src : ℕ) (o : Option ConsensusVal) (F : Fast),
      (F.recvVote src o).preNomOut = F.preNomOut ∧ (F.recvVote src o).preNomMsgs = F.preNomMsgs := by
    intro src o F; unfold Fast.recvVote; split_ifs <;> exact ⟨rfl, rfl⟩
  have hI : ∀ (src : ℕ) (v : ConsensusVal) (F : Fast),
      (F.recvInput src v).preNomOut = F.preNomOut ∧ (F.recvInput src v).preNomMsgs = F.preNomMsgs := by
    intro src v F; unfold Fast.recvInput; dsimp only; split_ifs
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact hV _ _ _
    · exact ⟨rfl, rfl⟩
  have hVO : ∀ (src : ℕ) (F : Fast),
      (F.recvVoteOwn src).preNomOut = F.preNomOut ∧ (F.recvVoteOwn src).preNomMsgs = F.preNomMsgs := by
    intro src F; unfold Fast.recvVoteOwn; dsimp only
    have hb : (if inNats src F.voteOwnMsgs then F else { F with voteOwnMsgs := F.voteOwnMsgs ++ [src] }).preNomOut = F.preNomOut ∧
        (if inNats src F.voteOwnMsgs then F else { F with voteOwnMsgs := F.voteOwnMsgs ++ [src] }).preNomMsgs = F.preNomMsgs := by
      split_ifs <;> exact ⟨rfl, rfl⟩
    cases List.find? _ _ with
    | none => exact hb
    | some p => exact ⟨(hV _ _ _).1.trans hb.1, (hV _ _ _).2.trans hb.2⟩
  have hOR : ∀ (src : ℕ) (b : FullRow) (F : Fast),
      (F.recvOwnRow src b).preNomOut = F.preNomOut ∧ (F.recvOwnRow src b).preNomMsgs = F.preNomMsgs := by
    intro src b F; unfold Fast.recvOwnRow; exact hV _ _ _
  have leaf : ∀ F0 : Fast, F0.preNomOut = s.fast.preNomOut → F0.preNomMsgs = s.fast.preNomMsgs →
      F0.hintMsgs = s.fast.hintMsgs →
      (F0.recvHints participants.length msg.1 msg.2).preNomOut = s.fast.preNomOut ∧
      s.fast.preNomMsgs ⊆ (F0.recvHints participants.length msg.1 msg.2).preNomMsgs ∧
      ∀ e ∈ (F0.recvHints participants.length msg.1 msg.2).preNomMsgs, e ∈ s.fast.preNomMsgs ∨
        (∃ v, decodePreNomVal msg.2 = some v ∧ e = (msg.1, v)) ∨
        ∃ k, decodePreNomHint msg.2 = some k ∧ ∃ h ∈ s.fast.hintMsgs, ∃ w, h.1 = msg.1 ∧
          h.2[k]? = some w ∧ e = (msg.1, w) := by
    intro F0 h1 h2 h3
    have hK := (Fast.recvHints_spec participants.length msg.1 msg.2 F0).1
    have hN := Fast.recvHints_preNomMsgs participants.length msg.1 msg.2 F0
    refine ⟨hK.preNomOut.trans h1, h2 ▸ hK.preNomSub, fun e he => ?_⟩
    rw [h2, h3] at hN
    exact hN e he
  obtain ⟨src, p⟩ := msg
  unfold Node.handleMsg Node.ordinaryMsg
  split
  · exact h0 _ rfl rfl
  · simp only [Fast.recv]
    split
    · split_ifs
      · exact h0 _ (Fast.recvVotePreNom_fields _ _).2.2.2.2.2.2.2.2.1
          (Fast.recvVotePreNom_fields _ _).2.2.2.2.2.2.2.2.2.1
      · exact h0 _ (hVO _ _).1 (hVO _ _).2
      · exact h0 _ (hV _ _ _).1 (hV _ _ _).2
      · exact h0 _ rfl rfl
      · exact h0 _ rfl rfl
    · split
      · next hb =>
        subst hb
        split
        · split
          · exact h0 _ (hI _ _ _).1 (hI _ _ _).2
          · exact h0 _ rfl rfl
        · exact h0 _ rfl rfl
        · exact h0 _ (hV _ _ _).1 (hV _ _ _).2
        · split
          · exact h0 _ (hV _ _ _).1 (hV _ _ _).2
          · exact h0 _ rfl rfl
        · exact h0 _ rfl rfl
        · split
          · exact h0 _ (hV _ _ _).1 (hV _ _ _).2
          · split
            · exact h0 _ rfl rfl
            · split
              · exact h0 _ rfl rfl
              · exact leaf _ rfl rfl rfl
      · split
        · exact h0 _ (hV _ _ _).1 (hV _ _ _).2
        · split
          · exact h0 _ (hVO _ _).1 (hVO _ _).2
          · split
            · exact h0 _ (hV _ _ _).1 (hV _ _ _).2
            · split
              · exact h0 _ (hOR _ _ _).1 (hOR _ _ _).2
              · split
                · exact h0 _ rfl rfl
                · split
                  · exact h0 _ rfl rfl
                  · split_ifs
                    · exact h0 _ rfl rfl
                    · split
                      · exact h0 _ ((Fast.recvInputTag_eq_fields _ _ _ _).2.2.2.2.2.2.2.2.2.1.trans (hI _ _ _).1)
                          ((Fast.recvInputTag_eq_fields _ _ _ _).2.2.2.2.2.2.2.2.2.2.trans (hI _ _ _).2)
                      · exact h0 _ rfl rfl
                    · exact leaf _ rfl rfl rfl

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Handling a message does not change what the node has sent and its vote, and keeps the recorded votes. -/
theorem ordinaryMsg_fast (msg : Message) (s : Node) :
    ((s.ordinaryMsg msg).fast.inSent = s.fast.inSent ∧
      (s.ordinaryMsg msg).fast.pingSent = s.fast.pingSent) ∧
      (s.ordinaryMsg msg).fast.vote = s.fast.vote ∧
      s.fast.voteMsgs ⊆ (s.ordinaryMsg msg).fast.voteMsgs := by
  have hV : ∀ (src : ℕ) (o : Option ConsensusVal) (F : Fast),
      ((F.recvVote src o).inSent = F.inSent ∧ (F.recvVote src o).pingSent = F.pingSent) ∧
        (F.recvVote src o).vote = F.vote ∧ F.voteMsgs ⊆ (F.recvVote src o).voteMsgs := fun src o F => by
    refine ⟨?_, ?_, Fast.recvVote_subset _ _ _⟩ <;> unfold Fast.recvVote <;> split_ifs <;>
      first | exact ⟨rfl, rfl⟩ | rfl
  have hO : ∀ (src : ℕ) (b : FullRow) (F : Fast),
      ((F.recvOwnRow src b).inSent = F.inSent ∧ (F.recvOwnRow src b).pingSent = F.pingSent) ∧
        (F.recvOwnRow src b).vote = F.vote ∧ F.voteMsgs ⊆ (F.recvOwnRow src b).voteMsgs := fun src b F => by
    have hf := Fast.recvOwnRow_fields src b F
    rw [hf.2.1, hf.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.2.1]
    exact ⟨⟨rfl, rfl⟩, rfl, Fast.recvVote_subset _ _ _⟩
  have hVO : ∀ (src : ℕ) (F : Fast),
      ((F.recvVoteOwn src).inSent = F.inSent ∧ (F.recvVoteOwn src).pingSent = F.pingSent) ∧
        (F.recvVoteOwn src).vote = F.vote ∧ F.voteMsgs ⊆ (F.recvVoteOwn src).voteMsgs := fun src F => by
    have hf := Fast.recvVoteOwn_fields src F
    exact ⟨⟨hf.2.1, hf.2.2.1⟩, hf.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.1⟩
  have hI : ∀ (src : ℕ) (v : ConsensusVal) (F : Fast),
      ((F.recvInput src v).inSent = F.inSent ∧ (F.recvInput src v).pingSent = F.pingSent) ∧
        (F.recvInput src v).vote = F.vote ∧ F.voteMsgs ⊆ (F.recvInput src v).voteMsgs := fun src v F => by
    have hf := Fast.recvInput_fields src v F
    exact ⟨⟨hf.1, hf.2.1⟩, hf.2.2.2.1, hf.2.2.2.2.2.2.1⟩
  have h0 : (s.fast.inSent = s.fast.inSent ∧ s.fast.pingSent = s.fast.pingSent) ∧
      s.fast.vote = s.fast.vote ∧ s.fast.voteMsgs ⊆ s.fast.voteMsgs :=
    ⟨⟨rfl, rfl⟩, rfl, List.Subset.refl _⟩
  unfold Node.ordinaryMsg
  split
  · exact h0
  · simp only [Fast.recv]
    split
    · split_ifs
      · have hf := Fast.recvVotePreNom_fields msg.1 s.fast
        exact ⟨⟨hf.2.1, hf.2.2.1⟩, hf.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.1⟩
      · exact hVO _ _
      · exact hV _ _ _
      · exact h0
      · exact h0
    · split
      · split
        · split
          · exact hI _ _ _
          · exact h0
        · exact h0
        · exact hV _ _ _
        · split
          · exact hV _ _ _
          · exact h0
        · exact h0
        · split
          · exact hV _ _ _
          · split
            · exact h0
            · split
              · exact h0
              · exact ⟨⟨(Fast.recvHints_spec _ _ _ _).1.inSent, (Fast.recvHints_spec _ _ _ _).1.pingSent⟩, (Fast.recvHints_spec _ _ _ _).1.vote, fun x hx => (Fast.recvHints_spec _ _ _ _).1.voteSub hx⟩
      · split
        · exact hV _ _ _
        · split
          · exact hVO _ _
          · split
            · exact hV _ _ _
            · split
              · exact hO _ _ _
              · split
                · exact h0
                · split
                  · exact h0
                  · split_ifs
                    · exact h0
                    · split
                      · rw [(Fast.recvInputTag_eq_fields _ _ _ _).2.1,
                          (Fast.recvInputTag_eq_fields _ _ _ _).2.2.1,
                          (Fast.recvInputTag_eq_fields _ _ _ _).2.2.2.2.1,
                          (Fast.recvInputTag_eq_fields _ _ _ _).2.2.2.2.2.1]
                        exact hI _ _ _
                      · exact h0
                    · exact ⟨⟨(Fast.recvHints_spec _ _ _ _).1.inSent, (Fast.recvHints_spec _ _ _ _).1.pingSent⟩, (Fast.recvHints_spec _ _ _ _).1.vote, fun x hx => (Fast.recvHints_spec _ _ _ _).1.voteSub hx⟩

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem handleMsg_fast (msg : Message) (s : Node) :
    ((s.handleMsg msg).fast.inSent = s.fast.inSent ∧
      (s.handleMsg msg).fast.pingSent = s.fast.pingSent) ∧
      (s.handleMsg msg).fast.vote = s.fast.vote ∧
      s.fast.voteMsgs ⊆ (s.handleMsg msg).fast.voteMsgs := by
  obtain ⟨ha, hb, hc⟩ := ordinaryMsg_fast msg s
  exact ⟨ha, hb, fun _ hx => ordinary_votes msg s (hc hx)⟩

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Handling a message keeps the recorded inputs, at most one for each sender, and the recorded pings. -/
theorem handleMsg_msgs (msg : Message) (s : Node) :
    s.fast.inMsgs ⊆ (s.handleMsg msg).fast.inMsgs ∧
      s.fast.pingMsgs ⊆ (s.handleMsg msg).fast.pingMsgs ∧
      ((s.fast.inMsgs.map Prod.fst).Nodup → ((s.handleMsg msg).fast.inMsgs.map Prod.fst).Nodup) := by
  have hV : ∀ (src : ℕ) (o : Option ConsensusVal) (F : Fast),
      F.inMsgs ⊆ (F.recvVote src o).inMsgs ∧ F.pingMsgs ⊆ (F.recvVote src o).pingMsgs ∧
        ((F.inMsgs.map Prod.fst).Nodup → ((F.recvVote src o).inMsgs.map Prod.fst).Nodup) :=
      fun src o F => by
    unfold Fast.recvVote
    split_ifs <;> exact ⟨List.Subset.refl _, List.Subset.refl _, id⟩
  have hO : ∀ (src : ℕ) (b : FullRow) (F : Fast),
      F.inMsgs ⊆ (F.recvOwnRow src b).inMsgs ∧ F.pingMsgs ⊆ (F.recvOwnRow src b).pingMsgs ∧
        ((F.inMsgs.map Prod.fst).Nodup → ((F.recvOwnRow src b).inMsgs.map Prod.fst).Nodup) :=
      fun src b F => by
    have hf := Fast.recvOwnRow_fields src b F
    rw [hf.1, hf.2.2.2.1]
    exact ⟨List.Subset.refl _, List.Subset.refl _, id⟩
  have hVO : ∀ (src : ℕ) (F : Fast),
      F.inMsgs ⊆ (F.recvVoteOwn src).inMsgs ∧ F.pingMsgs ⊆ (F.recvVoteOwn src).pingMsgs ∧
        ((F.inMsgs.map Prod.fst).Nodup → ((F.recvVoteOwn src).inMsgs.map Prod.fst).Nodup) :=
      fun src F => by
    have hf := Fast.recvVoteOwn_fields src F
    rw [hf.1, hf.2.2.2.1]
    exact ⟨List.Subset.refl _, List.Subset.refl _, id⟩
  have h0 : s.fast.inMsgs ⊆ s.fast.inMsgs ∧ s.fast.pingMsgs ⊆ s.fast.pingMsgs ∧
      ((s.fast.inMsgs.map Prod.fst).Nodup → (s.fast.inMsgs.map Prod.fst).Nodup) :=
    ⟨List.Subset.refl _, List.Subset.refl _, id⟩
  unfold Node.handleMsg Node.ordinaryMsg
  split
  · exact h0
  · simp only [Fast.recv]
    split
    · split_ifs
      · have hf := Fast.recvVotePreNom_fields msg.1 s.fast
        rw [hf.1, hf.2.2.2.1]; exact h0
      · exact hVO _ _
      · exact hV _ _ _
      · exact h0
      · exact h0
    · split
      · split
        · split
          · refine ⟨?_, (Fast.recvInput_fields _ _ _).2.2.1 ▸ List.Subset.refl _, Fast.recvInput_unique _ _ _⟩
            rw [Fast.recvInput_inMsgs]
            split_ifs
            · exact List.Subset.refl _
            · exact List.subset_append_left _ _
          · exact h0
        · exact ⟨List.Subset.refl _, List.subset_cons_self _ _, id⟩
        · exact hV _ _ _
        · split
          · exact hV _ _ _
          · exact h0
        · exact h0
        · split
          · exact hV _ _ _
          · split
            · exact h0
            · split
              · exact h0
              · rw [(Fast.recvHints_spec _ _ _ _).1.inMsgs, (Fast.recvHints_spec _ _ _ _).1.pingMsgs]; exact h0
      · split
        · exact hV _ _ _
        · split
          · exact hVO _ _
          · split
            · exact hV _ _ _
            · split
              · exact hO _ _ _
              · split
                · exact h0
                · split
                  · exact h0
                  · split_ifs
                    · exact h0
                    · split
                      · rw [(Fast.recvInputTag_eq_fields _ _ _ _).1,
                          (Fast.recvInputTag_eq_fields _ _ _ _).2.2.2.1]
                        refine ⟨?_, (Fast.recvInput_fields _ _ _).2.2.1 ▸ List.Subset.refl _, Fast.recvInput_unique _ _ _⟩
                        rw [Fast.recvInput_inMsgs]
                        split_ifs
                        · exact List.Subset.refl _
                        · exact List.subset_append_left _ _
                      · exact h0
                    · rw [(Fast.recvHints_spec _ _ _ _).1.inMsgs, (Fast.recvHints_spec _ _ _ _).1.pingMsgs]; exact h0

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Handling a ping records its sender. -/
theorem handleMsg_ping (src : ℕ) (s : Node) :
    src ∈ (s.handleMsg (src, encodePing)).fast.pingMsgs := by
  have h1 : decodeActivated encodePing = none := by
    simp [encodePing, decodeActivated]
  simp only [Node.handleMsg, Node.ordinaryMsg, h1]
  simp [encodePing, Fast.recv]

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

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.isValid_iff {votes : List ConsensusVal} {v : ConsensusVal} :
    isValid votes v = true ↔ v ∈ votes := by
  refine ⟨mem_of_isValid, fun h => ?_⟩
  simp only [isValid, List.any_eq_true, bytesEqual_eq, decide_eq_true_eq]
  exact ⟨v, h, rfl⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.minVal_mem {l : List ConsensusVal} {v : ConsensusVal} (h : minVal l = some v) :
    v ∈ l := by
  induction l generalizing v with
  | nil => cases h
  | cons a l ih =>
    unfold minVal at h
    split at h
    · cases h
      exact List.mem_cons_self
    · next w hw =>
      split_ifs at h
      · cases h
        exact List.mem_cons_of_mem _ (ih hw)
      · cases h
        exact List.mem_cons_self

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.minVal_ne_none {l : List ConsensusVal} (h : l ≠ []) : minVal l ≠ none := by
  cases l with
  | nil => exact absurd rfl h
  | cons a l =>
    unfold minVal
    split
    · simp
    · split_ifs <;> simp

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- A valid input is a valid vote and the recorded input of a participant. -/
theorem _root_.Das.Fast.mem_validInputs {votes : List ConsensusVal} {F : Fast} {j : ℕ}
    {v : ConsensusVal} (h : (j, v) ∈ F.validInputs votes) :
    j ∈ participants ∧ (j, v) ∈ F.inMsgs ∧ v ∈ votes := by
  obtain ⟨j', hj, hb⟩ := List.mem_filterMap.1 h
  obtain ⟨m, hm1, hm2⟩ := Option.bind_eq_some_iff.1 hb
  have h4 := List.find?_some hm1
  simp only [decide_eq_true_eq] at h4
  split_ifs at hm2 with hc
  cases hm2
  refine ⟨hj, ?_, mem_of_isValid hc⟩
  rw [← h4]
  exact List.mem_of_find?_eq_some hm1

omit [ConsensusParticipant] [ConsensusCommittee] in
/-- A list of inputs with one input for each sender finds an input by its sender. -/
theorem _root_.Das.Fast.find_input {l : List (ℕ × ConsensusVal)} {j : ℕ} {v : ConsensusVal}
    (hn : (l.map Prod.fst).Nodup) (hm : (j, v) ∈ l) :
    (l.find? fun m => decide (m.1 = j)) = some (j, v) := by
  induction l with
  | nil => cases hm
  | cons m l ih =>
    have hnd := List.nodup_cons.1 hn
    rcases List.mem_cons.1 hm with he | hm
    · subst he
      simp
    · have hne : m.1 ≠ j := fun he =>
        hnd.1 (he.symm ▸ List.mem_map.2 ⟨(j, v), hm, rfl⟩)
      simpa [List.find?_cons, hne] using ih hnd.2 hm

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.Fast.mem_validInputs_of {votes : List ConsensusVal} {F : Fast} {j : ℕ}
    {v : ConsensusVal} (hn : (F.inMsgs.map Prod.fst).Nodup) (hj : j ∈ participants)
    (hm : (j, v) ∈ F.inMsgs) (hv : v ∈ votes) : (j, v) ∈ F.validInputs votes := by
  refine List.mem_filterMap.2 ⟨j, hj, ?_⟩
  rw [Fast.find_input hn hm, Option.bind_some, if_pos (isValid_iff.2 hv)]

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.Fast.validInputs_length_le (votes : List ConsensusVal) (F : Fast) :
    (F.validInputs votes).length ≤ participants.length := List.length_filterMap_le _ _

variable [ConsensusValSerial] in
/-- With `f = 0` the only participant is a quorum: a node with the valid inputs of a quorum has those of all
participants. -/
theorem _root_.Das.Fast.pos_of_ready (f : ℕ) [StandardConfig f] {votes : List ConsensusVal} {F : Fast}
    (hn : (F.inMsgs.map Prod.fst).Nodup) (hr : F.ready votes = true)
    (hl : (F.validInputs votes).length ≠ participants.length) : 1 ≤ f := by
  by_contra hf
  have hf0 : f = 0 := by omega
  subst hf0
  unfold Fast.ready at hr
  rw [isQuorumB_eq, decide_eq_true_iff] at hr
  obtain ⟨q, hq, hsub⟩ := hr
  have hlen := quorum_len 0 hq
  have hp := byzantine_participant_len 0
  obtain ⟨j, hj⟩ := List.exists_mem_of_length_pos (l := q) (by omega)
  obtain ⟨⟨j', v⟩, hm, rfl⟩ := List.mem_map.1 (hsub hj)
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hm
  have h3 := Fast.mem_validInputs_of hn (quorum_valid 0 hq hj) h1 (mem_of_isValid h2)
  have h4 := List.length_pos_of_mem h3
  have h5 := F.validInputs_length_le votes
  omega

omit [ConsensusCommittee] in
theorem _root_.Das.Fast.mem_voters {F : Fast} {p : Option ConsensusVal → Bool} {n : ℕ} :
    n ∈ F.voters p ↔ n ∈ participants ∧ ∃ o, (n, o) ∈ F.voteMsgs ∧ p o = true := by
  simp only [Fast.voters, List.mem_filter, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨⟨a, o⟩, h1, rfl, h2⟩
    exact ⟨o, h1, h2⟩
  · rintro ⟨o, h1, h2⟩
    exact ⟨_, h1, rfl, h2⟩

theorem _root_.Das.Fast.sendInput_fields (nid : ℕ) (proposal : Option ConsensusVal)
    (votes : List ConsensusVal) (adv : Option ConsensusVal) [ConsensusValSerial] (F : Fast) :
    (F.sendInput nid proposal votes adv).1 =
      { F with
        inSent := (F.sendInput nid proposal votes adv).1.inSent,
        crhPhase := (F.sendInput nid proposal votes adv).1.crhPhase } := by
  unfold Fast.sendInput
  cases h1 : F.inSent
  · simp only [Bool.false_eq_true, ite_false]
    cases adv with
    | none => rfl
    | some v =>
      dsimp only
      by_cases h73 : (participants.length == 7 && fullStateSize == 3) = true
      · simp only [h73, ite_true]
        cases proposal with
        | none => rfl
        | some p => dsimp only; split_ifs <;> rfl
      · simp only [h73, ite_false]; rfl
  · simp only [ite_true]
    split_ifs <;> rfl

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.sendPing_fields (votes : List ConsensusVal) (F : Fast) :
    (F.sendPing votes).1 = { F with pingSent := (F.sendPing votes).1.pingSent } := by
  unfold Fast.sendPing
  split_ifs <;> rfl

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.mem_sendPing {votes : List ConsensusVal} {F : Fast} {p : ByteString}
    (h : p ∈ (F.sendPing votes).2) : p = encodePing := by
  unfold Fast.sendPing at h
  split_ifs at h
  · exact List.mem_singleton.1 h
  · simp at h

variable [ConsensusValSerial] in
/-- A new ping is sent. -/
theorem _root_.Das.Fast.sendPing_new {votes : List ConsensusVal} {F : Fast}
    (h : (F.sendPing votes).1.pingSent = true) :
    F.pingSent = true ∨ encodePing ∈ (F.sendPing votes).2 := by
  unfold Fast.sendPing at h ⊢
  split_ifs at h ⊢
  · exact .inr (List.mem_singleton_self _)
  · exact .inl h

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.sendPing_mono {votes : List ConsensusVal} {F : Fast}
    (h : F.pingSent = true) : (F.sendPing votes).1.pingSent = true := by
  unfold Fast.sendPing
  split_ifs
  · rfl
  · exact h

variable [ConsensusValSerial] in
/-- A node with the valid inputs of a quorum has either voted, broadcast two early candidate chunks,
or sent its ping after a send. -/
theorem _root_.Das.Fast.sendPing_ready {votes : List ConsensusVal} {F : Fast}
    (h : F.ready votes = true) :
    F.vote ≠ none ∨ 2 ≤ F.hintCount ∨ (F.sendPing votes).1.pingSent = true := by
  unfold Fast.sendPing
  split_ifs with hc
  · exact .inr (.inr rfl)
  · by_cases hv : F.vote = none
    · by_cases hh : F.hintCount < 2
      · right; right
        have h1 : F.vote.isNone = true := Option.isNone_iff_eq_none.2 hv
        have h2 : decide (F.hintCount < 2) = true := decide_eq_true hh
        simpa [h, h1, h2] using hc
      · exact .inr (.inl (Nat.le_of_not_lt hh))
    · exact .inl hv

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.earlyRowQuorum_spec {nid : ℕ} {c : List (ℕ × ConsensusVal)}
    {votes : List ConsensusVal} {F : Fast} {S : List ℕ}
    (h : F.earlyRowQuorum nid c votes = some S) :
    S.length ≤ participants.length ∧ S ⊆ participants ∧ participants.length = 7 := by
  by_cases hn : participants.length = 7
  · simp only [Fast.earlyRowQuorum, if_pos hn] at h
    split at h
    · cases h
      exact ⟨List.length_filter_le _ _, List.filter_subset_self _, hn⟩
    · contradiction
  · simp [Fast.earlyRowQuorum, hn] at h

variable [ConsensusValSerial] in
/-- Any quorum `S` returned by `Fast.rowTarget` satisfies `S.length ≤ participants.length`,
`S ⊆ participants`, and either `F.ready votes = true` or `participants.length = 7`. -/
theorem _root_.Das.Fast.rowTarget_spec {nid : ℕ} {votes : List ConsensusVal} {F : Fast} {S : List ℕ}
    (h : F.rowTarget nid (F.validInputs votes) votes = some S) :
    S.length ≤ participants.length ∧ S ⊆ participants ∧
      (F.ready votes = true ∨ participants.length = 7) := by
  unfold Fast.rowTarget at h
  cases he : F.earlyRowQuorum nid (F.validInputs votes) votes with
  | some S0 =>
    rw [he] at h
    cases h
    obtain ⟨hl, hs, hq⟩ := Fast.earlyRowQuorum_spec he
    exact ⟨hl, hs, .inr hq⟩
  | none =>
    rw [he] at h
    dsimp only at h
    split at h
    · next hrg =>
      cases h
      rw [Bool.and_eq_true] at hrg
      refine ⟨by rw [List.length_map]; exact Fast.validInputs_length_le _ _, ?_, .inl hrg.1⟩
      intro j hj
      obtain ⟨⟨j', v⟩, h6, rfl⟩ := List.mem_map.1 hj
      exact (Fast.mem_validInputs h6).1
    · cases h

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.castVote_fields (nid : ℕ) (proposal : Option ConsensusVal)
    (votes : List ConsensusVal) (tro : Bool) (F : Fast) :
    (F.castVote nid proposal votes tro).1 = { F with
      vote := (F.castVote nid proposal votes tro).1.vote
      grp := { F.grp with row := (F.castVote nid proposal votes tro).1.grp.row } } := by
  unfold Fast.castVote
  split
  · rfl
  · dsimp only
    split_ifs
    · rfl
    · split
      · split_ifs <;> rfl
      · rfl
    · split
      · split
        · split_ifs <;> exact Fast.castRow_fields _ _ _ _ _
        · rfl
      · rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
private theorem mem_sortByHead16 {l : List ConsensusVal} {z : ConsensusVal}
    (hz : z ∈ sortByHead16 l) : z ∈ l := by
  have hmem : ∀ (a : ConsensusVal) (l : List ConsensusVal) (z : ConsensusVal),
      z ∈ insertByHead16 a l → z = a ∨ z ∈ l := by
    intro a l z
    induction l with
    | nil => simp [insertByHead16]
    | cons y ys ih =>
      simp only [insertByHead16]
      split_ifs
      · intro hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact .inl rfl
        · exact .inr hz
      · intro hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact .inr List.mem_cons_self
        · exact (ih hz).imp id (List.mem_cons_of_mem y)
  induction l with
  | nil => simp [sortByHead16] at hz
  | cons a l ih =>
    rcases hmem a (sortByHead16 l) z hz with rfl | hz
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem a (ih hz)

variable [ConsensusValSerial] in
/-- A new row is cast together with a blank vote, by a node with the valid inputs of a quorum of nodes, but
not of all participants. Its full-list values are valid votes, and its body matches the sender's role
in `rowFull` / `rowKeep`. -/
theorem _root_.Das.Fast.castVote_row {nid : ℕ} {proposal : Option ConsensusVal}
    {votes : List ConsensusVal} {tro : Bool} {F : Fast} {b : Row} (hH : hint48Sender nid ≠ true → F.hintOut ⊆ votes)
    (h : (F.castVote nid proposal votes tro).1.grp.row = some b) :
    F.grp.row = some b ∨ ((F.castVote nid proposal votes tro).1.vote = some none ∧ F.vote = none ∧
      b.1.length ≤ participants.length ∧ b.1 ⊆ participants ∧
      (∀ L, b.2 = .full L → L ⊆ votes) ∧
      (nid ∈ rowFull b.1 → ∃ L, b.2 = .full L) ∧
      (nid ∈ rowKeep b.1 → nid ∉ rowFull b.1 → ∃ P, b.2 = .pref P) ∧
      ((F.ready votes = true ∧ (F.validInputs votes).length ≠ participants.length) ∨
        participants.length = 7)) := by
  unfold Fast.castVote at h ⊢
  split at h
  · exact .inl h
  · next h0 =>
    dsimp only at h ⊢
    split_ifs at h ⊢ with h1 h2
    · exact .inl h
    · split at h
      · split_ifs at h <;> exact .inl h
      · exact .inl h
    · cases hrt : F.rowTarget nid (F.validInputs votes) votes with
      | none => rw [hrt] at h; exact .inl h
      | some S =>
        rw [hrt] at h
        dsimp only at h ⊢
        obtain ⟨hSlen, hSsub, hSrq⟩ := Fast.rowTarget_spec hrt
        have hrfq : (F.ready votes = true ∧ (F.validInputs votes).length ≠ participants.length) ∨
            participants.length = 7 :=
          hSrq.imp (fun hr => ⟨hr, by intro heq; apply h2; simp [heq]⟩) id
        split at h
        · next v hv =>
          split_ifs at h ⊢ with hown
          · have hrf : nid ∈ rowFull S := by
              cases hp : proposal with
              | none => simp [hp] at hown
              | some pv =>
                simp only [hp, Bool.and_eq_true, inNats_iff] at hown
                exact hown.2.1
            have hrow := Fast.castRow_row hH (fun L hL => by
              obtain rfl : _ = L := RowBody.full.inj hL
              intro x hx
              rcases List.mem_cons.1 hx with rfl | hx
              · obtain ⟨⟨j, w⟩, he, hw⟩ := List.mem_map.1 (minVal_mem hv)
                dsimp only at hw
                subst hw
                exact (Fast.mem_validInputs he).2.2
              · exact List.filter_subset_self _ (mem_sortByHead16 hx)) h
            refine .inr ⟨Fast.castRow_vote _ _ _ _ _, h0, hrow.1 ▸ hSlen, hrow.1 ▸ hSsub, hrow.2.1,
              fun _ => hrow.2.2.1 ⟨_, rfl⟩,
              fun _ hn => absurd (by rw [hrow.1]; exact hrf) hn, hrfq⟩
          · have hrow := Fast.castRow_row hH (fun L hL => by
              change rowBody _ _ _ _ = RowBody.full L at hL
              unfold rowBody rowValues at hL
              split_ifs at hL
              · cases hL
                exact List.nil_subset _
              · cases hL
                intro x hx
                exact List.filter_subset_self _ (mem_sortByHead16 hx)
              · cases hL
                exact List.nil_subset _) h
            refine .inr ⟨Fast.castRow_vote _ _ _ _ _, h0, hrow.1 ▸ hSlen, hrow.1 ▸ hSsub, hrow.2.1, ?_, ?_, hrfq⟩
            · intro hrf
              rw [hrow.1] at hrf
              refine hrow.2.2.1 ?_
              change ∃ L, rowBody _ _ _ _ = RowBody.full L
              unfold rowBody
              rw [if_pos ((inNats_iff _ _).2 hrf)]
              exact ⟨_, rfl⟩
            · intro hrk hrf
              rw [hrow.1] at hrk hrf
              refine hrow.2.2.2 ?_
              change ∃ P, rowBody _ _ _ _ = RowBody.pref P
              unfold rowBody
              rw [if_neg (fun hm => hrf ((inNats_iff _ _).1 hm)), if_pos ((inNats_iff _ _).2 hrk)]
              exact ⟨_, rfl⟩
        · exact .inl h

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.castVote_row_mono {nid : ℕ} {proposal : Option ConsensusVal}
    {votes : List ConsensusVal} {tro : Bool} {F : Fast}
    (hv : ∀ b, F.grp.row = some b → F.vote ≠ none) {b : Row}
    (h : F.grp.row = some b) : (F.castVote nid proposal votes tro).1.grp.row = some b := by
  unfold Fast.castVote
  split
  · exact h
  · next h0 => exact absurd h0 (hv b h)

variable [ConsensusValSerial] in
/-- Scheduling can only discard candidates. -/
theorem _root_.Das.Fast.slotChoices_sub (nid : ℕ) (c : List (ℕ × ConsensusVal)) (F : Fast) :
    F.slotChoices nid c ⊆ c := by
  unfold Fast.slotChoices
  split_ifs <;> first | exact List.filter_subset_self _ | exact List.nil_subset _ | exact List.Subset.refl _

variable [ConsensusValSerial] in
/-- A new vote is blank, or for a valid vote that is the recorded input of a participant; in the
second case the node does not have the TRO output of round `0`. -/
theorem _root_.Das.Fast.castVote_vote {nid : ℕ} {proposal : Option ConsensusVal}
    {votes : List ConsensusVal} {tro : Bool} {F : Fast} {v : ConsensusVal}
    (h : (F.castVote nid proposal votes tro).1.vote = some (some v)) :
    F.vote = some (some v) ∨ (F.vote = none ∧ tro = false ∧ v ∈ votes ∧
      ∃ j ∈ participants, (j, v) ∈ F.inMsgs) := by
  unfold Fast.castVote at h
  split at h
  · exact .inl h
  · next h0 =>
    dsimp only at h
    split_ifs at h with h1 h2
    · cases h
    · split at h
      · next w hw =>
        split_ifs at h <;>
        · cases h
          refine .inr ⟨h0, by simpa using h1, ?_⟩
          obtain ⟨⟨j, u⟩, he, hu⟩ := List.mem_map.1 (minVal_mem hw)
          dsimp only at hu
          subst hu
          obtain ⟨h4, h5, h6⟩ := Fast.mem_validInputs (Fast.slotChoices_sub _ _ _ he)
          exact ⟨h6, j, h4, h5⟩
      · cases h
    · split at h
      · split at h
        · split_ifs at h <;>
          · rw [Fast.castRow_vote] at h
            cases h
        · cases h
      · rw [h0] at h
        cases h

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.castVote_mono {nid : ℕ} {proposal : Option ConsensusVal}
    {votes : List ConsensusVal} {tro : Bool} {F : Fast} {o : Option ConsensusVal}
    (h : F.vote = some o) : (F.castVote nid proposal votes tro).1.vote = some o := by
  unfold Fast.castVote
  rw [h]
  exact h

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.mem_castVote {nid : ℕ} {proposal : Option ConsensusVal}
    {votes : List ConsensusVal} {tro : Bool} {F : Fast} {p : ByteString}
    (h : p ∈ (F.castVote nid proposal votes tro).2) :
    (∃ o, (F.castVote nid proposal votes tro).1.vote = some o ∧ p = encodeVote o) ∨
      (∃ v, proposal = some v ∧ (F.castVote nid proposal votes tro).1.vote = some (some v) ∧
        p = encodeVoteOwnFor nid) ∨
      (∃ b, (F.castVote nid proposal votes tro).1.grp.row = some b ∧
        (F.castVote nid proposal votes tro).1.vote = some none ∧ p = encodeCast b) ∨
      (∃ S v L, proposal = some v ∧ (F.castVote nid proposal votes tro).1.grp.row = some (S, .full (v :: L)) ∧
        (F.castVote nid proposal votes tro).1.vote = some none ∧ p = encodeCastOwn S v L) ∨
      (∃ S isFinal body, (F.castVote nid proposal votes tro).1.grp.row =
          some (S, resolveHintBody F.hintOut body) ∧
        (isFinal = true → F.hintFinalSent = true) ∧
        nodesOfMask (maskOfNodes S) = S ∧
        (F.castVote nid proposal votes tro).1.vote = some none ∧
        p = encodeHintRow nid S F.hintOut.length isFinal body) ∨
      (∃ v k, (F.castVote nid proposal votes tro).1.vote = some (some v) ∧ F.voteTicks = 0 ∧
        hintVoteAt F.hintOut (transmittedKey k) = some v ∧ p = encodeHintVote k) ∨
      (∃ v, isZeroPreNom nid = true ∧ F.preNomOut = some v ∧ (F.castVote nid proposal votes tro).1.vote = some (some v) ∧
        p = encodeVotePreNom) ∨
      ∃ b, (F.castVote nid proposal votes tro).1.grp.row = some b ∧
        (F.castVote nid proposal votes tro).1.vote = some none ∧
        (isZeroStubRow nid = true ∧ 5 ≤ participants.length ∧ b = zeroRow nid) ∧
        p = [] := by
  unfold Fast.castVote at h ⊢
  split at h
  · simp at h
  · dsimp only at h ⊢
    split_ifs at h ⊢
    · exact .inl ⟨_, rfl, List.mem_singleton.1 h⟩
    · split at h
      · next v hv =>
        split_ifs at h ⊢ with hpn hown
        · cases hpo : F.preNomOut with
          | none => simp [hpo] at hpn
          | some u =>
            simp only [hpo, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
              bytesEqual_eq, encode_inj_iff] at hpn
            rcases hpn with ⟨⟨⟨hn1, -⟩, -⟩, rfl⟩
            exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨u, hn1, rfl, rfl, List.mem_singleton.1 h⟩))))))
        · cases hp : proposal with
          | none => simp [hp] at hown
          | some pv =>
            simp only [hp, Bool.and_eq_true, bytesEqual_eq, decide_eq_true_eq, encode_inj_iff] at hown
            rcases hown with ⟨-, rfl⟩
            exact .inr (.inl ⟨pv, rfl, rfl, List.mem_singleton.1 h⟩)
        · rcases Fast.voteMsg_spec v F with hm | ⟨k, -, ht, hk, hm⟩
          · exact .inl ⟨_, rfl, (List.mem_singleton.1 h).trans hm⟩
          · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨v, k, rfl, ht, hk, (List.mem_singleton.1 h).trans hm⟩)))))
      · exact .inl ⟨_, rfl, List.mem_singleton.1 h⟩
    · split at h
      · split at h
        · next v hv =>
          split_ifs at h ⊢ with hown
          · cases hp : proposal with
            | none => simp [hp] at hown
            | some pv =>
              simp only [hp, Bool.and_eq_true, bytesEqual_eq, decide_eq_true_eq, encode_inj_iff] at hown
              rcases hown with ⟨-, -, rfl⟩
              rcases Fast.mem_castRow h with ⟨hr, rfl⟩ | ⟨hr, hzs, h5, hr0, rfl⟩ | ⟨body, isFinal, hmk, -, hfin, hr, rfl⟩
              · exact .inr (.inr (.inr (.inl ⟨_, pv, _, rfl, hr, Fast.castRow_vote _ _ _ _ _, rfl⟩)))
              · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, hr, Fast.castRow_vote _ _ _ _ _, ⟨hzs, h5, hr0⟩, rfl⟩))))))
              · exact .inr (.inr (.inr (.inr (.inl ⟨_, isFinal, body, hr, hfin, hmk, Fast.castRow_vote _ _ _ _ _, rfl⟩))))
          · rcases Fast.mem_castRow h with ⟨hr, rfl⟩ | ⟨hr, hzs, h5, hr0, rfl⟩ | ⟨body, isFinal, hmk, -, hfin, hr, rfl⟩
            · exact .inr (.inr (.inl ⟨_, hr, Fast.castRow_vote _ _ _ _ _, rfl⟩))
            · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, hr, Fast.castRow_vote _ _ _ _ _, ⟨hzs, h5, hr0⟩, rfl⟩))))))
            · exact .inr (.inr (.inr (.inr (.inl ⟨_, isFinal, body, hr, hfin, hmk, Fast.castRow_vote _ _ _ _ _, rfl⟩))))
        · exact .inl ⟨_, rfl, List.mem_singleton.1 h⟩
      · simp at h

variable [ConsensusValSerial] in
/-- A new row is sent, either as a full row, an own-input-omitted row, or with `rowResent = false`
(hint-backed or flexible stub row). -/
theorem _root_.Das.Fast.castVote_new {nid : ℕ} {proposal : Option ConsensusVal}
    {votes : List ConsensusVal} {tro : Bool} {F : Fast} {b : Row}
    (h : (F.castVote nid proposal votes tro).1.grp.row = some b) :
    F.grp.row = some b ∨ encodeCast b ∈ (F.castVote nid proposal votes tro).2 ∨
      (∃ v L, proposal = some v ∧ F.inSent = true ∧ b = (b.1, .full (v :: L)) ∧
        encodeCastOwn b.1 v L ∈ (F.castVote nid proposal votes tro).2) ∨
      F.rowResent = false := by
  unfold Fast.castVote at h ⊢
  split at h
  · exact .inl h
  · dsimp only at h ⊢
    split_ifs at h ⊢
    · exact .inl h
    · split at h
      · split_ifs at h <;> exact .inl h
      · exact .inl h
    · split at h
      · split at h
        · next v hv =>
          split_ifs at h ⊢ with hown
          · cases hp : proposal with
            | none => simp [hp] at hown
            | some pv =>
              simp only [hp, Bool.and_eq_true, bytesEqual_eq, decide_eq_true_eq, encode_inj_iff] at hown
              rcases hown with ⟨⟨hsent, -⟩, -, rfl⟩
              rcases Fast.castRow_new h with ⟨rfl, hm⟩ | ⟨rfl, hrs, -, -⟩ | ⟨L, hrs, -, -, -, -, -⟩ | ⟨P, hrs, hP, -, -, -⟩
              · exact .inr (.inr (.inl ⟨pv, _, rfl, hsent, rfl, by rw [hm]; exact List.mem_singleton_self _⟩))
              · exact .inr (.inr (.inr hrs))
              · exact .inr (.inr (.inr hrs))
              · cases hP
          · rcases Fast.castRow_new h with ⟨rfl, hm⟩ | ⟨rfl, hrs, -, -⟩ | ⟨L, hrs, -, -, -, -, -⟩ | ⟨P, hrs, -, -, -, -⟩
            · exact .inr (.inl (by rw [hm]; exact List.mem_singleton_self _))
            · exact .inr (.inr (.inr hrs))
            · exact .inr (.inr (.inr hrs))
            · exact .inr (.inr (.inr hrs))
        · exact .inl h
      · exact .inl h

variable [ConsensusValSerial] in
/-- A new vote is sent, as a vote, own-proposal vote, or with a row. -/
theorem _root_.Das.Fast.castVote_vote_new {nid : ℕ} {proposal : Option ConsensusVal}
    {votes : List ConsensusVal} {tro : Bool} {F : Fast} {o : Option ConsensusVal}
    (h : (F.castVote nid proposal votes tro).1.vote = some o) :
    F.vote = some o ∨ encodeVote o ∈ (F.castVote nid proposal votes tro).2 ∨
      (∃ v, proposal = some v ∧ F.inSent = true ∧ o = some v ∧
        encodeVoteOwnFor nid ∈ (F.castVote nid proposal votes tro).2) ∨
      (o = none ∧ ∃ b, (F.castVote nid proposal votes tro).1.grp.row = some b ∧
        (encodeCast b ∈ (F.castVote nid proposal votes tro).2 ∨
          (isZeroStubRow nid = true ∧ 5 ≤ participants.length ∧ b = zeroRow nid ∧
            [] ∈ (F.castVote nid proposal votes tro).2) ∨
          (∃ v L, proposal = some v ∧ b = (b.1, .full (v :: L)) ∧
            encodeCastOwn b.1 v L ∈ (F.castVote nid proposal votes tro).2) ∨
          ∃ body isFinal, b = (b.1, resolveHintBody F.hintOut body) ∧
            nodesOfMask (maskOfNodes b.1) = b.1 ∧
            encodeHintRow nid b.1 F.hintOut.length isFinal body ∈ (F.castVote nid proposal votes tro).2)) ∨
      (∃ v k, o = some v ∧ F.voteTicks = 0 ∧
        encodeHintVote k ∈ (F.castVote nid proposal votes tro).2) ∨
      ∃ v, o = some v ∧ F.voteTicks = 0 ∧ encodeVotePreNom ∈ (F.castVote nid proposal votes tro).2 := by
  unfold Fast.castVote at h ⊢
  split at h
  · exact .inl h
  · dsimp only at h ⊢
    split_ifs at h ⊢
    · cases h
      exact .inr (.inl (List.mem_singleton_self _))
    · split at h
      · next v hv =>
        split_ifs at h ⊢ with hpn hown
        · cases h
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hpn
          exact .inr (.inr (.inr (.inr (.inr ⟨v, rfl, hpn.1.2, List.mem_singleton_self _⟩))))
        · cases h
          cases hp : proposal with
          | none => simp [hp] at hown
          | some pv =>
            simp only [hp, Bool.and_eq_true, bytesEqual_eq, decide_eq_true_eq, encode_inj_iff] at hown
            rcases hown with ⟨hsent, rfl⟩
            exact .inr (.inr (.inl ⟨pv, rfl, hsent, rfl, List.mem_singleton_self _⟩))
        · cases h
          rcases Fast.voteMsg_spec v F with hm | ⟨k, -, ht, hk, hm⟩
          · exact .inr (.inl (by rw [hm]; exact List.mem_singleton_self _))
          · exact .inr (.inr (.inr (.inr (.inl ⟨v, k, rfl, ht, by rw [hm]; exact List.mem_singleton_self _⟩))))
      · cases h
        exact .inr (.inl (List.mem_singleton_self _))
    · split at h
      · split at h
        · next v hv =>
          split_ifs at h ⊢ with hown
          · rw [Fast.castRow_vote] at h
            cases h
            cases hp : proposal with
            | none => simp [hp] at hown
            | some pv =>
              simp only [hp, Bool.and_eq_true, bytesEqual_eq, decide_eq_true_eq, encode_inj_iff] at hown
              rcases hown with ⟨-, -, rfl⟩
              exact .inr (.inr (.inr (.inl ⟨rfl, Fast.castRow_sent_own _ _ _ _ _ _ _ rfl⟩)))
          · rw [Fast.castRow_vote] at h
            cases h
            exact .inr (.inr (.inr (.inl ⟨rfl, Fast.castRow_sent_plain _ _ _ _ _⟩)))
        · cases h
          exact .inr (.inl (List.mem_singleton_self _))
      · exact .inl h

variable [ConsensusValSerial] in
/-- A node votes or casts a row once it has the valid inputs of a quorum and its ping or both early
candidate self-deliveries have come back. -/
theorem _root_.Das.Fast.castVote_ready {nid : ℕ} {proposal : Option ConsensusVal}
    {votes : List ConsensusVal} {tro : Bool} {F : Fast}
    (hr : F.ready votes = true) (hp : nid ∈ F.pingMsgs ∨ (nid ∈ F.hint0Recv ∧ nid ∈ F.hint1Recv)) :
    (F.castVote nid proposal votes tro).1.vote ≠ none := by
  unfold Fast.castVote
  split
  · next h0 =>
    rw [h0]
    simp
  · dsimp only
    split_ifs with h1 h2
    · simp
    · split
      · split_ifs <;> simp
      · simp
    · cases hrt : F.rowTarget nid (F.validInputs votes) votes with
      | some S =>
        dsimp only
        split
        · split_ifs <;> simp [Fast.castRow_vote]
        · simp
      | none =>
        unfold Fast.rowTarget at hrt
        cases he : F.earlyRowQuorum nid (F.validInputs votes) votes with
        | some S => rw [he] at hrt; cases hrt
        | none =>
          rw [he] at hrt
          dsimp only at hrt
          split at hrt
          · cases hrt
          · next h3 =>
            rcases hp with hp | ⟨h0, h1'⟩
            · simp [hr, (inNats_iff _ _).2 hp] at h3
            · unfold Fast.selfGate at h3
              split_ifs at h3 <;> simp [hr, (inNats_iff _ _).2 h0, (inNats_iff _ _).2 h1'] at h3

variable [ConsensusValSerial] in
/-- Handling a message changes the state of the lock only by `Lock.recv`. -/
theorem handleMsg_lock (msg : Message) (s : Node) :
    (s.handleMsg msg).fast.lock = s.fast.lock ∨
      (s.handleMsg msg).fast.lock = s.fast.lock.recv participants.length msg.1 msg.2 := by
  have hV : ∀ (src : ℕ) (o : Option ConsensusVal) (F : Fast),
      (F.recvVote src o).lock = F.lock := fun src o F => by
    unfold Fast.recvVote
    split_ifs <;> rfl
  obtain ⟨src, p⟩ := msg
  unfold Node.handleMsg Node.ordinaryMsg
  split
  · exact .inl rfl
  · simp only [Fast.recv]
    split
    · split_ifs
      · exact .inl (Fast.recvVotePreNom_fields _ _).2.2.2.2.2.2.2.1
      · exact .inl (Fast.recvVoteOwn_fields _ _).2.2.2.2.2.2.1
      · exact .inl (hV _ _ _)
      · exact .inl rfl
      · exact .inl rfl
    · next b q _ =>
      split
      · next hb =>
        subst hb
        split
        · split
          · exact .inl (Fast.recvInput_fields _ _ _).2.2.2.2.2.1
          · exact .inl rfl
        · exact .inl rfl
        · exact .inl (hV _ _ _)
        · split
          · exact .inl (hV _ _ _)
          · exact .inl rfl
        · exact .inl rfl
        · split
          · exact .inl (hV _ _ _)
          · split
            · next bl hbl =>
              right
              simp only [Lock.recv, ite_true]
              cases hq : q with
              | nil => rw [hq] at hbl; simp [decodeBallot] at hbl
              | cons c r =>
                rw [hq] at hbl
                have hc5 : c ≠ 5 := by rintro rfl; simp [decodeBallot] at hbl
                have hc6 : (c :: r) ≠ [6] := by intro h; rw [h] at hbl; simp [decodeBallot] at hbl
                have hc7 : c ≠ 7 := by rintro rfl; simp [decodeBallot] at hbl
                simp [hc5, hc6, hc7, hbl]
            · split
              · exact .inl rfl
              · exact .inr (Fast.recvHints_spec _ _ _ _).1.lock
      · next b bs _ hb =>
        split
        · exact .inl (hV _ _ _)
        · split
          · exact .inl (Fast.recvVoteOwn_fields _ _).2.2.2.2.2.2.1
          · split
            · exact .inl (hV _ _ _)
            · split
              · exact .inl (Fast.recvOwnRow_fields _ _ _).2.2.2.2.2.1
              · split
                · next bl hbl =>
                  right
                  simp [Lock.recv, hb, hbl]
                · split
                  · exact .inl rfl
                  · split_ifs
                    · exact .inl rfl
                    · split
                      · exact .inl ((Fast.recvInputTag_eq_fields _ _ _ _).2.2.2.2.2.2.2.2.1.trans
                          (Fast.recvInput_fields _ _ _).2.2.2.2.2.1)
                      · exact .inl rfl
                    · exact .inl (Fast.recvHints_spec _ _ _ _).1.lock

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- A message only adds to the recorded candidates and marks. -/
theorem _root_.Das.Lock.recv_fields (n src : ℕ) (p : ByteString) (L : Lock) :
    (L.recv n src p).cand = L.cand ∧ (L.recv n src p).mark = L.mark ∧
      (L.recv n src p).value = L.value ∧ L.candMsgs ⊆ (L.recv n src p).candMsgs ∧
      L.markMsgs ⊆ (L.recv n src p).markMsgs := by
  have hC : ∀ v, (L.recvCand src v).cand = L.cand ∧ (L.recvCand src v).mark = L.mark ∧
      (L.recvCand src v).value = L.value ∧ L.candMsgs ⊆ (L.recvCand src v).candMsgs ∧
      L.markMsgs ⊆ (L.recvCand src v).markMsgs := fun v => by
    unfold Lock.recvCand
    split_ifs
    · exact ⟨rfl, rfl, rfl, List.Subset.refl _, List.Subset.refl _⟩
    · exact ⟨rfl, rfl, rfl, List.subset_append_left _ _, List.Subset.refl _⟩
  have hM : ∀ o, (L.recvMark src o).cand = L.cand ∧ (L.recvMark src o).mark = L.mark ∧
      (L.recvMark src o).value = L.value ∧ L.candMsgs ⊆ (L.recvMark src o).candMsgs ∧
      L.markMsgs ⊆ (L.recvMark src o).markMsgs := fun o => by
    unfold Lock.recvMark
    split_ifs
    · exact ⟨rfl, rfl, rfl, List.Subset.refl _, List.Subset.refl _⟩
    · exact ⟨rfl, rfl, rfl, List.Subset.refl _, List.subset_append_left _ _⟩
  have h0 : L.cand = L.cand ∧ L.mark = L.mark ∧ L.value = L.value ∧ L.candMsgs ⊆ L.candMsgs ∧
      L.markMsgs ⊆ L.markMsgs := ⟨rfl, rfl, rfl, List.Subset.refl _, List.Subset.refl _⟩
  unfold Lock.recv
  split
  · exact h0
  · split_ifs
    · split
      · split
        · exact hC _
        · exact h0
      · exact hM _
      · split
        · exact hM _
        · exact h0
      · split
        · exact hC _
        · exact h0
    · split
      · exact hC _
      · exact h0

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.Lock.recv_candMsgs {n src : ℕ} {p : ByteString} {L : Lock} {e : ℕ × ConsensusVal}
    (h : e ∈ (L.recv n src p).candMsgs) :
    e ∈ L.candMsgs ∨
      (∃ q, src = e.1 ∧ p = 253 :: 5 :: q ∧ ConsensusValSerial.decode q = some e.2) ∨
      ∃ b, src = e.1 ∧ decodeBallot n p = some b ∧ b.2 = e.2 := by
  have hC : ∀ v, e ∈ (L.recvCand src v).candMsgs → e ∈ L.candMsgs ∨ e = (src, v) := fun v h => by
    unfold Lock.recvCand at h
    split_ifs at h
    · exact .inl h
    · exact (List.mem_append.1 h).imp id List.mem_singleton.1
  have hM : ∀ o, (L.recvMark src o).candMsgs = L.candMsgs := fun o => by
    unfold Lock.recvMark
    split_ifs <;> rfl
  unfold Lock.recv at h
  split at h
  · exact .inl h
  · split_ifs at h with hb
    · subst hb
      split at h
      · split at h
        · next v hv =>
          rcases hC _ h with h | rfl
          · exact .inl h
          · exact .inr (.inl ⟨_, rfl, rfl, hv⟩)
        · exact .inl h
      · rw [hM] at h; exact .inl h
      · split at h
        · rw [hM] at h; exact .inl h
        · exact .inl h
      · split at h
        · next b hb =>
          rcases hC _ h with h | rfl
          · exact .inl h
          · exact .inr (.inr ⟨b, rfl, hb, rfl⟩)
        · exact .inl h
    · split at h
      · next b hb =>
        rcases hC _ h with h | rfl
        · exact .inl h
        · exact .inr (.inr ⟨b, rfl, hb, rfl⟩)
      · exact .inl h

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.Lock.recv_markMsgs {n src : ℕ} {p : ByteString} {L : Lock}
    {e : ℕ × Option ConsensusVal} (h : e ∈ (L.recv n src p).markMsgs) :
    e ∈ L.markMsgs ∨ (src = e.1 ∧ p = [253, 6] ∧ e.2 = none) ∨
      ∃ q v, src = e.1 ∧ p = 253 :: 7 :: q ∧ ConsensusValSerial.decode q = some v ∧ e.2 = some v := by
  have hC : ∀ v, (L.recvCand src v).markMsgs = L.markMsgs := fun v => by
    unfold Lock.recvCand
    split_ifs <;> rfl
  have hM : ∀ o, e ∈ (L.recvMark src o).markMsgs → e ∈ L.markMsgs ∨ e = (src, o) := fun o h => by
    unfold Lock.recvMark at h
    split_ifs at h
    · exact .inl h
    · exact (List.mem_append.1 h).imp id List.mem_singleton.1
  unfold Lock.recv at h
  split at h
  · exact .inl h
  · split_ifs at h with hb
    · subst hb
      split at h
      · split at h
        · rw [hC] at h; exact .inl h
        · exact .inl h
      · rcases hM _ h with h | rfl
        · exact .inl h
        · exact .inr (.inl ⟨rfl, rfl, rfl⟩)
      · split at h
        · next v hv =>
          rcases hM _ h with h | rfl
          · exact .inl h
          · exact .inr (.inr ⟨_, v, rfl, rfl, hv, rfl⟩)
        · exact .inl h
      · split at h
        · rw [hC] at h; exact .inl h
        · exact .inl h
    · split at h
      · rw [hC] at h; exact .inl h
      · exact .inl h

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
theorem _root_.Das.Lock.sendCand_fields (o : Option ConsensusVal) (L : Lock) :
    (L.sendCand o).1 = { L with cand := (L.sendCand o).1.cand } := by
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
theorem _root_.Das.Lock.send_fields (o : Option ConsensusVal) (tro : Bool) (L : Lock) :
    (L.send o tro).1.candMsgs = L.candMsgs ∧ (L.send o tro).1.markMsgs = L.markMsgs ∧
      (L.send o tro).1.cand = (L.sendCand o).1.cand ∧
      (L.send o tro).1.mark = ((L.sendCand o).1.sendMark tro).1.mark := by
  unfold Lock.send
  dsimp only
  rw [Lock.close_fields]
  dsimp only
  rw [Lock.sendMark_fields]
  dsimp only
  rw [Lock.sendCand_fields]
  exact ⟨rfl, rfl, rfl, rfl⟩

variable [ConsensusValSerial] in
theorem _root_.Das.Lock.send_cand {o : Option ConsensusVal} {tro : Bool} {L : Lock}
    {v : ConsensusVal} (h : (L.send o tro).1.cand = some v) :
    L.cand = some v ∨ (L.cand = none ∧ o = some v) := by
  rw [(Lock.send_fields o tro L).2.2.1] at h
  unfold Lock.sendCand at h
  split at h
  · next h0 => exact .inr ⟨h0, h⟩
  · exact .inl h

variable [ConsensusValSerial] in
theorem _root_.Das.Lock.send_cand_mono {o : Option ConsensusVal} {tro : Bool} {L : Lock}
    {v : ConsensusVal} (h : L.cand = some v) : (L.send o tro).1.cand = some v := by
  rw [(Lock.send_fields o tro L).2.2.1]
  unfold Lock.sendCand
  rw [h]
  exact h

variable [ConsensusValSerial] in
theorem _root_.Das.Lock.send_mark {o : Option ConsensusVal} {tro : Bool} {L : Lock}
    {v : ConsensusVal} (h : (L.send o tro).1.mark = some (some v)) :
    L.mark = some (some v) ∨ IsQuorum (L.For v) := by
  rw [(Lock.send_fields o tro L).2.2.2] at h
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
theorem _root_.Das.Lock.send_mark_mono {o : Option ConsensusVal} {tro : Bool} {L : Lock}
    {m : Option ConsensusVal} (h : L.mark = some m) : (L.send o tro).1.mark = some m := by
  rw [(Lock.send_fields o tro L).2.2.2, Lock.sendCand_fields]
  unfold Lock.sendMark
  dsimp only
  rw [h]

variable [ConsensusValSerial] in
/-- A newly locked value is given by `Lock.choice`, in the state after the send. -/
theorem _root_.Das.Lock.send_value {o : Option ConsensusVal} {tro : Bool} {L : Lock}
    {u : ConsensusVal} (h : (L.send o tro).1.value = some u) :
    L.value = some u ∨ (L.send o tro).1.choice = some u := by
  have h1 : ((L.sendCand o).1.sendMark tro).1.value = L.value := by
    rw [Lock.sendMark_fields, Lock.sendCand_fields]
  have h2 : ∀ L' : Lock, L'.close.choice = L'.choice := fun L' => by
    rw [Lock.close_fields]
    rfl
  refine Or.imp id (fun h => (h2 _).trans h) ?_
  change ((L.sendCand o).1.sendMark tro).1.close.value = some u at h
  unfold Lock.close at h
  split at h
  · rw [h1] at h
    exact .inl h
  · exact .inr h

variable [ConsensusValSerial] in
theorem _root_.Das.Lock.send_value_mono {o : Option ConsensusVal} {tro : Bool} {L : Lock}
    {u : ConsensusVal} (h : L.value = some u) : (L.send o tro).1.value = some u := by
  have h1 : ((L.sendCand o).1.sendMark tro).1.value = some u := by
    rw [Lock.sendMark_fields, Lock.sendCand_fields]
    exact h
  unfold Lock.send Lock.close
  dsimp only
  rw [h1]
  exact h1

variable [ConsensusValSerial] in
/-- The messages of the lock. -/
theorem _root_.Das.Lock.mem_send {o : Option ConsensusVal} {tro : Bool} {L : Lock} {p : ByteString}
    (h : p ∈ (L.send o tro).2) : (∃ v, (L.send o tro).1.cand = some v ∧ p = encodeCand v) ∨
      ∃ m, (L.send o tro).1.mark = some m ∧ p = encodeMark m := by
  rw [(Lock.send_fields o tro L).2.2.1, (Lock.send_fields o tro L).2.2.2]
  rcases List.mem_append.1 h with h | h
  · left
    unfold Lock.sendCand at h ⊢
    split at h
    · exact ⟨_, rfl, List.mem_singleton.1 h⟩
    · simp at h
  · right
    generalize (L.sendCand o).1 = L' at h ⊢
    unfold Lock.sendMark at h ⊢
    split at h
    · simp at h
    · split at h
      · exact ⟨_, rfl, List.mem_singleton.1 h⟩
      · split_ifs at h ⊢
        · exact ⟨_, rfl, List.mem_singleton.1 h⟩
        · simp at h

variable [ConsensusValSerial] in
/-- A new candidate and a new mark are sent. -/
theorem _root_.Das.Lock.send_new {o : Option ConsensusVal} {tro : Bool} {L : Lock} :
    (∀ v, (L.send o tro).1.cand = some v → L.cand = some v ∨ encodeCand v ∈ (L.send o tro).2) ∧
    ∀ m, (L.send o tro).1.mark = some m → L.mark = some m ∨ encodeMark m ∈ (L.send o tro).2 := by
  refine ⟨fun v h => ?_, fun m h => ?_⟩
  · rw [(Lock.send_fields o tro L).2.2.1] at h
    refine Or.imp id (fun h => List.mem_append_left _ h) ?_
    unfold Lock.sendCand at h ⊢
    split at h
    · cases h
      exact .inr (List.mem_singleton_self _)
    · exact .inl h
  · rw [(Lock.send_fields o tro L).2.2.2] at h
    have h0 : (L.sendCand o).1.mark = L.mark := by rw [Lock.sendCand_fields]
    rw [← h0]
    refine Or.imp id (fun h => List.mem_append_right _ h) ?_
    generalize (L.sendCand o).1 = L' at h ⊢
    unfold Lock.sendMark at h ⊢
    split at h
    · exact .inl h
    · split at h
      · cases h
        exact .inr (List.mem_singleton_self _)
      · split_ifs at h ⊢
        · cases h
          exact .inr (List.mem_singleton_self _)
        · exact .inl h

variable [ConsensusValSerial] in
theorem _root_.Das.Lock.send_cand_ne_none {o : Option ConsensusVal} {tro : Bool} {L : Lock}
    (h : o ≠ none) : (L.send o tro).1.cand ≠ none := by
  rw [(Lock.send_fields o tro L).2.2.1]
  obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists'.1 h
  unfold Lock.sendCand
  cases hc : L.cand with
  | none => simp
  | some w => simp [hc]

variable [ConsensusValSerial] in
/-- A node with the TRO output of round `0` and the candidates of a quorum sends a mark. -/
theorem _root_.Das.Lock.send_mark_ne_none {o : Option ConsensusVal} {L : Lock}
    (h : IsQuorum (L.cands fun _ => true)) : (L.send o true).1.mark ≠ none := by
  rw [(Lock.send_fields o true L).2.2.2, Lock.sendCand_fields]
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
theorem _root_.Das.Lock.send_value_ne_none {o : Option ConsensusVal} {tro : Bool} {L : Lock}
    (h : (L.send o tro).1.choice ≠ none) : (L.send o tro).1.value ≠ none := by
  have h2 : ∀ L' : Lock, L'.close.choice = L'.choice := fun L' => by
    rw [Lock.close_fields]
    rfl
  change ((L.sendCand o).1.sendMark tro).1.close.value ≠ none
  replace h : ((L.sendCand o).1.sendMark tro).1.choice ≠ none := fun h0 => h ((h2 _).trans h0)
  unfold Lock.close
  split
  · next h0 =>
    rw [h0]
    simp
  · exact h

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
private theorem decodeHintRow_253_ne {n src : ℕ} {sub : UInt8} {q : ByteString}
    (h18 : sub ≠ 18 := by decide) (h21 : sub ≠ 21 := by decide) :
    decodeHintRow n src (253 :: sub :: q) = none := by
  cases q with
  | nil => simp [decodeHintRow, h18, h21]
  | cons _ _ => simp [decodeHintRow, unpackHintRow1Tag, unpackHintRow2Tag, h18, h21]

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Handling a candidate or a mark of `src` leaves one recorded. -/
theorem handleMsg_lock_rec (src : ℕ) (s : Node) :
    (∀ v, ∃ w, (src, w) ∈ (s.handleMsg (src, encodeCand v)).fast.lock.candMsgs) ∧
    ∀ o, ∃ w, (src, w) ∈ (s.handleMsg (src, encodeMark o)).fast.lock.markMsgs := by
  have hC : ∀ v (L : Lock), ∃ w, (src, w) ∈ (L.recvCand src v).candMsgs := fun v L => by
    unfold Lock.recvCand
    split_ifs with h
    · rw [inNats_iff] at h
      obtain ⟨⟨a, w⟩, h1', rfl⟩ := List.mem_map.1 h
      exact ⟨w, h1'⟩
    · exact ⟨v, List.mem_append_right _ (List.mem_singleton_self _)⟩
  have hM : ∀ o (L : Lock), ∃ w, (src, w) ∈ (L.recvMark src o).markMsgs := fun o L => by
    unfold Lock.recvMark
    split_ifs with h
    · rw [inNats_iff] at h
      obtain ⟨⟨a, w⟩, h1', rfl⟩ := List.mem_map.1 h
      exact ⟨w, h1'⟩
    · exact ⟨o, List.mem_append_right _ (List.mem_singleton_self _)⟩
  refine ⟨fun v => ?_, fun o => ?_⟩
  · have h1 : decodeActivated (encodeCand v) = none := rfl
    have hhr : decodeHintRow participants.length src (encodeCand v) = none :=
      decodeHintRow_253_ne (sub := 5) (by decide)
    have h2 : (s.handleMsg (src, encodeCand v)).fast.lock = s.fast.lock.recvCand src v := by
      simp only [Node.handleMsg, Node.ordinaryMsg, h1]
      simp [encodeCand, Fast.recv, decodeVoteSome, decodeRow, decodeBallot, decodeAck, Lock.recv,
        ConsensusValSerial.decode_encode, Fast.recvHints, decodeHint, decodeHintVote,
        decodePreNomVal, decodePreNomHint,
        show decodeHintRow participants.length src (253 :: 5 :: ConsensusValSerial.encode v) = none from hhr]
    rw [h2]
    exact hC v _
  · have h1 : decodeActivated (encodeMark o) = none := by
      cases o <;> rfl
    have h2 : (s.handleMsg (src, encodeMark o)).fast.lock = s.fast.lock.recvMark src o := by
      simp only [Node.handleMsg, Node.ordinaryMsg, h1]
      cases o with
      | none =>
        simp [encodeMark, Fast.recv, decodeVoteSome, decodeRow, decodeBallot, decodeAck,
          Lock.recv, Fast.recvHints, decodeHint, decodeHintRow, decodeHintVote,
          decodePreNomVal, decodePreNomHint]
      | some v =>
        have hhr : decodeHintRow participants.length src (253 :: 7 :: ConsensusValSerial.encode v) = none :=
          decodeHintRow_253_ne (sub := 7) (by decide)
        simp [encodeMark, Fast.recv, decodeVoteSome, decodeRow, decodeBallot, decodeAck,
          Lock.recv, ConsensusValSerial.decode_encode, Fast.recvHints, decodeHint, hhr, decodeHintVote,
          decodePreNomVal, decodePreNomHint]
    rw [h2]
    exact hM o _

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

omit [ConsensusParticipant] in
variable [ConsensusValSerial] in
theorem _root_.Das.isCommitVal_iff {v : ConsensusVal} {o : Option Ballot} :
    isCommitVal v o = true ↔ ∃ c, o = some c ∧ IsQuorum c.1 ∧ c.2 = v := by
  cases o with
  | none => simp [isCommitVal]
  | some c => simp [isCommitVal, isQuorumB_eq, bytesEqual_eq, encode_inj_iff]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.hasVotedFor_iff {v : ConsensusVal} {o : Option (Option ConsensusVal)} :
    hasVotedFor v o = true ↔ o = some (some v) := by
  cases o with
  | none => simp [hasVotedFor]
  | some x =>
    cases x with
    | none => simp [hasVotedFor]
    | some w => simp [hasVotedFor, bytesEqual_eq, encode_inj_iff]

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

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
private theorem unpackQuorum5_len {idx : ℕ} (h : idx < 21) :
    (unpackQuorum5 idx).length = 5 := by
  match idx, h with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _
  | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ => rfl
  | n + 21, h => omega

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
private theorem packQuorum5_spec {S : List ℕ} {idx : ℕ} (h : packQuorum5 S = some idx) :
    idx < 21 ∧ unpackQuorum5 idx = S ∧ S.length = 5 := by
  unfold packQuorum5 at h
  have hmem : idx ∈ List.range 21 := List.mem_of_find?_eq_some h
  have hlt : idx < 21 := List.mem_range.1 hmem
  have hbeq : (unpackQuorum5 idx == S) = true := List.find?_some (p := fun i => unpackQuorum5 i == S) h
  have heq : unpackQuorum5 idx = S := beq_iff_eq.1 hbeq
  exact ⟨hlt, heq, heq ▸ unpackQuorum5_len hlt⟩

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
private theorem toUInt8_toNat_of_lt {n : ℕ} (h : n < 256) : n.toUInt8.toNat = n := by
  simp [Nat.toUInt8, Nat.mod_eq_of_lt h]

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
private theorem toUInt8_ne_const {a : ℕ} {c : UInt8} (ha : a < 256) (hne : a ≠ c.toNat) :
    a.toUInt8 ≠ c := fun h => by
  have := congrArg UInt8.toNat h
  rw [toUInt8_toNat_of_lt ha] at this
  exact hne this

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.decodeActivated_of_ne {c : UInt8} {r : ByteString} (hc : c ≠ 253) :
    decodeActivated (c :: r) = none := by
  simp [decodeActivated, hc]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeVoteSome_of_ne {c : UInt8} {r : ByteString} (h1 : c ≠ 125)
    (h2 : ¬ c.toNat < 125) (h3 : c ≠ 253) : decodeVoteSome (c :: r) = none := by
  unfold decodeVoteSome
  split
  · next heq => cases heq
  · next q heq => exact absurd (List.cons.inj heq).1 h3
  · next b q _ heq =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj heq
    simp [h1, h2]

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
private theorem chooseFastAux_eq (n k j : ℕ) (hj : j ≤ k) :
    chooseFastAux n k j (Nat.choose n (k - j)) = Nat.choose n k := by
  induction j with
  | zero => simp [chooseFastAux]
  | succ j ih =>
    simp only [chooseFastAux]
    have h1 : k - (j + 1) + 1 = k - j := by omega
    have h2 : Nat.choose n (k - (j + 1)) * (n - (k - (j + 1))) / (k - (j + 1) + 1) =
        Nat.choose n (k - j) := by
      rw [← h1, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos _)]
    rw [h2]
    exact ih (by omega)

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
private theorem chooseFast_eq (n k : ℕ) : chooseFast n k = Nat.choose n k := by
  unfold chooseFast
  split_ifs with h
  · exact (Nat.choose_eq_zero_of_lt h).symm
  · have h0 : Nat.choose n (k - k) = 1 := by simp
    rw [← h0]
    exact chooseFastAux_eq n k k (Nat.le_refl k)

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
private theorem bsearchChooseAux_spec (fuel k R lo hi : ℕ) (hlo : Nat.choose lo k ≤ R)
    (hhi : R < Nat.choose hi k) (hlt : lo < hi) (hfuel : hi - lo ≤ 2 ^ fuel) :
    Nat.choose (bsearchChooseAux fuel k R lo hi) k ≤ R ∧
      R < Nat.choose (bsearchChooseAux fuel k R lo hi + 1) k := by
  induction fuel generalizing lo hi with
  | zero =>
    have heq : hi = lo + 1 := by simp at hfuel; omega
    rw [heq] at hhi
    exact ⟨hlo, hhi⟩
  | succ fuel ih =>
    simp only [bsearchChooseAux]
    split_ifs with h1 h2
    · rw [chooseFast_eq] at h2
      have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ]; omega
      exact ih ((lo + hi) / 2) hi h2 hhi (by omega) (by omega)
    · rw [chooseFast_eq] at h2
      have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ]; omega
      exact ih lo ((lo + hi) / 2) hlo (by omega) (by omega) (by omega)
    · have heq : hi = lo + 1 := by omega
      rw [heq] at hhi
      exact ⟨hlo, hhi⟩

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
private theorem bsearchChoose_spec (k R lo hi : ℕ) (hlo : Nat.choose lo k ≤ R)
    (hhi : R < Nat.choose hi k) (hlt : lo < hi) (hbound : hi - lo ≤ 131072) :
    Nat.choose (bsearchChoose k R lo hi) k ≤ R ∧ R < Nat.choose (bsearchChoose k R lo hi + 1) k :=
  bsearchChooseAux_spec 17 k R lo hi hlo hhi hlt hbound

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
private theorem bsearchChoose_unique {k R y1 y2 : ℕ}
    (h1 : Nat.choose y1 k ≤ R) (h2 : R < Nat.choose (y1 + 1) k)
    (h3 : Nat.choose y2 k ≤ R) (h4 : R < Nat.choose (y2 + 1) k) : y1 = y2 := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have := Nat.choose_le_choose k (show y1 + 1 ≤ y2 by omega)
    omega
  · have := Nat.choose_le_choose k (show y2 + 1 ≤ y1 by omega)
    omega

private def StrictlyDec : ℕ → List ℕ → Prop
  | 0, [] => True
  | k + 1, y :: rest => StrictlyDec k rest ∧ (∀ z ∈ rest, z < y) ∧ k ≤ y ∧ y < 65576
  | _, _ => False

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
private theorem combRankRev_lt {k : ℕ} {ys : List ℕ} {M : ℕ}
    (hd : StrictlyDec k ys) (hb : ∀ z ∈ ys, z < M) : combRankRev k ys < Nat.choose M k := by
  induction k generalizing ys M with
  | zero =>
    cases ys with
    | nil => simp [combRankRev]
    | cons _ _ => cases hd
  | succ k ih =>
    cases ys with
    | nil => cases hd
    | cons y rest =>
      obtain ⟨hrest, hlt, -, -⟩ := hd
      have hyM : y < M := hb y List.mem_cons_self
      have h1 : combRankRev k rest < Nat.choose y k := ih hrest hlt
      have h2 : Nat.choose (y + 1) (k + 1) ≤ Nat.choose M (k + 1) :=
        Nat.choose_le_choose (k + 1) (by omega)
      simp only [combRankRev, chooseFast_eq]
      rw [Nat.choose_succ_succ] at h2
      simp only [Nat.succ_eq_add_one] at h2
      omega

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
private theorem combUnrankRev_combRankRev {k : ℕ} {ys : List ℕ} (hd : StrictlyDec k ys) :
    combUnrankRev k (combRankRev k ys) = ys := by
  induction k generalizing ys with
  | zero =>
    cases ys with
    | nil => rfl
    | cons _ _ => cases hd
  | succ k ih =>
    cases ys with
    | nil => cases hd
    | cons y rest =>
      obtain ⟨hrest, hlt, hge, hy⟩ := hd
      have hRlt := combRankRev_lt hrest hlt
      have hR_ub : combRankRev (k + 1) (y :: rest) < Nat.choose (y + 1) (k + 1) := by
        simp only [combRankRev, chooseFast_eq, Nat.choose_succ_succ, Nat.succ_eq_add_one]
        omega
      have hR_lb : Nat.choose y (k + 1) ≤ combRankRev (k + 1) (y :: rest) := by
        simp only [combRankRev, chooseFast_eq]
        omega
      have h65576 : combRankRev (k + 1) (y :: rest) < Nat.choose 65576 (k + 1) :=
        Nat.lt_of_lt_of_le hR_ub (Nat.choose_le_choose _ (by omega))
      have hlo : Nat.choose k (k + 1) ≤ combRankRev (k + 1) (y :: rest) := by
        rw [Nat.choose_eq_zero_of_lt (by omega)]
        omega
      have hbs := bsearchChoose_spec (k + 1) (combRankRev (k + 1) (y :: rest)) k 65576 hlo h65576
        (by omega) (by omega)
      have heq : bsearchChoose (k + 1) (combRankRev (k + 1) (y :: rest)) k 65576 = y :=
        bsearchChoose_unique hbs.1 hbs.2 hR_lb hR_ub
      rw [combUnrankRev, heq]
      simp only [combRankRev, chooseFast_eq, Nat.add_sub_cancel_left, ih hrest]

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
private theorem strictlyDec_of_pairwise (ys : List ℕ) (hp : ys.Pairwise (· > ·))
    (hb : ∀ z ∈ ys, z < 65576) : StrictlyDec ys.length ys := by
  induction ys with
  | nil => trivial
  | cons y rest ih =>
    obtain ⟨hgt, hpr⟩ := List.pairwise_cons.1 hp
    have hrest := ih hpr fun z hz => hb z (List.mem_cons_of_mem y hz)
    have hge : rest.length ≤ y := by
      cases rest with
      | nil => simp
      | cons z zs =>
        obtain ⟨-, -, hzge, -⟩ := hrest
        have hzy : z < y := hgt z List.mem_cons_self
        simp only [List.length_cons]
        omega
    exact ⟨hrest, hgt, hge, hb y List.mem_cons_self⟩

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
private theorem valHead16_lt (bs : ByteString) : valHead16 bs < 65536 := by
  match bs with
  | [] => exact Nat.zero_lt_succ _
  | [_] => exact Nat.mod_lt _ (by decide : 0 < 65536)
  | _ :: _ :: _ => exact rankWord_lt _ _

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
private theorem combYs_length (i : ℕ) (l : List ConsensusVal) : (combYs i l).length = l.length := by
  induction l generalizing i with
  | nil => rfl
  | cons _ _ ih => simp [combYs, ih]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
private theorem combYs_bound (i : ℕ) (l : List ConsensusVal) :
    ∀ y ∈ combYs i l, y < 65536 + i + l.length := by
  induction l generalizing i with
  | nil => simp [combYs]
  | cons v vs ih =>
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · have := valHead16_lt (ConsensusValSerial.encode v)
      simp only [List.length_cons]
      omega
    · have := ih (i + 1) y hy
      simp only [List.length_cons]
      omega

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
private theorem isSortedHead16_head_le {x : ConsensusVal} {l : List ConsensusVal}
    (hs : isSortedHead16 (x :: l) = true) :
    ∀ y ∈ l, valHead16 (ConsensusValSerial.encode x) ≤ valHead16 (ConsensusValSerial.encode y) := by
  induction l generalizing x with
  | nil => simp
  | cons y ys ih =>
    simp only [isSortedHead16, Bool.and_eq_true, decide_eq_true_eq] at hs
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hs.1
    · exact Nat.le_trans hs.1 (ih hs.2 z hz)

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
private theorem combYs_ge (i : ℕ) (x : ConsensusVal) (l : List ConsensusVal)
    (hle : ∀ y ∈ l, valHead16 (ConsensusValSerial.encode x) ≤ valHead16 (ConsensusValSerial.encode y)) :
    ∀ z ∈ combYs (i + 1) l, valHead16 (ConsensusValSerial.encode x) + i < z := by
  induction l generalizing i with
  | nil => simp [combYs]
  | cons y ys ih =>
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · have := hle y List.mem_cons_self
      omega
    · have := ih (i + 1) (fun w hw => hle w (List.mem_cons_of_mem y hw)) z hz
      omega

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
private theorem combYs_pairwise (i : ℕ) (l : List ConsensusVal) (hs : isSortedHead16 l = true) :
    (combYs i l).Pairwise (· < ·) := by
  induction l generalizing i with
  | nil => simp [combYs]
  | cons x xs ih =>
    simp only [combYs, List.pairwise_cons]
    have htail : isSortedHead16 xs = true := by
      cases xs with
      | nil => rfl
      | cons y ys => exact ((Bool.and_eq_true _ _).mp hs).2
    exact ⟨combYs_ge i x xs (isSortedHead16_head_le hs), ih (i + 1) htail⟩

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
private theorem rebuildVal64_split {bs : ByteString} (h : bs.length = 64) :
    rebuildVal64 (valHead16 bs) (bs.drop 2) = bs := by
  match bs with
  | [] | [_] => simp at h
  | a :: b :: tail => exact rebuildVal64_cons a b tail

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
private theorem comb_tails_length (l : List ConsensusVal)
    (hlen : ∀ v ∈ l, (ConsensusValSerial.encode v).length = 64) :
    (l.flatMap fun v => (ConsensusValSerial.encode v).drop 2).length = 62 * l.length := by
  induction l with
  | nil => simp
  | cons v vs ih =>
    have hv := hlen v List.mem_cons_self
    have hvs := ih fun w hw => hlen w (List.mem_cons_of_mem v hw)
    simp only [List.flatMap_cons, List.length_append, List.length_drop, hv, hvs, List.length_cons]
    omega

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
private theorem decodeCombTails_spec (i : ℕ) (l : List ConsensusVal)
    (hlen : ∀ v ∈ l, (ConsensusValSerial.encode v).length = 64) :
    decodeCombTails i (combYs i l) (l.flatMap fun v => (ConsensusValSerial.encode v).drop 2) =
      some l := by
  induction l generalizing i with
  | nil => rfl
  | cons v vs ih =>
    have hv := hlen v List.mem_cons_self
    have hdlen : ((ConsensusValSerial.encode v).drop 2).length = 62 := by
      simp [hv]
    have hsub : valHead16 (ConsensusValSerial.encode v) + i - i =
        valHead16 (ConsensusValSerial.encode v) := by omega
    simp only [combYs, List.flatMap_cons, decodeCombTails, hsub, List.take_left' hdlen,
      List.drop_left' hdlen, rebuildVal64_split hv, ConsensusValSerial.decode_encode,
      Option.bind_some, ih (i + 1) (fun w hw => hlen w (List.mem_cons_of_mem v hw)),
      Option.map_some]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
private theorem decodeComb16Vals_encodeComb16Vals {l : List ConsensusVal} {payload : ByteString}
    (h : encodeComb16Vals l = some payload) : decodeComb16Vals payload = some l := by
  unfold encodeComb16Vals at h
  dsimp only at h
  split_ifs at h with hc hr
  cases h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hc hr
  obtain ⟨⟨⟨h1, h40⟩, hsort⟩, hlen⟩ := hc
  obtain ⟨hrlen, hrt⟩ := hr
  have htlen := comb_tails_length l hlen
  have hplen : (natToBytes256 (combRankRev l.length (combYs 0 l).reverse) ++
      l.flatMap fun v => (ConsensusValSerial.encode v).drop 2).length =
      (natToBytes256 (combRankRev l.length (combYs 0 l).reverse)).length + 62 * l.length := by
    rw [List.length_append, htlen]
  have hdiv : (natToBytes256 (combRankRev l.length (combYs 0 l).reverse) ++
      l.flatMap fun v => (ConsensusValSerial.encode v).drop 2).length / 62 = l.length := by
    rw [hplen]; omega
  have hmod : (natToBytes256 (combRankRev l.length (combYs 0 l).reverse) ++
      l.flatMap fun v => (ConsensusValSerial.encode v).drop 2).length % 62 =
      (natToBytes256 (combRankRev l.length (combYs 0 l).reverse)).length := by
    rw [hplen]; omega
  have hpw : (combYs 0 l).reverse.Pairwise (· > ·) :=
    List.pairwise_reverse.2 (combYs_pairwise 0 l hsort)
  have hbd : ∀ z ∈ (combYs 0 l).reverse, z < 65576 := by
    intro z hz
    have := combYs_bound 0 l z (List.mem_reverse.1 hz)
    omega
  have hsd : StrictlyDec l.length (combYs 0 l).reverse := by
    have hsd0 := strictlyDec_of_pairwise (combYs 0 l).reverse hpw hbd
    rwa [List.length_reverse, combYs_length] at hsd0
  unfold decodeComb16Vals
  rw [hdiv, hmod, List.take_left, List.drop_left, hrt, combUnrankRev_combRankRev hsd,
    List.reverse_reverse]
  simp only [h1, h40, decide_true, Bool.and_self, ite_true]
  exact decodeCombTails_spec 0 l hlen

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
private theorem decodeComb16Vals3_encodeComb16Vals3 {l : List ConsensusVal} {rem : ℕ}
    {payload : ByteString} (h : encodeComb16Vals3 l = some (rem, payload)) :
    rem < 3 ∧ decodeComb16Vals3 rem payload = some l := by
  unfold encodeComb16Vals3 at h
  dsimp only at h
  split_ifs at h with hnil hc hr
  · cases h
    rw [List.isEmpty_iff] at hnil
    subst hnil
    exact ⟨by decide, rfl⟩
  · cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hc hr
    obtain ⟨⟨⟨h1, h40⟩, hsort⟩, hlen⟩ := hc
    obtain ⟨hrlen, hrt⟩ := hr
    have htlen := comb_tails_length l hlen
    set r := combRankRev l.length (combYs 0 l).reverse
    have hplen : (natToBytes256 (r / 3) ++
        l.flatMap fun v => (ConsensusValSerial.encode v).drop 2).length =
        (natToBytes256 (r / 3)).length + 62 * l.length := by
      rw [List.length_append, htlen]
    have hdiv : (natToBytes256 (r / 3) ++
        l.flatMap fun v => (ConsensusValSerial.encode v).drop 2).length / 62 = l.length := by
      rw [hplen]; omega
    have hmod : (natToBytes256 (r / 3) ++
        l.flatMap fun v => (ConsensusValSerial.encode v).drop 2).length % 62 =
        (natToBytes256 (r / 3)).length := by
      rw [hplen]; omega
    have hne0 : (natToBytes256 (r / 3) ++
        l.flatMap fun v => (ConsensusValSerial.encode v).drop 2).isEmpty = false := by
      rw [Bool.eq_false_iff]
      intro h0
      rw [List.isEmpty_iff] at h0
      rw [h0] at hplen
      simp at hplen
      omega
    have hne : ((natToBytes256 (r / 3) ++
        l.flatMap fun v => (ConsensusValSerial.encode v).drop 2) == [0]) = false := by
      rw [beq_eq_false_iff_ne]
      intro heq
      have hlen1 := congrArg List.length heq
      rw [hplen] at hlen1
      simp at hlen1
      omega
    have hpw : (combYs 0 l).reverse.Pairwise (· > ·) :=
      List.pairwise_reverse.2 (combYs_pairwise 0 l hsort)
    have hbd : ∀ z ∈ (combYs 0 l).reverse, z < 65576 := by
      intro z hz
      have := combYs_bound 0 l z (List.mem_reverse.1 hz)
      omega
    have hsd : StrictlyDec l.length (combYs 0 l).reverse := by
      have hsd0 := strictlyDec_of_pairwise (combYs 0 l).reverse hpw hbd
      rwa [List.length_reverse, combYs_length] at hsd0
    refine ⟨Nat.mod_lt _ (by omega), ?_⟩
    unfold decodeComb16Vals3
    dsimp only
    rw [hne0, hne]
    simp only [Bool.or_self, Bool.false_eq_true, ite_false]
    rw [hdiv, hmod, List.take_left, List.drop_left, hrt, Nat.div_add_mod,
      combUnrankRev_combRankRev hsd, List.reverse_reverse]
    simp only [h1, h40, decide_true, Bool.and_self, ite_true]
    exact decodeCombTails_spec 0 l hlen

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
private theorem decodeComb16ValsM_encodeComb16ValsM {m : ℕ} {l : List ConsensusVal} {rem : ℕ}
    {payload : ByteString} (h : encodeComb16ValsM m l = some (rem, payload)) :
    rem < m ∧ 62 * l.length ≤ payload.length ∧ payload.length < 62 * (l.length + 1) ∧
      decodeComb16ValsM m rem payload = some l := by
  unfold encodeComb16ValsM at h
  dsimp only at h
  split_ifs at h with hc hr
  cases h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hc hr
  obtain ⟨⟨⟨⟨hm, h1⟩, h40⟩, hsort⟩, hlen⟩ := hc
  obtain ⟨hrlen, hrt⟩ := hr
  have htlen := comb_tails_length l hlen
  set r := combRankRev l.length (combYs 0 l).reverse
  have hplen : (natToBytes256 (r / m) ++
      l.flatMap fun v => (ConsensusValSerial.encode v).drop 2).length =
      (natToBytes256 (r / m)).length + 62 * l.length := by
    rw [List.length_append, htlen]
  have hdiv : (natToBytes256 (r / m) ++
      l.flatMap fun v => (ConsensusValSerial.encode v).drop 2).length / 62 = l.length := by
    rw [hplen]; omega
  have hmod : (natToBytes256 (r / m) ++
      l.flatMap fun v => (ConsensusValSerial.encode v).drop 2).length % 62 =
      (natToBytes256 (r / m)).length := by
    rw [hplen]; omega
  have hpw : (combYs 0 l).reverse.Pairwise (· > ·) :=
    List.pairwise_reverse.2 (combYs_pairwise 0 l hsort)
  have hbd : ∀ z ∈ (combYs 0 l).reverse, z < 65576 := by
    intro z hz
    have := combYs_bound 0 l z (List.mem_reverse.1 hz)
    omega
  have hsd : StrictlyDec l.length (combYs 0 l).reverse := by
    have hsd0 := strictlyDec_of_pairwise (combYs 0 l).reverse hpw hbd
    rwa [List.length_reverse, combYs_length] at hsd0
  refine ⟨Nat.mod_lt _ hm, by rw [hplen]; omega, by rw [hplen]; omega, ?_⟩
  unfold decodeComb16ValsM
  dsimp only
  rw [hdiv, hmod, List.take_left, List.drop_left, hrt, Nat.div_add_mod,
    combUnrankRev_combRankRev hsd, List.reverse_reverse]
  simp only [h1, h40, decide_true, Bool.and_self, ite_true]
  exact decodeCombTails_spec 0 l hlen

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.encodeVote_some_cases (v : ConsensusVal) :
    (∃ b q, rankFrame (ConsensusValSerial.encode v) = b :: q ∧ q.length = 63 ∧ b.toNat < 125 ∧
      encodeVote (some v) = b :: q) ∨
    (∃ b q, rankFrame (ConsensusValSerial.encode v) = b :: q ∧ q.length = 63 ∧ ¬ b.toNat < 125 ∧
      encodeVote (some v) = 125 :: b :: q) ∨
    encodeVote (some v) = 253 :: 20 :: ConsensusValSerial.encode v := by
  unfold encodeVote
  dsimp only
  cases h : rankFrame (ConsensusValSerial.encode v) with
  | nil => exact .inr (.inr rfl)
  | cons b q =>
    dsimp only
    split_ifs with h63 hb
    · exact .inl ⟨b, q, rfl, beq_iff_eq.mp h63, hb, rfl⟩
    · exact .inr (.inl ⟨b, q, rfl, beq_iff_eq.mp h63, hb, rfl⟩)
    · exact .inr (.inr rfl)

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeVoteSome_encodeVote_some (v : ConsensusVal) :
    decodeVoteSome (encodeVote (some v)) = some v := by
  rcases encodeVote_some_cases v with ⟨b, q, he, h63, hb, h⟩ | ⟨b, q, he, h63, -, h⟩ | h <;> rw [h]
  · have hne253 : b ≠ 253 := fun hc => by rw [hc] at hb; simp at hb
    have hne125 : b ≠ 125 := fun hc => by rw [hc] at hb; simp at hb
    have hm : decodeVoteSome (b :: q) = ConsensusValSerial.decode (unrankFrame (b :: q)) := by
      unfold decodeVoteSome
      split
      · next heq => cases heq
      · next r heq => exact absurd (List.cons.inj heq).1 hne253
      · next b' q' _ heq =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj heq
        simp [hne125, hb, h63]
    rw [hm, ← he, unrankFrame_rankFrame, ConsensusValSerial.decode_encode]
  · have h64 : (b :: q).length = 64 := by simp [h63]
    have hm : decodeVoteSome (125 :: b :: q) = ConsensusValSerial.decode (unrankFrame (b :: q)) := by
      simp [decodeVoteSome, h64]
    rw [hm, ← he, unrankFrame_rankFrame, ConsensusValSerial.decode_encode]
  · simp [decodeVoteSome, ConsensusValSerial.decode_encode]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeBallot_encodeBallot {n : ℕ} {b : Ballot} (h : b.1.length ≤ n) :
    decodeBallot n (encodeBallot b) = some b := by
  unfold encodeBallot
  dsimp only
  cases hp : packQuorum5 b.1 with
  | some idx =>
    dsimp only
    by_cases he64 : ((ConsensusValSerial.encode b.2).length == 64) = true
    · rw [ite_cond_eq_true _ _ (eq_true he64)]
      obtain ⟨hlt, heq, hlen⟩ := packQuorum5_spec hp
      have h5 : 5 ≤ n := by omega
      have hto := toUInt8_toNat_of_lt (show 211 + idx < 256 by omega)
      have hne : (211 + idx).toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
      have hsub : (211 + idx).toUInt8.toNat - 211 = idx := by omega
      have hge : 211 ≤ (211 + idx).toUInt8.toNat := by omega
      have hlt2 : (211 + idx).toUInt8.toNat < 232 := by omega
      simp only [decodeBallot, hne, ite_false, hge, hlt2, he64, h5, decide_true, Bool.and_self,
        ite_true, hsub, heq, ConsensusValSerial.decode_encode, Option.map_some]
    · rw [ite_cond_eq_false _ _ (eq_false he64)]
      split_ifs with hm
      · have hS : nodesOfMask (maskOfNodes b.1) = b.1 := beq_iff_eq.mp hm
        simp only [decodeBallot, ite_true, Serialize.decodeNat_encodeNat, Option.bind_some, hS,
          ite_cond_eq_true _ _ (eq_true h), ConsensusValSerial.decode_encode, Option.map_some]
      · simp only [decodeBallot, ite_true, Serialize.decodeNat_encodeNat, Option.bind_some,
          ite_cond_eq_true _ _ (eq_true h), decodeNats_encodeNats, ConsensusValSerial.decode_encode,
          Option.map_some]
  | none =>
    dsimp only
    split_ifs with hm
    · have hS : nodesOfMask (maskOfNodes b.1) = b.1 := beq_iff_eq.mp hm
      simp only [decodeBallot, ite_true, Serialize.decodeNat_encodeNat, Option.bind_some, hS,
        ite_cond_eq_true _ _ (eq_true h), ConsensusValSerial.decode_encode, Option.map_some]
    · simp only [decodeBallot, ite_true, Serialize.decodeNat_encodeNat, Option.bind_some,
        ite_cond_eq_true _ _ (eq_true h), decodeNats_encodeNats, ConsensusValSerial.decode_encode,
        Option.map_some]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeRow_encodeBallot (n : ℕ) (b : Ballot) :
    decodeRow n (encodeBallot b) = none := by
  unfold encodeBallot
  dsimp only
  cases hp : packQuorum5 b.1 with
  | some idx =>
    dsimp only
    by_cases he64 : ((ConsensusValSerial.encode b.2).length == 64) = true
    · rw [ite_cond_eq_true _ _ (eq_true he64)]
      obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
      have hto := toUInt8_toNat_of_lt (show 211 + idx < 256 by omega)
      have hne : (211 + idx).toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
      have hnl : ¬ (211 + idx).toUInt8.toNat < 190 := by omega
      simp only [decodeRow, hne, ite_false, hnl, decide_false, Bool.and_false, Bool.false_and,
        Bool.false_eq_true]
    · rw [ite_cond_eq_false _ _ (eq_false he64)]; split_ifs <;> rfl
  | none => dsimp only; split_ifs <;> rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeOwnRow_encodeBallot (n : ℕ) (b : Ballot) :
    decodeOwnRow n (encodeBallot b) = none := rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeBallot_encodeRow (n : ℕ) (b : Row) :
    decodeBallot n (encodeRow b) = none := by
  unfold encodeRow
  cases b.2 with
  | full l =>
    dsimp only
    cases hp : packQuorum5 b.1 with
    | some idx =>
      obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
      cases hc : encodeComb16Vals3 l with
      | some p =>
        rcases p with ⟨rem, payload⟩
        dsimp only
        by_cases hlen : (!(decide (62 ≤ (rowCombTail b.1 l payload).length) &&
            decide ((rowCombTail b.1 l payload).length ≤ 63))) = true
        · rw [if_pos hlen]
          have hrem := (decodeComb16Vals3_encodeComb16Vals3 hc).1
          have hto := toUInt8_toNat_of_lt (show 127 + idx * 3 + rem < 256 by omega)
          have hne : (127 + idx * 3 + rem).toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
          have hng : ¬ 211 ≤ (127 + idx * 3 + rem).toUInt8.toNat := by omega
          simp only [decodeBallot, hne, ite_false, hng, decide_false, Bool.false_and, Bool.false_eq_true]
        · rw [if_neg hlen]; split_ifs <;> rfl
      | none => split_ifs <;> rfl
    | none =>
      cases encodeComb16Vals3 l <;> split_ifs <;> rfl
  | pref ps =>
    dsimp only
    split_ifs <;> rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeOwnRow_encodeRow (n : ℕ) (b : Row) :
    decodeOwnRow n (encodeRow b) = none := rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeActivated_encodeBallot (b : Ballot) :
    decodeActivated (encodeBallot b) = none := by
  unfold encodeBallot
  dsimp only
  cases hp : packQuorum5 b.1 with
  | some idx =>
    dsimp only
    by_cases he64 : ((ConsensusValSerial.encode b.2).length == 64) = true
    · rw [ite_cond_eq_true _ _ (eq_true he64)]
      obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
      exact decodeActivated_of_ne (toUInt8_ne_const (by omega) (by simp; omega))
    · rw [ite_cond_eq_false _ _ (eq_false he64)]; split_ifs <;> rfl
  | none => dsimp only; split_ifs <;> rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeActivated_encodeRow (b : Row) :
    decodeActivated (encodeRow b) = none := by
  unfold encodeRow
  cases b.2 with
  | full l =>
    dsimp only
    cases hp : packQuorum5 b.1 with
    | some idx =>
      obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
      cases hc : encodeComb16Vals3 l with
      | some p =>
        rcases p with ⟨rem, payload⟩
        dsimp only
        by_cases hlen : (!(decide (62 ≤ (rowCombTail b.1 l payload).length) &&
            decide ((rowCombTail b.1 l payload).length ≤ 63))) = true
        · rw [if_pos hlen]
          have hrem := (decodeComb16Vals3_encodeComb16Vals3 hc).1
          exact decodeActivated_of_ne (toUInt8_ne_const (by omega) (by simp; omega))
        · rw [if_neg hlen]; split_ifs <;> rfl
      | none => split_ifs <;> rfl
    | none =>
      cases encodeComb16Vals3 l <;> split_ifs <;> rfl
  | pref ps =>
    dsimp only
    split_ifs <;> rfl

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.decodeAck_encodeAck {n : ℕ} {S : List ℕ} (h : S.length ≤ n) :
    decodeAck n (encodeAck S) = some S := by
  unfold encodeAck
  cases hp : packQuorum5 S with
  | some idx =>
    obtain ⟨hlt, heq, hlen⟩ := packQuorum5_spec hp
    have h5 : 5 ≤ n := by omega
    have hto := toUInt8_toNat_of_lt (show 232 + idx < 256 by omega)
    have hne : (232 + idx).toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
    have hge : 232 ≤ (232 + idx).toUInt8.toNat := by omega
    have hlt2 : (232 + idx).toUInt8.toNat < 253 := by omega
    have hsub : (232 + idx).toUInt8.toNat - 232 = idx := by omega
    simp only [decodeAck, hne, ite_false, List.isEmpty_nil, hge, hlt2, h5, decide_true,
      Bool.and_self, ite_true, hsub, heq]
  | none =>
    split_ifs with hm
    · have hS : nodesOfMask (maskOfNodes S) = S := beq_iff_eq.mp hm
      have hnat := Serialize.decodeNat_encodeNat (maskOfNodes S) []
      rw [List.append_nil] at hnat
      simp [decodeAck, hnat, hS, h]
    · have hn := decodeNats_encodeNats S []
      rw [List.append_nil] at hn
      simp [decodeAck, Serialize.decodeNat_encodeNat, h, hn]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeRow_encodeAck (n : ℕ) (S : List ℕ) :
    decodeRow n (encodeAck S) = none := by
  unfold encodeAck
  cases hp : packQuorum5 S with
  | some idx =>
    obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
    have hto := toUInt8_toNat_of_lt (show 232 + idx < 256 by omega)
    have hne : (232 + idx).toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
    have hnl : ¬ (232 + idx).toUInt8.toNat < 190 := by omega
    simp only [decodeRow, hne, ite_false, hnl, decide_false, Bool.and_false, Bool.false_and,
      Bool.false_eq_true]
  | none => split_ifs <;> rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeOwnRow_encodeAck (n : ℕ) (S : List ℕ) :
    decodeOwnRow n (encodeAck S) = none := rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeBallot_encodeAck (n : ℕ) (S : List ℕ) :
    decodeBallot n (encodeAck S) = none := by
  unfold encodeAck
  cases hp : packQuorum5 S with
  | some idx =>
    obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
    have hto := toUInt8_toNat_of_lt (show 232 + idx < 256 by omega)
    have hne : (232 + idx).toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
    have hnl : ¬ (232 + idx).toUInt8.toNat < 232 := by omega
    simp only [decodeBallot, hne, ite_false, hnl, decide_false, Bool.and_false, Bool.false_and,
      Bool.false_eq_true]
  | none => split_ifs <;> rfl

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.decodeActivated_encodeAck (S : List ℕ) :
    decodeActivated (encodeAck S) = none := by
  unfold encodeAck
  cases hp : packQuorum5 S with
  | some idx =>
    obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
    exact decodeActivated_of_ne (toUInt8_ne_const (by omega) (by simp; omega))
  | none => split_ifs <;> rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeAck_encodeRow (n : ℕ) (b : Row) :
    decodeAck n (encodeRow b) = none := by
  unfold encodeRow
  cases b.2 with
  | full l =>
    dsimp only
    cases hp : packQuorum5 b.1 with
    | some idx =>
      obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
      cases hc : encodeComb16Vals3 l with
      | some p =>
        rcases p with ⟨rem, payload⟩
        dsimp only
        by_cases hlen : (!(decide (62 ≤ (rowCombTail b.1 l payload).length) &&
            decide ((rowCombTail b.1 l payload).length ≤ 63))) = true
        · rw [if_pos hlen]
          have hrem := (decodeComb16Vals3_encodeComb16Vals3 hc).1
          have hto := toUInt8_toNat_of_lt (show 127 + idx * 3 + rem < 256 by omega)
          have hne : (127 + idx * 3 + rem).toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
          have hng : ¬ 232 ≤ (127 + idx * 3 + rem).toUInt8.toNat := by omega
          simp only [decodeAck, hne, ite_false, hng, decide_false, Bool.and_false, Bool.false_and,
            Bool.false_eq_true]
        · rw [if_neg hlen]; split_ifs <;> rfl
      | none => split_ifs <;> rfl
    | none =>
      cases encodeComb16Vals3 l <;> split_ifs <;> rfl
  | pref ps =>
    dsimp only
    split_ifs <;> rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeAck_encodeBallot (n : ℕ) (b : Ballot) :
    decodeAck n (encodeBallot b) = none := by
  unfold encodeBallot
  dsimp only
  cases hp : packQuorum5 b.1 with
  | some idx =>
    dsimp only
    by_cases he64 : ((ConsensusValSerial.encode b.2).length == 64) = true
    · rw [ite_cond_eq_true _ _ (eq_true he64)]
      obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
      have hto := toUInt8_toNat_of_lt (show 211 + idx < 256 by omega)
      have hne : (211 + idx).toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
      have hng : ¬ 232 ≤ (211 + idx).toUInt8.toNat := by omega
      simp only [decodeAck, hne, ite_false, hng, decide_false, Bool.and_false, Bool.false_and,
        Bool.false_eq_true]
    · rw [ite_cond_eq_false _ _ (eq_false he64)]; split_ifs <;> rfl
  | none => dsimp only; split_ifs <;> rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeVoteSome_encodeRow (b : Row) :
    decodeVoteSome (encodeRow b) = none := by
  unfold encodeRow
  cases b.2 with
  | full l =>
    dsimp only
    cases hp : packQuorum5 b.1 with
    | some idx =>
      obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
      cases hc : encodeComb16Vals3 l with
      | some p =>
        rcases p with ⟨rem, payload⟩
        dsimp only
        by_cases hlen : (!(decide (62 ≤ (rowCombTail b.1 l payload).length) &&
            decide ((rowCombTail b.1 l payload).length ≤ 63))) = true
        · rw [ite_cond_eq_true _ _ (eq_true hlen)]
          have hrem := (decodeComb16Vals3_encodeComb16Vals3 hc).1
          have hto := toUInt8_toNat_of_lt (show 127 + idx * 3 + rem < 256 by omega)
          exact decodeVoteSome_of_ne (toUInt8_ne_const (by omega) (by simp; omega)) (by omega)
            (toUInt8_ne_const (by omega) (by simp; omega))
        · rw [ite_cond_eq_false _ _ (eq_false hlen)]; split_ifs <;> rfl
      | none => split_ifs <;> rfl
    | none =>
      cases encodeComb16Vals3 l <;> split_ifs <;> rfl
  | pref ps =>
    dsimp only
    split_ifs <;> rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeVoteSome_encodeBallot (b : Ballot) :
    decodeVoteSome (encodeBallot b) = none := by
  unfold encodeBallot
  dsimp only
  cases hp : packQuorum5 b.1 with
  | some idx =>
    dsimp only
    by_cases he64 : ((ConsensusValSerial.encode b.2).length == 64) = true
    · rw [ite_cond_eq_true _ _ (eq_true he64)]
      obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
      have hto := toUInt8_toNat_of_lt (show 211 + idx < 256 by omega)
      exact decodeVoteSome_of_ne (toUInt8_ne_const (by omega) (by simp; omega)) (by omega)
        (toUInt8_ne_const (by omega) (by simp; omega))
    · rw [ite_cond_eq_false _ _ (eq_false he64)]; split_ifs <;> rfl
  | none => dsimp only; split_ifs <;> rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeVoteSome_encodeAck (S : List ℕ) :
    decodeVoteSome (encodeAck S) = none := by
  unfold encodeAck
  cases hp : packQuorum5 S with
  | some idx =>
    obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
    have hto := toUInt8_toNat_of_lt (show 232 + idx < 256 by omega)
    exact decodeVoteSome_of_ne (toUInt8_ne_const (by omega) (by simp; omega)) (by omega)
      (toUInt8_ne_const (by omega) (by simp; omega))
  | none => split_ifs <;> rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeRow_encodeVote (n : ℕ) (o : Option ConsensusVal) :
    decodeRow n (encodeVote o) = none := by
  cases o with
  | none => rfl
  | some v =>
    rcases encodeVote_some_cases v with ⟨b, q, -, -, hb, h⟩ | ⟨b, q, -, -, -, h⟩ | h <;> rw [h]
    · have hne : b ≠ 253 := fun hc => by rw [hc] at hb; simp at hb
      have hng : ¬ 127 ≤ b.toNat := by omega
      simp only [decodeRow, hne, ite_false, hng, decide_false, Bool.false_and, Bool.false_eq_true]
    · rfl
    · rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeOwnRow_encodeVote (n : ℕ) (o : Option ConsensusVal) :
    decodeOwnRow n (encodeVote o) = none := rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeBallot_encodeVote (n : ℕ) (o : Option ConsensusVal) :
    decodeBallot n (encodeVote o) = none := by
  cases o with
  | none => rfl
  | some v =>
    rcases encodeVote_some_cases v with ⟨b, q, -, -, hb, h⟩ | ⟨b, q, -, -, -, h⟩ | h <;> rw [h]
    · have hne : b ≠ 253 := fun hc => by rw [hc] at hb; simp at hb
      have hng : ¬ 211 ≤ b.toNat := by omega
      simp only [decodeBallot, hne, ite_false, hng, decide_false, Bool.false_and, Bool.false_eq_true]
    · rfl
    · rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeAck_encodeVote (n : ℕ) (o : Option ConsensusVal) :
    decodeAck n (encodeVote o) = none := by
  cases o with
  | none => rfl
  | some v =>
    rcases encodeVote_some_cases v with ⟨b, q, -, -, hb, h⟩ | ⟨b, q, -, -, -, h⟩ | h <;> rw [h]
    · have hne : b ≠ 253 := fun hc => by rw [hc] at hb; simp at hb
      have hng : ¬ 232 ≤ b.toNat := by omega
      simp only [decodeAck, hne, ite_false, hng, decide_false, Bool.and_false, Bool.false_and,
        Bool.false_eq_true]
    · rfl
    · rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.encodeVote_ne_253 {o : Option ConsensusVal} {sub : UInt8} {q : ByteString}
    (h1 : sub ≠ 3) (h2 : sub ≠ 20) : encodeVote o ≠ 253 :: sub :: q := by
  cases o with
  | none => intro h; simp [encodeVote] at h; exact h1 h.1.symm
  | some v =>
    rcases encodeVote_some_cases v with ⟨b, r, -, -, hb, h⟩ | ⟨b, r, -, -, -, h⟩ | h <;> rw [h]
    · intro hc; have := (List.cons.inj hc).1; rw [this] at hb; simp at hb
    · simp
    · intro hc; exact h2 (List.cons.inj (List.cons.inj hc).2).1.symm

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.encodeRow_ne_253 {b : Row} {sub : UInt8} {q : ByteString}
    (h1 : sub ≠ 9) (h2 : sub ≠ 10) (h3 : sub ≠ 11) (h4 : sub ≠ 4) (h5 : sub ≠ 16) :
    encodeRow b ≠ 253 :: sub :: q := by
  unfold encodeRow
  cases b.2 with
  | full l =>
    dsimp only
    cases hp : packQuorum5 b.1 with
    | some idx =>
      obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
      cases hc : encodeComb16Vals3 l with
      | some p =>
        rcases p with ⟨rem, payload⟩
        dsimp only
        by_cases hlen : (!(decide (62 ≤ (rowCombTail b.1 l payload).length) &&
            decide ((rowCombTail b.1 l payload).length ≤ 63))) = true
        · rw [if_pos hlen]
          have hrem := (decodeComb16Vals3_encodeComb16Vals3 hc).1
          have hne := toUInt8_ne_const (a := 127 + idx * 3 + rem) (c := 253) (by omega) (by simp; omega)
          intro h; exact hne (List.cons.inj h).1
        · rw [if_neg hlen]
          split_ifs <;> intro h
          · exact h1 (List.cons.inj (List.cons.inj h).2).1.symm
          · exact h2 (List.cons.inj (List.cons.inj h).2).1.symm
          · exact h3 (List.cons.inj (List.cons.inj h).2).1.symm
      | none =>
        split_ifs <;> intro h
        · exact h1 (List.cons.inj (List.cons.inj h).2).1.symm
        · exact h2 (List.cons.inj (List.cons.inj h).2).1.symm
        · exact h3 (List.cons.inj (List.cons.inj h).2).1.symm
    | none =>
      cases encodeComb16Vals3 l <;>
      · split_ifs <;> intro h
        · exact h1 (List.cons.inj (List.cons.inj h).2).1.symm
        · exact h2 (List.cons.inj (List.cons.inj h).2).1.symm
        · exact h3 (List.cons.inj (List.cons.inj h).2).1.symm
  | pref ps =>
    dsimp only
    split_ifs <;> intro h
    · exact h4 (List.cons.inj (List.cons.inj h).2).1.symm
    · exact h5 (List.cons.inj (List.cons.inj h).2).1.symm

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.encodeVote_ne_voteOwn (o : Option ConsensusVal) :
    encodeVote o ≠ encodeVoteOwn := by
  cases o with
  | none => simp [encodeVote, encodeVoteOwn]
  | some v =>
    rcases encodeVote_some_cases v with ⟨b, r, -, -, hb, h⟩ | ⟨b, r, -, -, -, h⟩ | h <;> rw [h]
    · intro hc; have := (List.cons.inj hc).1; rw [this] at hb; simp at hb
    · simp [encodeVoteOwn]
    · simp [encodeVoteOwn]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.encodeRow_ne_voteOwn (b : Row) : encodeRow b ≠ encodeVoteOwn := by
  unfold encodeRow encodeVoteOwn
  cases b.2 with
  | full l =>
    dsimp only
    cases hp : packQuorum5 b.1 with
    | some idx =>
      obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
      cases hc : encodeComb16Vals3 l with
      | some p =>
        rcases p with ⟨rem, payload⟩
        dsimp only
        by_cases hlen : (!(decide (62 ≤ (rowCombTail b.1 l payload).length) &&
            decide ((rowCombTail b.1 l payload).length ≤ 63))) = true
        · rw [if_pos hlen]
          have hrem := (decodeComb16Vals3_encodeComb16Vals3 hc).1
          have hne := toUInt8_ne_const (a := 127 + idx * 3 + rem) (c := 126) (by omega) (by simp; omega)
          intro h; exact hne (List.cons.inj h).1
        · rw [if_neg hlen]; split_ifs <;> simp
      | none => split_ifs <;> simp
    | none => cases encodeComb16Vals3 l <;> split_ifs <;> simp
  | pref ps =>
    dsimp only
    split_ifs <;> simp

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.encodeBallot_ne_voteOwn (b : Ballot) : encodeBallot b ≠ encodeVoteOwn := by
  unfold encodeBallot encodeVoteOwn
  dsimp only
  cases hp : packQuorum5 b.1 with
  | some idx =>
    dsimp only
    by_cases he64 : ((ConsensusValSerial.encode b.2).length == 64) = true
    · rw [ite_cond_eq_true _ _ (eq_true he64)]
      obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
      have hne := toUInt8_ne_const (a := 211 + idx) (c := 126) (by omega) (by simp; omega)
      intro h; exact hne (List.cons.inj h).1
    · rw [ite_cond_eq_false _ _ (eq_false he64)]; split_ifs <;> simp
  | none => dsimp only; split_ifs <;> simp

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.encodeAck_ne_voteOwn (S : List ℕ) : encodeAck S ≠ encodeVoteOwn := by
  unfold encodeAck encodeVoteOwn
  cases hp : packQuorum5 S with
  | some idx =>
    obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
    have hne := toUInt8_ne_const (a := 232 + idx) (c := 126) (by omega) (by simp; omega)
    intro h; exact hne (List.cons.inj h).1
  | none => split_ifs <;> simp

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.encodeCastOwn_ne_voteOwn (S : List ℕ) (v : ConsensusVal) (L : List ConsensusVal) :
    encodeCastOwn S v L ≠ encodeVoteOwn :=
  encodeRow_ne_voteOwn _

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.encodeBallot_ne_253 {b : Ballot} {sub : UInt8} {q : ByteString}
    (h1 : sub ≠ 12) (h2 : sub ≠ 13) : encodeBallot b ≠ 253 :: sub :: q := by
  unfold encodeBallot
  dsimp only
  cases hp : packQuorum5 b.1 with
  | some idx =>
    dsimp only
    by_cases he64 : ((ConsensusValSerial.encode b.2).length == 64) = true
    · rw [ite_cond_eq_true _ _ (eq_true he64)]
      obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
      have hne := toUInt8_ne_const (a := 211 + idx) (c := 253) (by omega) (by simp; omega)
      intro h; exact hne (List.cons.inj h).1
    · rw [ite_cond_eq_false _ _ (eq_false he64)]
      split_ifs <;> intro h
      · exact h1 (List.cons.inj (List.cons.inj h).2).1.symm
      · exact h2 (List.cons.inj (List.cons.inj h).2).1.symm
  | none =>
    dsimp only
    split_ifs <;> intro h
    · exact h1 (List.cons.inj (List.cons.inj h).2).1.symm
    · exact h2 (List.cons.inj (List.cons.inj h).2).1.symm

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.encodeAck_ne_253 {S : List ℕ} {sub : UInt8} {q : ByteString}
    (h1 : sub ≠ 14) (h2 : sub ≠ 15) : encodeAck S ≠ 253 :: sub :: q := by
  unfold encodeAck
  cases hp : packQuorum5 S with
  | some idx =>
    obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
    have hne := toUInt8_ne_const (a := 232 + idx) (c := 253) (by omega) (by simp; omega)
    intro h; exact hne (List.cons.inj h).1
  | none =>
    split_ifs <;> intro h
    · exact h1 (List.cons.inj (List.cons.inj h).2).1.symm
    · exact h2 (List.cons.inj (List.cons.inj h).2).1.symm

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
private theorem encodeRow_full_ne_253 {S : List ℕ} {l : List ConsensusVal} {sub : UInt8}
    {q : ByteString} (h1 : sub ≠ 9) (h2 : sub ≠ 10) (h3 : sub ≠ 11) :
    encodeRow (S, .full l) ≠ 253 :: sub :: q := by
  unfold encodeRow
  dsimp only
  cases hp : packQuorum5 S with
  | some idx =>
    obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
    cases hc : encodeComb16Vals3 l with
    | some p =>
      rcases p with ⟨rem, payload⟩
      dsimp only
      by_cases hlen : (!(decide (62 ≤ (rowCombTail S l payload).length) &&
          decide ((rowCombTail S l payload).length ≤ 63))) = true
      · rw [if_pos hlen]
        have hrem := (decodeComb16Vals3_encodeComb16Vals3 hc).1
        have hne := toUInt8_ne_const (a := 127 + idx * 3 + rem) (c := 253) (by omega) (by simp; omega)
        intro h; exact hne (List.cons.inj h).1
      · rw [if_neg hlen]
        split_ifs <;> intro h
        · exact h1 (List.cons.inj (List.cons.inj h).2).1.symm
        · exact h2 (List.cons.inj (List.cons.inj h).2).1.symm
        · exact h3 (List.cons.inj (List.cons.inj h).2).1.symm
    | none =>
      split_ifs <;> intro h
      · exact h1 (List.cons.inj (List.cons.inj h).2).1.symm
      · exact h2 (List.cons.inj (List.cons.inj h).2).1.symm
      · exact h3 (List.cons.inj (List.cons.inj h).2).1.symm
  | none =>
    cases encodeComb16Vals3 l <;>
    · split_ifs <;> intro h
      · exact h1 (List.cons.inj (List.cons.inj h).2).1.symm
      · exact h2 (List.cons.inj (List.cons.inj h).2).1.symm
      · exact h3 (List.cons.inj (List.cons.inj h).2).1.symm

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.encodeCastOwn_ne_253 {S : List ℕ} {v : ConsensusVal} {L : List ConsensusVal}
    {sub : UInt8} {q : ByteString} (h1 : sub ≠ 9) (h2 : sub ≠ 10) (h3 : sub ≠ 11) :
    encodeCastOwn S v L ≠ 253 :: sub :: q :=
  encodeRow_full_ne_253 h1 h2 h3

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeActivated_encodeCastOwn (S : List ℕ) (v : ConsensusVal)
    (L : List ConsensusVal) : decodeActivated (encodeCastOwn S v L) = none :=
  decodeActivated_encodeRow _

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeVoteSome_encodeCastOwn (S : List ℕ) (v : ConsensusVal)
    (L : List ConsensusVal) : decodeVoteSome (encodeCastOwn S v L) = none :=
  decodeVoteSome_encodeRow _

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeBallot_encodeCastOwn (n : ℕ) (S : List ℕ) (v : ConsensusVal)
    (L : List ConsensusVal) : decodeBallot n (encodeCastOwn S v L) = none :=
  decodeBallot_encodeRow n _

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeAck_encodeCastOwn (n : ℕ) (S : List ℕ) (v : ConsensusVal)
    (L : List ConsensusVal) : decodeAck n (encodeCastOwn S v L) = none :=
  decodeAck_encodeRow n _

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
private theorem encodeComb16Vals_ne_zero {l : List ConsensusVal} {payload : ByteString}
    (h : encodeComb16Vals l = some payload) : payload ≠ [0] := by
  unfold encodeComb16Vals at h
  dsimp only at h
  split_ifs at h with hc hr
  cases h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hc
  have htlen := comb_tails_length l hc.2
  intro he
  have hlen : (natToBytes256 (combRankRev l.length (combYs 0 l).reverse) ++
      l.flatMap fun v => (ConsensusValSerial.encode v).drop 2).length = 1 := by rw [he]; rfl
  rw [List.length_append, htlen] at hlen
  omega

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeOwnRow_length {n : ℕ} {p : ByteString} {b : FullRow}
    (h : decodeOwnRow n p = some b) : b.1.length ≤ n := by
  cases h

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.decodeNats_length {k : ℕ} {p : ByteString} {l : List ℕ × ByteString}
    (h : decodeNats k p = some l) : l.1.length = k := by
  induction k generalizing p l with
  | zero =>
    cases h
    rfl
  | succ k ih =>
    obtain ⟨m, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.1 h
    simp [ih hl']

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeVals_encodeVals (l : List ConsensusVal) :
    decodeVals l.length (encodeVals l) = some l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h : encodeVals (a :: l) = Serialize.encodeNat (ConsensusValSerial.encode a).length ++
        (ConsensusValSerial.encode a ++ encodeVals l) := by
      simp [encodeVals]
    rw [h, List.length_cons, decodeVals, Serialize.decodeNat_encodeNat]
    simp [ih, ConsensusValSerial.decode_encode]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.length_le_encodeVals (l : List ConsensusVal) :
    l.length ≤ (encodeVals l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 : 0 < (Serialize.encodeNat (ConsensusValSerial.encode a).length).length := by
      rw [List.length_pos_iff]
      intro h0
      have h2 := Serialize.decodeNat_encodeNat (ConsensusValSerial.encode a).length []
      rw [h0] at h2
      simp [Serialize.decodeNat] at h2
    simp only [encodeVals, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    omega

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
private theorem rowValueWidth_spec {l : List ConsensusVal} {width : ℕ}
    (h : rowValueWidth l = some width) :
    0 < width ∧ ∀ v ∈ l, (ConsensusValSerial.encode v).length = width := by
  cases l with
  | nil => simp [rowValueWidth] at h
  | cons first rest =>
    simp only [rowValueWidth] at h
    split_ifs at h with packed
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at packed
    refine ⟨packed.1.2, ?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with eq | member
    · subst v; rfl
    · exact beq_iff_eq.mp (List.all_eq_true.mp packed.2 v member)

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
private theorem row_flat_length {l : List ConsensusVal} {width : ℕ}
    (lengths : ∀ v ∈ l, (ConsensusValSerial.encode v).length = width) :
    (l.flatMap ConsensusValSerial.encode).length = width * l.length := by
  induction l with
  | nil => simp
  | cons first tail ih =>
    have head := lengths first List.mem_cons_self
    have rest := ih (fun v hv => lengths v (List.mem_cons_of_mem _ hv))
    simp only [List.length_cons, List.flatMap_cons, List.length_append, head, rest, Nat.mul_succ]
    omega

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
private theorem fixed_row_values {l : List ConsensusVal} {width : ℕ}
    (lengths : ∀ v ∈ l, (ConsensusValSerial.encode v).length = width) :
    decodeFixedVals width l.length (l.flatMap ConsensusValSerial.encode) = some l := by
  induction l with
  | nil => rfl
  | cons first tail ih =>
    have h := lengths first List.mem_cons_self
    have ht := ih (fun v hv => lengths v (List.mem_cons_of_mem _ hv))
    simp only [List.length_cons, List.flatMap_cons, decodeFixedVals, List.take_left' h,
      List.drop_left' h, ConsensusValSerial.decode_encode, Option.bind_some, ht, Option.map_some]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
private theorem rowValues_length_le (l : List ConsensusVal) :
    l.length ≤ (encodeRowValues l).length := by
  unfold encodeRowValues
  split
  · have := length_le_encodeVals l
    simp only [List.length_append]
    omega
  · rename_i width hw
    have h := rowValueWidth_spec hw
    have bound := Nat.le_mul_of_pos_left l.length h.1
    rw [← row_flat_length h.2] at bound
    simp only [List.length_append]
    omega

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
private theorem rowValues_decode_encode (l : List ConsensusVal) {budget : ℕ}
    (h : l.length ≤ budget) : decodeRowValues budget (encodeRowValues l) = some l := by
  unfold encodeRowValues
  split
  · unfold decodeRowValues
    rw [Serialize.decodeNat_encodeNat]
    have hcount : 2 * l.length / 2 = l.length := by omega
    have htag : (2 * l.length) % 2 = 0 := by omega
    simp [hcount, htag, h, decodeVals_encodeVals]
  · rename_i width hw
    unfold decodeRowValues
    rw [Serialize.decodeNat_encodeNat]
    have hcount : (2 * l.length + 1) / 2 = l.length := by omega
    have htag : (2 * l.length + 1) % 2 ≠ 0 := by omega
    have lengthPositive : 0 < l.length := by
      cases l with
      | nil => simp [rowValueWidth] at hw
      | cons => simp
    have spec := rowValueWidth_spec hw
    have size := row_flat_length spec.2
    have inferWidth : (l.flatMap ConsensusValSerial.encode).length / l.length = width := by
      rw [size, Nat.mul_div_cancel _ lengthPositive]
    simp only [Option.bind_some, hcount, if_pos h, if_neg htag, inferWidth]
    simp [spec.1, size, fixed_row_values spec.2]

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
private theorem flatMap_id_fixed_length {w : ℕ} {ps : List ByteString}
    (h : ∀ p ∈ ps, p.length = w) : (ps.flatMap id).length = w * ps.length := by
  induction ps with
  | nil => simp
  | cons a rest ih =>
    have ha := h a List.mem_cons_self
    have hr := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    simp only [List.flatMap_cons, id_eq, List.length_append, List.length_cons, ha, hr, Nat.mul_succ]
    omega

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
private theorem splitFixed_flatMap_id {w : ℕ} {ps : List ByteString}
    (h : ∀ p ∈ ps, p.length = w) : splitFixed w ps.length (ps.flatMap id) = ps := by
  induction ps with
  | nil => rfl
  | cons a rest ih =>
    have ha := h a List.mem_cons_self
    have hr := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    simp only [List.length_cons, List.flatMap_cons, id_eq, splitFixed, List.take_left' ha,
      List.drop_left' ha, hr]

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
private theorem decodeLenPrefixed_encode (ps : List ByteString) :
    decodeLenPrefixed ps.length (ps.flatMap fun p => Serialize.encodeNat p.length ++ p) = some ps := by
  induction ps with
  | nil => rfl
  | cons a rest ih =>
    have h : (a :: rest).flatMap (fun p => Serialize.encodeNat p.length ++ p) =
        Serialize.encodeNat a.length ++ (a ++ rest.flatMap fun p => Serialize.encodeNat p.length ++ p) := by
      simp [List.flatMap_cons, List.append_assoc]
    rw [h, List.length_cons, decodeLenPrefixed, Serialize.decodeNat_encodeNat]
    have hle : a.length ≤ (a ++ rest.flatMap fun p => Serialize.encodeNat p.length ++ p).length := by
      simp
    simp only [Option.bind_some, if_pos hle, List.take_left' rfl, List.drop_left' rfl, ih, Option.map_some]

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
private theorem length_le_encodeLenPrefixed (ps : List ByteString) :
    ps.length ≤ (ps.flatMap fun p => Serialize.encodeNat p.length ++ p).length := by
  induction ps with
  | nil => simp
  | cons a rest ih =>
    have h1 : 0 < (Serialize.encodeNat a.length).length := by
      rw [List.length_pos_iff]
      intro h0
      have h2 := Serialize.decodeNat_encodeNat a.length []
      rw [h0] at h2
      simp [Serialize.decodeNat] at h2
    simp only [List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    omega

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.decodePrefixes_encodePrefixes (ps : List ByteString) :
    decodePrefixes (encodePrefixes ps) = some ps := by
  unfold encodePrefixes
  split_ifs with hall
  · have hlen : ∀ p ∈ ps, p.length = prefWidth := fun p hp =>
      beq_iff_eq.mp (List.all_eq_true.mp hall p hp)
    have hfl := flatMap_id_fixed_length hlen
    have hpos : 0 < prefWidth := by decide
    have hmod : (ps.flatMap id).length % prefWidth = 0 := by rw [hfl]; exact Nat.mul_mod_right _ _
    have hdiv : (ps.flatMap id).length / prefWidth = ps.length := by rw [hfl]; exact Nat.mul_div_right _ hpos
    simp only [decodePrefixes, if_pos hmod, hdiv, splitFixed_flatMap_id hlen]
  · have hle : ps.length ≤ (Serialize.encodeNat ps.length ++
        ps.flatMap fun p => Serialize.encodeNat p.length ++ p).length := by
      have := length_le_encodeLenPrefixed ps
      simp only [List.length_append]
      omega
    simp only [decodePrefixes, Serialize.decodeNat_encodeNat, Option.bind_some, if_pos hle,
      decodeLenPrefixed_encode]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeRow_encodeRow {n : ℕ} {b : Row} (h : b.1.length ≤ n) :
    decodeRow n (encodeRow b) = some b := by
  rcases b with ⟨S, body⟩
  dsimp only at h
  unfold encodeRow
  cases body with
  | full l =>
    dsimp only
    cases hp : packQuorum5 S with
    | some idx =>
      obtain ⟨hlt, heq, hlen⟩ := packQuorum5_spec hp
      cases hc : encodeComb16Vals3 l with
      | some p =>
        rcases p with ⟨rem, payload⟩
        dsimp only
        by_cases hguard : (!(decide (62 ≤ (rowCombTail S l payload).length) &&
            decide ((rowCombTail S l payload).length ≤ 63))) = true
        · rw [if_pos hguard]
          obtain ⟨hrem, hdec⟩ := decodeComb16Vals3_encodeComb16Vals3 hc
          have h5 : 5 ≤ n := by omega
          have hto := toUInt8_toNat_of_lt (show 127 + idx * 3 + rem < 256 by omega)
          have hne : (127 + idx * 3 + rem).toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
          have hge : 127 ≤ (127 + idx * 3 + rem).toUInt8.toNat := by omega
          have hlt2 : (127 + idx * 3 + rem).toUInt8.toNat < 190 := by omega
          have hdiv : ((127 + idx * 3 + rem).toUInt8.toNat - 127) / 3 = idx := by omega
          have hmod : ((127 + idx * 3 + rem).toUInt8.toNat - 127) % 3 = rem := by omega
          unfold rowCombTail at hguard ⊢
          by_cases hstub : l.isEmpty = true
          · rw [if_pos hstub] at hguard ⊢
            have hl : l = [] := List.isEmpty_iff.mp hstub
            subst hl
            have hrem0 : rem = 0 := by
              unfold encodeComb16Vals3 at hc
              simp at hc
              exact hc.1.symm
            subst hrem0
            simp only [decodeRow, hne, ite_false, hge, hlt2, hguard, h5, decide_true,
              Bool.and_self, ite_true, hdiv, hmod, heq, decodeComb16Vals3, List.isEmpty_nil,
              Bool.true_or, Option.map_some]
          · rw [if_neg hstub] at hguard ⊢
            simp only [decodeRow, hne, ite_false, hge, hlt2, hguard, h5, decide_true,
              Bool.and_self, ite_true, hdiv, hmod, heq, hdec, Option.map_some]
        · rw [if_neg hguard]
          split_ifs with hm he
          · have hS : nodesOfMask (maskOfNodes S) = S := beq_iff_eq.mp hm
            cases l with
            | nil =>
              have hnat := Serialize.decodeNat_encodeNat (maskOfNodes S) []
              rw [List.append_nil] at hnat
              simp [decodeRow, hnat, hS, h]
            | cons _ _ => simp at he
          · have hS : nodesOfMask (maskOfNodes S) = S := beq_iff_eq.mp hm
            have h1 : l.length ≤ (Serialize.encodeNat (maskOfNodes S) ++ encodeRowValues l).length := by
              have := rowValues_length_le l
              simp only [List.length_append]
              omega
            simp only [decodeRow, ite_true, Serialize.decodeNat_encodeNat, Option.bind_some, hS,
              if_pos h, rowValues_decode_encode l h1, Option.map_some]
          · have h1 : l.length ≤ (Serialize.encodeNat S.length ++ (encodeNats S ++ encodeRowValues l)).length := by
              have := rowValues_length_le l
              simp only [List.length_append]
              omega
            simp only [decodeRow, ite_true, Serialize.decodeNat_encodeNat, Option.bind_some, if_pos h,
              decodeNats_encodeNats, rowValues_decode_encode l h1, Option.map_some]
      | none =>
        split_ifs with hm he
        · have hS : nodesOfMask (maskOfNodes S) = S := beq_iff_eq.mp hm
          cases l with
          | nil =>
            have hnat := Serialize.decodeNat_encodeNat (maskOfNodes S) []
            rw [List.append_nil] at hnat
            simp [decodeRow, hnat, hS, h]
          | cons _ _ => simp at he
        · have hS : nodesOfMask (maskOfNodes S) = S := beq_iff_eq.mp hm
          have h1 : l.length ≤ (Serialize.encodeNat (maskOfNodes S) ++ encodeRowValues l).length := by
            have := rowValues_length_le l
            simp only [List.length_append]
            omega
          simp only [decodeRow, ite_true, Serialize.decodeNat_encodeNat, Option.bind_some, hS,
            if_pos h, rowValues_decode_encode l h1, Option.map_some]
        · have h1 : l.length ≤ (Serialize.encodeNat S.length ++ (encodeNats S ++ encodeRowValues l)).length := by
            have := rowValues_length_le l
            simp only [List.length_append]
            omega
          simp only [decodeRow, ite_true, Serialize.decodeNat_encodeNat, Option.bind_some, if_pos h,
            decodeNats_encodeNats, rowValues_decode_encode l h1, Option.map_some]
    | none =>
      cases encodeComb16Vals3 l <;>
      · split_ifs with hm he
        · have hS : nodesOfMask (maskOfNodes S) = S := beq_iff_eq.mp hm
          cases l with
          | nil =>
            have hnat := Serialize.decodeNat_encodeNat (maskOfNodes S) []
            rw [List.append_nil] at hnat
            simp [decodeRow, hnat, hS, h]
          | cons _ _ => simp at he
        · have hS : nodesOfMask (maskOfNodes S) = S := beq_iff_eq.mp hm
          have h1 : l.length ≤ (Serialize.encodeNat (maskOfNodes S) ++ encodeRowValues l).length := by
            have := rowValues_length_le l
            simp only [List.length_append]
            omega
          simp only [decodeRow, ite_true, Serialize.decodeNat_encodeNat, Option.bind_some, hS,
            if_pos h, rowValues_decode_encode l h1, Option.map_some]
        · have h1 : l.length ≤ (Serialize.encodeNat S.length ++ (encodeNats S ++ encodeRowValues l)).length := by
            have := rowValues_length_le l
            simp only [List.length_append]
            omega
          simp only [decodeRow, ite_true, Serialize.decodeNat_encodeNat, Option.bind_some, if_pos h,
            decodeNats_encodeNats, rowValues_decode_encode l h1, Option.map_some]
  | pref ps =>
    dsimp only
    split_ifs with hm
    · have hS : nodesOfMask (maskOfNodes S) = S := beq_iff_eq.mp hm
      simp only [decodeRow, ite_true, Serialize.decodeNat_encodeNat, Option.bind_some, hS,
        if_pos h, decodePrefixes_encodePrefixes, Option.map_some]
    · simp only [decodeRow, ite_true, Serialize.decodeNat_encodeNat, Option.bind_some, if_pos h,
        decodeNats_encodeNats, decodePrefixes_encodePrefixes, Option.map_some]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.encodeCastOwn_decode {n : ℕ} {S : List ℕ} {v : ConsensusVal}
    {L : List ConsensusVal} (h : S.length ≤ n) :
    (decodeOwnRow n (encodeCastOwn S v L) = some (S, L) ∧ decodeRow n (encodeCastOwn S v L) = none) ∨
      (decodeOwnRow n (encodeCastOwn S v L) = none ∧ decodeRow n (encodeCastOwn S v L) = some (S, .full (v :: L))) :=
  .inr ⟨rfl, decodeRow_encodeRow h⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
private theorem decodeHintBody_encodeHintBody (off : ℕ) (vals : List ConsensusVal) :
    decodeHintBody (encodeHintBody off vals).length (encodeHintBody off vals) = some (off, vals) := by
  unfold encodeHintBody
  split_ifs with hempty
  · have hnil : vals = [] := List.isEmpty_iff.1 hempty
    subst hnil
    have hnat := Serialize.decodeNat_encodeNat (2 * off) []
    rw [List.append_nil] at hnat
    have hmod : ¬ (2 * off) % 2 = 1 := by omega
    have hdiv : (2 * off) / 2 = off := by omega
    simp only [decodeHintBody, hnat, Option.bind_some, hmod, ite_false, List.isEmpty_nil, ite_true,
      hdiv]
  · cases hc : encodeComb16Vals vals with
    | none =>
      have h1 : vals.length ≤ (Serialize.encodeNat (2 * off) ++ encodeRowValues vals).length := by
        have := rowValues_length_le vals
        simp only [List.length_append]
        omega
      have hne_rv : (encodeRowValues vals).isEmpty = false := by
        have hlen := rowValues_length_le vals
        have hne : vals ≠ [] := by
          intro h; rw [h] at hempty; simp at hempty
        rw [List.isEmpty_eq_false_iff]
        intro he
        rw [he] at hlen
        cases vals with
        | nil => exact hne rfl
        | cons _ _ => simp at hlen
      have hmod : ¬ (2 * off) % 2 = 1 := by omega
      have hdiv : (2 * off) / 2 = off := by omega
      simp only [decodeHintBody, Serialize.decodeNat_encodeNat, Option.bind_some, hmod, ite_false,
        hne_rv, Bool.false_eq_true, rowValues_decode_encode vals h1, Option.map_some, hdiv]
    | some payload =>
      have hmod : (2 * off + 1) % 2 = 1 := by omega
      have hdiv : (2 * off + 1) / 2 = off := by omega
      have hdec := decodeComb16Vals_encodeComb16Vals hc
      simp only [decodeHintBody, Serialize.decodeNat_encodeNat, Option.bind_some, hmod, ite_true,
        hdec, Option.map_some, hdiv]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
private theorem decodeHint_packHint2Tag6 {rem : ℕ} {payload : ByteString}
    {vals : List ConsensusVal}
    (h62 : 62 ≤ payload.length) (h124 : payload.length < 124) (hrem : rem < 6)
    (hdec : decodeComb16ValsM 6 rem payload = some vals) :
    decodeHint (packHint2Tag rem :: payload) = some (true, 2, vals) := by
  unfold packHint2Tag
  split_ifs with h1 h2 h3
  · have hto := toUInt8_toNat_of_lt (show 244 + rem < 256 by omega)
    have hne249 : (244 + rem).toUInt8 ≠ 249 := toUInt8_ne_const (by omega) (by simp; omega)
    have hne250 : (244 + rem).toUInt8 ≠ 250 := toUInt8_ne_const (by omega) (by simp; omega)
    have hne254 : ((244 + rem).toUInt8 == 254) = false :=
      beq_eq_false_iff_ne.2 (toUInt8_ne_const (by omega) (by simp; omega))
    have hne255 : ((244 + rem).toUInt8 == 255) = false :=
      beq_eq_false_iff_ne.2 (toUInt8_ne_const (by omega) (by simp; omega))
    have hne126 : ((244 + rem).toUInt8 == 126) = false :=
      beq_eq_false_iff_ne.2 (toUInt8_ne_const (by omega) (by simp; omega))
    have hlt238 : ¬ (244 + rem).toUInt8.toNat < 238 := by omega
    have hlt242 : ¬ (244 + rem).toUInt8.toNat < 242 := by omega
    have hlt244 : ¬ (244 + rem).toUInt8.toNat < 244 := by omega
    have hc1 : 244 ≤ (244 + rem).toUInt8.toNat := by omega
    have hc2 : (244 + rem).toUInt8.toNat < 247 := by omega
    have hsub : (244 + rem).toUInt8.toNat - 244 = rem := by omega
    unfold decodeHint
    split
    · next he => exact absurd (List.cons.inj he).1 hne249
    · next he => exact absurd (List.cons.inj he).1 hne250
    · next b' q' _ _ he =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      simp only [hlt238, hlt242, hlt244, hc1, hc2, h62, h124, decide_true, decide_false, Bool.and_false,
        Bool.and_self, Bool.true_or, Bool.false_eq_true, ite_true, ite_false,
        hne126, hne254, hne255, hsub, hdec, Option.map_some]
    · next he => cases he
  · have h34 : rem = 3 ∨ rem = 4 := by omega
    rcases h34 with rfl | rfl
    · change decodeHint (254 :: payload) = some (true, 2, vals)
      simpa [decodeHint, h62, h124] using hdec
    · change decodeHint (255 :: payload) = some (true, 2, vals)
      simpa [decodeHint, h62, h124] using hdec
  · subst h3
    simpa [decodeHint, h62, h124] using hdec
  · omega

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
private theorem decodeHint_packHint1FinTag4 {rem : ℕ} {payload : ByteString}
    {vals : List ConsensusVal}
    (h124 : 124 ≤ payload.length) (hrem : rem < 4)
    (hdec : decodeComb16ValsM 4 rem payload = some vals) :
    decodeHint (packHint1FinTag rem :: payload) = some (true, 1, vals) := by
  have hnlt124 : ¬ payload.length < 124 := by omega
  unfold packHint1FinTag
  split_ifs with h1
  · have hto := toUInt8_toNat_of_lt (show 245 + rem < 256 by omega)
    have hne249 : (245 + rem).toUInt8 ≠ 249 := toUInt8_ne_const (by omega) (by simp; omega)
    have hne250 : (245 + rem).toUInt8 ≠ 250 := toUInt8_ne_const (by omega) (by simp; omega)
    have hne254 : ((245 + rem).toUInt8 == 254) = false :=
      beq_eq_false_iff_ne.2 (toUInt8_ne_const (by omega) (by simp; omega))
    have hne255 : ((245 + rem).toUInt8 == 255) = false :=
      beq_eq_false_iff_ne.2 (toUInt8_ne_const (by omega) (by simp; omega))
    have hlt238 : ¬ (245 + rem).toUInt8.toNat < 238 := by omega
    have hlt120 : ¬ (245 + rem).toUInt8.toNat < 120 := by omega
    have hlt127 : ¬ (245 + rem).toUInt8.toNat < 127 := by omega
    have hlt245 : ¬ (245 + rem).toUInt8.toNat < 245 := by omega
    have hc1 : 245 ≤ (245 + rem).toUInt8.toNat := by omega
    have hc2 : (245 + rem).toUInt8.toNat < 247 := by omega
    have hsub : (245 + rem).toUInt8.toNat - 245 = rem := by omega
    unfold decodeHint
    split
    · next he => exact absurd (List.cons.inj he).1 hne249
    · next he => exact absurd (List.cons.inj he).1 hne250
    · next b' q' _ _ he =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      simp only [hlt238, hlt120, hlt127, hlt245, hnlt124, h124, hc1, hc2, decide_true, decide_false,
        Bool.and_false, Bool.and_self, Bool.or_false, Bool.true_or, Bool.false_eq_true, ite_true, ite_false,
        hne254, hne255, hsub, hdec, Option.map_some]
    · next he => cases he
  · have h23 : rem = 2 ∨ rem = 3 := by omega
    rcases h23 with rfl | rfl
    · change decodeHint (254 :: payload) = some (true, 1, vals)
      simpa [decodeHint, h124, hnlt124] using hdec
    · change decodeHint (255 :: payload) = some (true, 1, vals)
      simpa [decodeHint, h124, hnlt124] using hdec

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
private theorem decodeHint_packHint1Tag14 {rem : ℕ} {payload : ByteString}
    {vals : List ConsensusVal}
    (h124 : 124 ≤ payload.length) (hrem : rem < 14)
    (hdec : decodeComb16ValsM 14 rem payload = some vals) :
    decodeHint (packHint1Tag rem :: payload) = some (false, 1, vals) := by
  have hnlt124 : ¬ payload.length < 124 := by omega
  unfold packHint1Tag
  split_ifs with h1
  · have hto := toUInt8_toNat_of_lt (show 238 + rem < 256 by omega)
    have hne249 : (238 + rem).toUInt8 ≠ 249 := toUInt8_ne_const (by omega) (by simp; omega)
    have hne250 : (238 + rem).toUInt8 ≠ 250 := toUInt8_ne_const (by omega) (by simp; omega)
    have hlt238 : ¬ (238 + rem).toUInt8.toNat < 238 := by omega
    have hlt120 : ¬ (238 + rem).toUInt8.toNat < 120 := by omega
    have hlt127 : ¬ (238 + rem).toUInt8.toNat < 127 := by omega
    have hc1 : 238 ≤ (238 + rem).toUInt8.toNat := by omega
    have hc2 : (238 + rem).toUInt8.toNat < 245 := by omega
    have hsub : (238 + rem).toUInt8.toNat - 238 = rem := by omega
    unfold decodeHint
    split
    · next he => exact absurd (List.cons.inj he).1 hne249
    · next he => exact absurd (List.cons.inj he).1 hne250
    · next b' q' _ _ he =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      simp only [hlt238, hlt120, hlt127, hnlt124, h124, hc1, hc2, decide_true, decide_false,
        Bool.and_false, Bool.and_self, Bool.true_or, Bool.false_eq_true, ite_true, ite_false,
        hsub, hdec, Option.map_some]
    · next he => cases he
  · have hto := toUInt8_toNat_of_lt (show 113 + rem < 256 by omega)
    have hne249 : (113 + rem).toUInt8 ≠ 249 := toUInt8_ne_const (by omega) (by simp; omega)
    have hne250 : (113 + rem).toUInt8 ≠ 250 := toUInt8_ne_const (by omega) (by simp; omega)
    have hn232 : ¬ 232 ≤ (113 + rem).toUInt8.toNat := by omega
    have hn238 : ¬ 238 ≤ (113 + rem).toUInt8.toNat := by omega
    have hlt120 : ¬ (113 + rem).toUInt8.toNat < 120 := by omega
    have hc120 : 120 ≤ (113 + rem).toUInt8.toNat := by omega
    have hc127 : (113 + rem).toUInt8.toNat < 127 := by omega
    have hsub : (113 + rem).toUInt8.toNat - 113 = rem := by omega
    unfold decodeHint
    split
    · next he => exact absurd (List.cons.inj he).1 hne249
    · next he => exact absurd (List.cons.inj he).1 hne250
    · next b' q' _ _ he =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      simp only [hn232, hn238, hlt120, hnlt124, h124, hc120, hc127, decide_true, decide_false,
        Bool.and_false, Bool.false_and, Bool.and_self, Bool.false_or, Bool.false_eq_true,
        ite_true, ite_false, hsub, hdec, Option.map_some]
    · next he => cases he

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeHint_encodeHint (isFinal : Bool) (idx : ℕ) (vals : List ConsensusVal) :
    decodeHint (encodeHint isFinal idx vals) = some (isFinal, idx, vals) := by
  have hfb : ∀ b : UInt8, b = (if isFinal then 250 else 249) →
      decodeHint (b :: encodeHintBody idx vals) = some (isFinal, idx, vals) := fun b hb => by
    subst hb
    cases isFinal <;>
      simp only [ite_true, ite_false, Bool.false_eq_true, decodeHint,
        decodeHintBody_encodeHintBody, Option.map_some]
  have hidx0 : ∀ (rem : ℕ) (payload : ByteString),
      rem < 6 → payload.isEmpty = false → decodeComb16ValsM 6 rem payload = some vals →
      decodeHint ((232 + rem).toUInt8 :: payload) = some (false, 0, vals) := by
    intro rem payload hrem hne_nil hdec
    have hto := toUInt8_toNat_of_lt (show 232 + rem < 256 by omega)
    have hne249 : (232 + rem).toUInt8 ≠ 249 := toUInt8_ne_const (by omega) (by simp; omega)
    have hne250 : (232 + rem).toUInt8 ≠ 250 := toUInt8_ne_const (by omega) (by simp; omega)
    have hc1 : 232 ≤ (232 + rem).toUInt8.toNat := by omega
    have hc2 : (232 + rem).toUInt8.toNat < 238 := by omega
    have hsub : (232 + rem).toUInt8.toNat - 232 = rem := by omega
    unfold decodeHint
    split
    · next he => exact absurd (List.cons.inj he).1 hne249
    · next he => exact absurd (List.cons.inj he).1 hne250
    · next b' q' _ _ he =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      simp only [hne_nil, Bool.not_false, hc1, hc2, decide_true, Bool.true_and, ite_true,
        hsub, hdec, Option.map_some]
    · next he => cases he
  unfold encodeHint
  cases vals with
  | nil =>
    dsimp only
    cases isFinal
    · exact hfb 249 rfl
    · exact hfb 250 rfl
  | cons v rest =>
    cases rest with
    | nil =>
      dsimp only
      by_cases h2 : (decide (idx = 2) && isFinal) = true
      · rw [ite_cond_eq_true _ _ (eq_true h2)]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        cases hc : encodeComb16ValsM 6 [v] with
        | none => exact hfb 250 rfl
        | some rp =>
          rcases rp with ⟨rem, payload⟩
          dsimp only
          obtain ⟨hrem, hlo, hhi, hdec⟩ := decodeComb16ValsM_encodeComb16ValsM hc
          simp only [List.length_singleton] at hlo hhi
          have h62 : 62 ≤ payload.length := by omega
          have h124 : payload.length < 124 := by omega
          simp only [hrem, h62, h124, decide_true, Bool.and_self, ite_true]
          exact decodeHint_packHint2Tag6 h62 h124 hrem hdec
      · rw [ite_cond_eq_false _ _ (eq_false h2)]
        by_cases h0 : (decide (idx = 0) && !isFinal) = true
        · rw [ite_cond_eq_true _ _ (eq_true h0)]
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h0
          obtain ⟨rfl, rfl⟩ := h0
          cases hc : encodeComb16ValsM 6 [v] with
          | none => exact hfb 249 rfl
          | some rp =>
            rcases rp with ⟨rem, payload⟩
            dsimp only
            obtain ⟨hrem, hlo, hhi, hdec⟩ := decodeComb16ValsM_encodeComb16ValsM hc
            simp only [List.length_singleton] at hlo hhi
            have h62 : 62 ≤ payload.length := by omega
            have h124 : payload.length < 124 := by omega
            have hne_nil : payload.isEmpty = false :=
              List.isEmpty_eq_false_iff.2 (fun he => by rw [he] at h62; simp at h62)
            simp only [hrem, h62, h124, decide_true, Bool.and_self, ite_true]
            exact hidx0 rem payload hrem hne_nil hdec
        · rw [ite_cond_eq_false _ _ (eq_false h0)]
          by_cases h1 : idx = 1
          · subst h1
            rw [if_pos rfl]
            cases isFinal with
            | false =>
              simp only [Bool.false_eq_true, ite_false]
              cases hc : encodeComb16ValsM 4 [v] with
              | none => exact hfb 249 rfl
              | some rp =>
                rcases rp with ⟨rem, payload⟩
                dsimp only
                obtain ⟨hrem, hlo, hhi, hdec⟩ := decodeComb16ValsM_encodeComb16ValsM hc
                simp only [List.length_singleton] at hlo hhi
                have h62 : 62 ≤ payload.length := by omega
                have h124 : payload.length < 124 := by omega
                simp only [hrem, h62, h124, decide_true, Bool.and_self, ite_true]
                have hto := toUInt8_toNat_of_lt (show 238 + rem < 256 by omega)
                have hne249 : (238 + rem).toUInt8 ≠ 249 := toUInt8_ne_const (by omega) (by simp; omega)
                have hne250 : (238 + rem).toUInt8 ≠ 250 := toUInt8_ne_const (by omega) (by simp; omega)
                have hlt238 : ¬ (238 + rem).toUInt8.toNat < 238 := by omega
                have hc1 : 238 ≤ (238 + rem).toUInt8.toNat := by omega
                have hc2 : (238 + rem).toUInt8.toNat < 242 := by omega
                have hsub : (238 + rem).toUInt8.toNat - 238 = rem := by omega
                unfold decodeHint
                split
                · next he => exact absurd (List.cons.inj he).1 hne249
                · next he => exact absurd (List.cons.inj he).1 hne250
                · next b' q' _ _ he =>
                  obtain ⟨rfl, rfl⟩ := List.cons.inj he
                  simp only [hlt238, hc1, hc2, h62, h124, decide_true, decide_false,
                    Bool.and_false, Bool.and_self, Bool.false_eq_true, ite_true, ite_false,
                    hsub, hdec, Option.map_some]
                · next he => cases he
            | true =>
              simp only [ite_true]
              cases hc : encodeComb16ValsM 2 [v] with
              | none => exact hfb 250 rfl
              | some rp =>
                rcases rp with ⟨rem, payload⟩
                dsimp only
                obtain ⟨hrem, hlo, hhi, hdec⟩ := decodeComb16ValsM_encodeComb16ValsM hc
                simp only [List.length_singleton] at hlo hhi
                have h62 : 62 ≤ payload.length := by omega
                have h124 : payload.length < 124 := by omega
                simp only [hrem, h62, h124, decide_true, Bool.and_self, ite_true]
                have hto := toUInt8_toNat_of_lt (show 242 + rem < 256 by omega)
                have hne249 : (242 + rem).toUInt8 ≠ 249 := toUInt8_ne_const (by omega) (by simp; omega)
                have hne250 : (242 + rem).toUInt8 ≠ 250 := toUInt8_ne_const (by omega) (by simp; omega)
                have hlt238 : ¬ (242 + rem).toUInt8.toNat < 238 := by omega
                have hlt242 : ¬ (242 + rem).toUInt8.toNat < 242 := by omega
                have hc1 : 242 ≤ (242 + rem).toUInt8.toNat := by omega
                have hc2 : (242 + rem).toUInt8.toNat < 244 := by omega
                have hsub : (242 + rem).toUInt8.toNat - 242 = rem := by omega
                unfold decodeHint
                split
                · next he => exact absurd (List.cons.inj he).1 hne249
                · next he => exact absurd (List.cons.inj he).1 hne250
                · next b' q' _ _ he =>
                  obtain ⟨rfl, rfl⟩ := List.cons.inj he
                  simp only [hlt238, hlt242, hc1, hc2, h62, h124, decide_true, decide_false,
                    Bool.and_false, Bool.and_self, Bool.false_eq_true, ite_true, ite_false,
                    hsub, hdec, Option.map_some]
                · next he => cases he
          · rw [if_neg h1]
            cases isFinal <;> [exact hfb 249 rfl; exact hfb 250 rfl]
    | cons w rest2 =>
      dsimp only
      by_cases h2 : (decide (idx = 2) && isFinal) = true
      · rw [ite_cond_eq_true _ _ (eq_true h2)]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        cases hc : encodeComb16ValsM 36 (v :: w :: rest2) with
        | none => exact hfb 250 rfl
        | some rp =>
          rcases rp with ⟨rem, payload⟩
          dsimp only
          obtain ⟨hrem, hlo, -, hdec⟩ := decodeComb16ValsM_encodeComb16ValsM hc
          simp only [List.length_cons] at hlo
          have h124 : 124 ≤ payload.length := by omega
          have hnlt124 : ¬ payload.length < 124 := by omega
          simp only [hrem, h124, decide_true, Bool.and_self, ite_true]
          have hto := toUInt8_toNat_of_lt (show 84 + rem < 256 by omega)
          have hne249 : (84 + rem).toUInt8 ≠ 249 := toUInt8_ne_const (by omega) (by simp; omega)
          have hne250 : (84 + rem).toUInt8 ≠ 250 := toUInt8_ne_const (by omega) (by simp; omega)
          have hn232 : ¬ 232 ≤ (84 + rem).toUInt8.toNat := by omega
          have hc84 : 84 ≤ (84 + rem).toUInt8.toNat := by omega
          have hc120 : (84 + rem).toUInt8.toNat < 120 := by omega
          have hsub : (84 + rem).toUInt8.toNat - 84 = rem := by omega
          unfold decodeHint
          split
          · next he => exact absurd (List.cons.inj he).1 hne249
          · next he => exact absurd (List.cons.inj he).1 hne250
          · next b' q' _ _ he =>
            obtain ⟨rfl, rfl⟩ := List.cons.inj he
            simp only [hn232, hnlt124, h124, hc84, hc120, decide_true, decide_false,
              Bool.and_false, Bool.false_and, Bool.and_self, Bool.false_eq_true,
              ite_true, ite_false, hsub, hdec, Option.map_some]
          · next he => cases he
      · rw [ite_cond_eq_false _ _ (eq_false h2)]
        by_cases h0 : (decide (idx = 0) && !isFinal) = true
        · rw [ite_cond_eq_true _ _ (eq_true h0)]
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h0
          obtain ⟨rfl, rfl⟩ := h0
          cases hc : encodeComb16ValsM 6 (v :: w :: rest2) with
          | none => exact hfb 249 rfl
          | some rp =>
            rcases rp with ⟨rem, payload⟩
            dsimp only
            obtain ⟨hrem, hlo, -, hdec⟩ := decodeComb16ValsM_encodeComb16ValsM hc
            simp only [List.length_cons] at hlo
            have h124 : 124 ≤ payload.length := by omega
            have hne_nil : payload.isEmpty = false :=
              List.isEmpty_eq_false_iff.2 (fun he => by rw [he] at h124; simp at h124)
            simp only [hrem, h124, decide_true, Bool.and_self, ite_true]
            exact hidx0 rem payload hrem hne_nil hdec
        · rw [ite_cond_eq_false _ _ (eq_false h0)]
          by_cases h1 : idx = 1
          · subst h1
            rw [if_pos rfl]
            cases isFinal with
            | false =>
              simp only [Bool.false_eq_true, ite_false]
              cases hc : encodeComb16ValsM 14 (v :: w :: rest2) with
              | none => exact hfb 249 rfl
              | some rp =>
                rcases rp with ⟨rem, payload⟩
                dsimp only
                obtain ⟨hrem, hlo, -, hdec⟩ := decodeComb16ValsM_encodeComb16ValsM hc
                simp only [List.length_cons] at hlo
                have h124 : 124 ≤ payload.length := by omega
                simp only [hrem, h124, decide_true, Bool.and_self, ite_true]
                exact decodeHint_packHint1Tag14 h124 hrem hdec
            | true =>
              simp only [ite_true]
              cases hc : encodeComb16ValsM 4 (v :: w :: rest2) with
              | none => exact hfb 250 rfl
              | some rp =>
                rcases rp with ⟨rem, payload⟩
                dsimp only
                obtain ⟨hrem, hlo, -, hdec⟩ := decodeComb16ValsM_encodeComb16ValsM hc
                simp only [List.length_cons] at hlo
                have h124 : 124 ≤ payload.length := by omega
                simp only [hrem, h124, decide_true, Bool.and_self, ite_true]
                exact decodeHint_packHint1FinTag4 h124 hrem hdec
          · rw [if_neg h1]
            cases isFinal <;> [exact hfb 249 rfl; exact hfb 250 rfl]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeHintRow_encodeHintRow (n src : ℕ) (S : List ℕ) (c : ℕ)
    (isFinal : Bool) (body : RowBody) (hmk : nodesOfMask (maskOfNodes S) = S) :
    ∃ oc, (oc = none → isFinal = true) ∧ (oc = some c ∨ oc = none) ∧
      decodeHintRow n src (encodeHintRow src S c isFinal body) =
        if S.length ≤ n then some (S, oc, body) else none := by
  rcases encodeHintRow_cases src S c isFinal body with
      ⟨idx, hp, hlt, rfl, rfl, h⟩ | ⟨idx, ps, hp, hlt, rfl, rfl, hpslen, hpw, h⟩ |
      ⟨idx, hp, hlt, hc, rfl, h⟩ | ⟨idx, v, hp, hlt, hc, rfl, hlen, h⟩ |
      ⟨idx, late, payload, hp, hlt, hc, rfl, hcb, hplen, h⟩ |
      ⟨idx, rem, v, payload, hp, hlt, rfl, rfl, hcb, hrem, hplen, h⟩ |
      ⟨k, rem, v, payload, hpf, hm1, hrem, hcode, rfl, rfl, hcb, hlo, hhi, h⟩ |
      ⟨k, rem, late, payload, hpf, hm2, hrem, hcode, rfl, rfl, hcb, hplen, h⟩ |
      ⟨idx, ps, hp, hlt, hc, rfl, ⟨hpw, h62⟩, h⟩ | ⟨late, rfl, h⟩ | ⟨ps, rfl, h⟩ <;> rw [h]
  · obtain ⟨-, heq, hSlen⟩ := packQuorum5_spec hp
    have hto := toUInt8_toNat_of_lt (show 83 + idx < 256 by omega)
    have h1 : 83 ≤ (83 + idx).toUInt8.toNat := by omega
    have h2 : (83 + idx).toUInt8.toNat < 104 := by omega
    have hsub : (83 + idx).toUInt8.toNat - 83 = idx := by omega
    refine ⟨none, fun _ => rfl, .inr rfl, ?_⟩
    by_cases hn : 5 ≤ n <;>
      simp only [decodeHintRow, h1, h2, hsub, heq, hSlen, hn,
        decide_true, decide_false, Bool.true_and, Bool.and_true, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, ite_true, ite_false]
  · obtain ⟨-, heq, hSlen⟩ := packQuorum5_spec hp
    have hto := toUInt8_toNat_of_lt (show 104 + idx < 256 by omega)
    have hne : (104 + idx).toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
    have hfl := flatMap_id_fixed_length hpw
    have hpos : 0 < prefWidth := by decide
    have hmod : (ps.flatMap id).length % prefWidth = 0 := by rw [hfl]; exact Nat.mul_mod_right _ _
    have hdiv : (ps.flatMap id).length / prefWidth = ps.length := by rw [hfl]; exact Nat.mul_div_right _ hpos
    have hle60 : (ps.flatMap id).length ≤ 60 := by rw [hfl]; unfold prefWidth; omega
    refine ⟨none, fun _ => rfl, .inr rfl, ?_⟩
    cases hps : ps.flatMap id with
    | nil =>
      have hps0 : ps = [] := by
        have h0 : prefWidth * ps.length = 0 := by rw [← hfl, hps]; rfl
        have : ps.length = 0 := by unfold prefWidth at h0; omega
        exact List.eq_nil_of_length_eq_zero this
      subst hps0
      have h2 : 104 ≤ (104 + idx).toUInt8.toNat := by omega
      have h3 : (104 + idx).toUInt8.toNat < 125 := by omega
      have hsub : (104 + idx).toUInt8.toNat - 104 = idx := by omega
      by_cases hn : 5 ≤ n <;>
        simp only [decodeHintRow, h2, h3, hsub, heq, hSlen, hn,
          show ¬ (104 + idx).toUInt8.toNat < 104 by omega, decide_false, decide_true,
          Bool.and_false, Bool.false_and, Bool.true_and, Bool.and_true, Bool.false_eq_true,
          ite_false, ite_true]
    | cons p0 prest =>
      have hprest_ne : prest ≠ [] := by
        intro hnil
        have h1len : (ps.flatMap id).length = 1 := by rw [hps, hnil]; rfl
        rw [hfl] at h1len; unfold prefWidth at h1len; omega
      have hn62 : ¬ 62 ≤ (ps.flatMap id).length := by omega
      have hne64 : ((ps.flatMap id).length == 64) = false := beq_false_of_ne (by omega)
      have hn124 : ¬ 124 ≤ (ps.flatMap id).length := by omega
      unfold decodeHintRow
      split
      · next _ heq' => exact absurd (List.cons.inj heq').1 hne
      · next _ heq' => exact absurd (List.cons.inj heq').1 hne
      · next _ heq' => cases heq'
      · next _ _ heq' => exact absurd (List.cons.inj (List.cons.inj heq').2).2 hprest_ne
      · next b0 b1 e _ _ _ _ heq' =>
        obtain ⟨rfl, h1⟩ := List.cons.inj heq'
        obtain ⟨rfl, rfl⟩ := List.cons.inj h1
        have h1' : ¬ (104 + idx).toUInt8.toNat < 21 := by omega
        have h2' : ¬ (104 + idx).toUInt8.toNat < 42 := by omega
        have h4' : 104 ≤ (104 + idx).toUInt8.toNat := by omega
        have h5' : (104 + idx).toUInt8.toNat < 125 := by omega
        have hsub : (104 + idx).toUInt8.toNat - 104 = idx := by omega
        dsimp only
        rw [← hps, hmod, hdiv, splitFixed_flatMap_id hpw]
        by_cases hn : 5 ≤ n <;>
          simp only [h1', h2', hn62, hne64, hn124, h4', h5', hle60, hsub, heq, hSlen, hn,
            decide_false, decide_true, Bool.false_and, Bool.and_false, Bool.true_and,
            Bool.and_true, Bool.false_eq_true, ite_true, ite_false]
      · next _ _ _ _ h5 => exact absurd rfl (h5 _ _ _)
  · obtain ⟨-, heq, hSlen⟩ := packQuorum5_spec hp
    have hto := toUInt8_toNat_of_lt (show idx < 256 by omega)
    have htc := toUInt8_toNat_of_lt hc
    have hne : idx.toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
    refine ⟨some c, (fun h0 => by cases h0), .inl rfl, ?_⟩
    unfold decodeHintRow
    split
    · next _ heq' => exact absurd (List.cons.inj heq').1 hne
    · next _ heq' => exact absurd (List.cons.inj heq').1 hne
    · next _ heq' => cases heq'
    · next b0 b1 heq' =>
      obtain ⟨rfl, h1⟩ := List.cons.inj heq'
      obtain ⟨rfl, -⟩ := List.cons.inj h1
      by_cases hn : 5 ≤ n <;>
        simp only [hto, hlt, htc, heq, hSlen, hn, decide_true, decide_false, Bool.true_and,
          Bool.and_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, ite_true, ite_false]
    · next _ _ _ _ _ _ hne_nil heq' =>
      exact False.elim (hne_nil (List.cons.inj (List.cons.inj heq').2).2.symm)
    · next _ _ _ h4 _ => exact absurd rfl (h4 _ _)
  · obtain ⟨-, heq, hSlen⟩ := packQuorum5_spec hp
    have hto := toUInt8_toNat_of_lt (show idx < 256 by omega)
    have htc := toUInt8_toNat_of_lt hc
    have hne : idx.toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
    have hne_nil : ConsensusValSerial.encode v ≠ [] := fun he => by rw [he] at hlen; simp at hlen
    refine ⟨some c, (fun h0 => by cases h0), .inl rfl, ?_⟩
    unfold decodeHintRow
    split
    · next _ heq' => exact absurd (List.cons.inj heq').1 hne
    · next _ heq' => exact absurd (List.cons.inj heq').1 hne
    · next _ heq' => cases heq'
    · next _ _ heq' => exact absurd (List.cons.inj (List.cons.inj heq').2).2 hne_nil
    · next b0 b1 e _ _ _ _ heq' =>
      obtain ⟨rfl, h1⟩ := List.cons.inj heq'
      obtain ⟨rfl, rfl⟩ := List.cons.inj h1
      dsimp only
      have hlen65 : (c.toUInt8 :: ConsensusValSerial.encode v).length = 65 := by simp [hlen]
      have hn63 : ¬ (c.toUInt8 :: ConsensusValSerial.encode v).length ≤ 63 := by omega
      have hne64 : ((c.toUInt8 :: ConsensusValSerial.encode v).length == 64) = false :=
        beq_false_of_ne (by omega)
      have hn124 : ¬ 124 ≤ (c.toUInt8 :: ConsensusValSerial.encode v).length := by omega
      have hn60 : ¬ (c.toUInt8 :: ConsensusValSerial.encode v).length ≤ 60 := by omega
      by_cases hn : 5 ≤ n <;>
        simp only [hto, hlt, htc, heq, hSlen, hlen, hn63, hne64, hn124, hn60, hn, beq_self_eq_true,
          decide_true, decide_false, Bool.and_self, Bool.true_and, Bool.and_true, Bool.and_false,
          Bool.false_and, Bool.false_eq_true, ite_true, ite_false, ConsensusValSerial.decode_encode,
          Option.map_some]
    · next _ _ _ _ h5 => exact absurd rfl (h5 _ _ _)
  · obtain ⟨-, heq, hSlen⟩ := packQuorum5_spec hp
    have hto := toUInt8_toNat_of_lt (show idx < 256 by omega)
    have htc := toUInt8_toNat_of_lt hc
    have hne : idx.toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
    have hne_nil : payload ≠ [] := fun he => by rw [he] at hplen; simp at hplen
    have hne64 : (payload.length == 64) = false := beq_false_of_ne (by omega)
    have hdec := decodeComb16Vals_encodeComb16Vals hcb
    refine ⟨some c, (fun h0 => by cases h0), .inl rfl, ?_⟩
    unfold decodeHintRow
    split
    · next _ heq' => exact absurd (List.cons.inj heq').1 hne
    · next _ heq' => exact absurd (List.cons.inj heq').1 hne
    · next _ heq' => cases heq'
    · next _ _ heq' => exact absurd (List.cons.inj (List.cons.inj heq').2).2 hne_nil
    · next b0 b1 e _ _ _ _ heq' =>
      obtain ⟨rfl, h1⟩ := List.cons.inj heq'
      obtain ⟨rfl, rfl⟩ := List.cons.inj h1
      dsimp only
      have hnl21 : ¬ 21 ≤ idx.toUInt8.toNat := by omega
      have hnl42 : ¬ 42 ≤ idx.toUInt8.toNat := by omega
      have hn63 : ¬ (c.toUInt8 :: payload).length ≤ 63 := by simp only [List.length_cons]; omega
      have hne64' : ((c.toUInt8 :: payload).length == 64) = false :=
        beq_false_of_ne (by simp only [List.length_cons]; omega)
      have hn60 : ¬ (c.toUInt8 :: payload).length ≤ 60 := by simp only [List.length_cons]; omega
      by_cases hn : 5 ≤ n <;>
        simp only [hto, hlt, htc, heq, hSlen, hne64, hplen, hnl21, hnl42, hn63, hne64', hn60,
          hn, hdec, decide_true, decide_false, Bool.true_and, Bool.and_true, Bool.and_false,
          Bool.false_and, Bool.false_eq_true, ite_true, ite_false, Option.map_some]
    · next _ _ _ _ h5 => exact absurd rfl (h5 _ _ _)
  · obtain ⟨-, heq, hSlen⟩ := packQuorum5_spec hp
    have hto := toUInt8_toNat_of_lt (show 42 + idx * 3 + rem < 256 by omega)
    have hne : (42 + idx * 3 + rem).toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
    have hdec := (decodeComb16Vals3_encodeComb16Vals3 hcb).2
    refine ⟨none, fun _ => rfl, .inr rfl, ?_⟩
    cases hpl : payload with
    | nil => rw [hpl] at hplen; simp at hplen
    | cons p0 prest =>
      rw [hpl] at hplen hdec
      have hprest_ne : prest ≠ [] := by
        intro he; rw [he] at hplen; simp at hplen
      unfold decodeHintRow
      split
      · next _ heq' => exact absurd (List.cons.inj heq').1 hne
      · next _ heq' => exact absurd (List.cons.inj heq').1 hne
      · next _ heq' => cases heq'
      · next _ _ heq' => exact absurd (List.cons.inj (List.cons.inj heq').2).2 hprest_ne
      · next b0 b1 e _ _ _ _ heq' =>
        obtain ⟨rfl, h1⟩ := List.cons.inj heq'
        obtain ⟨rfl, rfl⟩ := List.cons.inj h1
        dsimp only
        have h1' : ¬ (42 + idx * 3 + rem).toUInt8.toNat < 21 := by omega
        have h2' : ¬ (42 + idx * 3 + rem).toUInt8.toNat < 42 := by omega
        have h3' : 42 ≤ (42 + idx * 3 + rem).toUInt8.toNat := by omega
        have h4' : (42 + idx * 3 + rem).toUInt8.toNat < 105 := by omega
        have hn63 : ¬ (p0 :: prest).length ≤ 63 := by omega
        have heq64 : ((p0 :: prest).length == 64) = true := beq_iff_eq.2 hplen
        have hn124 : ¬ 124 ≤ (p0 :: prest).length := by omega
        have hn60 : ¬ (p0 :: prest).length ≤ 60 := by omega
        have hmod : ((42 + idx * 3 + rem).toUInt8.toNat - 42) % 3 = rem := by omega
        have hdiv : ((42 + idx * 3 + rem).toUInt8.toNat - 42) / 3 = idx := by omega
        by_cases hn : 5 ≤ n <;>
          simp only [h1', h2', h3', h4', hn63, heq64, hn124, hn60, hmod, hdiv, heq, hSlen, hn, hdec,
            decide_true, decide_false, Bool.true_and, Bool.and_true, Bool.and_false, Bool.false_and,
            Bool.false_eq_true, ite_true, ite_false, Option.map_some]
      · next _ _ _ _ h5 => exact absurd rfl (h5 _ _ _)
  · obtain ⟨huS, hSlen⟩ := packQuorumFull7_spec hpf
    obtain ⟨hutag, hbd⟩ := packHintRow1Tag_spec hcode
    have hdec := (decodeComb16ValsM_encodeComb16ValsM hcb).2.2.2
    have hlt232 : (packHintRow1Tag (k * hintRow1Mod src + rem)).toNat < 232 := by
      rcases hbd with hb | hb <;> omega
    have hge127 : 127 ≤ (packHintRow1Tag (k * hintRow1Mod src + rem)).toNat := by
      rcases hbd with hb | hb <;> omega
    have hne : packHintRow1Tag (k * hintRow1Mod src + rem) ≠ 253 := fun he => by
      rw [he] at hlt232; simp at hlt232
    have hdiv : (k * hintRow1Mod src + rem) / hintRow1Mod src = k := by
      rw [Nat.mul_comm, Nat.mul_add_div hm1, Nat.div_eq_of_lt hrem, Nat.add_zero]
    have hmod : (k * hintRow1Mod src + rem) % hintRow1Mod src = rem := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
    refine ⟨none, fun _ => rfl, .inr rfl, ?_⟩
    cases hpl : payload with
    | nil => rw [hpl] at hlo; simp at hlo
    | cons p0 prest =>
      rw [hpl] at hlo hhi hdec
      have hprest_ne : prest ≠ [] := by
        intro he; rw [he] at hlo; simp at hlo
      unfold decodeHintRow
      split
      · next _ heq' => exact absurd (List.cons.inj heq').1 hne
      · next _ heq' => exact absurd (List.cons.inj heq').1 hne
      · next _ heq' => cases heq'
      · next _ _ heq' => exact absurd (List.cons.inj (List.cons.inj heq').2).2 hprest_ne
      · next b0 b1 e _ _ _ _ heq' =>
        obtain ⟨rfl, h1⟩ := List.cons.inj heq'
        obtain ⟨rfl, rfl⟩ := List.cons.inj h1
        dsimp only
        have h1' : ¬ (packHintRow1Tag (k * hintRow1Mod src + rem)).toNat < 21 := by omega
        have h2' : ¬ (packHintRow1Tag (k * hintRow1Mod src + rem)).toNat < 42 := by omega
        have hne64 : ((p0 :: prest).length == 64) = false := beq_false_of_ne (by omega)
        have hn124 : ¬ 124 ≤ (p0 :: prest).length := by omega
        have hn125 : ¬ (packHintRow1Tag (k * hintRow1Mod src + rem)).toNat < 125 := by omega
        rw [hutag]; dsimp only
        rw [hdiv, hmod, huS, hdec]; dsimp only
        by_cases hn : 5 ≤ n <;>
          simp only [h1', h2', hlo, hhi, hm1, hn, hSlen,
            hne64, hn124, hn125, decide_true, decide_false, Bool.true_and, Bool.and_true,
            Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_true, ite_false]
      · next _ _ _ _ h5 => exact absurd rfl (h5 _ _ _)
  · obtain ⟨huS, hSlen⟩ := packQuorumFull7_spec hpf
    obtain ⟨hutag, hbd⟩ := packHintRow2Tag_spec hcode
    have hdec := (decodeComb16ValsM_encodeComb16ValsM hcb).2.2.2
    have hlt232 : (packHintRow2Tag (k * hintRow2Mod src + rem)).toNat < 232 := by
      rcases hbd with hb | hb <;> omega
    have hge42 : 42 ≤ (packHintRow2Tag (k * hintRow2Mod src + rem)).toNat := by
      rcases hbd with hb | hb <;> omega
    have hne : packHintRow2Tag (k * hintRow2Mod src + rem) ≠ 253 := fun he => by
      rw [he] at hlt232; simp at hlt232
    have hdiv : (k * hintRow2Mod src + rem) / hintRow2Mod src = k := by
      rw [Nat.mul_comm, Nat.mul_add_div hm2, Nat.div_eq_of_lt hrem, Nat.add_zero]
    have hmod : (k * hintRow2Mod src + rem) % hintRow2Mod src = rem := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
    refine ⟨none, fun _ => rfl, .inr rfl, ?_⟩
    cases hpl : payload with
    | nil => rw [hpl] at hplen; simp at hplen
    | cons p0 prest =>
      rw [hpl] at hplen hdec
      have hprest_ne : prest ≠ [] := by
        intro he; rw [he] at hplen; simp at hplen
      unfold decodeHintRow
      split
      · next _ heq' => exact absurd (List.cons.inj heq').1 hne
      · next _ heq' => exact absurd (List.cons.inj heq').1 hne
      · next _ heq' => cases heq'
      · next _ _ heq' => exact absurd (List.cons.inj (List.cons.inj heq').2).2 hprest_ne
      · next b0 b1 e _ _ _ _ heq' =>
        obtain ⟨rfl, h1⟩ := List.cons.inj heq'
        obtain ⟨rfl, rfl⟩ := List.cons.inj h1
        dsimp only
        have h1' : ¬ (packHintRow2Tag (k * hintRow2Mod src + rem)).toNat < 21 := by omega
        have h2' : ¬ (packHintRow2Tag (k * hintRow2Mod src + rem)).toNat < 42 := by omega
        have hn63 : ¬ (p0 :: prest).length ≤ 63 := by omega
        have hne64 : ((p0 :: prest).length == 64) = false := beq_false_of_ne (by omega)
        have hn60 : ¬ (p0 :: prest).length ≤ 60 := by omega
        rw [hutag]; dsimp only
        rw [hdiv, hmod, huS, hdec]; dsimp only
        by_cases hn : 5 ≤ n <;>
          simp only [h1', h2', hn63, hne64, hplen, hm2, hn, hSlen,
            hn60, decide_true, decide_false, Bool.true_and, Bool.and_true,
            Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_true, ite_false]
      · next _ _ _ _ h5 => exact absurd rfl (h5 _ _ _)
  · obtain ⟨-, heq, hSlen⟩ := packQuorum5_spec hp
    have hto := toUInt8_toNat_of_lt (show 21 + idx < 256 by omega)
    have htc := toUInt8_toNat_of_lt hc
    have hne : (21 + idx).toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
    have hfl := flatMap_id_fixed_length hpw
    have hpos : 0 < prefWidth := by decide
    have hmod : (ps.flatMap id).length % prefWidth = 0 := by rw [hfl]; exact Nat.mul_mod_right _ _
    have hdiv : (ps.flatMap id).length / prefWidth = ps.length := by rw [hfl]; exact Nat.mul_div_right _ hpos
    refine ⟨some c, (fun h0 => by cases h0), .inl rfl, ?_⟩
    cases hps : ps.flatMap id with
    | nil =>
      have hps0 : ps = [] := by
        have h0 : prefWidth * ps.length = 0 := by rw [← hfl, hps]; rfl
        have : ps.length = 0 := by unfold prefWidth at h0; omega
        exact List.eq_nil_of_length_eq_zero this
      subst hps0
      unfold decodeHintRow
      split
      · next _ heq' => exact absurd (List.cons.inj heq').1 hne
      · next _ heq' => exact absurd (List.cons.inj heq').1 hne
      · next _ heq' => cases heq'
      · next b0 b1 heq' =>
        obtain ⟨rfl, h1⟩ := List.cons.inj heq'
        obtain ⟨rfl, -⟩ := List.cons.inj h1
        have h1' : ¬ (21 + idx).toUInt8.toNat < 21 := by omega
        have h2' : 21 ≤ (21 + idx).toUInt8.toNat := by omega
        have h3' : (21 + idx).toUInt8.toNat < 42 := by omega
        have hsub : (21 + idx).toUInt8.toNat - 21 = idx := by omega
        by_cases hn : 5 ≤ n <;>
          simp only [h1', h2', h3', hsub, htc, heq, hSlen, hn, decide_false, decide_true,
            Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_eq_true,
            ite_true, ite_false]
      · next _ _ _ _ _ _ hne_nil heq' =>
        exact False.elim (hne_nil (List.cons.inj (List.cons.inj heq').2).2.symm)
      · next _ _ _ h4 _ => exact absurd rfl (h4 _ _)
    | cons x xs =>
      unfold decodeHintRow
      split
      · next _ heq' => exact absurd (List.cons.inj heq').1 hne
      · next _ heq' => exact absurd (List.cons.inj heq').1 hne
      · next _ heq' => cases heq'
      · next _ _ heq' => cases heq'
      · next b0 b1 e _ _ _ _ heq' =>
        obtain ⟨rfl, h1⟩ := List.cons.inj heq'
        obtain ⟨rfl, rfl⟩ := List.cons.inj h1
        dsimp only
        have h1' : ¬ (21 + idx).toUInt8.toNat < 21 := by omega
        have h2' : 21 ≤ (21 + idx).toUInt8.toNat := by omega
        have h3' : (21 + idx).toUInt8.toNat < 42 := by omega
        have h4' : ¬ 42 ≤ (21 + idx).toUInt8.toNat := by omega
        have h5' : ¬ 104 ≤ (21 + idx).toUInt8.toNat := by omega
        have hu1 : unpackHintRow1Tag (21 + idx).toUInt8 = none := by
          unfold unpackHintRow1Tag
          simp only [show ¬ 127 ≤ (21 + idx).toUInt8.toNat by omega,
            show ¬ 211 ≤ (21 + idx).toUInt8.toNat by omega, decide_false, Bool.false_and,
            Bool.false_eq_true, ite_false]
        have hu2 : unpackHintRow2Tag (21 + idx).toUInt8 = none := by
          unfold unpackHintRow2Tag
          simp only [h4', show ¬ 190 ≤ (21 + idx).toUInt8.toNat by omega, decide_false,
            Bool.false_and, Bool.false_eq_true, ite_false]
        have hsub : (21 + idx).toUInt8.toNat - 21 = idx := by omega
        rw [← hps, hmod, hdiv, splitFixed_flatMap_id hpw, show decide ((ps.flatMap id).length ≠ 62) = true from decide_eq_true h62]
        by_cases hn : 5 ≤ n
        · simp only [h1', h2', h3', hsub, htc, heq, hSlen, hn, decide_false, decide_true,
            Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_eq_true,
            ite_true, ite_false]
        · simp only [h1', h2', h3', h4', h5', hu1, hu2, hSlen, hn, decide_false, decide_true,
            Bool.false_and, Bool.and_false, Bool.false_eq_true, ite_false]
      · next _ _ _ _ h5 => exact absurd rfl (h5 _ _ _)
  · refine ⟨some c, (fun h0 => by cases h0), .inl rfl, ?_⟩
    have h1 : late.length ≤ (Serialize.encodeNat (maskOfNodes S) ++
        (Serialize.encodeNat c ++ encodeRowValues late)).length := by
      have := rowValues_length_le late
      simp only [List.length_append]
      omega
    simp only [decodeHintRow, Serialize.decodeNat_encodeNat, Option.bind_some, hmk,
      Bool.false_eq_true, ite_false]
    split_ifs with hlen
    · simp only [Serialize.decodeNat_encodeNat, Option.bind_some, rowValues_decode_encode late h1,
        Option.map_some]
    · rfl
  · refine ⟨some c, (fun h0 => by cases h0), .inl rfl, ?_⟩
    simp only [decodeHintRow, Serialize.decodeNat_encodeNat, Option.bind_some, hmk,
      Bool.false_eq_true, ite_false]
    split_ifs with hlen
    · simp only [Serialize.decodeNat_encodeNat, Option.bind_some, decodePrefixes_encodePrefixes,
        Option.map_some]
    · rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeRow_length {n : ℕ} {p : ByteString} {b : Row} (h : decodeRow n p = some b) :
    b.1.length ≤ n := by
  unfold decodeRow at h
  cases p with
  | nil => cases h
  | cons tag r =>
    simp only at h
    split_ifs at h with h1 h2
    · split at h
      · obtain ⟨m, -, h⟩ := Option.bind_eq_some_iff.1 h
        split_ifs at h with hm
        obtain ⟨ps, -, rfl⟩ := Option.map_eq_some_iff.1 h
        exact hm
      · obtain ⟨m, -, h⟩ := Option.bind_eq_some_iff.1 h
        split_ifs at h with hm
        cases h
        rw [Bool.and_eq_true, decide_eq_true_eq] at hm
        exact hm.2
      · obtain ⟨m, -, h⟩ := Option.bind_eq_some_iff.1 h
        split_ifs at h with hm
        obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 h
        exact hm
      · obtain ⟨m, -, h⟩ := Option.bind_eq_some_iff.1 h
        split_ifs at h with hm
        obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 h
        exact (decodeNats_length hl).le.trans hm
      · obtain ⟨m, -, h⟩ := Option.bind_eq_some_iff.1 h
        split_ifs at h with hm
        obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨ps, -, rfl⟩ := Option.map_eq_some_iff.1 h
        exact (decodeNats_length hl).le.trans hm
      · cases h
    · obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      rw [unpackQuorum5_len (by omega)]
      exact h2.2

omit [ConsensusCommittee] in
theorem _root_.Das.Group.mem_casters {G : Group} {p : Row → Bool} {n : ℕ} :
    n ∈ G.casters p ↔ n ∈ participants ∧ ∃ b, (n, b) ∈ G.rowMsgs ∧ p b = true := by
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

omit [ConsensusCommittee] in
theorem _root_.Das.Group.mem_acks {G : Group} {p : List ℕ → Bool} {n : ℕ} :
    n ∈ G.acks p ↔ n ∈ participants ∧ ∃ S, (n, S) ∈ G.ackMsgs ∧ p S = true := by
  simp only [Group.acks, List.mem_filter, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨⟨a, o⟩, h1, rfl, h2⟩
    exact ⟨o, h1, h2⟩
  · rintro ⟨o, h1, h2⟩
    exact ⟨_, h1, rfl, h2⟩

/-- The node knows that the members of `b`, a quorum, have all committed to `b.2`: either a snapshot
`R ⊆ F.grp.rowMsgs` together with `F.voteMsgs` certifies `(S, b.2)` on some quorum `S`, or
`stateFull b.1` or a weak quorum sent value-bearing confirmations, and every member of `b.1` sent a
full state for `b.2`, a compact ack, or a 0-byte ack. -/
def _root_.Das.Fast.GrpDecided [ConsensusValSerial] (F : Fast) (b : Ballot) : Prop :=
  IsQuorum b.1 ∧
    ((participants.length ≠ 7 ∧ ∃ S : List ℕ, IsQuorum S ∧ ∃ R : List (ℕ × Row), R ⊆ F.grp.rowMsgs ∧
        ∃ E : List ℕ, E ⊆ F.grp.supportingStubs S ∧
        (∃ Q : List ℕ, IsQuorum Q ∧ rowKeep S ⊆ Q ∧
          ∀ j ∈ Q, (j, some b.2) ∈ F.voteMsgs ∨
            ((j ∈ rowKeep S ∨ S ⊆ Q) ∧
              ((∃ body, (j, (S, body)) ∈ R) ∨ (j ∈ E ∧ isEkrStub j S = true)))) ∧
        (∀ j ∈ rowFull S, ∀ L, (j, (S, .full L)) ∈ R → b.2 ∈ L ∧
          (∀ k ∈ rowFull S, j ≠ k → ∀ K, (k, (S, .full K)) ∈ R → minVal (common L K) = some b.2) ∧
          (∀ k ∈ rowKeep S, k ∉ rowFull S → ∀ P, (k, (S, .pref P)) ∈ R →
            minVal (commonPref L P) = some b.2))) ∨
      (∀ j ∈ stateFull b.1, (∃ c, (j, some c) ∈ F.grp.stateMsgs ∧ IsQuorum c.1 ∧ c.2 = b.2) ∨
        ((j, some b.2) ∈ F.voteMsgs ∧ (j ∈ F.grp.rowAckMsgs ∨ participants.length ≠ 7 ∧ ∃ S, (j, S) ∈ F.grp.ackMsgs))) ∨
      (∃ W, IsWeakQuorum W ∧ ∀ j ∈ W, (∃ c, (j, some c) ∈ F.grp.stateMsgs ∧ IsQuorum c.1 ∧ c.2 = b.2) ∨
        ((j, some b.2) ∈ F.voteMsgs ∧ (j ∈ F.grp.rowAckMsgs ∨ participants.length ≠ 7 ∧ ∃ S, (j, S) ∈ F.grp.ackMsgs))) ∨
      (participants.length = 7 ∧ ∃ S, F.grp.state = some (some (S, b.2)))) ∧
    ∀ j ∈ b.1, (∃ c, (j, some c) ∈ F.grp.stateMsgs ∧ IsQuorum c.1 ∧ c.2 = b.2) ∨
      (∃ S, (j, S) ∈ F.grp.ackMsgs) ∨ j ∈ F.grp.rowAckMsgs ∨ F.LocalWitness j b.2

/-- The node knows that no quorum of nodes committed to `b.2`: a quorum of nodes has another state
than a quorum commit to `b.2`. -/
def _root_.Das.Group.Dead [ConsensusValSerial] (G : Group) (b : Ballot) : Prop :=
  IsQuorum (G.states fun o => !isCommitVal b.2 o)

omit [ConsensusCommittee] in
theorem _root_.Das.Group.states_mono {G G' : Group} (h : G.stateMsgs ⊆ G'.stateMsgs)
    (p : Option Ballot → Bool) : G.states p ⊆ G'.states p := fun _ hn =>
  have ⟨h1, v, h2, h3⟩ := Group.mem_states.1 hn
  Group.mem_states.2 ⟨h1, v, h h2, h3⟩

omit [ConsensusCommittee] in
theorem _root_.Das.Group.casters_mono {G G' : Group} (h : G.rowMsgs ⊆ G'.rowMsgs)
    (p : Row → Bool) : G.casters p ⊆ G'.casters p := fun _ hn =>
  have ⟨h1, v, h2, h3⟩ := Group.mem_casters.1 hn
  Group.mem_casters.2 ⟨h1, v, h h2, h3⟩

variable [ConsensusValSerial] in
theorem _root_.Das.Group.Dead.mono {G G' : Group} {b : Ballot} (hd : G.Dead b)
    (h : G.stateMsgs ⊆ G'.stateMsgs) : G'.Dead b :=
  is_quorum_superset hd (Group.states_mono h _)

variable [ConsensusValSerial] in
/-- A ballot whose value has no open commit is dead. -/
theorem _root_.Das.Group.dead_of_not_open {G : Group} {b : Ballot}
    (hq : isQuorumB (G.states fun _ => true) = true) (h : ∀ c ∈ G.open, c.2 ≠ b.2) :
    G.Dead b := by
  rw [isQuorumB_eq, decide_eq_true_iff] at hq
  by_cases hw : ∃ c ∈ G.stateMsgs.filterMap Prod.snd, IsQuorum c.1 ∧ c.2 = b.2
  · obtain ⟨c, hcm, hcq, hc2⟩ := hw
    by_contra hc
    have hco : c ∈ G.open := by
      refine List.mem_filter.2 ⟨hcm, ?_⟩
      rw [Bool.and_eq_true, isQuorumB_eq, isQuorumB_eq, Bool.not_eq_true',
        decide_eq_true_iff, decide_eq_false_iff_not]
      exact ⟨hcq, by rwa [hc2]⟩
    exact h c hco hc2
  · refine is_quorum_superset hq fun n hn => ?_
    obtain ⟨h1, o, h2, -⟩ := Group.mem_states.1 hn
    refine Group.mem_states.2 ⟨h1, o, h2, ?_⟩
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro hv
    obtain ⟨c, rfl, hcq, hc2⟩ := isCommitVal_iff.1 hv
    exact hw ⟨c, List.mem_filterMap.2 ⟨_, h2, rfl⟩, hcq, hc2⟩

omit [ConsensusInputConfig] in
private theorem take_append_drop_sublist {α : Type} (k : ℕ) (l : List α) :
    (l.take k ++ l.drop (k + 1)).Sublist l := by
  conv_rhs => rw [← List.take_append_drop k l]
  refine List.Sublist.append (List.Sublist.refl _) ?_
  have : l.drop (k + 1) = (l.drop k).drop 1 := by rw [List.drop_drop]
  rw [this]
  exact List.drop_sublist 1 _

omit [ConsensusInputConfig] in
theorem _root_.Das.rowKeep_sublist_canonNodes (S : List ℕ) :
    (rowKeep S).Sublist (canonNodes S) := by
  unfold rowKeep
  dsimp only
  split_ifs
  · exact List.erase_sublist
  · exact List.drop_sublist _ _

omit [ConsensusInputConfig] in
theorem _root_.Das.isEkrStub_uniq {j k : ℕ} {S : List ℕ}
    (hj : isEkrStub j S = true) (hk : isEkrStub k S = true) : j = k := by
  simp only [isEkrStub, Bool.and_eq_true, decide_eq_true_eq] at hj hk
  exact hj.1.1.1.trans hk.1.1.1.symm

omit [ConsensusInputConfig] in
theorem _root_.Das.ekrCands_length_le {j : ℕ} {S : List ℕ} (h : S ∈ ekrCands j) :
    S.length ≤ participants.length := by
  unfold ekrCands at h
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 h
  exact List.length_filter_le _ _

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.minHintNode_mem {n : ℕ} {tieHi : Bool} {l : List ℕ} (hl : l ≠ []) :
    minHintNode n tieHi l ∈ l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons x xs =>
    rw [minHintNode]
    have hfold : ∀ (ys : List ℕ) (acc : ℕ), acc ∈ x :: xs → (∀ y ∈ ys, y ∈ x :: xs) →
        ys.foldl (fun best j =>
          let cj := reporterPrio j n tieHi
          let cb := reporterPrio best n tieHi
          if cj < cb || (tieHi && cj == cb) then j else best) acc ∈ x :: xs := by
      intro ys
      induction ys with
      | nil => intro acc ha _; exact ha
      | cons y ys ih =>
        intro acc ha hsub
        dsimp only [List.foldl]
        apply ih
        · split_ifs
          · exact hsub y List.mem_cons_self
          · exact ha
        · intro z hz; exact hsub z (List.mem_cons_of_mem _ hz)
    by_cases hp : n = 7 ∧ tieHi = false ∧ 1 ∈ x :: xs ∧ 2 ∈ x :: xs
    · rw [if_pos hp]
      exact hp.2.2.2
    · rw [if_neg hp]
      exact hfold xs x List.mem_cons_self fun y hy => List.mem_cons_of_mem _ hy

omit [ConsensusInputConfig] in
theorem _root_.Das.rowFull_sublist_rowKeep (S : List ℕ) :
    (rowFull S).Sublist (rowKeep S) := by
  unfold rowFull
  dsimp only
  split_ifs
  · exact List.erase_sublist
  · exact List.drop_sublist _ _

omit [ConsensusInputConfig] in
theorem _root_.Das.mem_rowKeep_mem {S : List ℕ} {j : ℕ} (h : j ∈ rowKeep S) :
    j ∈ participants ∧ j ∈ S := by
  have h1 := List.mem_filter.1 ((rowKeep_sublist_canonNodes S).subset h)
  exact ⟨h1.1, (inNats_iff _ _).1 h1.2⟩

omit [ConsensusInputConfig] in
theorem _root_.Das.mem_rowFull_mem {S : List ℕ} {j : ℕ} (h : j ∈ rowFull S) :
    j ∈ participants ∧ j ∈ S :=
  mem_rowKeep_mem ((rowFull_sublist_rowKeep S).subset h)

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.mem_rowSenders {F : Fast} {S : List ℕ} {j : ℕ} :
    j ∈ F.rowSenders S ↔ j ∈ S ∧ ((∃ body, (j, (S, body)) ∈ F.grp.rowMsgs) ∨
      (j ∈ F.grp.supportingStubs S ∧ isEkrStub j S = true)) := by
  unfold Fast.rowSenders
  rw [List.mem_append, List.mem_map, List.mem_filter]
  constructor
  · rintro (⟨⟨a, T, K⟩, h, rfl⟩ | ⟨he, hf⟩)
    · obtain ⟨h1, h2⟩ := List.mem_filter.1 h
      rw [Bool.and_eq_true, inNats_iff, decide_eq_true_eq] at h2
      obtain ⟨h2, rfl⟩ := h2
      exact ⟨h2, .inl ⟨K, h1⟩⟩
    · rw [Bool.and_eq_true, inNats_iff] at hf
      exact ⟨hf.1, .inr ⟨he, hf.2⟩⟩
  · rintro ⟨h1, ⟨K, h2⟩ | ⟨he, hs⟩⟩
    · left
      refine ⟨_, List.mem_filter.2 ⟨h2, ?_⟩, rfl⟩
      rw [Bool.and_eq_true, inNats_iff, decide_eq_true_eq]
      exact ⟨h1, rfl⟩
    · right
      exact ⟨he, by rw [Bool.and_eq_true, inNats_iff]; exact ⟨h1, hs⟩⟩

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.mem_lists {F : Fast} {S : List ℕ} {j : ℕ} {L : List ConsensusVal} :
    (j, L) ∈ F.lists S ↔ (j, (S, .full L)) ∈ F.grp.rowMsgs ∧ j ∈ rowFull S := by
  unfold Fast.lists
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨a, T, body⟩, h1, h2⟩
    split_ifs at h2 with hc
    rw [Bool.and_eq_true, inNats_iff, decide_eq_true_eq] at hc
    cases body with
    | full K =>
      cases h2
      rcases hc with ⟨ha, rfl⟩
      exact ⟨h1, ha⟩
    | pref _ => cases h2
  · rintro ⟨h1, h2⟩
    refine ⟨(j, (S, .full L)), h1, ?_⟩
    simp [inNats_iff, h2]

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.mem_prefLists {F : Fast} {S : List ℕ} {j : ℕ} {P : List ByteString} :
    (j, P) ∈ F.prefLists S ↔
      (j, (S, .pref P)) ∈ F.grp.rowMsgs ∧ j ∈ rowKeep S ∧ j ∉ rowFull S := by
  unfold Fast.prefLists
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨a, T, body⟩, h1, h2⟩
    split_ifs at h2 with hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', inNats_iff, decide_eq_true_eq] at hc
    cases body with
    | full _ => cases h2
    | pref Q =>
      cases h2
      rcases hc with ⟨⟨hrk, hnf⟩, rfl⟩
      refine ⟨h1, hrk, fun hrf => ?_⟩
      rw [Bool.eq_false_iff] at hnf
      exact hnf ((inNats_iff _ _).2 hrf)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(j, (S, .pref P)), h1, ?_⟩
    have hnf : inNats j (rowFull S) = false := by
      rw [Bool.eq_false_iff]
      intro hm
      exact h3 ((inNats_iff _ _).1 hm)
    simp [inNats_iff, h2, hnf]

variable [ConsensusValSerial] in
/-- A quorum `Q` containing `rowKeep S` has each member voting for `v` or casting a row for `S`,
every `rowFull S` full row contains `v`, and `v` is the smallest common value of every full-full
pair and every full-prefix pair. -/
theorem _root_.Das.Fast.certifies_spec {F : Fast} {S : List ℕ} {v : ConsensusVal}
    (hq : IsQuorum S) (h : F.certifies S v = true) :
    (∃ Q : List ℕ, IsQuorum Q ∧ rowKeep S ⊆ Q ∧
      ∀ j ∈ Q, (j, some v) ∈ F.voteMsgs ∨
        ((j ∈ rowKeep S ∨ S ⊆ Q) ∧
          ((∃ body, (j, (S, body)) ∈ F.grp.rowMsgs) ∨
            (j ∈ F.grp.supportingStubs S ∧ isEkrStub j S = true)))) ∧
    (∀ j ∈ rowFull S, ∀ L, (j, (S, .full L)) ∈ F.grp.rowMsgs → v ∈ L ∧
      (∀ k ∈ rowFull S, j ≠ k → ∀ K, (k, (S, .full K)) ∈ F.grp.rowMsgs → minVal (common L K) = some v) ∧
      (∀ k ∈ rowKeep S, k ∉ rowFull S → ∀ P, (k, (S, .pref P)) ∈ F.grp.rowMsgs →
        minVal (commonPref L P) = some v)) := by
  unfold Fast.certifies at h
  dsimp only at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true,
    List.all_eq_true, List.all_eq_true, List.all_eq_true, isQuorumB_eq, decide_eq_true_iff] at h
  refine ⟨?_, fun j hj L hL => ?_⟩
  · rcases h.1.1 with hS | ⟨hRK, hQ⟩
    · refine ⟨S, hq, fun j hj => (mem_rowKeep_mem hj).2, fun j hj => ?_⟩
      have h1 := hS j hj
      rw [Bool.or_eq_true, inNats_iff, inNats_iff] at h1
      rcases h1 with h1 | h1
      · obtain ⟨-, o, h2, h3⟩ := Fast.mem_voters.1 h1
        rw [isVoteFor_iff.1 h3] at h2
        exact .inl h2
      · exact .inr ⟨.inr (List.Subset.refl _), (Fast.mem_rowSenders.1 h1).2⟩
    · refine ⟨F.voters (isVoteFor v) ++ rowKeep S, hQ, List.subset_append_right _ _, fun j hj => ?_⟩
      rcases List.mem_append.1 hj with h1 | hjRK
      · obtain ⟨-, o, h2, h3⟩ := Fast.mem_voters.1 h1
        rw [isVoteFor_iff.1 h3] at h2
        exact .inl h2
      · have h1 := hRK j hjRK
        rw [Bool.or_eq_true, inNats_iff, inNats_iff] at h1
        rcases h1 with h1 | h1
        · obtain ⟨-, o, h2, h3⟩ := Fast.mem_voters.1 h1
          rw [isVoteFor_iff.1 h3] at h2
          exact .inl h2
        · exact .inr ⟨.inl hjRK, (Fast.mem_rowSenders.1 h1).2⟩
  · have h1 := h.1.2 (j, L) (Fast.mem_lists.2 ⟨hL, hj⟩)
    rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h1
    refine ⟨mem_of_isValid h1.1.1, fun k hk hne K hK => ?_, fun k hk hnf P hP => ?_⟩
    · have h2 := h1.1.2 (k, K) (Fast.mem_lists.2 ⟨hK, hk⟩)
      rw [Bool.or_eq_true, decide_eq_true_eq] at h2
      exact isVoteFor_iff.1 (h2.resolve_left hne)
    · have h2 := h1.2 (k, P) (Fast.mem_prefLists.2 ⟨hP, hk, hnf⟩)
      exact isVoteFor_iff.1 h2

/-- Witness that `nid` has either voted for `v` or cast a row (recorded locally or via `S` reports). -/
def _root_.Das.Fast.SelfAct [ConsensusValSerial] (nid : ℕ) (S : List ℕ) (v : ConsensusVal)
    (F : Fast) : Prop :=
  (nid, some v) ∈ F.voteMsgs ∨
    (∃ body, (nid, (S, body)) ∈ F.grp.rowMsgs) ∨
    (nid ∈ F.grp.supportingStubs S ∧ isEkrStub nid S = true) ∨
    ∃ r, F.grp.row = some r

variable [ConsensusValSerial] in
/-- Spec of `Fast.certifiesFor`: produces standard (`certStd`), 5-of-7 voter-dominant (`cert5`
under `c5Rank`), or 6-of-7 mixed voter-row (`cert6_2rk` / `cert6_3rk`) certification, together with
full/prefix row consistency on `S`. -/
theorem _root_.Das.Fast.certifiesFor_spec {nid : ℕ} {F : Fast} {S : List ℕ} {v : ConsensusVal}
    (hq : IsQuorum S) (h : F.certifiesFor nid S v = true) :
    ((F.SelfAct nid S v ∧
        ∃ Q : List ℕ, IsQuorum Q ∧ rowKeep S ⊆ Q ∧
          ∀ j ∈ Q, (j, some v) ∈ F.voteMsgs ∨
            ((j ∈ rowKeep S ∨ S ⊆ Q) ∧
              ((∃ body, (j, (S, body)) ∈ F.grp.rowMsgs) ∨
                (j ∈ F.grp.supportingStubs S ∧ isEkrStub j S = true)))) ∨
      (participants.length = 7 ∧ fullStateSize = 3 ∧ (canonNodes S).length = 5 ∧
        ∃ V R : List ℕ, V.Sublist participants ∧ R.Sublist participants ∧
          5 ≤ V.length + R.length ∧
          (∀ j ∈ V, (j, some v) ∈ F.voteMsgs) ∧
          (∀ j ∈ R, j ∈ S ∧ j ∉ V ∧ isEkrStub j S = false ∧
            ∃ body, (j, (S, body)) ∈ F.grp.rowMsgs) ∧
          ((nid ∈ V ∧ nid ∈ rowKeep S ∧
              ∀ j ∈ rowKeep S, c5Rank j ≤ c5Rank nid →
                (j, some v) ∈ F.voteMsgs ∨ ∃ body, (j, (S, body)) ∈ F.grp.rowMsgs) ∨
            (F.SelfAct nid S v ∧
              ∀ j ∈ c5Top3 (rowKeep S), (j, some v) ∈ F.voteMsgs) ∨
            (∃ r0 ∈ rowKeep S, (∃ body, (r0, (S, body)) ∈ F.grp.rowMsgs) ∧
              F.SelfAct nid S v ∧
              ∀ j ∈ rowKeep S, j ≠ r0 → (j, some v) ∈ F.voteMsgs))) ∨
      (participants.length = 7 ∧ fullStateSize = 3 ∧ (canonNodes S).length = 5 ∧
        F.SelfAct nid S v ∧
        ∃ V R : List ℕ, V.Sublist participants ∧ R.Sublist participants ∧
          6 ≤ V.length + R.length ∧
          (∀ j ∈ V, (j, some v) ∈ F.voteMsgs) ∧
          (∀ j ∈ R, j ∈ S ∧ j ∉ V ∧ isEkrStub j S = false ∧
            ∃ body, (j, (S, body)) ∈ F.grp.rowMsgs) ∧
          ((4 ≤ V.length ∧ (∃ r ∈ R, r ∈ rowFull S) ∧
              2 ≤ (R.filter fun j => inNats j (rowKeep S)).length) ∨
            (3 ≤ V.length ∧ 3 ≤ (R.filter fun j => inNats j (rowKeep S)).length)))) ∧
    (∀ j ∈ rowFull S, ∀ L, (j, (S, .full L)) ∈ F.grp.rowMsgs → v ∈ L ∧
      (∀ k ∈ rowFull S, j ≠ k → ∀ K, (k, (S, .full K)) ∈ F.grp.rowMsgs → minVal (common L K) = some v) ∧
      (∀ k ∈ rowKeep S, k ∉ rowFull S → ∀ P, (k, (S, .pref P)) ∈ F.grp.rowMsgs →
        minVal (commonPref L P) = some v)) := by
  unfold Fast.certifiesFor at h
  dsimp only at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true, List.all_eq_true] at h
  have hvote : ∀ j, inNats j (F.voters (isVoteFor v)) = true → (j, some v) ∈ F.voteMsgs := by
    intro j hj
    obtain ⟨-, o, hm, hv⟩ := Fast.mem_voters.1 ((inNats_iff _ _).1 hj)
    rw [isVoteFor_iff.1 hv] at hm
    exact hm
  have hself5 : ((nid ∈ F.voters (isVoteFor v) ∨ nid ∈ F.rowSenders S) ∨
      ∃ x, F.grp.row = some x) → F.SelfAct nid S v := by
    rintro ((hv | hr) | ⟨r0, hrow⟩)
    · exact .inl (hvote nid ((inNats_iff _ _).2 hv))
    · rcases (Fast.mem_rowSenders.1 hr).2 with ⟨body, hrm⟩ | ⟨he, hs⟩
      · exact .inr (.inl ⟨body, hrm⟩)
      · exact .inr (.inr (.inl ⟨he, hs⟩))
    · exact .inr (.inr (.inr ⟨r0, hrow⟩))
  have hrNE : ∀ j, j ∈ (participants.filter fun j =>
        inNats j (canonNodes S) && !inNats j (F.voters (isVoteFor v)) && !isEkrStub j S &&
          F.grp.rowMsgs.any (fun m => decide (m.1 = j) && decide (m.2.1 = S))) →
      j ∈ S ∧ j ∉ F.voters (isVoteFor v) ∧ isEkrStub j S = false ∧
        ∃ body, (j, (S, body)) ∈ F.grp.rowMsgs := by
    intro j hj
    have hj' := List.mem_filter.1 hj
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, decide_eq_true_eq,
      inNats_iff] at hj'
    obtain ⟨-, ⟨⟨⟨hjC, hjNV⟩, hjNE⟩, ⟨mj, hmj, hmj1, hmj2⟩⟩⟩ := hj'
    have hjS : j ∈ S := (inNats_iff _ _).1 (List.mem_filter.1 hjC).2
    have hjm : (j, (S, mj.2.2)) ∈ F.grp.rowMsgs := by
      rcases mj with ⟨m1j, ⟨mSj, mbj⟩⟩; dsimp at hmj1 hmj2; subst hmj1; subst hmj2; exact hmj
    exact ⟨hjS, (fun hmem => by rw [(inNats_iff _ _).2 hmem] at hjNV; cases hjNV),
      hjNE, mj.2.2, hjm⟩
  refine ⟨?_, fun j hj L hL => ?_⟩
  · rcases h.1.1 with (hstd | hc5) | hc6
    · left
      rw [Bool.and_eq_true] at hstd
      obtain ⟨hsa, hstd⟩ := hstd
      rw [Bool.or_eq_true, Bool.or_eq_true, inNats_iff, inNats_iff, Option.isSome_iff_exists] at hsa
      rw [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, List.all_eq_true,
        isQuorumB_eq, decide_eq_true_iff] at hstd
      refine ⟨hself5 hsa, ?_⟩
      rcases hstd with hS | ⟨hRK, hQ⟩
      · refine ⟨S, hq, fun j hj => (mem_rowKeep_mem hj).2, fun j hj => ?_⟩
        have h1 := hS j hj
        rw [Bool.or_eq_true] at h1
        rcases h1 with h1 | h1
        · exact .inl (hvote j h1)
        · exact .inr ⟨.inr (List.Subset.refl _), (Fast.mem_rowSenders.1 ((inNats_iff _ _).1 h1)).2⟩
      · refine ⟨F.voters (isVoteFor v) ++ rowKeep S, hQ, List.subset_append_right _ _, fun j hj => ?_⟩
        rcases List.mem_append.1 hj with h1 | hjRK
        · exact .inl (hvote j ((inNats_iff _ _).2 h1))
        · have h1 := hRK j hjRK
          rw [Bool.or_eq_true] at h1
          rcases h1 with h1 | h1
          · exact .inl (hvote j h1)
          · exact .inr ⟨.inl hjRK, (Fast.mem_rowSenders.1 ((inNats_iff _ _).1 h1)).2⟩
    · right; left
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        List.isEmpty_eq_false_iff_exists_mem, List.all_eq_true, List.any_eq_true,
        Option.isSome_iff_exists, decide_eq_true_eq, inNats_iff] at hc5
      obtain ⟨⟨⟨⟨⟨hpar, hfs⟩, hclen⟩, -⟩, hVRlen⟩, hgrd⟩ := hc5
      refine ⟨hpar, hfs, hclen, F.voters (isVoteFor v), _, List.filter_sublist, List.filter_sublist,
        hVRlen, fun j hj => hvote j ((inNats_iff _ _).2 hj), hrNE, ?_⟩
      rcases hgrd with
            (⟨⟨hnV, hnRK⟩, hall⟩ | ⟨hsa, hall⟩) | ⟨r0, hr0, ⟨⟨hr0RK, hsa⟩, hall⟩⟩
      · refine .inl ⟨hnV, hnRK, fun j hj hle => ?_⟩
        rcases hall j hj with (hlt | hV) | hR
        · omega
        · exact .inl (hvote j ((inNats_iff _ _).2 hV))
        · exact .inr (hrNE j hR).2.2.2
      · exact .inr (.inl ⟨hself5 hsa, fun j hj => hvote j ((inNats_iff _ _).2 (hall j hj))⟩)
      · refine .inr (.inr ⟨r0, hr0RK, (hrNE r0 hr0).2.2.2, hself5 hsa, fun j hj hne => ?_⟩)
        rcases hall j hj with rfl | hV
        · exact absurd rfl hne
        · exact hvote j ((inNats_iff _ _).2 hV)
    · right; right
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        List.any_eq_true, Option.isSome_iff_exists, decide_eq_true_eq, inNats_iff] at hc6
      obtain ⟨⟨⟨⟨⟨hpar, hfs⟩, hclen⟩, hsa⟩, hVRlen⟩, hgrd6⟩ := hc6
      refine ⟨hpar, hfs, hclen, hself5 hsa, F.voters (isVoteFor v), _,
        List.filter_sublist, List.filter_sublist, hVRlen,
        fun j hj => hvote j ((inNats_iff _ _).2 hj), hrNE, ?_⟩
      rcases hgrd6 with ⟨⟨hV4, ⟨r, hr, hrF⟩⟩, hrk2⟩ | ⟨hV3, hrk3⟩
      · exact .inl ⟨hV4, ⟨r, hr, hrF⟩, hrk2⟩
      · exact .inr ⟨hV3, hrk3⟩
  · have h1 := h.1.2 (j, L) (Fast.mem_lists.2 ⟨hL, hj⟩)
    rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h1
    refine ⟨mem_of_isValid h1.1.1, fun k hk hne K hK => ?_, fun k hk hnf P hP => ?_⟩
    · have h2 := h1.1.2 (k, K) (Fast.mem_lists.2 ⟨hK, hk⟩)
      rw [Bool.or_eq_true, decide_eq_true_eq] at h2
      exact isVoteFor_iff.1 (h2.resolve_left hne)
    · have h2 := h1.2 (k, P) (Fast.mem_prefLists.2 ⟨hP, hk, hnf⟩)
      exact isVoteFor_iff.1 h2

variable [ConsensusValSerial] in
private theorem localConfirmed_spec {F : Fast} {x : ConsensusVal}
    (h : F.localConfirmed x = true) :
    participants.length = 7 ∧ ∃ S, F.grp.state = some (some (S, x)) := by
  unfold Fast.localConfirmed at h
  split at h
  · next b hb =>
    rw [Bool.and_eq_true, decide_eq_true_eq, isVoteFor_iff, Option.some.injEq] at h
    exact ⟨h.1, b.1, by rw [← h.2]; exact hb⟩
  · cases h

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.grpDecided_spec {F : Fast} {b : Ballot} (h : F.grpDecided = some b) :
    F.GrpDecided b := by
  have hconf : ∀ j, F.confirms b j = true →
      (∃ c, (j, some c) ∈ F.grp.stateMsgs ∧ IsQuorum c.1 ∧ c.2 = b.2) ∨
      ((j, some b.2) ∈ F.voteMsgs ∧ (j ∈ F.grp.rowAckMsgs ∨ participants.length ≠ 7 ∧ ∃ S, (j, S) ∈ F.grp.ackMsgs)) := by
    intro j h2
    unfold Fast.confirms at h2
    rw [Bool.or_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, inNats_iff, inNats_iff, inNats_iff,
      inNats_iff] at h2
    rcases h2 with h2 | ⟨hv, hra | ⟨hn7, ha⟩⟩
    · obtain ⟨-, o, h3, h4⟩ := Group.mem_states.1 h2
      obtain ⟨c, rfl, hcq, hc2⟩ := isCommitVal_iff.1 h4
      exact .inl ⟨c, h3, hcq, hc2⟩
    · obtain ⟨-, o, h3, h4⟩ := Fast.mem_voters.1 hv
      rw [isVoteFor_iff.1 h4] at h3
      exact .inr ⟨h3, .inl hra⟩
    · obtain ⟨-, o, h3, h4⟩ := Fast.mem_voters.1 hv
      rw [isVoteFor_iff.1 h4] at h3
      obtain ⟨-, S, h5, -⟩ := Group.mem_acks.1 ha
      exact .inr ⟨h3, .inr ⟨hn7, S, h5⟩⟩
  have h1 := List.find?_some h
  rw [Bool.and_eq_true, Bool.and_eq_true, isQuorumB_eq, decide_eq_true_iff, Bool.or_eq_true,
    Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, isWeakQuorumB_eq, decide_eq_true_iff, List.all_eq_true,
    List.all_eq_true] at h1
  refine ⟨h1.1.1, ?_, fun j hj => ?_⟩
  · rcases h1.1.2 with ((⟨hn7, hc | hcs⟩ | hsf) | hwq) | hlocal
    · exact .inl ⟨hn7, b.1, h1.1.1, F.grp.rowMsgs, List.Subset.refl _, F.grp.supportingStubs b.1, List.Subset.refl _,
        Fast.certifies_spec h1.1.1 hc⟩
    · rw [List.any_eq_true] at hcs
      obtain ⟨S, -, hSc⟩ := hcs
      rw [Bool.and_eq_true, isQuorumB_eq, decide_eq_true_iff] at hSc
      exact .inl ⟨hn7, S, hSc.1, F.grp.rowMsgs, List.Subset.refl _, F.grp.supportingStubs S, List.Subset.refl _,
        Fast.certifies_spec hSc.1 hSc.2⟩
    · exact .inr (.inl fun j hj => hconf j (hsf j hj))
    · exact .inr (.inr (.inl ⟨participants.filter fun j => F.confirms b j, hwq,
        fun j hj => hconf j (List.mem_filter.1 hj).2⟩))
    · exact .inr (.inr (.inr (localConfirmed_spec hlocal)))
  · have h2 := h1.2 j hj
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, inNats_iff, inNats_iff,
      inNats_iff, decide_eq_true_iff] at h2
    rcases h2 with ((h2 | h2) | hra) | hw
    · obtain ⟨-, o, h3, h4⟩ := Group.mem_states.1 h2
      obtain ⟨c, rfl, hcq, hc2⟩ := isCommitVal_iff.1 h4
      exact .inl ⟨c, h3, hcq, hc2⟩
    · obtain ⟨-, S, h3, -⟩ := Group.mem_acks.1 h2
      exact .inr (.inl ⟨S, h3⟩)
    · exact .inr (.inr (.inl hra))
    · exact .inr (.inr (.inr hw))

/-- Local evidence retained for each identity in a cross-roster quorum.
A row identifies a real received message. Its rank condition concerns
positive votes even for members outside the combined quorum. -/
def _root_.Das.Fast.CrossLocal [ConsensusValSerial] (nid : ℕ) (b : Ballot) (F : Fast) : Prop :=
  b.1.length ≤ participants.length ∧ (nid, some b.2) ∈ F.voteMsgs ∧
    IsWeakQuorum (F.voters (isVoteFor b.2)) ∧
    ∀ j ∈ b.1, (j, some b.2) ∈ F.voteMsgs ∨
      ∃ S body, (j, (S, body)) ∈ F.grp.rowMsgs ∧
        isEkrStub j S = false ∧ nid ∈ rowKeep S ∧
        (∀ k ∈ rowKeep S, c5Rank k ≤ c5Rank nid → (k, some b.2) ∈ F.voteMsgs) ∧
        (∀ t ∈ F.grp.rowMsgs, t.2.1 = S → t.1 = j)

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.crossCommit_spec {nid : ℕ} {F : Fast} {b : Ballot}
    (h : F.crossCommit nid = some b) : IsQuorum b.1 ∧ F.CrossLocal nid b := by
  unfold Fast.crossCommit at h
  split_ifs at h with hp
  split at h
  · next v _ =>
    dsimp only at h
    split_ifs at h with hc
    cases h
    rw [Bool.and_eq_true, Bool.and_eq_true, inNats_iff, isWeakQuorumB_eq,
      decide_eq_true_iff, isQuorumB_eq, decide_eq_true_iff] at hc
    have hvote : ∀ k ∈ F.voters (isVoteFor v), (k, some v) ∈ F.voteMsgs := by
      intro k hk
      obtain ⟨-, o, hm, hv⟩ := Fast.mem_voters.1 hk
      rw [isVoteFor_iff.1 hv] at hm
      exact hm
    refine ⟨hc.2, List.length_filter_le _ _, hvote _ hc.1.1, hc.1.2, fun j hj => ?_⟩
    change j ∈ F.crossSupport nid (F.voters (isVoteFor v)) at hj
    obtain ⟨-, hj⟩ := List.mem_filter.1 hj
    rw [Bool.or_eq_true, inNats_iff, List.any_eq_true] at hj
    rcases hj with hv | ⟨⟨i, S, body⟩, hrow, hOK⟩
    · exact .inl (hvote j hv)
    · rw [Bool.and_eq_true, decide_eq_true_iff] at hOK
      obtain ⟨hij, hOK⟩ := hOK
      change i = j at hij
      subst i
      unfold Fast.crossRow at hOK
      dsimp only at hOK
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        inNats_iff, List.all_eq_true, List.all_eq_true] at hOK
      refine .inr ⟨S, body, hrow, hOK.1.1.1, hOK.1.1.2, ?_, ?_⟩
      · intro k hk hr
        have hh := hOK.1.2 k hk
        rw [Bool.or_eq_true, decide_eq_true_iff, inNats_iff] at hh
        exact hvote k (hh.resolve_left (Nat.not_lt.mpr hr))
      · intro t ht he
        have hh := hOK.2 t ht
        rw [Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff] at hh
        exact hh.resolve_left (fun hn => hn he)
  · cases h

variable [ConsensusValSerial] in
/-- A commit of `nid` is either a vote-quorum commit (`nid` voted for `b.2` or cast a row, and a
quorum voted for `b.2`), or a row-quorum commit (a group with a row or EKR stub row received whose
reports certify `b.2` for `nid`). -/
theorem _root_.Das.Fast.directCommit_spec {nid : ℕ} {F : Fast} {b : Ballot} (h : F.directCommit nid = some b) :
    IsQuorum b.1 ∧
      (((nid ∈ b.1 ∨ ∃ r, F.grp.row = some r) ∧ b.1.length ≤ participants.length ∧
          ∀ j ∈ b.1, (j, some b.2) ∈ F.voteMsgs) ∨
        (((∃ e ∈ F.grp.rowMsgs, e.2.1 = b.1) ∨ (∃ j ∈ F.grp.flexibleStubs, b.1 ∈ ekrCands j)) ∧
          F.certifiesFor nid b.1 b.2 = true)) := by
  unfold Fast.directCommit at h
  cases hf : (F.voteMsgs.filterMap Prod.snd).find? (fun v =>
      (inNats nid (F.voters (isVoteFor v)) || F.grp.row.isSome) &&
        isQuorumB (F.voters (isVoteFor v))) with
  | some v =>
    rw [hf] at h
    cases h
    have h1 := List.find?_some hf
    rw [Bool.and_eq_true, Bool.or_eq_true, inNats_iff, Option.isSome_iff_exists,
      isQuorumB_eq, decide_eq_true_iff] at h1
    refine ⟨h1.2, .inl ⟨h1.1, List.length_filter_le _ _, fun j hj => ?_⟩⟩
    obtain ⟨-, o, hm, hv⟩ := Fast.mem_voters.1 hj
    rw [isVoteFor_iff.1 hv] at hm
    exact hm
  | none =>
    rw [hf] at h
    obtain ⟨S, hS, h⟩ := List.exists_of_findSome?_eq_some h
    split_ifs at h with hc
    rw [isQuorumB_eq, decide_eq_true_iff] at hc
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 h
    have hv' := List.find?_some hv
    rcases List.mem_append.1 hS with hR | hE
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hR
      exact ⟨hc, .inr ⟨.inl ⟨e, he, rfl⟩, hv'⟩⟩
    · obtain ⟨j, hj, hS'⟩ := List.mem_flatMap.1 hE
      exact ⟨hc, .inr ⟨.inr ⟨j, hj, hS'⟩, hv'⟩⟩

/-- For a neutral signer with an independent certificate the earlier
positive can verify the local receiver without supporting the new value. -/
def _root_.Das.Fast.StrictSelf (nid : ℕ) (x : ConsensusVal) (q : List ℕ) (F : Fast) : Prop :=
  ((nid, some x) ∈ F.voteMsgs ∨ ∃ r, F.grp.row = some r) ∨
  (0 ∈ q ∧ nid = 4 ∧ ∃ y, F.vote = some (some y) ∧ (nid, some y) ∈ F.voteMsgs ∧
    F.endorsements.mark = none)

/-- A regular strict certificate. The primary advertisement is required
when the support includes 0. Every row below was actually received. -/
def _root_.Das.Fast.StrictRegular (nid : ℕ) (b : Ballot) (F : Fast) : Prop :=
  F.StrictSelf nid b.2 b.1 ∧
    (0 ∈ b.1 → (0, b.2) ∈ F.inMsgs) ∧
    (∀ i ∈ b.1, (i, some b.2) ∈ F.voteMsgs ∨
      (∃ u body, (i, (u, body)) ∈ F.grp.rowMsgs ∧
        Strict.Checked strictKey i u b.1 (fun j => (j, some b.2) ∈ F.voteMsgs)
          (fun j => j = nid)) ∨
      (i = 1 ∧ 0 ∉ b.1 ∧ F.endorsements.claim = true ∧ (0, b.2) ∈ F.inMsgs)) ∧
    ∃ w, IsWeakQuorum w ∧ w ⊆ b.1 ∧ ∀ i ∈ w, (i, some b.2) ∈ F.voteMsgs ∨
      (i = 1 ∧ 0 ∉ b.1 ∧ F.endorsements.claim = true ∧ (0, b.2) ∈ F.inMsgs) ∨
      (i = Strict.auxAt b.1 ∧ 0 ∉ b.1 ∧ (i, b.2) ∈ F.inMsgs ∧ ∃ r, (i, r) ∈ F.grp.rowMsgs)

/-- The switching sender supplies its own unmarked positive. Other
supporters must supply both a marked header and the positive vote. -/
def _root_.Das.Fast.StrictSwitch (nid : ℕ) (b : Ballot) (F : Fast) : Prop :=
  nid ∈ b.1 ∧ 0 ∉ b.1 ∧ (∃ x, F.vote = some (some x)) ∧
    F.endorsements.mark = none ∧
    ∀ i ∈ b.1, i ≠ nid → (i, some b.2) ∈ F.voteMsgs ∧
      (i ∈ F.endorsements.marked ∨ i = 1 ∧ F.endorsements.claim = true)

omit [ConsensusInputConfig] [ConsensusCommittee] in
private theorem strictAllowed_spec {i : ℕ} {u q V : List ℕ}
    (h : strictAllowed i u q V = true) : Strict.Allowed strictKey i u q (Strict.auxAt q ∈ V) := by
  unfold strictAllowed at h
  split at h
  · cases h
  next h0 =>
    split at h
    · next hq => exact .same h0 hq
    split at h
    · next h1 =>
      split at h
      · next hu =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact .oneReserve h1 hu h.1 h.2
      split at h
      · next hu =>
        subst u
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
        exact .triangle h1 (by decide) (by decide) (by decide) h.1 h.2
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact .one h1 h.1.2 h.2
    split at h
    · next h2 =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact .two h2 h.1.2 h.2
    split at h
    · next h6 =>
      split at h
      · next hu =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, inNats_iff] at h
        apply Strict.Allowed.sixOne h6 hu h.1
        intro hp hq
        rcases h.2 with (h0 | h2) | hv
        · exact (h0 hp).elim
        · exact (h2 hq).elim
        · simpa only [Strict.auxAt, if_neg h.1] using hv
      · next hu =>
        split at h
        · next hu' =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, inNats_iff] at h
          apply Strict.Allowed.sixReserve h6 hu' h.1
          intro hp hq ht
          rcases h.2 with ((h0 | h1) | hn) | hv
          · exact (h0 hp).elim
          · exact (h1 hq).elim
          · exact (hn ht).elim
          · simpa only [Strict.auxAt, if_pos hq] using hv
        · next hu' =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, inNats_iff] at h
          obtain ⟨⟨⟨⟨hp, h1⟩, h2⟩, hs⟩, hq⟩ := h
          exact .six h6 hu (not_not.mp hu') hp h1 h2 hs hq
    split at h
    · next h5 =>
      split at h
      · next hu =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, inNats_iff] at h
        apply Strict.Allowed.fiveOne h5 hu h.1.1 h.1.2
        simpa only [Strict.auxAt, if_neg h.1.1] using h.2
      · next he =>
        split at h
        · next hu =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, inNats_iff] at h
          apply Strict.Allowed.fiveReserve h5 hu h.1.1 h.1.2
          intro hp hq ht
          rcases h.2 with ((h0 | h1) | hn) | hv
          · exact (h0 hp).elim
          · exact (h1 hq).elim
          · exact (hn ht).elim
          · simpa only [Strict.auxAt, if_pos hq] using hv
        · next he' =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, inNats_iff] at h
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨hp, h1⟩, h2⟩, hn⟩, hs⟩, hu⟩, hu0⟩, hq⟩, hq6⟩ := h
          exact .five h5 he (not_not.mp he') hp h1 h2 hn hs hu hu0 hq hq6
    cases h

omit [ConsensusInputConfig] in
private theorem strictRoster_spec {q : List ℕ} (h : strictRoster q = true) :
    IsQuorum q ∧ q ⊆ participants ∧ q.length ≤ participants.length := by
  simp only [strictRoster, Bool.and_eq_true, decide_eq_true_eq, subNats_iff, isQuorumB_eq] at h
  exact ⟨h.2, h.1.2, h.1.1.2⟩

omit [ConsensusInputConfig] in
private theorem strictOrdinary_spec {i : ℕ} {u q V : List ℕ}
    (h : strictOrdinary i u q V = true) : Strict.Permit strictKey i u q (fun j => j ∈ V) := by
  simp only [strictOrdinary, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, inNats_iff,
    List.all_eq_true] at h
  rcases h with usual | h
  · exact .usual (strictAllowed_spec usual)
  · obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn0, hn1⟩, hn6⟩, h2⟩, hu⟩, hp⟩, hp0⟩, hpu⟩, hpq⟩, hv⟩ := h
    exact .single hn0 hn1 hn6 (fun hi => h2.resolve_left (fun hn => hn hi))
      (strictRoster_spec hu).1 hp hp0 hpu hpq (fun j hj hji => (hv j hj).resolve_left hji)

omit [ConsensusInputConfig] in
private theorem strictPermit_spec {nid i : ℕ} {u q V : List ℕ}
    (h : strictPermit nid i u q V = true) :
    Strict.Checked strictKey i u q (fun j => j ∈ V) (fun j => j = nid) := by
  simp only [strictPermit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, inNats_iff,
    List.all_eq_true] at h
  rcases h with (⟨⟨guard, ordinary⟩, pair⟩ | ⟨⟨active, vote⟩, same⟩) | ⟨⟨⟨hi, hu⟩, hq⟩, hv⟩
  · exact .ordinary (strictOrdinary_spec ordinary) (fun e => guard.resolve_left (fun hn => hn e)) pair
  · exact .own active vote same
  · exact .couple hi hu hq (fun j hj h3 h6 =>
      (hv j hj).resolve_left (fun e => e.elim h3 h6))

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
private theorem strictVote_spec {F : Fast} {x : ConsensusVal} {i : ℕ}
    (h : i ∈ F.voters (isVoteFor x)) : (i, some x) ∈ F.voteMsgs := by
  obtain ⟨_, o, ho, hx⟩ := Fast.mem_voters.mp h
  rw [isVoteFor_iff.mp hx] at ho
  exact ho

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
private theorem strictPrimary_spec {F : Fast} {x : ConsensusVal}
    (h : F.strictPrimary x = true) : (0, x) ∈ F.inMsgs := by
  simp only [Fast.strictPrimary, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, isVoteFor_iff, Option.some.injEq] at h
  obtain ⟨⟨a, b⟩, hm, ha, hb⟩ := h
  change a = 0 at ha
  change b = x at hb
  rw [ha, hb] at hm
  exact hm

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
private theorem strictAux_spec {i : ℕ} {F : Fast} {x : ConsensusVal}
    (h : F.strictAux i x = true) : (i, x) ∈ F.inMsgs := by
  simp only [Fast.strictAux, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, isVoteFor_iff, Option.some.injEq] at h
  obtain ⟨⟨a, b⟩, hm, ha, hb⟩ := h
  change a = i at ha
  change b = x at hb
  rw [ha, hb] at hm
  exact hm

omit [ConsensusParticipant] [ConsensusCommittee] in
private theorem originRow_spec {i : ℕ} {F : Fast}
    (h : F.originRow i = true) : ∃ r, (i, r) ∈ F.grp.rowMsgs := by
  simp only [Fast.originRow, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨a, b⟩, hm, ha, _⟩ := h
  change a = i at ha
  exact ⟨b, ha ▸ hm⟩

variable [ConsensusValSerial] in
private theorem strictRegular_spec {F : Fast} {x : ConsensusVal} {nid : ℕ} {q : List ℕ}
    {deferred : Bool}
    (hself : F.StrictSelf nid x q)
    (hs : F.strictSupports nid q (F.voters (isVoteFor x)) x deferred = true)
    (hp : (decide (0 ∉ q) || F.strictPrimary x) = true) :
    F.StrictRegular nid (q, x) := by
  rw [Bool.or_eq_true, decide_eq_true_iff] at hp
  unfold Fast.strictSupports at hs
  rw [Bool.and_eq_true, List.all_eq_true, isWeakQuorumB_eq, decide_eq_true_iff] at hs
  refine ⟨hself,
    fun h0 => strictPrimary_spec (hp.resolve_left (fun hn => hn h0)), ?_, ?_⟩
  · intro i hi
    have h := hs.1 i hi
    rw [Bool.or_eq_true, Bool.or_eq_true, inNats_iff, List.any_eq_true] at h
    rcases h with (hv | ⟨⟨a, u, body⟩, hm, he⟩) | he
    · exact .inl (strictVote_spec hv)
    · rw [Bool.and_eq_true, decide_eq_true_iff] at he
      have hai : a = i := he.1
      subst a
      exact .inr (.inl ⟨u, body, hm,
        (strictPermit_spec he.2).map (fun _ hh => strictVote_spec hh) (fun _ e => e)⟩)
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at he
      exact .inr (.inr ⟨he.1.1.1.2, he.1.1.2, he.1.2, strictPrimary_spec he.2⟩)
  · refine ⟨_, hs.2, fun i hi => (List.mem_filter.mp hi).1, fun i hi => ?_⟩
    have h := (List.mem_filter.mp hi).2
    rw [Bool.or_eq_true, Bool.or_eq_true, inNats_iff] at h
    rcases h with (hv | he) | ha
    · exact .inl (strictVote_spec hv)
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at he
      exact .inr (.inl ⟨he.1.1.1.2, he.1.1.2, he.1.2, strictPrimary_spec he.2⟩)
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
      exact .inr (.inr ⟨ha.1.1.1, ha.1.1.2, strictAux_spec ha.2, originRow_spec ha.1.2⟩)

omit [ConsensusParticipant] [ConsensusCommittee] in
private theorem strictSome_spec {F : Fast} (h : F.vote.join.isSome = true) :
    ∃ x, F.vote = some (some x) := by
  cases hv : F.vote with
  | none => simp [hv] at h
  | some o =>
    cases o with
    | none => simp [hv] at h
    | some x => exact ⟨x, rfl⟩

variable [ConsensusValSerial] in
private theorem strictFor_spec {F : Fast} {x : ConsensusVal} {nid : ℕ} {b : Ballot}
    (h : F.strictFor nid x = some b) :
    IsQuorum b.1 ∧ b.1 ⊆ participants ∧ b.1.length ≤ participants.length ∧
      (F.StrictRegular nid b ∨ F.StrictSwitch nid b) := by
  unfold Fast.strictFor at h
  dsimp only at h
  split at h
  · split at h
    · next hself =>
      split at h
      · obtain ⟨⟨q, useClaim⟩, hq, rfl⟩ := Option.map_eq_some_iff.mp h
        have ok := List.find?_some hq
        rw [Bool.and_eq_true, Bool.and_eq_true] at ok
        obtain ⟨hc, hp, hl⟩ := strictRoster_spec ok.2
        rw [Bool.or_eq_true, inNats_iff, Bool.and_eq_true, Option.isSome_iff_exists] at hself
        exact ⟨hc, hp, hl, .inl (strictRegular_spec
          (.inl (hself.imp strictVote_spec And.left)) ok.1.1 ok.1.2)⟩
      cases h
    · split at h
      · next hself =>
        split at h
        · next ok =>
          cases h
          simp only [Bool.and_eq_true, decide_eq_true_eq, inNats_iff,
            List.all_eq_true] at ok
          obtain ⟨hc, hp, hl⟩ := strictRoster_spec ok.2
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hself
          refine ⟨hc, hp, hl, .inr ⟨ok.1.1.1, ok.1.1.2,
            strictSome_spec hself.1.1.2, hself.1.2, ?_⟩⟩
          intro i hi hne
          have he := ok.1.2 i hi
          simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, inNats_iff,
            Fast.strictMark] at he
          have ho := he.resolve_left (fun he => hne he)
          exact ⟨strictVote_spec ho.1, ho.2⟩
        cases h
      cases h
  cases h

/-- Every position in the list has either explicit evidence P or an actual
report that passes the original checks, with P in place of an ordinary vote. -/
def _root_.Das.Fast.WithMask (nid : ℕ) (q : List ℕ) (P : ℕ → Prop) (F : Fast) : Prop :=
  ∀ i ∈ q, P i ∨ ∃ u d, (i, (u, d)) ∈ F.grp.rowMsgs ∧
    Strict.Checked strictKey i u q P (fun j => j = nid)


/-- The first alternative replaces the symbol by an actual auxiliary
vote. The second covers every follower and separates each pair of
reports. Both need the primary evidence and the first list. -/
def _root_.Das.Fast.PairCover (x : ConsensusVal) (F : Fast) : Prop :=
  ∀ i ∈ Strict.followers, (i, some x) ∈ F.voteMsgs ∨
    ∃ u b, (i, (u, b)) ∈ F.grp.rowMsgs ∧
      ∀ j ∈ Strict.followers, j ≠ i → (j, some x) ∈ F.voteMsgs ∨
        ∃ v c, (j, (v, c)) ∈ F.grp.rowMsgs ∧
          ((Strict.rigidRow i u = true ∧ j ∉ u) ∨ (Strict.rigidRow j v = true ∧ i ∉ v))

variable [ConsensusValSerial] in
private theorem pairFits_spec {x : ConsensusVal} {F : Fast}
    (h : F.pairFits (F.voters (isVoteFor x)) = true) : F.PairCover x := by
  unfold Fast.pairFits at h
  simp only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, inNats_iff] at h
  intro i hi
  rcases h i hi with hv | ⟨⟨k, u, b⟩, hm, he, hj⟩
  · exact .inl (strictVote_spec hv)
  change k = i at he
  subst k
  refine .inr ⟨u, b, hm, ?_⟩
  intro j hp hj'
  rcases hj j hp with (e | hv) | ⟨⟨l, v, c⟩, hr, he, ha⟩
  · exact (hj' e).elim
  · exact .inl (strictVote_spec hv)
  change l = j at he
  subst l
  exact .inr ⟨v, c, hr, ha⟩

def _root_.Das.Fast.Replacement (nid : ℕ) (b : Ballot) (y : ConsensusVal) (F : Fast) : Prop :=
  ∃ d, d ∈ participants ∧ (d, some y) ∈ F.voteMsgs ∧ d ∉ b.1 ∧
    IsQuorum (replaceOne b.1 d) ∧ F.WithMask nid (replaceOne b.1 d)
      (fun i => i ≠ 1 ∧ ((i, some b.2) ∈ F.voteMsgs ∨ (i, some y) ∈ F.voteMsgs))

/-- Two comparisons using the same three or more literal votes. In the
first roster only position 1 can be interpreted without the value x.
In the second roster, d replaces 1 and supplies the actual value y. -/
structure _root_.Das.Fast.DoubleEvidence (nid : ℕ) (b : Ballot) (F : Fast)
    (y : ConsensusVal) : Prop where
  self : (nid, some b.2) ∈ F.voteMsgs ∨ ∃ r, F.grp.row = some r
  claim : F.endorsements.claim = true
  primary : (0, b.2) ∈ F.inMsgs
  backup : (1, y) ∈ F.inMsgs
  distinct : b.2 ≠ y
  zero : 0 ∈ b.1
  one : 1 ∈ b.1
  source : ∃ w, IsWeakQuorum w ∧ w ⊆ b.1 ∧
    ∀ i ∈ w, i ≠ 1 ∧ (i, some b.2) ∈ F.voteMsgs
  firstMask : F.WithMask nid b.1 (fun i => i = 1 ∨ (i, some b.2) ∈ F.voteMsgs)
  extra : F.Replacement nid b y ∨ F.PairCover b.2
  includes : nid = 3 → 3 ∈ b.1

/-- Persistent evidence for a local commit backed by an earlier
labeled acknowledgment. Its sender can be ignored in the mask only
when it is faulty. -/
def _root_.Das.Fast.LateEvidence (nid : ℕ) (q : List ℕ) (x : ConsensusVal) (F : Fast) : Prop :=
  (nid, some x) ∈ F.voteMsgs ∧ (0, x) ∈ F.inMsgs ∧
  (nid = 1 → anchorFor q = 3) ∧
  (∃ a ∈ F.grp.ackMsgs, a.1 = anchorFor q ∧ 0 ∈ a.2 ∧ nid ∈ a.2 ∧ anchorFor q ∉ a.2) ∧
  (∃ w, IsWeakQuorum w ∧ w ⊆ q ∧ ∀ i ∈ w, (i, some x) ∈ F.voteMsgs) ∧
  F.WithMask nid q (fun i => i = anchorFor q ∨ (i, some x) ∈ F.voteMsgs)

def _root_.Das.Fast.StrongLocal (nid : ℕ) (b : Ballot) (F : Fast) : Prop :=
  F.StrictRegular nid b ∨ (∃ y, F.DoubleEvidence nid b y) ∨
    (nid ∈ b.1 ∧ F.LateEvidence nid b.1 b.2)

private theorem maskOfList {nid : ℕ} {q V : List ℕ} {F : Fast} {P : ℕ → Prop}
    (h : F.checkMask nid q V = true) (hp : ∀ i ∈ V, P i) : F.WithMask nid q P := by
  unfold Fast.checkMask at h
  rw [List.all_eq_true] at h
  intro i hi
  have hm := h i hi
  rw [Bool.or_eq_true, inNats_iff, List.any_eq_true] at hm
  rcases hm with e | ⟨⟨a, u, d⟩, hr, ok⟩
  · exact .inl (hp i e)
  rw [Bool.and_eq_true, decide_eq_true_iff] at ok
  have ha : a = i := ok.1
  subst a
  exact .inr ⟨u, d, hr, (strictPermit_spec ok.2).map hp (fun _ e => e)⟩


variable [ConsensusValSerial] in
private theorem doubleTry_spec {nid : ℕ} {F : Fast} {x y : ConsensusVal} {b : Ballot}
    (hc : F.endorsements.claim = true) (h : F.doubleTry nid x y = some b) :
    IsQuorum b.1 ∧ b.1 ⊆ participants ∧ b.1.length ≤ participants.length ∧
      F.StrongLocal nid b := by
  unfold Fast.doubleTry at h
  split at h
  · next he =>
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
    have fit := List.find?_some hq
    simp only [Fast.doubleFits, Bool.and_eq_true, decide_eq_true_eq,
      inNats_iff, isWeakQuorumB_eq, List.any_eq_true, Bool.or_eq_true] at fit
    obtain ⟨⟨⟨⟨⟨⟨⟨incl, h0⟩, h1⟩, hroster⟩, _⟩, hw⟩, hm⟩, extra⟩ := fit
    obtain ⟨ha, hb, hl⟩ := strictRoster_spec hroster
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true,
      inNats_iff, Option.isSome_iff_exists] at he
    obtain ⟨⟨⟨hne, hp⟩, hy⟩, self⟩ := he
    refine ⟨ha, hb, hl, .inr (.inl ⟨y, self.imp strictVote_spec And.left, hc,
      strictPrimary_spec hp, strictAux_spec hy, ?_, h0, h1, ?_, maskOfList hm ?_, ?_, incl⟩)⟩
    · intro heq
      change x = y at heq
      subst y
      rw [isVoteFor_iff.2 rfl] at hne
      cases hne
    · refine ⟨_, hw, fun _ hi => (List.mem_filter.mp hi).1, fun i hi => ?_⟩
      have ht := (List.mem_filter.mp hi).2
      rw [Bool.and_eq_true, decide_eq_true_iff, inNats_iff] at ht
      exact ⟨ht.1, strictVote_spec ht.2⟩
    · intro i hi
      exact (List.mem_cons.mp hi).imp_right strictVote_spec
    · rcases extra with ⟨d, hd, ⟨hn, hq2⟩, hm2⟩ | hpair
      swap
      · exact .inr (pairFits_spec hpair)
      have hdv := strictVote_spec hd
      have hd1 : d ≠ 1 := by intro he; exact hn (he.symm ▸ h1)
      refine .inl ⟨d, (Fast.mem_voters.mp hd).1, hdv, hn, (strictRoster_spec hq2).1, maskOfList hm2 ?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hit
      · exact ⟨hd1, .inr hdv⟩
      obtain ⟨hmem, hni⟩ := List.mem_filter.mp hit
      exact ⟨of_decide_eq_true hni, .inl (strictVote_spec hmem)⟩
  cases h

variable [ConsensusValSerial] in
private theorem doubleCommit_spec {nid : ℕ} {F : Fast} {b : Ballot}
    (h : F.doubleCommit nid = some b) :
    IsQuorum b.1 ∧ b.1 ⊆ participants ∧ b.1.length ≤ participants.length ∧
      F.StrongLocal nid b := by
  unfold Fast.doubleCommit at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true] at hc
    split at h
    · exact doubleTry_spec hc.1.1.1.1 h
    cases h
  cases h

variable [ConsensusValSerial] in
private theorem initialCommit_spec {nid : ℕ} {F : Fast} {b : Ballot}
    (h : F.initialCommit nid = some b) :
    IsQuorum b.1 ∧ b.1 ⊆ participants ∧ b.1.length ≤ participants.length ∧
      (F.StrongLocal nid b ∨ F.StrictSwitch nid b) := by
  unfold Fast.initialCommit at h
  split at h
  · split at h
    · next hb =>
      cases h
      obtain ⟨x, _, hx⟩ := List.exists_of_findSome?_eq_some hb
      obtain ⟨q, m, l, proof⟩ := strictFor_spec hx
      exact ⟨q, m, l, proof.imp_left Or.inl⟩
    · obtain ⟨q, m, l, proof⟩ := doubleCommit_spec h
      exact ⟨q, m, l, .inl proof⟩
  cases h

variable [ConsensusValSerial] in
private theorem reserveCommit_spec {nid : ℕ} {F : Fast} {b : Ballot}
    (h : F.reserveCommit nid = some b) :
    IsQuorum b.1 ∧ b.1 ⊆ participants ∧ b.1.length ≤ participants.length ∧
      F.StrongLocal nid b := by
  unfold Fast.reserveCommit at h
  split at h
  · cases h
  split at h
  · obtain ⟨q, found, he⟩ := Option.map_eq_some_iff.mp h
    subst b
    have cond := List.find?_some found
    have ok := of_decide_eq_true cond
    obtain ⟨member, hq, _, self, had, anchor, ack, weak, mask⟩ := ok
    obtain ⟨h1, h2, h3⟩ := strictRoster_spec hq
    rw [isWeakQuorumB_eq, decide_eq_true_iff] at weak
    refine ⟨h1, h2, h3, .inr (.inr ⟨member, self, had, anchor, ack,
      ⟨_, weak, fun _ hi => (List.mem_filter.mp hi).1, ?_⟩, maskOfList mask ?_⟩)⟩
    · intro i hi
      exact strictVote_spec ((inNats_iff _ _).1 (List.mem_filter.mp hi).2)
    · intro i hi
      exact (List.mem_cons.mp hi).imp_right strictVote_spec
  · cases h

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.strictCommit_spec {nid : ℕ} {F : Fast} {b : Ballot}
    (h : F.strictCommit nid = some b) :
    IsQuorum b.1 ∧ b.1 ⊆ participants ∧ b.1.length ≤ participants.length ∧
      (F.StrongLocal nid b ∨ F.StrictSwitch nid b) := by
  unfold Fast.strictCommit at h
  split at h
  · next hb =>
    cases h
    exact initialCommit_spec hb
  · obtain ⟨q, m, l, proof⟩ := reserveCommit_spec h
    exact ⟨q, m, l, .inl proof⟩

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.commit_spec {nid : ℕ} {F : Fast} {b : Ballot}
    (hn7 : participants.length ≠ 7) (h : F.commit nid = some b) :
    IsQuorum b.1 ∧
      (F.CrossLocal nid b ∨
        ((nid ∈ b.1 ∨ ∃ r, F.grp.row = some r) ∧ b.1.length ≤ participants.length ∧
          ∀ j ∈ b.1, (j, some b.2) ∈ F.voteMsgs) ∨
        (((∃ e ∈ F.grp.rowMsgs, e.2.1 = b.1) ∨ (∃ j ∈ F.grp.flexibleStubs, b.1 ∈ ekrCands j)) ∧
          F.certifiesFor nid b.1 b.2 = true)) := by
  rw [Fast.commit, if_neg hn7] at h
  cases hd : F.directCommit nid with
  | some b' =>
    rw [hd] at h
    cases h
    obtain ⟨hq, hreport⟩ := Fast.directCommit_spec hd
    exact ⟨hq, .inr hreport⟩
  | none =>
    rw [hd] at h
    obtain ⟨hq, hreport⟩ := Fast.crossCommit_spec h
    exact ⟨hq, .inl hreport⟩

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.fix_fields (nid : ℕ) (tro : Bool) (F : Fast) :
    (F.fix nid tro).1 = { F with grp := { F.grp with
      state := (F.fix nid tro).1.grp.state,
      stateSent := (F.fix nid tro).1.grp.stateSent } } := by
  unfold Fast.fix
  split
  · split_ifs <;> rfl
  · rfl
  · split
    · split_ifs <;> rfl
    · split_ifs <;> rfl

variable [ConsensusValSerial] in
/-- A new commit is one that the node can make. -/
theorem _root_.Das.Fast.fix_commit {nid : ℕ} {tro : Bool} {F : Fast} {b : Ballot}
    (h : (F.fix nid tro).1.grp.state = some (some b)) :
    F.grp.state = some (some b) ∨ F.commit nid = some b := by
  unfold Fast.fix at h
  split at h
  · split_ifs at h <;> exact .inl (by simpa [*] using h)
  · exact .inl h
  · split at h
    · next c hc =>
      split_ifs at h <;> first
        | exact .inl h
        | (dsimp only at h; cases h; exact .inr hc)
    · split_ifs at h
      · cases h
      · exact .inl h

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.fix_mono {nid : ℕ} {tro : Bool} {F : Fast} {o : Option Ballot}
    (h : F.grp.state = some o) : (F.fix nid tro).1.grp.state = some o := by
  unfold Fast.fix
  cases o with
  | none => rw [h]; exact h
  | some b =>
    rw [h]
    split_ifs <;> simpa using h

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.fix_stateSent_mono {nid : ℕ} {tro : Bool} {F : Fast}
    (h : F.grp.stateSent = true) : (F.fix nid tro).1.grp.stateSent = true := by
  unfold Fast.fix
  split
  · split_ifs <;> simp [h]
  · exact h
  · split
    · next b _ =>
      split_ifs with hc hd
      · simp [h] at hc
      · simp [h] at hc
      · rfl
    · split_ifs <;> simp [h]

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.fix_tro {nid : ℕ} {F : Fast} :
    (F.fix nid true).1.grp.state ≠ none ∧
      ((F.grp.state = some none → F.grp.stateSent = true) → (F.fix nid true).1.grp.stateSent = true) := by
  unfold Fast.fix
  split
  · next b h0 =>
    split_ifs with hc
    · exact ⟨by simp [h0], fun _ => rfl⟩
    · refine ⟨by simp [h0], fun _ => ?_⟩
      simp at hc
      exact hc
  · next h0 => exact ⟨by simp [h0], fun h => h h0⟩
  · split
    · simp
    · simp

theorem _root_.Das.Fast.relayReady_spec {nid : ℕ} {F : Fast} {x : ConsensusVal}
    (_h : F.relayReady nid x = true) : F.RelayReady nid x :=
  trivial

theorem _root_.Das.Fast.relay_spec {F : Fast} {v : ConsensusVal}
    (h : F.relay = some v) : F.Relayed v := by
  cases h

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.mem_fix {nid : ℕ} {tro : Bool} {F : Fast} {p : ByteString}
    (h : p ∈ (F.fix nid tro).2) :
    (∃ o, (F.fix nid tro).1.grp.state = some o ∧ (F.fix nid tro).1.grp.stateSent = true ∧ p = encodeState o) ∨
      ∃ b, (F.fix nid tro).1.grp.state = some (some b) ∧
        (p = encodeAck b.1 ∨
          ((∃ r, (F.fix nid tro).1.grp.row = some r ∧ r.1 = b.1) ∨
            (F.fix nid tro).1.vote = some (some b.2) ∧ F.RelayReady nid b.2) ∧ p = encodeRowAckFor nid) := by
  unfold Fast.fix at h ⊢
  split at h
  · next b hb =>
    split_ifs at h ⊢
    · exact .inl ⟨some b, by simpa using hb, rfl, List.mem_singleton.1 h⟩
    · simp at h
  · simp at h
  · split at h
    · next b _ =>
      cases hcond : (!tro && !F.grp.stateSent) with
      | true =>
        simp only [hcond, ↓reduceIte] at h ⊢
        cases hdef : F.deferVoteCommit nid b with
        | true => simp [hdef] at h
        | false =>
          simp only [hdef, Bool.false_eq_true, ↓reduceIte] at h ⊢
          right
          refine ⟨b, rfl, ?_⟩
          rw [List.mem_singleton.1 h]
          cases hr : F.grp.row with
          | none =>
            dsimp only
            split_ifs with hv
            · obtain ⟨hv, he⟩ := (Bool.and_eq_true _ _).mp hv
              exact .inr ⟨.inr ⟨hasVotedFor_iff.1 hv, Fast.relayReady_spec he⟩, rfl⟩
            · exact .inl rfl
          | some r =>
            dsimp only
            split_ifs with heq
            · exact .inr ⟨.inl ⟨r, rfl, of_decide_eq_true heq⟩, rfl⟩
            · exact .inl rfl
      | false =>
        rw [if_neg (by simp [hcond])] at h ⊢
        exact .inl ⟨some b, rfl, rfl, List.mem_singleton.1 h⟩
    · split_ifs at h ⊢
      · exact .inl ⟨none, rfl, rfl, List.mem_singleton.1 h⟩
      · simp at h

variable [ConsensusValSerial] in
/-- A newly broadcast full state is sent. -/
theorem _root_.Das.Fast.fix_new {nid : ℕ} {tro : Bool} {F : Fast} {o : Option Ballot}
    (h : (F.fix nid tro).1.grp.state = some o) (hs : (F.fix nid tro).1.grp.stateSent = true) :
    (F.grp.state = some o ∧ F.grp.stateSent = true) ∨ encodeState o ∈ (F.fix nid tro).2 := by
  unfold Fast.fix at h hs ⊢
  cases hg : F.grp.state with
  | some x =>
    cases x with
    | some b =>
      simp only [hg] at h hs ⊢
      split_ifs at h hs ⊢ with hc
      · cases h
        exact .inr (List.mem_singleton_self _)
      · exact .inl ⟨by simpa [hg] using h, hs⟩
    | none =>
      simp only [hg] at h hs ⊢
      exact .inl ⟨by simpa [hg] using h, hs⟩
  | none =>
    simp only [hg] at h hs ⊢
    cases hc : F.commit nid with
    | some b =>
      simp only [hc] at h hs ⊢
      split_ifs at h hs ⊢ with hcond hdef
      · simp [hg] at h
      · cases h
        exact .inr (List.mem_singleton_self _)
    | none =>
      simp only [hc] at h hs ⊢
      split_ifs at h hs ⊢ with htro
      · cases h
        exact .inr (List.mem_singleton_self _)
      · simp [hg] at h

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Group.recvOwnRowRaw_fields (src : ℕ) (b : FullRow) (G : Group) :
    (G.recvOwnRowRaw src b).row = G.row ∧ (G.recvOwnRowRaw src b).state = G.state ∧
    (G.recvOwnRowRaw src b).stateSent = G.stateSent ∧
    (G.recvOwnRowRaw src b).rowMsgs = G.rowMsgs ∧
    (G.recvOwnRowRaw src b).stateMsgs = G.stateMsgs ∧
    (G.recvOwnRowRaw src b).ackMsgs = G.ackMsgs ∧
    (G.recvOwnRowRaw src b).rowAckMsgs = G.rowAckMsgs ∧
    G.ownRowMsgs ⊆ (G.recvOwnRowRaw src b).ownRowMsgs ∧
    ∀ e ∈ (G.recvOwnRowRaw src b).ownRowMsgs, e ∈ G.ownRowMsgs ∨ e = (src, b) := by
  unfold Group.recvOwnRowRaw
  split_ifs
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.subset_append_left _ _, fun _ h =>
      (List.mem_append.1 h).imp id List.mem_singleton.1⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Group.recvRowAck_fields (src : ℕ) (G : Group) :
    (G.recvRowAck src).row = G.row ∧ (G.recvRowAck src).state = G.state ∧
    (G.recvRowAck src).stateSent = G.stateSent ∧
    (G.recvRowAck src).ownRowMsgs = G.ownRowMsgs ∧
    (G.recvRowAck src).rowMsgs = G.rowMsgs ∧ (G.recvRowAck src).stateMsgs = G.stateMsgs ∧
    G.rowAckMsgs ⊆ (G.recvRowAck src).rowAckMsgs ∧
    (∀ j ∈ (G.recvRowAck src).rowAckMsgs, j ∈ G.rowAckMsgs ∨ j = src) ∧
    G.ackMsgs ⊆ (G.recvRowAck src).ackMsgs ∧
    ∀ e ∈ (G.recvRowAck src).ackMsgs, e ∈ G.ackMsgs ∨ ∃ b, (src, b) ∈ G.rowMsgs ∧ e = (src, b.1) := by
  have h1 : ∀ (G' : Group),
      G'.rowAckMsgs = (if inNats src G.rowAckMsgs then G.rowAckMsgs else G.rowAckMsgs ++ [src]) →
      G.rowAckMsgs ⊆ G'.rowAckMsgs ∧ ∀ j ∈ G'.rowAckMsgs, j ∈ G.rowAckMsgs ∨ j = src := by
    intro G' hG'
    rw [hG']
    split_ifs
    · exact ⟨List.Subset.refl _, fun _ h => .inl h⟩
    · exact ⟨List.subset_append_left _ _, fun _ h => (List.mem_append.1 h).imp id List.mem_singleton.1⟩
  have hA : ∀ (S : List ℕ) (G' : Group),
      (G'.recvAck src S).row = G'.row ∧ (G'.recvAck src S).state = G'.state ∧
      (G'.recvAck src S).stateSent = G'.stateSent ∧ (G'.recvAck src S).ownRowMsgs = G'.ownRowMsgs ∧
      (G'.recvAck src S).rowMsgs = G'.rowMsgs ∧ (G'.recvAck src S).stateMsgs = G'.stateMsgs ∧
      (G'.recvAck src S).rowAckMsgs = G'.rowAckMsgs ∧
      G'.ackMsgs ⊆ (G'.recvAck src S).ackMsgs ∧
      ∀ e ∈ (G'.recvAck src S).ackMsgs, e ∈ G'.ackMsgs ∨ e = (src, S) := by
    intro S G'; unfold Group.recvAck; split_ifs
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.subset_append_left _ _, fun _ h =>
        (List.mem_append.1 h).imp id List.mem_singleton.1⟩
  unfold Group.recvRowAck
  dsimp only
  set G1 := if inNats src G.rowAckMsgs then G else { G with rowAckMsgs := G.rowAckMsgs ++ [src] }
  have hG1 : G1.row = G.row ∧ G1.state = G.state ∧ G1.stateSent = G.stateSent ∧
      G1.ownRowMsgs = G.ownRowMsgs ∧ G1.rowMsgs = G.rowMsgs ∧ G1.stateMsgs = G.stateMsgs ∧
      G1.ackMsgs = G.ackMsgs ∧
      G1.rowAckMsgs = (if inNats src G.rowAckMsgs then G.rowAckMsgs else G.rowAckMsgs ++ [src]) := by
    dsimp only [G1]; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases hf : G1.rowMsgs.find? fun m => decide (m.1 = src) with
  | none =>
    obtain ⟨hs1, hs2⟩ := h1 G1 hG1.2.2.2.2.2.2.2
    exact ⟨hG1.1, hG1.2.1, hG1.2.2.1, hG1.2.2.2.1, hG1.2.2.2.2.1, hG1.2.2.2.2.2.1,
      hs1, hs2, by rw [hG1.2.2.2.2.2.2.1], fun _ h => .inl (hG1.2.2.2.2.2.2.1 ▸ h)⟩
  | some p =>
    have hp1 : p.1 = src := by have := List.find?_some hf; simpa using this
    have hpm : (src, p.2) ∈ G.rowMsgs := hG1.2.2.2.2.1 ▸ (hp1 ▸ List.mem_of_find?_eq_some hf)
    have hAG := hA p.2.1 G1
    obtain ⟨hs1, hs2⟩ := h1 _ (hAG.2.2.2.2.2.2.1.trans hG1.2.2.2.2.2.2.2)
    refine ⟨hAG.1.trans hG1.1, hAG.2.1.trans hG1.2.1, hAG.2.2.1.trans hG1.2.2.1,
      hAG.2.2.2.1.trans hG1.2.2.2.1, hAG.2.2.2.2.1.trans hG1.2.2.2.2.1,
      hAG.2.2.2.2.2.1.trans hG1.2.2.2.2.2.1, hs1, hs2,
      fun x hx => hAG.2.2.2.2.2.2.2.1 (hG1.2.2.2.2.2.2.1.symm ▸ hx), fun e he => ?_⟩
    rcases hAG.2.2.2.2.2.2.2.2 e he with he | rfl
    · exact .inl (hG1.2.2.2.2.2.2.1 ▸ he)
    · exact .inr ⟨p.2, hpm, rfl⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Group.recv_fields (src : ℕ) (G : Group) :
    (∀ b, (G.recvRow src b).row = G.row ∧ (G.recvRow src b).state = G.state ∧
      (G.recvRow src b).stateSent = G.stateSent ∧
      (G.recvRow src b).ownRowMsgs = G.ownRowMsgs ∧
      (G.recvRow src b).stateMsgs = G.stateMsgs ∧
      (G.recvRow src b).rowAckMsgs = G.rowAckMsgs ∧
      G.rowMsgs ⊆ (G.recvRow src b).rowMsgs ∧
      (∀ e ∈ (G.recvRow src b).rowMsgs, e ∈ G.rowMsgs ∨ e = (src, b)) ∧
      G.ackMsgs ⊆ (G.recvRow src b).ackMsgs ∧
      ∀ e ∈ (G.recvRow src b).ackMsgs, e ∈ G.ackMsgs ∨ (src ∈ G.rowAckMsgs ∧ e = (src, b.1))) ∧
    (∀ o, (G.recvState src o).row = G.row ∧ (G.recvState src o).state = G.state ∧
      (G.recvState src o).stateSent = G.stateSent ∧
      (G.recvState src o).ownRowMsgs = G.ownRowMsgs ∧
      (G.recvState src o).rowMsgs = G.rowMsgs ∧ (G.recvState src o).ackMsgs = G.ackMsgs ∧
      (G.recvState src o).rowAckMsgs = G.rowAckMsgs ∧
      G.stateMsgs ⊆ (G.recvState src o).stateMsgs ∧
      ∀ e ∈ (G.recvState src o).stateMsgs, e ∈ G.stateMsgs ∨ e = (src, o)) ∧
    ∀ S, (G.recvAck src S).row = G.row ∧ (G.recvAck src S).state = G.state ∧
      (G.recvAck src S).stateSent = G.stateSent ∧
      (G.recvAck src S).ownRowMsgs = G.ownRowMsgs ∧
      (G.recvAck src S).rowMsgs = G.rowMsgs ∧ (G.recvAck src S).stateMsgs = G.stateMsgs ∧
      (G.recvAck src S).rowAckMsgs = G.rowAckMsgs ∧
      G.ackMsgs ⊆ (G.recvAck src S).ackMsgs ∧
      ∀ e ∈ (G.recvAck src S).ackMsgs, e ∈ G.ackMsgs ∨ e = (src, S) := by
  refine ⟨fun b => ?_, fun o => ?_, fun S => ?_⟩
  · unfold Group.recvRow
    dsimp only
    split_ifs with h1 h2
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h,
        List.Subset.refl _, fun _ h => .inl h⟩
    · unfold Group.recvAck
      split_ifs
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, List.subset_append_left _ _,
          fun _ h => (List.mem_append.1 h).imp id List.mem_singleton.1,
          List.Subset.refl _, fun _ h => .inl h⟩
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, List.subset_append_left _ _,
          fun _ h => (List.mem_append.1 h).imp id List.mem_singleton.1,
          List.subset_append_left _ _, fun _ h =>
            (List.mem_append.1 h).imp id fun he => ⟨(inNats_iff _ _).1 h2, List.mem_singleton.1 he⟩⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, List.subset_append_left _ _,
        fun _ h => (List.mem_append.1 h).imp id List.mem_singleton.1,
        List.Subset.refl _, fun _ h => .inl h⟩
  · unfold Group.recvState
    split_ifs
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.subset_append_left _ _, fun _ h =>
        (List.mem_append.1 h).imp id List.mem_singleton.1⟩
  · unfold Group.recvAck
    split_ifs
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.subset_append_left _ _, fun _ h =>
        (List.mem_append.1 h).imp id List.mem_singleton.1⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Group.recvEkrStub_fields (src : ℕ) (G : Group) :
    (G.recvEkrStub src).row = G.row ∧ (G.recvEkrStub src).state = G.state ∧
    (G.recvEkrStub src).stateSent = G.stateSent ∧
    (G.recvEkrStub src).ownRowMsgs = G.ownRowMsgs ∧
    (G.recvEkrStub src).rowMsgs = G.rowMsgs ∧ (G.recvEkrStub src).stateMsgs = G.stateMsgs ∧
    (G.recvEkrStub src).ackMsgs = G.ackMsgs ∧ (G.recvEkrStub src).rowAckMsgs = G.rowAckMsgs ∧
    G.ekrStubMsgs ⊆ (G.recvEkrStub src).ekrStubMsgs ∧
    ∀ j ∈ (G.recvEkrStub src).ekrStubMsgs, j ∈ G.ekrStubMsgs ∨ j = src := by
  unfold Group.recvEkrStub
  split_ifs
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.subset_append_left _ _, fun _ h =>
      (List.mem_append.1 h).imp id List.mem_singleton.1⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Group.recv_ekrStubMsgs (src : ℕ) (G : Group) :
    (∀ b, (G.recvRow src b).ekrStubMsgs = G.ekrStubMsgs) ∧
    (∀ o, (G.recvState src o).ekrStubMsgs = G.ekrStubMsgs) ∧
    (∀ S, (G.recvAck src S).ekrStubMsgs = G.ekrStubMsgs) ∧
    (∀ b, (G.recvOwnRowRaw src b).ekrStubMsgs = G.ekrStubMsgs) ∧
    (G.recvRowAck src).ekrStubMsgs = G.ekrStubMsgs := by
  have hA : ∀ (S : List ℕ) (G' : Group), (G'.recvAck src S).ekrStubMsgs = G'.ekrStubMsgs := by
    intro S G'; unfold Group.recvAck; split_ifs <;> rfl
  refine ⟨fun b => ?_, fun o => ?_, fun S => hA S G, fun b => ?_, ?_⟩
  · unfold Group.recvRow; dsimp only; split_ifs
    · rfl
    · exact hA _ _
    · rfl
  · unfold Group.recvState; split_ifs <;> rfl
  · unfold Group.recvOwnRowRaw; split_ifs <;> rfl
  · unfold Group.recvRowAck; dsimp only
    set G1 := if inNats src G.rowAckMsgs then G else { G with rowAckMsgs := G.rowAckMsgs ++ [src] }
    have hG1 : G1.ekrStubMsgs = G.ekrStubMsgs := by dsimp only [G1]; split_ifs <;> rfl
    cases G1.rowMsgs.find? fun m => decide (m.1 = src) with
    | none => exact hG1
    | some p => exact (hA p.2.1 G1).trans hG1

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.HintKeep.attach {F G : Fast} (h : F.HintKeep G)
    (l : List (ℕ × Option ConsensusVal)) (e : Endorsements) :
    F.HintKeep { G with voteMsgs := l ++ G.voteMsgs, endorsements := e } := by
  have hs : F.voteMsgs ⊆ l ++ G.voteMsgs := fun _ hx => List.mem_append_right _ (h.voteSub hx)
  cases h
  constructor <;> assumption

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Handling a message changes the state of the group decision only by `recvRow`, `recvOwnRow`,
`recvInput` resolving an own-row, `recvState`, `recvAck`, `recvHints`, `recvRowAck`, and `recvEkrStub`. -/
theorem handleMsg_grp (msg : Message) (s : Node) :
    (s.handleMsg msg).fast.grp = s.fast.grp ∨
    (∃ b, decodeRow participants.length msg.2 = some b ∧
      (s.handleMsg msg).fast.grp = s.fast.grp.recvRow msg.1 b) ∨
    (∃ v b, decodeInputMsg msg.2 = some v ∧
      (msg.1, b) ∈ s.fast.grp.ownRowMsgs ∧
      (s.handleMsg msg).fast.grp = s.fast.grp.recvRow msg.1 (b.1, .full (v :: b.2))) ∨
    (∃ b, decodeOwnRow participants.length msg.2 = some b ∧
      (s.handleMsg msg).fast.grp = (s.fast.recvOwnRow msg.1 b).grp) ∨
    (msg.2 = [253, 8] ∧ (s.handleMsg msg).fast.grp = s.fast.grp.recvState msg.1 none) ∨
    (∃ b, decodeBallot participants.length msg.2 = some b ∧
      (s.handleMsg msg).fast.grp = s.fast.grp.recvState msg.1 (some b)) ∨
    (∃ S, decodeAck participants.length msg.2 = some S ∧
      (s.handleMsg msg).fast.grp = s.fast.grp.recvAck msg.1 S) ∨
    (Fast.HintKeep { s.fast with lock := s.fast.lock.recv participants.length msg.1 msg.2 }
        (s.handleMsg msg).fast ∧
      ∀ e ∈ (s.handleMsg msg).fast.grp.rowMsgs, e ∈ s.fast.grp.rowMsgs ∨
        Fast.HintRowOf msg.1 (s.handleMsg msg).fast e) ∨
    (isRowAck msg.1 msg.2 = true ∧ (s.handleMsg msg).fast.grp = s.fast.grp.recvRowAck msg.1) ∨
    (isZeroStubRow msg.1 = true ∧ msg.2 = [] ∧ 5 ≤ participants.length ∧
      (s.handleMsg msg).fast.grp = s.fast.grp.recvRow msg.1 (zeroRow msg.1)) := by
  have hV : ∀ (src : ℕ) (o : Option ConsensusVal) (F : Fast),
      (F.recvVote src o).grp = F.grp := fun src o F => by
    unfold Fast.recvVote
    split_ifs <;> rfl
  obtain ⟨src, p⟩ := msg
  unfold Node.handleMsg Node.ordinaryMsg
  split
  · exact .inl rfl
  · simp only [Fast.recv]
    split
    · split_ifs with hs0 hzv hzs h5
      · exact .inl (Fast.recvVotePreNom_fields _ _).2.2.2.2.2.2.1
      · exact .inl (Fast.recvVoteOwn_fields _ _).2.2.2.2.2.1
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨hzs, rfl, of_decide_eq_true h5, rfl⟩))))))))
      · exact .inl rfl
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by simp [isRowAck, hs0, hzv, hzs], rfl⟩))))))))
    · split
      · next hb =>
        subst hb
        split
        · next q _ =>
          split
          · next v hv =>
            unfold Fast.recvInput
            dsimp only
            split_ifs with hin hdup hvo
            · exact .inl rfl
            · exact .inl rfl
            · rw [hV]
              dsimp only
              cases hf : s.fast.grp.ownRowMsgs.find? (fun m => decide (m.1 = src)) with
              | none => exact .inl rfl
              | some e =>
                have hmem := List.mem_of_find?_eq_some hf
                have heq : e.1 = src := by have := List.find?_some hf; simpa using this
                exact .inr (.inr (.inl ⟨v, e.2, by simp [decodeInputMsg, hv], heq ▸ hmem, rfl⟩))
            · dsimp only
              cases hf : s.fast.grp.ownRowMsgs.find? (fun m => decide (m.1 = src)) with
              | none => exact .inl rfl
              | some e =>
                have hmem := List.mem_of_find?_eq_some hf
                have heq : e.1 = src := by have := List.find?_some hf; simpa using this
                exact .inr (.inr (.inl ⟨v, e.2, by simp [decodeInputMsg, hv], heq ▸ hmem, rfl⟩))
          · exact .inl rfl
        · exact .inl rfl
        · exact .inl (hV _ _ _)
        · split
          · exact .inl (hV _ _ _)
          · exact .inl rfl
        · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
        · split
          · next b hb => exact .inr (.inl ⟨b, hb, rfl⟩)
          · split
            · next b hb => exact .inr (.inr (.inr (.inr (.inr (.inl ⟨b, hb, rfl⟩)))))
            · split
              · next S hS => exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨S, hS, rfl⟩))))))
              · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨(Fast.recvHints_spec _ _ _ _).1.attach _ _, (Fast.recvHints_spec _ _ _ _).2.2.2.2.2.1⟩)))))))
      · next b bs _ hb =>
        split
        · exact .inl (hV _ _ _)
        · split
          · exact .inl (Fast.recvVoteOwn_fields _ _).2.2.2.2.2.1
          · split
            · next b hb' => exact .inr (.inl ⟨b, hb', rfl⟩)
            · split
              · next b hb' => exact .inr (.inr (.inr (.inl ⟨b, hb', rfl⟩)))
              · split
                · next b' hb' => exact .inr (.inr (.inr (.inr (.inr (.inl ⟨b', hb', rfl⟩)))))
                · next _ hballot =>
                  split
                  · next S hS => exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨S, hS, rfl⟩))))))
                  · split_ifs with h254 h248
                    · rw [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h254
                      rcases h254 with ⟨rfl, rfl⟩
                      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by simp [isRowAck], rfl⟩))))))))
                    · rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq,
                        decide_eq_true_eq] at h248
                      rcases h248 with ⟨rfl | rfl, hlen⟩ <;>
                      · split
                        · next v hv =>
                          rw [(Fast.recvInputTag_eq_fields _ _ _ _).2.2.2.2.2.2.2.1]
                          unfold Fast.recvInput
                          dsimp only
                          split_ifs with hin hdup hvo
                          · exact .inl rfl
                          · exact .inl rfl
                          · rw [hV]
                            dsimp only
                            cases hf : s.fast.grp.ownRowMsgs.find? (fun m => decide (m.1 = src)) with
                            | none => exact .inl rfl
                            | some e =>
                              have hmem := List.mem_of_find?_eq_some hf
                              have heq : e.1 = src := by have := List.find?_some hf; simpa using this
                              exact .inr (.inr (.inl ⟨v, e.2, by simp [decodeInputMsg, hlen, hv], heq ▸ hmem, rfl⟩))
                          · dsimp only
                            cases hf : s.fast.grp.ownRowMsgs.find? (fun m => decide (m.1 = src)) with
                            | none => exact .inl rfl
                            | some e =>
                              have hmem := List.mem_of_find?_eq_some hf
                              have heq : e.1 = src := by have := List.find?_some hf; simpa using this
                              exact .inr (.inr (.inl ⟨v, e.2, by simp [decodeInputMsg, hlen, hv], heq ▸ hmem, rfl⟩))
                        · exact .inl rfl
                    · have hlock : s.fast.lock.recv participants.length src (b :: bs) = s.fast.lock := by
                        simp [Lock.recv, hb, hballot]
                      have hspec := Fast.recvHints_spec participants.length src (b :: bs) s.fast
                      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by rw [hlock]; exact hspec.1.attach _ _, hspec.2.2.2.2.2.1⟩)))))))

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Handling a row or a state of `src` leaves one recorded. -/
theorem handleMsg_grp_rec (src : ℕ) (s : Node) :
    (∀ b : Row, b.1.length ≤ participants.length →
      ∃ c, (src, c) ∈ (s.handleMsg (src, encodeCast b)).fast.grp.rowMsgs) ∧
    ∀ o : Option Ballot, (∀ b, o = some b → b.1.length ≤ participants.length) →
      ∃ c, (src, c) ∈ (s.handleMsg (src, encodeState o)).fast.grp.stateMsgs := by
  have hC : ∀ b (G : Group), ∃ w, (src, w) ∈ (G.recvRow src b).rowMsgs := fun v L => by
    unfold Group.recvRow
    dsimp only
    split_ifs with h h2
    · rw [inNats_iff] at h
      obtain ⟨⟨a, w⟩, h1', rfl⟩ := List.mem_map.1 h
      exact ⟨w, h1'⟩
    · exact ⟨v, by rw [((Group.recv_fields src _).2.2 _).2.2.2.2.1]; exact List.mem_append_right _ (List.mem_singleton_self _)⟩
    · exact ⟨v, List.mem_append_right _ (List.mem_singleton_self _)⟩
  have hM : ∀ o (G : Group), ∃ w, (src, w) ∈ (G.recvState src o).stateMsgs := fun o L => by
    unfold Group.recvState
    split_ifs with h
    · rw [inNats_iff] at h
      obtain ⟨⟨a, w⟩, h1', rfl⟩ := List.mem_map.1 h
      exact ⟨w, h1'⟩
    · exact ⟨o, List.mem_append_right _ (List.mem_singleton_self _)⟩
  refine ⟨fun b hb => ?_, fun o ho => ?_⟩
  · have h1 : decodeActivated (encodeCast b) = none := decodeActivated_encodeRow b
    have h2 : (s.handleMsg (src, encodeCast b)).fast.grp = s.fast.grp.recvRow src b := by
      simp only [encodeCast] at h1 ⊢
      have hdec := decodeRow_encodeRow hb
      have hv := decodeVoteSome_encodeRow b
      cases hp : encodeRow b with
      | nil => rw [hp] at hdec; simp [decodeRow] at hdec
      | cons c r =>
        rw [hp] at h1 hdec hv
        by_cases hc : c = 253
        · subst hc
          have hne1 : ∀ q, r ≠ 1 :: q := fun q h =>
            encodeRow_ne_253 (sub := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (hp.trans (by rw [h]))
          have hne2 : r ≠ [2] := fun h =>
            encodeRow_ne_253 (sub := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (hp.trans (by rw [h]))
          have hne3 : r ≠ [3] := fun h =>
            encodeRow_ne_253 (sub := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (hp.trans (by rw [h]))
          have hne8 : r ≠ [8] := fun h =>
            encodeRow_ne_253 (sub := 8) (by decide) (by decide) (by decide) (by decide) (by decide) (hp.trans (by rw [h]))
          have hne20 : ∀ q, r ≠ 20 :: q := fun q h =>
            encodeRow_ne_253 (sub := 20) (by decide) (by decide) (by decide) (by decide) (by decide) (hp.trans (by rw [h]))
          cases r with
          | nil => simp [decodeRow] at hdec
          | cons d t =>
            have hd1 : d ≠ 1 := fun e => hne1 t (by rw [e])
            have hd20 : d ≠ 20 := fun e => hne20 t (by rw [e])
            simp [Node.handleMsg, Node.ordinaryMsg, h1, Fast.recv, hd1, hd20, hne2, hne3, hne8, hv, hdec]
        · have hnevo : (c = 126 ∧ r.isEmpty = true) → False := by
            rintro ⟨rfl, hr⟩
            rw [List.isEmpty_iff] at hr
            subst hr
            exact encodeRow_ne_voteOwn b hp
          have hcond : (decide (c = 126) && r.isEmpty) = false := by
            cases hcb : decide (c = 126) && r.isEmpty with
            | false => rfl
            | true =>
              rw [Bool.and_eq_true, decide_eq_true_eq] at hcb
              exact absurd hcb hnevo
          simp [Node.handleMsg, Node.ordinaryMsg, h1, Fast.recv, hc, hv, hcond, hdec]
    rw [h2]
    exact hC b _
  · have h1 : decodeActivated (encodeState o) = none := by
      cases o with
      | none => rfl
      | some b => exact decodeActivated_encodeBallot b
    have h2 : (s.handleMsg (src, encodeState o)).fast.grp = s.fast.grp.recvState src o := by
      cases o with
      | none => simp [Node.handleMsg, Node.ordinaryMsg, encodeState, decodeActivated, Fast.recv]
      | some b =>
        simp only [encodeState] at h1 ⊢
        have hdec := decodeBallot_encodeBallot (ho b rfl)
        have hrow := decodeRow_encodeBallot participants.length b
        have hown := decodeOwnRow_encodeBallot participants.length b
        have hv := decodeVoteSome_encodeBallot b
        cases hp : encodeBallot b with
        | nil => rw [hp] at hdec; simp [decodeBallot] at hdec
        | cons c r =>
          rw [hp] at h1 hdec hrow hown hv
          by_cases hc : c = 253
          · subst hc
            have hne1 : ∀ q, r ≠ 1 :: q := fun q h =>
              encodeBallot_ne_253 (sub := 1) (by decide) (by decide) (hp.trans (by rw [h]))
            have hne2 : r ≠ [2] := fun h =>
              encodeBallot_ne_253 (sub := 2) (by decide) (by decide) (hp.trans (by rw [h]))
            have hne3 : r ≠ [3] := fun h =>
              encodeBallot_ne_253 (sub := 3) (by decide) (by decide) (hp.trans (by rw [h]))
            have hne8 : r ≠ [8] := fun h =>
              encodeBallot_ne_253 (sub := 8) (by decide) (by decide) (hp.trans (by rw [h]))
            have hne20 : ∀ q, r ≠ 20 :: q := fun q h =>
              encodeBallot_ne_253 (sub := 20) (by decide) (by decide) (hp.trans (by rw [h]))
            cases r with
            | nil => simp [decodeBallot] at hdec
            | cons d t =>
              have hd1 : d ≠ 1 := fun e => hne1 t (by rw [e])
              have hd20 : d ≠ 20 := fun e => hne20 t (by rw [e])
              simp [Node.handleMsg, Node.ordinaryMsg, h1, Fast.recv, hd1, hd20, hne2, hne3, hne8, hv, hrow, hdec]
          · have hnevo : (c = 126 ∧ r.isEmpty = true) → False := by
              rintro ⟨rfl, hr⟩
              rw [List.isEmpty_iff] at hr
              subst hr
              exact encodeBallot_ne_voteOwn b hp
            have hcond : (decide (c = 126) && r.isEmpty) = false := by
              cases hcb : decide (c = 126) && r.isEmpty with
              | false => rfl
              | true =>
                rw [Bool.and_eq_true, decide_eq_true_eq] at hcb
                exact absurd hcb hnevo
            simp [Node.handleMsg, Node.ordinaryMsg, h1, Fast.recv, hc, hv, hcond, hrow, hown, hdec]
    rw [h2]
    exact hM o _

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Handling an own-input-omitted row records either a full row or an `ownRowMsgs` entry (and a
full row immediately if an input from `src` is already recorded). -/
theorem handleMsg_ownRow_rec (src : ℕ) (s : Node) (S : List ℕ) (v : ConsensusVal)
    (L : List ConsensusVal) (hS : S.length ≤ participants.length) :
    ((∃ c, (src, c) ∈ (s.handleMsg (src, encodeCastOwn S v L)).fast.grp.rowMsgs) ∨
      ∃ c, (src, c) ∈ (s.handleMsg (src, encodeCastOwn S v L)).fast.grp.ownRowMsgs) ∧
    ((∃ w, (src, w) ∈ s.fast.inMsgs) →
      ∃ c, (src, c) ∈ (s.handleMsg (src, encodeCastOwn S v L)).fast.grp.rowMsgs) := by
  have hC : ∀ b (G : Group), ∃ w, (src, w) ∈ (G.recvRow src b).rowMsgs := fun b G => by
    unfold Group.recvRow
    dsimp only
    split_ifs with h h2
    · rw [inNats_iff] at h
      obtain ⟨⟨a, w⟩, h1', rfl⟩ := List.mem_map.1 h
      exact ⟨w, h1'⟩
    · exact ⟨b, by rw [((Group.recv_fields src _).2.2 _).2.2.2.2.1]; exact List.mem_append_right _ (List.mem_singleton_self _)⟩
    · exact ⟨b, List.mem_append_right _ (List.mem_singleton_self _)⟩
  have hO : ∀ b (G : Group), ∃ w, (src, w) ∈ (G.recvOwnRowRaw src b).ownRowMsgs := fun b G => by
    unfold Group.recvOwnRowRaw
    split_ifs with h
    · rw [inNats_iff] at h
      obtain ⟨⟨a, w⟩, h1', rfl⟩ := List.mem_map.1 h
      exact ⟨w, h1'⟩
    · exact ⟨b, List.mem_append_right _ (List.mem_singleton_self _)⟩
  have h1 : decodeActivated (encodeCastOwn S v L) = none := decodeActivated_encodeCastOwn S v L
  have hv := decodeVoteSome_encodeCastOwn S v L
  rcases encodeCastOwn_decode (v := v) (L := L) hS with ⟨hown, hrow⟩ | ⟨hown, hrow⟩
  · have hgrp : (s.handleMsg (src, encodeCastOwn S v L)).fast.grp =
        (s.fast.recvOwnRow src (S, L)).grp := by
      cases hp : encodeCastOwn S v L with
      | nil => rw [hp] at hown; simp [decodeOwnRow] at hown
      | cons c r =>
        rw [hp] at h1 hv hown hrow
        have hc : c ≠ 253 := by
          rintro rfl
          simp [decodeOwnRow] at hown
        have hcond : (decide (c = 126) && r.isEmpty) = false := by
          cases hcb : decide (c = 126) && r.isEmpty with
          | false => rfl
          | true =>
            rw [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hcb
            rcases hcb with ⟨rfl, rfl⟩
            exact absurd hp (encodeCastOwn_ne_voteOwn S v L)
        simp [Node.handleMsg, Node.ordinaryMsg, h1, Fast.recv, hc, hv, hcond, hrow, hown]
    rw [hgrp]
    have hV_in : (s.fast.recvVote src none).inMsgs = s.fast.inMsgs := Fast.recvVote_inMsgs _ _ _
    have hV_grp : (s.fast.recvVote src none).grp = s.fast.grp := by
      unfold Fast.recvVote; split_ifs <;> rfl
    refine ⟨?_, ?_⟩
    · right
      unfold Fast.recvOwnRow
      dsimp only
      rw [hV_in, hV_grp]
      cases s.fast.inMsgs.find? fun m => decide (m.1 = src) with
      | none => exact hO _ _
      | some e =>
        rw [(Group.recv_fields src _).1 _ |>.2.2.2.1]
        exact hO _ _
    · rintro ⟨w, hw⟩
      unfold Fast.recvOwnRow
      dsimp only
      rw [hV_in, hV_grp]
      cases hf : s.fast.inMsgs.find? fun m => decide (m.1 = src) with
      | none =>
        have := List.find?_eq_none.1 hf (src, w) hw
        simp at this
      | some e => exact hC _ _
  · have hgrp : (s.handleMsg (src, encodeCastOwn S v L)).fast.grp =
        s.fast.grp.recvRow src (S, .full (v :: L)) := by
      cases hp : encodeCastOwn S v L with
      | nil => rw [hp] at hrow; simp [decodeRow] at hrow
      | cons c r =>
        rw [hp] at h1 hv hown hrow
        by_cases hc : c = 253
        · subst hc
          have hne1 : ∀ q, r ≠ 1 :: q := fun q h =>
            encodeCastOwn_ne_253 (sub := 1) (by decide) (by decide) (by decide) (hp.trans (by rw [h]))
          have hne2 : r ≠ [2] := fun h =>
            encodeCastOwn_ne_253 (sub := 2) (by decide) (by decide) (by decide) (hp.trans (by rw [h]))
          have hne3 : r ≠ [3] := fun h =>
            encodeCastOwn_ne_253 (sub := 3) (by decide) (by decide) (by decide) (hp.trans (by rw [h]))
          have hne8 : r ≠ [8] := fun h =>
            encodeCastOwn_ne_253 (sub := 8) (by decide) (by decide) (by decide) (hp.trans (by rw [h]))
          have hne20 : ∀ q, r ≠ 20 :: q := fun q h =>
            encodeCastOwn_ne_253 (sub := 20) (by decide) (by decide) (by decide) (hp.trans (by rw [h]))
          cases r with
          | nil => simp [decodeRow] at hrow
          | cons d t =>
            have hd1 : d ≠ 1 := fun e => hne1 t (by rw [e])
            have hd20 : d ≠ 20 := fun e => hne20 t (by rw [e])
            simp [Node.handleMsg, Node.ordinaryMsg, h1, Fast.recv, hd1, hd20, hne2, hne3, hne8, hv, hrow]
        · have hcond : (decide (c = 126) && r.isEmpty) = false := by
            cases hcb : decide (c = 126) && r.isEmpty with
            | false => rfl
            | true =>
              rw [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hcb
              rcases hcb with ⟨rfl, rfl⟩
              exact absurd hp (encodeCastOwn_ne_voteOwn S v L)
          simp [Node.handleMsg, Node.ordinaryMsg, h1, Fast.recv, hc, hv, hcond, hrow]
    rw [hgrp]
    exact ⟨.inl (hC _ _), fun _ => hC _ _⟩

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Handling an input from `src` when an `ownRowMsgs` entry for `src` is already recorded records
a full row for `src` (provided no input from `src` was recorded yet). -/
theorem handleMsg_input_resolves_ownRow (src : ℕ) (s : Node) (v : ConsensusVal)
    (hno : ¬ ∃ w, (src, w) ∈ s.fast.inMsgs)
    (hown : ∃ b, (src, b) ∈ s.fast.grp.ownRowMsgs) :
    ∃ c, (src, c) ∈ (s.handleMsg (src, encodeInput src v)).fast.grp.rowMsgs := by
  obtain ⟨isFb, hmsg⟩ := handleMsg_decodeInputMsg s (decodeInputMsg_encodeInput src v)
  rw [hmsg, (Fast.recvInputTag_eq_fields _ _ _ _).2.2.2.2.2.2.2.1]
  unfold Fast.recvInput
  dsimp only
  have hni : inNats src (s.fast.inMsgs.map Prod.fst) = false := by
    rw [Bool.eq_false_iff]
    intro hm
    obtain ⟨⟨j, w⟩, hjm, rfl⟩ := List.mem_map.1 ((inNats_iff _ _).1 hm)
    exact hno ⟨w, hjm⟩
  rw [hni]
  simp only [Bool.false_eq_true, ite_false]
  have hV : ∀ (F' : Fast), (F'.recvVote src (some v)).grp = F'.grp := fun F' => by
    unfold Fast.recvVote; split_ifs <;> rfl
  have hgrp : ∀ (g : Group),
      (if inNats src s.fast.voteOwnMsgs then
        ({ s.fast with inMsgs := s.fast.inMsgs ++ [(src, v)], grp := g }).recvVote src (some v)
      else { s.fast with inMsgs := s.fast.inMsgs ++ [(src, v)], grp := g }).grp = g := fun g => by
    split_ifs
    · exact hV _
    · rfl
  rw [hgrp]
  obtain ⟨b, hb⟩ := hown
  cases hf : s.fast.grp.ownRowMsgs.find? fun m => decide (m.1 = src) with
  | none =>
    have := List.find?_eq_none.1 hf (src, b) hb
    simp at this
  | some e =>
    unfold Group.recvRow
    dsimp only
    split_ifs with h h2
    · rw [inNats_iff] at h
      obtain ⟨⟨a, w⟩, h1', rfl⟩ := List.mem_map.1 h
      exact ⟨w, h1'⟩
    · exact ⟨(e.2.1, .full (v :: e.2.2)),
        by rw [((Group.recv_fields src _).2.2 _).2.2.2.2.1]; exact List.mem_append_right _ (List.mem_singleton_self _)⟩
    · exact ⟨(e.2.1, .full (v :: e.2.2)), List.mem_append_right _ (List.mem_singleton_self _)⟩

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- A decoded positive commit records a candidate under the same sender. -/
theorem handleMsg_commit_cand_rec (src : ℕ) (s : Node) (b : Ballot)
    (hb : b.1.length ≤ participants.length) :
    ∃ w, (src, w) ∈ (s.handleMsg (src, encodeState (some b))).fast.lock.candMsgs := by
  have h1 : decodeActivated (encodeState (some b)) = none := decodeActivated_encodeBallot b
  have h2 : (s.handleMsg (src, encodeState (some b))).fast.lock =
      s.fast.lock.recvCand src b.2 := by
    simp only [encodeState] at h1 ⊢
    have hdec := decodeBallot_encodeBallot hb
    have hrow := decodeRow_encodeBallot participants.length b
    have hown := decodeOwnRow_encodeBallot participants.length b
    have hv := decodeVoteSome_encodeBallot b
    cases hp : encodeBallot b with
    | nil => rw [hp] at hdec; simp [decodeBallot] at hdec
    | cons c r =>
      rw [hp] at h1 hdec hrow hown hv
      by_cases hc : c = 253
      · subst hc
        have hne1 : ∀ q, r ≠ 1 :: q := fun q h =>
          encodeBallot_ne_253 (sub := 1) (by decide) (by decide) (hp.trans (by rw [h]))
        have hne2 : r ≠ [2] := fun h =>
          encodeBallot_ne_253 (sub := 2) (by decide) (by decide) (hp.trans (by rw [h]))
        have hne3 : r ≠ [3] := fun h =>
          encodeBallot_ne_253 (sub := 3) (by decide) (by decide) (hp.trans (by rw [h]))
        have hne8 : r ≠ [8] := fun h =>
          encodeBallot_ne_253 (sub := 8) (by decide) (by decide) (hp.trans (by rw [h]))
        have hne20 : ∀ q, r ≠ 20 :: q := fun q h =>
          encodeBallot_ne_253 (sub := 20) (by decide) (by decide) (hp.trans (by rw [h]))
        cases r with
        | nil => simp [decodeBallot] at hdec
        | cons d t =>
          have hd1 : d ≠ 1 := fun e => hne1 t (by rw [e])
          have hd20 : d ≠ 20 := fun e => hne20 t (by rw [e])
          simp [Node.handleMsg, Node.ordinaryMsg, h1, Fast.recv, hd1, hd20, hne2, hne3, hne8, hv, hrow, hdec]
      · have hcond : (decide (c = 126) && r.isEmpty) = false := by
          cases hcb : decide (c = 126) && r.isEmpty with
          | false => rfl
          | true =>
            rw [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hcb
            rcases hcb with ⟨rfl, rfl⟩
            exact absurd hp (encodeBallot_ne_voteOwn b)
        simp [Node.handleMsg, Node.ordinaryMsg, h1, Fast.recv, hc, hv, hcond, hrow, hown, hdec]
  rw [h2]
  unfold Lock.recvCand
  split_ifs with h
  · rw [inNats_iff] at h
    obtain ⟨⟨a, w⟩, h1, rfl⟩ := List.mem_map.1 h
    exact ⟨w, h1⟩
  · exact ⟨b.2, List.mem_append_right _ (List.mem_singleton_self _)⟩

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Handling a row of `src` that refers to its early candidate values leaves a vote recorded. -/
theorem ordinaryMsg_hintRow_rec (src : ℕ) (s : Node) (S : List ℕ) (c : ℕ) (isFinal : Bool)
    (body : RowBody) (hS : nodesOfMask (maskOfNodes S) = S) (hl : S.length ≤ participants.length) :
    ∃ w, (src, w) ∈ (s.ordinaryMsg (src, encodeHintRow src S c isFinal body)).fast.voteMsgs := by
  have h1 : decodeActivated (encodeHintRow src S c isFinal body) = none :=
    decodeActivated_encodeHintRow S c isFinal body
  have hd : ∃ h, decodeHintRow participants.length src (encodeHintRow src S c isFinal body) = some h := by
    obtain ⟨oc, -, -, hdec⟩ := decodeHintRow_encodeHintRow participants.length src S c isFinal body hS
    exact ⟨_, by rw [hdec, if_pos hl]⟩
  obtain ⟨hdec, hd⟩ := hd
  have hdh := decodeHint_encodeHintRow src S c isFinal body
  simp only [Node.handleMsg, Node.ordinaryMsg, h1]
  have hvs := decodeVoteSome_encodeHintRow (src := src) S c isFinal body
  have hrow := decodeRow_encodeHintRow (src := src) participants.length S c isFinal body
  have hown := decodeOwnRow_encodeHintRow (src := src) participants.length S c isFinal body
  have hbal := decodeBallot_encodeHintRow (src := src) participants.length S c isFinal body
  have hack := decodeAck_encodeHintRow (src := src) participants.length S c isFinal body
  have hnevo := encodeHintRow_ne_voteOwn (src := src) S c isFinal body
  rcases encodeHintRow_cases src S c isFinal body with
      ⟨idx, -, hlt, -, -, heq⟩ | ⟨idx, ps, -, hlt, -, -, -, -, heq⟩ | ⟨idx, -, hlt, -, -, heq⟩ |
      ⟨idx, v, -, hlt, -, -, -, heq⟩ | ⟨idx, late, payload, -, hlt, -, -, -, -, heq⟩ |
      ⟨idx, rem, v, payload, -, hlt, -, -, -, hrem, hplen, heq⟩ |
      ⟨k, rem, v, payload, -, -, -, hcode, -, -, -, hplen, -, heq⟩ |
      ⟨k, rem, late, payload, -, -, -, hcode, -, -, -, hplen, heq⟩ |
      ⟨idx, ps, -, hlt, -, -, -, heq⟩ | ⟨late, -, heq⟩ | ⟨ps, -, heq⟩
  · have hne253 : (83 + idx).toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
    have hne126 : (83 + idx).toUInt8 ≠ 126 := toUInt8_ne_const (by omega) (by simp; omega)
    have hne80 : (83 + idx).toUInt8 ≠ 80 := toUInt8_ne_const (by omega) (by simp; omega)
    have hne248 : (83 + idx).toUInt8 ≠ 248 := toUInt8_ne_const (by omega) (by simp; omega)
    have hne247 : (83 + idx).toUInt8 ≠ 247 := toUInt8_ne_const (by omega) (by simp; omega)
    have hr : s.fast.recv participants.length src (encodeHintRow src S c isFinal body) =
        s.fast.recvHints participants.length src (encodeHintRow src S c isFinal body) := by
      rw [heq] at hvs hrow hown hbal hack ⊢
      simp only [Fast.recv, hne253, hne126, hne80, hne248, hne247, hvs, hrow, hown, hbal, hack, ite_false,
        List.isEmpty_nil, decide_false, Bool.false_or, Bool.false_and, Bool.and_false, Bool.false_eq_true]
    rw [hr]; exact Fast.recvHints_vote hdh hd
  · have hne253 : (104 + idx).toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
    have hne126 : (104 + idx).toUInt8 ≠ 126 := toUInt8_ne_const (by omega) (by simp; omega)
    have hne80 : (104 + idx).toUInt8 ≠ 80 := toUInt8_ne_const (by omega) (by simp; omega)
    have hne248 : (104 + idx).toUInt8 ≠ 248 := toUInt8_ne_const (by omega) (by simp; omega)
    have hne247 : (104 + idx).toUInt8 ≠ 247 := toUInt8_ne_const (by omega) (by simp; omega)
    have hr : s.fast.recv participants.length src (encodeHintRow src S c isFinal body) =
        s.fast.recvHints participants.length src (encodeHintRow src S c isFinal body) := by
      rw [heq] at hvs hrow hown hbal hack ⊢
      cases hfl : ps.flatMap id <;> rw [hfl] at hvs hrow hown hbal hack <;>
        simp only [Fast.recv, hne253, hne126, hne80, hne248, hne247, hvs, hrow, hown, hbal, hack, ite_false,
          List.isEmpty_nil, List.isEmpty_cons, decide_false, Bool.false_or, Bool.false_and, Bool.and_false,
          Bool.false_eq_true]
    rw [hr]; exact Fast.recvHints_vote hdh hd
  · have hne253 : idx.toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
    have hne248 : idx.toUInt8 ≠ 248 := toUInt8_ne_const (by omega) (by simp; omega)
    have hne247 : idx.toUInt8 ≠ 247 := toUInt8_ne_const (by omega) (by simp; omega)
    have hr : s.fast.recv participants.length src (encodeHintRow src S c isFinal body) =
        s.fast.recvHints participants.length src (encodeHintRow src S c isFinal body) := by
      rw [heq] at hvs hrow hown hbal hack ⊢
      simp only [Fast.recv, hne253, hne248, hne247, hvs, hrow, hown, hbal, hack, ite_false,
        List.isEmpty_cons, decide_false, Bool.false_or, Bool.false_and, Bool.and_false, Bool.false_eq_true]
    rw [hr]; exact Fast.recvHints_vote hdh hd
  · have hne253 : idx.toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
    have hne248 : idx.toUInt8 ≠ 248 := toUInt8_ne_const (by omega) (by simp; omega)
    have hne247 : idx.toUInt8 ≠ 247 := toUInt8_ne_const (by omega) (by simp; omega)
    have hr : s.fast.recv participants.length src (encodeHintRow src S c isFinal body) =
        s.fast.recvHints participants.length src (encodeHintRow src S c isFinal body) := by
      rw [heq] at hvs hrow hown hbal hack ⊢
      simp only [Fast.recv, hne253, hne248, hne247, hvs, hrow, hown, hbal, hack, ite_false,
        List.isEmpty_cons, decide_false, Bool.false_or, Bool.false_and, Bool.and_false, Bool.false_eq_true]
    rw [hr]; exact Fast.recvHints_vote hdh hd
  · have hne253 : idx.toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
    have hne248 : idx.toUInt8 ≠ 248 := toUInt8_ne_const (by omega) (by simp; omega)
    have hne247 : idx.toUInt8 ≠ 247 := toUInt8_ne_const (by omega) (by simp; omega)
    have hr : s.fast.recv participants.length src (encodeHintRow src S c isFinal body) =
        s.fast.recvHints participants.length src (encodeHintRow src S c isFinal body) := by
      rw [heq] at hvs hrow hown hbal hack ⊢
      simp only [Fast.recv, hne253, hne248, hne247, hvs, hrow, hown, hbal, hack, ite_false,
        List.isEmpty_cons, decide_false, Bool.false_or, Bool.false_and, Bool.and_false, Bool.false_eq_true]
    rw [hr]; exact Fast.recvHints_vote hdh hd
  · have hne253 : (42 + idx * 3 + rem).toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
    have hne248 : (42 + idx * 3 + rem).toUInt8 ≠ 248 := toUInt8_ne_const (by omega) (by simp; omega)
    have hne247 : (42 + idx * 3 + rem).toUInt8 ≠ 247 := toUInt8_ne_const (by omega) (by simp; omega)
    have hne_nil : payload.isEmpty = false :=
      List.isEmpty_eq_false_iff.2 (fun he => by rw [he] at hplen; simp at hplen)
    have hr : s.fast.recv participants.length src (encodeHintRow src S c isFinal body) =
        s.fast.recvHints participants.length src (encodeHintRow src S c isFinal body) := by
      rw [heq] at hvs hrow hown hbal hack ⊢
      simp only [Fast.recv, hne253, hne248, hne247, hvs, hrow, hown, hbal, hack, ite_false,
        hne_nil, decide_false, Bool.false_or, Bool.false_and, Bool.and_false, Bool.false_eq_true]
    rw [hr]; exact Fast.recvHints_vote hdh hd
  · have hlt232 : (packHintRow1Tag (k * hintRow1Mod src + rem)).toNat < 232 := by
      rcases (packHintRow1Tag_spec hcode).2 with hb | hb <;> omega
    have hne253 : packHintRow1Tag (k * hintRow1Mod src + rem) ≠ 253 := fun he => by
      rw [he] at hlt232; simp at hlt232
    have hne248 : packHintRow1Tag (k * hintRow1Mod src + rem) ≠ 248 := fun he => by
      rw [he] at hlt232; simp at hlt232
    have hne247 : packHintRow1Tag (k * hintRow1Mod src + rem) ≠ 247 := fun he => by
      rw [he] at hlt232; simp at hlt232
    have hne_nil : payload.isEmpty = false :=
      List.isEmpty_eq_false_iff.2 (fun he => by rw [he] at hplen; simp at hplen)
    have hr : s.fast.recv participants.length src (encodeHintRow src S c isFinal body) =
        s.fast.recvHints participants.length src (encodeHintRow src S c isFinal body) := by
      rw [heq] at hvs hrow hown hbal hack ⊢
      simp only [Fast.recv, hne253, hne248, hne247, hvs, hrow, hown, hbal, hack, ite_false,
        hne_nil, decide_false, Bool.false_or, Bool.false_and, Bool.and_false, Bool.false_eq_true]
    rw [hr]; exact Fast.recvHints_vote hdh hd
  · have hlt232 : (packHintRow2Tag (k * hintRow2Mod src + rem)).toNat < 232 := by
      rcases (packHintRow2Tag_spec hcode).2 with hb | hb <;> omega
    have hne253 : packHintRow2Tag (k * hintRow2Mod src + rem) ≠ 253 := fun he => by
      rw [he] at hlt232; simp at hlt232
    have hne248 : packHintRow2Tag (k * hintRow2Mod src + rem) ≠ 248 := fun he => by
      rw [he] at hlt232; simp at hlt232
    have hne247 : packHintRow2Tag (k * hintRow2Mod src + rem) ≠ 247 := fun he => by
      rw [he] at hlt232; simp at hlt232
    have hne_nil : payload.isEmpty = false :=
      List.isEmpty_eq_false_iff.2 (by intro he; rw [he] at hplen; simp at hplen)
    have hr : s.fast.recv participants.length src (encodeHintRow src S c isFinal body) =
        s.fast.recvHints participants.length src (encodeHintRow src S c isFinal body) := by
      rw [heq] at hvs hrow hown hbal hack ⊢
      simp only [Fast.recv, hne253, hne248, hne247, hvs, hrow, hown, hbal, hack, ite_false,
        hne_nil, decide_false, Bool.false_or, Bool.false_and, Bool.and_false, Bool.false_eq_true]
    rw [hr]; exact Fast.recvHints_vote hdh hd
  · have hne253 : (21 + idx).toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
    have hne248 : (21 + idx).toUInt8 ≠ 248 := toUInt8_ne_const (by omega) (by simp; omega)
    have hne247 : (21 + idx).toUInt8 ≠ 247 := toUInt8_ne_const (by omega) (by simp; omega)
    have hr : s.fast.recv participants.length src (encodeHintRow src S c isFinal body) =
        s.fast.recvHints participants.length src (encodeHintRow src S c isFinal body) := by
      rw [heq] at hvs hrow hown hbal hack ⊢
      simp only [Fast.recv, hne253, hne248, hne247, hvs, hrow, hown, hbal, hack, ite_false,
        List.isEmpty_cons, decide_false, Bool.false_or, Bool.false_and, Bool.and_false, Bool.false_eq_true]
    rw [hr]; exact Fast.recvHints_vote hdh hd
  · have hr : s.fast.recv participants.length src (encodeHintRow src S c isFinal body) =
        ({ s.fast with lock := s.fast.lock.recv participants.length src (encodeHintRow src S c isFinal body) }).recvHints
          participants.length src (encodeHintRow src S c isFinal body) := by
      rw [heq]; simp [Fast.recv, decodeRow, decodeBallot, decodeAck]
    rw [hr]; exact Fast.recvHints_vote hdh hd
  · have hr : s.fast.recv participants.length src (encodeHintRow src S c isFinal body) =
        ({ s.fast with lock := s.fast.lock.recv participants.length src (encodeHintRow src S c isFinal body) }).recvHints
          participants.length src (encodeHintRow src S c isFinal body) := by
      rw [heq]; simp [Fast.recv, decodeRow, decodeBallot, decodeAck]
    rw [hr]; exact Fast.recvHints_vote hdh hd

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem handleMsg_hintRow_rec (src : ℕ) (s : Node) (S : List ℕ) (c : ℕ) (isFinal : Bool)
    (body : RowBody) (hS : nodesOfMask (maskOfNodes S) = S) (hl : S.length ≤ participants.length) :
    ∃ w, (src, w) ∈ (s.handleMsg (src, encodeHintRow src S c isFinal body)).fast.voteMsgs := by
  obtain ⟨o, ho⟩ := ordinaryMsg_hintRow_rec src s S c isFinal body hS hl
  exact ⟨o, ordinary_votes _ _ ho⟩

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Handling a vote, a row, or an own-input-omitted row of `src` leaves a vote recorded. -/
theorem ordinaryMsg_vote_rec (src : ℕ) (s : Node) :
    (∀ o, ∃ w, (src, w) ∈ (s.ordinaryMsg (src, encodeVote o)).fast.voteMsgs) ∧
    (∀ b : Row, b.1.length ≤ participants.length →
      ∃ w, (src, w) ∈ (s.ordinaryMsg (src, encodeCast b)).fast.voteMsgs) ∧
    ∀ (S : List ℕ) (v : ConsensusVal) (L : List ConsensusVal), S.length ≤ participants.length →
      ∃ w, (src, w) ∈ (s.ordinaryMsg (src, encodeCastOwn S v L)).fast.voteMsgs := by
  have hC : ∀ o (F : Fast), ∃ w, (src, w) ∈ (F.recvVote src o).voteMsgs := fun v F => by
    unfold Fast.recvVote
    split_ifs with h
    · rw [inNats_iff] at h
      obtain ⟨⟨a, w⟩, h1', rfl⟩ := List.mem_map.1 h
      exact ⟨w, h1'⟩
    · exact ⟨v, List.mem_append_right _ (List.mem_singleton_self _)⟩
  refine ⟨fun o => ?_, fun b hb => ?_, fun S v L hS => ?_⟩
  · have h1 : decodeActivated (encodeVote o) = none := by
      cases o with
      | none => rfl
      | some v =>
        rcases encodeVote_some_cases v with ⟨c, r, -, -, hb, h⟩ | ⟨c, r, -, -, -, h⟩ | h <;> rw [h]
        · exact decodeActivated_of_ne (fun hc => by rw [hc] at hb; simp at hb)
        · rfl
        · rfl
    have h2 : (s.ordinaryMsg (src, encodeVote o)).fast.voteMsgs = (s.fast.recvVote src o).voteMsgs := by
      cases o with
      | none => simp [Node.handleMsg, Node.ordinaryMsg, encodeVote, decodeActivated, Fast.recv]
      | some v =>
        have hv := decodeVoteSome_encodeVote_some v
        rcases encodeVote_some_cases v with ⟨c, r, -, -, hb, hp⟩ | ⟨c, r, -, -, -, hp⟩ | hp
        · rw [hp] at h1 hv ⊢
          have hc : c ≠ 253 := fun he => by rw [he] at hb; simp at hb
          simp [Node.handleMsg, Node.ordinaryMsg, h1, Fast.recv, hc, hv]
        · rw [hp] at h1 hv ⊢
          simp [Node.handleMsg, Node.ordinaryMsg, h1, Fast.recv, hv]
        · rw [hp] at h1 ⊢
          simp [Node.handleMsg, Node.ordinaryMsg, h1, Fast.recv, ConsensusValSerial.decode_encode]
    rw [h2]
    exact hC o _
  · have h1 : decodeActivated (encodeCast b) = none := decodeActivated_encodeRow b
    have h2 : (s.ordinaryMsg (src, encodeCast b)).fast.voteMsgs =
        (s.fast.recvVote src none).voteMsgs := by
      simp only [encodeCast] at h1 ⊢
      have hdec := decodeRow_encodeRow hb
      have hv := decodeVoteSome_encodeRow b
      cases hp : encodeRow b with
      | nil => rw [hp] at hdec; simp [decodeRow] at hdec
      | cons c r =>
        rw [hp] at h1 hdec hv
        by_cases hc : c = 253
        · subst hc
          have hne1 : ∀ q, r ≠ 1 :: q := fun q h =>
            encodeRow_ne_253 (sub := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (hp.trans (by rw [h]))
          have hne2 : r ≠ [2] := fun h =>
            encodeRow_ne_253 (sub := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (hp.trans (by rw [h]))
          have hne3 : r ≠ [3] := fun h =>
            encodeRow_ne_253 (sub := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (hp.trans (by rw [h]))
          have hne8 : r ≠ [8] := fun h =>
            encodeRow_ne_253 (sub := 8) (by decide) (by decide) (by decide) (by decide) (by decide) (hp.trans (by rw [h]))
          have hne20 : ∀ q, r ≠ 20 :: q := fun q h =>
            encodeRow_ne_253 (sub := 20) (by decide) (by decide) (by decide) (by decide) (by decide) (hp.trans (by rw [h]))
          cases r with
          | nil => simp [decodeRow] at hdec
          | cons d t =>
            have hd1 : d ≠ 1 := fun e => hne1 t (by rw [e])
            have hd20 : d ≠ 20 := fun e => hne20 t (by rw [e])
            simp [Node.handleMsg, Node.ordinaryMsg, h1, Fast.recv, hd1, hd20, hne2, hne3, hne8, hv, hdec]
        · have hnevo : (c = 126 ∧ r.isEmpty = true) → False := by
            rintro ⟨rfl, hr⟩
            rw [List.isEmpty_iff] at hr
            subst hr
            exact encodeRow_ne_voteOwn b hp
          have hcond : (decide (c = 126) && r.isEmpty) = false := by
            cases hcb : decide (c = 126) && r.isEmpty with
            | false => rfl
            | true =>
              rw [Bool.and_eq_true, decide_eq_true_eq] at hcb
              exact absurd hcb hnevo
          simp [Node.handleMsg, Node.ordinaryMsg, h1, Fast.recv, hc, hv, hcond, hdec]
    rw [h2]
    exact hC none _
  · have h1 : decodeActivated (encodeCastOwn S v L) = none := decodeActivated_encodeCastOwn S v L
    have hv := decodeVoteSome_encodeCastOwn S v L
    have h2 : (s.ordinaryMsg (src, encodeCastOwn S v L)).fast.voteMsgs =
        (s.fast.recvVote src none).voteMsgs := by
      rcases encodeCastOwn_decode (v := v) (L := L) hS with ⟨hown, hrow⟩ | ⟨hown, hrow⟩
      · cases hp : encodeCastOwn S v L with
        | nil => rw [hp] at hown; simp [decodeOwnRow] at hown
        | cons c r =>
          rw [hp] at h1 hv hown hrow
          have hc : c ≠ 253 := by rintro rfl; simp [decodeOwnRow] at hown
          have hcond : (decide (c = 126) && r.isEmpty) = false := by
            cases hcb : decide (c = 126) && r.isEmpty with
            | false => rfl
            | true =>
              rw [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hcb
              rcases hcb with ⟨rfl, rfl⟩
              exact absurd hp (encodeCastOwn_ne_voteOwn S v L)
          simp [Node.handleMsg, Node.ordinaryMsg, h1, Fast.recv, hc, hv, hcond, hrow, hown,
            (Fast.recvOwnRow_fields _ _ _).2.2.2.2.2.2.1]
      · cases hp : encodeCastOwn S v L with
        | nil => rw [hp] at hrow; simp [decodeRow] at hrow
        | cons c r =>
          rw [hp] at h1 hv hown hrow
          by_cases hc : c = 253
          · subst hc
            have hne1 : ∀ q, r ≠ 1 :: q := fun q h =>
              encodeCastOwn_ne_253 (sub := 1) (by decide) (by decide) (by decide) (hp.trans (by rw [h]))
            have hne2 : r ≠ [2] := fun h =>
              encodeCastOwn_ne_253 (sub := 2) (by decide) (by decide) (by decide) (hp.trans (by rw [h]))
            have hne3 : r ≠ [3] := fun h =>
              encodeCastOwn_ne_253 (sub := 3) (by decide) (by decide) (by decide) (hp.trans (by rw [h]))
            have hne8 : r ≠ [8] := fun h =>
              encodeCastOwn_ne_253 (sub := 8) (by decide) (by decide) (by decide) (hp.trans (by rw [h]))
            have hne20 : ∀ q, r ≠ 20 :: q := fun q h =>
              encodeCastOwn_ne_253 (sub := 20) (by decide) (by decide) (by decide) (hp.trans (by rw [h]))
            cases r with
            | nil => simp [decodeRow] at hrow
            | cons d t =>
              have hd1 : d ≠ 1 := fun e => hne1 t (by rw [e])
              have hd20 : d ≠ 20 := fun e => hne20 t (by rw [e])
              simp [Node.handleMsg, Node.ordinaryMsg, h1, Fast.recv, hd1, hd20, hne2, hne3, hne8, hv, hrow]
          · have hcond : (decide (c = 126) && r.isEmpty) = false := by
              cases hcb : decide (c = 126) && r.isEmpty with
              | false => rfl
              | true =>
                rw [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hcb
                rcases hcb with ⟨rfl, rfl⟩
                exact absurd hp (encodeCastOwn_ne_voteOwn S v L)
            simp [Node.handleMsg, Node.ordinaryMsg, h1, Fast.recv, hc, hv, hcond, hrow]
    rw [h2]
    exact hC none _

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem handleMsg_vote_rec (src : ℕ) (s : Node) :
    (∀ o, ∃ w, (src, w) ∈ (s.handleMsg (src, encodeVote o)).fast.voteMsgs) ∧
    (∀ b : Row, b.1.length ≤ participants.length →
      ∃ w, (src, w) ∈ (s.handleMsg (src, encodeCast b)).fast.voteMsgs) ∧
    ∀ (S : List ℕ) (v : ConsensusVal) (L : List ConsensusVal), S.length ≤ participants.length →
      ∃ w, (src, w) ∈ (s.handleMsg (src, encodeCastOwn S v L)).fast.voteMsgs := by
  obtain ⟨hv, hc, ho⟩ := ordinaryMsg_vote_rec src s
  refine ⟨fun o => ?_, fun b h => ?_, fun S v L h => ?_⟩
  · obtain ⟨w, hw⟩ := hv o
    exact ⟨w, ordinary_votes _ _ hw⟩
  · obtain ⟨w, hw⟩ := hc b h
    exact ⟨w, ordinary_votes _ _ hw⟩
  · obtain ⟨w, hw⟩ := ho S v L h
    exact ⟨w, ordinary_votes _ _ hw⟩

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Handling `encodeVoteOwnFor src` records `src` in `voteOwnMsgs`, and immediately records a vote
if an input from `src` is already recorded. -/
theorem ordinaryMsg_voteOwn_rec (src : ℕ) (s : Node) :
    src ∈ (s.ordinaryMsg (src, encodeVoteOwnFor src)).fast.voteOwnMsgs ∧
    ((∃ w, (src, w) ∈ s.fast.inMsgs) →
      ∃ o, (src, o) ∈ (s.ordinaryMsg (src, encodeVoteOwnFor src)).fast.voteMsgs) := by
  have hfast : (s.ordinaryMsg (src, encodeVoteOwnFor src)).fast = s.fast.recvVoteOwn src := by
    unfold encodeVoteOwnFor
    cases hzv : isZeroVoteOwn src with
    | true =>
      have hpn : isZeroPreNom src = false := rfl
      simp [Node.handleMsg, Node.ordinaryMsg, decodeActivated, Fast.recv, hpn, hzv]
    | false =>
      have h1 : decodeActivated [126] = none := rfl
      have hv : decodeVoteSome [126] = none := by simp [decodeVoteSome]
      have h253 : (126 : UInt8) ≠ 253 := by decide
      simp [Node.handleMsg, Node.ordinaryMsg, encodeVoteOwn, h1, Fast.recv, h253, hv]
  rw [hfast]
  refine ⟨(Fast.recvVoteOwn_fields src s.fast).2.2.2.2.2.2.2.2.2.1, ?_⟩
  rintro ⟨w, hw⟩
  unfold Fast.recvVoteOwn
  dsimp only
  have hin : (if inNats src s.fast.voteOwnMsgs then s.fast
      else { s.fast with voteOwnMsgs := s.fast.voteOwnMsgs ++ [src] }).inMsgs = s.fast.inMsgs := by
    split_ifs <;> rfl
  rw [hin]
  cases hf : s.fast.inMsgs.find? fun m => decide (m.1 = src) with
  | none =>
    have := List.find?_eq_none.1 hf (src, w) hw
    simp at this
  | some p =>
    dsimp only
    have hrec : ∀ F' : Fast, ∃ o, (src, o) ∈ (F'.recvVote src (some p.2)).voteMsgs := fun F' => by
      unfold Fast.recvVote
      split_ifs with h
      · rw [inNats_iff] at h
        obtain ⟨⟨a, o⟩, h1', rfl⟩ := List.mem_map.1 h
        exact ⟨o, h1'⟩
      · exact ⟨some p.2, List.mem_append_right _ (List.mem_singleton_self _)⟩
    exact hrec _

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem handleMsg_voteOwn_rec (src : ℕ) (s : Node) :
    src ∈ (s.handleMsg (src, encodeVoteOwnFor src)).fast.voteOwnMsgs ∧
    ((∃ w, (src, w) ∈ s.fast.inMsgs) →
      ∃ o, (src, o) ∈ (s.handleMsg (src, encodeVoteOwnFor src)).fast.voteMsgs) := by
  obtain ⟨he, hv⟩ := ordinaryMsg_voteOwn_rec src s
  refine ⟨he, fun h => ?_⟩
  obtain ⟨o, ho⟩ := hv h
  exact ⟨o, ordinary_votes _ _ ho⟩

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Handling an input from `src` when `src ∈ voteOwnMsgs` records a vote for `src` (provided no
input from `src` was recorded yet). -/
theorem handleMsg_input_resolves_voteOwn (src : ℕ) (s : Node) (v : ConsensusVal)
    (hno : ¬ ∃ w, (src, w) ∈ s.fast.inMsgs)
    (hvo : src ∈ s.fast.voteOwnMsgs) :
    ∃ o, (src, o) ∈ (s.handleMsg (src, encodeInput src v)).fast.voteMsgs := by
  obtain ⟨isFb, hmsg⟩ := handleMsg_decodeInputMsg s (decodeInputMsg_encodeInput src v)
  rw [hmsg, (Fast.recvInputTag_eq_fields _ _ _ _).2.2.2.2.2.1]
  unfold Fast.recvInput
  dsimp only
  have hni : inNats src (s.fast.inMsgs.map Prod.fst) = false := by
    rw [Bool.eq_false_iff]
    intro hm
    obtain ⟨⟨j, w⟩, hjm, rfl⟩ := List.mem_map.1 ((inNats_iff _ _).1 hm)
    exact hno ⟨w, hjm⟩
  have hvi : inNats src s.fast.voteOwnMsgs = true := (inNats_iff _ _).2 hvo
  rw [hni]
  simp only [Bool.false_eq_true, ite_false, hvi, ite_true]
  unfold Fast.recvVote
  split_ifs with h
  · rw [inNats_iff] at h
    obtain ⟨⟨a, o⟩, h1', rfl⟩ := List.mem_map.1 h
    exact ⟨o, h1'⟩
  · exact ⟨some v, List.mem_append_right _ (List.mem_singleton_self _)⟩

/-! #### The send -/

/-- The state of the fast choice of `nid` after the first step of a send. -/
abbrev fixed [ConsensusValSerial] (nid : ℕ) (s : Node) : Fast :=
  (s.fast.fix nid (s.troOutputs.lookup 0).isSome).1

/-- The state of the fast choice in which `nid` casts its vote at a send. -/
abbrev preCast [ConsensusValSerial] (nid : ℕ) (s : Node) : Fast :=
  ((s.fixed nid).sendInput nid s.proposal s.validVotes s.advertisement).1

variable [ConsensusValSerial] in
/-- The vote is cast with the recorded messages, the vote and the row that the node has before the send. -/
theorem preCast_fields (nid : ℕ) (s : Node) :
    (s.preCast nid).vote = s.fast.vote ∧ (s.preCast nid).inMsgs = s.fast.inMsgs ∧
      (s.preCast nid).grp.row = s.fast.grp.row ∧ (s.preCast nid).pingMsgs = s.fast.pingMsgs ∧
      (s.preCast nid).pingSent = s.fast.pingSent ∧ (s.preCast nid).voteMsgs = s.fast.voteMsgs ∧
      (s.preCast nid).grp = { s.fast.grp with
        state := (s.fixed nid).grp.state,
        stateSent := (s.fixed nid).grp.stateSent } ∧
      (s.preCast nid).lock = s.fast.lock := by
  have h := Fast.fix_fields nid (s.troOutputs.lookup 0).isSome s.fast
  unfold preCast
  rw [Fast.sendInput_fields]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [fixed, h]

variable [ConsensusValSerial] in
/-- The early candidate values are kept before the vote is cast. -/
theorem preCast_hint (nid : ℕ) (s : Node) :
    (s.preCast nid).hintOut = s.fast.hintOut ∧ (s.preCast nid).hintSeen = s.fast.hintSeen ∧
      (s.preCast nid).hintCount = s.fast.hintCount ∧
      (s.preCast nid).hintFinalSent = s.fast.hintFinalSent ∧
      (s.preCast nid).hintMsgs = s.fast.hintMsgs ∧
      (s.preCast nid).hintFinalMsgs = s.fast.hintFinalMsgs ∧
      (s.preCast nid).hint0Recv = s.fast.hint0Recv ∧
      (s.preCast nid).hint1Recv = s.fast.hint1Recv ∧
      (s.preCast nid).hintRowMsgs = s.fast.hintRowMsgs ∧
      (s.preCast nid).hintChunkMsgs = s.fast.hintChunkMsgs := by
  have h := Fast.fix_fields nid (s.troOutputs.lookup 0).isSome s.fast
  unfold preCast
  rw [Fast.sendInput_fields]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [fixed, h]

variable [ConsensusValSerial] in
theorem preCast_resent (nid : ℕ) (s : Node) : (s.preCast nid).rowResent = s.fast.rowResent := by
  have h := Fast.fix_fields nid (s.troOutputs.lookup 0).isSome s.fast
  unfold preCast
  rw [Fast.sendInput_fields]
  dsimp only
  rw [fixed, h]

variable [ConsensusValSerial] in
theorem preCast_voteTicks (nid : ℕ) (s : Node) : (s.preCast nid).voteTicks = s.fast.voteTicks := by
  have h := Fast.fix_fields nid (s.troOutputs.lookup 0).isSome s.fast
  unfold preCast
  rw [Fast.sendInput_fields]
  dsimp only
  rw [fixed, h]

variable [ConsensusValSerial] in
/-- The fast choice after a send: the recorded messages are kept, the vote and the row are those of
`castVote`, and the state that of `Fast.fix`. -/
theorem fastSend_fast (nid : ℕ) (s : Node) :
    (s.fastSend nid).1.fast.inMsgs = s.fast.inMsgs ∧
    (s.fastSend nid).1.fast.voteMsgs = s.fast.voteMsgs ∧
    (s.fastSend nid).1.fast.pingMsgs = s.fast.pingMsgs ∧
    (s.fastSend nid).1.fast.vote = ((s.preCast nid).castVote
      nid s.ownReference s.validVotes (s.troOutputs.lookup 0).isSome).1.vote ∧
    (s.fastSend nid).1.fast.grp = { s.fast.grp with
      row := ((s.preCast nid).castVote nid s.ownReference s.validVotes (s.troOutputs.lookup 0).isSome).1.grp.row,
      state := (s.fixed nid).grp.state,
      stateSent := (s.fixed nid).grp.stateSent } := by
  obtain ⟨-, h1, -, h2, -, h3, h4, -⟩ := preCast_fields nid s
  unfold Node.fastSend
  dsimp only
  rw [Fast.sendPing_fields]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩ <;> dsimp only <;> rw [Fast.castVote_fields]
  · exact h1
  · exact h3
  · exact h2
  · dsimp only
    rw [show ((s.fast.fix nid (s.troOutputs.lookup 0).isSome).1.sendInput nid s.proposal s.validVotes s.advertisement).1 =
      s.preCast nid from rfl, h4]

variable [ConsensusValSerial] in
/-- What the node has sent, after a send. -/
theorem fastSend_sent (nid : ℕ) (s : Node) :
    (s.fastSend nid).1.fast.inSent = (s.preCast nid).inSent ∧
    (s.fastSend nid).1.fast.pingSent = (((s.preCast nid).castVote
      nid s.ownReference s.validVotes (s.troOutputs.lookup 0).isSome).1.sendPing s.validVotes).1.pingSent := by
  refine ⟨?_, rfl⟩
  unfold Node.fastSend
  dsimp only
  rw [Fast.sendPing_fields]
  dsimp only
  rw [Fast.castVote_fields]

variable [ConsensusValSerial] in
theorem fastSend_inSent_mono {nid : ℕ} {s : Node} (h : s.fast.inSent = true) :
    (s.fastSend nid).1.fast.inSent = true := by
  rw [(fastSend_sent nid s).1]
  have h1 : (s.fixed nid).inSent = true := by
    unfold fixed
    rw [Fast.fix_fields]
    exact h
  unfold preCast Fast.sendInput
  simp only [h1, ite_true]
  split_ifs
  · rfl
  · exact h1

variable [ConsensusValSerial] in
theorem preSend_ping (nid : ℕ) (s : Node) :
    ((s.preCast nid).castVote nid s.ownReference s.validVotes (s.troOutputs.lookup 0).isSome).1.pingSent =
      s.fast.pingSent ∧
    ((s.preCast nid).castVote nid s.ownReference s.validVotes (s.troOutputs.lookup 0).isSome).1.inMsgs =
      s.fast.inMsgs := by
  rw [Fast.castVote_fields]
  exact ⟨(preCast_fields nid s).2.2.2.2.1, (preCast_fields nid s).2.1⟩

variable [ConsensusValSerial] in
theorem fastSend_pingSent_mono {nid : ℕ} {s : Node} (h : s.fast.pingSent = true) :
    (s.fastSend nid).1.fast.pingSent = true := by
  rw [(fastSend_sent nid s).2]
  exact Fast.sendPing_mono ((preSend_ping nid s).1.trans h)

variable [ConsensusValSerial] in
/-- A new ping is sent. -/
theorem fastSend_ping_new {nid : ℕ} {s : Node} (h : (s.fastSend nid).1.fast.pingSent = true) :
    s.fast.pingSent = true ∨ encodePing ∈ (s.fastSend nid).2 := by
  rw [(fastSend_sent nid s).2] at h
  rcases Fast.sendPing_new h with h | h
  · exact .inl ((preSend_ping nid s).1.symm.trans h)
  · exact .inr (List.mem_append_left _ (List.mem_append_right _ h))

variable [ConsensusValSerial] in
/-- The lock after a send. -/
theorem fastSend_lock (nid : ℕ) (s : Node) :
    (s.fastSend nid).1.fast.lock = (s.fast.lock.send (s.fastSend nid).1.candInput
      (s.troOutputs.lookup 0).isSome).1 ∧
    ∀ q ∈ (s.fast.lock.send (s.fastSend nid).1.candInput (s.troOutputs.lookup 0).isSome).2,
      q ∈ (s.fastSend nid).2 ∨
        ∃ b, q = encodeCand b.2 ∧ (s.fastSend nid).1.fast.grp.state = some (some b) ∧
          encodeState (some b) ∈ (s.fastSend nid).2 := by
  have h : (((s.preCast nid).castVote nid s.ownReference s.validVotes
      (s.troOutputs.lookup 0).isSome).1.sendPing s.validVotes).1.lock = s.fast.lock := by
    rw [Fast.sendPing_fields]
    dsimp only
    rw [Fast.castVote_fields]
    exact (preCast_fields nid s).2.2.2.2.2.2.2
  rw [← h]
  refine ⟨rfl, fun q hq => ?_⟩
  by_cases hc : Lock.carriedCandidate (!s.fast.grp.stateSent && (s.fixed nid).grp.stateSent)
      (s.fixed nid).grp.state q = true
  · right
    cases hst : s.fast.grp.stateSent with
    | true => simp [Lock.carriedCandidate, hst] at hc
    | false =>
      cases hft : (s.fixed nid).grp.stateSent with
      | false => simp [Lock.carriedCandidate, hst, hft] at hc
      | true =>
        cases hf : (s.fixed nid).grp.state with
        | none => simp [Lock.carriedCandidate, hst, hft, hf] at hc
        | some x =>
          cases x with
          | none => simp [Lock.carriedCandidate, hst, hft, hf] at hc
          | some b =>
            simp [Lock.carriedCandidate, hst, hft, hf] at hc
            refine ⟨b, hc, ?_, ?_⟩
            · rw [(fastSend_fast nid s).2.2.2.2]
              exact hf
            · rcases Fast.fix_new hf hft with ⟨-, hold⟩ | hsent
              · rw [hst] at hold
                cases hold
              · exact List.mem_append_left _ (List.mem_append_left _
                  (List.mem_append_left _ (List.mem_append_left _ hsent)))
  · left
    apply List.mem_append_right
    apply List.mem_append_left
    exact List.mem_filter.2 ⟨hq, by simpa using hc⟩

variable [ConsensusValSerial] in
theorem fastSend_vote {nid : ℕ} {s : Node} {v : ConsensusVal}
    (h : (s.fastSend nid).1.fast.vote = some (some v)) :
    s.fast.vote = some (some v) ∨ (s.fast.vote = none ∧ s.troOutputs.lookup 0 = none ∧
      v ∈ s.validVotes ∧ ∃ j ∈ participants, (j, v) ∈ s.fast.inMsgs) := by
  rw [(fastSend_fast nid s).2.2.2.1] at h
  have h1 := Fast.castVote_vote h
  rw [(preCast_fields nid s).1, (preCast_fields nid s).2.1] at h1
  exact h1.imp id fun h => ⟨h.1, by simpa using h.2.1, h.2.2⟩

variable [ConsensusValSerial] in
/-- A new row is cast together with a blank vote, by a node with the valid inputs of a quorum of nodes, but
not of all participants. -/
theorem fastSend_row {nid : ℕ} {s : Node} {b : Row} (hH : hint48Sender nid ≠ true → s.fast.hintOut ⊆ s.validVotes)
    (h : (s.fastSend nid).1.fast.grp.row = some b) :
    s.fast.grp.row = some b ∨ ((s.fastSend nid).1.fast.vote = some none ∧ s.fast.vote = none ∧
      b.1.length ≤ participants.length ∧ b.1 ⊆ participants ∧
      (∀ L, b.2 = .full L → L ⊆ s.validVotes) ∧
      (nid ∈ rowFull b.1 → ∃ L, b.2 = .full L) ∧
      (nid ∈ rowKeep b.1 → nid ∉ rowFull b.1 → ∃ P, b.2 = .pref P) ∧
      ((s.fast.ready s.validVotes = true ∧
          (s.fast.validInputs s.validVotes).length ≠ participants.length) ∨
        participants.length = 7)) := by
  rw [(fastSend_fast nid s).2.2.2.2] at h
  have h1 := Fast.castVote_row (by rw [(preCast_hint nid s).1]; exact hH) h
  rw [(preCast_fields nid s).1, (preCast_fields nid s).2.2.1] at h1
  unfold Fast.validInputs Fast.ready at h1 ⊢
  rw [(preCast_fields nid s).2.1] at h1
  rw [(fastSend_fast nid s).2.2.2.1]
  exact h1

variable [ConsensusValSerial] in
/-- A node with the TRO output of round `0` votes, and fixes its state in the group decision. -/
theorem fastSend_vote_tro {nid : ℕ} {s : Node} (h : (s.troOutputs.lookup 0).isSome = true) :
    (s.fastSend nid).1.fast.vote ≠ none ∧ (s.fastSend nid).1.fast.grp.state ≠ none ∧
      ((s.fast.grp.state = some none → s.fast.grp.stateSent = true) →
        (s.fastSend nid).1.fast.grp.stateSent = true) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [(fastSend_fast nid s).2.2.2.1, h]
    unfold Fast.castVote
    split
    · next h0 =>
      rw [h0]
      simp
    · simp
  · rw [(fastSend_fast nid s).2.2.2.2]
    unfold fixed
    rw [h]
    exact Fast.fix_tro.1
  · rw [(fastSend_fast nid s).2.2.2.2]
    unfold fixed
    rw [h]
    exact Fast.fix_tro.2

variable [ConsensusValSerial] in
/-- A node votes or casts a row once it has the valid inputs of a quorum and its ping or both early
candidate self-deliveries have come back. -/
theorem fastSend_vote_ready {nid : ℕ} {s : Node} (hr : s.fast.ready s.validVotes = true)
    (hp : nid ∈ s.fast.pingMsgs ∨ (nid ∈ s.fast.hint0Recv ∧ nid ∈ s.fast.hint1Recv)) :
    (s.fastSend nid).1.fast.vote ≠ none := by
  rw [(fastSend_fast nid s).2.2.2.1]
  refine Fast.castVote_ready ?_ ?_
  · unfold Fast.ready at hr ⊢
    rw [(preCast_fields nid s).2.1]
    exact hr
  · rcases hp with hp | ⟨h0, h1⟩
    · exact .inl (by rw [(preCast_fields nid s).2.2.2.1]; exact hp)
    · exact .inr ⟨by rw [(preCast_hint nid s).2.2.2.2.2.2.1]; exact h0,
        by rw [(preCast_hint nid s).2.2.2.2.2.2.2.1]; exact h1⟩

theorem _root_.Das.Fast.mem_backers [ConsensusValSerial] {F : Fast} {v : ConsensusVal} {j : ℕ} :
    j ∈ F.backers v ↔ j ∈ participants ∧
      (((j, none) ∈ F.grp.stateMsgs ∧
          ((j, some v) ∈ F.voteMsgs ∨ ∃ b : Row, (j, b) ∈ F.grp.rowMsgs)) ∨
        ∃ c, (j, some c) ∈ F.grp.stateMsgs ∧ IsQuorum c.1 ∧ c.2 = v) := by
  unfold Fast.backers
  rw [List.mem_filter, Bool.or_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    inNats_iff, inNats_iff, inNats_iff, inNats_iff]
  refine and_congr_right fun hp => or_congr (and_congr ?_ (or_congr ?_ ?_)) ?_
  · rw [Group.mem_states]
    constructor
    · rintro ⟨_, o, ho, h⟩
      cases o with
      | none => exact ho
      | some b => cases h
    · exact fun h => ⟨hp, none, h, rfl⟩
  · rw [Fast.mem_voters]
    constructor
    · rintro ⟨-, o, h2, h3⟩
      rw [isVoteFor_iff.1 h3] at h2
      exact h2
    · exact fun h => ⟨hp, _, h, isVoteFor_iff.2 rfl⟩
  · rw [Group.mem_casters]
    exact ⟨fun ⟨_, b, h2, _⟩ => ⟨b, h2⟩, fun ⟨b, h2⟩ => ⟨hp, b, h2, rfl⟩⟩
  · rw [Group.mem_states]
    constructor
    · rintro ⟨_, o, ho, h⟩
      obtain ⟨c, rfl, hq, he⟩ := isCommitVal_iff.1 h
      exact ⟨c, ho, hq, he⟩
    · rintro ⟨c, hc, hq, he⟩
      exact ⟨hp, some c, hc, isCommitVal_iff.2 ⟨c, rfl, hq, he⟩⟩

theorem _root_.Das.Fast.backers_mono [ConsensusValSerial] {F F' : Fast}
    (h1 : F.voteMsgs ⊆ F'.voteMsgs) (h2 : F.grp.rowMsgs ⊆ F'.grp.rowMsgs)
    (hs : F.grp.stateMsgs ⊆ F'.grp.stateMsgs) (v : ConsensusVal) :
    F.backers v ⊆ F'.backers v := fun _ hj =>
  Fast.mem_backers.2 ⟨(Fast.mem_backers.1 hj).1, (Fast.mem_backers.1 hj).2.imp
    (fun h => ⟨hs h.1, h.2.imp (fun z => h1 z) (fun ⟨b, h3⟩ => ⟨b, h2 h3⟩)⟩)
    (fun ⟨b, h3, h4⟩ => ⟨b, hs h3, h4⟩)⟩


/-- A third position is supplied by a follower with a final no-commit
state. If every ordinary backer lies, each of 0, 1 and that follower
must be genuine. The last two give incompatible evidence for unanimity. -/
def _root_.Das.Fast.SplitSupport [ConsensusValSerial] (v : ConsensusVal) (F : Fast) : Prop :=
  participants.length = 7 ∧ IsWeakQuorum (0 :: F.otherBacks v) ∧
    IsWeakQuorum (1 :: F.otherBacks v) ∧ ∃ d y z, d ∈ participants ∧ d ≠ 0 ∧ d ≠ 1 ∧
      (1, some y) ∈ F.voteMsgs ∧ (d, some z) ∈ F.voteMsgs ∧ y ≠ z ∧
      (d, none) ∈ F.grp.stateMsgs ∧ IsWeakQuorum (d :: F.otherBacks v)

def _root_.Das.Fast.Enough [ConsensusValSerial] (v : ConsensusVal) (F : Fast) : Prop :=
  IsWeakQuorum (F.backers v) ∨ F.SplitSupport v

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.enoughBacks_iff {v : ConsensusVal} {F : Fast} :
    F.enoughBacks v = true ↔ F.Enough v := by
  unfold Fast.enoughBacks Fast.Enough
  rw [Bool.or_eq_true, isWeakQuorumB_eq, decide_eq_true_iff]
  refine or_congr Iff.rfl ?_
  unfold Fast.splitSupport Fast.SplitSupport
  simp only [Bool.and_eq_true, decide_eq_true_eq, isWeakQuorumB_eq, List.any_eq_true,
    inNats_iff]
  constructor
  · rintro ⟨⟨⟨h7, h0⟩, h1⟩, ⟨a, o⟩, ha, ⟨he, _⟩, ⟨d, t⟩, hd, ⟨⟨⟨hd0,hd1⟩, hstate⟩, hw⟩, hv⟩
    change a = 1 at he
    subst a
    cases o with
    | none => cases hv
    | some y =>
      cases t with
      | none => cases hv
      | some z =>
        obtain ⟨hp, b, hb, hn⟩ := Group.mem_states.1 hstate
        have he : b = none := Option.isNone_iff_eq_none.1 hn
        subst b
        refine ⟨h7, h0, h1, d, y, z, hp, hd0, hd1, ha, hd, ?_, hb, hw⟩
        intro hy
        change (!isVoteFor y (some z)) = true at hv
        rw [isVoteFor_iff.2 (by rw [hy])] at hv
        cases hv
  · rintro ⟨h7, h0, h1, d, y, z, hp, hd0, hd1, ha, hd, hne, hb, hw⟩
    refine ⟨⟨⟨h7, h0⟩, h1⟩, (1, some y), ha, ⟨rfl, rfl⟩, (d, some z), hd,
      ⟨⟨⟨hd0, hd1⟩, Group.mem_states.2 ⟨hp, none, hb, rfl⟩⟩, hw⟩, ?_⟩
    change (!isVoteFor y (some z)) = true
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro hv
    exact hne (Option.some.inj (isVoteFor_iff.1 hv)).symm

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.enough_mono {F F' : Fast}
    (h1 : F.voteMsgs ⊆ F'.voteMsgs) (h2 : F.grp.rowMsgs ⊆ F'.grp.rowMsgs)
    (hs : F.grp.stateMsgs ⊆ F'.grp.stateMsgs) (v : ConsensusVal)
    (h : F.Enough v) : F'.Enough v := by
  have hb := Fast.backers_mono h1 h2 hs v
  have lift : ∀ i, IsWeakQuorum (i :: F.otherBacks v) →
      IsWeakQuorum (i :: F'.otherBacks v) := by
    intro i hw
    apply is_weak_quorum_superset hw
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact List.mem_cons_self
    obtain ⟨h0, hne⟩ := List.mem_filter.mp hj
    exact List.mem_cons.mpr (.inr (List.mem_filter.mpr ⟨hb h0, hne⟩))
  rcases h with h | ⟨h7, ha, hb', d, y, z, hp, hd0, hd1, hy, hz, hn, hm, hw⟩
  · exact .inl (is_weak_quorum_superset h hb)
  exact .inr ⟨h7, lift _ ha, lift _ hb', d, y, z, hp, hd0, hd1, h1 hy, h1 hz, hn, hs hm, lift _ hw⟩

/-! ## Explicit terminal classifications and the symbolic sender -/

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.signal_extends {F F' : Fast}
    (h : F.endorsements.reports ⊆ F'.endorsements.reports) :
    Symbolic.Extends F.signal F'.signal := fun _ _ hm => h hm

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.reportedWith_iff {F : Fast} {i : ℕ}
    {p : Option ConsensusVal → Bool} :
    F.reportedWith i p = true ↔ ∃ o, F.signal i o ∧ p o = true := by
  simp only [Fast.reportedWith, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, o⟩, hm, rfl, hp⟩
    exact ⟨o, hm, hp⟩
  · rintro ⟨o, hm, hp⟩
    exact ⟨(i, o), hm, rfl, hp⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.reportedNone_iff {F : Fast} {i : ℕ} :
    F.reportedWith i Option.isNone = true ↔ F.signal i none := by
  rw [Fast.reportedWith_iff]
  constructor
  · rintro ⟨o, ho, hp⟩
    exact Option.isNone_iff_eq_none.1 hp ▸ ho
  · exact fun ho => ⟨none, ho, rfl⟩

omit [ConsensusCommittee] in
theorem _root_.Das.Fast.mem_otherReporters {F : Fast} {i : ℕ}
    {p : Option ConsensusVal → Bool} :
    i ∈ F.otherReporters p ↔ i ∈ participants ∧ i ≠ 0 ∧ i ≠ 1 ∧
      ∃ o, F.signal i o ∧ p o = true := by
  rw [Fast.otherReporters, List.mem_filter, Bool.and_eq_true, decide_eq_true_iff,
    Fast.reportedWith_iff, and_assoc]

omit [ConsensusCommittee] in
theorem _root_.Das.Fast.otherReporters_iff {F : Fast} {p : Option ConsensusVal → Bool}
    {P : ℕ → Prop} {Q : List ℕ → Prop}
    (hp : ∀ i, (∃ o, F.signal i o ∧ p o = true) ↔ P i)
    (hm : ∀ {a b : List ℕ}, Q a → a ⊆ b → Q b) :
    Q (F.otherReporters p) ↔ ∃ q, Q q ∧ Symbolic.Others P q := by
  constructor
  · intro h
    refine ⟨_, h, ?_⟩
    intro i hi
    obtain ⟨hiP, h0, h1, ho⟩ := Fast.mem_otherReporters.1 hi
    exact ⟨hiP, h0, h1, (hp i).1 ho⟩
  · rintro ⟨q, hq, h⟩
    apply hm hq
    intro i hi
    obtain ⟨hiP, h0, h1, ho⟩ := h i hi
    exact Fast.mem_otherReporters.2 ⟨hiP, h0, h1, (hp i).2 ho⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.prepend_subset {a b : List ℕ} (h : a ⊆ b) :
    0 :: a ⊆ 0 :: b := by
  intro i hi
  rcases List.mem_cons.1 hi with he | hm
  · exact List.mem_cons.2 (.inl he)
  · exact List.mem_cons.2 (.inr (h hm))

theorem _root_.Das.Fast.compatibleGate_iff [ConsensusValSerial] {F : Fast} {v : ConsensusVal} :
    F.compatibleGate v = true ↔ Symbolic.Compatible F.signal v := by
  rw [Fast.compatibleGate, isWeakQuorumB_eq, decide_eq_true_iff, Symbolic.Compatible]
  apply Fast.otherReporters_iff (Q := fun q => IsWeakQuorum (0 :: q))
    (p := fun o => o.isNone || isVoteFor v o)
    (P := fun i => F.signal i none ∨ F.signal i (some v)) (F := F)
  · intro i
    constructor
    · rintro ⟨o, ho, ht⟩
      rcases (Bool.or_eq_true _ _).mp ht with hn | hv
      · exact .inl (Option.isNone_iff_eq_none.1 hn ▸ ho)
      · exact .inr (isVoteFor_iff.1 hv ▸ ho)
    · rintro (hn | hv)
      · exact ⟨none, hn, (Bool.or_eq_true _ _).mpr (.inl rfl)⟩
      · exact ⟨some v, hv, (Bool.or_eq_true _ _).mpr (.inr (isVoteFor_iff.2 rfl))⟩
  · exact fun {_ _} hq hsub => is_weak_quorum_superset hq (Fast.prepend_subset hsub)

theorem _root_.Das.Fast.openGate_iff [ConsensusValSerial] {F : Fast} {v : ConsensusVal} :
    F.openGate v = true ↔ Symbolic.OpenGate F.signal v := by
  rw [Fast.openGate, Bool.or_eq_true, Fast.reportedNone_iff, Fast.compatibleGate_iff,
    Symbolic.OpenGate]

theorem _root_.Das.Fast.four_iff {F : Fast} :
    isQuorumB (0 :: F.otherReporters (fun _ => true)) = true ↔
      Symbolic.Four F.signal := by
  rw [isQuorumB_eq, decide_eq_true_iff, Symbolic.Four]
  apply Fast.otherReporters_iff (Q := fun q => IsQuorum (0 :: q))
    (p := fun _ => true) (P := fun i => ∃ o, F.signal i o) (F := F)
  · intro i
    exact ⟨fun ⟨o, ho, _⟩ => ⟨o, ho⟩, fun ⟨o, ho⟩ => ⟨o, ho, rfl⟩⟩
  · exact fun {_ _} hq hsub => is_quorum_superset hq (Fast.prepend_subset hsub)

theorem _root_.Das.Fast.tripleCheck_iff [ConsensusValSerial] {F : Fast} {v : ConsensusVal} :
    F.tripleCheck v = true ↔ Symbolic.Triple F.signal v := by
  rw [Fast.tripleCheck, isWeakQuorumB_eq, decide_eq_true_iff, Symbolic.Triple]
  apply Fast.otherReporters_iff (Q := IsWeakQuorum)
    (p := isVoteFor v) (P := fun i => F.signal i (some v)) (F := F)
  · intro i
    constructor
    · rintro ⟨o, ho, hm⟩
      exact isVoteFor_iff.1 hm ▸ ho
    · exact fun ho => ⟨some v, ho, isVoteFor_iff.2 rfl⟩
  · exact fun {_ _} hq hsub => is_weak_quorum_superset hq hsub

theorem _root_.Das.Fast.triple_spec [ConsensusValSerial] {F : Fast} {v : ConsensusVal}
    (h : F.triple = some v) : Symbolic.Triple F.signal v := by
  unfold Fast.triple at h
  have ht := List.find?_some h
  exact Fast.tripleCheck_iff.1 ht

theorem _root_.Das.Fast.triple_ne_none_of [ConsensusValSerial] {F : Fast} {v : ConsensusVal}
    (hne : ¬ IsWeakQuorum []) (h : Symbolic.Triple F.signal v) :
    F.triple ≠ none := by
  have htest := Fast.tripleCheck_iff.2 h
  obtain ⟨q, hq, hr⟩ := h
  cases q with
  | nil => exact (hne hq).elim
  | cons i l =>
    obtain ⟨_, _, _, hi⟩ := hr i List.mem_cons_self
    have hv : v ∈ F.endorsements.reports.filterMap Prod.snd :=
      List.mem_filterMap.2 ⟨(i, some v), hi, rfl⟩
    intro hn
    unfold Fast.triple at hn
    have hfail := List.find?_eq_none.1 hn v hv
    simp [htest] at hfail

theorem _root_.Das.Fast.triple_exists [ConsensusValSerial] [ConsensusNodeAssump]
    [ConsensusAssump] {F : Fast} {v : ConsensusVal} (h : Symbolic.Triple F.signal v) :
    ∃ u, F.triple = some u := by
  apply Option.ne_none_iff_exists'.1
  refine Fast.triple_ne_none_of ?_ h
  intro hw
  obtain ⟨j, hj, _⟩ := weak_quorum_exists_honest hw
  cases hj

theorem _root_.Das.Fast.triple_none_iff [ConsensusValSerial] [ConsensusNodeAssump]
    [ConsensusAssump] {F : Fast} :
    F.triple = none ↔ ¬ ∃ v, Symbolic.Triple F.signal v := by
  constructor
  · rintro hn ⟨v, hv⟩
    obtain ⟨u, hu⟩ := Fast.triple_exists hv
    rw [hn] at hu
    cases hu
  · intro hn
    cases h : F.triple with
    | none => rfl
    | some y => exact (hn ⟨y, Fast.triple_spec h⟩).elim

theorem _root_.Das.Fast.keepGate_iff [ConsensusValSerial] {F : Fast} {v : ConsensusVal} :
    F.keepGate v = true ↔ Symbolic.KeepGate F.signal v := by
  rw [Fast.keepGate, Bool.or_eq_true, Bool.and_eq_true, Fast.compatibleGate_iff,
    Fast.four_iff, Option.isNone_iff_eq_none]
  constructor
  · rintro (hc | ⟨hf, hn⟩)
    · exact .inl hc
    · by_cases he : IsWeakQuorum []
      · left
        refine ⟨[], is_weak_quorum_superset he ?_, ?_⟩
        · intro j hj
          cases hj
        · intro j hj
          cases hj
      · exact .inr ⟨hf, fun ⟨_, ht⟩ => Fast.triple_ne_none_of he ht hn⟩
  · rintro (hc | ⟨hf, hn⟩)
    · exact .inl hc
    · refine .inr ⟨hf, ?_⟩
      cases h : F.triple with
      | none => rfl
      | some y => exact (hn ⟨y, Fast.triple_spec h⟩).elim

/-- Membership of the recovery quorum. A record from 3 is complete only
after its explicit option has also arrived. -/
theorem _root_.Das.Fast.mem_readyStates {F : Fast} {n : ℕ} :
    n ∈ F.readyStates ↔ n ∈ (F.grp.states fun _ => true) ∧
      (participants.length = 7 → n = 3 → F.endorsements.closures ≠ []) := by
  rw [Fast.readyStates, List.mem_filter]
  refine and_congr_right fun _ => ?_
  cases he : F.endorsements.closures <;> simp <;> tauto

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.released_iff {F : Fast} {x : ConsensusVal} :
    F.released x = true ↔ ∃ o ∈ F.endorsements.closures, o ≠ some x := by
  simp only [Fast.released, List.any_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    Ne, isVoteFor_iff]

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.mem_against {F : Fast} {n : ℕ} {x : ConsensusVal} :
    n ∈ F.against x ↔ n ∈ (F.grp.states fun o => !isCommitVal x o) ∧
      (participants.length = 7 → n = 3 →
        F.released x = true ∨ 6 ∈ (F.grp.states fun o => !isCommitVal x o)) := by
  simp only [Fast.against, List.mem_filter, Bool.or_eq_true, decide_eq_true_iff, inNats_iff]
  tauto

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.Dead.mono {F F' : Fast} {b : Ballot} (hd : F.Dead b)
    (hs : F.grp.stateMsgs ⊆ F'.grp.stateMsgs)
    (hc : F.endorsements.closures ⊆ F'.endorsements.closures) : F'.Dead b := by
  refine is_quorum_superset hd ?_
  intro n hn
  obtain ⟨ha, hr⟩ := Fast.mem_against.1 hn
  refine Fast.mem_against.2 ⟨Group.states_mono hs _ ha, ?_⟩
  intro h7 he
  rcases hr h7 he with hm | hm
  · obtain ⟨o, ho, hne⟩ := Fast.released_iff.1 hm
    exact .inl (Fast.released_iff.2 ⟨o, hc ho, hne⟩)
  · exact .inr (Group.states_mono hs _ hm)

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.Dead.weaken {F : Fast} {b : Ballot} (hd : F.Dead b) :
    F.grp.Dead b :=
  is_quorum_superset hd fun _ hn => (Fast.mem_against.1 hn).1

variable [ConsensusValSerial] in
/-- A frozen option contributes the value of a potential receipt on a
fixed roster. Ordinary and provisional candidates share the same cut. -/
theorem _root_.Das.Fast.mem_openStates {F : Fast} {b : Ballot} :
    b ∈ F.openStates ↔
      ((∃ i, (i, some b) ∈ F.grp.stateMsgs) ∨
        (participants.length = 7 ∧ b.1 = Strict.Restricted6.via3 ∧
          some b.2 ∈ F.endorsements.closures)) ∧ IsQuorum b.1 ∧ ¬ F.Dead b := by
  unfold Fast.openStates Fast.Dead
  dsimp only
  rw [List.mem_filter, List.mem_append, Bool.and_eq_true, isQuorumB_eq, isQuorumB_eq,
    Bool.not_eq_true', decide_eq_true_iff, decide_eq_false_iff_not]
  refine and_congr_left fun _ => or_congr ?_ ?_
  · rw [List.mem_filterMap]
    constructor
    · rintro ⟨⟨i, _⟩, hm, rfl⟩
      exact ⟨i, hm⟩
    · rintro ⟨i, hm⟩
      exact ⟨_, hm, rfl⟩
  · rcases b with ⟨u, x⟩
    by_cases h : participants.length = 7 <;> simp [h, List.mem_filterMap, eq_comm, and_comm]

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.dead_of_not_open (f : ℕ) [StandardConfig f]
    {F : Fast} {b : Ballot} (hq : isQuorumB F.readyStates = true)
    (h : ∀ c ∈ F.openStates, c.2 ≠ b.2) : F.Dead b := by
  rw [isQuorumB_eq, decide_eq_true_iff] at hq
  by_contra hd
  apply hd
  refine is_quorum_superset hq ?_
  intro n hn
  obtain ⟨hm, hr⟩ := Fast.mem_readyStates.1 hn
  refine Fast.mem_against.2 ⟨?_, ?_⟩
  · obtain ⟨h1, o, h2, -⟩ := Group.mem_states.1 hm
    refine Group.mem_states.2 ⟨h1, o, h2, ?_⟩
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro hv
    obtain ⟨c, rfl, hcq, hc2⟩ := isCommitVal_iff.1 hv
    exact h c (Fast.mem_openStates.2 ⟨.inl ⟨n, h2⟩, hcq, by rwa [Fast.Dead, hc2]⟩) hc2
  · intro h7 h5
    left
    obtain ⟨o, ho⟩ := List.exists_mem_of_ne_nil _ (hr h7 h5)
    refine Fast.released_iff.2 ⟨o, ho, ?_⟩
    rintro rfl
    have hq5 : IsQuorum Strict.Restricted6.via3 := by
      have hf := byzantine_participant_len f
      have he : f = 2 := by omega
      subst f
      apply (byzantine_quorum_iff 2 Strict.Restricted6.via3 ?_ (by decide)).mpr (by decide)
      rw [StandardConfig.participants_eq (f := 2)]
      decide
    exact h (Strict.Restricted6.via3, b.2)
      (Fast.mem_openStates.2 ⟨.inr ⟨h7, rfl, ho⟩, hq5, hd⟩) rfl

/-- Where a candidate comes from: the commit of the node; or it is valid and backed by a weak quorum, and no
commit to another value can be decided. If none can be decided, it can also be the vote of the node, or its TRO
output if it has not voted for a value. -/
theorem candInput_spec [ConsensusValSerial] (f : ℕ) [StandardConfig f] {s : Node} {v : ConsensusVal}
    (h : s.candInput = some v) :
    (∃ b, s.fast.grp.state = some (some b) ∧ b.2 = v) ∨
      (v ∈ s.validVotes ∧ s.fast.Enough v ∧
        (participants.length = 7 → Symbolic.OpenGate s.fast.signal v) ∧
        ∀ c : Ballot, IsQuorum c.1 → c.2 ≠ v → s.fast.Dead c) ∨
      ((∀ c : Ballot, IsQuorum c.1 → s.fast.Dead c) ∧
        ((s.fast.vote = some (some v) ∧
           (s.fast.endorsements.symbolic = false ∨ Symbolic.Kept s.fast.signal v)) ∨
        ((∀ w, s.fast.vote ≠ some (some w)) ∧ s.troInput 0 = some v) ∨
        Symbolic.Triple s.fast.signal v)) := by
  unfold candInput at h
  split at h
  · next b hb _ => exact .inl ⟨b, hb, Option.some.inj h⟩
  · split_ifs at h with hq
    split at h
    · next ho =>
      refine .inr (.inr ⟨fun c _ => Fast.dead_of_not_open f hq (by rw [ho]; simp), ?_⟩)
      unfold fallback at h
      split at h
      · next w hw =>
        obtain ⟨-, -, h⟩ := Option.bind_eq_some_iff.1 h
        split at h
        · next hk =>
          cases h
          rw [Bool.or_eq_true, Bool.not_eq_true', Fast.keepGate_iff] at hk
          exact .inl ⟨hw, hk.imp_right (fun ht => ⟨_, fun _ _ hp => hp, ht⟩)⟩
        · exact .inr (.inr (Fast.triple_spec h))
      · next hne => exact .inr (.inl ⟨hne, h⟩)
    · next b l ho =>
      split_ifs at h with hc
      rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff, Fast.openGate_iff] at hc
      obtain ⟨hc, hg⟩ := hc
      rw [Bool.and_eq_true, Bool.and_eq_true, Fast.enoughBacks_iff, List.all_eq_true] at hc
      cases h
      refine .inr (.inl ⟨mem_of_isValid hc.1.1, hc.2, fun h7 => hg.resolve_left (fun he => he h7),
        fun c _ hne => Fast.dead_of_not_open f hq fun d hd hdb => ?_⟩)
      rw [ho] at hd
      rcases List.mem_cons.1 hd with rfl | hd
      · exact hne hdb.symm
      · exact hne (hdb.symm.trans (Option.some.inj (isVoteFor_iff.1 (hc.1.2 d hd))))
  · cases h

variable [ConsensusValSerial] in
theorem fastSend_vote_mono {nid : ℕ} {s : Node} {o : Option ConsensusVal}
    (h : s.fast.vote = some o) : (s.fastSend nid).1.fast.vote = some o :=
  (fastSend_fast nid s).2.2.2.1.trans (Fast.castVote_mono ((preCast_fields nid s).1.trans h))

variable [ConsensusValSerial] in
theorem fastSend_voteOwnMsgs (nid : ℕ) (s : Node) :
    (s.fastSend nid).1.fast.voteOwnMsgs = s.fast.voteOwnMsgs := by
  unfold Node.fastSend
  dsimp only
  rw [Fast.sendPing_fields]
  dsimp only
  rw [Fast.castVote_fields]
  dsimp only
  rw [Fast.sendInput_fields]
  dsimp only
  rw [Fast.fix_fields]

/-- The state of the fast choice in which `nid` broadcasts early candidate values at a send. -/
abbrev preHint [ConsensusValSerial] (nid : ℕ) (s : Node) : Fast :=
  (((s.preCast nid).castVote nid s.ownReference s.validVotes (s.troOutputs.lookup 0).isSome).1.sendPing
    s.validVotes).1

variable [ConsensusValSerial] in
/-- The early candidate values after a send. -/
theorem fastSend_hint (nid : ℕ) (s : Node) :
    (s.fastSend nid).1.fast.hintOut = ((s.preHint nid).hintStep nid s.advertisement s.validVotes s.isFbHint).1.1 ∧
    (s.fastSend nid).1.fast.hintCount = ((s.preHint nid).hintStep nid s.advertisement s.validVotes s.isFbHint).1.2.2.1 ∧
    (s.fastSend nid).1.fast.hintFinalSent = ((s.preHint nid).hintStep nid s.advertisement s.validVotes s.isFbHint).1.2.2.2 ∧
    (s.fastSend nid).1.fast.hintMsgs = s.fast.hintMsgs ∧
    (s.fastSend nid).1.fast.hintFinalMsgs = s.fast.hintFinalMsgs ∧
    (s.fastSend nid).1.fast.hint0Recv = s.fast.hint0Recv ∧
    (s.fastSend nid).1.fast.hint1Recv = s.fast.hint1Recv ∧
    (s.fastSend nid).1.fast.hintRowMsgs = s.fast.hintRowMsgs ∧
    (s.preHint nid).hintOut = s.fast.hintOut ∧
    (s.preHint nid).hintCount = s.fast.hintCount ∧
    (s.preHint nid).hintFinalSent = s.fast.hintFinalSent ∧
    (s.preHint nid).vote = (s.fastSend nid).1.fast.vote ∧
    (s.fastSend nid).1.fast.hintChunkMsgs = s.fast.hintChunkMsgs := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Node.fastSend; dsimp only; rw [Fast.sendPing_fields]; dsimp only; rw [Fast.castVote_fields]
    exact (preCast_hint nid s).2.2.2.2.1
  · unfold Node.fastSend; dsimp only; rw [Fast.sendPing_fields]; dsimp only; rw [Fast.castVote_fields]
    exact (preCast_hint nid s).2.2.2.2.2.1
  · unfold Node.fastSend; dsimp only; rw [Fast.sendPing_fields]; dsimp only; rw [Fast.castVote_fields]
    exact (preCast_hint nid s).2.2.2.2.2.2.1
  · unfold Node.fastSend; dsimp only; rw [Fast.sendPing_fields]; dsimp only; rw [Fast.castVote_fields]
    exact (preCast_hint nid s).2.2.2.2.2.2.2.1
  · unfold Node.fastSend; dsimp only; rw [Fast.sendPing_fields]; dsimp only; rw [Fast.castVote_fields]
    exact (preCast_hint nid s).2.2.2.2.2.2.2.2.1
  · unfold preHint; rw [Fast.sendPing_fields]; dsimp only; rw [Fast.castVote_fields]
    exact (preCast_hint nid s).1
  · unfold preHint; rw [Fast.sendPing_fields]; dsimp only; rw [Fast.castVote_fields]
    exact (preCast_hint nid s).2.2.1
  · unfold preHint; rw [Fast.sendPing_fields]; dsimp only; rw [Fast.castVote_fields]
    exact (preCast_hint nid s).2.2.2.1
  · rw [(fastSend_fast nid s).2.2.2.1]; unfold preHint; rw [Fast.sendPing_fields]
  · unfold Node.fastSend; dsimp only; rw [Fast.sendPing_fields]; dsimp only; rw [Fast.castVote_fields]
    exact (preCast_hint nid s).2.2.2.2.2.2.2.2.2

variable [ConsensusValSerial] in
/-- A send adds early hints only if the node has not voted and has
not yet emitted its final chunk. -/
theorem fastSend_hintOut (nid : ℕ) (s : Node) :
    ∃ fresh, (hint48Sender nid ≠ true → fresh ⊆ s.validVotes) ∧ (s.fastSend nid).1.fast.hintOut = s.fast.hintOut ++ fresh ∧
      ((s.fastSend nid).1.fast.vote ≠ none → fresh = []) ∧
      (s.fast.hintFinalSent = true → fresh = [] ∧ (s.fastSend nid).1.fast.hintFinalSent = true ∧
        (s.fastSend nid).1.fast.hintCount = s.fast.hintCount) ∧
      s.fast.hintCount ≤ (s.fastSend nid).1.fast.hintCount ∧
      ((s.fastSend nid).1.fast.hintCount = s.fast.hintCount ∧ fresh = [] ∨
        (s.fastSend nid).1.fast.hintCount = s.fast.hintCount + 1) := by
  obtain ⟨h1, h2, h3, -, -, -, -, -, h4, h5, h6, h7, -⟩ := fastSend_hint nid s
  rcases Fast.hintStep_spec nid s.advertisement s.validVotes s.isFbHint (s.preHint nid) with
    ⟨hs, -⟩ | ⟨isFinal, emit, hv, hnf, hsub, -, ho, hc, hf, -⟩
  · refine ⟨[], fun _ => List.nil_subset _, by simp only [h1, hs, h4, List.append_nil], fun _ => rfl,
      fun h => ⟨rfl, by rw [h3, hs, h6, h], by rw [h2, hs, h5]⟩, by rw [h2, hs, h5],
      .inl ⟨by rw [h2, hs, h5], rfl⟩⟩
  · refine ⟨emit, hsub, by rw [h1, ho, h4], fun hne => absurd (h7.symm.trans hv) hne,
      (fun h => by rw [h6, h] at hnf; cases hnf), by rw [h2, hc, h5]; omega,
      .inr (by rw [h2, hc, h5])⟩

variable [ConsensusValSerial] in
theorem fastSend_ping_ready {nid : ℕ} {s : Node} (h : s.fast.ready s.validVotes = true) :
    (s.fastSend nid).1.fast.vote ≠ none ∨ 2 ≤ (s.fastSend nid).1.fast.hintCount ∨
      (s.fastSend nid).1.fast.pingSent = true := by
  have h1 : (((s.preCast nid).castVote nid s.ownReference s.validVotes
      (s.troOutputs.lookup 0).isSome).1.ready s.validVotes) = true := by
    unfold Fast.ready at h ⊢
    rw [(preSend_ping nid s).2]
    exact h
  rcases Fast.sendPing_ready h1 with hv | hh | hp
  · left
    rw [(fastSend_fast nid s).2.2.2.1]
    exact hv
  · right; left
    obtain ⟨-, -, -, -, -, hle, -⟩ := fastSend_hintOut nid s
    have hpre : (((s.preCast nid).castVote nid s.ownReference s.validVotes
        (s.troOutputs.lookup 0).isSome).1).hintCount = s.fast.hintCount := by
      rw [Fast.castVote_fields]
      exact (preCast_hint nid s).2.2.1
    rw [hpre] at hh
    omega
  · right; right
    rw [(fastSend_sent nid s).2]
    exact hp

variable [ConsensusValSerial] in
/-- When `hintCount` increases from `0` (with empty `hintOut`), an offset-`0` hint is emitted and
`hintOut` becomes non-empty; when `hintCount` increases from `≥ 1` (with non-empty `hintOut`), an
offset `> 0` hint is emitted. -/
theorem fastSend_hintCount_new {nid : ℕ} {s : Node}
    (h0 : s.fast.hintCount = 0 ↔ s.fast.hintOut = []) :
    ((s.fastSend nid).1.fast.hintCount = 0 ↔ (s.fastSend nid).1.fast.hintOut = []) ∧
    (s.fast.hintCount = 0 → 1 ≤ (s.fastSend nid).1.fast.hintCount →
      ∃ isFinal vals, encodeHint isFinal 0 vals ∈ (s.fastSend nid).2) ∧
    (1 ≤ s.fast.hintCount → s.fast.hintCount < (s.fastSend nid).1.fast.hintCount →
      ∃ isFinal off vals, 0 < off ∧ encodeHint isFinal off vals ∈ (s.fastSend nid).2) := by
  obtain ⟨h1, h2, -, -, -, -, -, -, h4, h5, -, -, -⟩ := fastSend_hint nid s
  rcases Fast.hintStep_spec nid s.advertisement s.validVotes s.isFbHint (s.preHint nid) with
    ⟨hs, -⟩ | ⟨isFinal, emit, -, -, -, hne, ho, hc, -, hm⟩
  · refine ⟨by simp only [h1, h2, hs, h4, h5]; exact h0,
      fun hz hge => by simp only [h2, hs, h5] at hge; omega,
      fun _ hlt => by simp only [h2, hs, h5] at hlt; omega⟩
  · have hmem : encodeHint isFinal (s.preHint nid).hintCount emit ∈ (s.fastSend nid).2 := by
      unfold Node.fastSend; dsimp only
      apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_left
      rw [hm]; exact List.mem_singleton_self _
    refine ⟨?_, fun hz _ => ?_, fun hge _ => ?_⟩
    · constructor
      · intro hcz; rw [h2, hc] at hcz; omega
      · intro hoz
        rw [h1, ho, h4] at hoz
        obtain ⟨he1, he2⟩ := List.append_eq_nil_iff.1 hoz
        exact absurd he2 (hne (by rw [h4]; exact he1))
    · have hlen : (s.preHint nid).hintCount = 0 := by rw [h5, hz]
      rw [hlen] at hmem
      exact ⟨isFinal, emit, hmem⟩
    · have hpos : 0 < (s.preHint nid).hintCount := by rw [h5]; omega
      exact ⟨isFinal, (s.preHint nid).hintCount, emit, hpos, hmem⟩

variable [ConsensusValSerial] in
/-- Handling a hint chunk from `src` records `src` in `hint0Recv` (if `off = 0`) or `hint1Recv`
(if `0 < off`), regardless of arrival order. -/
theorem ordinaryMsg_hint_rec (src : ℕ) (isFinal : Bool) (off : ℕ) (vals : List ConsensusVal) (s : Node) :
    (off = 0 → src ∈ (s.ordinaryMsg (src, encodeHint isFinal off vals)).fast.hint0Recv) ∧
    (0 < off → src ∈ (s.ordinaryMsg (src, encodeHint isFinal off vals)).fast.hint1Recv) := by
  have h1 := decodeActivated_encodeHint isFinal off vals
  have hv := decodeVoteSome_encodeHint isFinal off vals
  have hr := decodeRow_encodeHint participants.length isFinal off vals
  have ho := decodeOwnRow_encodeHint participants.length isFinal off vals
  have hb := decodeBallot_encodeHint participants.length isFinal off vals
  have ha := decodeAck_encodeHint participants.length isFinal off vals
  have hd := decodeHint_encodeHint isFinal off vals
  have hfast : (s.ordinaryMsg (src, encodeHint isFinal off vals)).fast =
      s.fast.recvHint src isFinal off vals := by
    simp only [Node.handleMsg, Node.ordinaryMsg, h1]
    obtain ⟨b, a, as, heq, _, _, _, hne253, _, _, hne248, hne247⟩ :=
      (encodeHint_cases isFinal off vals).cons_cons
    rw [heq] at hv hr ho hb ha hd ⊢
    simp only [Fast.recv, hne253, hne248, hne247, hv, hr, ho, hb, ha, List.isEmpty_cons,
      decide_false, Bool.false_or, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false,
      Fast.recvHints, hd]
  rw [hfast]
  have hS := Fast.recvHint_spec src isFinal off vals s.fast
  exact ⟨hS.2.2.2.2.2.1, hS.2.2.2.2.2.2.1⟩

variable [ConsensusValSerial] in
theorem handleMsg_hint_rec (src : ℕ) (isFinal : Bool) (off : ℕ) (vals : List ConsensusVal) (s : Node) :
    (off = 0 → src ∈ (s.handleMsg (src, encodeHint isFinal off vals)).fast.hint0Recv) ∧
    (0 < off → src ∈ (s.handleMsg (src, encodeHint isFinal off vals)).fast.hint1Recv) := by
  exact ordinaryMsg_hint_rec src isFinal off vals s

variable [ConsensusValSerial] in
/-- Content of an honest symbolic packet. The marker concerns a frozen
positive vote. Relaying an index needs the sender's own checked prefix. -/
def _root_.Das.SymSent (nid : ℕ) (p : ByteString) (F : Fast) : Prop :=
  (nid = 1 ∧ F.endorsements.symbolic = true ∧ F.vote.isSome = true ∧ p = symbolPacket) ∨
  (∃ v, F.endorsements.mark = some v ∧ F.vote = some (some v) ∧
    (p = markedPacket (encodeVote (some v)) ∨
      ∃ k, hintVoteAt F.hintOut (transmittedKey k) = some v ∧ p = markedPacket (encodeHintVote k))) ∨
  (F.vote.isSome = true ∧ p = terminalPacket F.endorsements.mark) ∨
  (nid = 3 ∧ F.endorsements.offered.isSome = true ∧ p = offerPacket) ∨
  (nid = 3 ∧ F.rowResent = true ∧ p = closurePacket F.endorsements.offered)

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.SymSent.tag {nid : ℕ} {p : ByteString} {F : Fast} (h : SymSent nid p F) :
    ∃ (op : UInt8) (q : ByteString), p = 253 :: 23 :: op :: q := by
  rcases h with ⟨-, -, -, rfl⟩ | ⟨v, -, -, rfl | ⟨k, -, rfl⟩⟩ | ⟨-, rfl⟩ |
    ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  · exact ⟨0, [], rfl⟩
  · exact ⟨1, _, rfl⟩
  · exact ⟨1, _, rfl⟩
  · cases F.endorsements.mark with
    | none => exact ⟨2, [], rfl⟩
    | some v => exact ⟨3, _, rfl⟩
  · exact ⟨4, [], rfl⟩
  · cases F.endorsements.offered with
    | none => exact ⟨5, [], rfl⟩
    | some v => exact ⟨6, _, rfl⟩

variable [ConsensusValSerial] in
/-- Auxiliary packets include pre-nominations, empty rows and symbolic endorsements. -/
def _root_.Das.PreNomMsg (nid : ℕ) (p : ByteString) (F : Fast) : Prop :=
  (isZeroPreNom nid = true ∧
    ((∃ u, F.preNomOut = some u ∧ p = encodePreNomVal u) ∨
     (∃ u k, F.preNomOut = some u ∧ F.hintOut[k]? = some u ∧ p = encodePreNomHint k) ∨
     (isZeroPreNom nid = true ∧ ∃ u, F.preNomOut = some u ∧ F.vote = some (some u) ∧ p = encodeVotePreNom))) ∨
  (∃ b, F.grp.row = some b ∧ F.vote = some none ∧
    (isZeroStubRow nid = true ∧ 5 ≤ participants.length ∧ b = zeroRow nid) ∧ p = []) ∨
  SymSent nid p F

variable [ConsensusValSerial] in
theorem fastSend_preNom_fields (nid : ℕ) (s : Node) :
    (s.preHint nid).preNomOut = s.fast.preNomOut ∧
    (s.fastSend nid).1.fast.preNomMsgs = s.fast.preNomMsgs ∧
    (∀ u, s.fast.preNomOut = some u → (s.fastSend nid).1.fast.preNomOut = some u) := by
  have hp1 : (s.preCast nid).preNomOut = s.fast.preNomOut ∧ (s.preCast nid).preNomMsgs = s.fast.preNomMsgs := by
    have h := Fast.fix_fields nid (s.troOutputs.lookup 0).isSome s.fast
    unfold preCast; rw [Fast.sendInput_fields]; dsimp only
    exact ⟨by rw [fixed, h], by rw [fixed, h]⟩
  have hp2 : (s.preHint nid).preNomOut = s.fast.preNomOut ∧ (s.preHint nid).preNomMsgs = s.fast.preNomMsgs := by
    unfold preHint; rw [Fast.sendPing_fields]; dsimp only; rw [Fast.castVote_fields]
    exact hp1
  refine ⟨hp2.1, hp2.2, fun u hu => ?_⟩
  change ((s.preHint nid).preNomStep nid s.validVotes).1 = some u
  rcases Fast.preNomStep_spec nid s.validVotes (s.preHint nid) with ⟨h1, -⟩ | ⟨_, -, -, hnone, -⟩
  · rw [h1, hp2.1, hu]
  · rw [hp2.1, hu] at hnone; cases hnone

variable [ConsensusValSerial] in
theorem replacing_spec {s : Node} {F : Fast} (h : s.replacing F = true) :
    ∃ v, F.vote = some (some v) ∧ F.endorsements.mark = some v ∧
      s.fast.rowResent = false ∧ s.fast.voteTicks = 0 ∧ (s.troOutputs.lookup 0).isSome = false := by
  simp only [replacing, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨-, hr⟩, ht⟩, hn⟩, hp⟩ := h
  cases hv : F.vote with
  | none => simp [hv] at hp
  | some o =>
    cases o with
    | none => simp [hv] at hp
    | some v =>
      simp only [hv, isVoteFor_iff] at hp
      exact ⟨v, rfl, hp, hr, ht, hn⟩

variable [ConsensusValSerial] in
theorem votePackets_mem {nid : ℕ} {s : Node} {F : Fast} {original : List ByteString}
    {p : ByteString} (h : p ∈ s.votePackets nid F original)
    (hr : F.rowResent = (s.fast.rowResent || (s.troOutputs.lookup 0).isSome)) :
    p ∈ original ∨ (∃ o, F.vote = some o ∧ p = encodeVote o) ∨ SymSent nid p F := by
  rcases List.mem_append.1 h with h | h
  swap
  · unfold offerPackets at h
    split at h
    · next hg =>
      split at h
      · next ht =>
        have he : F.rowResent = true := by
          rw [hr, ((Bool.and_eq_true _ _).mp ht).1, Bool.or_true]
        exact .inr (.inr (.inr (.inr (.inr (.inr ⟨hg.2, he, List.mem_singleton.1 h⟩)))))
      · split at h
        · next ho =>
          exact .inr (.inr (.inr (.inr (.inr (.inl
            ⟨hg.2, ((Bool.and_eq_true _ _).mp ho).2, List.mem_singleton.1 h⟩)))))
        · simp at h
    · simp at h
  rcases List.mem_append.1 h with h | h
  · rcases List.mem_append.1 h with h | h
    · unfold firstPackets at h
      split at h
      · next hr =>
        obtain ⟨v, hv, hm, -⟩ := replacing_spec hr
        rw [hv] at h
        simp only at h
        split_ifs at h with he
        · rw [Bool.and_eq_true, beq_iff_eq] at he
          exact .inr (.inr (.inl ⟨he.1, he.2, by rw [hv]; rfl, List.mem_singleton.1 h⟩))
        · refine .inr (.inr (.inr (.inl ⟨v, hm, hv, ?_⟩)))
          rw [List.mem_singleton.1 h]
          rcases Fast.voteMsg_spec v F with he | ⟨k, -, -, hk, he⟩
          · exact .inl (congrArg markedPacket he)
          · exact .inr ⟨k, hk, congrArg markedPacket he⟩
      · exact .inl h
    · unfold restorePackets at h
      dsimp only at h
      split at h
      · split at h
        · next v hv =>
          split at h
          · next hm =>
            refine .inr (.inr (.inr (.inl ⟨v, isVoteFor_iff.1 hm, hv, ?_⟩)))
            rw [List.mem_singleton.1 h]
            rcases Fast.revealVote_spec v F with he | ⟨k, -, hk, he⟩
            · exact .inl (congrArg markedPacket he)
            · exact .inr ⟨k, hk, congrArg markedPacket he⟩
          · exact .inr (.inl (Fast.mem_revote h))
        · exact .inr (.inl (Fast.mem_revote h))
      · simp at h
  · unfold terminalPackets at h
    split at h
    · next ht =>
      exact .inr (.inr (.inr (.inr (.inl ⟨((Bool.and_eq_true _ _).mp ht).2, List.mem_singleton.1 h⟩))))
    · simp at h

variable [ConsensusValSerial] in
theorem original_mem {nid : ℕ} {s : Node} {p : ByteString}
    (hr : s.replacing (s.fastSend nid).1.fast ≠ true)
    (hp : p ∈ ((s.preCast nid).castVote nid s.ownReference s.validVotes
      (s.troOutputs.lookup 0).isSome).2) : p ∈ (s.fastSend nid).2 := by
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_)))))
  change p ∈ s.firstPackets nid (s.fastSend nid).1.fast _
  rw [firstPackets, if_neg hr]
  exact hp

variable [ConsensusValSerial] in
theorem fastSend_adv_field (nid : ℕ) (s : Node) :
    (s.fastSend nid).1.fast.endorsements.advertised =
      if s.fast.inSent then s.fast.endorsements.advertised else s.advertisement := rfl

variable [ConsensusValSerial] in
theorem fastSend_primary_field (nid : ℕ) (s : Node) :
    (s.fastSend nid).1.fast.endorsements.primary = decide (nid = 0) := rfl

variable [ConsensusValSerial] in
theorem handleMsg_adv_fields (msg : Message) (s : Node) :
    (s.handleMsg msg).fast.endorsements.advertised = s.fast.endorsements.advertised ∧
    (s.handleMsg msg).fast.endorsements.primary = s.fast.endorsements.primary := by
  exact ⟨rfl, rfl⟩

variable [ConsensusValSerial] in
/-- The messages of the fast choice. -/
theorem mem_fastSend {nid : ℕ} {s : Node} {p : ByteString} (h : p ∈ (s.fastSend nid).2) :
    ((∃ kv : ℕ × ConsensusVal, (s.advertisement = some kv.2 ∧
        (s.fastSend nid).1.fast.endorsements.advertised = some kv.2 ∧
        (s.fastSend nid).1.fast.inSent = true) ∧ p = encodeInput kv.1 kv.2) ∨ p = encodePing ∨
      (∃ o, (s.fastSend nid).1.fast.vote = some o ∧ p = encodeVote o) ∨
      ∃ v, s.ownReference = some v ∧ (s.fastSend nid).1.fast.vote = some (some v) ∧ p = encodeVoteOwnFor nid) ∨
      ((∃ v, (s.fastSend nid).1.fast.lock.cand = some v ∧ p = encodeCand v) ∨
      ∃ o, (s.fastSend nid).1.fast.lock.mark = some o ∧ p = encodeMark o) ∨
      (∃ b, (s.fastSend nid).1.fast.grp.row = some b ∧
        (s.fastSend nid).1.fast.vote = some none ∧ p = encodeCast b) ∨
      (∃ S v L, s.ownReference = some v ∧ (s.fastSend nid).1.fast.grp.row = some (S, .full (v :: L)) ∧
        (s.fastSend nid).1.fast.vote = some none ∧ p = encodeCastOwn S v L) ∨
      (∃ o, (s.fastSend nid).1.fast.grp.state = some o ∧
        (s.fastSend nid).1.fast.grp.stateSent = true ∧ p = encodeState o) ∨
      (∃ b, (s.fastSend nid).1.fast.grp.state = some (some b) ∧
        (p = encodeAck b.1 ∨
          ((∃ r, s.fast.grp.row = some r ∧ r.1 = b.1) ∨ s.fast.vote = some (some b.2) ∧
            s.fast.RelayReady nid b.2) ∧ p = encodeRowAckFor nid)) ∨
      (∃ (S : List ℕ) (ib : Bool × RowBody),
        ((s.fastSend nid).1.fast.grp.row =
            some (S, resolveHintBody (s.fastSend nid).1.fast.hintOut ib.2) ∧
          (ib.1 = true → (s.fastSend nid).1.fast.hintFinalSent = true)) ∧
        nodesOfMask (maskOfNodes S) = S ∧ (s.fastSend nid).1.fast.vote = some none ∧
        p = encodeHintRow nid S (s.fastSend nid).1.fast.hintOut.length ib.1 ib.2) ∨
      (∃ (ip : Bool × ℕ) (fresh : List ConsensusVal),
        ((s.fastSend nid).1.fast.hintOut = s.fast.hintOut ++ fresh ∧
          (s.fastSend nid).1.fast.hintCount = ip.2 + 1 ∧
          ip.2 = s.fast.hintCount ∧
          (ip.1 = true → (s.fastSend nid).1.fast.hintFinalSent = true)) ∧
        p = encodeHint ip.1 ip.2 fresh) ∨
      (∃ v k, (s.fastSend nid).1.fast.vote = some (some v) ∧
        hintVoteAt (s.fastSend nid).1.fast.hintOut (transmittedKey k) = some v ∧ p = encodeHintVote k) ∨
      PreNomMsg nid p (s.fastSend nid).1.fast := by
  rcases List.mem_append.1 h with h | h
  swap
  · rcases List.mem_append.1 h with h | h
    · exact .inr (.inl (Lock.mem_send (List.mem_filter.1 h).1))
    rcases List.mem_append.1 h with h | h
    · obtain ⟨isFinal, fresh, -, -, -, -, ho, hc, hf, rfl⟩ := Fast.mem_hintStep h
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
        ⟨(isFinal, (s.preHint nid).hintCount), fresh,
          ⟨by rw [(fastSend_hint nid s).1, ho, (fastSend_hint nid s).2.2.2.2.2.2.2.2.1],
           by rw [(fastSend_hint nid s).2.1, hc],
           (fastSend_hint nid s).2.2.2.2.2.2.2.2.2.1,
           fun hft => by dsimp only at hft; rw [(fastSend_hint nid s).2.2.1, hf, hft]⟩,
          rfl⟩)))))))
    rcases List.mem_append.1 h with h | h
    · rcases Fast.preNomStep_spec nid s.validVotes (s.preHint nid) with ⟨-, hnil⟩ |
          ⟨u, hnid, -, -, hpno, hpv | ⟨k, hk, hpk⟩⟩
      · rw [hnil] at h; simp at h
      · rw [hpv] at h
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨hnid, .inl ⟨u, hpno, List.mem_singleton.1 h⟩⟩)))))))))
      · rw [hpk] at h
        obtain ⟨fresh, -, ho, -⟩ := fastSend_hintOut nid s
        have hpreH : (s.preHint nid).hintOut = s.fast.hintOut := (fastSend_hint nid s).2.2.2.2.2.2.2.2.1
        rw [hpreH] at hk
        obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 hk
        have hk' : (s.fastSend nid).1.fast.hintOut[k]? = some u := by
          rw [ho, List.getElem?_append_left hlt]; exact hk
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨hnid, .inr (.inl ⟨u, k, hpno, hk', List.mem_singleton.1 h⟩)⟩)))))))))
    rcases List.mem_append.1 h with h | h
    · have h' : p ∈ (if ((s.troOutputs.lookup 0).isSome && !s.fast.rowResent) = true then
          (s.preHint nid).resend else []) := h
      split_ifs at h'
      · obtain ⟨b, hb, hv, rfl⟩ := Fast.mem_resend h'
        exact .inr (.inr (.inl ⟨b, hb, hv, rfl⟩))
      · simp at h'
    · have h' : p ∈ (if (((s.troOutputs.lookup 0).isSome && !s.fast.rowResent) || (s.fast.vote.isSome &&
          decide (s.fast.voteTicks + 1 = voteResendDelay))) = true then
          (s.preHint nid).revote else []) := h
      split_ifs at h'
      · obtain ⟨o, ho, rfl⟩ := Fast.mem_revote h'
        exact .inl (.inr (.inr (.inl ⟨o, ho, rfl⟩)))
      · simp at h'
  rcases List.mem_append.1 h with h | h
  swap
  · exact .inl (.inr (.inl (Fast.mem_sendPing h)))
  rcases List.mem_append.1 h with h | h
  swap
  · have hl : p ∈ s.votePackets nid (s.fastSend nid).1.fast
        ((s.preCast nid).castVote nid s.ownReference s.validVotes (s.troOutputs.lookup 0).isSome).2 := h
    rcases votePackets_mem hl rfl with h | hv | hs
    swap
    · exact .inl (.inr (.inr (.inl hv)))
    rotate_right
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hs))))))))))
    rcases Fast.mem_castVote h with ⟨o, h1, h2⟩ | ⟨v, hp, h1, h2⟩ | ⟨b, h1, h2, h3⟩ |
        ⟨S, v, L, hp, h1, h2, h3⟩ | ⟨S, isFinal, body, h1, hfin, hmk, h2, h3⟩ | ⟨v, k, h1, -, hk, h3⟩ |
        ⟨v, hnid, hpno, h1, h3⟩ | ⟨b, h1, h2, hekr, h3⟩
    rotate_right
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        (.inl ⟨b, (fastSend_fast nid s).2.2.2.2 ▸ h1, (fastSend_fast nid s).2.2.2.1.trans h2, hekr, h3⟩))))))))))
    rotate_right
    · have hv := (fastSend_fast nid s).2.2.2.1.trans h1
      have hpno' : (s.fastSend nid).1.fast.preNomOut = some v := by
        have hp0 : s.fast.preNomOut = some v := by
          have hpc : (s.preCast nid).preNomOut = s.fast.preNomOut := by
            have h := Fast.fix_fields nid (s.troOutputs.lookup 0).isSome s.fast
            unfold preCast; rw [Fast.sendInput_fields]; dsimp only; rw [fixed, h]
          exact hpc.symm.trans hpno
        exact (fastSend_preNom_fields nid s).2.2 v hp0
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
        ⟨hnid, .inr (.inr ⟨hnid, v, hpno', hv, h3⟩)⟩)))))))))
    rotate_right
    · have hv := (fastSend_fast nid s).2.2.2.1.trans h1
      obtain ⟨fresh, -, ho, hf, -, -⟩ := fastSend_hintOut nid s
      have ho' : (s.fastSend nid).1.fast.hintOut = (s.preCast nid).hintOut := by
        rw [ho, hf (by rw [hv]; simp), List.append_nil, (preCast_hint nid s).1]
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨v, k, hv, by rw [ho']; exact hk, h3⟩))))))))
    rotate_right
    · have hv := (fastSend_fast nid s).2.2.2.1.trans h2
      obtain ⟨fresh, -, ho, hf, hfs, -⟩ := fastSend_hintOut nid s
      have ho' : (s.fastSend nid).1.fast.hintOut = (s.preCast nid).hintOut := by
        rw [ho, hf (by rw [hv]; simp), List.append_nil, (preCast_hint nid s).1]
      refine .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨S, (isFinal, body), ⟨?_, ?_⟩, hmk, hv, ?_⟩))))))
      · rw [(fastSend_fast nid s).2.2.2.2, ho']
        exact h1
      · intro hft
        have hfs' := hfin hft
        rw [(preCast_hint nid s).2.2.2.1] at hfs'
        exact (hfs hfs').2.1
      · rw [ho']
        exact h3
    · exact .inl (.inr (.inr (.inl ⟨o, (fastSend_fast nid s).2.2.2.1.trans h1, h2⟩)))
    · exact .inl (.inr (.inr (.inr ⟨v, hp, (fastSend_fast nid s).2.2.2.1.trans h1, h2⟩)))
    · refine .inr (.inr (.inl ⟨b, ?_, (fastSend_fast nid s).2.2.2.1.trans h2, h3⟩))
      rw [(fastSend_fast nid s).2.2.2.2]
      exact h1
    · refine .inr (.inr (.inr (.inl ⟨S, v, L, hp, ?_, (fastSend_fast nid s).2.2.2.1.trans h2, h3⟩)))
      rw [(fastSend_fast nid s).2.2.2.2]
      exact h1
  rcases List.mem_append.1 h with h | h
  · rcases Fast.mem_fix h with ⟨o, h1, h1s, h2⟩ | ⟨b, h1, h2⟩
    · refine .inr (.inr (.inr (.inr (.inl ⟨o, ?_, ?_, h2⟩))))
      · rw [(fastSend_fast nid s).2.2.2.2]
        exact h1
      · rw [(fastSend_fast nid s).2.2.2.2]
        exact h1s
    · refine .inr (.inr (.inr (.inr (.inr (.inl ⟨b, ?_, ?_⟩)))))
      · rw [(fastSend_fast nid s).2.2.2.2]
        exact h1
      · rcases h2 with rfl | ⟨⟨r, hr, hrb⟩ | hv, rfl⟩
        · exact .inl rfl
        · refine .inr ⟨.inl ⟨r, ?_, hrb⟩, rfl⟩
          rw [Fast.fix_fields] at hr
          exact hr
        · obtain ⟨hv, he⟩ := hv
          refine .inr ⟨.inr ⟨?_, he⟩, rfl⟩
          rw [Fast.fix_fields] at hv
          exact hv
  · refine .inl (.inl ?_)
    have hfix : (s.fixed nid).inSent = s.fast.inSent := by
      unfold fixed
      rw [Fast.fix_fields]
    rw [fastSend_adv_field, (fastSend_sent nid s).1, ← hfix]
    unfold preCast
    unfold Fast.sendInput at h ⊢
    cases h1 : (s.fixed nid).inSent
    · simp only [h1, Bool.false_eq_true, ite_false] at h ⊢
      cases ha : s.advertisement with
      | none => rw [ha] at h; simp at h
      | some v =>
        rw [ha] at h
        dsimp only at h ⊢
        by_cases h73 : (participants.length == 7 && fullStateSize == 3) = true
        · simp only [h73, ite_true] at h ⊢
          cases hp : s.proposal with
          | none => rw [hp] at h; simp at h
          | some pv =>
            rw [hp] at h
            dsimp only at h ⊢
            split_ifs at h ⊢
            · simp at h
            all_goals exact ⟨(slotCode nid s.validVotes pv, v), ⟨rfl, rfl, rfl⟩, List.mem_singleton.1 h⟩
        · simp only [h73, ite_false] at h ⊢
          exact ⟨(2 * nid + 1, v), ⟨rfl, rfl, rfl⟩, List.mem_singleton.1 h⟩
    · simp only [h1, ite_true] at h
      split_ifs at h <;> simp at h

variable [ConsensusValSerial] in
/-- A new row and a newly broadcast full state are sent. -/
theorem fastSend_grp_new {nid : ℕ} {s : Node} :
    (∀ b, (s.fastSend nid).1.fast.grp.row = some b →
      s.fast.grp.row = some b ∨ encodeCast b ∈ (s.fastSend nid).2 ∨
        (∃ v L, s.proposal = some v ∧ b = (b.1, .full (v :: L)) ∧
          (s.fastSend nid).1.fast.inSent = true ∧ encodeCastOwn b.1 v L ∈ (s.fastSend nid).2) ∨
        s.fast.rowResent = false) ∧
    ∀ o, (s.fastSend nid).1.fast.grp.state = some o →
      (s.fastSend nid).1.fast.grp.stateSent = true →
      (s.fast.grp.state = some o ∧ s.fast.grp.stateSent = true) ∨ encodeState o ∈ (s.fastSend nid).2 := by
  have hrow := (fastSend_fast nid s).2.2.2.2
  refine ⟨fun b h => ?_, fun o h hs => ?_⟩
  · by_cases hrs : s.fast.rowResent = false
    · exact .inr (.inr (.inr hrs))
    have hr : s.replacing (s.fastSend nid).1.fast ≠ true := by
      intro h
      obtain ⟨-, -, -, hr, -⟩ := replacing_spec h
      exact hrs hr
    rw [hrow] at h
    rcases Fast.castVote_new h with h | h | ⟨v, L, hp, hsent, hb, hown⟩ | hrs
    · exact .inl ((preCast_fields nid s).2.2.1.symm.trans h)
    · exact .inr (.inl (original_mem hr h))
    · refine .inr (.inr (.inl ⟨v, L, (Node.ownReference_spec.1 hp).1, hb, ?_,
        original_mem hr hown⟩))
      rw [(fastSend_sent nid s).1]
      exact hsent
    · exact .inr (.inr (.inr ((preCast_resent nid s).symm.trans hrs)))
  · rw [hrow] at h hs
    exact (Fast.fix_new h hs).imp id fun h => List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ h)))

variable [ConsensusValSerial] in
/-- On the fallback path, a send marks the row as sent again, and the first such send sends the row of
a node that has voted blank in full. -/
theorem fastSend_resend (nid : ℕ) (s : Node) :
    (s.fastSend nid).1.fast.rowResent = (s.fast.rowResent || (s.troOutputs.lookup 0).isSome) ∧
    (s.fast.rowResent = false → (s.troOutputs.lookup 0).isSome = true → ∀ b,
      (s.fastSend nid).1.fast.grp.row = some b → (s.fastSend nid).1.fast.vote = some none →
      encodeCast b ∈ (s.fastSend nid).2) := by
  refine ⟨rfl, fun h1 h2 b hb hv => ?_⟩
  refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_left _ ?_))))
  change encodeCast b ∈ (if ((s.troOutputs.lookup 0).isSome && !s.fast.rowResent) = true then
    (s.preHint nid).resend else [])
  rw [h1, h2]
  exact Fast.resend_mem hb hv


omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Every non-symbolic follower contributing to the shortcut supplied
an explicit endorsement and a decoded vote for the same value. -/
theorem _root_.Das.Fast.shortcut_spec {F : Fast} {v : ConsensusVal}
    (h : F.shortcut = some v) : F.Shortcut v := by
  unfold Fast.shortcut at h
  split at h
  · next hc =>
    have hv := List.find?_some h
    have hm := List.mem_of_find?_eq_some h
    obtain ⟨⟨j, w⟩, hj, he⟩ := List.mem_map.1 hm
    obtain ⟨hin, hj0⟩ := List.mem_filter.1 hj
    have h0 : j = 0 := of_decide_eq_true hj0
    have hw : w = v := he
    subst j
    subst w
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, inNats_iff] at hv
    have positive : ∀ i ∈ F.voters (isVoteFor v), (i, some v) ∈ F.voteMsgs := by
      intro i hi
      obtain ⟨_, o, ho, ht⟩ := Fast.mem_voters.1 hi
      rw [isVoteFor_iff.1 ht] at ho
      exact ho
    refine ⟨hc.1, hin, positive 0 hv.1, hc.2, ?_⟩
    intro i hi hi0 hi1
    rcases hv.2 i hi with heq | ⟨hmark, hmem⟩
    · exact (heq.elim hi0 hi1).elim
    · exact ⟨hmark, positive i hmem⟩
  · cases h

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

/-- Validation prepends entries, so a nonempty list keeps its oldest validated value. -/
theorem das_oldest_mono {st st' : (impl f).State} (hreach : (impl f).sem.Reachable st st')
    (nid : ℕ) {v : ConsensusVal} (hv : ((impl f).node st nid).validVotes.getLast? = some v) :
    ((impl f).node st' nid).validVotes.getLast? = some v := by
  induction hreach with
  | refl => exact hv
  | tail _ hstep ih =>
    cases step_cases hstep with
    | stutter hn | rbcActivate _ _ hn | rbcBroadcast _ _ hn | rbcByz _ _ _ hn
    | troActivate _ _ hn | troVote _ _ hn
    | troPropose _ _ hn | troAdversary _ hn => rw [hn]; exact ih
    | @addValidVote m w _ _ hn hn' =>
      by_cases he : nid = m
      · subst he
        rw [hn]
        simp [Node.addValidVote, List.getLast?_cons, ih]
      · rw [hn' _ he]; exact ih
    | @propose m w _ _ hn hn' =>
      by_cases he : nid = m
      · subst he
        rw [hn]
        split_ifs <;> exact ih
      · rw [hn' _ he]; exact ih
    | @«return» m _ _ _ _ hn hn' _ _ | @decide m _ _ hn hn'
    | @rbcDeliver m _ _ _ _ _ _ hn hn' | @act m _ _ _ _ _ _ hn hn'
    | @troDeliver m _ _ _ _ _ _ _ _ _ hn hn' =>
      by_cases he : nid = m
      · subst he
        rw [hn]
        simpa [Node.recvTroOutput, Node.setReturned] using ih
      · rw [hn' _ he]; exact ih

theorem das_ownReference_mono {st st' : (impl f).State} (hr : (impl f).sem.Reachable st st')
    (n : ℕ) {v : ConsensusVal} (h : ((impl f).node st n).ownReference = some v) :
    ((impl f).node st' n).ownReference = some v := by
  obtain ⟨hp, ho⟩ := Node.ownReference_spec.1 h
  apply Node.ownReference_spec.2
  exact ⟨(das_propose_mono hr n (by rw [hp]; simp)).symm.trans hp, das_oldest_mono hr n ho⟩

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
theorem decodeActivated_input (q : ByteString) : decodeActivated (253 :: 1 :: q) = none := rfl

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
theorem encodeInput_cases (nid : ℕ) (v : ConsensusVal) :
    (∃ b r, (b = 247 ∨ b = 248) ∧ 64 ≤ r.length ∧ encodeInput nid v = b :: r) ∨
      ∃ r, encodeInput nid v = 253 :: 1 :: r := by
  unfold encodeInput
  dsimp only
  split_ifs with hlen hfb
  · have h64 : (ConsensusValSerial.encode v).length = 64 := beq_iff_eq.1 hlen
    exact .inl ⟨247, _, .inl rfl, by simp [h64], rfl⟩
  · have h64 : (ConsensusValSerial.encode v).length = 64 := beq_iff_eq.1 hlen
    exact .inl ⟨248, _, .inr rfl, by simp [h64], rfl⟩
  · exact .inr ⟨_, rfl⟩
  · exact .inr ⟨_, rfl⟩

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
theorem decodeActivated_encodeInput (nid : ℕ) (v : ConsensusVal) :
    decodeActivated (encodeInput nid v) = none := by
  rcases encodeInput_cases nid v with ⟨b, r, rfl | rfl, -, h⟩ | ⟨r, h⟩ <;> rw [h] <;> rfl

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
theorem decodeInputMsg_some_cases {p : ByteString} {v : ConsensusVal}
    (h : decodeInputMsg p = some v) :
    (∃ b r, (b = 247 ∨ b = 248) ∧ 64 ≤ r.length ∧ p = b :: r) ∨ ∃ r, p = 253 :: 1 :: r := by
  cases p with
  | nil => simp [decodeInputMsg] at h
  | cons b q =>
    by_cases h248 : b = 248
    · subst h248
      simp only [decodeInputMsg] at h
      split_ifs at h with hlen
      exact .inl ⟨248, q, .inr rfl, of_decide_eq_true hlen, rfl⟩
    · by_cases h247 : b = 247
      · subst h247
        simp only [decodeInputMsg] at h
        split_ifs at h with hlen
        exact .inl ⟨247, q, .inl rfl, of_decide_eq_true hlen, rfl⟩
      · cases q with
        | nil => simp [decodeInputMsg, h248, h247] at h
        | cons c r =>
          by_cases h253 : b = 253
          · subst h253
            by_cases h1 : c = 1
            · subst h1; exact .inr ⟨r, rfl⟩
            · unfold decodeInputMsg at h; simp [h1] at h
          · unfold decodeInputMsg at h; simp [h248, h247, h253] at h

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
theorem decodeInputMsg_encodeCastOwn (S : List ℕ) (v : ConsensusVal) (L : List ConsensusVal) :
    decodeInputMsg (encodeCastOwn S v L) = none := by
  by_contra h
  cases hd : decodeInputMsg (encodeCastOwn S v L) with
  | none => exact h hd
  | some w =>
    rcases decodeInputMsg_some_cases hd with ⟨b, r, rfl | rfl, -, heq⟩ | ⟨r, heq⟩
    · rcases encodeCastOwn_decode (n := S.length) (v := v) (L := L) (Nat.le_refl _) with ⟨hdec, -⟩ | ⟨-, hdec⟩
      · rw [heq] at hdec; simp [decodeOwnRow] at hdec
      · rw [heq] at hdec; simp [decodeRow] at hdec
    · rcases encodeCastOwn_decode (n := S.length) (v := v) (L := L) (Nat.le_refl _) with ⟨hdec, -⟩ | ⟨-, hdec⟩
      · rw [heq] at hdec; simp [decodeOwnRow] at hdec
      · rw [heq] at hdec; simp [decodeRow] at hdec
    · exact encodeCastOwn_ne_253 (sub := 1) (by decide) (by decide) (by decide) heq

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
theorem decodeInputMsg_encodeVoteOwnFor (nid : ℕ) :
    decodeInputMsg (encodeVoteOwnFor nid) = none := by
  unfold encodeVoteOwnFor encodeVoteOwn; split_ifs <;> simp [decodeInputMsg]

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
theorem encodeInput_disjoint (nid : ℕ) (v : ConsensusVal) (n : ℕ) :
    decodeVoteSome (encodeInput nid v) = none ∧
    decodeRow n (encodeInput nid v) = none ∧
    decodeOwnRow n (encodeInput nid v) = none ∧
    decodeBallot n (encodeInput nid v) = none ∧
    decodeAck n (encodeInput nid v) = none ∧
    decodeHint (encodeInput nid v) = none ∧
    (∀ src, decodeHintRow n src (encodeInput nid v) = none) ∧
    decodeHintVote (encodeInput nid v) = none ∧
    decodePreNomVal (encodeInput nid v) = none ∧
    decodePreNomHint (encodeInput nid v) = none ∧
    encodeInput nid v ≠ [] ∧
    encodeInput nid v ≠ [80] ∧
    encodeInput nid v ≠ encodeVoteOwn := by
  rcases encodeInput_cases nid v with ⟨b, r, rfl | rfl, hlen, h⟩ | ⟨r, h⟩ <;> rw [h]
  · cases r with
    | nil => simp at hlen
    | cons a as =>
      cases as with
      | nil => simp at hlen
      | cons c cs =>
        refine ⟨by simp [decodeVoteSome], by simp [decodeRow], by simp [decodeOwnRow],
          by simp [decodeBallot], by simp [decodeAck], by simp [decodeHint],
          fun _ => by simp [decodeHintRow, unpackHintRow1Tag, unpackHintRow2Tag],
          by simp [decodeHintVote], by simp [decodePreNomVal],
          by simp [decodePreNomHint], by simp, by simp, by simp [encodeVoteOwn]⟩
  · cases r with
    | nil => simp at hlen
    | cons a as =>
      cases as with
      | nil => simp at hlen
      | cons c cs =>
        refine ⟨by simp [decodeVoteSome], by simp [decodeRow], by simp [decodeOwnRow],
          by simp [decodeBallot], by simp [decodeAck], by simp [decodeHint],
          fun _ => by simp [decodeHintRow, unpackHintRow1Tag, unpackHintRow2Tag],
          by simp [decodeHintVote], by simp [decodePreNomVal],
          by simp [decodePreNomHint], by simp, by simp, by simp [encodeVoteOwn]⟩
  · refine ⟨by simp [decodeVoteSome], by simp [decodeRow], by simp [decodeOwnRow],
      by simp [decodeBallot], by simp [decodeAck], by simp [decodeHint],
      fun _ => by cases r <;> simp [decodeHintRow, unpackHintRow1Tag, unpackHintRow2Tag],
      by simp [decodeHintVote], by cases r <;> simp [decodePreNomVal],
      by simp [decodePreNomHint], by simp, by simp, by simp [encodeVoteOwn]⟩

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
theorem encodeInput_ne_253_ne {nid : ℕ} {v : ConsensusVal} {sub : UInt8} {q : ByteString}
    (h1 : sub ≠ 1) : encodeInput nid v ≠ 253 :: sub :: q := by
  rcases encodeInput_cases nid v with ⟨b, r, rfl | rfl, -, h⟩ | ⟨r, h⟩ <;> rw [h]
  · simp
  · simp
  · intro heq; exact h1 (List.cons.inj (List.cons.inj heq).2).1.symm

omit [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
theorem encodePreNomHint_cases (k : ℕ) :
    (∃ b : UInt8, 127 ≤ b.toNat ∧ b.toNat < 190 ∧ (b.toNat - 127) % 3 ≠ 0 ∧
      encodePreNomHint k = [b]) ∨
    ∃ b r, encodePreNomHint k = 252 :: b :: r := by
  unfold encodePreNomHint
  split_ifs with hk
  · have hlt : 127 + (k / 2) * 3 + (k % 2 + 1) < 256 := by omega
    have hto : (127 + (k / 2) * 3 + (k % 2 + 1)).toUInt8.toNat =
        127 + (k / 2) * 3 + (k % 2 + 1) := by
      simp [Nat.toUInt8, Nat.mod_eq_of_lt hlt]
    exact .inl ⟨_, by omega, by omega, by omega, rfl⟩
  · have hne : Serialize.encodeNat k ≠ [] := by unfold Serialize.encodeNat; split_ifs <;> simp
    cases he : Serialize.encodeNat k with
    | nil => exact absurd he hne
    | cons b r => exact .inr ⟨b, r, rfl⟩

omit [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
theorem decodeActivated_encodePing : decodeActivated encodePing = none := rfl

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
theorem decodeActivated_encodeVote (o : Option ConsensusVal) :
    decodeActivated (encodeVote o) = none := by
  cases o with
  | none => rfl
  | some v =>
    rcases encodeVote_some_cases v with ⟨c, r, -, -, hb, h⟩ | ⟨c, r, -, -, -, h⟩ | h <;> rw [h]
    · exact decodeActivated_of_ne (fun hc => by rw [hc] at hb; simp at hb)
    · rfl
    · rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.encodeVoteOwnFor_ne_253 {nid : ℕ} {q : ByteString} :
    encodeVoteOwnFor nid ≠ 253 :: q := by
  unfold encodeVoteOwnFor encodeVoteOwn; split_ifs <;> simp

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.isRowAck_encodeVoteOwnFor (nid : ℕ) :
    isRowAck nid (encodeVoteOwnFor nid) = false := by
  unfold isRowAck encodeVoteOwnFor encodeVoteOwn
  cases hzv : isZeroVoteOwn nid <;> simp [hzv]

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.isVoteOwn_encodeRowAckFor (nid : ℕ) :
    isVoteOwn nid (encodeRowAckFor nid) = false := by
  unfold isVoteOwn encodeRowAckFor encodeVoteOwn
  cases hzv : isZeroVoteOwn nid <;> split_ifs <;> simp_all

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.decodeVoteSome_encodeVoteOwnFor (nid : ℕ) :
    decodeVoteSome (encodeVoteOwnFor nid) = none := by
  unfold encodeVoteOwnFor encodeVoteOwn; split_ifs <;> simp [decodeVoteSome]

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.decodeRow_encodeVoteOwnFor (n nid : ℕ) :
    decodeRow n (encodeVoteOwnFor nid) = none := by
  unfold encodeVoteOwnFor encodeVoteOwn; split_ifs <;> simp [decodeRow]

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.decodeOwnRow_encodeVoteOwnFor (n nid : ℕ) :
    decodeOwnRow n (encodeVoteOwnFor nid) = none := by
  unfold encodeVoteOwnFor encodeVoteOwn; split_ifs <;> simp [decodeOwnRow]

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.decodeBallot_encodeVoteOwnFor (n nid : ℕ) :
    decodeBallot n (encodeVoteOwnFor nid) = none := by
  unfold encodeVoteOwnFor encodeVoteOwn; split_ifs <;> simp [decodeBallot]

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.decodeAck_encodeVoteOwnFor (n nid : ℕ) :
    decodeAck n (encodeVoteOwnFor nid) = none := by
  unfold encodeVoteOwnFor encodeVoteOwn; split_ifs <;> simp [decodeAck]

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.decodeHint_encodeVoteOwnFor (nid : ℕ) :
    decodeHint (encodeVoteOwnFor nid) = none := by
  unfold encodeVoteOwnFor encodeVoteOwn; split_ifs <;> simp [decodeHint]

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.decodeHintRow_encodeVoteOwnFor (n src nid : ℕ) :
    decodeHintRow n src (encodeVoteOwnFor nid) = none := by
  unfold encodeVoteOwnFor encodeVoteOwn; split_ifs <;> simp [decodeHintRow]

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.decodeHintVote_encodeVoteOwnFor (nid : ℕ) :
    decodeHintVote (encodeVoteOwnFor nid) = none := by
  unfold encodeVoteOwnFor encodeVoteOwn; split_ifs <;> simp [decodeHintVote]

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.decodeActivated_encodeVoteOwnFor (nid : ℕ) :
    decodeActivated (encodeVoteOwnFor nid) = none := by
  unfold encodeVoteOwnFor encodeVoteOwn; split_ifs <;> simp [decodeActivated]

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.decodePreNomVal_encodeVoteOwnFor (nid : ℕ) :
    decodePreNomVal (encodeVoteOwnFor nid) = none := by
  unfold encodeVoteOwnFor encodeVoteOwn; split_ifs <;> simp [decodePreNomVal]

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.decodePreNomHint_encodeVoteOwnFor (nid : ℕ) :
    decodePreNomHint (encodeVoteOwnFor nid) = none := by
  unfold encodeVoteOwnFor encodeVoteOwn; split_ifs <;> simp [decodePreNomHint]

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.encodeRowAckFor_ne_253 {nid : ℕ} {q : ByteString} :
    encodeRowAckFor nid ≠ 253 :: q := by
  unfold encodeRowAckFor; split_ifs <;> simp

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.encodeRowAckFor_ne_voteOwn {nid : ℕ} :
    encodeRowAckFor nid ≠ encodeVoteOwn := by
  unfold encodeRowAckFor encodeVoteOwn; split_ifs <;> simp

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.decodeVoteSome_encodeRowAckFor (nid : ℕ) :
    decodeVoteSome (encodeRowAckFor nid) = none := by
  unfold encodeRowAckFor; split_ifs <;> simp [decodeVoteSome]

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.decodeRow_encodeRowAckFor (n nid : ℕ) :
    decodeRow n (encodeRowAckFor nid) = none := by
  unfold encodeRowAckFor; split_ifs <;> simp [decodeRow]

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.decodeOwnRow_encodeRowAckFor (n nid : ℕ) :
    decodeOwnRow n (encodeRowAckFor nid) = none := by
  unfold encodeRowAckFor; split_ifs <;> simp [decodeOwnRow]

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.decodeBallot_encodeRowAckFor (n nid : ℕ) :
    decodeBallot n (encodeRowAckFor nid) = none := by
  unfold encodeRowAckFor; split_ifs <;> simp [decodeBallot]

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.decodeAck_encodeRowAckFor (n nid : ℕ) :
    decodeAck n (encodeRowAckFor nid) = none := by
  unfold encodeRowAckFor; split_ifs <;> simp [decodeAck]

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.decodeHint_encodeRowAckFor (nid : ℕ) :
    decodeHint (encodeRowAckFor nid) = none := by
  unfold encodeRowAckFor; split_ifs <;> simp [decodeHint]

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.decodeHintRow_encodeRowAckFor (n src nid : ℕ) :
    decodeHintRow n src (encodeRowAckFor nid) = none := by
  unfold encodeRowAckFor; split_ifs <;> simp [decodeHintRow]

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.decodeHintVote_encodeRowAckFor (nid : ℕ) :
    decodeHintVote (encodeRowAckFor nid) = none := by
  unfold encodeRowAckFor; split_ifs <;> simp [decodeHintVote]

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.decodeActivated_encodeRowAckFor (nid : ℕ) :
    decodeActivated (encodeRowAckFor nid) = none := by
  unfold encodeRowAckFor; split_ifs <;> simp [decodeActivated]

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.decodePreNomVal_encodeRowAckFor (nid : ℕ) :
    decodePreNomVal (encodeRowAckFor nid) = none := by
  unfold encodeRowAckFor; split_ifs <;> simp [decodePreNomVal]

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.decodePreNomHint_encodeRowAckFor (nid : ℕ) :
    decodePreNomHint (encodeRowAckFor nid) = none := by
  unfold encodeRowAckFor; split_ifs <;> simp [decodePreNomHint]

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.isZeroVoteOwn_of_isZeroStubRow {nid : ℕ} (h : isZeroStubRow nid = true) :
    isZeroVoteOwn nid = false ∧ isZeroPreNom nid = false := by
  have he : nid = 6 := by
    simpa only [isZeroStubRow, beq_iff_eq] using h
  subst he
  exact ⟨rfl, rfl⟩

theorem _root_.Das.PreNomMsg.ne_253 {nid : ℕ} {p : ByteString} {F : Fast}
    (h : PreNomMsg nid p F) {sub : UInt8} {q : ByteString} (h23 : sub ≠ 23) :
    p ≠ 253 :: sub :: q := by
  rcases h with ⟨-, ⟨u, -, rfl⟩ | ⟨u, k, -, -, rfl⟩ | ⟨-, u, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩ | hsym
  · unfold encodePreNomVal; cases ConsensusValSerial.encode u with
    | nil => intro heq; exact h23 (List.cons.inj (List.cons.inj heq).2).1.symm
    | cons _ _ => simp
  · rcases encodePreNomHint_cases k with ⟨b, -, -, -, h⟩ | ⟨b, r, h⟩ <;> rw [h] <;> simp
  · simp [encodeVotePreNom]
  · simp
  · obtain ⟨op, tail, rfl⟩ := hsym.tag
    intro heq
    exact h23 (List.cons.inj (List.cons.inj heq).2).1.symm

theorem _root_.Das.PreNomMsg.not_isVoteOwn {nid : ℕ} {p : ByteString} {F : Fast}
    (h : PreNomMsg nid p F) : isVoteOwn nid p = false := by
  rcases h with ⟨hpn, -⟩ | ⟨b, -, -, ⟨hzs, -, -⟩, rfl⟩ | hsym
  · simp [isZeroPreNom] at hpn
  · have hzv := (isZeroVoteOwn_of_isZeroStubRow hzs).1
    simp [isVoteOwn, encodeVoteOwn, hzv]
  · obtain ⟨op, tail, rfl⟩ := hsym.tag
    simp [isVoteOwn, encodeVoteOwn]

theorem _root_.Das.PreNomMsg.ne_voteOwn {nid : ℕ} {p : ByteString} {F : Fast}
    (h : PreNomMsg nid p F) : p ≠ encodeVoteOwn := by
  rcases h with ⟨-, ⟨u, -, rfl⟩ | ⟨u, k, -, -, rfl⟩ | ⟨-, u, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩ | hsym
  · unfold encodePreNomVal; cases ConsensusValSerial.encode u <;> simp [encodeVoteOwn]
  · rcases encodePreNomHint_cases k with ⟨b, hge, -, -, h⟩ | ⟨b, r, h⟩ <;> rw [h]
    · have hne : b ≠ 126 := fun heq => by rw [heq] at hge; simp at hge
      simp [encodeVoteOwn, hne]
    · simp [encodeVoteOwn]
  · simp [encodeVotePreNom, encodeVoteOwn]
  · simp [encodeVoteOwn]
  · obtain ⟨op, tail, rfl⟩ := hsym.tag
    simp [encodeVoteOwn]

theorem _root_.Das.PreNomMsg.decodeVoteSome {nid : ℕ} {p : ByteString} {F : Fast}
    (h : PreNomMsg nid p F) : Das.decodeVoteSome p = none := by
  rcases h with ⟨-, ⟨u, -, rfl⟩ | ⟨u, k, -, -, rfl⟩ | ⟨-, u, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩ | hsym
  · unfold encodePreNomVal; split <;> rfl
  · rcases encodePreNomHint_cases k with ⟨b, -, -, -, h⟩ | ⟨b, r, h⟩ <;> rw [h]
    · simp [Das.decodeVoteSome]
    · simp [Das.decodeVoteSome]
  · rfl
  · rfl
  · obtain ⟨op, tail, rfl⟩ := hsym.tag
    rfl

theorem _root_.Das.PreNomMsg.decodeRow {nid : ℕ} {p : ByteString} {F : Fast} (n : ℕ)
    (h : PreNomMsg nid p F) : Das.decodeRow n p = none := by
  rcases h with ⟨-, ⟨u, -, rfl⟩ | ⟨u, k, -, -, rfl⟩ | ⟨-, u, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩ | hsym
  · unfold encodePreNomVal; split <;> rfl
  · rcases encodePreNomHint_cases k with ⟨b, -, hlt, hrem, h⟩ | ⟨b, r, h⟩ <;> rw [h]
    · have hne : b ≠ 253 := fun heq => by rw [heq] at hlt; simp at hlt
      simp only [Das.decodeRow, hne, ite_false]
      split_ifs
      · simp [decodeComb16Vals3, hrem]
      · rfl
    · simp [Das.decodeRow]
  · rfl
  · rfl
  · obtain ⟨op, tail, rfl⟩ := hsym.tag
    rfl

theorem _root_.Das.PreNomMsg.decodeOwnRow {nid : ℕ} {p : ByteString} {F : Fast} (n : ℕ)
    (_h : PreNomMsg nid p F) : Das.decodeOwnRow n p = none := rfl

theorem _root_.Das.PreNomMsg.decodeBallot {nid : ℕ} {p : ByteString} {F : Fast} (n : ℕ)
    (h : PreNomMsg nid p F) : Das.decodeBallot n p = none := by
  rcases h with ⟨-, ⟨u, -, rfl⟩ | ⟨u, k, -, -, rfl⟩ | ⟨-, u, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩ | hsym
  · unfold encodePreNomVal; split <;> rfl
  · rcases encodePreNomHint_cases k with ⟨b, -, hlt, -, h⟩ | ⟨b, r, h⟩ <;> rw [h]
    · have hne : b ≠ 253 := fun heq => by rw [heq] at hlt; simp at hlt
      have hnl : ¬ 211 ≤ b.toNat := by omega
      simp [Das.decodeBallot, hne, hnl]
    · simp [Das.decodeBallot]
  · rfl
  · rfl
  · obtain ⟨op, tail, rfl⟩ := hsym.tag
    rfl

theorem _root_.Das.PreNomMsg.decodeAck {nid : ℕ} {p : ByteString} {F : Fast} (n : ℕ)
    (h : PreNomMsg nid p F) : Das.decodeAck n p = none := by
  rcases h with ⟨-, ⟨u, -, rfl⟩ | ⟨u, k, -, -, rfl⟩ | ⟨-, u, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩ | hsym
  · unfold encodePreNomVal; split <;> rfl
  · rcases encodePreNomHint_cases k with ⟨b, -, hlt, -, h⟩ | ⟨b, r, h⟩ <;> rw [h]
    · have hne : b ≠ 253 := fun heq => by rw [heq] at hlt; simp at hlt
      have hnl : ¬ 232 ≤ b.toNat := by omega
      simp [Das.decodeAck, hne, hnl]
    · simp [Das.decodeAck]
  · rfl
  · rfl
  · obtain ⟨op, tail, rfl⟩ := hsym.tag
    rfl

theorem _root_.Das.PreNomMsg.decodeHint {nid : ℕ} {p : ByteString} {F : Fast}
    (h : PreNomMsg nid p F) : Das.decodeHint p = none := by
  rcases h with ⟨-, ⟨u, -, rfl⟩ | ⟨u, k, -, -, rfl⟩ | ⟨-, u, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩ | hsym
  · unfold encodePreNomVal; split <;> simp [Das.decodeHint]
  · rcases encodePreNomHint_cases k with ⟨b, -, hlt, -, h⟩ | ⟨b, r, h⟩ <;> rw [h]
    · exact decodeHint_of_lt (.inr (.inr (.inr ⟨by omega, by simp⟩)))
    · simp [Das.decodeHint]
  · rfl
  · rfl
  · obtain ⟨op, tail, rfl⟩ := hsym.tag
    simp [Das.decodeHint]

theorem _root_.Das.PreNomMsg.decodeHintRow {nid : ℕ} {p : ByteString} {F : Fast} (n src : ℕ)
    (h : PreNomMsg nid p F) : Das.decodeHintRow n src p = none := by
  rcases h with ⟨-, ⟨u, -, rfl⟩ | ⟨u, k, -, -, rfl⟩ | ⟨-, u, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩ | hsym
  · unfold encodePreNomVal; split
    · rfl
    · next b bs _ => cases bs <;> simp [Das.decodeHintRow, unpackHintRow1Tag, unpackHintRow2Tag]
  · rcases encodePreNomHint_cases k with ⟨b, hge, -, -, h⟩ | ⟨b, r, h⟩ <;> rw [h]
    · have h1 : ¬ b.toNat < 104 := by omega
      have h2 : ¬ b.toNat < 125 := by omega
      simp [Das.decodeHintRow, h1, h2]
    · cases r <;> simp [Das.decodeHintRow, unpackHintRow1Tag, unpackHintRow2Tag]
  · rfl
  · rfl
  · obtain ⟨op, tail, rfl⟩ := hsym.tag
    simp [Das.decodeHintRow, unpackHintRow1Tag, unpackHintRow2Tag]

theorem _root_.Das.PreNomMsg.decodeHintVote {nid : ℕ} {p : ByteString} {F : Fast}
    (h : PreNomMsg nid p F) : Das.decodeHintVote p = none := by
  rcases h with ⟨-, ⟨u, -, rfl⟩ | ⟨u, k, -, -, rfl⟩ | ⟨-, u, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩ | hsym
  · unfold encodePreNomVal; split
    · rfl
    · unfold Das.decodeHintVote; split <;> simp_all
  · rcases encodePreNomHint_cases k with ⟨b, hge, -, -, h⟩ | ⟨b, r, h⟩ <;> rw [h]
    · have h1 : ¬ b.toNat < 80 := by omega
      simp [Das.decodeHintVote, h1]
    · simp [Das.decodeHintVote]
  · rfl
  · rfl
  · obtain ⟨op, tail, rfl⟩ := hsym.tag
    rfl

theorem _root_.Das.PreNomMsg.decodeActivated {nid : ℕ} {p : ByteString} {F : Fast}
    (h : PreNomMsg nid p F) : decodeActivated p = none := by
  rcases h with ⟨-, ⟨u, -, rfl⟩ | ⟨u, k, -, -, rfl⟩ | ⟨-, u, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩ | hsym
  · unfold encodePreNomVal; split <;> rfl
  · rcases encodePreNomHint_cases k with ⟨b, -, hlt, -, h⟩ | ⟨b, r, h⟩ <;> rw [h]
    · exact decodeActivated_of_ne (fun heq => by rw [heq] at hlt; simp at hlt)
    · rfl
  · rfl
  · rfl
  · obtain ⟨op, tail, rfl⟩ := hsym.tag
    rfl

theorem _root_.Das.PreNomMsg.not_isRowAck {nid : ℕ} {p : ByteString} {F : Fast}
    (h : PreNomMsg nid p F) : isRowAck nid p = false := by
  rcases h with ⟨-, ⟨u, -, rfl⟩ | ⟨u, k, -, -, rfl⟩ | ⟨hzp, u, -, -, rfl⟩⟩ | ⟨b, -, -, ⟨hzs, -, -⟩, rfl⟩ | hsym
  · unfold encodePreNomVal; cases ConsensusValSerial.encode u <;> simp [isRowAck]
  · rcases encodePreNomHint_cases k with ⟨b, hge, -, -, h⟩ | ⟨b, r, h⟩ <;> rw [h]
    · have hne : b ≠ 80 := fun heq => by rw [heq] at hge; simp at hge
      simp [isRowAck, hne]
    · simp [isRowAck]
  · simp [encodeVotePreNom, isRowAck, hzp]
  · simp [isRowAck, hzs]
  · obtain ⟨op, tail, rfl⟩ := hsym.tag
    simp [isRowAck]

theorem _root_.Das.PreNomMsg.decodeInputMsg {nid : ℕ} {p : ByteString} {F : Fast}
    (h : PreNomMsg nid p F) : Das.decodeInputMsg p = none := by
  rcases h with ⟨-, ⟨u, -, rfl⟩ | ⟨u, k, -, -, rfl⟩ | ⟨-, u, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩ | hsym
  · unfold encodePreNomVal; cases ConsensusValSerial.encode u <;> simp [Das.decodeInputMsg]
  · rcases encodePreNomHint_cases k with ⟨b, -, hlt, -, h⟩ | ⟨b, r, h⟩ <;> rw [h]
    · have h1 : b ≠ 248 := fun heq => by rw [heq] at hlt; simp at hlt
      have h2 : b ≠ 253 := fun heq => by rw [heq] at hlt; simp at hlt
      unfold Das.decodeInputMsg; split <;> simp_all
    · simp [Das.decodeInputMsg]
  · simp [encodeVotePreNom, Das.decodeInputMsg]
  · simp [Das.decodeInputMsg]
  · obtain ⟨op, tail, rfl⟩ := hsym.tag
    rfl

/-- The messages of `J`: a send by an honest node broadcasts `<Activated, r>` for the newly
activated rounds, its input, its ping, its vote and the messages of the group decision and of the lock, and byzantine nodes send
anything. -/
theorem step_sent {st st' : (impl f).State} (h : (impl f).sem.step st st') :
    ∀ msg ∈ st'.1.1.sent, msg ∈ st.1.1.sent ∨ nodeIsByz msg.1 = true ∨
      (∃ r ∈ ((impl f).node st msg.1).activate.2, msg.2 = encodeActivated r ∧
        (impl f).node st' msg.1 = (((impl f).node st msg.1).activate.1.fastSend msg.1).1) ∨
      (∃ kv : ℕ × ConsensusVal, (((impl f).node st msg.1).advertisement = some kv.2 ∧
          ((impl f).node st' msg.1).fast.endorsements.advertised = some kv.2 ∧
          ((impl f).node st' msg.1).fast.inSent = true) ∧
        msg.2 = encodeInput kv.1 kv.2) ∨
      msg.2 = encodePing ∨
      (∃ o, ((impl f).node st' msg.1).fast.vote = some o ∧ msg.2 = encodeVote o) ∨
      (∃ v, ((impl f).node st msg.1).ownReference = some v ∧
        ((impl f).node st' msg.1).fast.vote = some (some v) ∧ msg.2 = encodeVoteOwnFor msg.1) ∨
      (∃ v, ((impl f).node st' msg.1).fast.lock.cand = some v ∧ msg.2 = encodeCand v) ∨
      (∃ o, ((impl f).node st' msg.1).fast.lock.mark = some o ∧ msg.2 = encodeMark o) ∨
      (∃ b, ((impl f).node st' msg.1).fast.grp.row = some b ∧
        ((impl f).node st' msg.1).fast.vote = some none ∧ msg.2 = encodeCast b) ∨
      (∃ S v L, ((impl f).node st msg.1).ownReference = some v ∧
        ((impl f).node st' msg.1).fast.grp.row = some (S, .full (v :: L)) ∧
        ((impl f).node st' msg.1).fast.vote = some none ∧ msg.2 = encodeCastOwn S v L) ∨
      (∃ o, ((impl f).node st' msg.1).fast.grp.state = some o ∧
        ((impl f).node st' msg.1).fast.grp.stateSent = true ∧ msg.2 = encodeState o) ∨
      (∃ b, ((impl f).node st' msg.1).fast.grp.state = some (some b) ∧
        (msg.2 = encodeAck b.1 ∨
          ((∃ r, ((impl f).node st msg.1).fast.grp.row = some r ∧ r.1 = b.1) ∨
            ((impl f).node st msg.1).fast.vote = some (some b.2) ∧
              ((impl f).node st msg.1).fast.RelayReady msg.1 b.2) ∧ msg.2 = encodeRowAckFor msg.1)) ∨
      (∃ (S : List ℕ) (ib : Bool × RowBody),
        (((impl f).node st' msg.1).fast.grp.row =
            some (S, resolveHintBody ((impl f).node st' msg.1).fast.hintOut ib.2) ∧
          (ib.1 = true → ((impl f).node st' msg.1).fast.hintFinalSent = true)) ∧
        nodesOfMask (maskOfNodes S) = S ∧ ((impl f).node st' msg.1).fast.vote = some none ∧
        msg.2 = encodeHintRow msg.1 S ((impl f).node st' msg.1).fast.hintOut.length ib.1 ib.2) ∨
      (∃ (ip : Bool × ℕ) (fresh : List ConsensusVal),
        (((impl f).node st' msg.1).fast.hintOut = ((impl f).node st msg.1).fast.hintOut ++ fresh ∧
          ((impl f).node st' msg.1).fast.hintCount = ip.2 + 1 ∧
          ip.2 = ((impl f).node st msg.1).fast.hintCount ∧
          (ip.1 = true → ((impl f).node st' msg.1).fast.hintFinalSent = true)) ∧
        msg.2 = encodeHint ip.1 ip.2 fresh) ∨
      (∃ v k, ((impl f).node st' msg.1).fast.vote = some (some v) ∧
        hintVoteAt ((impl f).node st' msg.1).fast.hintOut (transmittedKey k) = some v ∧ msg.2 = encodeHintVote k) ∨
      PreNomMsg msg.1 msg.2 ((impl f).node st' msg.1).fast := by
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
            · rcases Node.mem_fastSend hp with (⟨v, hv, rfl⟩ | rfl | ⟨o, ho, rfl⟩ | ⟨v, hpv, hv, rfl⟩) |
                (⟨v, hv, rfl⟩ | ⟨o, ho, rfl⟩) | ⟨b, hb, hv, rfl⟩ | ⟨S, v, L, hpv, hb, hv, rfl⟩ |
                ⟨o, ho, hos, rfl⟩ | ⟨b, hb, hack⟩ | ⟨S, late, hb, hmk, hv, rfl⟩ | ⟨pre, fresh, ho, rfl⟩ |
                ⟨v, k, hv, hk, rfl⟩ | hpn
              · obtain ⟨had, hvalue, hsent⟩ := hv
                rw [(Node.activate_eq _).1] at had
                refine .inr (.inr (.inr (.inl ⟨v, ⟨had, ?_, ?_⟩, rfl⟩)))
                · exact (congrArg (fun x : Node => x.fast.endorsements.advertised) hnode).trans hvalue
                · exact (congrArg (fun x : Node => x.fast.inSent) hnode).trans hsent
              · exact .inr (.inr (.inr (.inr (.inl rfl))))
              · refine .inr (.inr (.inr (.inr (.inr (.inl ⟨o, ?_, rfl⟩)))))
                exact (congrArg (fun x : Node => x.fast.vote) hnode).trans ho
              · rw [(Node.activate_eq _).1] at hpv
                refine .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨v, hpv, ?_, rfl⟩))))))
                exact (congrArg (fun x : Node => x.fast.vote) hnode).trans hv
              · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨v, ?_, rfl⟩)))))))
                exact (congrArg (fun x : Node => x.fast.lock.cand) hnode).trans hv
              · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨o, ?_, rfl⟩))))))))
                exact (congrArg (fun x : Node => x.fast.lock.mark) hnode).trans ho
              · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨b, ?_, ?_, rfl⟩)))))))))
                · exact (congrArg (fun x : Node => x.fast.grp.row) hnode).trans hb
                · exact (congrArg (fun x : Node => x.fast.vote) hnode).trans hv
              · rw [(Node.activate_eq _).1] at hpv
                refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨S, v, L, hpv, ?_, ?_, rfl⟩))))))))))
                · exact (congrArg (fun x : Node => x.fast.grp.row) hnode).trans hb
                · exact (congrArg (fun x : Node => x.fast.vote) hnode).trans hv
              · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨o, ?_, ?_, rfl⟩)))))))))))
                · exact (congrArg (fun x : Node => x.fast.grp.state) hnode).trans ho
                · exact (congrArg (fun x : Node => x.fast.grp.stateSent) hnode).trans hos
              · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨b, ?_, ?_⟩))))))))))))
                · exact (congrArg (fun x : Node => x.fast.grp.state) hnode).trans hb
                · rcases hack with rfl | ⟨⟨r, hr, hrb⟩ | hv, rfl⟩
                  · exact .inl rfl
                  · rw [(Node.activate_eq _).1] at hr
                    exact .inr ⟨.inl ⟨r, hr, hrb⟩, rfl⟩
                  · rw [(Node.activate_eq _).1] at hv
                    exact .inr ⟨.inr hv, rfl⟩
              · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
                  ⟨S, late, ⟨?_, ?_⟩, hmk, ?_, ?_⟩)))))))))))))
                · rw [hnode]; exact hb.1
                · intro hft; rw [hnode]; exact hb.2 hft
                · rw [hnode]; exact hv
                · rw [hnode]
              · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
                  ⟨pre, fresh, ⟨?_, ?_, ?_, ?_⟩, rfl⟩))))))))))))))
                · rw [hnode, ho.1, (Node.activate_eq _).1]
                · rw [hnode]; exact ho.2.1
                · rw [ho.2.2.1, (Node.activate_eq _).1]
                · intro hft; rw [hnode]; exact ho.2.2.2 hft
              · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
                  ⟨v, k, ?_, ?_, rfl⟩)))))))))))))))
                · rw [hnode]
                  exact hv
                · rw [hnode]
                  exact hk
              · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
                  (by rw [hnode]; exact hpn))))))))))))))))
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
        ((impl f).node st' n).fast.lock = (((impl f).node st n).fast.lock.send
          (((impl f).node st n).fastSend n).1.candInput
          (((impl f).node st n).troOutputs.lookup 0).isSome).1) ∨
        ∃ msg ∈ st.1.1.sent, ((impl f).node st' n).fast.lock =
          ((impl f).node st n).fast.lock.recv participants.length msg.1 msg.2)) := by
  rcases step_fast hstep n with e1 | ⟨hn, e1 | ⟨msg, hm, e1⟩⟩
  · rw [e1]
    exact .inl rfl
  · refine .inr ⟨hn, .inl ⟨e1, ?_⟩⟩
    rw [e1]
    exact (Node.fastSend_lock _ _).1
  · rw [e1]
    exact (Node.handleMsg_lock msg _).imp id fun h => ⟨hn, .inr ⟨msg, hm, h⟩⟩

/-- The candidate, the mark, the locked value and the recorded messages of a node are kept. -/
theorem step_lock_mono {st st' : (impl f).State} (hstep : (impl f).sem.step st st') (n : ℕ) :
    (∀ v, ((impl f).node st n).fast.lock.cand = some v →
      ((impl f).node st' n).fast.lock.cand = some v) ∧
    (∀ m, ((impl f).node st n).fast.lock.mark = some m →
      ((impl f).node st' n).fast.lock.mark = some m) ∧
    (∀ u, ((impl f).node st n).fast.lock.value = some u →
      ((impl f).node st' n).fast.lock.value = some u) ∧
    ((impl f).node st n).fast.lock.candMsgs ⊆ ((impl f).node st' n).fast.lock.candMsgs ∧
    ((impl f).node st n).fast.lock.markMsgs ⊆ ((impl f).node st' n).fast.lock.markMsgs := by
  rcases step_lock hstep n with e1 | ⟨-, ⟨-, e1⟩ | ⟨msg, -, e1⟩⟩
  · rw [e1]
    exact ⟨fun _ h => h, fun _ h => h, fun _ h => h, List.Subset.refl _, List.Subset.refl _⟩
  · rw [e1]
    refine ⟨fun _ h => Lock.send_cand_mono h, fun _ h => Lock.send_mark_mono h,
      fun _ h => Lock.send_value_mono h, ?_, ?_⟩
    · rw [(Lock.send_fields _ _ _).1]
    · rw [(Lock.send_fields _ _ _).2.1]
  · rw [e1]
    obtain ⟨h1, h2, h3, h4, h5⟩ := Lock.recv_fields participants.length msg.1 msg.2 ((impl f).node st n).fast.lock
    exact ⟨fun _ h => h1.trans h, fun _ h => h2.trans h, fun _ h => h3.trans h, h4, h5⟩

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

/-- A pre-nomination, once emitted, is kept. -/
theorem step_preNomOut_mono {st st' : (impl f).State} (hstep : (impl f).sem.step st st') {n : ℕ}
    {u : ConsensusVal} (h : ((impl f).node st n).fast.preNomOut = some u) :
    ((impl f).node st' n).fast.preNomOut = some u := by
  rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, -, e1⟩⟩
  · rw [e1]; exact h
  · rw [e1]; exact (Node.fastSend_preNom_fields n _).2.2 u h
  · rw [e1, (Node.handleMsg_preNom _ _).1]; exact h

/-- The recorded `voteOwnMsgs` senders are kept. -/
theorem step_voteOwnMsgs_mono {st st' : (impl f).State} (hstep : (impl f).sem.step st st') (n : ℕ) :
    ((impl f).node st n).fast.voteOwnMsgs ⊆ ((impl f).node st' n).fast.voteOwnMsgs := by
  rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, -, e1⟩⟩
  · rw [e1]
  · rw [e1, Node.fastSend_voteOwnMsgs]
  · rw [e1]
    exact (Node.handleMsg_voteOwnMsgs _ _).1

/-- The recorded votes are kept. -/
theorem step_voteMsgs_mono {st st' : (impl f).State} (hstep : (impl f).sem.step st st') (n : ℕ) :
    ((impl f).node st n).fast.voteMsgs ⊆ ((impl f).node st' n).fast.voteMsgs := by
  rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, -, e1⟩⟩
  · rw [e1]
  · rw [e1, (Node.fastSend_fast _ _).2.1]
  · rw [e1]
    exact (Node.handleMsg_fast _ _).2.2

/-- The recorded inputs and pings of a node are kept, and what it has sent. -/
theorem step_bootstrap_mono {st st' : (impl f).State} (hstep : (impl f).sem.step st st') (n : ℕ) :
    (((impl f).node st n).fast.inSent = true → ((impl f).node st' n).fast.inSent = true) ∧
    ((impl f).node st n).fast.inMsgs ⊆ ((impl f).node st' n).fast.inMsgs ∧
    (((impl f).node st n).fast.pingSent = true → ((impl f).node st' n).fast.pingSent = true) ∧
    ((impl f).node st n).fast.pingMsgs ⊆ ((impl f).node st' n).fast.pingMsgs := by
  rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, -, e1⟩⟩
  · rw [e1]
    exact ⟨id, List.Subset.refl _, id, List.Subset.refl _⟩
  · rw [e1, (Node.fastSend_fast _ _).1, (Node.fastSend_fast _ _).2.2.1]
    exact ⟨Node.fastSend_inSent_mono, List.Subset.refl _, Node.fastSend_pingSent_mono,
      List.Subset.refl _⟩
  · rw [e1, (Node.handleMsg_fast _ _).1.1, (Node.handleMsg_fast _ _).1.2]
    exact ⟨id, (Node.handleMsg_msgs _ _).1, id, (Node.handleMsg_msgs _ _).2.1⟩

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

variable (f) in
/-- The value `v` is the proposal of an honest node, or there is a byzantine participant, which may
have proposed it. In the standard configuration there is one if `1 ≤ f`. -/
def FastProposed (st : (impl f).State) (v : ConsensusVal) : Prop :=
  (∃ j, nodeIsByz j = false ∧ ((impl f).node st j).proposal = some v) ∨
    (∃ j ∈ participants, nodeIsByz j = true) ∨ 1 ≤ f

/-- A step preserves `hintMsgs` monotonically. -/
theorem step_hintMsgs_mono {st st' : (impl f).State} (hstep : (impl f).sem.step st st') (n : ℕ) :
    ((impl f).node st n).fast.hintMsgs ⊆ ((impl f).node st' n).fast.hintMsgs := by
  rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, -, e1⟩⟩
  · rw [e1]
  · rw [e1, (Node.fastSend_hint n _).2.2.2.1]
  · rw [e1]; exact (Node.handleMsg_hints msg _).2.2.2.2.2.2.1

/-- A step preserves `hint0Recv` and `hint1Recv` monotonically. -/
theorem step_hintRecv_mono {st st' : (impl f).State} (hstep : (impl f).sem.step st st') (n : ℕ) :
    ((impl f).node st n).fast.hint0Recv ⊆ ((impl f).node st' n).fast.hint0Recv ∧
    ((impl f).node st n).fast.hint1Recv ⊆ ((impl f).node st' n).fast.hint1Recv := by
  rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, -, e1⟩⟩
  · rw [e1]; exact ⟨List.Subset.refl _, List.Subset.refl _⟩
  · rw [e1, (Node.fastSend_hint n _).2.2.2.2.2.1, (Node.fastSend_hint n _).2.2.2.2.2.2.1]
    exact ⟨List.Subset.refl _, List.Subset.refl _⟩
  · rw [e1]
    exact ⟨(Node.handleMsg_hints msg _).2.2.2.2.2.2.2.2.1,
      (Node.handleMsg_hints msg _).2.2.2.2.2.2.2.2.2.1⟩

/-- A step can extend the hint stream only if the sender has not voted
and has not emitted its final chunk. -/
theorem step_hintOut {st st' : (impl f).State} (hstep : (impl f).sem.step st st') (n : ℕ) :
    ∃ fresh, (hint48Sender n ≠ true → fresh ⊆ ((impl f).node st' n).validVotes) ∧
      ((impl f).node st' n).fast.hintOut = ((impl f).node st n).fast.hintOut ++ fresh ∧
      (((impl f).node st n).fast.vote ≠ none → fresh = []) ∧
      (((impl f).node st n).fast.hintFinalSent = true →
        fresh = [] ∧ ((impl f).node st' n).fast.hintFinalSent = true ∧
        ((impl f).node st' n).fast.hintCount = ((impl f).node st n).fast.hintCount) ∧
      ((impl f).node st n).fast.hintCount ≤ ((impl f).node st' n).fast.hintCount ∧
      (((impl f).node st' n).fast.hintCount = ((impl f).node st n).fast.hintCount ∧ fresh = [] ∨
        ((impl f).node st' n).fast.hintCount = ((impl f).node st n).fast.hintCount + 1) := by
  rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, -, e1⟩⟩
  · exact ⟨[], fun _ => List.nil_subset _, by rw [e1, List.append_nil], fun _ => rfl,
      fun h => ⟨rfl, by rw [e1, h], by rw [e1]⟩, by rw [e1], .inl ⟨by rw [e1], rfl⟩⟩
  · obtain ⟨fresh, hs, ho, hf, hfs, hle, hcnt⟩ := Node.fastSend_hintOut n ((impl f).node st n)
    refine ⟨fresh, fun hn x hx => das_valid_vote_mono (.single hstep) n (hs hn hx), by rw [e1]; exact ho,
      fun hne => hf ?_, fun h => by rw [e1]; exact hfs h, by rw [e1]; exact hle, by rw [e1]; exact hcnt⟩
    obtain ⟨o, ho'⟩ := Option.ne_none_iff_exists'.1 hne
    have h1 := step_vote_mono hstep ho'
    rw [e1] at h1
    rw [h1]
    simp
  · exact ⟨[], fun _ => List.nil_subset _, by rw [e1, (Node.handleMsg_hints msg _).1, List.append_nil],
      fun _ => rfl, fun h => ⟨rfl, by rw [e1, (Node.handleMsg_hints msg _).2.2.1, h],
        by rw [e1, (Node.handleMsg_hints msg _).2.1]⟩,
      by rw [e1, (Node.handleMsg_hints msg _).2.1],
      .inl ⟨by rw [e1, (Node.handleMsg_hints msg _).2.1], rfl⟩⟩

/-- A step preserves `hintCount` monotonicity. -/
theorem step_hintCount_mono {st st' : (impl f).State} (hstep : (impl f).sem.step st st') (n : ℕ) :
    ((impl f).node st n).fast.hintCount ≤ ((impl f).node st' n).fast.hintCount := by
  obtain ⟨-, -, -, -, -, h, -⟩ := step_hintOut hstep n
  exact h

/-- A step preserves non-emptiness of `hintOut`. -/
theorem step_hintOut_ne_nil_mono {st st' : (impl f).State} (hstep : (impl f).sem.step st st')
    (n : ℕ) (h : ((impl f).node st n).fast.hintOut ≠ []) :
    ((impl f).node st' n).fast.hintOut ≠ [] := by
  obtain ⟨fresh, -, ho, -⟩ := step_hintOut hstep n
  rw [ho]
  intro heq
  exact h (List.append_eq_nil_iff.1 heq).1

omit [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
private theorem toUInt8_toNat_lt' {n : ℕ} (h : n < 256) : n.toUInt8.toNat = n := by
  simp [Nat.toUInt8, Nat.mod_eq_of_lt h]

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
private theorem encodeComb16Vals3_rem_lt {l : List ConsensusVal} {rem : ℕ} {payload : ByteString}
    (hc : encodeComb16Vals3 l = some (rem, payload)) : rem < 3 := by
  unfold encodeComb16Vals3 at hc
  split_ifs at hc
  · cases hc; decide
  · dsimp only at hc
    split_ifs at hc
    cases hc
    exact Nat.mod_lt _ (by decide)

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
private theorem decodeHintRow_of_disjoint {n src : ℕ} {b : UInt8} {q : ByteString}
    (h1 : ¬ b.toNat < 125) (h2 : b ≠ 253)
    (hr1 : 127 ≤ b.toNat ∧ b.toNat < 190 → ¬ (62 ≤ q.length ∧ q.length ≤ 63))
    (hr2 : 190 ≤ b.toNat ∧ b.toNat < 232 → q.length = 64) :
    decodeHintRow n src (b :: q) = none := by
  have h1' : ¬ b.toNat < 21 := by omega
  have h2' : ¬ b.toNat < 42 := by omega
  have h3' : ¬ b.toNat < 104 := by omega
  have h4' : ¬ b.toNat < 105 := by omega
  have h84' : ¬ b.toNat < 84 := by omega
  unfold decodeHintRow
  split
  · next _ heq => exact absurd (List.cons.inj heq).1 h2
  · next _ heq => exact absurd (List.cons.inj heq).1 h2
  · next _ heq =>
    rw [(List.cons.inj heq).1.symm]
    simp only [h1, h3', decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]
  · next _ _ heq =>
    rw [(List.cons.inj heq).1.symm]
    simp only [h1', h2', decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]
  · next _ b0 b1 e _ _ _ heq =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj heq
    dsimp only
    simp only [h1, h1', h2', h4', decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]
    by_cases hg1 : (decide (62 ≤ (b1 :: e).length) && decide ((b1 :: e).length ≤ 63) &&
        decide (0 < hintRow1Mod src) && decide (5 ≤ n)) = true
    · rw [ite_cond_eq_true _ _ (eq_true hg1)]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg1
      have hn1 : ¬ (127 ≤ b.toNat ∧ b.toNat < 190) := fun hb => hr1 hb ⟨hg1.1.1.1, hg1.1.1.2⟩
      have hn2 : ¬ (190 ≤ b.toNat ∧ b.toNat < 232) := fun hb => by have := hr2 hb; omega
      have hu1 : unpackHintRow1Tag b = none := by
        unfold unpackHintRow1Tag
        dsimp only
        split_ifs with c1
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at c1
          by_cases h190 : b.toNat < 190
          · exact absurd ⟨c1.1, h190⟩ hn1
          · exact absurd ⟨by omega, c1.2⟩ hn2
        · rfl
      rw [hu1]
    · rw [ite_cond_eq_false _ _ (eq_false hg1)]
      by_cases hg2 : (decide (124 ≤ (b1 :: e).length) && decide (0 < hintRow2Mod src) &&
          decide (5 ≤ n)) = true
      · rw [ite_cond_eq_true _ _ (eq_true hg2)]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hg2
        have hn2 : ¬ (190 ≤ b.toNat ∧ b.toNat < 232) := fun hb => by have := hr2 hb; omega
        have hu2 : unpackHintRow2Tag b = none := by
          unfold unpackHintRow2Tag
          dsimp only
          split_ifs with c1 c2
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at c1; omega
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at c2; exact absurd c2 hn2
          · rfl
        rw [hu2]
      · rw [ite_cond_eq_false _ _ (eq_false hg2)]
  · rfl

omit [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
private theorem decodeHintVote_of_ge125_ne253 {b : UInt8} {q : ByteString}
    (h1 : ¬ b.toNat < 125) (h2 : b ≠ 253) : decodeHintVote (b :: q) = none := by
  have h80 : ¬ b.toNat < 80 := by omega
  cases q with
  | nil => simp only [decodeHintVote, h80, ite_false]
  | cons b1 r =>
    unfold decodeHintVote
    split
    · next heq => cases heq
    · next _ heq => exact absurd (List.cons.inj heq).1 h2
    · rfl

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
private theorem decodeHintRow_253_ne' {n src : ℕ} {sub : UInt8} {q : ByteString}
    (h18 : sub ≠ 18 := by decide) (h21 : sub ≠ 21 := by decide) :
    decodeHintRow n src (253 :: sub :: q) = none := by
  cases q with
  | nil => simp [decodeHintRow, h18, h21]
  | cons _ _ => simp [decodeHintRow, unpackHintRow1Tag, unpackHintRow2Tag, h18, h21]

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
private theorem decodeHintVote_encodeVote (o : Option ConsensusVal) :
    decodeHintVote (encodeVote o) = none := by
  cases o with
  | none => rfl
  | some v =>
    rcases encodeVote_some_cases v with ⟨b, q, -, h63, hb, h⟩ | ⟨b, q, -, h63, -, h⟩ | h <;> rw [h]
    · have hne253 : b ≠ 253 := fun hc => by rw [hc] at hb; simp at hb
      cases q with
      | nil => simp at h63
      | cons _ _ => unfold decodeHintVote; split <;> simp_all
    · unfold decodeHintVote; split <;> simp_all
    · rfl

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
private theorem decodeHintVote_encodeRow (b : Row) : decodeHintVote (encodeRow b) = none := by
  unfold encodeRow
  cases b.2 with
  | full l =>
    dsimp only
    cases hp : packQuorum5 b.1 with
    | some idx =>
      have hlt : idx < 21 := List.mem_range.1 (List.mem_of_find?_eq_some hp)
      cases hc : encodeComb16Vals3 l with
      | some p =>
        rcases p with ⟨rem, payload⟩
        dsimp only
        by_cases hlen : (!(decide (62 ≤ (rowCombTail b.1 l payload).length) &&
            decide ((rowCombTail b.1 l payload).length ≤ 63))) = true
        · rw [if_pos hlen]
          have hrem := encodeComb16Vals3_rem_lt hc
          have hto := toUInt8_toNat_lt' (show 127 + idx * 3 + rem < 256 by omega)
          have hne : (127 + idx * 3 + rem).toUInt8 ≠ 253 := fun he => by
            have := congrArg UInt8.toNat he; rw [hto] at this; simp at this; omega
          have hnl : ¬ (127 + idx * 3 + rem).toUInt8.toNat < 125 := by omega
          exact decodeHintVote_of_ge125_ne253 hnl hne
        · rw [if_neg hlen]; split_ifs <;> rfl
      | none => split_ifs <;> rfl
    | none => cases encodeComb16Vals3 l <;> split_ifs <;> rfl
  | pref ps => dsimp only; split_ifs <;> rfl

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
private theorem decodeHintVote_encodeCastOwn (S : List ℕ) (v : ConsensusVal)
    (L : List ConsensusVal) : decodeHintVote (encodeCastOwn S v L) = none :=
  decodeHintVote_encodeRow _

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
private theorem decodeHintVote_encodeBallot (b : Ballot) :
    decodeHintVote (encodeBallot b) = none := by
  unfold encodeBallot
  dsimp only
  cases hp : packQuorum5 b.1 with
  | none => dsimp only; split_ifs <;> rfl
  | some idx =>
    dsimp only
    by_cases he64 : ((ConsensusValSerial.encode b.2).length == 64) = true
    · rw [ite_cond_eq_true _ _ (eq_true he64)]
      have hlt : idx < 21 := List.mem_range.1 (List.mem_of_find?_eq_some hp)
      have hto := toUInt8_toNat_lt' (show 211 + idx < 256 by omega)
      have hne : (211 + idx).toUInt8 ≠ 253 := fun he => by
        have := congrArg UInt8.toNat he; rw [hto] at this; simp at this; omega
      have hnl : ¬ (211 + idx).toUInt8.toNat < 125 := by omega
      exact decodeHintVote_of_ge125_ne253 hnl hne
    · rw [ite_cond_eq_false _ _ (eq_false he64)]; split_ifs <;> rfl

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
private theorem decodeHintVote_encodeAck (S : List ℕ) : decodeHintVote (encodeAck S) = none := by
  unfold encodeAck
  cases hp : packQuorum5 S with
  | none => split_ifs <;> rfl
  | some idx =>
    have hlt : idx < 21 := List.mem_range.1 (List.mem_of_find?_eq_some hp)
    have hto := toUInt8_toNat_lt' (show 232 + idx < 256 by omega)
    have hnl : ¬ (232 + idx).toUInt8.toNat < 80 := by omega
    simp only [decodeHintVote, hnl, ite_false]

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
private theorem decodeHintRow_encodeVote (n src : ℕ) (o : Option ConsensusVal) :
    decodeHintRow n src (encodeVote o) = none := by
  cases o with
  | none => rfl
  | some v =>
    rcases encodeVote_some_cases v with ⟨b, q, -, h63, hb, h⟩ | ⟨b, q, -, h63, -, h⟩ | h <;> rw [h]
    · have hne253 : b ≠ 253 := fun hc => by rw [hc] at hb; simp at hb
      have hu1 : unpackHintRow1Tag b = none := by
        unfold unpackHintRow1Tag
        simp only [show ¬ 127 ≤ b.toNat by omega,
          decide_false, Bool.false_and, Bool.false_eq_true, ite_false]
      cases q with
      | nil => simp at h63
      | cons b1 r =>
        have hr62 : r.length = 62 := by simp at h63; omega
        have hq63 : (b1 :: r).length = 63 := h63
        have hne64 : ((b1 :: r).length == 64) = false := beq_false_of_ne (by omega)
        have hn124 : ¬ 124 ≤ (b1 :: r).length := by omega
        have hn60 : ¬ (b1 :: r).length ≤ 60 := by omega
        unfold decodeHintRow
        split
        · next _ heq => exact absurd (List.cons.inj heq).1 hne253
        · next _ heq => exact absurd (List.cons.inj heq).1 hne253
        · next _ heq => cases heq
        · next _ _ heq =>
          have := (List.cons.inj (List.cons.inj heq).2).2
          rw [this] at hr62; simp at hr62
        · next b0 b1' e _ _ _ _ heq =>
          obtain ⟨rfl, h1⟩ := List.cons.inj heq
          obtain ⟨rfl, rfl⟩ := List.cons.inj h1
          dsimp only
          have he64 : (r.length == 64) = false := beq_false_of_ne (by omega)
          have hn65 : ¬ 65 ≤ r.length := by omega
          have hne62 : decide (r.length ≠ 62) = false := decide_eq_false (by omega)
          simp only [he64, hn65, hne62, hu1, hne64, hn124, hn60, decide_false,
            Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, ite_self]
        · next _ _ _ _ h5 => exact absurd rfl (h5 _ _ _)
    · have hne125 : ¬ (125 : UInt8).toNat < 125 := by decide
      exact decodeHintRow_of_disjoint hne125 (by decide)
        (fun hb => absurd hb.1 (by decide)) (fun hb => absurd hb.1 (by decide))
    · exact decodeHintRow_253_ne' (by decide)

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
private theorem decodeHintRow_encodeRow (n src : ℕ) (b : Row) :
    decodeHintRow n src (encodeRow b) = none := by
  unfold encodeRow
  cases b.2 with
  | full l =>
    dsimp only
    cases hp : packQuorum5 b.1 with
    | some idx =>
      have hlt : idx < 21 := List.mem_range.1 (List.mem_of_find?_eq_some hp)
      cases hc : encodeComb16Vals3 l with
      | some p =>
        rcases p with ⟨rem, payload⟩
        dsimp only
        by_cases hlen : (!(decide (62 ≤ (rowCombTail b.1 l payload).length) &&
            decide ((rowCombTail b.1 l payload).length ≤ 63))) = true
        · rw [if_pos hlen]
          have hrem := encodeComb16Vals3_rem_lt hc
          have hto := toUInt8_toNat_lt' (show 127 + idx * 3 + rem < 256 by omega)
          have hne : (127 + idx * 3 + rem).toUInt8 ≠ 253 := fun he => by
            have := congrArg UInt8.toNat he; rw [hto] at this; simp at this; omega
          have hnl : ¬ (127 + idx * 3 + rem).toUInt8.toNat < 125 := by omega
          have hn6263 : ¬ (62 ≤ (rowCombTail b.1 l payload).length ∧
              (rowCombTail b.1 l payload).length ≤ 63) := by
            intro hc62
            have : (decide (62 ≤ (rowCombTail b.1 l payload).length) &&
                decide ((rowCombTail b.1 l payload).length ≤ 63)) = true := by
              simp [hc62.1, hc62.2]
            rw [this] at hlen; cases hlen
          exact decodeHintRow_of_disjoint hnl hne (fun _ => hn6263) (fun hb => by omega)
        · rw [if_neg hlen]; split_ifs <;> exact decodeHintRow_253_ne' (by decide)
      | none =>
        dsimp only
        split_ifs <;> exact decodeHintRow_253_ne' (by decide)
    | none =>
      cases encodeComb16Vals3 l <;> dsimp only <;> split_ifs <;> exact decodeHintRow_253_ne' (by decide)
  | pref ps => dsimp only; split_ifs <;> exact decodeHintRow_253_ne' (by decide)

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
private theorem decodeHintRow_encodeCastOwn (n src : ℕ) (S : List ℕ) (v : ConsensusVal)
    (L : List ConsensusVal) : decodeHintRow n src (encodeCastOwn S v L) = none :=
  decodeHintRow_encodeRow n src _

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
private theorem decodeHintRow_encodeBallot (n src : ℕ) (b : Ballot) :
    decodeHintRow n src (encodeBallot b) = none := by
  unfold encodeBallot
  dsimp only
  cases hp : packQuorum5 b.1 with
  | none => dsimp only; split_ifs <;> exact decodeHintRow_253_ne' (by decide)
  | some idx =>
    dsimp only
    by_cases he64 : ((ConsensusValSerial.encode b.2).length == 64) = true
    · rw [ite_cond_eq_true _ _ (eq_true he64)]
      have hlt : idx < 21 := List.mem_range.1 (List.mem_of_find?_eq_some hp)
      have hto := toUInt8_toNat_lt' (show 211 + idx < 256 by omega)
      have hne : (211 + idx).toUInt8 ≠ 253 := fun he => by
        have := congrArg UInt8.toNat he; rw [hto] at this; simp at this; omega
      have hnl : ¬ (211 + idx).toUInt8.toNat < 125 := by omega
      exact decodeHintRow_of_disjoint hnl hne (fun hb => by omega)
        (fun _ => beq_iff_eq.mp he64)
    · rw [ite_cond_eq_false _ _ (eq_false he64)]; split_ifs <;> exact decodeHintRow_253_ne' (by decide)

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
private theorem decodeHintRow_encodeAck (n src : ℕ) (S : List ℕ) :
    decodeHintRow n src (encodeAck S) = none := by
  unfold encodeAck
  cases hp : packQuorum5 S with
  | none => split_ifs <;> exact decodeHintRow_253_ne' (by decide)
  | some idx =>
    have hlt : idx < 21 := List.mem_range.1 (List.mem_of_find?_eq_some hp)
    have hto := toUInt8_toNat_lt' (show 232 + idx < 256 by omega)
    have hne : (232 + idx).toUInt8 ≠ 253 := fun he => by
      have := congrArg UInt8.toNat he; rw [hto] at this; simp at this; omega
    have hnl : ¬ (232 + idx).toUInt8.toNat < 125 := by omega
    exact decodeHintRow_of_disjoint hnl hne (fun hb => by omega) (fun hb => by omega)

omit [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
private theorem flatMap_id_take_succ {α : Type*} {L : List (List α)} {k : ℕ} {v : List α}
    (hk : L[k]? = some v) :
    (L.take (k + 1)).flatMap id = (L.take k).flatMap id ++ v := by
  obtain ⟨hlt, hval⟩ := List.getElem?_eq_some_iff.1 hk
  rw [List.take_succ_eq_append_getElem hlt]
  simp [List.flatMap_append, hval]

omit [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
private theorem flatMap_id_take_prefix {α : Type*} (L : List (List α)) (k : ℕ) :
    (L.take k).flatMap id <+: L.flatMap id := by
  refine ⟨(L.drop k).flatMap id, ?_⟩
  rw [← List.flatMap_append, List.take_append_drop]

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
private theorem decodeHint_some_ne_head253 [ConsensusValSerial] {p : ByteString}
    {h : Bool × ℕ × List ConsensusVal} {r : ByteString}
    (hd : decodeHint p = some h) (he : p = 253 :: r) : False := by
  obtain ⟨b, a, as, hq, _, _, _, hne253, _, _, _, _⟩ := (decodeHint_some hd).cons_cons
  rw [hq] at he
  exact hne253 (List.cons.inj he).1

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
private theorem decodeHint_some_disjoint [ConsensusValSerial] {p : ByteString}
    {h : Bool × ℕ × List ConsensusVal} (n : ℕ) (hd : decodeHint p = some h) :
    decodeVoteSome p = none ∧ decodeRow n p = none ∧ decodeOwnRow n p = none ∧
      decodeBallot n p = none ∧ decodeAck n p = none := by
  have hs := decodeHint_some hd
  obtain ⟨b, a, as, hq, _, _, hbd, hne253, _, _, _, _⟩ := hs.cons_cons
  refine ⟨hs.decodeVoteSome_none, ?_, ?_, ?_, ?_⟩ <;> rw [hq]
  · rcases hbd with hlt | hge
    · have hng : ¬ 127 ≤ b.toNat := by omega
      simp [decodeRow, hne253, hng]
    · have hnl : ¬ b.toNat < 190 := by omega
      simp [decodeRow, hne253, hnl]
  · rcases hbd with hlt | hge
    · have hng : ¬ 190 ≤ b.toNat := by omega
      simp [decodeOwnRow, hng]
    · have hnl : ¬ b.toNat < 211 := by omega
      simp [decodeOwnRow, hnl]
  · rcases hbd with hlt | hge
    · have hng : ¬ 211 ≤ b.toNat := by omega
      simp [decodeBallot, hne253, hng]
    · have hnl : ¬ b.toNat < 232 := by omega
      simp [decodeBallot, hne253, hnl]
  · simp [decodeAck, hne253]

/-- Invariants of the payloads that carry early candidate values and of the votes that refer to them.
Each honest node's emitted chunks match its `hintOut` and `hintCount`; received chunk-indexed
prefixes equal the flattened prefix of those chunks; a final chunk freezes `hintOut`; and an honest
node that votes by the index of an early candidate value has voted for that value. -/
structure HintPre (st : (impl f).State) : Prop where
  hintChunks : ∃ chunks : ℕ → List (List ConsensusVal),
    (∀ n, nodeIsByz n = false →
      ((impl f).node st n).fast.hintOut = (chunks n).flatMap id ∧
      ((impl f).node st n).fast.hintCount = (chunks n).length) ∧
    (∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ h, decodeHint msg.2 = some h →
      (chunks msg.1)[h.2.1]? = some h.2.2 ∧
      (h.1 = true → ((impl f).node st msg.1).fast.hintFinalSent = true ∧
        h.2.1 + 1 = (chunks msg.1).length)) ∧
    (∀ n, ∀ e ∈ ((impl f).node st n).fast.hintChunkMsgs, nodeIsByz e.1 = false →
      e.2.1 < (chunks e.1).length ∧ e.2.2 = ((chunks e.1).take (e.2.1 + 1)).flatMap id)
  hintRecv : ∀ n, ∀ e ∈ ((impl f).node st n).fast.hintMsgs, nodeIsByz e.1 = false →
    e.2 <+: ((impl f).node st e.1).fast.hintOut
  hintFinalRecv : ∀ n, ∀ e ∈ ((impl f).node st n).fast.hintFinalMsgs, nodeIsByz e.1 = false →
    ((impl f).node st e.1).fast.hintFinalSent = true ∧ e.2 = ((impl f).node st e.1).fast.hintOut
  voteSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ k, decodeHintVote msg.2 = some k →
    ∃ v, ((impl f).node st msg.1).fast.vote = some (some v) ∧
      hintVoteAt ((impl f).node st msg.1).fast.hintOut k = some v

theorem das_hintPre {st : (impl f).State} (hval : (impl f).sem.ValidState st) : HintPre st := by
  induction hval with
  | init =>
    refine ⟨⟨fun _ => [], fun n _ => ?_, fun msg hm => ?_, fun n e h => ?_⟩,
      fun n e h => ?_, fun n e h => ?_, fun msg hm => ?_⟩
    · simp [node_init, Node.init]
    all_goals first
      | simp [MvaImplWithRbcTro.sem, MvaImplWithRbcTro.init, MvaImplWithRBC.init,
          MvaImpl.init] at hm
      | simp [node_init, Node.init] at h
  | @step st st' hv0 hstep ih =>
    obtain ⟨chunks, hOutEq, hSent0, hChunkRecv0⟩ := ih.hintChunks
    let freshOf : ℕ → List ConsensusVal := fun j =>
      ((impl f).node st' j).fast.hintOut.drop ((impl f).node st j).fast.hintOut.length
    let chunks' : ℕ → List (List ConsensusVal) := fun j =>
      if ((impl f).node st' j).fast.hintCount = ((impl f).node st j).fast.hintCount then
        chunks j
      else
        chunks j ++ [freshOf j]
    have hstepC : ∀ j, nodeIsByz j = false →
        (((impl f).node st' j).fast.hintCount = ((impl f).node st j).fast.hintCount ∧
          ((impl f).node st' j).fast.hintOut = ((impl f).node st j).fast.hintOut ∧
          chunks' j = chunks j) ∨
        (((impl f).node st' j).fast.hintCount = ((impl f).node st j).fast.hintCount + 1 ∧
          ((impl f).node st' j).fast.hintOut = ((impl f).node st j).fast.hintOut ++ freshOf j ∧
          chunks' j = chunks j ++ [freshOf j]) := fun j _ => by
      obtain ⟨fr, -, ho, -, -, -, hcnt⟩ := step_hintOut hstep j
      have hfr : freshOf j = fr := by simp [freshOf, ho]
      rcases hcnt with ⟨heq, rfl⟩ | hinc
      · left; exact ⟨heq, by rw [ho, List.append_nil], by simp [chunks', heq]⟩
      · right
        have hne : ((impl f).node st' j).fast.hintCount ≠ ((impl f).node st j).fast.hintCount := by omega
        exact ⟨hinc, by rw [hfr]; exact ho, by simp [chunks', hne]⟩
    have hOutEq' : ∀ j, nodeIsByz j = false →
        ((impl f).node st' j).fast.hintOut = (chunks' j).flatMap id ∧
        ((impl f).node st' j).fast.hintCount = (chunks' j).length := fun j hj => by
      obtain ⟨h1, h2⟩ := hOutEq j hj
      rcases hstepC j hj with ⟨hc, ho, hch⟩ | ⟨hc, ho, hch⟩
      · rw [ho, hc, hch]; exact ⟨h1, h2⟩
      · rw [ho, hc, hch, List.flatMap_append, List.length_append, h1, h2]; simp
    have hSent' : ∀ msg ∈ st'.1.1.sent, nodeIsByz msg.1 = false → ∀ h, decodeHint msg.2 = some h →
        (chunks' msg.1)[h.2.1]? = some h.2.2 ∧
        (h.1 = true → ((impl f).node st' msg.1).fast.hintFinalSent = true ∧
          h.2.1 + 1 = (chunks' msg.1).length) := by
      intro msg hm hh h hc
      rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, hv, he⟩ | he |
          ⟨o, ho, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ |
          ⟨S, v, L, -, -, -, he⟩ | ⟨o, -, -, he⟩ | ⟨b, -, he⟩ |
          ⟨S, ib, -, hmk, hvH, he⟩ | ⟨ip, fresh, ⟨hoH, hcH, hip2, hfinH⟩, he⟩ | ⟨vK, kK, hvK, hkK, heK⟩ | hpn
      rotate_right
      · rw [hpn.decodeHint] at hc; cases hc
      rotate_right
      · rw [heK, decodeHint_encodeHintVote] at hc; cases hc
      · obtain ⟨hget, hf⟩ := hSent0 msg hm hh h hc
        obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 hget
        refine ⟨?_, fun h1t => ?_⟩
        · rcases hstepC msg.1 hh with ⟨-, -, hch⟩ | ⟨-, -, hch⟩
          · rw [hch]; exact hget
          · rw [hch, List.getElem?_append_left hlt]; exact hget
        · obtain ⟨hfs0, hlen0⟩ := hf h1t
          obtain ⟨_, _, _, _, hfs, _, _⟩ := step_hintOut hstep msg.1
          obtain ⟨-, hfs', hcEq⟩ := hfs hfs0
          exact ⟨hfs', by simp only [chunks', hcEq, ite_true]; exact hlen0⟩
      · rw [hh] at hb; cases hb
      · simp only [encodeActivated] at he; exact False.elim (decodeHint_some_ne_head253 hc he)
      · rw [he, (encodeInput_disjoint _ _ participants.length).2.2.2.2.2.1] at hc; cases hc
      · simp only [encodePing] at he; exact False.elim (decodeHint_some_ne_head253 hc he)
      · cases o with
        | none => simp only [encodeVote] at he; exact False.elim (decodeHint_some_ne_head253 hc he)
        | some w =>
          have hdec := decodeVoteSome_encodeVote_some w
          rw [← he, (decodeHint_some_disjoint 0 hc).1] at hdec
          cases hdec
      · rw [he, decodeHint_encodeVoteOwnFor] at hc; cases hc
      · simp only [encodeCand] at he; exact False.elim (decodeHint_some_ne_head253 hc he)
      · cases o <;> (simp only [encodeMark] at he; exact False.elim (decodeHint_some_ne_head253 hc he))
      · have hdec := decodeRow_encodeRow (n := b.1.length) (b := b) (Nat.le_refl _)
        rw [encodeCast] at he
        rw [← he, (decodeHint_some_disjoint b.1.length hc).2.1] at hdec
        cases hdec
      · rcases encodeCastOwn_decode (n := S.length) (v := v) (L := L) (Nat.le_refl _) with ⟨hdec, -⟩ | ⟨-, hdec⟩
        · rw [← he, (decodeHint_some_disjoint S.length hc).2.2.1] at hdec
          cases hdec
        · rw [← he, (decodeHint_some_disjoint S.length hc).2.1] at hdec
          cases hdec
      · cases o with
        | none => simp only [encodeState] at he; exact False.elim (decodeHint_some_ne_head253 hc he)
        | some b =>
          have hdec := decodeBallot_encodeBallot (n := b.1.length) (b := b) (Nat.le_refl _)
          rw [encodeState] at he
          rw [← he, (decodeHint_some_disjoint b.1.length hc).2.2.2.1] at hdec
          cases hdec
      · rcases he with he | ⟨-, he⟩
        · have hdec := decodeAck_encodeAck (n := b.1.length) (S := b.1) (Nat.le_refl _)
          rw [← he, (decodeHint_some_disjoint b.1.length hc).2.2.2.2] at hdec
          cases hdec
        · rw [he, decodeHint_encodeRowAckFor] at hc; cases hc
      · rw [he, decodeHint_encodeHintRow] at hc; cases hc
      · rw [he, decodeHint_encodeHint] at hc; cases hc
        have hne : ((impl f).node st' msg.1).fast.hintCount ≠ ((impl f).node st msg.1).fast.hintCount := by omega
        have hfr : freshOf msg.1 = fresh := by simp [freshOf, hoH]
        have hlen : ip.2 = (chunks msg.1).length := hip2.trans (hOutEq msg.1 hh).2
        have hch : chunks' msg.1 = chunks msg.1 ++ [fresh] := by simp [chunks', hne, hfr]
        rw [hch]
        refine ⟨by rw [hlen]; simp, fun h1t => ⟨hfinH h1t, by rw [hlen]; simp⟩⟩
    have hChunkRecv' : ∀ n, ∀ e ∈ ((impl f).node st' n).fast.hintChunkMsgs, nodeIsByz e.1 = false →
        e.2.1 < (chunks' e.1).length ∧ e.2.2 = ((chunks' e.1).take (e.2.1 + 1)).flatMap id := by
      intro n e h hh
      have hold : e ∈ ((impl f).node st n).fast.hintChunkMsgs →
          e.2.1 < (chunks' e.1).length ∧ e.2.2 = ((chunks' e.1).take (e.2.1 + 1)).flatMap id := fun h' => by
        obtain ⟨hlt, heq⟩ := hChunkRecv0 n e h' hh
        rcases hstepC e.1 hh with ⟨-, -, hch⟩ | ⟨-, -, hch⟩
        · rw [hch]; exact ⟨hlt, heq⟩
        · rw [hch, List.length_append, List.take_append_of_le_length (by omega)]
          exact ⟨by omega, heq⟩
      rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · rw [e1, (Node.fastSend_hint _ _).2.2.2.2.2.2.2.2.2.2.2.2] at h; exact hold h
      · rw [e1] at h
        rcases (Node.handleMsg_hints msg _).2.2.2.2.2.2.2.2.2.2.2 e h with h | ⟨hh', hd, hsrc, hk, -, hof⟩
        · exact hold h
        · have hbz : nodeIsByz msg.1 = false := by rw [← hsrc]; exact hh
          obtain ⟨hget, -⟩ := hSent0 msg hm hbz hh' hd
          obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 hget
          have hget' : (chunks' msg.1)[hh'.2.1]? = some hh'.2.2 := by
            rcases hstepC msg.1 hbz with ⟨-, -, hch⟩ | ⟨-, -, hch⟩
            · rw [hch]; exact hget
            · rw [hch, List.getElem?_append_left hlt]; exact hget
          have hlt' : hh'.2.1 < (chunks' msg.1).length := (List.getElem?_eq_some_iff.1 hget').1
          refine ⟨by rw [hsrc, hk]; exact hlt', ?_⟩
          rw [hsrc, hk]
          rcases hof with ⟨h0, he2⟩ | ⟨hpos, K, hK, he2⟩
          · rw [he2, h0, flatMap_id_take_succ (by rw [← h0]; exact hget')]; simp
          · obtain ⟨hltK, hKeq⟩ := hChunkRecv0 n (msg.1, hh'.2.1 - 1, K) hK hbz
            have hKeq' : K = ((chunks' msg.1).take hh'.2.1).flatMap id := by
              have hsub : hh'.2.1 - 1 + 1 = hh'.2.1 := by omega
              rw [hsub] at hKeq
              rcases hstepC msg.1 hbz with ⟨-, -, hch⟩ | ⟨-, -, hch⟩
              · rw [hch]; exact hKeq
              · rw [hch, List.take_append_of_le_length (by omega)]; exact hKeq
            rw [he2, flatMap_id_take_succ hget', ← hKeq']
    refine ⟨⟨chunks', hOutEq', hSent', hChunkRecv'⟩, fun n e h hh => ?_, fun n e h hh => ?_,
      fun msg hm hh k hc => ?_⟩
    -- 2. hintRecv
    · have hold : e ∈ ((impl f).node st n).fast.hintMsgs →
          e.2 <+: ((impl f).node st' e.1).fast.hintOut := fun h' => by
        obtain ⟨fresh, -, ho, -⟩ := step_hintOut hstep e.1
        rw [ho]
        exact (ih.hintRecv n e h' hh).trans (List.prefix_append _ _)
      rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · rw [e1, (Node.fastSend_hint _ _).2.2.2.1] at h; exact hold h
      · rw [e1] at h
        rcases (Node.handleMsg_hints msg _).2.2.2.1 e h with h | ⟨hh', hd, hsrc, hof⟩
        · exact hold h
        · have hbz : nodeIsByz msg.1 = false := by rw [← hsrc]; exact hh
          obtain ⟨hget, -⟩ := hSent0 msg hm hbz hh' hd
          obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 hget
          have hget' : (chunks' msg.1)[hh'.2.1]? = some hh'.2.2 := by
            rcases hstepC msg.1 hbz with ⟨-, -, hch⟩ | ⟨-, -, hch⟩
            · rw [hch]; exact hget
            · rw [hch, List.getElem?_append_left hlt]; exact hget
          rw [(hOutEq' e.1 hh).1, hsrc]
          rcases hof with ⟨h0, he2⟩ | ⟨hpos, K, hK, he2⟩
          · rw [he2]
            have h1 := flatMap_id_take_succ hget'
            rw [h0] at h1
            simp only [List.take_zero, List.flatMap_nil, List.nil_append] at h1
            rw [← h1]
            exact flatMap_id_take_prefix (chunks' msg.1) 1
          · obtain ⟨hltK, hKeq⟩ := hChunkRecv0 n (msg.1, hh'.2.1 - 1, K) hK hbz
            have hKeq' : K = ((chunks' msg.1).take hh'.2.1).flatMap id := by
              have hsub : hh'.2.1 - 1 + 1 = hh'.2.1 := by omega
              rw [hsub] at hKeq
              rcases hstepC msg.1 hbz with ⟨-, -, hch⟩ | ⟨-, -, hch⟩
              · rw [hch]; exact hKeq
              · rw [hch, List.take_append_of_le_length (by omega)]; exact hKeq
            rw [he2, hKeq', ← flatMap_id_take_succ hget']
            exact flatMap_id_take_prefix (chunks' msg.1) (hh'.2.1 + 1)
    -- 3. hintFinalRecv
    · have hold : e ∈ ((impl f).node st n).fast.hintFinalMsgs →
          ((impl f).node st' e.1).fast.hintFinalSent = true ∧
          e.2 = ((impl f).node st' e.1).fast.hintOut := fun h' => by
        obtain ⟨hfs0, heq0⟩ := ih.hintFinalRecv n e h' hh
        obtain ⟨fresh, -, ho, -, hfs, -⟩ := step_hintOut hstep e.1
        obtain ⟨hfr, hfs', -⟩ := hfs hfs0
        exact ⟨hfs', by rw [ho, hfr, List.append_nil]; exact heq0⟩
      rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · rw [e1, (Node.fastSend_hint _ _).2.2.2.2.1] at h; exact hold h
      · rw [e1] at h
        rcases (Node.handleMsg_hints msg _).2.2.2.2.1 e h with h | ⟨hh', hd, h1t, hsrc, hof⟩
        · exact hold h
        · have hbz : nodeIsByz msg.1 = false := by rw [← hsrc]; exact hh
          obtain ⟨hget, hfin⟩ := hSent0 msg hm hbz hh' hd
          obtain ⟨hfs0, hlen0⟩ := hfin h1t
          obtain ⟨fresh, -, ho, -, hfs, -⟩ := step_hintOut hstep e.1
          obtain ⟨hfr, hfs', hcEq⟩ := hfs (by rw [hsrc]; exact hfs0)
          refine ⟨hfs', ?_⟩
          have hch : chunks' msg.1 = chunks msg.1 := by
            rw [hsrc] at hcEq; simp [chunks', hcEq]
          rw [(hOutEq' e.1 hh).1, hsrc, hch]
          rcases hof with ⟨h0, he2⟩ | ⟨hpos, K, hK, he2⟩
          · rw [he2]
            have h1 := flatMap_id_take_succ hget
            rw [h0] at h1 hlen0
            simp only [List.take_zero, List.flatMap_nil, List.nil_append] at h1
            rw [← h1, hlen0, List.take_length]
          · obtain ⟨-, hKeq⟩ := hChunkRecv0 n (msg.1, hh'.2.1 - 1, K) hK hbz
            dsimp only at hKeq
            have hsub : hh'.2.1 - 1 + 1 = hh'.2.1 := by omega
            rw [hsub] at hKeq
            rw [he2, hKeq, ← flatMap_id_take_succ hget, hlen0, List.take_length]
    -- 4. voteSent
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, hv, he⟩ | he |
          ⟨o, ho, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ |
          ⟨S, v, L, -, -, -, he⟩ | ⟨o, -, -, he⟩ | ⟨b, -, he⟩ |
          ⟨S, ib, -, hmk, hvH, he⟩ | ⟨ip, fresh, -, he⟩ | ⟨vK, kK, hvK, hkK, heK⟩ | hpn
      rotate_right
      · rw [hpn.decodeHintVote] at hc; cases hc
      rotate_right
      · rw [heK, decodeHintVote_encodeHintVote] at hc
        cases hc
        exact ⟨vK, hvK, hkK⟩
      · obtain ⟨v, h1, h2⟩ := ih.voteSent msg hm hh k hc
        obtain ⟨fresh, -, ho, -⟩ := step_hintOut hstep msg.1
        refine ⟨v, step_vote_mono hstep h1, ?_⟩
        rw [ho]
        exact hintVoteAt_append h2 fresh
      · rw [hh] at hb; cases hb
      · rw [he] at hc; simp [encodeActivated, decodeHintVote] at hc
      · rw [he, (encodeInput_disjoint _ _ participants.length).2.2.2.2.2.2.2.1] at hc; cases hc
      · rw [he] at hc; simp [encodePing, decodeHintVote] at hc
      · rw [he, decodeHintVote_encodeVote] at hc; cases hc
      · rw [he, decodeHintVote_encodeVoteOwnFor] at hc; cases hc
      · rw [he] at hc; simp [encodeCand, decodeHintVote] at hc
      · rw [he] at hc; cases o <;> simp [encodeMark, decodeHintVote] at hc
      · rw [he, encodeCast, decodeHintVote_encodeRow] at hc; cases hc
      · rw [he, decodeHintVote_encodeCastOwn] at hc; cases hc
      · rw [he] at hc
        cases o with
        | none => simp [encodeState, decodeHintVote] at hc
        | some b => rw [encodeState, decodeHintVote_encodeBallot] at hc; cases hc
      · rcases he with he | ⟨-, he⟩
        · rw [he, decodeHintVote_encodeAck] at hc; cases hc
        · rw [he, decodeHintVote_encodeRowAckFor] at hc; cases hc
      · rw [he, decodeHintVote_encodeHintRow] at hc; cases hc
      · rw [he, decodeHintVote_encodeHint] at hc; cases hc

/-- The exact two-byte payload of an empty pre-nomination cannot be confused
with a symbolic packet, which has at least one further byte. -/
theorem PreNomMsg.symSent {nid : ℕ} {p : ByteString} {F : Fast}
    (h : PreNomMsg nid p F) {op : UInt8} {q : ByteString}
    (he : p = 253 :: 23 :: op :: q) : SymSent nid p F := by
  rcases h with ⟨-, ⟨u, -, hu⟩ | ⟨u, k, -, -, hu⟩ | ⟨-, u, -, -, hu⟩⟩ |
      ⟨-, -, -, -, hu⟩ | hs
  · rw [he] at hu
    unfold encodePreNomVal at hu
    cases hv : ConsensusValSerial.encode u <;> simp [hv] at hu
  · rw [he] at hu
    rcases encodePreNomHint_cases k with ⟨b, -, -, -, h1⟩ | ⟨b, r, h1⟩ <;>
      rw [h1] at hu <;> simp at hu
  · rw [he] at hu
    simp [encodeVotePreNom] at hu
  · rw [he] at hu
    cases hu
  · exact hs

/-- Every new symbolic frame from an honest source carries evidence
from the send step of that source. -/
theorem step_sym_sent {st st' : (impl f).State} (hstep : (impl f).sem.step st st')
    {msg : Message} (hm : msg ∈ st'.1.1.sent) (hh : nodeIsByz msg.1 = false)
    {op : UInt8} {q : ByteString} (he : msg.2 = 253 :: 23 :: op :: q) :
    msg ∈ st.1.1.sent ∨ SymSent msg.1 msg.2 ((impl f).node st' msg.1).fast := by
  rcases step_sent hstep msg hm with hold | hb | ⟨r, -, hd, -⟩ | ⟨v, -, hd⟩ | hd |
      ⟨o, -, hd⟩ | ⟨v, -, -, hd⟩ | ⟨v, -, hd⟩ | ⟨o, -, hd⟩ | ⟨b, -, -, hd⟩ |
      ⟨S, v, L, -, -, -, hd⟩ | ⟨o, -, -, hd⟩ | ⟨b, -, hd⟩ |
      ⟨S, ib, -, -, -, hd⟩ | ⟨ip, fresh, -, hd⟩ | ⟨v, k, -, -, hd⟩ | hpn
  · exact .inl hold
  · rw [hh] at hb
    cases hb
  · rw [he] at hd
    simp [encodeActivated] at hd
  · rw [he] at hd
    exact absurd hd.symm (encodeInput_ne_253_ne (by decide))
  · rw [he] at hd
    simp [encodePing] at hd
  · rw [he] at hd
    exact absurd hd.symm (encodeVote_ne_253 (by decide) (by decide))
  · rw [he] at hd
    exact absurd hd.symm encodeVoteOwnFor_ne_253
  · rw [he] at hd
    simp [encodeCand] at hd
  · rw [he] at hd
    cases o <;> simp [encodeMark] at hd
  · rw [he] at hd
    exact absurd hd.symm (encodeRow_ne_253 (by decide) (by decide) (by decide) (by decide) (by decide))
  · rw [he] at hd
    exact absurd hd.symm (encodeCastOwn_ne_253 (by decide) (by decide) (by decide))
  · rw [he] at hd
    cases o with
    | none => simp [encodeState] at hd
    | some b => exact absurd hd.symm (encodeBallot_ne_253 (by decide) (by decide))
  · rcases hd with h | ⟨-, h⟩
    · rw [he] at h
      exact absurd h.symm (encodeAck_ne_253 (by decide) (by decide))
    · rw [he] at h
      exact absurd h.symm encodeRowAckFor_ne_253
  · rw [he] at hd
    exact absurd hd.symm (encodeHintRow_ne_253 (by decide) (by decide))
  · rw [he] at hd
    exact absurd hd.symm encodeHint_ne_253
  · rw [he] at hd
    exact absurd hd.symm (encodeHintVote_ne_253 (by decide))
  · exact .inr (PreNomMsg.symSent hpn he)

/-- Pre-nomination invariant: pre-nomination payloads from honest senders match their `preNomOut`,
recorded pre-nominations match the sender's `preNomOut`, and a pre-nomination vote can only
come from a sender reserving the empty tag for that purpose. -/
structure PreNomInv (st : (impl f).State) : Prop where
  valSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ v, decodePreNomVal msg.2 = some v →
    ((impl f).node st msg.1).fast.preNomOut = some v
  hintSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ k, decodePreNomHint msg.2 = some k →
    ∃ v, ((impl f).node st msg.1).fast.preNomOut = some v ∧
      ((impl f).node st msg.1).fast.hintOut[k]? = some v
  recv : ∀ n, ∀ e ∈ ((impl f).node st n).fast.preNomMsgs, nodeIsByz e.1 = false →
    ((impl f).node st e.1).fast.preNomOut = some e.2
  voteSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → isZeroPreNom msg.1 = true → msg.2 = [] →
    ∃ v, ((impl f).node st msg.1).fast.preNomOut = some v ∧
      ((impl f).node st msg.1).fast.vote = some (some v)

theorem das_preNomInv {st : (impl f).State} (hval : (impl f).sem.ValidState st) : PreNomInv st := by
  have hdVal_other : ∀ {p : ByteString}, decodePreNomVal p ≠ none →
      (p = [253, 23]) ∨ (∃ b r, p = 251 :: b :: r) := by
    intro p hp
    match p with
    | [] => simp [decodePreNomVal] at hp
    | [a] => simp [decodePreNomVal] at hp
    | 253 :: 23 :: [] => exact .inl rfl
    | 251 :: b :: r => exact .inr ⟨b, r, rfl⟩
    | 253 :: b :: r =>
      cases r with
      | nil =>
        by_cases h23 : b = 23
        · subst h23; exact .inl rfl
        · exfalso; apply hp; unfold decodePreNomVal; simp [h23]
      | cons c cs => exfalso; apply hp; simp [decodePreNomVal]
    | a :: b :: r =>
      by_cases h251 : a = 251
      · subst h251; exact .inr ⟨b, r, rfl⟩
      · by_cases h253 : a = 253
        · subst h253
          cases r with
          | nil =>
            by_cases h23 : b = 23
            · subst h23; exact .inl rfl
            · exfalso; apply hp; unfold decodePreNomVal; simp [h23]
          | cons c cs => exfalso; apply hp; simp [decodePreNomVal]
        · exfalso; apply hp
          cases r <;> (unfold decodePreNomVal; simp [h253, h251])
  have hdHint_pn : ∀ {p : ByteString} {k : ℕ}, decodePreNomHint p = some k →
      (∃ b : UInt8, 127 ≤ b.toNat ∧ b.toNat < 190 ∧ (b.toNat - 127) % 3 ≠ 0 ∧ p = [b]) ∨
        ∃ b r, p = 252 :: b :: r := by
    intro p k hk
    cases p with
    | nil => simp [decodePreNomHint] at hk
    | cons a as =>
      cases as with
      | nil =>
        simp only [decodePreNomHint] at hk
        split_ifs at hk with hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact .inl ⟨a, hc.1.1, hc.1.2, hc.2, rfl⟩
      | cons b r =>
        by_cases h252 : a = 252
        · subst h252; exact .inr ⟨b, r, rfl⟩
        · unfold decodePreNomHint at hk; simp [h252] at hk
  have hne251_252 : ∀ (p : ByteString), (p = [253, 23] ∨ (∃ b r, p = 251 :: b :: r)) →
      decodeVoteSome p = none ∧ decodeRow participants.length p = none ∧
      decodeOwnRow participants.length p = none ∧ decodeBallot participants.length p = none ∧
      decodeAck participants.length p = none := by
    rintro p (rfl | ⟨b, r, rfl⟩) <;>
      exact ⟨by simp [decodeVoteSome], by simp [decodeRow], by simp [decodeOwnRow],
        by simp [decodeBallot], by simp [decodeAck]⟩
  have hpn_none : ∀ (p : ByteString) (n : ℕ),
      ((∃ b : UInt8, 127 ≤ b.toNat ∧ b.toNat < 190 ∧ (b.toNat - 127) % 3 ≠ 0 ∧ p = [b]) ∨
        ∃ b r, p = 252 :: b :: r) →
      decodeVoteSome p = none ∧ decodeRow n p = none ∧
      decodeOwnRow n p = none ∧ decodeBallot n p = none ∧ decodeAck n p = none := by
    rintro p n (⟨b, hge, hlt, hrem, rfl⟩ | ⟨b, r, rfl⟩)
    · have hne253 : b ≠ 253 := fun heq => by rw [heq] at hlt; simp at hlt
      have hnl190 : ¬ 190 ≤ b.toNat := by omega
      have hnl211 : ¬ 211 ≤ b.toNat := by omega
      have hnl232 : ¬ 232 ≤ b.toNat := by omega
      refine ⟨by simp [decodeVoteSome], ?_, by simp [decodeOwnRow, hnl190],
        by simp [decodeBallot, hne253, hnl211], by simp [decodeAck, hne253, hnl232]⟩
      simp only [decodeRow, hne253, ite_false]
      split_ifs
      · simp [decodeComb16Vals3, hrem]
      · rfl
    · exact ⟨by simp [decodeVoteSome], by simp [decodeRow], by simp [decodeOwnRow],
        by simp [decodeBallot], by simp [decodeAck]⟩
  induction hval with
  | init =>
    refine ⟨fun msg hm => ?_, fun msg hm => ?_, fun n e h => ?_, fun msg hm => ?_⟩
    all_goals first
      | simp [MvaImplWithRbcTro.sem, MvaImplWithRbcTro.init, MvaImplWithRBC.init, MvaImpl.init] at hm
      | simp [node_init, Node.init] at h
  | @step st st' hv0 hstep ih =>
    refine ⟨fun msg hm hh v hc => ?_, fun msg hm hh k hc => ?_, fun n e h hh => ?_,
      fun msg hm hh h0 hnil => ?_⟩
    -- 1. valSent
    · have hp : msg.2 = [253, 23] ∨ ∃ b r, msg.2 = 251 :: b :: r := hdVal_other (by simp [hc])
      rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨w, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨w, -, -, he⟩ | ⟨w, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ |
          ⟨S, w, L, -, -, -, he⟩ | ⟨o, -, -, he⟩ | ⟨b, -, he⟩ |
          ⟨S, ib, -, -, -, he⟩ | ⟨ip, fresh, -, he⟩ | ⟨vK, kK, -, -, heK⟩ | hpn
      · exact step_preNomOut_mono hstep (ih.valSent msg hm hh v hc)
      · rw [hh] at hb; cases hb
      · rw [he] at hc; simp [encodeActivated, decodePreNomVal] at hc
      · rw [he, (encodeInput_disjoint _ _ participants.length).2.2.2.2.2.2.2.2.1] at hc; cases hc
      · rw [he] at hc; simp [encodePing, decodePreNomVal] at hc
      · cases o with
        | none => rw [he] at hc; simp [encodeVote, decodePreNomVal] at hc
        | some w =>
          have hdec := decodeVoteSome_encodeVote_some w
          rw [← he, (hne251_252 _ hp).1] at hdec; cases hdec
      · rw [he, decodePreNomVal_encodeVoteOwnFor] at hc; cases hc
      · rw [he] at hc; simp [encodeCand, decodePreNomVal] at hc
      · rw [he] at hc; cases o <;> simp [encodeMark, decodePreNomVal] at hc
      · have hdec := decodeRow_encodeRow (n := b.1.length) (b := b) (Nat.le_refl _)
        rw [encodeCast] at he; rw [← he] at hdec
        rcases hp with h23 | ⟨c, cs, h251⟩ <;> ((first | rw [h23] at hdec | rw [h251] at hdec); simp [decodeRow] at hdec)
      · rcases encodeCastOwn_decode (n := S.length) (v := w) (L := L) (Nat.le_refl _) with ⟨hdec, -⟩ | ⟨-, hdec⟩
        · rw [← he] at hdec
          rcases hp with h23 | ⟨c, cs, h251⟩ <;> ((first | rw [h23] at hdec | rw [h251] at hdec); simp [decodeOwnRow] at hdec)
        · rw [← he] at hdec
          rcases hp with h23 | ⟨c, cs, h251⟩ <;> ((first | rw [h23] at hdec | rw [h251] at hdec); simp [decodeRow] at hdec)
      · cases o with
        | none => rw [he] at hc; simp [encodeState, decodePreNomVal] at hc
        | some b =>
          have hdec := decodeBallot_encodeBallot (n := b.1.length) (b := b) (Nat.le_refl _)
          rw [encodeState] at he; rw [← he] at hdec
          rcases hp with h23 | ⟨c, cs, h251⟩ <;> ((first | rw [h23] at hdec | rw [h251] at hdec); simp [decodeBallot] at hdec)
      · rcases he with he | ⟨-, he⟩
        · have hdec := decodeAck_encodeAck (n := b.1.length) (S := b.1) (Nat.le_refl _)
          rw [← he] at hdec
          rcases hp with h23 | ⟨c, cs, h251⟩ <;> ((first | rw [h23] at hdec | rw [h251] at hdec); simp [decodeAck] at hdec)
        · rw [he, decodePreNomVal_encodeRowAckFor] at hc; cases hc
      · rw [he, decodePreNomVal_encodeHintRow] at hc; cases hc
      · rw [he, decodePreNomVal_encodeHint] at hc; cases hc
      · rw [heK, decodePreNomVal_encodeHintVote] at hc; cases hc
      · rcases hpn with ⟨-, ⟨u, hu, he⟩ | ⟨u, k, -, -, he⟩ | ⟨-, u, -, -, he⟩⟩ | ⟨-, -, -, -, he⟩ | hsym
        · rw [he, decodePreNomVal_encodePreNomVal] at hc; cases hc; exact hu
        · rw [he] at hc
          rcases encodePreNomHint_cases k with ⟨b, -, -, -, h1⟩ | ⟨b, r, h1⟩ <;> rw [h1] at hc
          · simp [decodePreNomVal] at hc
          · cases r <;> simp [decodePreNomVal] at hc
        · rw [he] at hc; simp [encodeVotePreNom, decodePreNomVal] at hc
        · rw [he] at hc; simp [decodePreNomVal] at hc
        · obtain ⟨op, tail, he⟩ := hsym.tag
          rw [he] at hc
          simp [decodePreNomVal] at hc
    -- 2. hintSent
    · have hpnC := hdHint_pn hc
      rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨w, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨w, -, -, he⟩ | ⟨w, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ |
          ⟨S, w, L, -, -, -, he⟩ | ⟨o, -, -, he⟩ | ⟨b, -, he⟩ |
          ⟨S, ib, -, -, -, he⟩ | ⟨ip, fresh, -, he⟩ | ⟨vK, kK, -, -, heK⟩ | hpn
      · obtain ⟨v, h1, h2⟩ := ih.hintSent msg hm hh k hc
        obtain ⟨fresh, -, ho, -⟩ := step_hintOut hstep msg.1
        obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 h2
        exact ⟨v, step_preNomOut_mono hstep h1, by rw [ho, List.getElem?_append_left hlt]; exact h2⟩
      · rw [hh] at hb; cases hb
      · rw [he] at hc; simp [encodeActivated, decodePreNomHint] at hc
      · rw [he, (encodeInput_disjoint _ _ participants.length).2.2.2.2.2.2.2.2.2.1] at hc; cases hc
      · rw [he] at hc; simp [encodePing, decodePreNomHint] at hc
      · cases o with
        | none => rw [he] at hc; simp [encodeVote, decodePreNomHint] at hc
        | some w =>
          have hdec := decodeVoteSome_encodeVote_some w
          rw [← he, (hpn_none _ participants.length hpnC).1] at hdec; cases hdec
      · rw [he, decodePreNomHint_encodeVoteOwnFor] at hc; cases hc
      · rw [he] at hc; simp [encodeCand, decodePreNomHint] at hc
      · rw [he] at hc; cases o <;> simp [encodeMark, decodePreNomHint] at hc
      · have hdec := decodeRow_encodeRow (n := b.1.length) (b := b) (Nat.le_refl _)
        rw [encodeCast] at he; rw [← he, (hpn_none _ b.1.length hpnC).2.1] at hdec; cases hdec
      · rcases encodeCastOwn_decode (n := S.length) (v := w) (L := L) (Nat.le_refl _) with ⟨hdec, -⟩ | ⟨-, hdec⟩
        · rw [← he, (hpn_none _ S.length hpnC).2.2.1] at hdec; cases hdec
        · rw [← he, (hpn_none _ S.length hpnC).2.1] at hdec; cases hdec
      · cases o with
        | none => rw [he] at hc; simp [encodeState, decodePreNomHint] at hc
        | some b =>
          have hdec := decodeBallot_encodeBallot (n := b.1.length) (b := b) (Nat.le_refl _)
          rw [encodeState] at he; rw [← he, (hpn_none _ b.1.length hpnC).2.2.2.1] at hdec; cases hdec
      · rcases he with he | ⟨-, he⟩
        · have hdec := decodeAck_encodeAck (n := b.1.length) (S := b.1) (Nat.le_refl _)
          rw [← he, (hpn_none _ b.1.length hpnC).2.2.2.2] at hdec; cases hdec
        · rw [he, decodePreNomHint_encodeRowAckFor] at hc; cases hc
      · rw [he, decodePreNomHint_encodeHintRow] at hc; cases hc
      · rw [he, decodePreNomHint_encodeHint] at hc; cases hc
      · rw [heK, decodePreNomHint_encodeHintVote] at hc; cases hc
      · rcases hpn with ⟨-, ⟨u, -, he⟩ | ⟨u, k', hu, hk', he⟩ | ⟨-, u, -, -, he⟩⟩ | ⟨-, -, -, -, he⟩ | hsym
        · rw [he] at hc; unfold encodePreNomVal at hc; split at hc <;> simp [decodePreNomHint] at hc
        · rw [he, decodePreNomHint_encodePreNomHint] at hc; cases hc; exact ⟨u, hu, hk'⟩
        · rw [he] at hc; simp [encodeVotePreNom, decodePreNomHint] at hc
        · rw [he] at hc; simp [decodePreNomHint] at hc
        · obtain ⟨op, tail, he⟩ := hsym.tag
          rw [he] at hc
          simp [decodePreNomHint] at hc
    -- 3. recv
    · have hold : e ∈ ((impl f).node st n).fast.preNomMsgs →
          ((impl f).node st' e.1).fast.preNomOut = some e.2 := fun h' =>
        step_preNomOut_mono hstep (ih.recv n e h' hh)
      rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · rw [e1, (Node.fastSend_preNom_fields _ _).2.1] at h; exact hold h
      · rw [e1] at h
        rcases (Node.handleMsg_preNom msg _).2.2 e h with h | ⟨v, hd, rfl⟩ | ⟨k, hd, hh', hhm, w, hsrc, hw, rfl⟩
        · exact hold h
        · exact step_preNomOut_mono hstep (ih.valSent msg hm hh v hd)
        · have HP := das_hintPre hv0
          obtain ⟨v, h1, h2⟩ := ih.hintSent msg hm hh k hd
          have hp := HP.hintRecv n hh' hhm (by rw [hsrc]; exact hh)
          rw [hsrc] at hp
          have hwv : w = v := by
            obtain ⟨t, ht⟩ := hp
            rw [← ht] at h2
            obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 hw
            rw [List.getElem?_append_left hlt, hw] at h2
            exact Option.some.inj h2
          rw [hwv]
          exact step_preNomOut_mono hstep h1
    -- Empty payloads never denote pre-nomination votes here.
    · simp [isZeroPreNom] at h0

theorem step_fast_source {st st' : (impl f).State} (hstep : (impl f).sem.step st st') (n : ℕ) :
    ((impl f).node st' n).fast = ((impl f).node st n).fast ∨ (n ∈ participants ∧ nodeIsByz n = false ∧
      (((impl f).node st' n).fast = (((impl f).node st n).fastSend n).1.fast ∨
        ∃ msg ∈ st.1.1.sent, (impl f).node st' n = ((impl f).node st n).handleMsg msg)) := by
  cases step_cases hstep with
  | stutter hn | rbcActivate _ _ hn | rbcBroadcast _ _ hn | rbcByz _ _ _ hn
  | troActivate _ _ hn | troVote _ _ hn | troPropose _ _ hn | troAdversary _ hn =>
    rw [hn]
    exact .inl rfl
  | @act m _ _ _ h1 hh _ hn hn' _ _ _ hms =>
    by_cases e : n = m
    · subst e
      rcases hms with ⟨-, hF⟩ | h
      · refine .inr ⟨h1, hh, .inl ?_⟩
        rw [hn]
        exact hF
      · exact .inr ⟨h1, hh, .inr h⟩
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

/-- A newly transmitted advertisement records the same value at its sender. -/
theorem step_input_sent {st st' : (impl f).State} (hstep : (impl f).sem.step st st')
    {msg : Message} (hm : msg ∈ st'.1.1.sent) (hh : nodeIsByz msg.1 = false)
    {q : ConsensusVal} (hq : decodeInputMsg msg.2 = some q) :
    msg ∈ st.1.1.sent ∨
      (((impl f).node st msg.1).advertisement = some q ∧
        ((impl f).node st' msg.1).fast.endorsements.advertised = some q ∧
        ((impl f).node st' msg.1).fast.inSent = true) := by
  rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, hv, he⟩ | he |
      ⟨o, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ |
      ⟨S, v, L, -, -, -, he⟩ | ⟨o, -, -, he⟩ | ⟨b, -, he⟩ |
      ⟨S, late, -, -, hvH, he⟩ | ⟨pre, fresh, -, he⟩ | ⟨vK, kK, hvK, hkK, heK⟩ | hpn
  rotate_right
  · rw [hpn.decodeInputMsg] at hq; cases hq
  rotate_right
  · rcases decodeInputMsg_some_cases hq with ⟨b', r, hb', hlen, h248⟩ | ⟨r, h253⟩
    · rw [h248] at heK
      rcases encodeHintVote_cases kK with ⟨-, hk⟩ | ⟨-, hk⟩ <;> rw [hk] at heK
      · have h1 := congrArg List.length heK
        simp only [List.length_cons, List.length_nil] at h1
        omega
      · rcases hb' with rfl | rfl <;> simp at heK
    · rw [h253] at heK; exact absurd heK.symm (encodeHintVote_ne_253 (by decide))
  · exact .inl hm
  · rw [hh] at hb; cases hb
  · rw [he] at hq; simp [encodeActivated, decodeInputMsg] at hq
  · rw [he, decodeInputMsg_encodeInput] at hq; cases hq
    exact .inr hv
  · rw [he] at hq; simp [encodePing, decodeInputMsg] at hq
  · cases o with
    | none => rw [he] at hq; simp [encodeVote, decodeInputMsg] at hq
    | some w =>
      have hdec := decodeVoteSome_encodeVote_some w
      rcases decodeInputMsg_some_cases hq with ⟨b, r, rfl | rfl, -, h248⟩ | ⟨r, h253⟩
      · rw [← he, h248] at hdec; cases r <;> simp [decodeVoteSome] at hdec
      · rw [← he, h248] at hdec; cases r <;> simp [decodeVoteSome] at hdec
      · rw [← he, h253] at hdec; simp [decodeVoteSome] at hdec
  · rw [he, decodeInputMsg_encodeVoteOwnFor] at hq; cases hq
  · rw [he] at hq; simp [encodeCand, decodeInputMsg] at hq
  · rw [he] at hq; cases o <;> simp [encodeMark, decodeInputMsg] at hq
  · have hdec := decodeRow_encodeRow (n := b.1.length) (b := b) (Nat.le_refl _)
    rw [encodeCast] at he
    rcases decodeInputMsg_some_cases hq with ⟨b', r, rfl | rfl, -, h248⟩ | ⟨r, h253⟩
    · rw [← he, h248] at hdec; simp [decodeRow] at hdec
    · rw [← he, h248] at hdec; simp [decodeRow] at hdec
    · rw [← he, h253] at hdec; simp [decodeRow] at hdec
  · rw [he, decodeInputMsg_encodeCastOwn] at hq; cases hq
  · cases o with
    | none => rw [he] at hq; simp [encodeState, decodeInputMsg] at hq
    | some b =>
      have hdec := decodeBallot_encodeBallot (n := b.1.length) (b := b) (Nat.le_refl _)
      rw [encodeState] at he
      rcases decodeInputMsg_some_cases hq with ⟨b', r, rfl | rfl, -, h248⟩ | ⟨r, h253⟩
      · rw [← he, h248] at hdec; simp [decodeBallot] at hdec
      · rw [← he, h248] at hdec; simp [decodeBallot] at hdec
      · rw [← he, h253] at hdec; simp [decodeBallot] at hdec
  · rcases he with he | ⟨-, he⟩
    · have hdec := decodeAck_encodeAck (n := b.1.length) (S := b.1) (Nat.le_refl _)
      rcases decodeInputMsg_some_cases hq with ⟨b', r, rfl | rfl, hlen, h248⟩ | ⟨r, h253⟩
      · rw [← he, h248] at hdec
        cases r with
        | nil => simp at hlen
        | cons _ _ => simp [decodeAck] at hdec
      · rw [← he, h248] at hdec
        cases r with
        | nil => simp at hlen
        | cons _ _ => simp [decodeAck] at hdec
      · rw [← he, h253] at hdec; simp [decodeAck] at hdec
    · rw [he] at hq; unfold encodeRowAckFor at hq; split_ifs at hq <;> simp [decodeInputMsg] at hq
  · rw [he, decodeInputMsg_encodeHintRow] at hq; cases hq
  · rw [he, decodeInputMsg_encodeHint] at hq; cases hq

/-- A participant that has sent its input never changes the advertised value.
The guard matters because a preliminary send can precede validation. -/
theorem step_advertised_mono {st st' : (impl f).State} (hstep : (impl f).sem.step st st')
    {n : ℕ} {v : ConsensusVal}
    (h : ((impl f).node st n).fast.endorsements.advertised = some v ∧
      ((impl f).node st n).fast.inSent = true) :
    ((impl f).node st' n).fast.endorsements.advertised = some v ∧
      ((impl f).node st' n).fast.inSent = true := by
  refine ⟨?_, (step_bootstrap_mono hstep n).1 h.2⟩
  rcases step_fast hstep n with e | ⟨-, e | ⟨msg, -, e⟩⟩
  · rw [e]
    exact h.1
  · rw [e, Node.fastSend_adv_field, if_pos h.2]
    exact h.1
  · rw [e, (Node.handleMsg_adv_fields msg _).1]
    exact h.1

structure AdvertInv (st : (impl f).State) : Prop where
  sent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ v, decodeInputMsg msg.2 = some v →
    ((impl f).node st msg.1).fast.endorsements.advertised = some v ∧
      ((impl f).node st msg.1).fast.inSent = true
  recv : ∀ n, ∀ e ∈ ((impl f).node st n).fast.inMsgs, nodeIsByz e.1 = false →
    ((impl f).node st e.1).fast.endorsements.advertised = some e.2 ∧
      ((impl f).node st e.1).fast.inSent = true

theorem das_advertInv {st : (impl f).State} (hv : (impl f).sem.ValidState st) : AdvertInv st := by
  induction hv with
  | init =>
    refine ⟨fun msg hm => ?_, fun n e h => ?_⟩
    · simp [MvaImplWithRbcTro.sem, MvaImplWithRbcTro.init, MvaImplWithRBC.init, MvaImpl.init] at hm
    · simp [node_init, Node.init] at h
  | @step st st' hv0 hstep ih =>
    refine ⟨fun msg hm hh q hq => ?_, fun n e h hh => ?_⟩
    · rcases step_input_sent hstep hm hh hq with hold | hnew
      · exact step_advertised_mono hstep (ih.sent msg hold hh q hq)
      · exact hnew.2
    · apply step_advertised_mono hstep
      rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h
        exact ih.recv n e h hh
      · rw [e1, (Node.fastSend_fast _ _).1] at h
        exact ih.recv n e h hh
      · rw [e1] at h
        rcases Node.handleMsg_inMsgs h with h | ⟨hsrc, hd⟩
        · exact ih.recv n e h hh
        · rw [← hsrc]
          exact ih.sent msg hm (hsrc ▸ hh) e.2 hd

/-- Every recorded advertisement from an honest primary fixes the same value. -/
theorem das_advertised {st : (impl f).State} (hv : (impl f).sem.ValidState st)
    (n : ℕ) {v : ConsensusVal} (h : (0, v) ∈ ((impl f).node st n).fast.inMsgs)
    (hh : nodeIsByz 0 = false) :
    ((impl f).node st 0).fast.endorsements.advertised = some v :=
  ((das_advertInv hv).recv n (0, v) h hh).1

/-- The local identity is set on the first send and cannot be forged
by a message. -/
theorem das_identity {st : (impl f).State} (hv : (impl f).sem.ValidState st)
    (n : ℕ) {j : ℕ} (hp : ((impl f).node st n).fast.endorsements.identity = some j) :
    n = j := by
  induction hv with
  | init => simp [node_init, Node.init, Endorsements.init] at hp
  | @step st st' hv0 hstep ih =>
    rcases step_fast_source hstep n with e | ⟨-, -, e | ⟨msg, -, e⟩⟩
    · rw [e] at hp
      exact ih hp
    · rw [e] at hp
      exact Option.some.inj (show some n = some j from hp)
    · rw [e] at hp
      exact ih hp

/-- Only the primary can set its local primary flag, at an honest send. -/
theorem das_primary {st : (impl f).State} (hv : (impl f).sem.ValidState st)
    (n : ℕ) (hp : ((impl f).node st n).fast.endorsements.primary = true) :
    n = 0 ∧ nodeIsByz n = false := by
  induction hv with
  | init => simp [node_init, Node.init, Endorsements.init] at hp
  | @step st st' hv0 hstep ih =>
    rcases step_fast_source hstep n with e | ⟨-, hh, e | ⟨msg, -, e⟩⟩
    · rw [e] at hp
      exact ih hp
    · rw [e, Node.fastSend_primary_field] at hp
      exact ⟨of_decide_eq_true hp, hh⟩
    · rw [e, (Node.handleMsg_adv_fields msg _).2] at hp
      exact ih hp

/-- A symbolic classification can be created only by an honest send
with the special seven-member committee. -/
theorem das_symbol_member {st : (impl f).State} (hv : (impl f).sem.ValidState st)
    {i : ℕ} (h : ((impl f).node st i).fast.endorsements.symbolic = true) :
    nodeIsByz i = false ∧ participants.length = 7 := by
  induction hv with
  | init => simp [node_init, Node.init, Endorsements.init] at h
  | @step st st' hv0 hs ih =>
    rcases step_fast_source hs i with he | ⟨-, hh, he | ⟨msg, -, he⟩⟩
    · rw [he] at h
      exact ih h
    · rw [he] at h
      let s := (impl f).node st i
      let u := if i == 0 then none else s.fast.primaryMark (s.fastSend i).1.fast.vote
      change (if s.fast.vote.isSome then s.fast.endorsements.symbolic else s.useSymbol i u) = true at h
      split at h
      · exact ih h
      · refine ⟨hh, ?_⟩
        by_contra hn
        have hnone : ∀ o, s.fast.primaryMark o = none := by
          intro o
          unfold Fast.primaryMark
          split
          · simp [hn]
          · rfl
        have hu : u = none := by simp [u, hnone]
        rw [hu, Node.useSymbol] at h
        cases h
    · rw [he] at h
      exact ih h

/-- Both components of the sender's classification are immutable from
the first vote on, including an unmarked or blank vote. -/
theorem step_classification {st st' : (impl f).State} (hs : (impl f).sem.step st st')
    {i : ℕ} (hv : ((impl f).node st i).fast.vote.isSome = true) :
    ((impl f).node st' i).fast.endorsements.mark = ((impl f).node st i).fast.endorsements.mark ∧
    ((impl f).node st' i).fast.endorsements.symbolic = ((impl f).node st i).fast.endorsements.symbolic := by
  rcases step_fast hs i with he | ⟨-, he | ⟨msg, -, he⟩⟩
  · rw [he]; exact ⟨rfl, rfl⟩
  · rw [he]
    change (if ((impl f).node st i).fast.vote.isSome then _ else _) = _ ∧
      (if ((impl f).node st i).fast.vote.isSome then _ else _) = _
    rw [if_pos hv, if_pos hv]
    exact ⟨rfl, rfl⟩
  · rw [he]; exact ⟨rfl, rfl⟩

theorem step_voted {st st' : (impl f).State} (hs : (impl f).sem.step st st')
    {i : ℕ} (hv : ((impl f).node st i).fast.vote.isSome = true) :
    ((impl f).node st' i).fast.vote.isSome = true := by
  cases he : ((impl f).node st i).fast.vote with
  | none => rw [he] at hv; cases hv
  | some o => rw [step_vote_mono hs he]; rfl

theorem step_offered {st st' : (impl f).State} (hs : (impl f).sem.step st st')
    {i : ℕ} (h : ((impl f).node st i).fast.endorsements.offered.isSome = true) :
    ((impl f).node st' i).fast.endorsements.offered =
      ((impl f).node st i).fast.endorsements.offered := by
  rcases step_fast hs i with he | ⟨-, he | ⟨_, -, he⟩⟩
  · rw [he]
  · rw [he, Node.fastSend_offered, if_pos h]
  · rw [he, Node.handleMsg_offered]

theorem step_closed {st st' : (impl f).State} (hs : (impl f).sem.step st st')
    {i : ℕ} (h : ((impl f).node st i).fast.rowResent = true) :
    ((impl f).node st' i).fast.rowResent = true ∧
    ((impl f).node st' i).fast.endorsements.offered =
      ((impl f).node st i).fast.endorsements.offered := by
  rcases step_fast hs i with he | ⟨-, he | ⟨msg, -, he⟩⟩
  · rw [he]; exact ⟨h, rfl⟩
  · rw [he, (Node.fastSend_resend _ _).1, h, Bool.true_or]
    exact ⟨rfl, Node.fastSend_offered_frozen h⟩
  · rw [he, Node.handleMsg_rowResent]; exact ⟨h, rfl⟩

theorem step_closures {st st' : (impl f).State} (hs : (impl f).sem.step st st') (i : ℕ) :
    ((impl f).node st i).fast.endorsements.closures ⊆
      ((impl f).node st' i).fast.endorsements.closures := by
  rcases step_fast hs i with he | ⟨-, he | ⟨msg, -, he⟩⟩
  · rw [he]
  · rw [he, Node.fastSend_closures]
  · rw [he]; exact Node.handleMsg_closures _ _

theorem step_symSent_mono {st st' : (impl f).State} (hs : (impl f).sem.step st st')
    {i : ℕ} {p : ByteString} (h : SymSent i p ((impl f).node st i).fast) :
    SymSent i p ((impl f).node st' i).fast := by
  rcases h with ⟨hi, hm, hq, he⟩ | ⟨v, hm, hv, hp⟩ | ⟨hv, he⟩ |
    ⟨hi, ho, he⟩ | ⟨hi, hr, he⟩
  · exact .inl ⟨hi, (step_classification hs hq).2.trans hm, step_voted hs hq, he⟩
  · have hq : ((impl f).node st i).fast.vote.isSome = true := by rw [hv]; rfl
    refine .inr (.inl ⟨v, (step_classification hs hq).1.trans hm, step_vote_mono hs hv, ?_⟩)
    rcases hp with h | ⟨k, hk, he⟩
    · exact .inl h
    obtain ⟨l, -, hl, -⟩ := step_hintOut hs i
    exact .inr ⟨k, by rw [hl]; exact hintVoteAt_append hk l, he⟩
  · exact .inr (.inr (.inl ⟨step_voted hs hv, by rw [(step_classification hs hv).1]; exact he⟩))
  · exact .inr (.inr (.inr (.inl ⟨hi, by rw [step_offered hs ho]; exact ho, he⟩)))
  · exact .inr (.inr (.inr (.inr
      ⟨hi, (step_closed hs hr).1, by rw [(step_closed hs hr).2]; exact he⟩)))

/-- Once delivered, a symbolic packet still means what it meant when
sent, irrespective of later advertisements and hint extensions. -/
theorem das_symSent {st : (impl f).State} (hv : (impl f).sem.ValidState st)
    {msg : Message} (hm : msg ∈ st.1.1.sent) (hh : nodeIsByz msg.1 = false)
    {op : UInt8} {q : ByteString} (he : msg.2 = 253 :: 23 :: op :: q) :
    SymSent msg.1 msg.2 ((impl f).node st msg.1).fast := by
  induction hv with
  | init =>
    simp [MvaImplWithRbcTro.sem, MvaImplWithRbcTro.init, MvaImplWithRBC.init, MvaImpl.init] at hm
  | @step st st' hv hs ih =>
    rcases step_sym_sent hs hm hh he with h | h
    · exact step_symSent_mono hs (ih h)
    · exact h

/-- The symbolic sender has already advertised and will never mark that
advertisement. This concerns the actual value, not any estimate made by
a receiver who has only the short claim. -/
theorem symbol_different {st : (impl f).State} (hv : (impl f).sem.ValidState st)
    {i : ℕ} (h : ((impl f).node st i).fast.endorsements.symbolic = true) :
    ((impl f).node st i).fast.inSent = true ∧
    ∀ v, ((impl f).node st i).fast.endorsements.mark = some v →
      ((impl f).node st i).fast.endorsements.advertised ≠ some v := by
  induction hv with
  | init => simp [node_init, Node.init, Endorsements.init] at h
  | @step st st' hv0 hs ih =>
    rcases step_fast_source hs i with he | ⟨-, hh, he | ⟨msg, -, he⟩⟩
    · rw [he] at h ⊢
      exact ih h
    · rw [he] at h
      let s := (impl f).node st i
      let u := if i == 0 then none else s.fast.primaryMark (s.fastSend i).1.fast.vote
      change (if s.fast.vote.isSome then s.fast.endorsements.symbolic else s.useSymbol i u) = true at h
      split at h
      · next present =>
        obtain ⟨ht, hn⟩ := ih h
        refine ⟨(step_bootstrap_mono hs i).1 ht, fun v hv heq => ?_⟩
        rw [(step_classification hs present).1] at hv
        rw [he, Node.fastSend_adv_field, if_pos ht] at heq
        exact hn v hv heq
      · next hn =>
        cases hu : u with
        | none => rw [hu, Node.useSymbol] at h; cases h
        | some v =>
          rw [hu] at h
          simp only [Node.useSymbol, Bool.and_eq_true, Bool.not_eq_true'] at h
          have ht : s.fast.inSent = true := h.1.2.1
          have hm : ((impl f).node st' i).fast.endorsements.mark = some v := by
            rw [he]
            change (if s.fast.vote.isSome then s.fast.endorsements.mark else u) = some v
            rw [if_neg hn, hu]
          refine ⟨(step_bootstrap_mono hs i).1 ht, fun w hw heq => ?_⟩
          have hew := Option.some.inj (hm.symm.trans hw)
          subst w
          rw [he, Node.fastSend_adv_field, if_pos ht] at heq
          have hh' : isVoteFor v s.fast.endorsements.advertised = true := isVoteFor_iff.2 heq
          exact Bool.false_ne_true (h.1.2.2.symm.trans hh')
    · rw [he] at h
      obtain ⟨ht, hn⟩ := ih h
      refine ⟨(step_bootstrap_mono hs i).1 ht, fun v hm heq => ?_⟩
      rw [he] at hm heq
      exact hn v hm heq

/-- An endorsement certifies the provenance of an ordinary positive
vote. A late report can never reclassify an earlier vote. -/
structure SignalInv (st : (impl f).State) : Prop where
  positive : ∀ i v, ((impl f).node st i).fast.endorsements.mark = some v →
    ((impl f).node st i).fast.vote = some (some v) ∧ (0,v) ∈ ((impl f).node st i).fast.inMsgs
  symbol : ∀ i, ((impl f).node st i).fast.endorsements.symbolic = true →
    i = 1 ∧ ∃ v, ((impl f).node st i).fast.endorsements.mark = some v
  claim : ∀ m, ((impl f).node st m).fast.endorsements.claim = true → nodeIsByz 1 = false →
    ((impl f).node st 1).fast.endorsements.symbolic = true
  marked : ∀ m i, i ∈ ((impl f).node st m).fast.endorsements.marked → nodeIsByz i = false →
    ∃ v, ((impl f).node st i).fast.endorsements.mark = some v
  report : ∀ m i o, ((impl f).node st m).fast.signal i o → nodeIsByz i = false →
    ((impl f).node st i).fast.vote.isSome = true ∧ ((impl f).node st i).fast.endorsements.mark = o

theorem signal_inMsgs_mono {st st' : (impl f).State} (hs : (impl f).sem.step st st') (i : ℕ) :
    ((impl f).node st i).fast.inMsgs ⊆ ((impl f).node st' i).fast.inMsgs := by
  rcases step_fast hs i with he | ⟨-, he | ⟨msg, -, he⟩⟩
  · rw [he]
  · rw [he, (Node.fastSend_fast _ _).1]
  · rw [he]; exact (Node.handleMsg_msgs msg _).1

theorem signal_claim_mono {st st' : (impl f).State} (hs : (impl f).sem.step st st') (i : ℕ)
    (h : ((impl f).node st i).fast.endorsements.claim = true) :
    ((impl f).node st' i).fast.endorsements.claim = true := by
  rcases step_fast hs i with he | ⟨-, he | ⟨msg, -, he⟩⟩
  · rw [he]; exact h
  · rw [he]; exact h
  · rw [he]
    exact (Bool.or_eq_true _ _).mpr (.inl h)

theorem signal_marked_mono {st st' : (impl f).State} (hs : (impl f).sem.step st st') (i : ℕ) :
    ((impl f).node st i).fast.endorsements.marked ⊆ ((impl f).node st' i).fast.endorsements.marked := by
  rcases step_fast hs i with he | ⟨-, he | ⟨msg, -, he⟩⟩
  · rw [he]
  · rw [he]; exact List.Subset.refl _
  · rw [he]
    change _ ⊆ if (readMarked msg.2).isSome then msg.1 :: _ else _
    split
    · exact List.subset_cons_self _ _
    · exact List.Subset.refl _

/-- A positive sender cannot change its classification. -/
theorem step_relay_positive {st st' : (impl f).State} (hs : (impl f).sem.step st st')
    {i : ℕ} {v : ConsensusVal}
    (h : ((impl f).node st i).fast.vote = some (some v) ∧
      ((impl f).node st i).fast.RelayReady i v) :
    ((impl f).node st' i).fast.vote = some (some v) ∧
      ((impl f).node st' i).fast.RelayReady i v :=
  ⟨step_vote_mono hs h.1, trivial⟩

theorem signal_reports_mono {st st' : (impl f).State} (hs : (impl f).sem.step st st') (i : ℕ) :
    ((impl f).node st i).fast.endorsements.reports ⊆ ((impl f).node st' i).fast.endorsements.reports := by
  rcases step_fast hs i with he | ⟨-, he | ⟨msg, -, he⟩⟩
  · rw [he]
  · rw [he]; exact List.Subset.refl _
  · rw [he]; exact Node.handleMsg_reports msg _


omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [StandardConfig f] [AsksConfig] [TroConfig] in
theorem readMarked_iff {p q : ByteString} : readMarked p = some q ↔ p = markedPacket q := by
  constructor
  · intro h
    unfold readMarked at h
    split at h
    · next he =>
      have hh := List.take_append_drop 3 p
      rw [he, Option.some.inj h] at hh
      exact hh.symm
    · cases h
  · rintro rfl; rfl

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [StandardConfig f] [AsksConfig] [TroConfig] in
theorem SymSent.readClaim {i : ℕ} {F : Fast} (h : SymSent i symbolPacket F) :
    F.endorsements.symbolic = true ∧ F.vote.isSome = true := by
  rcases h with ⟨-, hs, hv, -⟩ | ⟨v, -, -, he | ⟨k, -, he⟩⟩ | ⟨-, he⟩ |
    ⟨-, -, he⟩ | ⟨-, -, he⟩
  · exact ⟨hs, hv⟩
  · cases he
  · cases he
  · cases ho : F.endorsements.mark <;> rw [ho] at he <;> cases he
  · cases he
  · cases ho : F.endorsements.offered <;> rw [ho] at he <;> cases he

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [StandardConfig f] [AsksConfig] [TroConfig] in
theorem SymSent.readMark {i : ℕ} {F : Fast} {q : ByteString} (h : SymSent i (markedPacket q) F) :
    ∃ v, F.endorsements.mark = some v ∧ F.vote = some (some v) ∧
      (q = encodeVote (some v) ∨ ∃ k, hintVoteAt F.hintOut (transmittedKey k) = some v ∧
        q = encodeHintVote k) := by
  rcases h with ⟨-, -, -, he⟩ | ⟨v, hm, hv, he | ⟨k, hk, he⟩⟩ | ⟨-, he⟩ |
    ⟨-, -, he⟩ | ⟨-, -, he⟩
  · cases he
  · exact ⟨v, hm, hv, .inl (by simpa [markedPacket] using he)⟩
  · exact ⟨v, hm, hv, .inr ⟨k, hk, by simpa [markedPacket] using he⟩⟩
  · cases ho : F.endorsements.mark <;> rw [ho] at he <;> cases he
  · cases he
  · cases ho : F.endorsements.offered <;> rw [ho] at he <;> cases he

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [StandardConfig f] [AsksConfig] [TroConfig] in
theorem SymSent.readReport {i : ℕ} {F : Fast} {p : ByteString} {o : Option ConsensusVal}
    (h : SymSent i p F) (hr : readTerminal p = some o) :
    F.vote.isSome = true ∧ F.endorsements.mark = o := by
  rcases h with ⟨-, -, -, rfl⟩ | ⟨v, -, -, rfl | ⟨k, -, rfl⟩⟩ | ⟨hv, rfl⟩ |
    ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  · cases hr
  · cases hr
  · cases hr
  · refine ⟨hv, ?_⟩
    have hdecode : readTerminal (terminalPacket F.endorsements.mark) = some F.endorsements.mark := by
      cases F.endorsements.mark with
      | none => rfl
      | some v =>
        change (ConsensusValSerial.decode (ConsensusValSerial.encode v)).map some = some (some v)
        rw [ConsensusValSerial.decode_encode]; rfl
    exact Option.some.inj (hdecode.symm.trans hr)
  · cases hr
  · cases ho : F.endorsements.offered <;> rw [ho] at hr <;> cases hr


omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [StandardConfig f] [AsksConfig] [TroConfig] in
theorem SymSent.readOffer {i : ℕ} {F : Fast} (h : SymSent i offerPacket F) :
    F.endorsements.offered.isSome = true := by
  rcases h with ⟨-, -, -, he⟩ | ⟨v, -, -, he | ⟨k, -, he⟩⟩ | ⟨-, he⟩ |
    ⟨-, ho, -⟩ | ⟨-, -, he⟩
  · cases he
  · cases he
  · cases he
  · cases hm : F.endorsements.mark <;> rw [hm] at he <;> cases he
  · exact ho
  · cases hm : F.endorsements.offered <;> rw [hm] at he <;> cases he

omit [ConsensusNodeAssump] [StandardConfig f] [AsksConfig] [TroConfig] in
theorem SymSent.readClosure {i : ℕ} {F : Fast} {p : ByteString} {o : Option ConsensusVal}
    (h : SymSent i p F) (hr : Das.readClosure p = some o) :
    F.rowResent = true ∧ F.endorsements.offered = o := by
  rcases h with ⟨-, -, -, rfl⟩ | ⟨v, -, -, rfl | ⟨k, -, rfl⟩⟩ | ⟨-, rfl⟩ |
    ⟨-, -, rfl⟩ | ⟨-, hs, rfl⟩
  · cases hr
  · cases hr
  · cases hr
  · cases hm : F.endorsements.mark <;> rw [hm] at hr <;> cases hr
  · cases hr
  · rw [readClosure_closurePacket] at hr
    exact ⟨hs, Option.some.inj hr⟩

/-- Only an honest send by the designated recipient sets this flag. -/
theorem das_sixth {st : (impl f).State} (hv : (impl f).sem.ValidState st)
    {n : ℕ} (h : ((impl f).node st n).fast.endorsements.sixth = true) :
    n = 6 ∧ nodeIsByz n = false := by
  induction hv with
  | init => simp [node_init, Node.init, Endorsements.init] at h
  | @step st st' _ hs ih =>
    rcases step_fast_source hs n with he | ⟨-, hh, he | ⟨msg, -, he⟩⟩
    · rw [he] at h; exact ih h
    · rw [he, Node.fastSend_sixth, decide_eq_true_iff] at h
      exact ⟨h, hh⟩
    · rw [he, Node.handleMsg_sixth] at h; exact ih h

/-- The offer flag records a genuine packet. The value is independently
bound by the receipt of a vote. -/
theorem das_offerSeen {st : (impl f).State} (hv : (impl f).sem.ValidState st)
    {m : ℕ} (h : ((impl f).node st m).fast.endorsements.offerSeen = true)
    (hh : nodeIsByz 3 = false) :
    ((impl f).node st 3).fast.endorsements.offered.isSome = true := by
  induction hv with
  | init => simp [node_init, Node.init, Endorsements.init] at h
  | @step st st' hv hs ih =>
    suffices h0 : ((impl f).node st 3).fast.endorsements.offered.isSome = true by
      rw [step_offered hs h0]; exact h0
    rcases step_fast hs m with he | ⟨-, he | ⟨msg, hmsg, he⟩⟩
    · rw [he] at h; exact ih h
    · rw [he, Node.fastSend_offerSeen] at h; exact ih h
    · rw [he, Node.handleMsg_offerSeen, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_iff, decide_eq_true_iff] at h
      rcases h with ho | hn
      · exact ih ho
      have H := das_symSent hv hmsg (hn.1 ▸ hh) (op := 4) (q := []) hn.2
      rw [hn.1, hn.2] at H
      exact SymSent.readOffer H

/-- At an honest 3 a disclosed option is frozen, including a negative
disclosure. The evidence is available on every later recovery step. -/
theorem das_closure {st : (impl f).State} (hv : (impl f).sem.ValidState st)
    {m : ℕ} {o : Option ConsensusVal}
    (h : o ∈ ((impl f).node st m).fast.endorsements.closures)
    (hh : nodeIsByz 3 = false) :
    ((impl f).node st 3).fast.rowResent = true ∧
      ((impl f).node st 3).fast.endorsements.offered = o := by
  induction hv with
  | init => simp [node_init, Node.init, Endorsements.init] at h
  | @step st st' hv hs ih =>
    suffices h0 : ((impl f).node st 3).fast.rowResent = true ∧
        ((impl f).node st 3).fast.endorsements.offered = o by
      exact ⟨(step_closed hs h0.1).1, (step_closed hs h0.1).2.trans h0.2⟩
    rcases step_fast hs m with he | ⟨-, he | ⟨msg, hmsg, he⟩⟩
    · rw [he] at h; exact ih h
    · rw [he, Node.fastSend_closures] at h; exact ih h
    · rw [he] at h
      change o ∈ (if msg.1 = 3 then (readClosure msg.2).toList ++
        ((impl f).node st m).fast.endorsements.closures
        else ((impl f).node st m).fast.endorsements.closures) at h
      split at h
      · next hi =>
        rcases List.mem_append.1 h with hp | hp
        · have hr : readClosure msg.2 = some o := by simpa using hp
          have ht : ∃ op q, msg.2 = 253 :: 23 :: op :: q := by
            unfold readClosure at hr
            split at hr
            · next e => exact ⟨5, [], e⟩
            split at hr
            · next e =>
              have ht := List.take_append_drop 3 msg.2
              rw [e] at ht
              exact ⟨6, _, ht.symm⟩
            · cases hr
          obtain ⟨op, q, e⟩ := ht
          have H := das_symSent hv hmsg (hi ▸ hh) e
          rw [hi] at H
          exact SymSent.readClosure H hr
        · exact ih hp
      · exact ih h


theorem das_signals {st : (impl f).State} (hv : (impl f).sem.ValidState st) : SignalInv st := by
  induction hv with
  | init =>
    refine ⟨fun i v h => ?_, fun i h => ?_, fun m h => ?_, fun m i h => ?_, fun m i o h => ?_⟩
    all_goals simp [node_init, Node.init, Endorsements.init, Fast.signal] at h
  | @step st st' hv hs ih =>
    have hm : ∀ i v, ((impl f).node st i).fast.endorsements.mark = some v →
        ((impl f).node st' i).fast.endorsements.mark = some v := by
      intro i v h
      have hw : ((impl f).node st i).fast.vote.isSome = true := by
        rw [(ih.positive i v h).1]; rfl
      exact (step_classification hs hw).1.trans h
    refine ⟨fun i v h => ?_, fun i h => ?_, fun m h hh => ?_, fun m i h hh => ?_, fun m i o h hh => ?_⟩
    · have hold : ((impl f).node st i).fast.endorsements.mark = some v →
          ((impl f).node st' i).fast.vote = some (some v) ∧ (0,v) ∈ ((impl f).node st' i).fast.inMsgs :=
        fun hp => ⟨step_vote_mono hs (ih.positive i v hp).1, signal_inMsgs_mono hs i (ih.positive i v hp).2⟩
      rcases step_fast hs i with he | ⟨-, he | ⟨msg, -, he⟩⟩
      · rw [he] at h; exact hold h
      · rw [he] at h
        change (if ((impl f).node st i).fast.vote.isSome then _ else
          if i == 0 then none else ((impl f).node st i).fast.primaryMark
            ((((impl f).node st i).fastSend i).1.fast.vote)) = some v at h
        rw [← he] at h
        split at h
        · exact hold h
        · split at h
          · cases h
          unfold Fast.primaryMark at h
          split at h
          · next w hw =>
            split at h
            · next hc =>
              obtain rfl := Option.some.inj h
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              exact ⟨hw, signal_inMsgs_mono hs i hc.2⟩
            · cases h
          · cases h
      · rw [he] at h; exact hold h
    · have hold : ((impl f).node st i).fast.endorsements.symbolic = true →
          i = 1 ∧ ∃ v, ((impl f).node st' i).fast.endorsements.mark = some v := by
        intro h
        obtain ⟨hi,v,ht⟩ := ih.symbol i h
        exact ⟨hi,v,hm i v ht⟩
      rcases step_fast hs i with he | ⟨-, he | ⟨msg, -, he⟩⟩
      · rw [he] at h; exact hold h
      · rw [he] at h
        let s := (impl f).node st i
        let u := if i == 0 then none else s.fast.primaryMark (s.fastSend i).1.fast.vote
        change (if s.fast.vote.isSome then s.fast.endorsements.symbolic else s.useSymbol i u) = true at h
        split at h
        · exact hold h
        · next hnv =>
          have hmark : ((impl f).node st' i).fast.endorsements.mark = u := by
            rw [he]
            change (if s.fast.vote.isSome then s.fast.endorsements.mark else u) = u
            rw [if_neg hnv]
          cases hu : u with
          | none => rw [hu, Node.useSymbol] at h; cases h
          | some v =>
            rw [hu] at h
            simp only [Node.useSymbol, Bool.and_eq_true, beq_iff_eq] at h
            exact ⟨h.1.1.1.1.1, v, hmark.trans hu⟩
      · rw [he] at h; exact hold h
    · have hold : ((impl f).node st m).fast.endorsements.claim = true →
          ((impl f).node st' 1).fast.endorsements.symbolic = true := by
        intro hx
        have hc := ih.claim m hx hh
        obtain ⟨-,v,hw⟩ := ih.symbol 1 hc
        have hq : ((impl f).node st 1).fast.vote.isSome = true := by rw [(ih.positive 1 v hw).1]; rfl
        exact (step_classification hs hq).2.trans hc
      rcases step_fast hs m with he | ⟨-, he | ⟨msg, hmsg, he⟩⟩
      · rw [he] at h; exact hold h
      · rw [he] at h; exact hold h
      · rw [he] at h
        change (_ || (decide (msg.1 = 1) && decide (msg.2 = symbolPacket))) = true at h
        rcases (Bool.or_eq_true _ _).mp h with ho | hn
        · exact hold ho
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hn
        have H := das_symSent hv hmsg (hn.1 ▸ hh) (op := 0) (q := []) hn.2
        rw [hn.1, hn.2] at H
        obtain ⟨ht,hq⟩ := SymSent.readClaim H
        exact (step_classification hs hq).2.trans ht
    · have hold : i ∈ ((impl f).node st m).fast.endorsements.marked →
          ∃ v, ((impl f).node st' i).fast.endorsements.mark = some v := by
        intro hx
        obtain ⟨v,hw⟩ := ih.marked m i hx hh
        exact ⟨v, hm i v hw⟩
      rcases step_fast hs m with he | ⟨-, he | ⟨msg, hmsg, he⟩⟩
      · rw [he] at h; exact hold h
      · rw [he] at h; exact hold h
      · rw [he] at h
        let L := ((impl f).node st m).fast.endorsements.marked
        change i ∈ (if (readMarked msg.2).isSome then msg.1 :: L else L) at h
        cases hk : readMarked msg.2 with
        | none => rw [hk] at h; exact hold h
        | some q =>
          rw [hk] at h
          rcases List.mem_cons.1 h with hi | ho
          · subst i
            have heq := readMarked_iff.1 hk
            have H := das_symSent hv hmsg hh (op := 1) (q := q) heq
            rw [heq] at H
            obtain ⟨v,hp,-⟩ := SymSent.readMark H
            exact ⟨v,hm _ v hp⟩
          · exact hold ho
    · have lift : ((impl f).node st i).fast.vote.isSome = true ∧
          ((impl f).node st i).fast.endorsements.mark = o →
          ((impl f).node st' i).fast.vote.isSome = true ∧ ((impl f).node st' i).fast.endorsements.mark = o :=
        fun hx => ⟨step_voted hs hx.1, (step_classification hs hx.1).1.trans hx.2⟩
      apply lift
      rcases step_fast hs m with he | ⟨-, he | ⟨msg, hmsg, he⟩⟩
      · rw [he] at h; exact ih.report m i o h hh
      · rw [he] at h; exact ih.report m i o h hh
      · rw [he] at h
        change (i,o) ∈ ((readTerminal msg.2).map fun w => (msg.1,w)).toList ++ _ at h
        rcases List.mem_append.1 h with h | h
        · cases hr : readTerminal msg.2 with
          | none => rw [hr] at h; cases h
          | some w =>
            rw [hr] at h
            obtain ⟨hi,ho⟩ := Prod.mk.inj (List.mem_singleton.1 h)
            subst i o
            have ht : ∃ op q, msg.2 = 253 :: 23 :: op :: q := by
              unfold readTerminal at hr
              split at hr
              · next e => exact ⟨2,[],e⟩
              split at hr
              · next e =>
                have ht := List.take_append_drop 3 msg.2
                rw [e] at ht
                exact ⟨3,_,ht.symm⟩
              · cases hr
            obtain ⟨op,q,e⟩ := ht
            exact SymSent.readReport (das_symSent hv hmsg hh e) hr
        · exact ih.report m i o h hh

/-- Adding the explicit value of a marked vote or resolving the
symbol at its primary cannot introduce a different honest vote. -/
theorem das_readPositive {st : (impl f).State} (hv : (impl f).sem.ValidState st)
    (n : ℕ) {msg : Message} (hm : msg ∈ st.1.1.sent) (hh : nodeIsByz msg.1 = false)
    {v : ConsensusVal} (h : ((impl f).node st n).fast.readPositive msg = some v) :
    ((impl f).node st msg.1).fast.vote = some (some v) := by
  unfold Fast.readPositive at h
  split at h
  · next hc =>
    obtain ⟨h1, hsym, hp⟩ := hc
    have H := das_symSent hv hm hh (op := 0) (q := []) hsym
    rw [hsym] at H
    have hi := das_signals hv
    obtain ⟨-,w,hw⟩ := hi.symbol msg.1 (SymSent.readClaim H).1
    obtain ⟨hwv,ha⟩ := hi.positive msg.1 w hw
    obtain ⟨rfl,hh0⟩ := das_primary hv n hp
    have he := das_advertised hv msg.1 ha hh0
    rw [Option.some.inj (h.symm.trans he)]
    exact hwv
  · cases hq : readMarked msg.2 with
    | none => simp [hq] at h
    | some q =>
      have he := readMarked_iff.1 hq
      have H := das_symSent hv hm hh (op := 1) (q := q) he
      rw [he] at H
      obtain ⟨w, -, hw, ho⟩ := SymSent.readMark H
      rw [hq] at h
      rcases ho with rfl | ⟨k, hk, rfl⟩
      · simp only [decodeVoteSome_encodeVote_some, Option.some.injEq] at h
        exact h ▸ hw
      · simp only [decodeVoteSome_encodeHintVote, decodeHintVote_encodeHintVote] at h
        obtain ⟨e, hmem, hk'⟩ := List.exists_of_findSome?_eq_some h
        split at hk'
        · next he' =>
          have hp := (das_hintPre hv).hintRecv n e hmem (by rw [he']; exact hh)
          rw [he'] at hp
          obtain ⟨t, ht⟩ := hp
          rw [← ht, hintVoteAt_append hk' t] at hk
          rw [Option.some.inj hk]
          exact hw
        · cases hk'

theorem das_additional {st : (impl f).State} (hv : (impl f).sem.ValidState st)
    (n : ℕ) {msg : Message} (hm : msg ∈ st.1.1.sent)
    {e : ℕ × Option ConsensusVal} (h : e ∈ ((impl f).node st n).fast.additional msg)
    (hh : nodeIsByz e.1 = false) : ((impl f).node st e.1).fast.vote = some e.2 := by
  unfold Fast.additional at h
  cases he : ((impl f).node st n).fast.readPositive msg with
  | none => rw [he] at h; cases h
  | some v =>
    simp only [he] at h
    split at h
    · cases h
    · obtain rfl := List.mem_singleton.1 h
      exact das_readPositive hv n hm hh he

/-- Authenticated inputs from honest senders are locally validated advertisements. Votes from honest
senders match their local votes. One input is recorded for each sender. -/
structure FastInv (st : (impl f).State) : Prop where
  sent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ v, decodeInputMsg msg.2 = some v →
    ((impl f).node st msg.1).AdvertisementOrigin v
  recv : ∀ n, ∀ e ∈ ((impl f).node st n).fast.inMsgs, nodeIsByz e.1 = false →
    ((impl f).node st e.1).AdvertisementOrigin e.2
  blankSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → msg.2 = [253, 3] →
    ((impl f).node st msg.1).fast.vote = some none
  voteSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ v, decodeVoteSome msg.2 = some v →
    ((impl f).node st msg.1).fast.vote = some (some v)
  castSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ b,
    decodeRow participants.length msg.2 = some b →
    ((impl f).node st msg.1).fast.vote = some none
  ownCastSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ b,
    decodeOwnRow participants.length msg.2 = some b →
    ((impl f).node st msg.1).fast.vote = some none
  voteOwnSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → isVoteOwn msg.1 msg.2 = true →
    ∃ v, ((impl f).node st msg.1).ownReference = some v ∧
      ((impl f).node st msg.1).fast.vote = some (some v)
  voteOwnRecv : ∀ n, ∀ j ∈ ((impl f).node st n).fast.voteOwnMsgs, nodeIsByz j = false →
    ∃ v, ((impl f).node st j).ownReference = some v ∧ ((impl f).node st j).fast.vote = some (some v)
  voteRecv : ∀ n, ∀ e ∈ ((impl f).node st n).fast.voteMsgs, nodeIsByz e.1 = false →
    ((impl f).node st e.1).fast.vote = some e.2
  vote : ∀ n v, ((impl f).node st n).fast.vote = some (some v) →
    n ∈ participants ∧ v ∈ ((impl f).node st n).validVotes ∧ FastProposed f st v
  nodup : ∀ n, (((impl f).node st n).fast.inMsgs.map Prod.fst).Nodup
  hintRowSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ h,
    decodeHintRow participants.length msg.1 msg.2 = some h →
    ((impl f).node st msg.1).fast.vote = some none
  ekrStubSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → isZeroStubRow msg.1 = true →
    msg.2 = [] → ((impl f).node st msg.1).fast.vote = some none

theorem das_fastInv {st : (impl f).State} (hval : (impl f).sem.ValidState st) : FastInv st := by
  induction hval with
  | init =>
    refine ⟨fun msg hm => ?_, fun n e h => ?_, fun msg hm => ?_, fun msg hm => ?_, fun msg hm => ?_,
      fun msg hm => ?_, fun msg hm => ?_, fun n j h => ?_, fun n e h => ?_, fun n v h => ?_,
      fun n => ?_, fun msg hm => ?_, fun msg hm => ?_⟩
    case refine_11 => simp [node_init, Node.init]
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
    have had := fun j v (h : ((impl f).node st j).AdvertisementOrigin v) =>
      (show ((impl f).node st' j).AdvertisementOrigin v from
        ⟨hvm j h.1, h.2.imp (hpm j v) (fun ⟨hm, ho⟩ => ⟨hm, das_oldest_mono (.single hstep) j ho⟩)⟩)
    have hin : ∀ n v, (∃ j ∈ participants, (j, v) ∈ ((impl f).node st n).fast.inMsgs) →
        FastProposed f st' v := by
      rintro n v ⟨j, hj, h2⟩
      refine hfp v ?_
      cases hb : nodeIsByz j with
      | true => exact .inr (.inl ⟨j, hj, hb⟩)
      | false =>
        rcases (ih.recv n _ h2 hb).2 with hp | ⟨hm, _⟩
        · exact .inl ⟨j, hb, hp⟩
        · rw [byzantine_participant_len f] at hm
          exact .inr (.inr (by omega))
    refine ⟨fun msg hm hh q hq => ?_, fun n e h hh => ?_, fun msg hm hh hq => ?_,
      fun msg hm hh q hq => ?_, fun msg hm hh c hc => ?_, fun msg hm hh c hc => ?_,
      fun msg hm hh hq => ?_, fun n j h hh => ?_,
      fun n e h hh => ?_, fun n v h => ?_, fun n => ?_, fun msg hm hh c hc => ?_,
      fun msg hm hh hzs hnil => ?_⟩
    -- 1. sent
    · rcases step_input_sent hstep hm hh hq with hold | hnew
      · exact had _ _ (ih.sent msg hold hh q hq)
      · exact had _ _ (Node.advertisement_origin hnew.1)
    -- 2. recv
    · have hold : e ∈ ((impl f).node st n).fast.inMsgs →
          ((impl f).node st' e.1).AdvertisementOrigin e.2 := fun h => had _ _ (ih.recv n e h hh)
      rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · rw [e1, (Node.fastSend_fast _ _).1] at h; exact hold h
      · rw [e1] at h
        rcases Node.handleMsg_inMsgs h with h | ⟨hsrc, hd⟩
        · exact hold h
        · rw [← hsrc]
          exact had _ _ (ih.sent msg hm (hsrc ▸ hh) e.2 hd)
    -- 3. blankSent
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, hv, he⟩ | he |
          ⟨o, ho, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ |
          ⟨S, v, L, -, -, -, he⟩ | ⟨o, -, -, he⟩ | ⟨b, -, he⟩ |
          ⟨S, late, -, -, hvH, he⟩ | ⟨pre, fresh, -, he⟩ | ⟨vK, kK, hvK, hkK, heK⟩ | hpn
      rotate_right
      · exact absurd hq (hpn.ne_253 (by decide))
      rotate_right
      · rw [hq] at heK; exact absurd heK.symm (encodeHintVote_ne_253 (by decide))
      · exact step_vote_mono hstep (ih.blankSent msg hm hh hq)
      · rw [hh] at hb; cases hb
      · rw [hq] at he; simp [encodeActivated] at he
      · rw [hq] at he; exact absurd he.symm (encodeInput_ne_253_ne (by decide))
      · rw [hq] at he; simp [encodePing] at he
      · rw [hq] at he
        cases o with
        | none => exact ho
        | some v =>
          exact absurd he.symm (by
            rcases encodeVote_some_cases v with ⟨b, r, -, -, hb, h⟩ | ⟨b, r, -, -, -, h⟩ | h <;> rw [h]
            · intro hc; have := (List.cons.inj hc).1; rw [this] at hb; simp at hb
            · simp
            · simp)
      · rw [hq] at he; exact absurd he.symm encodeVoteOwnFor_ne_253
      · rw [hq] at he; simp [encodeCand] at he
      · rw [hq] at he; cases o <;> simp [encodeMark] at he
      · rw [hq] at he; exact absurd he.symm (encodeRow_ne_253 (by decide) (by decide) (by decide) (by decide) (by decide))
      · rw [hq] at he; exact absurd he.symm (encodeCastOwn_ne_253 (by decide) (by decide) (by decide))
      · rw [hq] at he
        cases o with
        | none => simp [encodeState] at he
        | some b => exact absurd he.symm (encodeBallot_ne_253 (by decide) (by decide))
      · rcases he with he | ⟨-, he⟩
        · rw [hq] at he; exact absurd he.symm (encodeAck_ne_253 (by decide) (by decide))
        · rw [hq] at he; exact absurd he.symm encodeRowAckFor_ne_253
      · rw [hq] at he; exact absurd he.symm (encodeHintRow_ne_253 (by decide))
      · rw [hq] at he; exact absurd he.symm encodeHint_ne_253
    -- 4. voteSent
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, hv, he⟩ | he |
          ⟨o, ho, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ |
          ⟨S, v, L, -, -, -, he⟩ | ⟨o, -, -, he⟩ | ⟨b, -, he⟩ |
          ⟨S, late, -, -, hvH, he⟩ | ⟨pre, fresh, -, he⟩ | ⟨vK, kK, hvK, hkK, heK⟩ | hpn
      rotate_right
      · rw [hpn.decodeVoteSome] at hq; cases hq
      rotate_right
      · rw [heK, decodeVoteSome_encodeHintVote] at hq; cases hq
      · exact step_vote_mono hstep (ih.voteSent msg hm hh q hq)
      · rw [hh] at hb; cases hb
      · rw [he] at hq; simp [encodeActivated, decodeVoteSome] at hq
      · rw [he, (encodeInput_disjoint _ _ participants.length).1] at hq; cases hq
      · rw [he] at hq; simp [encodePing, decodeVoteSome] at hq
      · rw [he] at hq
        cases o with
        | none => simp [encodeVote, decodeVoteSome] at hq
        | some v =>
          rw [decodeVoteSome_encodeVote_some] at hq
          cases hq
          exact ho
      · rw [he, decodeVoteSome_encodeVoteOwnFor] at hq; cases hq
      · rw [he] at hq; simp [encodeCand, decodeVoteSome] at hq
      · rw [he] at hq; cases o <;> simp [encodeMark, decodeVoteSome] at hq
      · rw [he, encodeCast, decodeVoteSome_encodeRow] at hq; cases hq
      · rw [he, decodeVoteSome_encodeCastOwn] at hq; cases hq
      · rw [he] at hq
        cases o with
        | none => simp [encodeState, decodeVoteSome] at hq
        | some b => rw [encodeState, decodeVoteSome_encodeBallot] at hq; cases hq
      · rcases he with he | ⟨-, he⟩
        · rw [he, decodeVoteSome_encodeAck] at hq; cases hq
        · rw [he, decodeVoteSome_encodeRowAckFor] at hq; cases hq
      · rw [he, decodeVoteSome_encodeHintRow] at hq; cases hq
      · rw [he, decodeVoteSome_encodeHint] at hq; cases hq
    -- 5. castSent
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, hv, he⟩ | he |
          ⟨o, ho, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, hv, he⟩ |
          ⟨S, v, L, -, -, hv, he⟩ | ⟨o, -, -, he⟩ | ⟨b, -, he⟩ |
          ⟨S, late, -, -, hvH, he⟩ | ⟨pre, fresh, -, he⟩ | ⟨vK, kK, hvK, hkK, heK⟩ | hpn
      rotate_right
      · rw [hpn.decodeRow] at hc; cases hc
      rotate_right
      · rw [heK, decodeRow_encodeHintVote] at hc; cases hc
      · exact step_vote_mono hstep (ih.castSent msg hm hh c hc)
      · rw [hh] at hb; cases hb
      · rw [he] at hc; simp [encodeActivated, decodeRow] at hc
      · rw [he, (encodeInput_disjoint _ _ participants.length).2.1] at hc; cases hc
      · rw [he] at hc; simp [encodePing, decodeRow] at hc
      · rw [he, decodeRow_encodeVote] at hc; cases hc
      · rw [he, decodeRow_encodeVoteOwnFor] at hc; cases hc
      · rw [he] at hc; simp [encodeCand, decodeRow] at hc
      · rw [he] at hc; cases o <;> simp [encodeMark, decodeRow] at hc
      · exact hv
      · exact hv
      · rw [he] at hc
        cases o with
        | none => simp [encodeState, decodeRow] at hc
        | some b => rw [encodeState, decodeRow_encodeBallot] at hc; cases hc
      · rcases he with he | ⟨-, he⟩
        · rw [he, decodeRow_encodeAck] at hc; cases hc
        · rw [he, decodeRow_encodeRowAckFor] at hc; cases hc
      · rw [he, decodeRow_encodeHintRow] at hc; cases hc
      · rw [he, decodeRow_encodeHint] at hc; cases hc
    -- 6. ownCastSent
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, hv, he⟩ | he |
          ⟨o, ho, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ |
          ⟨S, v, L, -, -, hv, he⟩ | ⟨o, -, -, he⟩ | ⟨b, -, he⟩ |
          ⟨S, late, -, -, hvH, he⟩ | ⟨pre, fresh, -, he⟩ | ⟨vK, kK, hvK, hkK, heK⟩ | hpn
      rotate_right
      · rw [hpn.decodeOwnRow] at hc; cases hc
      rotate_right
      · rw [heK, decodeOwnRow_encodeHintVote] at hc; cases hc
      · exact step_vote_mono hstep (ih.ownCastSent msg hm hh c hc)
      · rw [hh] at hb; cases hb
      · rw [he] at hc; simp [encodeActivated, decodeOwnRow] at hc
      · rw [he, (encodeInput_disjoint _ _ participants.length).2.2.1] at hc; cases hc
      · rw [he] at hc; simp [encodePing, decodeOwnRow] at hc
      · rw [he, decodeOwnRow_encodeVote] at hc; cases hc
      · rw [he, decodeOwnRow_encodeVoteOwnFor] at hc; cases hc
      · rw [he] at hc; simp [encodeCand, decodeOwnRow] at hc
      · rw [he] at hc; cases o <;> simp [encodeMark, decodeOwnRow] at hc
      · rw [he, encodeCast, decodeOwnRow_encodeRow] at hc; cases hc
      · exact hv
      · rw [he] at hc
        cases o with
        | none => simp [encodeState, decodeOwnRow] at hc
        | some b => rw [encodeState, decodeOwnRow_encodeBallot] at hc; cases hc
      · rcases he with he | ⟨-, he⟩
        · rw [he, decodeOwnRow_encodeAck] at hc; cases hc
        · rw [he, decodeOwnRow_encodeRowAckFor] at hc; cases hc
      · rw [he, decodeOwnRow_encodeHintRow] at hc; cases hc
      · rw [he, decodeOwnRow_encodeHint] at hc; cases hc
    -- 7. voteOwnSent
    · have hivo : msg.2 = encodeVoteOwn ∨ msg.2 = [] := by
        simp only [isVoteOwn, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, List.isEmpty_iff] at hq
        exact hq.imp id And.right
      rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, hv, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, hpv, hv, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ |
          ⟨S, v, L, -, -, -, he⟩ | ⟨o, -, -, he⟩ | ⟨b, -, he⟩ |
          ⟨S, late, -, -, hvH, he⟩ | ⟨pre, fresh, -, he⟩ | ⟨vK, kK, hvK, hkK, heK⟩ | hpn
      rotate_right
      · rw [hpn.not_isVoteOwn] at hq; cases hq
      rotate_right
      · rcases hivo with hvo | hnil
        · rw [hvo] at heK; exact absurd heK.symm (encodeHintVote_ne_voteOwn kK)
        · rw [hnil] at heK; exact absurd heK.symm (encodeHintVote_ne_rowAck kK)
      · obtain ⟨v, h1, h2⟩ := ih.voteOwnSent msg hm hh hq
        exact ⟨v, das_ownReference_mono (.single hstep) _ h1, step_vote_mono hstep h2⟩
      · rw [hh] at hb; cases hb
      · rcases hivo with hvo | hnil <;> ((first | rw [hvo] at he | rw [hnil] at he); simp [encodeVoteOwn, encodeActivated] at he)
      · rcases hivo with hvo | hnil
        · rw [hvo] at he; exact absurd he.symm (encodeInput_disjoint _ _ participants.length).2.2.2.2.2.2.2.2.2.2.2.2
        · rw [hnil] at he; exact absurd he.symm (encodeInput_disjoint _ _ participants.length).2.2.2.2.2.2.2.2.2.2.1
      · rcases hivo with hvo | hnil <;> ((first | rw [hvo] at he | rw [hnil] at he); simp [encodeVoteOwn, encodePing] at he)
      · rcases hivo with hvo | hnil
        · rw [hvo] at he; exact absurd he.symm (encodeVote_ne_voteOwn o)
        · cases o with
          | none => rw [hnil] at he; simp [encodeVote] at he
          | some w =>
            have hdec := decodeVoteSome_encodeVote_some w
            rw [← he, hnil] at hdec; simp [decodeVoteSome] at hdec
      · exact ⟨v, das_ownReference_mono (.single hstep) _ hpv, hv⟩
      · rcases hivo with hvo | hnil <;> ((first | rw [hvo] at he | rw [hnil] at he); simp [encodeVoteOwn, encodeCand] at he)
      · cases o <;> rcases hivo with hvo | hnil <;> ((first | rw [hvo] at he | rw [hnil] at he); simp [encodeVoteOwn, encodeMark] at he)
      · rcases hivo with hvo | hnil
        · rw [hvo] at he; exact absurd he.symm (encodeRow_ne_voteOwn b)
        · have hdec := decodeRow_encodeRow (n := b.1.length) (b := b) (Nat.le_refl _)
          rw [encodeCast] at he; rw [← he, hnil] at hdec; simp [decodeRow] at hdec
      · rcases hivo with hvo | hnil
        · rw [hvo] at he; exact absurd he.symm (encodeCastOwn_ne_voteOwn S v L)
        · rcases encodeCastOwn_decode (n := S.length) (v := v) (L := L) (Nat.le_refl _) with ⟨hdec, -⟩ | ⟨-, hdec⟩
          · rw [← he, hnil] at hdec; simp [decodeOwnRow] at hdec
          · rw [← he, hnil] at hdec; simp [decodeRow] at hdec
      · cases o with
        | none => rcases hivo with hvo | hnil <;> ((first | rw [hvo] at he | rw [hnil] at he); simp [encodeVoteOwn, encodeState] at he)
        | some b =>
          rcases hivo with hvo | hnil
          · rw [hvo] at he; exact absurd he.symm (encodeBallot_ne_voteOwn b)
          · have hdec := decodeBallot_encodeBallot (n := b.1.length) (b := b) (Nat.le_refl _)
            rw [encodeState] at he; rw [← he, hnil] at hdec; simp [decodeBallot] at hdec
      · rcases he with he | ⟨-, he⟩
        · rcases hivo with hvo | hnil
          · rw [hvo] at he; exact absurd he.symm (encodeAck_ne_voteOwn b.1)
          · have hdec := decodeAck_encodeAck (n := b.1.length) (S := b.1) (Nat.le_refl _)
            rw [← he, hnil] at hdec; simp [decodeAck] at hdec
        · rw [he, isVoteOwn_encodeRowAckFor] at hq; cases hq
      · rcases hivo with hvo | hnil
        · rw [hvo] at he; exact absurd he.symm (encodeHintRow_ne_voteOwn _ _ _ _)
        · rw [hnil] at he; exact absurd he.symm (encodeHintRow_ne_rowAck _ _ _ _)
      · rcases hivo with hvo | hnil
        · rw [hvo] at he; exact absurd he.symm (encodeHint_ne_voteOwn _ _ _)
        · rw [hnil] at he; exact absurd he.symm (encodeHint_ne_nil _ _ _)
    -- 8. voteOwnRecv
    · have hold : j ∈ ((impl f).node st n).fast.voteOwnMsgs →
          ∃ v, ((impl f).node st' j).ownReference = some v ∧
            ((impl f).node st' j).fast.vote = some (some v) := fun h => by
        obtain ⟨v, h1, h2⟩ := ih.voteOwnRecv n j h hh
        exact ⟨v, das_ownReference_mono (.single hstep) _ h1, step_vote_mono hstep h2⟩
      rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · rw [e1, Node.fastSend_voteOwnMsgs] at h; exact hold h
      · rw [e1] at h
        rcases (Node.handleMsg_voteOwnMsgs msg _).2 j h with h | ⟨rfl, hivo⟩
        · exact hold h
        · obtain ⟨v, h1, h2⟩ := ih.voteOwnSent _ hm hh hivo
          exact ⟨v, das_ownReference_mono (.single hstep) _ h1, step_vote_mono hstep h2⟩
    -- 9. voteRecv
    · have hold : e ∈ ((impl f).node st n).fast.voteMsgs →
          ((impl f).node st' e.1).fast.vote = some e.2 := fun h =>
        step_vote_mono hstep (ih.voteRecv n e h hh)
      rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · rw [e1, (Node.fastSend_fast _ _).2.1] at h; exact hold h
      · rw [e1] at h
        change e ∈ ((impl f).node st n).fast.additional msg ++
          (((impl f).node st n).ordinaryMsg msg).fast.voteMsgs at h
        rcases List.mem_append.1 h with h | h
        · exact step_vote_mono hstep (das_additional hv0 n hm h hh)
        rcases Node.handleMsg_voteMsgs h with h | ⟨rfl, hd⟩ | ⟨v, hsrc, hdec, hv⟩ |
            ⟨b, hsrc, hdec, hd⟩ | ⟨b, hsrc, hdec, hd⟩ | ⟨v, hsrc, hivo, hinv, hv⟩ |
            ⟨v, hsrc, hdq, hvo, hv⟩ | ⟨b, hsrc, hdec, hd⟩ |
            ⟨k, hE, w, hsrc, hdec, hhm, hh1, hw, hv⟩ | ⟨w, rfl, he0, hpm, hv⟩ | ⟨rfl, hzs, hd⟩
        rotate_right
        · rw [hd]; exact step_vote_mono hstep (ih.ekrStubSent _ hm hh hzs rfl)
        rotate_right
        · have HPN := das_preNomInv hv0
          obtain ⟨v, hpno1, hvt⟩ := HPN.voteSent _ hm hh he0 rfl
          have hpno2 := HPN.recv n _ hpm hh
          have hwv : w = v := Option.some.inj (hpno2.symm.trans hpno1)
          rw [hv, hwv]; exact step_vote_mono hstep hvt
        rotate_right
        · have HP := das_hintPre hv0
          have hbz : nodeIsByz msg.1 = false := hsrc ▸ hh
          obtain ⟨v, h1, h2⟩ := HP.voteSent msg hm hbz k hdec
          have hp := HP.hintRecv n hE hhm (by rw [hh1]; exact hh)
          rw [hh1, ← hsrc] at hp
          have hwv : w = v := by
            obtain ⟨t, ht⟩ := hp
            rw [← ht] at h2
            rw [hintVoteAt_append hw t] at h2
            exact Option.some.inj h2
          rw [hv, hwv, ← hsrc]
          exact step_vote_mono hstep h1
        · exact hold h
        · rw [hd]; exact step_vote_mono hstep (ih.blankSent _ hm hh rfl)
        · rw [hv, ← hsrc]; exact step_vote_mono hstep (ih.voteSent msg hm (hsrc ▸ hh) v hdec)
        · rw [hd, ← hsrc]; exact step_vote_mono hstep (ih.castSent msg hm (hsrc ▸ hh) b hdec)
        · rw [hd, ← hsrc]; exact step_vote_mono hstep (ih.ownCastSent msg hm (hsrc ▸ hh) b hdec)
        · rw [hv]
          have hvp := ih.recv n _ hinv hh
          obtain ⟨v', hv'p, hv'v⟩ := ih.voteOwnSent msg hm (hsrc ▸ hh) hivo
          rw [hsrc] at hv'p hv'v
          cases Node.ownReference_agrees hv'p hvp
          exact step_vote_mono hstep hv'v
        · rw [hv]
          have hwp := ih.sent msg hm (hsrc ▸ hh) v hdq
          rw [hsrc] at hwp
          obtain ⟨v', hv'p, hv'v⟩ := ih.voteOwnRecv n _ hvo hh
          cases Node.ownReference_agrees hv'p hwp
          exact step_vote_mono hstep hv'v
        · rw [hd, ← hsrc]; exact step_vote_mono hstep (ih.hintRowSent msg hm (hsrc ▸ hh) b hdec)
    · rcases step_vote_new hstep h with h | ⟨h1, -, -, h2, h3⟩
      · obtain ⟨h1, h2, h3⟩ := ih.vote n v h
        exact ⟨h1, hvm n h2, hfp v h3⟩
      · exact ⟨h1, hvm n h2, hin n v h3⟩
    · rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1]; exact ih.nodup n
      · rw [e1, (Node.fastSend_fast _ _).1]; exact ih.nodup n
      · rw [e1]; exact (Node.handleMsg_msgs msg _).2.2 (ih.nodup n)
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, hv, he⟩ | he |
          ⟨o, ho, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ |
          ⟨S, v, L, -, -, -, he⟩ | ⟨o, -, -, he⟩ | ⟨b, -, he⟩ |
          ⟨S, late, -, -, hvH, he⟩ | ⟨pre, fresh, -, he⟩ | ⟨vK, kK, hvK, hkK, heK⟩ | hpn
      rotate_right
      · rw [hpn.decodeHintRow] at hc; cases hc
      rotate_right
      · rw [heK, decodeHintRow_encodeHintVote] at hc; cases hc
      · exact step_vote_mono hstep (ih.hintRowSent msg hm hh c hc)
      · rw [hh] at hb; cases hb
      · rw [he, encodeActivated, decodeHintRow_253_ne' (by decide)] at hc; cases hc
      · rw [he, (encodeInput_disjoint _ _ participants.length).2.2.2.2.2.2.1] at hc; cases hc
      · rw [he] at hc; simp [encodePing, decodeHintRow] at hc
      · rw [he, decodeHintRow_encodeVote] at hc; cases hc
      · rw [he, decodeHintRow_encodeVoteOwnFor] at hc; cases hc
      · rw [he, encodeCand, decodeHintRow_253_ne' (by decide)] at hc; cases hc
      · rw [he] at hc
        cases o with
        | none => simp [encodeMark, decodeHintRow] at hc
        | some v => rw [encodeMark, decodeHintRow_253_ne' (by decide)] at hc; cases hc
      · rw [he, encodeCast, decodeHintRow_encodeRow] at hc; cases hc
      · rw [he, decodeHintRow_encodeCastOwn] at hc; cases hc
      · rw [he] at hc
        cases o with
        | none => simp [encodeState, decodeHintRow] at hc
        | some b => rw [encodeState, decodeHintRow_encodeBallot] at hc; cases hc
      · rcases he with he | ⟨-, he⟩
        · rw [he, decodeHintRow_encodeAck] at hc; cases hc
        · rw [he, decodeHintRow_encodeRowAckFor] at hc; cases hc
      · exact hvH
      · rw [he, decodeHintRow_encodeHint] at hc; cases hc
    -- 13. ekrStubSent
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ |
          ⟨S, v, L, -, -, -, he⟩ | ⟨o, -, -, he⟩ | ⟨b, -, he⟩ |
          ⟨S, late, -, -, -, he⟩ | ⟨pre, fresh, -, he⟩ | ⟨vK, kK, -, -, heK⟩ | hpn
      · exact step_vote_mono hstep (ih.ekrStubSent msg hm hh hzs hnil)
      · rw [hh] at hb; cases hb
      · rw [hnil] at he; simp [encodeActivated] at he
      · rw [hnil] at he; exact absurd he.symm (encodeInput_disjoint _ _ participants.length).2.2.2.2.2.2.2.2.2.2.1
      · rw [hnil] at he; simp [encodePing] at he
      · cases o with
        | none => rw [hnil] at he; simp [encodeVote] at he
        | some w =>
          have hdec := decodeVoteSome_encodeVote_some w
          rw [← he, hnil] at hdec; simp [decodeVoteSome] at hdec
      · rw [hnil] at he
        have hzv := (isZeroVoteOwn_of_isZeroStubRow hzs).1
        simp [encodeVoteOwnFor, hzv, encodeVoteOwn] at he
      · rw [hnil] at he; simp [encodeCand] at he
      · rw [hnil] at he; cases o <;> simp [encodeMark] at he
      · have hdec := decodeRow_encodeRow (n := b.1.length) (b := b) (Nat.le_refl _)
        rw [encodeCast] at he; rw [← he, hnil] at hdec; simp [decodeRow] at hdec
      · rcases encodeCastOwn_decode (n := S.length) (v := v) (L := L) (Nat.le_refl _) with ⟨hdec, -⟩ | ⟨-, hdec⟩
        · rw [← he, hnil] at hdec; simp [decodeOwnRow] at hdec
        · rw [← he, hnil] at hdec; simp [decodeRow] at hdec
      · cases o with
        | none => rw [hnil] at he; simp [encodeState] at he
        | some b =>
          have hdec := decodeBallot_encodeBallot (n := b.1.length) (b := b) (Nat.le_refl _)
          rw [encodeState] at he; rw [← he, hnil] at hdec; simp [decodeBallot] at hdec
      · rcases he with he | ⟨-, he⟩
        · have hdec := decodeAck_encodeAck (n := b.1.length) (S := b.1) (Nat.le_refl _)
          rw [← he, hnil] at hdec; simp [decodeAck] at hdec
        · rw [hnil] at he; simp [encodeRowAckFor, hzs] at he
      · rw [hnil] at he; exact absurd he.symm (encodeHintRow_ne_rowAck _ _ _ _)
      · rw [hnil] at he; exact absurd he.symm (encodeHint_ne_nil _ _ _)
      · rw [hnil] at heK; exact absurd heK.symm (encodeHintVote_ne_rowAck kK)
      · rcases hpn with ⟨h1, -⟩ | ⟨-, -, hv, -, -⟩ | hsym
        · have h2 := (isZeroVoteOwn_of_isZeroStubRow hzs).2
          rw [h1] at h2; cases h2
        · exact hv
        · obtain ⟨op, tail, he⟩ := hsym.tag
          rw [he] at hnil
          cases hnil

/-! ### The group decision -/

/-- The state of the group decision of a node changes only by deliveries and sends. -/
theorem step_grp {st st' : (impl f).State} (hstep : (impl f).sem.step st st') (n : ℕ) :
    ((impl f).node st' n).fast.grp = ((impl f).node st n).fast.grp ∨ (n ∈ participants ∧
      (((impl f).node st' n).fast = (((impl f).node st n).fastSend n).1.fast ∨
        ∃ msg ∈ st.1.1.sent, (impl f).node st' n = ((impl f).node st n).handleMsg msg)) :=
  (step_fast hstep n).imp (fun h => by rw [h]) id

omit [ConsensusInputConfig] [ConsensusValSerial] [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
/-- In a standard configuration, a flexible stub sender `j` for `S` is never in `rowKeep S`. -/
theorem _root_.Das.not_mem_rowKeep_of_isEkrStub (f : ℕ) [StandardConfig f] {j : ℕ} {S : List ℕ}
    (h : isEkrStub j S = true) : j ∉ rowKeep S := by
  simp only [isEkrStub, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.2

/-- The reports of a quorum containing `rowKeep b.1` certify its value: each honest member has
voted for it, cast a row for the group, or cast a flexible stub row for the group's intersecting
family; every honest member of `rowFull b.1` that cast a row includes `b.2` in its full list; and
`b.2` is the smallest common value of every full-full pair and every full-prefix pair. -/
structure CertifiedStd (st : (impl f).State) (b : Ballot) : Prop where
  quorum : ∃ Q : List ℕ, IsQuorum Q ∧ rowKeep b.1 ⊆ Q ∧
    ∀ j ∈ Q, nodeIsByz j = false → ((impl f).node st j).fast.vote = some (some b.2) ∨
      ((j ∈ rowKeep b.1 ∨ b.1 ⊆ Q) ∧
        ((∃ body, ((impl f).node st j).fast.grp.row = some (b.1, body)) ∨
          (isEkrStub j b.1 = true ∧
            ∃ S body, (isEkrStub j S = true ∧ supportsRoster j S b.1 = true) ∧
              ((impl f).node st j).fast.grp.row = some (S, body))))
  keep : ∀ j ∈ rowFull b.1, nodeIsByz j = false → ((impl f).node st j).fast.vote = some (some b.2) ∨
    ∃ L, ((impl f).node st j).fast.grp.row = some (b.1, .full L) ∧ b.2 ∈ L
  pairFull : ∀ j ∈ rowFull b.1, ∀ k ∈ rowFull b.1, j ≠ k → nodeIsByz j = false → nodeIsByz k = false →
    ∀ L K, ((impl f).node st j).fast.grp.row = some (b.1, .full L) →
      ((impl f).node st k).fast.grp.row = some (b.1, .full K) → minVal (common L K) = some b.2
  pairPref : ∀ j ∈ rowFull b.1, ∀ k ∈ rowKeep b.1, k ∉ rowFull b.1 →
    nodeIsByz j = false → nodeIsByz k = false →
    ∀ L P, ((impl f).node st j).fast.grp.row = some (b.1, .full L) →
      ((impl f).node st k).fast.grp.row = some (b.1, .pref P) → minVal (commonPref L P) = some b.2

/-- 5-of-7 mixed voter-row certification (`cert5_qr`) for `n = 7, f = 2, |canonNodes b.1| = 5`,
using bottleneck-lifting `c5Rank` order and carrying pairwise row consistency on `R`. -/
structure Certified5 (st : (impl f).State) (n : ℕ) (b : Ballot) : Prop where
  hpar : participants.length = 7
  hfs : fullStateSize = 3
  hclen : (canonNodes b.1).length = 5
  witness : ∃ V R : List ℕ, V.Sublist participants ∧ R.Sublist participants ∧
    5 ≤ V.length + R.length ∧
    (∀ j ∈ V, nodeIsByz j = false → ((impl f).node st j).fast.vote = some (some b.2)) ∧
    (∀ j ∈ R, j ∈ b.1 ∧ j ∉ V ∧ isEkrStub j b.1 = false ∧
      (nodeIsByz j = false → ∃ body, ((impl f).node st j).fast.grp.row = some (b.1, body) ∧
        (j ∈ rowFull b.1 → ∃ L, body = .full L ∧ b.2 ∈ L))) ∧
    (∀ j ∈ R, j ∈ rowFull b.1 → ∀ k ∈ R, k ∈ rowFull b.1 → j ≠ k →
      nodeIsByz j = false → nodeIsByz k = false →
      ∀ L K, ((impl f).node st j).fast.grp.row = some (b.1, .full L) →
        ((impl f).node st k).fast.grp.row = some (b.1, .full K) → minVal (common L K) = some b.2) ∧
    (∀ j ∈ R, j ∈ rowFull b.1 → ∀ k ∈ R, k ∈ rowKeep b.1 → k ∉ rowFull b.1 →
      nodeIsByz j = false → nodeIsByz k = false →
      ∀ L P, ((impl f).node st j).fast.grp.row = some (b.1, .full L) →
        ((impl f).node st k).fast.grp.row = some (b.1, .pref P) → minVal (commonPref L P) = some b.2)
  guard :
    (n ∈ rowKeep b.1 ∧ (nodeIsByz n = false → ((impl f).node st n).fast.vote = some (some b.2)) ∧
      ∀ j ∈ rowKeep b.1, c5Rank j ≤ c5Rank n → nodeIsByz j = false →
        ((impl f).node st j).fast.vote = some (some b.2) ∨
          ∃ body, ((impl f).node st j).fast.grp.row = some (b.1, body)) ∨
    (∀ j ∈ c5Top3 (rowKeep b.1), nodeIsByz j = false → ((impl f).node st j).fast.vote = some (some b.2)) ∨
    (∃ r0 ∈ rowKeep b.1,
      (nodeIsByz r0 = false → ∃ body, ((impl f).node st r0).fast.grp.row = some (b.1, body)) ∧
      ∀ j ∈ rowKeep b.1, j ≠ r0 → nodeIsByz j = false → ((impl f).node st j).fast.vote = some (some b.2))

/-- 6-of-7 mixed voter-row certification (`cert6_2rk` and `cert6_3rk`) for `n = 7, f = 2, |canonNodes b.1| = 5`. -/
structure Certified6 (st : (impl f).State) (b : Ballot) : Prop where
  hpar : participants.length = 7
  hfs : fullStateSize = 3
  hclen : (canonNodes b.1).length = 5
  witness : ∃ V R : List ℕ, V.Sublist participants ∧ R.Sublist participants ∧
    6 ≤ V.length + R.length ∧
    (∀ j ∈ V, nodeIsByz j = false → ((impl f).node st j).fast.vote = some (some b.2)) ∧
    (∀ j ∈ R, j ∈ b.1 ∧ j ∉ V ∧ isEkrStub j b.1 = false ∧
      (nodeIsByz j = false → ∃ body, ((impl f).node st j).fast.grp.row = some (b.1, body))) ∧
    ((4 ≤ V.length ∧ (∃ r ∈ R, r ∈ rowFull b.1) ∧
        2 ≤ (R.filter fun j => inNats j (rowKeep b.1)).length) ∨
      (3 ≤ V.length ∧ 3 ≤ (R.filter fun j => inNats j (rowKeep b.1)).length)) ∧
    (∀ j ∈ R, j ∈ rowFull b.1 → ∀ k ∈ R, k ∈ rowFull b.1 → j ≠ k →
      nodeIsByz j = false → nodeIsByz k = false →
      ∀ L K, ((impl f).node st j).fast.grp.row = some (b.1, .full L) →
        ((impl f).node st k).fast.grp.row = some (b.1, .full K) → minVal (common L K) = some b.2) ∧
    (∀ j ∈ R, j ∈ rowFull b.1 → ∀ k ∈ R, k ∈ rowKeep b.1 → k ∉ rowFull b.1 →
      nodeIsByz j = false → nodeIsByz k = false →
      ∀ L P, ((impl f).node st j).fast.grp.row = some (b.1, .full L) →
        ((impl f).node st k).fast.grp.row = some (b.1, .pref P) → minVal (commonPref L P) = some b.2)

/-- A positive voter can use rows from different rosters if it lies in
every retained set and observes positive votes throughout its initial
rank segment in each of them. At most one row can name each roster. -/
structure CertifiedCross (st : (impl f).State) (n : ℕ) (b : Ballot) : Prop where
  selfVote : nodeIsByz n = false → ((impl f).node st n).fast.vote = some (some b.2)
  report : ∀ j ∈ b.1, nodeIsByz j = false →
    ((impl f).node st j).fast.vote = some (some b.2) ∨
      ∃ S body, ((impl f).node st j).fast.grp.row = some (S, body) ∧
        isEkrStub j S = false ∧ n ∈ rowKeep S ∧
        ∀ k ∈ rowKeep S, c5Rank k ≤ c5Rank n → nodeIsByz k = false →
          ((impl f).node st k).fast.vote = some (some b.2)
  distinct : ∀ j ∈ b.1, ∀ k ∈ b.1, nodeIsByz j = false → nodeIsByz k = false →
    ∀ S B D, ((impl f).node st j).fast.grp.row = some (S, B) →
      ((impl f).node st k).fast.grp.row = some (S, D) → j = k
  origin : ∃ V, IsWeakQuorum V ∧ ∀ j ∈ V, j ∈ participants ∧
    (nodeIsByz j = false → ((impl f).node st j).fast.vote = some (some b.2))

/-- A standard, ranked, six-report or cross-roster certificate. -/
abbrev Certified (st : (impl f).State) (n : ℕ) (b : Ballot) : Prop :=
  CertifiedStd st b ∨ Certified5 st n b ∨ Certified6 st b ∨ CertifiedCross st n b

/-- A strict commitment records evidence at its signer. Later
messages can provide extra support without invalidating this evidence.
The general-size branch retains the original global witness. -/
abbrev Received (st : (impl f).State) (n : ℕ) (b : Ballot) : Prop :=
  (participants.length = 7 ∧ b.1 ⊆ participants ∧
    (((impl f).node st n).fast.StrongLocal n b ∨ ((impl f).node st n).fast.StrictSwitch n b)) ∨
  (participants.length ≠ 7 ∧ Certified st n b)

/-- Invariants of the group decision. Honest nodes send their row and their state, and the recorded
rows and states of honest nodes are theirs. A row goes with a blank vote; its full-list values are
valid votes and have been proposed, since it is only cast if `1 ≤ f`. A node commits only to the
value certified by the members of a group, a quorum with the node. -/
structure GroupInv (st : (impl f).State) : Prop where
  rowSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ c,
    decodeRow participants.length msg.2 = some c →
    ((impl f).node st msg.1).fast.grp.row = some c
  ownRowSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ c,
    decodeOwnRow participants.length msg.2 = some c →
    ∃ v, ((impl f).node st msg.1).ownReference = some v ∧
      ((impl f).node st msg.1).fast.grp.row = some (c.1, .full (v :: c.2))
  rowRecv : ∀ n, ∀ e ∈ ((impl f).node st n).fast.grp.rowMsgs, nodeIsByz e.1 = false →
    ((impl f).node st e.1).fast.grp.row = some e.2
  ownRowRecv : ∀ n, ∀ e ∈ ((impl f).node st n).fast.grp.ownRowMsgs, nodeIsByz e.1 = false →
    ∃ v, ((impl f).node st e.1).ownReference = some v ∧
      ((impl f).node st e.1).fast.grp.row = some (e.2.1, .full (v :: e.2.2))
  noneSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → msg.2 = [253, 8] →
    ((impl f).node st msg.1).fast.grp.state = some none
  stateSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ c,
    decodeBallot participants.length msg.2 = some c →
    ∃ b, ((impl f).node st msg.1).fast.grp.state = some (some b) ∧
      ((impl f).node st msg.1).fast.grp.stateSent = true ∧ msg.2 = encodeBallot b
  stateRecv : ∀ n, ∀ e ∈ ((impl f).node st n).fast.grp.stateMsgs, nodeIsByz e.1 = false →
    ((impl f).node st e.1).fast.grp.state = some e.2
  ackSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ S,
    decodeAck participants.length msg.2 = some S →
    ∃ b, ((impl f).node st msg.1).fast.grp.state = some (some b) ∧ msg.2 = encodeAck b.1
  ackRecv : ∀ n, ∀ e ∈ ((impl f).node st n).fast.grp.ackMsgs, nodeIsByz e.1 = false →
    ∃ b, ((impl f).node st e.1).fast.grp.state = some (some b) ∧ b.1 = e.2
  rowAckSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → isRowAck msg.1 msg.2 = true →
    ∃ b, ((impl f).node st msg.1).fast.grp.state = some (some b) ∧
      ((∃ r, ((impl f).node st msg.1).fast.grp.row = some r ∧ r.1 = b.1) ∨
        ((impl f).node st msg.1).fast.vote = some (some b.2) ∧
          ((impl f).node st msg.1).fast.RelayReady msg.1 b.2)
  rowAckRecv : ∀ n, ∀ j ∈ ((impl f).node st n).fast.grp.rowAckMsgs, nodeIsByz j = false →
    ∃ b, ((impl f).node st j).fast.grp.state = some (some b) ∧
      ((∃ r, ((impl f).node st j).fast.grp.row = some r ∧ r.1 = b.1) ∨
        ((impl f).node st j).fast.vote = some (some b.2) ∧
          ((impl f).node st j).fast.RelayReady j b.2)
  ekrStubSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → isZeroStubRow msg.1 = true →
    msg.2 = [] → ((impl f).node st msg.1).fast.grp.row = some (zeroRow msg.1)
  ekrStubRecv : ∀ n, ∀ j ∈ ((impl f).node st n).fast.grp.ekrStubMsgs, nodeIsByz j = false →
    ∃ S body, isEkrStub j S = true ∧ ((impl f).node st j).fast.grp.row = some (S, body)
  noneStateSent : ∀ n, ((impl f).node st n).fast.grp.state = some none →
    ((impl f).node st n).fast.grp.stateSent = true
  row : ∀ n b, ((impl f).node st n).fast.grp.row = some b →
    ((impl f).node st n).fast.vote = some none ∧ b.1.length ≤ participants.length ∧
      n ∈ participants ∧ b.1 ⊆ participants ∧
      (∀ L, b.2 = .full L → L ⊆ ((impl f).node st n).validVotes) ∧
      (n ∈ rowFull b.1 → ∃ L, b.2 = .full L) ∧
      (n ∈ rowKeep b.1 → n ∉ rowFull b.1 → ∃ P, b.2 = .pref P) ∧ 1 ≤ f
  rowLen : ∀ n, ∀ e ∈ ((impl f).node st n).fast.grp.rowMsgs, e.2.1.length ≤ participants.length
  ownRowLen : ∀ n, ∀ e ∈ ((impl f).node st n).fast.grp.ownRowMsgs, e.2.1.length ≤ participants.length
  commit : ∀ n b, ((impl f).node st n).fast.grp.state = some (some b) →
    n ∈ participants ∧ b.1.length ≤ participants.length ∧ IsQuorum b.1 ∧
      (participants.length ≠ 7 → nodeIsByz n = false →
        ((impl f).node st n).fast.vote = some (some b.2) ∨
          ∃ r, ((impl f).node st n).fast.grp.row = some r) ∧
      Received st n b

/-- Preserve the roster chosen by the authenticated sender, and the
checked relation between that roster and the candidate in the snapshot. -/
theorem GroupInv.flexibleStubRecv {st : (impl f).State} (G : GroupInv st)
    (n j : ℕ) {V : List ℕ} (h : j ∈ ((impl f).node st n).fast.grp.supportingStubs V)
    (hh : nodeIsByz j = false) :
    ∃ S body, (isEkrStub j S = true ∧ supportsRoster j S V = true) ∧
      ((impl f).node st j).fast.grp.row = some (S, body) := by
  unfold Group.supportingStubs at h
  obtain ⟨⟨u, T, K⟩, hm, hj⟩ := List.mem_map.1 h
  change u = j at hj
  subst j
  obtain ⟨hr, hT⟩ := List.mem_filter.1 hm
  rw [Bool.and_eq_true] at hT
  exact ⟨T, K, hT, G.rowRecv n _ hr hh⟩

omit [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump]
  [AsksConfig] [TroConfig] in
/-- Helper properties of `(F.recvOwnRow src b).grp`. -/
private theorem Fast.recvOwnRow_grp_fields (src : ℕ) (b : FullRow) (F : Fast) :
    (F.recvOwnRow src b).grp.row = F.grp.row ∧
    (F.recvOwnRow src b).grp.state = F.grp.state ∧
    (F.recvOwnRow src b).grp.stateSent = F.grp.stateSent ∧
    F.grp.rowMsgs ⊆ (F.recvOwnRow src b).grp.rowMsgs ∧
    F.grp.ownRowMsgs ⊆ (F.recvOwnRow src b).grp.ownRowMsgs ∧
    (F.recvOwnRow src b).grp.stateMsgs = F.grp.stateMsgs ∧
    F.grp.ackMsgs ⊆ (F.recvOwnRow src b).grp.ackMsgs ∧
    (F.recvOwnRow src b).grp.rowAckMsgs = F.grp.rowAckMsgs ∧
    (∀ e ∈ (F.recvOwnRow src b).grp.ownRowMsgs, e ∈ F.grp.ownRowMsgs ∨ e = (src, b)) ∧
    (∀ e ∈ (F.recvOwnRow src b).grp.rowMsgs, e ∈ F.grp.rowMsgs ∨
      ∃ v, (src, v) ∈ F.inMsgs ∧ e = (src, (b.1, .full (v :: b.2)))) ∧
    (∀ e ∈ (F.recvOwnRow src b).grp.ackMsgs, e ∈ F.grp.ackMsgs ∨
      (src ∈ F.grp.rowAckMsgs ∧ ∃ v, (src, v) ∈ F.inMsgs ∧ e = (src, b.1))) := by
  have hVg : (F.recvVote src none).grp = F.grp := by unfold Fast.recvVote; split_ifs <;> rfl
  have hVi : (F.recvVote src none).inMsgs = F.inMsgs := Fast.recvVote_inMsgs _ _ _
  unfold Fast.recvOwnRow
  dsimp only
  rw [hVg, hVi]
  have hO := Group.recvOwnRowRaw_fields src b F.grp
  cases hf : F.inMsgs.find? fun m => decide (m.1 = src) with
  | none =>
    exact ⟨hO.1, hO.2.1, hO.2.2.1, hO.2.2.2.1 ▸ List.Subset.refl _, hO.2.2.2.2.2.2.2.1,
      hO.2.2.2.2.1, hO.2.2.2.2.2.1 ▸ List.Subset.refl _, hO.2.2.2.2.2.2.1,
      hO.2.2.2.2.2.2.2.2, fun e he => .inl (hO.2.2.2.1 ▸ he),
      fun e he => .inl (hO.2.2.2.2.2.1 ▸ he)⟩
  | some p =>
    have hp1 : p.1 = src := by
      have := List.find?_some hf
      simpa using this
    have hpm : (src, p.2) ∈ F.inMsgs := hp1 ▸ List.mem_of_find?_eq_some hf
    have hR := (Group.recv_fields src (F.grp.recvOwnRowRaw src b)).1 (b.1, .full (p.2 :: b.2))
    refine ⟨hR.1.trans hO.1, hR.2.1.trans hO.2.1, hR.2.2.1.trans hO.2.2.1,
      hO.2.2.2.1 ▸ hR.2.2.2.2.2.2.1, hR.2.2.2.1 ▸ hO.2.2.2.2.2.2.2.1,
      hR.2.2.2.2.1.trans hO.2.2.2.2.1, hO.2.2.2.2.2.1 ▸ hR.2.2.2.2.2.2.2.2.1,
      hR.2.2.2.2.2.1.trans hO.2.2.2.2.2.2.1,
      fun e he => hO.2.2.2.2.2.2.2.2 e (hR.2.2.2.1 ▸ he), fun e he => ?_, fun e he => ?_⟩
    · rcases hR.2.2.2.2.2.2.2.1 e he with he | rfl
      · exact .inl (hO.2.2.2.1 ▸ he)
      · exact .inr ⟨p.2, hpm, rfl⟩
    · rcases hR.2.2.2.2.2.2.2.2.2 e he with he | ⟨hra, rfl⟩
      · exact .inl (hO.2.2.2.2.2.1 ▸ he)
      · exact .inr ⟨hO.2.2.2.2.2.2.1 ▸ hra, p.2, hpm, rfl⟩

omit [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump]
  [AsksConfig] [TroConfig] in
private theorem Fast.recvOwnRow_ekrStubMsgs (src : ℕ) (b : FullRow) (F : Fast) :
    (F.recvOwnRow src b).grp.ekrStubMsgs = F.grp.ekrStubMsgs := by
  have hVg : (F.recvVote src none).grp = F.grp := by unfold Fast.recvVote; split_ifs <;> rfl
  unfold Fast.recvOwnRow
  dsimp only
  rw [hVg, Fast.recvVote_inMsgs]
  cases F.inMsgs.find? fun m => decide (m.1 = src) with
  | none => exact (Group.recv_ekrStubMsgs src F.grp).2.2.2.1 b
  | some p =>
    exact ((Group.recv_ekrStubMsgs src _).1 _).trans ((Group.recv_ekrStubMsgs src F.grp).2.2.2.1 b)

/-- The row and the state of a node, and the recorded ones, are kept. -/
theorem step_grp_mono {st st' : (impl f).State} (hstep : (impl f).sem.step st st') (n : ℕ)
    (hv : ∀ b, ((impl f).node st n).fast.grp.row = some b →
      ((impl f).node st n).fast.vote ≠ none) :
    (∀ b, ((impl f).node st n).fast.grp.row = some b →
      ((impl f).node st' n).fast.grp.row = some b) ∧
    (∀ o, ((impl f).node st n).fast.grp.state = some o →
      ((impl f).node st' n).fast.grp.state = some o) ∧
    ((impl f).node st n).fast.grp.rowMsgs ⊆ ((impl f).node st' n).fast.grp.rowMsgs ∧
    ((impl f).node st n).fast.grp.stateMsgs ⊆ ((impl f).node st' n).fast.grp.stateMsgs ∧
    (((impl f).node st n).fast.grp.stateSent = true →
      ((impl f).node st' n).fast.grp.stateSent = true) ∧
    ((impl f).node st n).fast.grp.ackMsgs ⊆ ((impl f).node st' n).fast.grp.ackMsgs ∧
    ((impl f).node st n).fast.grp.ownRowMsgs ⊆ ((impl f).node st' n).fast.grp.ownRowMsgs ∧
    ((impl f).node st n).fast.grp.rowAckMsgs ⊆ ((impl f).node st' n).fast.grp.rowAckMsgs ∧
    ((impl f).node st n).fast.grp.ekrStubMsgs ⊆ ((impl f).node st' n).fast.grp.ekrStubMsgs := by
  rcases step_grp hstep n with e1 | ⟨-, e1 | ⟨msg, -, e1⟩⟩
  · rw [e1]
    exact ⟨fun _ h => h, fun _ h => h, List.Subset.refl _, List.Subset.refl _, id,
      List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
  · rw [e1, (Node.fastSend_fast _ _).2.2.2.2]
    refine ⟨fun b h => ?_, fun o h => Fast.fix_mono h, List.Subset.refl _, List.Subset.refl _,
      fun h => Fast.fix_stateSent_mono h, List.Subset.refl _, List.Subset.refl _,
      List.Subset.refl _, List.Subset.refl _⟩
    obtain ⟨h1, -, h2, -⟩ := Node.preCast_fields n ((impl f).node st n)
    refine Fast.castVote_row_mono (fun b hb => ?_) (h2.trans h)
    rw [h1]
    exact hv b (h2.symm.trans hb)
  · rw [e1]
    rcases Node.handleMsg_grp msg ((impl f).node st n) with e | ⟨b, -, e⟩ | ⟨v, b, -, -, e⟩ |
        ⟨b, -, e⟩ | ⟨-, e⟩ | ⟨b, -, e⟩ | ⟨S, -, e⟩ | ⟨hk, -⟩ | ⟨-, e⟩ | ⟨-, -, -, e⟩ <;> first | rw [e] | skip
    · exact ⟨fun _ h => h, fun _ h => h, List.Subset.refl _, List.Subset.refl _, id,
        List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, h8, -⟩ := (Group.recv_fields msg.1 ((impl f).node st n).fast.grp).1 b
      rw [h1, h2, h3, h4, h5, h6, (Group.recv_ekrStubMsgs _ _).1]
      exact ⟨fun _ h => h, fun _ h => h, h7, List.Subset.refl _, id, h8, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, h8, -⟩ :=
        (Group.recv_fields msg.1 ((impl f).node st n).fast.grp).1 (b.1, .full (v :: b.2))
      rw [h1, h2, h3, h4, h5, h6, (Group.recv_ekrStubMsgs _ _).1]
      exact ⟨fun _ h => h, fun _ h => h, h7, List.Subset.refl _, id, h8, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -, -, -⟩ :=
        Fast.recvOwnRow_grp_fields msg.1 b ((impl f).node st n).fast
      rw [h1, h2, h3, h6, h8, Fast.recvOwnRow_ekrStubMsgs]
      exact ⟨fun _ h => h, fun _ h => h, h4, List.Subset.refl _, id, h7, h5, List.Subset.refl _, List.Subset.refl _⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := (Group.recv_fields msg.1 ((impl f).node st n).fast.grp).2.1 none
      rw [h1, h2, h3, h4, h5, h6, h7, (Group.recv_ekrStubMsgs _ _).2.1]
      exact ⟨fun _ h => h, fun _ h => h, List.Subset.refl _, h8, id, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ :=
        (Group.recv_fields msg.1 ((impl f).node st n).fast.grp).2.1 (some b)
      rw [h1, h2, h3, h4, h5, h6, h7, (Group.recv_ekrStubMsgs _ _).2.1]
      exact ⟨fun _ h => h, fun _ h => h, List.Subset.refl _, h8, id, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ :=
        (Group.recv_fields msg.1 ((impl f).node st n).fast.grp).2.2 S
      rw [h1, h2, h3, h4, h5, h6, h7, (Group.recv_ekrStubMsgs _ _).2.2.1]
      exact ⟨fun _ h => h, fun _ h => h, List.Subset.refl _, List.Subset.refl _, id, h8, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
    · exact ⟨fun _ h => hk.row.trans h, fun _ h => hk.state.trans h, hk.rowSub,
        fun x h => by rw [hk.stateMsgs]; exact h, fun h => hk.stateSent.trans h,
        hk.ackSub, fun x h => by rw [hk.ownRowMsgs]; exact h,
        fun x h => by rw [hk.rowAckMsgs]; exact h,
        fun x h => by rw [hk.ekrStubMsgs]; exact h⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, h8, -⟩ :=
        Group.recvRowAck_fields msg.1 ((impl f).node st n).fast.grp
      rw [h1, h2, h3, h4, h5, h6, (Group.recv_ekrStubMsgs _ _).2.2.2.2]
      exact ⟨fun _ h => h, fun _ h => h, List.Subset.refl _, List.Subset.refl _, id, h8, List.Subset.refl _, h7, List.Subset.refl _⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, h8, -⟩ :=
        (Group.recv_fields msg.1 ((impl f).node st n).fast.grp).1 (zeroRow msg.1)
      rw [h1, h2, h3, h4, h5, h6, (Group.recv_ekrStubMsgs _ _).1]
      exact ⟨fun _ h => h, fun _ h => h, h7, List.Subset.refl _, id, h8, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩

omit [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
/-- Messages do not change the row, state, or `stateSent` flag of a node. -/
theorem handleMsg_grp_own (msg : Message) (s : Node) :
    (s.handleMsg msg).fast.grp.row = s.fast.grp.row ∧
      (s.handleMsg msg).fast.grp.state = s.fast.grp.state ∧
      (s.handleMsg msg).fast.grp.stateSent = s.fast.grp.stateSent := by
  rcases Node.handleMsg_grp msg s with e | ⟨b, -, e⟩ | ⟨v, b, -, -, e⟩ |
      ⟨b, -, e⟩ | ⟨-, e⟩ | ⟨b, -, e⟩ | ⟨S, -, e⟩ | ⟨hk, -⟩ | ⟨-, e⟩ | ⟨-, -, -, e⟩ <;> first | rw [e] | skip
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨((Group.recv_fields _ _).1 _).1, ((Group.recv_fields _ _).1 _).2.1,
      ((Group.recv_fields _ _).1 _).2.2.1⟩
  · exact ⟨((Group.recv_fields _ _).1 _).1, ((Group.recv_fields _ _).1 _).2.1,
      ((Group.recv_fields _ _).1 _).2.2.1⟩
  · exact ⟨(Fast.recvOwnRow_grp_fields _ _ _).1, (Fast.recvOwnRow_grp_fields _ _ _).2.1,
      (Fast.recvOwnRow_grp_fields _ _ _).2.2.1⟩
  · exact ⟨((Group.recv_fields _ _).2.1 _).1, ((Group.recv_fields _ _).2.1 _).2.1,
      ((Group.recv_fields _ _).2.1 _).2.2.1⟩
  · exact ⟨((Group.recv_fields _ _).2.1 _).1, ((Group.recv_fields _ _).2.1 _).2.1,
      ((Group.recv_fields _ _).2.1 _).2.2.1⟩
  · exact ⟨((Group.recv_fields _ _).2.2 _).1, ((Group.recv_fields _ _).2.2 _).2.1,
      ((Group.recv_fields _ _).2.2 _).2.2.1⟩
  · exact ⟨hk.row, hk.state, hk.stateSent⟩
  · exact ⟨(Group.recvRowAck_fields _ _).1, (Group.recvRowAck_fields _ _).2.1,
      (Group.recvRowAck_fields _ _).2.2.1⟩
  · exact ⟨((Group.recv_fields _ _).1 _).1, ((Group.recv_fields _ _).1 _).2.1,
      ((Group.recv_fields _ _).1 _).2.2.1⟩

omit [TroConfig] in
/-- The reports of honest nodes that certify a value are kept. -/
theorem CertifiedStd.mono {st st' : (impl f).State} {b : Ballot} (h : CertifiedStd st b)
    (hv : ∀ j o, ((impl f).node st j).fast.vote = some o → ((impl f).node st' j).fast.vote = some o)
    (hr : ∀ j r, ((impl f).node st j).fast.grp.row = some r →
      ((impl f).node st' j).fast.grp.row = some r)
    (hb : ∀ j r, ((impl f).node st' j).fast.grp.row = some r →
      ((impl f).node st' j).fast.vote = some none) : CertifiedStd st' b := by
  obtain ⟨Q, hQ, hRK, hrep⟩ := h.quorum
  have key : ∀ j ∈ rowKeep b.1, nodeIsByz j = false → ∀ body,
      ((impl f).node st' j).fast.grp.row = some (b.1, body) →
      ((impl f).node st j).fast.grp.row = some (b.1, body) := fun j hj hh body hL => by
    rcases hrep j (hRK hj) hh with h1 | ⟨-, ⟨K, h1⟩ | ⟨hekr, -⟩⟩
    · have h2 := hb j _ hL
      rw [hv j _ h1] at h2
      cases h2
    · rw [← hL, hr j _ h1]
      exact h1
    · exact absurd hj (not_mem_rowKeep_of_isEkrStub f hekr)
  refine ⟨⟨Q, hQ, hRK, fun j hj hh => (hrep j hj hh).imp (hv j _) fun ⟨hsub, h1⟩ =>
        ⟨hsub, h1.imp (fun ⟨body, h2⟩ => ⟨body, hr j _ h2⟩)
          (fun ⟨hekr, S, body, heS, h2⟩ => ⟨hekr, S, body, heS, hr j _ h2⟩)⟩⟩,
    fun j hj hh => (h.keep j hj hh).imp (hv j _) fun ⟨L, h1, h2⟩ => ⟨L, hr j _ h1, h2⟩,
    fun j hj k hk hne hjh hkh L K hL hK => ?_,
    fun j hj k hk hnf hjh hkh L P hL hP => ?_⟩
  · exact h.pairFull j hj k hk hne hjh hkh L K
      (key j ((rowFull_sublist_rowKeep b.1).subset hj) hjh _ hL)
      (key k ((rowFull_sublist_rowKeep b.1).subset hk) hkh _ hK)
  · exact h.pairPref j hj k hk hnf hjh hkh L P
      (key j ((rowFull_sublist_rowKeep b.1).subset hj) hjh _ hL)
      (key k hk hkh _ hP)

theorem Certified5.mono {st st' : (impl f).State} {n : ℕ} {b : Ballot} (h : Certified5 st n b)
    (hv : ∀ j o, ((impl f).node st j).fast.vote = some o → ((impl f).node st' j).fast.vote = some o)
    (hr : ∀ j r, ((impl f).node st j).fast.grp.row = some r →
      ((impl f).node st' j).fast.grp.row = some r) : Certified5 st' n b := by
  obtain ⟨V, R, hVsub, hRsub, hVRlen, hVrep, hRrep, hPF, hPP⟩ := h.witness
  have hback : ∀ j ∈ R, nodeIsByz j = false → ∀ body,
      ((impl f).node st' j).fast.grp.row = some (b.1, body) →
      ((impl f).node st j).fast.grp.row = some (b.1, body) := fun j hj hh body hL => by
    obtain ⟨body0, h0, -⟩ := (hRrep j hj).2.2.2 hh
    have h1 := hr j _ h0
    rw [hL] at h1
    cases h1
    exact h0
  exact ⟨h.hpar, h.hfs, h.hclen,
    ⟨V, R, hVsub, hRsub, hVRlen, fun j hj hh => hv j _ (hVrep j hj hh),
     fun j hj =>
       let ⟨hjS, hjNV, hjNE, hjR⟩ := hRrep j hj
       ⟨hjS, hjNV, hjNE, fun hh => (hjR hh).imp fun body ⟨h1, h2⟩ => ⟨hr j _ h1, h2⟩⟩,
     fun j hj hjRF k hk hkRF hne hjh hkh L K hL hK =>
       hPF j hj hjRF k hk hkRF hne hjh hkh L K (hback j hj hjh _ hL) (hback k hk hkh _ hK),
     fun j hj hjRF k hk hkRK hkNF hjh hkh L P hL hP =>
       hPP j hj hjRF k hk hkRK hkNF hjh hkh L P (hback j hj hjh _ hL) (hback k hk hkh _ hP)⟩,
    h.guard.imp (fun ⟨hnRK, hnv, hle⟩ => ⟨hnRK, fun hh => hv n _ (hnv hh),
      fun j hj hjn hh => (hle j hj hjn hh).imp (hv j _) fun ⟨body, h1⟩ => ⟨body, hr j _ h1⟩⟩)
      (fun h2 => h2.imp (fun htake j hj hh => hv j _ (htake j hj hh))
        (fun ⟨r0, hr0, hr0R, hall⟩ => ⟨r0, hr0, fun hh => (hr0R hh).imp fun body h1 => hr r0 _ h1,
          fun j hj hne hh => hv j _ (hall j hj hne hh)⟩))⟩

theorem Certified6.mono {st st' : (impl f).State} {b : Ballot} (h : Certified6 st b)
    (hv : ∀ j o, ((impl f).node st j).fast.vote = some o → ((impl f).node st' j).fast.vote = some o)
    (hr : ∀ j r, ((impl f).node st j).fast.grp.row = some r →
      ((impl f).node st' j).fast.grp.row = some r) : Certified6 st' b := by
  obtain ⟨V, R, hVsub, hRsub, hVRlen, hVrep, hRrep, hgrd6, hPF, hPP⟩ := h.witness
  have hback : ∀ j ∈ R, nodeIsByz j = false → ∀ body,
      ((impl f).node st' j).fast.grp.row = some (b.1, body) →
      ((impl f).node st j).fast.grp.row = some (b.1, body) := fun j hj hh body hL => by
    obtain ⟨body0, h0⟩ := (hRrep j hj).2.2.2 hh
    have h1 := hr j _ h0
    rw [hL] at h1
    cases h1
    exact h0
  exact ⟨h.hpar, h.hfs, h.hclen,
    ⟨V, R, hVsub, hRsub, hVRlen, fun j hj hh => hv j _ (hVrep j hj hh),
     fun j hj =>
       let ⟨hjS, hjNV, hjNE, hjR⟩ := hRrep j hj
       ⟨hjS, hjNV, hjNE, fun hh => (hjR hh).imp fun body h1 => hr j _ h1⟩,
     hgrd6,
     fun j hj hjRF k hk hkRF hne hjh hkh L K hL hK =>
       hPF j hj hjRF k hk hkRF hne hjh hkh L K (hback j hj hjh _ hL) (hback k hk hkh _ hK),
     fun j hj hjRF k hk hkRK hkNF hjh hkh L P hL hP =>
       hPP j hj hjRF k hk hkRK hkNF hjh hkh L P (hback j hj hjh _ hL) (hback k hk hkh _ hP)⟩⟩

/-- Every member of the support has already cast a vote or a row. A new
same-roster collision therefore cannot appear on a subsequent step. -/
theorem CertifiedCross.mono {st st' : (impl f).State} {n : ℕ} {b : Ballot}
    (h : CertifiedCross st n b)
    (hv : ∀ j o, ((impl f).node st j).fast.vote = some o → ((impl f).node st' j).fast.vote = some o)
    (hr : ∀ j r, ((impl f).node st j).fast.grp.row = some r →
      ((impl f).node st' j).fast.grp.row = some r)
    (hb : ∀ j r, ((impl f).node st' j).fast.grp.row = some r →
      ((impl f).node st' j).fast.vote = some none) : CertifiedCross st' n b := by
  have back : ∀ j ∈ b.1, nodeIsByz j = false → ∀ r,
      ((impl f).node st' j).fast.grp.row = some r →
      ((impl f).node st j).fast.grp.row = some r := by
    intro j hj hh r hnew
    rcases h.report j hj hh with hpos | ⟨S, body, hrow, -⟩
    · have hpos' := hv j _ hpos
      rw [hb j _ hnew] at hpos'
      cases hpos'
    · have hrow' := hr j _ hrow
      rw [hnew] at hrow'
      exact hrow.trans hrow'.symm
  refine ⟨fun hn => hv n _ (h.selfVote hn), ?_, ?_, ?_⟩
  · intro j hj hh
    rcases h.report j hj hh with hpos | ⟨S, body, hrow, hne, hn, hprior⟩
    · exact .inl (hv j _ hpos)
    · exact .inr ⟨S, body, hr j _ hrow, hne, hn,
        fun k hk hle hkh => hv k _ (hprior k hk hle hkh)⟩
  · intro j hj k hk hjb hkb S B D hjr hkr
    exact h.distinct j hj k hk hjb hkb S B D (back j hj hjb _ hjr) (back k hk hkb _ hkr)
  · obtain ⟨V, hweak, hpos⟩ := h.origin
    exact ⟨V, hweak, fun j hj => ⟨(hpos j hj).1, fun hh => hv j _ ((hpos j hj).2 hh)⟩⟩

theorem Certified.mono {st st' : (impl f).State} {n : ℕ} {b : Ballot} (h : Certified st n b)
    (hv : ∀ j o, ((impl f).node st j).fast.vote = some o → ((impl f).node st' j).fast.vote = some o)
    (hr : ∀ j r, ((impl f).node st j).fast.grp.row = some r →
      ((impl f).node st' j).fast.grp.row = some r)
    (hb : ∀ j r, ((impl f).node st' j).fast.grp.row = some r →
      ((impl f).node st' j).fast.vote = some none) : Certified st' n b :=
  h.imp (fun h1 => h1.mono hv hr hb) (fun h2 => h2.imp (fun h5 => h5.mono hv hr)
    (fun h3 => h3.imp (fun h6 => h6.mono hv hr) (fun hc => hc.mono hv hr hb)))

/-- The witnesses for a strict commit only require positive facts about
received messages. The neutral mark of a switcher is already frozen by
its vote. -/
theorem received_strict_step {st st' : (impl f).State}
    (hs : (impl f).sem.step st st') (n : ℕ)
    (hr : ∀ r, ((impl f).node st n).fast.grp.row = some r →
      ((impl f).node st' n).fast.grp.row = some r)
    (hacks : ((impl f).node st n).fast.grp.ackMsgs ⊆ ((impl f).node st' n).fast.grp.ackMsgs)
    (hrows : ((impl f).node st n).fast.grp.rowMsgs ⊆ ((impl f).node st' n).fast.grp.rowMsgs)
    {b : Ballot}
    (h : ((impl f).node st n).fast.StrongLocal n b ∨
      ((impl f).node st n).fast.StrictSwitch n b) :
    ((impl f).node st' n).fast.StrongLocal n b ∨
      ((impl f).node st' n).fast.StrictSwitch n b := by
  have hv := step_voteMsgs_mono hs n
  rcases h with (⟨self, ha, support, w, hq, hw, votes⟩ | ⟨y, h⟩ | late) | ⟨hm, h0, ⟨x, hx⟩, hn, peers⟩
  · left
    left
    have same : ((impl f).node st' n).fast.StrictSelf n b.2 b.1 := by
      rcases self with direct | ⟨zero, id, x, cast, got, none⟩
      · exact .inl (direct.imp (fun e => hv e) (fun ⟨r, e⟩ => ⟨r, hr r e⟩))
      · have voted : ((impl f).node st n).fast.vote.isSome = true := by rw [cast]; rfl
        exact .inr ⟨zero, id, x, step_vote_mono hs cast, hv got, (step_classification hs voted).1.trans none⟩
    refine ⟨same,
      fun e => signal_inMsgs_mono hs n (ha e), fun i hi => ?_,
      w, hq, hw, fun i hi => (votes i hi).imp (fun e => hv e)
        (Or.imp (fun e => ⟨e.1, e.2.1, signal_claim_mono hs n e.2.2.1,
          signal_inMsgs_mono hs n e.2.2.2⟩)
          (fun e => ⟨e.1, e.2.1, signal_inMsgs_mono hs n e.2.2.1,
            e.2.2.2.imp fun _ hh => hrows hh⟩))⟩
    rcases support i hi with h | ⟨u, body, h, hu⟩ | ⟨hi1, h0, hc, had⟩
    · exact .inl (hv h)
    · exact .inr (.inl ⟨u, body, hrows h, hu.map (fun _ e => hv e) (fun _ e => e)⟩)
    · exact .inr (.inr ⟨hi1, h0, signal_claim_mono hs n hc, signal_inMsgs_mono hs n had⟩)
  · refine .inl (.inr (.inl ⟨y, h.self.imp (fun e => hv e) (fun ⟨r, e⟩ => ⟨r, hr r e⟩),
      signal_claim_mono hs n h.claim, signal_inMsgs_mono hs n h.primary,
      signal_inMsgs_mono hs n h.backup, h.distinct, h.zero, h.one, ?_, ?_, ?_, h.includes⟩))
    · obtain ⟨w, hw, hs', votes⟩ := h.source
      exact ⟨w, hw, hs', fun i hi => (votes i hi).imp_right (fun e => hv e)⟩
    · have lift : ∀ i, (i = 1 ∨ (i, some b.2) ∈ ((impl f).node st n).fast.voteMsgs) →
          (i = 1 ∨ (i, some b.2) ∈ ((impl f).node st' n).fast.voteMsgs) :=
        fun _ e => e.imp_right (fun z => hv z)
      intro i hi
      exact (h.firstMask i hi).imp (lift i) (fun ⟨u, e, hm, hu⟩ =>
        ⟨u, e, hrows hm, hu.map lift (fun _ e => e)⟩)
    · rcases h.extra with ⟨d, hp, hd, hn, hq, hm⟩ | pairs
      · refine .inl ⟨d, hp, hv hd, hn, hq, ?_⟩
        have lift : ∀ i, (i ≠ 1 ∧ ((i, some b.2) ∈ ((impl f).node st n).fast.voteMsgs ∨
            (i, some y) ∈ ((impl f).node st n).fast.voteMsgs)) →
            (i ≠ 1 ∧ ((i, some b.2) ∈ ((impl f).node st' n).fast.voteMsgs ∨
            (i, some y) ∈ ((impl f).node st' n).fast.voteMsgs)) :=
          fun _ e => ⟨e.1, e.2.imp (fun z => hv z) (fun z => hv z)⟩
        intro i hi
        exact (hm i hi).imp (lift i) (fun ⟨u, e, hm, hu⟩ =>
          ⟨u, e, hrows hm, hu.map lift (fun _ e => e)⟩)
      · right
        intro i hi
        rcases pairs i hi with hx | ⟨u, c, hu, more⟩
        · exact .inl (hv hx)
        refine .inr ⟨u, c, hrows hu, fun j hj hj' => ?_⟩
        exact (more j hj hj').imp (fun e => hv e)
          (fun ⟨v, a, he, hp⟩ => ⟨v, a, hrows he, hp⟩)
  · obtain ⟨member, self, had, anchor, ⟨a, ha, info⟩, ⟨w, hw, sub, votes⟩, mask⟩ := late
    refine .inl (.inr (.inr ⟨member, hv self, signal_inMsgs_mono hs n had, anchor,
      ⟨a, hacks ha, info⟩, ⟨w, hw, sub, fun i hi => hv (votes i hi)⟩, ?_⟩))
    have lift : ∀ i, (i = anchorFor b.1 ∨ (i, some b.2) ∈ ((impl f).node st n).fast.voteMsgs) →
        (i = anchorFor b.1 ∨ (i, some b.2) ∈ ((impl f).node st' n).fast.voteMsgs) :=
      fun _ e => e.imp_right (fun z => hv z)
    intro i hi
    exact (mask i hi).imp (lift i) (fun ⟨u, e, hm, hu⟩ =>
      ⟨u, e, hrows hm, hu.map lift (fun _ e => e)⟩)
  · right
    have voted : ((impl f).node st n).fast.vote.isSome = true := by rw [hx]; rfl
    refine ⟨hm, h0, ⟨x, step_vote_mono hs hx⟩, (step_classification hs voted).1.trans hn, ?_⟩
    intro i hi hne
    obtain ⟨e, m⟩ := peers i hi hne
    exact ⟨hv e, m.imp (fun z => signal_marked_mono hs n z)
      (fun z => ⟨z.1, signal_claim_mono hs n z.2⟩)⟩

/-- The node `j` has cast the row that `h` refers to: its early candidate values, then the late body. -/
def HintRowAt (st : (impl f).State) (j : ℕ) (h : List ℕ × Option ℕ × RowBody) : Prop :=
  ((impl f).node st j).fast.vote = some none ∧
    ((impl f).node st j).fast.grp.row =
      some (h.1, resolveHintBody ((impl f).node st j).fast.hintOut h.2.2) ∧
    match h.2.1 with
    | some c => c = ((impl f).node st j).fast.hintOut.length
    | none => ((impl f).node st j).fast.hintFinalSent = true

theorem step_hintRowAt {st st' : (impl f).State} (hstep : (impl f).sem.step st st') {j : ℕ}
    {h : List ℕ × Option ℕ × RowBody} (H : HintRowAt st j h) : HintRowAt st' j h := by
  obtain ⟨hv, hr, hl⟩ := H
  obtain ⟨fresh, -, ho, hf, hfs, -⟩ := step_hintOut hstep j
  have hfresh : fresh = [] := hf (by rw [hv]; simp)
  have ho' : ((impl f).node st' j).fast.hintOut = ((impl f).node st j).fast.hintOut := by
    rw [ho, hfresh, List.append_nil]
  refine ⟨step_vote_mono hstep hv, ?_, ?_⟩
  · rw [ho']
    exact (step_grp_mono hstep j (fun b _ => by rw [hv]; simp)).1 _ hr
  · cases hc : h.2.1 with
    | some c =>
      rw [hc] at hl
      rw [ho']
      exact hl
    | none =>
      rw [hc] at hl
      exact (hfs hl).2.1

/-- Only configured senders may send a hint outside their local validation set.
A full row checks those entries before using them. Received hints from honest senders
form prefixes of their streams, with a final chunk freezing `hintOut`. A row referring
to that stream extends it with the late values or prefixes. -/
structure HintInv (st : (impl f).State) : Prop where
  valid : ∀ n, hint48Sender n ≠ true → ((impl f).node st n).fast.hintOut ⊆ ((impl f).node st n).validVotes
  hintRecv : ∀ n, ∀ e ∈ ((impl f).node st n).fast.hintMsgs, nodeIsByz e.1 = false →
    e.2 <+: ((impl f).node st e.1).fast.hintOut
  hintFinalRecv : ∀ n, ∀ e ∈ ((impl f).node st n).fast.hintFinalMsgs, nodeIsByz e.1 = false →
    ((impl f).node st e.1).fast.hintFinalSent = true ∧ e.2 = ((impl f).node st e.1).fast.hintOut
  rowSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ h,
    decodeHintRow participants.length msg.1 msg.2 = some h → HintRowAt st msg.1 h
  rowRecv : ∀ n, ∀ e ∈ ((impl f).node st n).fast.hintRowMsgs, nodeIsByz e.1 = false →
    HintRowAt st e.1 e.2
  rowLen : ∀ n, ∀ e ∈ ((impl f).node st n).fast.hintRowMsgs, e.2.1.length ≤ participants.length

theorem das_hintInv {st : (impl f).State} (hval : (impl f).sem.ValidState st) : HintInv st := by
  induction hval with
  | init =>
    refine ⟨fun n => ?_, fun n e h => ?_, fun n e h => ?_, fun msg hm => ?_,
      fun n e h => ?_, fun n e h => ?_⟩
    case refine_1 => simp [node_init, Node.init]
    all_goals first
      | simp [MvaImplWithRbcTro.sem, MvaImplWithRbcTro.init, MvaImplWithRBC.init,
          MvaImpl.init] at hm
      | simp [node_init, Node.init] at h
  | @step st st' hv0 hstep ih =>
    refine ⟨fun n => ?_, fun n e h hh => ?_, fun n e h hh => ?_,
      fun msg hm hh h hc => ?_, fun n e h hh => ?_, fun n e h => ?_⟩
    -- 1. valid
    · obtain ⟨fresh, hs, ho, -⟩ := step_hintOut hstep n
      rw [ho]
      intro hn x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact das_valid_vote_mono (.single hstep) n (ih.valid n hn hx)
      · exact hs hn hx
    -- 2. hintRecv
    · exact (das_hintPre (.step hv0 hstep)).hintRecv n e h hh
    -- 3. hintFinalRecv
    · exact (das_hintPre (.step hv0 hstep)).hintFinalRecv n e h hh
    -- 4. rowSent
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, hv, he⟩ | he |
          ⟨o, ho, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ |
          ⟨S, v, L, -, -, -, he⟩ | ⟨o, -, -, he⟩ | ⟨b, -, he⟩ |
          ⟨S, ib, ⟨hrow, hfin⟩, hmk, hvH, he⟩ | ⟨ip, fresh, -, he⟩ | ⟨vK, kK, hvK, hkK, heK⟩ | hpn
      rotate_right
      · rw [hpn.decodeHintRow] at hc; cases hc
      rotate_right
      · rw [heK, decodeHintRow_encodeHintVote] at hc; cases hc
      · exact step_hintRowAt hstep (ih.rowSent msg hm hh h hc)
      · rw [hh] at hb; cases hb
      · rw [he, encodeActivated, decodeHintRow_253_ne' (by decide)] at hc; cases hc
      · rw [he, (encodeInput_disjoint _ _ participants.length).2.2.2.2.2.2.1] at hc; cases hc
      · rw [he] at hc; simp [encodePing, decodeHintRow] at hc
      · rw [he, decodeHintRow_encodeVote] at hc; cases hc
      · rw [he, decodeHintRow_encodeVoteOwnFor] at hc; cases hc
      · rw [he, encodeCand, decodeHintRow_253_ne' (by decide)] at hc; cases hc
      · rw [he] at hc
        cases o with
        | none => simp [encodeMark, decodeHintRow] at hc
        | some v => rw [encodeMark, decodeHintRow_253_ne' (by decide)] at hc; cases hc
      · rw [he, encodeCast, decodeHintRow_encodeRow] at hc; cases hc
      · rw [he, decodeHintRow_encodeCastOwn] at hc; cases hc
      · rw [he] at hc
        cases o with
        | none => simp [encodeState, decodeHintRow] at hc
        | some b => rw [encodeState, decodeHintRow_encodeBallot] at hc; cases hc
      · rcases he with he | ⟨-, he⟩
        · rw [he, decodeHintRow_encodeAck] at hc; cases hc
        · rw [he, decodeHintRow_encodeRowAckFor] at hc; cases hc
      · obtain ⟨oc, hnone, hoc, hdec⟩ := decodeHintRow_encodeHintRow _ _ _ _ _ _ hmk
        rw [he, hdec] at hc
        split_ifs at hc with hlen
        cases hc
        rcases hoc with rfl | rfl
        · exact ⟨hvH, hrow, rfl⟩
        · exact ⟨hvH, hrow, hfin (hnone rfl)⟩
      · rw [he, decodeHintRow_encodeHint] at hc; cases hc
    -- 6. rowRecv
    · have hold : e ∈ ((impl f).node st n).fast.hintRowMsgs → HintRowAt st' e.1 e.2 := fun h' =>
        step_hintRowAt hstep (ih.rowRecv n e h' hh)
      rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · rw [e1, (Node.fastSend_hint _ _).2.2.2.2.2.2.2.1] at h; exact hold h
      · rw [e1] at h
        rcases (Node.handleMsg_hints msg _).2.2.2.2.2.1 e h with h | ⟨hh', hd, rfl⟩
        · exact hold h
        · exact step_hintRowAt hstep (ih.rowSent msg hm hh hh' hd)
    -- 7. rowLen
    · rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact ih.rowLen n e h
      · rw [e1, (Node.fastSend_hint _ _).2.2.2.2.2.2.2.1] at h; exact ih.rowLen n e h
      · rw [e1] at h
        rcases (Node.handleMsg_hints msg _).2.2.2.2.2.1 e h with h | ⟨hh', hd, rfl⟩
        · exact ih.rowLen n e h
        · exact decodeHintRow_length hd

/-- A row recorded from the early candidate values of an honest node is its row. -/
theorem HintInv.row_of {st : (impl f).State} (H : HintInv st) {n src : ℕ} {e : ℕ × Row}
    (he : Fast.HintRowOf src ((impl f).node st n).fast e) (hh : nodeIsByz e.1 = false) :
    ((impl f).node st e.1).fast.grp.row = some e.2 ∧
      ((impl f).node st e.1).fast.vote = some none := by
  obtain ⟨m, hm, hm1, ⟨c, h, hc, hhm, hh1, hlen, rfl⟩ | ⟨h, hc, hhm, hh1, rfl⟩⟩ := he
  · have hh' : nodeIsByz src = false := hh
    obtain ⟨hv, hr, hl⟩ := H.rowRecv n m hm (by rw [hm1]; exact hh')
    rw [hc] at hl
    have hp := H.hintRecv n h hhm (by rw [hh1]; exact hh')
    rw [hm1] at hv hr hl
    rw [hh1] at hp
    have heq : h.2 = ((impl f).node st src).fast.hintOut := hp.eq_of_length (hlen.trans hl)
    refine ⟨?_, hv⟩
    change ((impl f).node st src).fast.grp.row = some (m.2.1, resolveHintBody h.2 m.2.2.2)
    rw [hr, heq]
  · have hh' : nodeIsByz src = false := hh
    obtain ⟨hv, hr, -⟩ := H.rowRecv n m hm (by rw [hm1]; exact hh')
    obtain ⟨-, heq⟩ := H.hintFinalRecv n h hhm (by rw [hh1]; exact hh')
    rw [hm1] at hv hr
    rw [hh1] at heq
    refine ⟨?_, hv⟩
    change ((impl f).node st src).fast.grp.row = some (m.2.1, resolveHintBody h.2 m.2.2.2)
    rw [hr, heq]

theorem das_groupInv {st : (impl f).State} (hval : (impl f).sem.ValidState st) : GroupInv st := by
  induction hval with
  | init =>
    refine ⟨fun msg hm => ?_, fun msg hm => ?_, fun n e h => ?_, fun n e h => ?_,
      fun msg hm => ?_, fun msg hm => ?_, fun n e h => ?_, fun msg hm => ?_, fun n e h => ?_,
      fun msg hm => ?_, fun n j h => ?_, fun msg hm => ?_, fun n j h => ?_,
      fun n h => ?_, fun n v h => ?_, fun n e h => ?_, fun n e h => ?_, fun n v h => ?_⟩
    all_goals first
      | simp [MvaImplWithRbcTro.sem, MvaImplWithRbcTro.init, MvaImplWithRBC.init,
          MvaImpl.init] at hm
      | simp [node_init, Node.init] at h
  | @step st st' hv0 hstep ih =>
    have F := das_fastInv hv0
    have H := das_hintInv hv0
    have H' := das_hintInv (.step hv0 hstep)
    have M := fun n => step_grp_mono hstep n fun b hb => by rw [(ih.row n b hb).1]; simp
    have hvm := fun n => das_valid_vote_mono (.single hstep) n
    have hlen : ∀ {q : ByteString} {b c : Ballot}, b.1.length ≤ participants.length →
        q = encodeBallot b → decodeBallot participants.length q = some c → b = c :=
      fun {q b c} h1 h2 h3 => by
        rw [h2, decodeBallot_encodeBallot h1] at h3
        exact Option.some.inj h3
    have hlenA : ∀ {q : ByteString} {S T : List ℕ}, S.length ≤ participants.length →
        q = encodeAck S → decodeAck participants.length q = some T → S = T :=
      fun {q S T} h1 h2 h3 => by
        rw [h2, decodeAck_encodeAck h1] at h3
        exact Option.some.inj h3
    have hrow : ∀ n b, ((impl f).node st' n).fast.grp.row = some b →
        ((impl f).node st' n).fast.vote = some none ∧ b.1.length ≤ participants.length ∧
          n ∈ participants ∧ b.1 ⊆ participants ∧
          (∀ L, b.2 = .full L → L ⊆ ((impl f).node st' n).validVotes) ∧
          (n ∈ rowFull b.1 → ∃ L, b.2 = .full L) ∧
          (n ∈ rowKeep b.1 → n ∉ rowFull b.1 → ∃ P, b.2 = .pref P) ∧ 1 ≤ f := by
      intro n b h
      have hold : ((impl f).node st n).fast.grp.row = some b →
          ((impl f).node st' n).fast.vote = some none ∧ b.1.length ≤ participants.length ∧
          n ∈ participants ∧ b.1 ⊆ participants ∧
          (∀ L, b.2 = .full L → L ⊆ ((impl f).node st' n).validVotes) ∧
          (n ∈ rowFull b.1 → ∃ L, b.2 = .full L) ∧
          (n ∈ rowKeep b.1 → n ∉ rowFull b.1 → ∃ P, b.2 = .pref P) ∧ 1 ≤ f :=
        fun h => by
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih.row n b h
          exact ⟨step_vote_mono hstep h1, h2, h3, h4, fun L hL => List.Subset.trans (h5 L hL) (hvm n),
            h6, h7, h8⟩
      rcases step_grp hstep n with e1 | ⟨hn, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · rw [e1] at h
        rcases Node.fastSend_row (H.valid n) h with h | ⟨h1, -, hlen, hsub, h3, hrf, hrp, h45⟩
        · exact hold h
        · refine ⟨by rw [e1]; exact h1, hlen, hn, hsub, fun L hL => List.Subset.trans (h3 L hL) (hvm n),
            hrf, hrp, ?_⟩
          rcases h45 with ⟨h4, h5⟩ | hp7
          · exact Fast.pos_of_ready f (F.nodup n) h4 h5
          · have hp : participants.length = 3 * f + 1 := by
              rw [StandardConfig.participants_eq (f := f), List.length_range]
            omega
      · rw [e1, (handleMsg_grp_own _ _).1] at h; exact hold h
    refine ⟨fun msg hm hh c hc => ?_, fun msg hm hh c hc => ?_, fun n e h hh => ?_,
      fun n e h hh => ?_, fun msg hm hh hq => ?_, fun msg hm hh c hc => ?_, fun n e h hh => ?_,
      fun msg hm hh S hS => ?_, fun n e h hh => ?_, fun msg hm hh hq => ?_, fun n j h hh => ?_,
      fun msg hm hh hzs hnil => ?_, fun n j h hh => ?_,
      fun n h => ?_, hrow, fun n e h => ?_, fun n e h => ?_, fun n b h => ?_⟩
    -- 1. rowSent
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, hb, -, he⟩ |
          ⟨S, v, L, -, hb, -, he⟩ | ⟨o, -, -, he⟩ | ⟨b, -, he⟩ |
          ⟨S'', late, -, -, hvH, he⟩ | ⟨pre, fresh, -, he⟩ | ⟨vK, kK, hvK, hkK, heK⟩ | hpn
      rotate_right
      · rw [hpn.decodeRow] at hc; cases hc
      rotate_right
      · rw [heK, decodeRow_encodeHintVote] at hc; cases hc
      · exact (M _).1 _ (ih.rowSent msg hm hh c hc)
      · rw [hh] at hb; cases hb
      · rw [he] at hc; simp [encodeActivated, decodeRow] at hc
      · rw [he, (encodeInput_disjoint _ _ participants.length).2.1] at hc; cases hc
      · rw [he] at hc; simp [encodePing, decodeRow] at hc
      · rw [he, decodeRow_encodeVote] at hc; cases hc
      · rw [he, decodeRow_encodeVoteOwnFor] at hc; cases hc
      · rw [he] at hc; simp [encodeCand, decodeRow] at hc
      · rw [he] at hc; cases o <;> simp [encodeMark, decodeRow] at hc
      · rw [he, encodeCast, decodeRow_encodeRow (hrow _ _ hb).2.1] at hc
        cases hc; exact hb
      · rcases encodeCastOwn_decode (v := v) (L := L) (hrow _ _ hb).2.1 with ⟨-, hnone⟩ | ⟨-, hsome⟩
        · rw [he, hnone] at hc; cases hc
        · rw [he, hsome] at hc; cases hc; exact hb
      · rw [he] at hc
        cases o with
        | none => simp [encodeState, decodeRow] at hc
        | some b => rw [encodeState, decodeRow_encodeBallot] at hc; cases hc
      · rcases he with he | ⟨-, he⟩
        · rw [he, decodeRow_encodeAck] at hc; cases hc
        · rw [he, decodeRow_encodeRowAckFor] at hc; cases hc
      · rw [he, decodeRow_encodeHintRow] at hc; cases hc
      · rw [he, decodeRow_encodeHint] at hc; cases hc
    -- 2. ownRowSent
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ |
          ⟨S, v, L, hpv, hb, -, he⟩ | ⟨o, -, -, he⟩ | ⟨b, -, he⟩ |
          ⟨S'', late, -, -, hvH, he⟩ | ⟨pre, fresh, -, he⟩ | ⟨vK, kK, hvK, hkK, heK⟩ | hpn
      rotate_right
      · rw [hpn.decodeOwnRow] at hc; cases hc
      rotate_right
      · rw [heK, decodeOwnRow_encodeHintVote] at hc; cases hc
      · obtain ⟨v, h1, h2⟩ := ih.ownRowSent msg hm hh c hc
        exact ⟨v, das_ownReference_mono (.single hstep) _ h1, (M _).1 _ h2⟩
      · rw [hh] at hb; cases hb
      · rw [he] at hc; simp [encodeActivated, decodeOwnRow] at hc
      · rw [he, (encodeInput_disjoint _ _ participants.length).2.2.1] at hc; cases hc
      · rw [he] at hc; simp [encodePing, decodeOwnRow] at hc
      · rw [he, decodeOwnRow_encodeVote] at hc; cases hc
      · rw [he, decodeOwnRow_encodeVoteOwnFor] at hc; cases hc
      · rw [he] at hc; simp [encodeCand, decodeOwnRow] at hc
      · rw [he] at hc; cases o <;> simp [encodeMark, decodeOwnRow] at hc
      · rw [he, encodeCast, decodeOwnRow_encodeRow] at hc; cases hc
      · rcases encodeCastOwn_decode (v := v) (L := L) (hrow _ _ hb).2.1 with ⟨hsome, -⟩ | ⟨hnone, -⟩
        · rw [he, hsome] at hc; cases hc
          exact ⟨v, das_ownReference_mono (.single hstep) _ hpv, hb⟩
        · rw [he, hnone] at hc; cases hc
      · rw [he] at hc
        cases o with
        | none => simp [encodeState, decodeOwnRow] at hc
        | some b => rw [encodeState, decodeOwnRow_encodeBallot] at hc; cases hc
      · rcases he with he | ⟨-, he⟩
        · rw [he, decodeOwnRow_encodeAck] at hc; cases hc
        · rw [he, decodeOwnRow_encodeRowAckFor] at hc; cases hc
      · rw [he, decodeOwnRow_encodeHintRow] at hc; cases hc
      · rw [he, decodeOwnRow_encodeHint] at hc; cases hc
    -- 3. rowRecv
    · have hold : e ∈ ((impl f).node st n).fast.grp.rowMsgs →
          ((impl f).node st' e.1).fast.grp.row = some e.2 := fun h =>
        (M _).1 _ (ih.rowRecv n e h hh)
      rcases step_grp hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · rw [e1, (Node.fastSend_fast _ _).2.2.2.2] at h; exact hold h
      · rw [e1] at h
        rcases Node.handleMsg_grp msg ((impl f).node st n) with e2 | ⟨b, hd, e2⟩ |
            ⟨v, b, hdv, hown, e2⟩ | ⟨b, hd, e2⟩ | ⟨-, e2⟩ | ⟨b, -, e2⟩ | ⟨S, -, e2⟩ | ⟨hk, hr⟩ | ⟨-, e2⟩ | ⟨hzs, hnil, -, e2⟩ <;>
          first | rw [e2] at h | skip
        · exact hold h
        · rcases ((Group.recv_fields _ _).1 _).2.2.2.2.2.2.2.1 _ h with h | rfl
          · exact hold h
          · exact (M _).1 _ (ih.rowSent msg hm hh b hd)
        · rcases ((Group.recv_fields _ _).1 _).2.2.2.2.2.2.2.1 _ h with h | rfl
          · exact hold h
          · have hwp := F.sent msg hm hh v hdv
            obtain ⟨v', hv'p, hv'r⟩ := ih.ownRowRecv n _ hown hh
            cases Node.ownReference_agrees hv'p hwp
            exact (M _).1 _ hv'r
        · rcases (Fast.recvOwnRow_grp_fields _ _ _).2.2.2.2.2.2.2.2.2.1 _ h with h | ⟨v, hvin, rfl⟩
          · exact hold h
          · have hvp := F.recv n _ hvin hh
            obtain ⟨v', hv'p, hv'r⟩ := ih.ownRowSent msg hm hh b hd
            cases Node.ownReference_agrees hv'p hvp
            exact (M _).1 _ hv'r
        · rw [((Group.recv_fields _ _).2.1 _).2.2.2.2.1] at h; exact hold h
        · rw [((Group.recv_fields _ _).2.1 _).2.2.2.2.1] at h; exact hold h
        · rw [((Group.recv_fields _ _).2.2 _).2.2.2.2.1] at h; exact hold h
        · rcases hr e h with h | hof
          · exact hold h
          · rw [← e1] at hof
            exact (H'.row_of hof hh).1
        · rw [(Group.recvRowAck_fields _ _).2.2.2.2.1] at h; exact hold h
        · rcases ((Group.recv_fields _ _).1 _).2.2.2.2.2.2.2.1 _ h with h | rfl
          · exact hold h
          · exact (M _).1 _ (ih.ekrStubSent msg hm hh hzs hnil)
    -- 4. ownRowRecv
    · have hold : e ∈ ((impl f).node st n).fast.grp.ownRowMsgs →
          ∃ v, ((impl f).node st' e.1).ownReference = some v ∧
            ((impl f).node st' e.1).fast.grp.row = some (e.2.1, .full (v :: e.2.2)) := fun h => by
        obtain ⟨v, h1, h2⟩ := ih.ownRowRecv n e h hh
        exact ⟨v, das_ownReference_mono (.single hstep) _ h1, (M _).1 _ h2⟩
      rcases step_grp hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · rw [e1, (Node.fastSend_fast _ _).2.2.2.2] at h; exact hold h
      · rw [e1] at h
        rcases Node.handleMsg_grp msg ((impl f).node st n) with e2 | ⟨b, -, e2⟩ |
            ⟨v, b, -, -, e2⟩ | ⟨b, hd, e2⟩ | ⟨-, e2⟩ | ⟨b, -, e2⟩ | ⟨S, -, e2⟩ | ⟨hk, hr⟩ | ⟨-, e2⟩ | ⟨-, -, -, e2⟩ <;>
          first | rw [e2] at h | skip
        · exact hold h
        · rw [((Group.recv_fields _ _).1 _).2.2.2.1] at h; exact hold h
        · rw [((Group.recv_fields _ _).1 _).2.2.2.1] at h; exact hold h
        · rcases (Fast.recvOwnRow_grp_fields _ _ _).2.2.2.2.2.2.2.2.1 _ h with h | rfl
          · exact hold h
          · obtain ⟨v, h1, h2⟩ := ih.ownRowSent msg hm hh b hd
            exact ⟨v, das_ownReference_mono (.single hstep) _ h1, (M _).1 _ h2⟩
        · rw [((Group.recv_fields _ _).2.1 _).2.2.2.1] at h; exact hold h
        · rw [((Group.recv_fields _ _).2.1 _).2.2.2.1] at h; exact hold h
        · rw [((Group.recv_fields _ _).2.2 _).2.2.2.1] at h; exact hold h
        · rw [hk.ownRowMsgs] at h; exact hold h
        · rw [(Group.recvRowAck_fields _ _).2.2.2.1] at h; exact hold h
        · rw [((Group.recv_fields _ _).1 _).2.2.2.1] at h; exact hold h
    -- 5. noneSent
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ |
          ⟨S, v, L, -, -, -, he⟩ | ⟨o, ho, -, he⟩ | ⟨b, -, he⟩ |
          ⟨S'', late, -, -, hvH, he⟩ | ⟨pre, fresh, -, he⟩ | ⟨vK, kK, hvK, hkK, heK⟩ | hpn
      rotate_right
      · exact absurd hq (hpn.ne_253 (by decide))
      rotate_right
      · rw [hq] at heK; exact absurd heK.symm (encodeHintVote_ne_253 (by decide))
      · exact (M _).2.1 _ (ih.noneSent msg hm hh hq)
      · rw [hh] at hb; cases hb
      · rw [hq] at he; simp [encodeActivated] at he
      · rw [hq] at he; exact absurd he.symm (encodeInput_ne_253_ne (by decide))
      · rw [hq] at he; simp [encodePing] at he
      · rw [hq] at he; exact absurd he.symm (encodeVote_ne_253 (by decide) (by decide))
      · rw [hq] at he; exact absurd he.symm encodeVoteOwnFor_ne_253
      · rw [hq] at he; simp [encodeCand] at he
      · rw [hq] at he; cases o <;> simp [encodeMark] at he
      · rw [hq] at he; exact absurd he.symm (encodeRow_ne_253 (by decide) (by decide) (by decide) (by decide) (by decide))
      · rw [hq] at he; exact absurd he.symm (encodeCastOwn_ne_253 (by decide) (by decide) (by decide))
      · rw [hq] at he
        cases o with
        | none => exact ho
        | some v => exact absurd he.symm (encodeBallot_ne_253 (by decide) (by decide))
      · rcases he with he | ⟨-, he⟩
        · rw [hq] at he; exact absurd he.symm (encodeAck_ne_253 (by decide) (by decide))
        · rw [hq] at he; exact absurd he.symm encodeRowAckFor_ne_253
      · rw [hq] at he; exact absurd he.symm (encodeHintRow_ne_253 (by decide))
      · rw [hq] at he; exact absurd he.symm encodeHint_ne_253
    -- 6. stateSent
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ |
          ⟨S, v, L, -, -, -, he⟩ | ⟨o, ho, hos, he⟩ | ⟨b, -, he⟩ |
          ⟨S'', late, -, -, hvH, he⟩ | ⟨pre, fresh, -, he⟩ | ⟨vK, kK, hvK, hkK, heK⟩ | hpn
      rotate_right
      · rw [hpn.decodeBallot] at hc; cases hc
      rotate_right
      · rw [heK, decodeBallot_encodeHintVote] at hc; cases hc
      · obtain ⟨b, h1, h1s, h2⟩ := ih.stateSent msg hm hh c hc
        exact ⟨b, (M _).2.1 _ h1, (M _).2.2.2.2.1 h1s, h2⟩
      · rw [hh] at hb; cases hb
      · rw [he] at hc; simp [encodeActivated, decodeBallot] at hc
      · rw [he, (encodeInput_disjoint _ _ participants.length).2.2.2.1] at hc; cases hc
      · rw [he] at hc; simp [encodePing, decodeBallot] at hc
      · rw [he, decodeBallot_encodeVote] at hc; cases hc
      · rw [he, decodeBallot_encodeVoteOwnFor] at hc; cases hc
      · rw [he] at hc; simp [encodeCand, decodeBallot] at hc
      · rw [he] at hc; cases o <;> simp [encodeMark, decodeBallot] at hc
      · rw [he, encodeCast, decodeBallot_encodeRow] at hc; cases hc
      · rw [he, decodeBallot_encodeCastOwn] at hc; cases hc
      · rw [he] at hc
        cases o with
        | none => simp [encodeState, decodeBallot] at hc
        | some b => exact ⟨b, ho, hos, he⟩
      · rcases he with he | ⟨-, he⟩
        · rw [he, decodeBallot_encodeAck] at hc; cases hc
        · rw [he, decodeBallot_encodeRowAckFor] at hc; cases hc
      · rw [he, decodeBallot_encodeHintRow] at hc; cases hc
      · rw [he, decodeBallot_encodeHint] at hc; cases hc
    -- 7. stateRecv
    · have hold : e ∈ ((impl f).node st n).fast.grp.stateMsgs →
          ((impl f).node st' e.1).fast.grp.state = some e.2 := fun h =>
        (M _).2.1 _ (ih.stateRecv n e h hh)
      rcases step_grp hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · rw [e1, (Node.fastSend_fast _ _).2.2.2.2] at h; exact hold h
      · rw [e1] at h
        rcases Node.handleMsg_grp msg ((impl f).node st n) with e2 | ⟨b, -, e2⟩ |
            ⟨v, b, -, -, e2⟩ | ⟨b, -, e2⟩ | ⟨hq, e2⟩ | ⟨b, hd, e2⟩ | ⟨S, -, e2⟩ | ⟨hk, hr⟩ | ⟨-, e2⟩ | ⟨-, -, -, e2⟩ <;>
          first | rw [e2] at h | skip
        · exact hold h
        · rw [((Group.recv_fields _ _).1 _).2.2.2.2.1] at h; exact hold h
        · rw [((Group.recv_fields _ _).1 _).2.2.2.2.1] at h; exact hold h
        · rw [(Fast.recvOwnRow_grp_fields _ _ _).2.2.2.2.2.1] at h; exact hold h
        · rcases ((Group.recv_fields _ _).2.1 _).2.2.2.2.2.2.2.2 _ h with h | rfl
          · exact hold h
          · exact (M _).2.1 _ (ih.noneSent msg hm hh hq)
        · rcases ((Group.recv_fields _ _).2.1 _).2.2.2.2.2.2.2.2 _ h with h | rfl
          · exact hold h
          · obtain ⟨c, h1, -, h2⟩ := ih.stateSent msg hm hh b hd
            rw [← hlen (ih.commit _ _ h1).2.1 h2 hd]
            exact (M _).2.1 _ h1
        · rw [((Group.recv_fields _ _).2.2 _).2.2.2.2.2.1] at h; exact hold h
        · rw [hk.stateMsgs] at h; exact hold h
        · rw [(Group.recvRowAck_fields _ _).2.2.2.2.2.1] at h; exact hold h
        · rw [((Group.recv_fields _ _).1 _).2.2.2.2.1] at h; exact hold h
    -- 8. ackSent
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ |
          ⟨S', v, L, -, -, -, he⟩ | ⟨o, -, -, he⟩ | ⟨b, hb, he⟩ |
          ⟨S'', late, -, -, hvH, he⟩ | ⟨pre, fresh, -, he⟩ | ⟨vK, kK, hvK, hkK, heK⟩ | hpn
      rotate_right
      · rw [hpn.decodeAck] at hS; cases hS
      rotate_right
      · rw [heK, decodeAck_encodeHintVote] at hS; cases hS
      · obtain ⟨b, h1, h2⟩ := ih.ackSent msg hm hh S hS
        exact ⟨b, (M _).2.1 _ h1, h2⟩
      · rw [hh] at hb; cases hb
      · rw [he] at hS; simp [encodeActivated, decodeAck] at hS
      · rw [he, (encodeInput_disjoint _ _ participants.length).2.2.2.2.1] at hS; cases hS
      · rw [he] at hS; simp [encodePing, decodeAck] at hS
      · rw [he, decodeAck_encodeVote] at hS; cases hS
      · rw [he, decodeAck_encodeVoteOwnFor] at hS; cases hS
      · rw [he] at hS; simp [encodeCand, decodeAck] at hS
      · rw [he] at hS; cases o <;> simp [encodeMark, decodeAck] at hS
      · rw [he, encodeCast, decodeAck_encodeRow] at hS; cases hS
      · rw [he, decodeAck_encodeCastOwn] at hS; cases hS
      · rw [he] at hS
        cases o with
        | none => simp [encodeState, decodeAck] at hS
        | some b => rw [encodeState, decodeAck_encodeBallot] at hS; cases hS
      · rcases he with he | ⟨-, he⟩
        · exact ⟨b, hb, he⟩
        · rw [he, decodeAck_encodeRowAckFor] at hS; cases hS
      · rw [he, decodeAck_encodeHintRow] at hS; cases hS
      · rw [he, decodeAck_encodeHint] at hS; cases hS
    -- 9. ackRecv
    · have hold : e ∈ ((impl f).node st n).fast.grp.ackMsgs →
          ∃ b, ((impl f).node st' e.1).fast.grp.state = some (some b) ∧ b.1 = e.2 := fun h => by
        obtain ⟨b, h1, h2⟩ := ih.ackRecv n e h hh
        exact ⟨b, (M _).2.1 _ h1, h2⟩
      rcases step_grp hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · rw [e1, (Node.fastSend_fast _ _).2.2.2.2] at h; exact hold h
      · rw [e1] at h
        rcases Node.handleMsg_grp msg ((impl f).node st n) with e2 | ⟨b, hd, e2⟩ |
            ⟨v, b, -, hown, e2⟩ | ⟨b, hd, e2⟩ | ⟨-, e2⟩ | ⟨b, -, e2⟩ | ⟨S, hd, e2⟩ | ⟨hk, hr⟩ | ⟨hq, e2⟩ | ⟨hzs, hnil, -, e2⟩ <;>
          first | rw [e2] at h | skip
        · exact hold h
        · rcases ((Group.recv_fields _ _).1 _).2.2.2.2.2.2.2.2.2 _ h with h | ⟨hra, rfl⟩
          · exact hold h
          · obtain ⟨c, hc, ⟨r, hr', hrc⟩ | ⟨hv, -⟩⟩ := ih.rowAckRecv n _ hra hh
            · have hrb := ih.rowSent msg hm hh b hd
              rw [hr'] at hrb; cases hrb
              exact ⟨c, (M _).2.1 _ hc, hrc.symm⟩
            · have hrb := ih.rowSent msg hm hh b hd
              have hvn := (ih.row _ _ hrb).1
              rw [hv] at hvn; cases hvn
        · rcases ((Group.recv_fields _ _).1 _).2.2.2.2.2.2.2.2.2 _ h with h | ⟨hra, rfl⟩
          · exact hold h
          · obtain ⟨c, hc, ⟨r, hr', hrc⟩ | ⟨hv, -⟩⟩ := ih.rowAckRecv n _ hra hh
            · obtain ⟨v', -, hrb⟩ := ih.ownRowRecv n _ hown hh
              rw [hr'] at hrb; cases hrb
              exact ⟨c, (M _).2.1 _ hc, hrc.symm⟩
            · obtain ⟨v', -, hrb⟩ := ih.ownRowRecv n _ hown hh
              have hvn := (ih.row _ _ hrb).1
              rw [hv] at hvn; cases hvn
        · rcases (Fast.recvOwnRow_grp_fields _ _ _).2.2.2.2.2.2.2.2.2.2 _ h with h | ⟨hra, v, -, rfl⟩
          · exact hold h
          · obtain ⟨c, hc, ⟨r, hr', hrc⟩ | ⟨hv, -⟩⟩ := ih.rowAckRecv n _ hra hh
            · obtain ⟨v', -, hrb⟩ := ih.ownRowSent msg hm hh b hd
              rw [hr'] at hrb; cases hrb
              exact ⟨c, (M _).2.1 _ hc, hrc.symm⟩
            · obtain ⟨v', -, hrb⟩ := ih.ownRowSent msg hm hh b hd
              have hvn := (ih.row _ _ hrb).1
              rw [hv] at hvn; cases hvn
        · rw [((Group.recv_fields _ _).2.1 _).2.2.2.2.2.1] at h; exact hold h
        · rw [((Group.recv_fields _ _).2.1 _).2.2.2.2.2.1] at h; exact hold h
        · rcases ((Group.recv_fields _ _).2.2 _).2.2.2.2.2.2.2.2 _ h with h | rfl
          · exact hold h
          · obtain ⟨c, h1, h2⟩ := ih.ackSent msg hm hh S hd
            exact ⟨c, (M _).2.1 _ h1, hlenA (ih.commit _ _ h1).2.1 h2 hd⟩
        · rcases hk.ackNew e h with h | ⟨hra, b, hb, heq⟩
          · exact hold h
          · have he2 : e.2 = b.1 := congrArg Prod.snd heq
            rw [he2]
            rcases hr (e.1, b) hb with hb0 | hof
            · obtain ⟨c, hc, ⟨r, hr', hrc⟩ | ⟨hv, -⟩⟩ := ih.rowAckRecv n _ hra hh
              · have hrb := ih.rowRecv n _ hb0 hh
                rw [hr'] at hrb; cases hrb
                exact ⟨c, (M _).2.1 _ hc, hrc.symm⟩
              · have hrb := ih.rowRecv n _ hb0 hh
                have hvn := (ih.row _ _ hrb).1
                rw [hv] at hvn; cases hvn
            · rw [← e1] at hof
              have hrb := (H'.row_of hof hh).1
              obtain ⟨c, hc, ⟨r, hr', hrc⟩ | ⟨hv, -⟩⟩ := ih.rowAckRecv n _ hra hh
              · have hr'' := (M _).1 _ hr'
                rw [hr''] at hrb; cases hrb
                exact ⟨c, (M _).2.1 _ hc, hrc.symm⟩
              · have hv' := step_vote_mono hstep hv
                have hvn := (hrow _ _ hrb).1
                rw [hv'] at hvn; cases hvn
        · rcases (Group.recvRowAck_fields _ _).2.2.2.2.2.2.2.2.2 _ h with h | ⟨b, hb, rfl⟩
          · exact hold h
          · obtain ⟨c, hc, ⟨r, hr', hrc⟩ | ⟨hv, -⟩⟩ := ih.rowAckSent msg hm hh hq
            · have hrb := ih.rowRecv n _ hb hh
              rw [hr'] at hrb; cases hrb
              exact ⟨c, (M _).2.1 _ hc, hrc.symm⟩
            · have hrb := ih.rowRecv n _ hb hh
              have hvn := (ih.row _ _ hrb).1
              rw [hv] at hvn; cases hvn
        · rcases ((Group.recv_fields _ _).1 _).2.2.2.2.2.2.2.2.2 _ h with h | ⟨hra, rfl⟩
          · exact hold h
          · obtain ⟨c, hc, ⟨r, hr', hrc⟩ | ⟨hv, -⟩⟩ := ih.rowAckRecv n _ hra hh
            · have hrb := ih.ekrStubSent msg hm hh hzs hnil
              rw [hr'] at hrb; cases hrb
              exact ⟨c, (M _).2.1 _ hc, hrc.symm⟩
            · have hrb := ih.ekrStubSent msg hm hh hzs hnil
              have hvn := (ih.row _ _ hrb).1
              rw [hv] at hvn; cases hvn
    -- 9b. rowAckSent
    · have hira : msg.2 = [80] ∨ msg.2 = [] := by
        simp only [isRowAck, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, List.isEmpty_iff] at hq
        exact hq.imp id And.right
      rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ |
          ⟨S', v, L, -, -, -, he⟩ | ⟨o, -, -, he⟩ | ⟨b, hb, he⟩ |
          ⟨S'', late, -, -, hvH, he⟩ | ⟨pre, fresh, -, he⟩ | ⟨vK, kK, hvK, hkK, heK⟩ | hpn
      rotate_right
      · rw [hpn.not_isRowAck] at hq; cases hq
      rotate_right
      · rcases hira with h80 | hnil
        · rw [h80] at heK; exact absurd heK.symm (encodeHintVote_ne_80 kK)
        · rw [hnil] at heK; exact absurd heK.symm (encodeHintVote_ne_rowAck kK)
      · obtain ⟨b, h1, h2⟩ := ih.rowAckSent msg hm hh hq
        exact ⟨b, (M _).2.1 _ h1, h2.imp (fun ⟨r, hr, hrb⟩ => ⟨r, (M _).1 _ hr, hrb⟩)
          (step_relay_positive hstep)⟩
      · rw [hh] at hb; cases hb
      · rcases hira with h254 | hnil <;> ((first | rw [h254] at he | rw [hnil] at he); simp [encodeActivated] at he)
      · rcases hira with h254 | hnil
        · rw [h254] at he; exact absurd he.symm (encodeInput_disjoint _ _ participants.length).2.2.2.2.2.2.2.2.2.2.2.1
        · rw [hnil] at he; exact absurd he.symm (encodeInput_disjoint _ _ participants.length).2.2.2.2.2.2.2.2.2.2.1
      · rcases hira with h254 | hnil <;> ((first | rw [h254] at he | rw [hnil] at he); simp [encodePing] at he)
      · cases o with
        | none => rcases hira with h254 | hnil <;> ((first | rw [h254] at he | rw [hnil] at he); simp [encodeVote] at he)
        | some v =>
          have hdec := decodeVoteSome_encodeVote_some v
          rw [← he] at hdec
          rcases hira with h254 | hnil <;> ((first | rw [h254] at hdec | rw [hnil] at hdec); simp [decodeVoteSome] at hdec)
      · rw [he, isRowAck_encodeVoteOwnFor] at hq; cases hq
      · rcases hira with h254 | hnil <;> ((first | rw [h254] at he | rw [hnil] at he); simp [encodeCand] at he)
      · cases o <;> rcases hira with h254 | hnil <;> ((first | rw [h254] at he | rw [hnil] at he); simp [encodeMark] at he)
      · have hdec := decodeRow_encodeRow (n := b.1.length) (b := b) (Nat.le_refl _)
        rw [encodeCast] at he; rw [← he] at hdec
        rcases hira with h254 | hnil <;> ((first | rw [h254] at hdec | rw [hnil] at hdec); simp [decodeRow] at hdec)
      · rcases encodeCastOwn_decode (n := S'.length) (v := v) (L := L) (Nat.le_refl _) with ⟨hdec, -⟩ | ⟨-, hdec⟩
        · rw [← he] at hdec
          rcases hira with h254 | hnil <;> ((first | rw [h254] at hdec | rw [hnil] at hdec); simp [decodeOwnRow] at hdec)
        · rw [← he] at hdec
          rcases hira with h254 | hnil <;> ((first | rw [h254] at hdec | rw [hnil] at hdec); simp [decodeRow] at hdec)
      · cases o with
        | none => rcases hira with h254 | hnil <;> ((first | rw [h254] at he | rw [hnil] at he); simp [encodeState] at he)
        | some b =>
          have hdec := decodeBallot_encodeBallot (n := b.1.length) (b := b) (Nat.le_refl _)
          rw [encodeState] at he; rw [← he] at hdec
          rcases hira with h254 | hnil <;> ((first | rw [h254] at hdec | rw [hnil] at hdec); simp [decodeBallot] at hdec)
      · rcases he with he | ⟨hcond, -⟩
        · have hdec := decodeAck_encodeAck (n := b.1.length) (S := b.1) (Nat.le_refl _)
          rw [← he] at hdec
          rcases hira with h254 | hnil <;> ((first | rw [h254] at hdec | rw [hnil] at hdec); simp [decodeAck] at hdec)
        · exact ⟨b, hb, hcond.imp (fun ⟨r, hr, hrb⟩ => ⟨r, (M _).1 _ hr, hrb⟩)
            (step_relay_positive hstep)⟩
      · rcases hira with h80 | hnil
        · rw [h80] at he; exact absurd he.symm (encodeHintRow_ne_80 _ _ _ _)
        · rw [hnil] at he; exact absurd he.symm (encodeHintRow_ne_rowAck _ _ _ _)
      · rcases hira with h254 | hnil
        · rw [h254] at he; exact absurd he.symm (encodeHint_ne_80 _ _ _)
        · rw [hnil] at he; exact absurd he.symm (encodeHint_ne_nil _ _ _)
    -- 9c. rowAckRecv
    · have hold : j ∈ ((impl f).node st n).fast.grp.rowAckMsgs →
          ∃ b, ((impl f).node st' j).fast.grp.state = some (some b) ∧
            ((∃ r, ((impl f).node st' j).fast.grp.row = some r ∧ r.1 = b.1) ∨
              ((impl f).node st' j).fast.vote = some (some b.2) ∧
              ((impl f).node st' j).fast.RelayReady j b.2) := fun h => by
        obtain ⟨b, h1, h2⟩ := ih.rowAckRecv n j h hh
        exact ⟨b, (M _).2.1 _ h1, h2.imp (fun ⟨r, hr, hrb⟩ => ⟨r, (M _).1 _ hr, hrb⟩)
          (step_relay_positive hstep)⟩
      rcases step_grp hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · rw [e1, (Node.fastSend_fast _ _).2.2.2.2] at h; exact hold h
      · rw [e1] at h
        rcases Node.handleMsg_grp msg ((impl f).node st n) with e2 | ⟨b, -, e2⟩ |
            ⟨v, b, -, -, e2⟩ | ⟨b, -, e2⟩ | ⟨-, e2⟩ | ⟨b, -, e2⟩ | ⟨S, -, e2⟩ | ⟨hk, hr⟩ | ⟨hq, e2⟩ | ⟨-, -, -, e2⟩ <;>
          first | rw [e2] at h | skip
        · exact hold h
        · rw [((Group.recv_fields _ _).1 _).2.2.2.2.2.1] at h; exact hold h
        · rw [((Group.recv_fields _ _).1 _).2.2.2.2.2.1] at h; exact hold h
        · rw [(Fast.recvOwnRow_grp_fields _ _ _).2.2.2.2.2.2.2.1] at h; exact hold h
        · rw [((Group.recv_fields _ _).2.1 _).2.2.2.2.2.2.1] at h; exact hold h
        · rw [((Group.recv_fields _ _).2.1 _).2.2.2.2.2.2.1] at h; exact hold h
        · rw [((Group.recv_fields _ _).2.2 _).2.2.2.2.2.2.1] at h; exact hold h
        · rw [hk.rowAckMsgs] at h; exact hold h
        · rcases (Group.recvRowAck_fields _ _).2.2.2.2.2.2.2.1 _ h with h | rfl
          · exact hold h
          · obtain ⟨b, h1, h2⟩ := ih.rowAckSent msg hm hh hq
            exact ⟨b, (M _).2.1 _ h1, h2.imp (fun ⟨r, hr, hrb⟩ => ⟨r, (M _).1 _ hr, hrb⟩)
              (step_relay_positive hstep)⟩
        · rw [((Group.recv_fields _ _).1 _).2.2.2.2.2.1] at h; exact hold h
    -- 9d. ekrStubSent
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ |
          ⟨S, v, L, -, -, -, he⟩ | ⟨o, -, -, he⟩ | ⟨b, -, he⟩ |
          ⟨S, late, -, -, -, he⟩ | ⟨pre, fresh, -, he⟩ | ⟨vK, kK, -, -, heK⟩ | hpn
      · exact (M _).1 _ (ih.ekrStubSent msg hm hh hzs hnil)
      · rw [hh] at hb; cases hb
      · rw [hnil] at he; simp [encodeActivated] at he
      · rw [hnil] at he; exact absurd he.symm (encodeInput_disjoint _ _ participants.length).2.2.2.2.2.2.2.2.2.2.1
      · rw [hnil] at he; simp [encodePing] at he
      · cases o with
        | none => rw [hnil] at he; simp [encodeVote] at he
        | some w =>
          have hdec := decodeVoteSome_encodeVote_some w
          rw [← he, hnil] at hdec; simp [decodeVoteSome] at hdec
      · rw [hnil] at he
        have hzv := (isZeroVoteOwn_of_isZeroStubRow hzs).1
        simp [encodeVoteOwnFor, hzv, encodeVoteOwn] at he
      · rw [hnil] at he; simp [encodeCand] at he
      · rw [hnil] at he; cases o <;> simp [encodeMark] at he
      · have hdec := decodeRow_encodeRow (n := b.1.length) (b := b) (Nat.le_refl _)
        rw [encodeCast] at he; rw [← he, hnil] at hdec; simp [decodeRow] at hdec
      · rcases encodeCastOwn_decode (n := S.length) (v := v) (L := L) (Nat.le_refl _) with ⟨hdec, -⟩ | ⟨-, hdec⟩
        · rw [← he, hnil] at hdec; simp [decodeOwnRow] at hdec
        · rw [← he, hnil] at hdec; simp [decodeRow] at hdec
      · cases o with
        | none => rw [hnil] at he; simp [encodeState] at he
        | some b =>
          have hdec := decodeBallot_encodeBallot (n := b.1.length) (b := b) (Nat.le_refl _)
          rw [encodeState] at he; rw [← he, hnil] at hdec; simp [decodeBallot] at hdec
      · rcases he with he | ⟨-, he⟩
        · have hdec := decodeAck_encodeAck (n := b.1.length) (S := b.1) (Nat.le_refl _)
          rw [← he, hnil] at hdec; simp [decodeAck] at hdec
        · rw [hnil] at he; simp [encodeRowAckFor, hzs] at he
      · rw [hnil] at he; exact absurd he.symm (encodeHintRow_ne_rowAck _ _ _ _)
      · rw [hnil] at he; exact absurd he.symm (encodeHint_ne_nil _ _ _)
      · rw [hnil] at heK; exact absurd heK.symm (encodeHintVote_ne_rowAck kK)
      · rcases hpn with ⟨h1, -⟩ | ⟨b, hb, -, ⟨-, -, rfl⟩, -⟩ | hsym
        · have h2 := (isZeroVoteOwn_of_isZeroStubRow hzs).2
          rw [h1] at h2; cases h2
        · exact hb
        · obtain ⟨op, tail, he⟩ := hsym.tag
          rw [he] at hnil
          cases hnil
    -- 9e. ekrStubRecv
    · have hold : j ∈ ((impl f).node st n).fast.grp.ekrStubMsgs →
          ∃ S body, isEkrStub j S = true ∧ ((impl f).node st' j).fast.grp.row = some (S, body) := fun h => by
        obtain ⟨S, body, hekr, hr⟩ := ih.ekrStubRecv n j h hh
        exact ⟨S, body, hekr, (M _).1 _ hr⟩
      rcases step_grp hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · rw [e1, (Node.fastSend_fast _ _).2.2.2.2] at h; exact hold h
      · rw [e1] at h
        rcases Node.handleMsg_grp msg ((impl f).node st n) with e2 | ⟨b, -, e2⟩ |
            ⟨v, b, -, -, e2⟩ | ⟨b, -, e2⟩ | ⟨-, e2⟩ | ⟨b, -, e2⟩ | ⟨S, -, e2⟩ | ⟨hk, hr⟩ | ⟨-, e2⟩ | ⟨-, -, -, e2⟩ <;>
          first | rw [e2] at h | skip
        · exact hold h
        · rw [(Group.recv_ekrStubMsgs _ _).1] at h; exact hold h
        · rw [(Group.recv_ekrStubMsgs _ _).1] at h; exact hold h
        · rw [Fast.recvOwnRow_ekrStubMsgs] at h; exact hold h
        · rw [(Group.recv_ekrStubMsgs _ _).2.1] at h; exact hold h
        · rw [(Group.recv_ekrStubMsgs _ _).2.1] at h; exact hold h
        · rw [(Group.recv_ekrStubMsgs _ _).2.2.1] at h; exact hold h
        · rw [hk.ekrStubMsgs] at h; exact hold h
        · rw [(Group.recv_ekrStubMsgs _ _).2.2.2.2] at h; exact hold h
        · rw [(Group.recv_ekrStubMsgs _ _).1] at h; exact hold h
    -- 10. noneStateSent
    · rcases step_grp hstep n with e1 | ⟨-, e1 | ⟨msg, -, e1⟩⟩
      · rw [e1] at h ⊢; exact ih.noneStateSent n h
      · rw [e1, (Node.fastSend_fast _ _).2.2.2.2] at h ⊢
        dsimp only at h ⊢
        unfold Node.fixed Fast.fix at h ⊢
        cases hg : ((impl f).node st n).fast.grp.state with
        | some x =>
          cases x with
          | some b =>
            simp only [hg] at h ⊢
            split_ifs at h <;> simp [hg] at h
          | none =>
            simp only [hg] at h ⊢
            exact ih.noneStateSent n hg
        | none =>
          simp only [hg] at h ⊢
          cases hc : ((impl f).node st n).fast.commit n with
          | some b =>
            simp only [hc] at h ⊢
            split_ifs at h <;> simp [hg] at h
          | none =>
            simp only [hc] at h ⊢
            split_ifs at h ⊢
            · rfl
            · simp [hg] at h
      · rw [e1, (handleMsg_grp_own _ _).2.1] at h
        rw [e1, (handleMsg_grp_own _ _).2.2]
        exact ih.noneStateSent n h
    -- 12. rowLen
    · rcases step_grp hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact ih.rowLen n e h
      · rw [e1, (Node.fastSend_fast _ _).2.2.2.2] at h; exact ih.rowLen n e h
      · rw [e1] at h
        rcases Node.handleMsg_grp msg ((impl f).node st n) with e2 | ⟨b, hd, e2⟩ |
            ⟨v, b, -, hown, e2⟩ | ⟨b, hd, e2⟩ | ⟨-, e2⟩ | ⟨b, -, e2⟩ | ⟨S, -, e2⟩ | ⟨hk, hr⟩ | ⟨-, e2⟩ | ⟨-, -, h5, e2⟩ <;>
          first | rw [e2] at h | skip
        · exact ih.rowLen n e h
        · rcases ((Group.recv_fields _ _).1 _).2.2.2.2.2.2.2.1 _ h with h | rfl
          · exact ih.rowLen n e h
          · exact decodeRow_length hd
        · rcases ((Group.recv_fields _ _).1 _).2.2.2.2.2.2.2.1 _ h with h | rfl
          · exact ih.rowLen n e h
          · exact ih.ownRowLen n (msg.1, b) hown
        · rcases (Fast.recvOwnRow_grp_fields _ _ _).2.2.2.2.2.2.2.2.2.1 _ h with h | ⟨v, -, rfl⟩
          · exact ih.rowLen n e h
          · simpa using decodeOwnRow_length hd
        · rw [((Group.recv_fields _ _).2.1 _).2.2.2.2.1] at h; exact ih.rowLen n e h
        · rw [((Group.recv_fields _ _).2.1 _).2.2.2.2.1] at h; exact ih.rowLen n e h
        · rw [((Group.recv_fields _ _).2.2 _).2.2.2.2.1] at h; exact ih.rowLen n e h
        · rcases hr e h with h | ⟨m, hm', -, ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩⟩
          · exact ih.rowLen n e h
          · rw [← e1] at hm'
            exact H'.rowLen n m hm'
          · rw [← e1] at hm'
            exact H'.rowLen n m hm'
        · rw [(Group.recvRowAck_fields _ _).2.2.2.2.1] at h; exact ih.rowLen n e h
        · rcases ((Group.recv_fields _ _).1 _).2.2.2.2.2.2.2.1 _ h with h | rfl
          · exact ih.rowLen n e h
          · change (zeroRow msg.1).1.length ≤ participants.length
            unfold zeroRow
            split <;> exact h5
    -- 13. ownRowLen
    · rcases step_grp hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact ih.ownRowLen n e h
      · rw [e1, (Node.fastSend_fast _ _).2.2.2.2] at h; exact ih.ownRowLen n e h
      · rw [e1] at h
        rcases Node.handleMsg_grp msg ((impl f).node st n) with e2 | ⟨b, -, e2⟩ |
            ⟨v, b, -, -, e2⟩ | ⟨b, hd, e2⟩ | ⟨-, e2⟩ | ⟨b, -, e2⟩ | ⟨S, -, e2⟩ | ⟨hk, hr⟩ | ⟨-, e2⟩ | ⟨-, -, -, e2⟩ <;>
          first | rw [e2] at h | skip
        · exact ih.ownRowLen n e h
        · rw [((Group.recv_fields _ _).1 _).2.2.2.1] at h; exact ih.ownRowLen n e h
        · rw [((Group.recv_fields _ _).1 _).2.2.2.1] at h; exact ih.ownRowLen n e h
        · rcases (Fast.recvOwnRow_grp_fields _ _ _).2.2.2.2.2.2.2.2.1 _ h with h | rfl
          · exact ih.ownRowLen n e h
          · exact decodeOwnRow_length hd
        · rw [((Group.recv_fields _ _).2.1 _).2.2.2.1] at h; exact ih.ownRowLen n e h
        · rw [((Group.recv_fields _ _).2.1 _).2.2.2.1] at h; exact ih.ownRowLen n e h
        · rw [((Group.recv_fields _ _).2.2 _).2.2.2.1] at h; exact ih.ownRowLen n e h
        · rw [hk.ownRowMsgs] at h; exact ih.ownRowLen n e h
        · rw [(Group.recvRowAck_fields _ _).2.2.2.1] at h; exact ih.ownRowLen n e h
        · rw [((Group.recv_fields _ _).1 _).2.2.2.1] at h; exact ih.ownRowLen n e h
    -- 14. commit
    · have hcert : Certified st n b → Certified st' n b := fun h =>
        h.mono (fun _ _ => step_vote_mono hstep) (fun j => (M j).1) fun j r hr => (hrow j r hr).1
      have hselfMono : (nodeIsByz n = false → ((impl f).node st n).fast.vote = some (some b.2) ∨
          ∃ r, ((impl f).node st n).fast.grp.row = some r) →
          (nodeIsByz n = false → ((impl f).node st' n).fast.vote = some (some b.2) ∨
          ∃ r, ((impl f).node st' n).fast.grp.row = some r) := fun h hh =>
        (h hh).imp (step_vote_mono hstep) fun ⟨r, hr⟩ => ⟨r, (M n).1 _ hr⟩
      have hold : ((impl f).node st n).fast.grp.state = some (some b) → n ∈ participants ∧
          b.1.length ≤ participants.length ∧ IsQuorum b.1 ∧
          (participants.length ≠ 7 → nodeIsByz n = false →
            ((impl f).node st' n).fast.vote = some (some b.2) ∨
            ∃ r, ((impl f).node st' n).fast.grp.row = some r) ∧
          Received st' n b := fun h => by
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih.commit n b h
        refine ⟨h1, h2, h3, fun hn => hselfMono (h4 hn), ?_⟩
        rcases h5 with ⟨h7, hsub, hs⟩ | ⟨hn, hc⟩
        · exact .inl ⟨h7, hsub, received_strict_step hstep n (M n).1 (M n).2.2.2.2.2.1 (M n).2.2.1 hs⟩
        · exact .inr ⟨hn, hcert hc⟩
      rcases step_grp hstep n with e1 | ⟨hn, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · rw [e1, (Node.fastSend_fast _ _).2.2.2.2] at h
        rcases Fast.fix_commit h with h | h
        · exact hold h
        · by_cases h7 : participants.length = 7
          · rw [Fast.commit, if_pos h7] at h
            obtain ⟨hq, hsub, hlen, hs⟩ := Fast.strictCommit_spec h
            exact ⟨hn, hlen, hq, fun hne => (hne h7).elim,
              .inl ⟨h7, hsub, received_strict_step hstep n (M n).1 (M n).2.2.2.2.2.1 (M n).2.2.1 hs⟩⟩
          have legacy : Certified st n b → Received st' n b :=
            fun hc => .inr ⟨h7, hcert hc⟩
          obtain ⟨h1, hspec⟩ := Fast.commit_spec h7 h
          rcases hspec with hcross | ⟨h2, hlen, hvall⟩ | ⟨hsrc, h4⟩
          · obtain ⟨hlen, hnv, hweak, hreport⟩ := hcross
            have self : nodeIsByz n = false →
                ((impl f).node st n).fast.vote = some (some b.2) :=
              fun hh => F.voteRecv n _ hnv hh
            refine ⟨hn, hlen, h1, fun _ => hselfMono (fun hh => .inl (self hh)),
              legacy (.inr (.inr (.inr ⟨self, ?_, ?_, ?_⟩)))⟩
            · intro j hj hh
              rcases hreport j hj with hv | ⟨S, body, hr, hne, hnS, he, -⟩
              · exact .inl (F.voteRecv n _ hv hh)
              · refine .inr ⟨S, body, ih.rowRecv n _ hr hh, hne, hnS, ?_⟩
                intro k hk hrank hh'
                exact F.voteRecv n _ (he k hk hrank) hh'
            · intro j hj k hk hjh hkh S B D hjr hkr
              rcases hreport j hj with hv | ⟨S', B', hr, -, -, -, hone⟩
              · have hx := F.voteRecv n _ hv hjh
                rw [(ih.row j _ hjr).1] at hx
                cases hx
              · have hx := ih.rowRecv n _ hr hjh
                rw [hjr] at hx
                cases hx
                rcases hreport k hk with hv | ⟨S'', D', hs, -, -, -, -⟩
                · have hy := F.voteRecv n _ hv hkh
                  rw [(ih.row k _ hkr).1] at hy
                  cases hy
                · have hy := ih.rowRecv n _ hs hkh
                  rw [hkr] at hy
                  cases hy
                  exact (hone _ hs rfl).symm
            · refine ⟨_, hweak, ?_⟩
              intro j hj
              obtain ⟨hjp, o, ho, hov⟩ := Fast.mem_voters.1 hj
              rw [isVoteFor_iff.1 hov] at ho
              exact ⟨hjp, fun hh => F.voteRecv n _ ho hh⟩
          · refine ⟨hn, hlen, h1, fun _ => hselfMono fun hh => ?_, legacy (.inl ?_)⟩
            · rcases h2 with h2 | ⟨r0, hr0⟩
              · exact .inl (F.voteRecv n _ (hvall n h2) hh)
              · exact .inr ⟨r0, hr0⟩
            · refine ⟨⟨b.1, h1, fun j hj => (mem_rowKeep_mem hj).2,
                  fun j hj hh => .inl (F.voteRecv n _ (hvall j hj) hh)⟩,
                fun j hj hh => .inl (F.voteRecv n _ (hvall j (mem_rowFull_mem hj).2) hh),
                fun j hj _ _ _ hjh _ _ _ hL _ => ?_,
                fun j hj _ _ _ hjh _ _ _ hL _ => ?_⟩
              · have h8 := F.voteRecv n _ (hvall j (mem_rowFull_mem hj).2) hjh
                rw [(ih.row j _ hL).1] at h8
                cases h8
              · have h8 := F.voteRecv n _ (hvall j (mem_rowFull_mem hj).2) hjh
                rw [(ih.row j _ hL).1] at h8
                cases h8
          · obtain ⟨hspecC, h6⟩ := Fast.certifiesFor_spec h1 h4
            have hselfFromAct : (((impl f).node st n).fast.SelfAct n b.1 b.2) →
                nodeIsByz n = false →
                ((impl f).node st n).fast.vote = some (some b.2) ∨
                  ∃ r, ((impl f).node st n).fast.grp.row = some r := by
              rintro (hv | ⟨body, hrm⟩ | ⟨he, -⟩ | ⟨r0, hrow⟩) hh
              · exact .inl (F.voteRecv n _ hv hh)
              · exact .inr ⟨_, ih.rowRecv n _ hrm hh⟩
              · obtain ⟨S', body', -, hr⟩ := ih.flexibleStubRecv n _ he hh
                exact .inr ⟨_, hr⟩
              · exact .inr ⟨r0, hrow⟩
            have hblen : b.1.length ≤ participants.length := by
              rcases hsrc with ⟨e, he, h3⟩ | ⟨j, -, h3⟩
              · exact h3 ▸ ih.rowLen n e he
              · exact ekrCands_length_le h3
            rcases hspecC with ⟨hsa, Q, hQ, hRK, h5⟩ |
                ⟨hpar, hfs, hclen, V, R, hVsub, hRsub, hVRlen, hVrep, hRrep, hgrd⟩ |
                ⟨hpar, hfs, hclen, hsa, V, R, hVsub, hRsub, hVRlen, hVrep, hRrep, hgrd6⟩
            · refine ⟨hn, hblen, h1, fun _ => hselfMono (hselfFromAct hsa), legacy (.inl ?_)⟩
              have key : ∀ j ∈ rowKeep b.1, nodeIsByz j = false → ∀ body,
                  ((impl f).node st j).fast.grp.row = some (b.1, body) →
                  (j, (b.1, body)) ∈ ((impl f).node st n).fast.grp.rowMsgs := fun j hj hh body hL => by
                rcases h5 j (hRK hj) with h7 | ⟨-, ⟨K, h7⟩ | ⟨-, hekr⟩⟩
                · have h8 := F.voteRecv n _ h7 hh
                  rw [(ih.row j _ hL).1] at h8
                  cases h8
                · have h8 := ih.rowRecv n _ h7 hh
                  rw [hL] at h8
                  cases h8
                  exact h7
                · exact absurd hj (not_mem_rowKeep_of_isEkrStub f hekr)
              refine ⟨⟨Q, hQ, hRK, fun j hj hh => ?_⟩, fun j hj hh => ?_,
                fun j hj k hk hne hjh hkh L K hL hK => ?_,
                fun j hj k hk hnf hjh hkh L P hL hP => ?_⟩
              · rcases h5 j hj with h7 | ⟨hsub, ⟨body, h7⟩ | ⟨he, hekr⟩⟩
                · exact .inl (F.voteRecv n _ h7 hh)
                · exact .inr ⟨hsub, .inl ⟨body, ih.rowRecv n _ h7 hh⟩⟩
                · exact .inr ⟨hsub, .inr ⟨hekr, ih.flexibleStubRecv n _ he hh⟩⟩
              · have hjRK := (rowFull_sublist_rowKeep b.1).subset hj
                rcases h5 j (hRK hjRK) with h7 | ⟨-, ⟨body, h7⟩ | ⟨-, hekr⟩⟩
                · exact .inl (F.voteRecv n _ h7 hh)
                · have hr := ih.rowRecv n _ h7 hh
                  obtain ⟨L, rfl⟩ := (ih.row j _ hr).2.2.2.2.2.1 hj
                  exact .inr ⟨L, hr, (h6 j hj L h7).1⟩
                · exact absurd hjRK (not_mem_rowKeep_of_isEkrStub f hekr)
              · exact (h6 j hj L (key j ((rowFull_sublist_rowKeep b.1).subset hj) hjh _ hL)).2.1
                  k hk hne K (key k ((rowFull_sublist_rowKeep b.1).subset hk) hkh _ hK)
              · exact (h6 j hj L (key j ((rowFull_sublist_rowKeep b.1).subset hj) hjh _ hL)).2.2
                  k hk hnf P (key k hk hkh _ hP)
            · have keyR : ∀ j ∈ R, nodeIsByz j = false → ∀ body,
                  ((impl f).node st j).fast.grp.row = some (b.1, body) →
                  (j, (b.1, body)) ∈ ((impl f).node st n).fast.grp.rowMsgs := fun j hj hh body hL => by
                obtain ⟨-, -, -, bodyj, hmj⟩ := hRrep j hj
                have hrj := ih.rowRecv n _ hmj hh
                rw [hL] at hrj
                cases hrj
                exact hmj
              refine ⟨hn, hblen, h1, fun _ => hselfMono fun hh => ?_, legacy (.inr (.inl ?_))⟩
              · rcases hgrd with ⟨hnV, -, -⟩ | ⟨hsa, -⟩ |
                    ⟨r0, -, -, hsa, -⟩
                · exact .inl (F.voteRecv n _ (hVrep n hnV) hh)
                · exact hselfFromAct hsa hh
                · exact hselfFromAct hsa hh
              · refine ⟨hpar, hfs, hclen, ⟨V, R, hVsub, hRsub, hVRlen,
                  fun j hj hh => F.voteRecv n _ (hVrep j hj) hh,
                  fun j hj =>
                    let ⟨hjS, hjNV, hjNE, bodyj, hmj⟩ := hRrep j hj
                    ⟨hjS, hjNV, hjNE, fun hh =>
                      let hrj := ih.rowRecv n _ hmj hh
                      ⟨bodyj, hrj, fun hjRF => by
                        obtain ⟨L, rfl⟩ := (ih.row j _ hrj).2.2.2.2.2.1 hjRF
                        exact ⟨L, rfl, (h6 j hjRF L hmj).1⟩⟩⟩,
                  fun j hj hjRF k hk hkRF hne hjh hkh L K hL hK =>
                    (h6 j hjRF L (keyR j hj hjh _ hL)).2.1 k hkRF hne K (keyR k hk hkh _ hK),
                  fun j hj hjRF k hk hkRK hkNF hjh hkh L P hL hP =>
                    (h6 j hjRF L (keyR j hj hjh _ hL)).2.2 k hkRK hkNF P (keyR k hk hkh _ hP)⟩, ?_⟩
                rcases hgrd with ⟨hnV, hnRK, hle⟩ | ⟨-, htake⟩ |
                    ⟨r0, hr0RK, ⟨body0, h7⟩, -, hall⟩
                · exact .inl ⟨hnRK, fun hh => F.voteRecv n _ (hVrep n hnV) hh,
                    fun j hj hjn hh => (hle j hj hjn).imp (fun hv => F.voteRecv n _ hv hh)
                      fun ⟨body, hrm⟩ => ⟨body, ih.rowRecv n _ hrm hh⟩⟩
                · exact .inr (.inl fun j hj hh => F.voteRecv n _ (htake j hj) hh)
                · exact .inr (.inr ⟨r0, hr0RK, fun hh => ⟨body0, ih.rowRecv n _ h7 hh⟩,
                    fun j hj hne hh => F.voteRecv n _ (hall j hj hne) hh⟩)
            · have keyR : ∀ j ∈ R, nodeIsByz j = false → ∀ body,
                  ((impl f).node st j).fast.grp.row = some (b.1, body) →
                  (j, (b.1, body)) ∈ ((impl f).node st n).fast.grp.rowMsgs := fun j hj hh body hL => by
                obtain ⟨-, -, -, bodyj, hmj⟩ := hRrep j hj
                have hrj := ih.rowRecv n _ hmj hh
                rw [hL] at hrj
                cases hrj
                exact hmj
              refine ⟨hn, hblen, h1, fun _ => hselfMono (hselfFromAct hsa), legacy (.inr (.inr (.inl ?_)))⟩
              exact ⟨hpar, hfs, hclen, ⟨V, R, hVsub, hRsub, hVRlen,
                fun j hj hh => F.voteRecv n _ (hVrep j hj) hh,
                fun j hj =>
                  let ⟨hjS, hjNV, hjNE, bodyj, hmj⟩ := hRrep j hj
                  ⟨hjS, hjNV, hjNE, fun hh => ⟨bodyj, ih.rowRecv n _ hmj hh⟩⟩,
                hgrd6,
                fun j hj hjRF k hk hkRF hne hjh hkh L K hL hK =>
                  (h6 j hjRF L (keyR j hj hjh _ hL)).2.1 k hkRF hne K (keyR k hk hkh _ hK),
                fun j hj hjRF k hk hkRK hkNF hjh hkh L P hL hP =>
                  (h6 j hjRF L (keyR j hj hjh _ hL)).2.2 k hkRK hkNF P (keyR k hk hkh _ hP)⟩⟩
      · rw [e1, (handleMsg_grp_own _ _).2.1] at h; exact hold h

end FastInv

end Das
