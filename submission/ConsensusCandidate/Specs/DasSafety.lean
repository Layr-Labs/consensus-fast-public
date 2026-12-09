import ConsensusCandidate.Specs.Das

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
  split_ifs with h1 h2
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

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Case split on `Fast.recv` without nested `split_ifs` blowup. -/
theorem _root_.Das.Fast.recv_cases (n src : ℕ) (p : ByteString) (F : Fast) :
    F.recv n src p = F ∨
    (∃ q v, p = 248 :: q ∧ ConsensusValSerial.decode q = some v ∧ F.recv n src p = F.recvInput src v) ∨
    (∃ bl, decodeBallot n p = some bl ∧
      F.recv n src p = { F with grp := F.grp.recvState src (some bl), lock := F.lock.recvCand src bl.2 }) ∨
    (∃ b q, p = b :: q ∧ (b = 250 ∨ b = 251) ∧ F.recv n src p = { F with lock := F.lock.recv n src p }) ∨
    (∃ v, decodeVoteSome p = some v ∧ F.recv n src p = F.recvVote src (some v)) ∨
    (∃ idx, decodeCommitRow p = some idx ∧ F.recv n src p = { F with grp := F.grp.recvCommitRow src idx }) ∨
    (∃ bl, decodeRow n p = some bl ∧
      F.recv n src p = { F.recvVote src none with grp := F.grp.recvRow src bl }) ∨
    (∃ bl, decodeOwnRow n p = some bl ∧ F.recv n src p = F.recvOwnRow src bl) ∨
    (∃ S, decodeAck n p = some S ∧ F.recv n src p = { F with grp := F.grp.recvAck src S }) ∨
    (p = encodeVoteOwn ∧ F.recv n src p = F.recvVoteOwn src) ∨
    (p = encodeCommitVote ∧ F.recv n src p = { F with grp := F.grp.recvCommitVote src }) ∨
    (p = encodePing ∧ F.recv n src p = { F with pingMsgs := src :: F.pingMsgs }) ∨
    (p = [3] ∧ F.recv n src p = F.recvVote src none) ∨
    (p = [4] ∧ F.recv n src p = { F with grp := F.grp.recvState src none }) ∨
    (p = [5] ∧ F.recv n src p = { F with lock := F.lock.recvMark src none }) := by
  cases p with
  | nil => exact .inr (.inr (.inr (.inr (.inr (.inl ⟨0, rfl, rfl⟩)))))
  | cons b q =>
    generalize hF : F.recv n src (b :: q) = res
    unfold Fast.recv at hF
    dsimp only at hF
    by_cases h248 : b = 248
    · subst h248; simp only [ite_true] at hF
      cases hd : ConsensusValSerial.decode q with
      | none => rw [hd] at hF; exact .inl hF.symm
      | some v => rw [hd] at hF; exact .inr (.inl ⟨q, v, rfl, hd, hF.symm⟩)
    · simp only [h248, ite_false] at hF
      by_cases h249 : b = 249
      · subst h249; simp only [ite_true] at hF
        cases hd : decodeBallot n (249 :: q) with
        | none => rw [hd] at hF; exact .inl hF.symm
        | some bl => rw [hd] at hF; exact .inr (.inr (.inl ⟨bl, rfl, hF.symm⟩))
      · simp only [h249, ite_false] at hF
        by_cases h250 : (decide (b = 250) || decide (b = 251)) = true
        · have hdisj : b = 250 ∨ b = 251 := by
            simp only [Bool.or_eq_true, decide_eq_true_eq] at h250; exact h250
          simp only [h250, ite_true] at hF
          exact .inr (.inr (.inr (.inl ⟨b, q, rfl, hdisj, hF.symm⟩)))
        · simp only [h250, ite_false] at hF
          by_cases h252 : b = 252
          · subst h252; simp only [ite_true] at hF
            cases hd : decodeVoteSome (252 :: q) with
            | none => rw [hd] at hF; exact .inl hF.symm
            | some v => rw [hd] at hF; exact .inr (.inr (.inr (.inr (.inl ⟨v, rfl, hF.symm⟩))))
          · simp only [h252, ite_false] at hF
            by_cases h253 : b = 253
            · subst h253; simp only [ite_true] at hF
              cases hcr : decodeCommitRow (253 :: q) with
              | some idx => rw [hcr] at hF; exact .inr (.inr (.inr (.inr (.inr (.inl ⟨idx, rfl, hF.symm⟩)))))
              | none =>
                rw [hcr] at hF
                cases hr : decodeRow n (253 :: q) with
                | some bl => rw [hr] at hF; exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨bl, rfl, hF.symm⟩))))))
                | none =>
                  rw [hr] at hF
                  cases hb : decodeBallot n (253 :: q) with
                  | some bl => rw [hb] at hF; exact .inr (.inr (.inl ⟨bl, rfl, hF.symm⟩))
                  | none =>
                    rw [hb] at hF
                    cases ha : decodeAck n (253 :: q) with
                    | some S => rw [ha] at hF; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨S, rfl, hF.symm⟩))))))))
                    | none => rw [ha] at hF; exact .inl hF.symm
            · simp only [h253, ite_false] at hF
              by_cases hemp : q.isEmpty = true
              · simp only [hemp, ite_true] at hF
                rw [List.isEmpty_iff] at hemp; subst hemp
                by_cases h0 : b = 0
                · subst h0; simp only [ite_true] at hF
                  exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, hF.symm⟩)))))))))
                · simp only [h0, ite_false] at hF
                  by_cases h1 : b = 1
                  · subst h1; simp only [ite_true] at hF
                    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, hF.symm⟩))))))))))
                  · simp only [h1, ite_false] at hF
                    by_cases h2 : b = 2
                    · subst h2; simp only [ite_true] at hF
                      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, hF.symm⟩)))))))))))
                    · simp only [h2, ite_false] at hF
                      by_cases h3 : b = 3
                      · subst h3; simp only [ite_true] at hF
                        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, hF.symm⟩))))))))))))
                      · simp only [h3, ite_false] at hF
                        by_cases h4 : b = 4
                        · subst h4; simp only [ite_true] at hF
                          exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, hF.symm⟩)))))))))))))
                        · simp only [h4, ite_false] at hF
                          by_cases h5 : b = 5
                          · subst h5; simp only [ite_true] at hF
                            exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, hF.symm⟩)))))))))))))
                          · simp only [h5, ite_false] at hF
                            cases hcr : decodeCommitRow [b] with
                            | some idx => rw [hcr] at hF; exact .inr (.inr (.inr (.inr (.inr (.inl ⟨idx, rfl, hF.symm⟩)))))
                            | none =>
                              rw [hcr] at hF
                              cases hr : decodeRow n [b] with
                              | some bl => rw [hr] at hF; exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨bl, rfl, hF.symm⟩))))))
                              | none =>
                                rw [hr] at hF
                                cases ho : decodeOwnRow n [b] with
                                | some bl => rw [ho] at hF; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨bl, rfl, hF.symm⟩)))))))
                                | none =>
                                  rw [ho] at hF
                                  cases ha : decodeAck n [b] with
                                  | some S => rw [ha] at hF; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨S, rfl, hF.symm⟩))))))))
                                  | none => rw [ha] at hF; exact .inl hF.symm
              · simp only [hemp, ite_false] at hF
                by_cases h63 : (q.length == 63) = true
                · simp only [h63, ite_true] at hF
                  cases hv : decodeVoteSome (b :: q) with
                  | some v => rw [hv] at hF; exact .inr (.inr (.inr (.inr (.inl ⟨v, rfl, hF.symm⟩))))
                  | none => rw [hv] at hF; exact .inl hF.symm
                · simp only [h63, ite_false] at hF
                  cases hr : decodeRow n (b :: q) with
                  | some bl => rw [hr] at hF; exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨bl, rfl, hF.symm⟩))))))
                  | none =>
                    rw [hr] at hF
                    cases ho : decodeOwnRow n (b :: q) with
                    | some bl => rw [ho] at hF; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨bl, rfl, hF.symm⟩)))))))
                    | none =>
                      rw [ho] at hF
                      cases hb : decodeBallot n (b :: q) with
                      | some bl => rw [hb] at hF; exact .inr (.inr (.inl ⟨bl, rfl, hF.symm⟩))
                      | none => rw [hb] at hF; exact .inl hF.symm

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- An input recorded when handling a message was recorded before, or is the content of the
message. -/
theorem handleMsg_inMsgs {msg : Message} {s : Node} {e : ℕ × ConsensusVal}
    (h : e ∈ (s.handleMsg msg).fast.inMsgs) :
    e ∈ s.fast.inMsgs ∨
      ∃ q, msg = (e.1, 248 :: q) ∧ ConsensusValSerial.decode q = some e.2 := by
  obtain ⟨src, p⟩ := msg
  unfold Node.handleMsg at h
  split at h
  · exact .inl h
  · rcases Fast.recv_cases participants.length src p s.fast with heq |
        ⟨q, v, rfl, hv, heq⟩ | ⟨bl, -, heq⟩ | ⟨b, q, -, -, heq⟩ | ⟨v, -, heq⟩ |
        ⟨idx, -, heq⟩ | ⟨bl, -, heq⟩ | ⟨bl, -, heq⟩ | ⟨S, -, heq⟩ | ⟨-, heq⟩ |
        ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ <;> rw [heq] at h
    · exact .inl h
    · rw [Fast.recvInput_inMsgs] at h
      split_ifs at h
      · exact .inl h
      · rcases List.mem_append.1 h with h | h
        · exact .inl h
        · rw [List.mem_singleton.1 h]; exact .inr ⟨q, rfl, hv⟩
    · exact .inl h
    · exact .inl h
    · rw [Fast.recvVote_inMsgs] at h; exact .inl h
    · exact .inl h
    · exact .inl (Fast.recvVote_inMsgs _ _ _ ▸ h)
    · rw [(Fast.recvOwnRow_fields _ _ _).1] at h; exact .inl h
    · exact .inl h
    · rw [(Fast.recvVoteOwn_fields _ _).1] at h; exact .inl h
    · exact .inl h
    · exact .inl h
    · rw [Fast.recvVote_inMsgs] at h; exact .inl h
    · exact .inl h
    · exact .inl h

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- A vote recorded when handling a message was recorded before, or is the content of the
message (including own-proposal votes resolved immediately or upon input arrival). -/
theorem handleMsg_voteMsgs {msg : Message} {s : Node} {e : ℕ × Option ConsensusVal}
    (h : e ∈ (s.handleMsg msg).fast.voteMsgs) :
    e ∈ s.fast.voteMsgs ∨ (msg = (e.1, [3]) ∧ e.2 = none) ∨
      (∃ v, msg.1 = e.1 ∧ decodeVoteSome msg.2 = some v ∧ e.2 = some v) ∨
      (∃ b, msg.1 = e.1 ∧ decodeRow participants.length msg.2 = some b ∧ e.2 = none) ∨
      (∃ b, msg.1 = e.1 ∧ decodeOwnRow participants.length msg.2 = some b ∧ e.2 = none) ∨
      (∃ v, msg = (e.1, encodeVoteOwn) ∧ (e.1, v) ∈ s.fast.inMsgs ∧ e.2 = some v) ∨
      ∃ q v, msg = (e.1, 248 :: q) ∧ ConsensusValSerial.decode q = some v ∧
        e.1 ∈ s.fast.voteOwnMsgs ∧ e.2 = some v := by
  obtain ⟨src, p⟩ := msg
  unfold Node.handleMsg at h
  split at h
  · exact .inl h
  · rcases Fast.recv_cases participants.length src p s.fast with heq |
        ⟨q, v, rfl, hv, heq⟩ | ⟨bl, -, heq⟩ | ⟨b, q, -, -, heq⟩ | ⟨v, hv, heq⟩ |
        ⟨idx, -, heq⟩ | ⟨bl, hbl, heq⟩ | ⟨bl, hbl, heq⟩ | ⟨S, -, heq⟩ | ⟨rfl, heq⟩ |
        ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨rfl, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ <;> rw [heq] at h
    · exact .inl h
    · rcases (Fast.recvInput_fields src v s.fast).2.2.2.2.2.2.2 e h with h | ⟨hvo, rfl⟩
      · exact .inl h
      · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨q, v, rfl, hv, hvo, rfl⟩)))))
    · exact .inl h
    · exact .inl h
    · rcases Fast.mem_recvVote h with h | rfl
      · exact .inl h
      · exact .inr (.inr (.inl ⟨v, rfl, hv, rfl⟩))
    · exact .inl h
    · rcases Fast.mem_recvVote h with h | rfl
      · exact .inl h
      · exact .inr (.inr (.inr (.inl ⟨bl, rfl, hbl, rfl⟩)))
    · rw [(Fast.recvOwnRow_fields _ _ _).2.2.2.2.2.2.1] at h
      rcases Fast.mem_recvVote h with h | rfl
      · exact .inl h
      · exact .inr (.inr (.inr (.inr (.inl ⟨bl, rfl, hbl, rfl⟩))))
    · exact .inl h
    · rcases (Fast.recvVoteOwn_fields src s.fast).2.2.2.2.2.2.2.2.2.2.2 e h with h | ⟨v, hinv, rfl⟩
      · exact .inl h
      · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨v, rfl, hinv, rfl⟩)))))
    · exact .inl h
    · exact .inl h
    · rcases Fast.mem_recvVote h with h | rfl
      · exact .inl h
      · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inl h
    · exact .inl h

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Handling a message keeps `voteOwnMsgs` and adds `msg.1` only on `encodeVoteOwn`. -/
theorem handleMsg_voteOwnMsgs (msg : Message) (s : Node) :
    s.fast.voteOwnMsgs ⊆ (s.handleMsg msg).fast.voteOwnMsgs ∧
      ∀ j ∈ (s.handleMsg msg).fast.voteOwnMsgs, j ∈ s.fast.voteOwnMsgs ∨ msg = (j, encodeVoteOwn) := by
  have h0 : s.fast.voteOwnMsgs ⊆ s.fast.voteOwnMsgs ∧
      ∀ j ∈ s.fast.voteOwnMsgs, j ∈ s.fast.voteOwnMsgs ∨ msg = (j, encodeVoteOwn) :=
    ⟨List.Subset.refl _, fun _ h => .inl h⟩
  obtain ⟨src, p⟩ := msg
  unfold Node.handleMsg
  split
  · exact h0
  · rcases Fast.recv_cases participants.length src p s.fast with heq |
        ⟨q, v, -, -, heq⟩ | ⟨bl, -, heq⟩ | ⟨b, q, -, -, heq⟩ | ⟨v, -, heq⟩ |
        ⟨idx, -, heq⟩ | ⟨bl, -, heq⟩ | ⟨bl, -, heq⟩ | ⟨S, -, heq⟩ | ⟨rfl, heq⟩ |
        ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ <;> rw [heq]
    · exact h0
    · rw [(Fast.recvInput_fields _ _ _).2.2.2.2.1]; exact h0
    · exact h0
    · exact h0
    · rw [(Fast.recvVote_fields _ _ _).2.2.2.2.2.1]; exact h0
    · exact h0
    · change s.fast.voteOwnMsgs ⊆ (Fast.recvVote _ _ _).voteOwnMsgs ∧ _
      rw [(Fast.recvVote_fields _ _ _).2.2.2.2.2.1]; exact h0
    · rw [(Fast.recvOwnRow_fields _ _ _).2.2.2.2.2.2.2]; exact h0
    · exact h0
    · have hF := Fast.recvVoteOwn_fields src s.fast
      exact ⟨hF.2.2.2.2.2.2.2.1, fun j hj => (hF.2.2.2.2.2.2.2.2.1 j hj).imp id fun h => by rw [h]⟩
    · exact h0
    · exact h0
    · rw [(Fast.recvVote_fields _ _ _).2.2.2.2.2.1]; exact h0
    · exact h0
    · exact h0

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Handling a message does not change what the node has sent and its vote, and keeps the recorded votes. -/
theorem handleMsg_fast (msg : Message) (s : Node) :
    ((s.handleMsg msg).fast.inSent = s.fast.inSent ∧
      (s.handleMsg msg).fast.pingSent = s.fast.pingSent) ∧
      (s.handleMsg msg).fast.vote = s.fast.vote ∧
      s.fast.voteMsgs ⊆ (s.handleMsg msg).fast.voteMsgs := by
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
  unfold Node.handleMsg
  split
  · exact h0
  · rcases Fast.recv_cases participants.length msg.1 msg.2 s.fast with heq |
        ⟨q, v, -, -, heq⟩ | ⟨bl, -, heq⟩ | ⟨b, q, -, -, heq⟩ | ⟨v, -, heq⟩ |
        ⟨idx, -, heq⟩ | ⟨bl, -, heq⟩ | ⟨bl, -, heq⟩ | ⟨S, -, heq⟩ | ⟨-, heq⟩ |
        ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ <;> rw [heq]
    · exact h0
    · exact hI _ _ _
    · exact h0
    · exact h0
    · exact hV _ _ _
    · exact h0
    · exact hV _ _ _
    · exact hO _ _ _
    · exact h0
    · exact hVO _ _
    · exact h0
    · exact h0
    · exact hV _ _ _
    · exact h0
    · exact h0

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
  unfold Node.handleMsg
  split
  · exact h0
  · rcases Fast.recv_cases participants.length msg.1 msg.2 s.fast with heq |
        ⟨q, v, -, -, heq⟩ | ⟨bl, -, heq⟩ | ⟨b, q, -, -, heq⟩ | ⟨v, -, heq⟩ |
        ⟨idx, -, heq⟩ | ⟨bl, -, heq⟩ | ⟨bl, -, heq⟩ | ⟨S, -, heq⟩ | ⟨-, heq⟩ |
        ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ <;> rw [heq]
    · exact h0
    · refine ⟨?_, (Fast.recvInput_fields _ _ _).2.2.1 ▸ List.Subset.refl _, Fast.recvInput_unique _ _ _⟩
      rw [Fast.recvInput_inMsgs]
      split_ifs
      · exact List.Subset.refl _
      · exact List.subset_append_left _ _
    · exact h0
    · exact h0
    · exact hV _ _ _
    · exact h0
    · exact hV _ _ _
    · exact hO _ _ _
    · exact h0
    · exact hVO _ _
    · exact h0
    · exact ⟨List.Subset.refl _, List.subset_cons_self _ _, id⟩
    · exact hV _ _ _
    · exact h0
    · exact h0

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Handling a ping records its sender. -/
theorem handleMsg_ping (src : ℕ) (s : Node) :
    src ∈ (s.handleMsg (src, encodePing)).fast.pingMsgs := by
  have h1 : decodeActivated encodePing = none := by
    simp [encodePing, decodeActivated]
  simp only [Node.handleMsg, h1]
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

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.sendInput_fields (o : Option ConsensusVal) [ConsensusValSerial] (F : Fast) :
    (F.sendInput o).1 = { F with inSent := (F.sendInput o).1.inSent } := by
  unfold Fast.sendInput
  split <;> rfl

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
/-- A node with the valid inputs of a quorum has sent its ping after a send. -/
theorem _root_.Das.Fast.sendPing_ready {votes : List ConsensusVal} {F : Fast}
    (h : F.ready votes = true) : (F.sendPing votes).1.pingSent = true := by
  unfold Fast.sendPing
  split_ifs with hc
  · rfl
  · simpa [h] using hc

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
      · split_ifs <;> rfl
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
    {votes : List ConsensusVal} {tro : Bool} {F : Fast} {b : Row}
    (h : (F.castVote nid proposal votes tro).1.grp.row = some b) :
    F.grp.row = some b ∨ ((F.castVote nid proposal votes tro).1.vote = some none ∧ F.vote = none ∧
      b.1 = (F.validInputs votes).map Prod.fst ∧
      (∀ L, b.2 = .full L → L ⊆ votes) ∧
      (nid ∈ rowFull b.1 → ∃ L, b.2 = .full L) ∧
      (nid ∈ rowKeep b.1 → nid ∉ rowFull b.1 → ∃ P, b.2 = .pref P) ∧
      F.ready votes = true ∧
      (F.validInputs votes).length ≠ participants.length) := by
  unfold Fast.castVote at h ⊢
  split at h
  · exact .inl h
  · next h0 =>
    dsimp only at h ⊢
    split_ifs at h ⊢ with h1 h2 h3
    · exact .inl h
    · split at h
      · split_ifs at h <;> exact .inl h
      · exact .inl h
    · split at h
      · next v hv =>
        split_ifs at h ⊢ with hown
        · cases h
          rw [Bool.and_eq_true] at h3
          have hrf : nid ∈ rowFull ((F.validInputs votes).map Prod.fst) := by
            cases hp : proposal with
            | none => simp [hp] at hown
            | some pv =>
              simp only [hp, Bool.and_eq_true, inNats_iff] at hown
              exact hown.1
          refine .inr ⟨rfl, h0, rfl, ?_, fun _ => ⟨_, rfl⟩, fun _ hn => absurd hrf hn, h3.1, by simpa using h2⟩
          intro L hL
          cases hL
          intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · obtain ⟨⟨j, w⟩, he, hw⟩ := List.mem_map.1 (minVal_mem hv)
            dsimp only at hw
            subst hw
            exact (Fast.mem_validInputs he).2.2
          · exact List.filter_subset_self _ (mem_sortByHead16 hx)
        · cases h
          rw [Bool.and_eq_true] at h3
          refine .inr ⟨rfl, h0, rfl, ?_, ?_, ?_, h3.1, by simpa using h2⟩
          · intro L hL
            unfold rowBody rowValues at hL
            split_ifs at hL
            · cases hL
              intro x hx
              exact List.filter_subset_self _ (mem_sortByHead16 hx)
            · cases hL
              exact List.nil_subset _
          · intro hrf
            unfold rowBody
            rw [if_pos ((inNats_iff _ _).2 hrf)]
            exact ⟨_, rfl⟩
          · intro hrk hrf
            unfold rowBody
            rw [if_neg (fun hm => hrf ((inNats_iff _ _).1 hm)), if_pos ((inNats_iff _ _).2 hrk)]
            exact ⟨_, rfl⟩
      · exact .inl h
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
    split_ifs at h with h1 h2 h3
    · cases h
    · split at h
      · next w hw =>
        split_ifs at h <;>
        · cases h
          refine .inr ⟨h0, by simpa using h1, ?_⟩
          obtain ⟨⟨j, u⟩, he, hu⟩ := List.mem_map.1 (minVal_mem hw)
          dsimp only at hu
          subst hu
          obtain ⟨h4, h5, h6⟩ := Fast.mem_validInputs he
          exact ⟨h6, j, h4, h5⟩
      · cases h
    · split at h
      · split_ifs at h <;> cases h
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
        p = encodeVoteOwn) ∨
      (∃ b, (F.castVote nid proposal votes tro).1.grp.row = some b ∧
        (F.castVote nid proposal votes tro).1.vote = some none ∧ p = encodeCast b) ∨
      ∃ S v L, proposal = some v ∧ (F.castVote nid proposal votes tro).1.grp.row = some (S, .full (v :: L)) ∧
        (F.castVote nid proposal votes tro).1.vote = some none ∧ p = encodeCastOwn S v L := by
  unfold Fast.castVote at h ⊢
  split at h
  · simp at h
  · dsimp only at h ⊢
    split_ifs at h ⊢
    · exact .inl ⟨_, rfl, List.mem_singleton.1 h⟩
    · split at h
      · next v hv =>
        split_ifs at h ⊢ with hown
        · cases hp : proposal with
          | none => simp [hp] at hown
          | some pv =>
            simp only [hp, bytesEqual_eq, decide_eq_true_eq, encode_inj_iff] at hown
            subst hown
            exact .inr (.inl ⟨pv, rfl, rfl, List.mem_singleton.1 h⟩)
        · exact .inl ⟨_, rfl, List.mem_singleton.1 h⟩
      · exact .inl ⟨_, rfl, List.mem_singleton.1 h⟩
    · split at h
      · next v hv =>
        split_ifs at h ⊢ with hown
        · cases hp : proposal with
          | none => simp [hp] at hown
          | some pv =>
            simp only [hp, Bool.and_eq_true, bytesEqual_eq, decide_eq_true_eq, encode_inj_iff] at hown
            rcases hown with ⟨-, rfl⟩
            exact .inr (.inr (.inr ⟨_, pv, _, rfl, rfl, rfl, List.mem_singleton.1 h⟩))
        · exact .inr (.inr (.inl ⟨_, rfl, rfl, List.mem_singleton.1 h⟩))
      · exact .inl ⟨_, rfl, List.mem_singleton.1 h⟩
    · simp at h

variable [ConsensusValSerial] in
/-- A new row is sent, either as a full row or as an own-input-omitted row. -/
theorem _root_.Das.Fast.castVote_new {nid : ℕ} {proposal : Option ConsensusVal}
    {votes : List ConsensusVal} {tro : Bool} {F : Fast} {b : Row}
    (h : (F.castVote nid proposal votes tro).1.grp.row = some b) :
    F.grp.row = some b ∨ encodeCast b ∈ (F.castVote nid proposal votes tro).2 ∨
      ∃ v L, proposal = some v ∧ b = (b.1, .full (v :: L)) ∧
        encodeCastOwn b.1 v L ∈ (F.castVote nid proposal votes tro).2 := by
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
      · next v hv =>
        split_ifs at h ⊢ with hown
        · cases h
          cases hp : proposal with
          | none => simp [hp] at hown
          | some pv =>
            simp only [hp, Bool.and_eq_true, bytesEqual_eq, decide_eq_true_eq, encode_inj_iff] at hown
            rcases hown with ⟨-, rfl⟩
            exact .inr (.inr ⟨pv, _, rfl, rfl, List.mem_singleton_self _⟩)
        · cases h
          exact .inr (.inl (List.mem_singleton_self _))
      · exact .inl h
    · exact .inl h

variable [ConsensusValSerial] in
/-- A new vote is sent, as a vote, own-proposal vote, or with a row. -/
theorem _root_.Das.Fast.castVote_vote_new {nid : ℕ} {proposal : Option ConsensusVal}
    {votes : List ConsensusVal} {tro : Bool} {F : Fast} {o : Option ConsensusVal}
    (h : (F.castVote nid proposal votes tro).1.vote = some o) :
    F.vote = some o ∨ encodeVote o ∈ (F.castVote nid proposal votes tro).2 ∨
      (∃ v, proposal = some v ∧ o = some v ∧ encodeVoteOwn ∈ (F.castVote nid proposal votes tro).2) ∨
      (o = none ∧ ∃ b, (F.castVote nid proposal votes tro).1.grp.row = some b ∧
        (encodeCast b ∈ (F.castVote nid proposal votes tro).2 ∨
          ∃ v L, proposal = some v ∧ b = (b.1, .full (v :: L)) ∧
            encodeCastOwn b.1 v L ∈ (F.castVote nid proposal votes tro).2)) := by
  unfold Fast.castVote at h ⊢
  split at h
  · exact .inl h
  · dsimp only at h ⊢
    split_ifs at h ⊢
    · cases h
      exact .inr (.inl (List.mem_singleton_self _))
    · split at h
      · next v hv =>
        split_ifs at h ⊢ with hown
        · cases h
          cases hp : proposal with
          | none => simp [hp] at hown
          | some pv =>
            simp only [hp, bytesEqual_eq, decide_eq_true_eq, encode_inj_iff] at hown
            subst hown
            exact .inr (.inr (.inl ⟨pv, rfl, rfl, List.mem_singleton_self _⟩))
        · cases h
          exact .inr (.inl (List.mem_singleton_self _))
      · cases h
        exact .inr (.inl (List.mem_singleton_self _))
    · split at h
      · next v hv =>
        split_ifs at h ⊢ with hown
        · cases h
          cases hp : proposal with
          | none => simp [hp] at hown
          | some pv =>
            simp only [hp, Bool.and_eq_true, bytesEqual_eq, decide_eq_true_eq, encode_inj_iff] at hown
            rcases hown with ⟨-, rfl⟩
            exact .inr (.inr (.inr ⟨rfl, _, rfl, .inr ⟨pv, _, rfl, rfl, List.mem_singleton_self _⟩⟩))
        · cases h
          exact .inr (.inr (.inr ⟨rfl, _, rfl, .inl (List.mem_singleton_self _)⟩))
      · cases h
        exact .inr (.inl (List.mem_singleton_self _))
    · exact .inl h

variable [ConsensusValSerial] in
/-- A node votes or casts a row once it has the valid inputs of a quorum and its ping has come back. -/
theorem _root_.Das.Fast.castVote_ready {nid : ℕ} {proposal : Option ConsensusVal}
    {votes : List ConsensusVal} {tro : Bool} {F : Fast}
    (hr : F.ready votes = true) (hp : nid ∈ F.pingMsgs) :
    (F.castVote nid proposal votes tro).1.vote ≠ none := by
  unfold Fast.castVote
  split
  · next h0 =>
    rw [h0]
    simp
  · dsimp only
    split_ifs with h1 h2 h3
    · simp
    · split
      · split_ifs <;> simp
      · simp
    · split
      · split_ifs <;> simp
      · simp
    · simp [hr, (inNats_iff _ _).2 hp] at h3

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
  unfold Node.handleMsg
  split
  · exact .inl rfl
  · rcases Fast.recv_cases participants.length src p s.fast with heq |
        ⟨q, v, -, -, heq⟩ | ⟨bl, hbl, heq⟩ | ⟨b, q, -, -, heq⟩ | ⟨v, -, heq⟩ |
        ⟨idx, -, heq⟩ | ⟨bl, -, heq⟩ | ⟨bl, -, heq⟩ | ⟨S, -, heq⟩ | ⟨-, heq⟩ |
        ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨rfl, heq⟩ <;> rw [heq]
    · exact .inl rfl
    · exact .inl (Fast.recvInput_fields _ _ _).2.2.2.2.2.1
    · right
      cases p with
      | nil => simp [decodeBallot] at hbl
      | cons b q =>
        have hne5 : ¬ (b = 5 ∧ q = []) := by
          rintro ⟨rfl, rfl⟩; simp [decodeBallot] at hbl
        have hne250 : b ≠ 250 := by rintro rfl; simp [decodeBallot] at hbl
        have hne251 : b ≠ 251 := by rintro rfl; simp [decodeBallot] at hbl
        cases q with
        | nil =>
          have hb5 : b ≠ 5 := fun h => hne5 ⟨h, rfl⟩
          simp [Lock.recv, hb5, hne250, hne251, hbl]
        | cons _ _ =>
          simp [Lock.recv, hne250, hne251, hbl]
    · exact .inr rfl
    · exact .inl (hV _ _ _)
    · exact .inl rfl
    · exact .inl (hV _ _ _)
    · exact .inl (Fast.recvOwnRow_fields _ _ _).2.2.2.2.2.1
    · exact .inl rfl
    · exact .inl (Fast.recvVoteOwn_fields _ _).2.2.2.2.2.2.1
    · exact .inl rfl
    · exact .inl rfl
    · exact .inl (hV _ _ _)
    · exact .inl rfl
    · exact .inr rfl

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
  · exact hM _
  · split_ifs
    · split
      · exact hC _
      · exact h0
    · split
      · exact hM _
      · exact h0
    · split
      · exact hC _
      · exact h0

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.Lock.recv_candMsgs {n src : ℕ} {p : ByteString} {L : Lock} {e : ℕ × ConsensusVal}
    (h : e ∈ (L.recv n src p).candMsgs) :
    e ∈ L.candMsgs ∨
      (∃ q, src = e.1 ∧ p = 250 :: q ∧ ConsensusValSerial.decode q = some e.2) ∨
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
  · rw [hM] at h; exact .inl h
  · split_ifs at h with h250 h251
    · subst h250
      split at h
      · next v hv =>
        rcases hC _ h with h | rfl
        · exact .inl h
        · exact .inr (.inl ⟨_, rfl, rfl, hv⟩)
      · exact .inl h
    · split at h
      · rw [hM] at h; exact .inl h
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
    e ∈ L.markMsgs ∨ (src = e.1 ∧ p = [5] ∧ e.2 = none) ∨
      ∃ q v, src = e.1 ∧ p = 251 :: q ∧ ConsensusValSerial.decode q = some v ∧ e.2 = some v := by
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
  · rcases hM _ h with h | rfl
    · exact .inl h
    · exact .inr (.inl ⟨rfl, rfl, rfl⟩)
  · split_ifs at h with h250 h251
    · split at h
      · rw [hC] at h; exact .inl h
      · exact .inl h
    · subst h251
      split at h
      · next v hv =>
        rcases hM _ h with h | rfl
        · exact .inl h
        · exact .inr (.inr ⟨_, v, rfl, rfl, hv, rfl⟩)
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
  refine ⟨fun v => ?_, fun o => ?_⟩
  · have h1 : decodeActivated (encodeCand v) = none := rfl
    have h2 : (s.handleMsg (src, encodeCand v)).fast.lock = s.fast.lock.recvCand src v := by
      simp only [Node.handleMsg, h1]
      simp [encodeCand, Fast.recv, decodeVoteSome, decodeRow, decodeBallot, decodeAck, Lock.recv,
        ConsensusValSerial.decode_encode]
    rw [h2]
    exact hC v _
  · have h1 : decodeActivated (encodeMark o) = none := by
      cases o <;> rfl
    have h2 : (s.handleMsg (src, encodeMark o)).fast.lock = s.fast.lock.recvMark src o := by
      simp only [Node.handleMsg, h1]
      cases o <;> simp [encodeMark, Fast.recv, decodeVoteSome, decodeRow, decodeBallot, decodeAck,
        Lock.recv, ConsensusValSerial.decode_encode]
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
theorem _root_.Das.decodeVoteSome_of_ne {c : UInt8} {r : ByteString} (h1 : c ≠ 252)
    (h2 : ¬ c.toNat < 248 ∨ r.length ≠ 63) : decodeVoteSome (c :: r) = none := by
  simp only [decodeVoteSome, h1, ite_false]
  rcases h2 with h2 | h2
  · simp [h2]
  · simp [h2]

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
  cases bs with
  | nil => simp [valHead16]
  | cons b0 r =>
    cases r with
    | nil => simp [valHead16]
    | cons b1 _ =>
      have h0 : b0.toNat < 256 := b0.toNat_lt
      have h1 : b1.toNat < 256 := b1.toNat_lt
      simp only [valHead16]
      omega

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
  cases bs with
  | nil => simp at h
  | cons b0 r =>
    cases r with
    | nil => simp at h
    | cons b1 tail =>
      have h0 : b0.toNat < 256 := b0.toNat_lt
      have h1 : b1.toNat < 256 := b1.toNat_lt
      have hd : (b0.toNat * 256 + b1.toNat) / 256 = b0.toNat := by omega
      have hm : (b0.toNat * 256 + b1.toNat) % 256 = b1.toNat := by omega
      simp [rebuildVal64, valHead16, hd, hm]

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
private theorem decodeComb16ValsM_encodeComb16ValsM {m : ℕ} {l : List ConsensusVal} {rem : ℕ}
    {payload : ByteString} (h : encodeComb16ValsM m l = some (rem, payload)) :
    rem < m ∧ payload ≠ [] ∧ payload.length ≠ 63 ∧ decodeComb16ValsM m rem payload = some l := by
  unfold encodeComb16ValsM at h
  dsimp only at h
  split_ifs at h with hc hr
  cases h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hc hr
  obtain ⟨⟨⟨⟨hm, h1⟩, h40⟩, hsort⟩, hlen⟩ := hc
  obtain ⟨⟨hrlen, hrt⟩, hne63⟩ := hr
  have htlen := comb_tails_length l hlen
  set r := combRankRev l.length (combYs 0 l).reverse
  have hplen : (natToBytes256 (r / m) ++
      l.flatMap fun v => (ConsensusValSerial.encode v).drop 2).length =
      (natToBytes256 (r / m)).length + 62 * l.length := by
    rw [List.length_append, htlen]
  have hne_nil : natToBytes256 (r / m) ++
      l.flatMap (fun v => (ConsensusValSerial.encode v).drop 2) ≠ [] := by
    intro he
    have := congrArg List.length he
    rw [hplen, List.length_nil] at this
    omega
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
  refine ⟨Nat.mod_lt _ (by omega), hne_nil, hne63, ?_⟩
  unfold decodeComb16ValsM
  dsimp only
  have hne63' : decide ((natToBytes256 (r / m) ++ l.flatMap fun v => (ConsensusValSerial.encode v).drop 2).length ≠ 63) = true :=
    decide_eq_true hne63
  rw [hdiv, hmod, List.take_left, List.drop_left, hrt, Nat.div_add_mod,
    combUnrankRev_combRankRev hsd, List.reverse_reverse]
  simp only [hm, h1, h40, hne63', decide_true, Bool.and_self, ite_true]
  exact decodeCombTails_spec 0 l hlen

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.decodeCommitRow_encodeCommitRow (idx : ℕ) :
    decodeCommitRow (encodeCommitRow idx) = some idx := by
  unfold encodeCommitRow
  split_ifs with h0 h120
  · subst h0; rfl
  · simp [decodeCommitRow]; omega
  · have hnat := Serialize.decodeNat_encodeNat idx []
    rw [List.append_nil] at hnat
    simp [decodeCommitRow, hnat]

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.decodeActivated_encodeCommitRow (idx : ℕ) :
    decodeActivated (encodeCommitRow idx) = none := by
  unfold encodeCommitRow
  split_ifs with h0 h120
  · rfl
  · exact decodeActivated_of_ne (toUInt8_ne_const (by omega) (by simp; omega))
  · rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeVoteSome_encodeCommitRow (idx : ℕ) :
    decodeVoteSome (encodeCommitRow idx) = none := by
  unfold encodeCommitRow
  split_ifs with h0 h120
  · rfl
  · exact decodeVoteSome_of_ne (toUInt8_ne_const (by omega) (by simp; omega)) (.inr (by simp))
  · exact decodeVoteSome_of_ne (by decide) (.inl (by decide))

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeRow_encodeCommitRow (n idx : ℕ) :
    decodeRow n (encodeCommitRow idx) = none := by
  unfold encodeCommitRow
  split_ifs with h0 h120
  · rfl
  · have hto := toUInt8_toNat_of_lt (show 68 + idx < 256 by omega)
    have hne : (68 + idx).toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
    have h1 : ¬ (68 + idx).toUInt8.toNat < 27 := by omega
    have h2 : ¬ 189 ≤ (68 + idx).toUInt8.toNat := by omega
    simp only [decodeRow, hne, ite_false, List.isEmpty_nil, ite_true, h1, h2, decide_false,
      Bool.and_false, Bool.false_and, Bool.false_eq_true]
  · simp [decodeRow]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeOwnRow_encodeCommitRow (n idx : ℕ) :
    decodeOwnRow n (encodeCommitRow idx) = none := by
  unfold encodeCommitRow
  split_ifs with h0 h120
  · rfl
  · simp [decodeOwnRow]; omega
  · simp [decodeOwnRow]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeBallot_encodeCommitRow (n idx : ℕ) :
    decodeBallot n (encodeCommitRow idx) = none := by
  unfold encodeCommitRow
  split_ifs with h0 h120
  · rfl
  · have hto := toUInt8_toNat_of_lt (show 68 + idx < 256 by omega)
    have hne1 : (68 + idx).toUInt8 ≠ 249 := toUInt8_ne_const (by omega) (by simp; omega)
    have hne2 : (68 + idx).toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
    have h1 : ¬ 211 ≤ (68 + idx).toUInt8.toNat := by omega
    simp only [decodeBallot, hne1, hne2, ite_false, h1, decide_false, Bool.false_and, Bool.false_eq_true]
  · simp [decodeBallot]

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.decodeAck_encodeCommitRow (n idx : ℕ) :
    decodeAck n (encodeCommitRow idx) = none := by
  unfold encodeCommitRow
  split_ifs with h0 h120
  · rfl
  · have hto := toUInt8_toNat_of_lt (show 68 + idx < 256 by omega)
    have hne : (68 + idx).toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
    have h1 : ¬ (68 + idx).toUInt8.toNat < 69 := by omega
    simp only [decodeAck, hne, ite_false, h1, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true]
  · simp [decodeAck]

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.encodeCommitRow_ne_tag {idx : ℕ} {c : UInt8}
    (hc : c.toNat < 69 ∨ 189 ≤ c.toNat) : encodeCommitRow idx ≠ [c] := by
  unfold encodeCommitRow
  split_ifs with h0 h120
  · simp
  · have hne := toUInt8_ne_const (a := 68 + idx) (c := c) (by omega) (by omega)
    intro h; exact hne (List.cons.inj h).1
  · simp

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.encodeCommitRow_ne_high {idx : ℕ} {c : UInt8} {r : ByteString}
    (hc : c = 248 ∨ c = 249 ∨ c = 250 ∨ c = 251 ∨ c = 252) : encodeCommitRow idx ≠ c :: r := by
  unfold encodeCommitRow
  split_ifs with h0 h120
  · simp
  · have hne : (68 + idx).toUInt8 ≠ c :=
      toUInt8_ne_const (by omega) (by rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega)
    intro h; exact hne (List.cons.inj h).1
  · intro h
    have h1 := (List.cons.inj h).1
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact absurd h1 (by decide)

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeVoteSome_encodeVote_some (v : ConsensusVal) :
    decodeVoteSome (encodeVote (some v)) = some v := by
  simp only [encodeVote]
  cases he : ConsensusValSerial.encode v with
  | nil =>
    simp [decodeVoteSome, ← he, ConsensusValSerial.decode_encode]
  | cons b q =>
    dsimp only
    split_ifs with hb
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
      have hbne : b ≠ 252 := fun h => by rw [h] at hb; simp at hb
      simp only [decodeVoteSome, hbne, ite_false, hb.1, hb.2, decide_true, beq_self_eq_true,
        Bool.and_self, ite_true, ← he, ConsensusValSerial.decode_encode]
    · simp only [decodeVoteSome, ite_true, ← he, ConsensusValSerial.decode_encode]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeBallot_encodeBallot {n : ℕ} {b : Ballot} (h : b.1.length ≤ n) :
    decodeBallot n (encodeBallot b) = some b := by
  unfold encodeBallot
  by_cases he : b.1.isEmpty = true
  · simp only [he, ite_true]
    rcases b with ⟨S, v⟩
    cases S with
    | nil => simp [decodeBallot, ConsensusValSerial.decode_encode]
    | cons _ _ => simp at he
  · simp only [he, Bool.false_eq_true, ite_false]
    cases hp : packQuorum5 b.1 with
    | some idx =>
      dsimp only
      obtain ⟨hlt, heq, hlen⟩ := packQuorum5_spec hp
      have h5 : 5 ≤ n := by omega
      split_ifs with hcond hm
      · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
        have hto := toUInt8_toNat_of_lt (show 211 + idx < 256 by omega)
        have hne1 : (211 + idx).toUInt8 ≠ 249 := toUInt8_ne_const (by omega) (by simp; omega)
        have hne2 : (211 + idx).toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
        have hsub : (211 + idx).toUInt8.toNat - 211 = idx := by omega
        have hge : 211 ≤ (211 + idx).toUInt8.toNat := by omega
        have hlt2 : (211 + idx).toUInt8.toNat < 232 := by omega
        have hne63 : decide ((ConsensusValSerial.encode b.2).length ≠ 63) = true := decide_eq_true hcond.2
        simp only [decodeBallot, hne1, hne2, ite_false, hge, hlt2, h5, hcond.1, hne63,
          Bool.not_false, decide_true, Bool.and_self, ite_true, hsub, heq,
          ConsensusValSerial.decode_encode, Option.map_some]
      · have hS : nodesOfMask (maskOfNodes b.1) = b.1 := beq_iff_eq.mp hm
        have h253 : (253 : UInt8) ≠ 249 := by decide
        simp only [decodeBallot, h253, ite_false, ite_true, Serialize.decodeNat_encodeNat, Option.bind_some,
          hS, if_pos h, ConsensusValSerial.decode_encode, Option.map_some]
      · have h253 : (253 : UInt8) ≠ 249 := by decide
        simp only [decodeBallot, h253, ite_false, ite_true, Serialize.decodeNat_encodeNat, Option.bind_some,
          if_pos h, decodeNats_encodeNats, ConsensusValSerial.decode_encode, Option.map_some]
    | none =>
      dsimp only
      split_ifs with hm
      · have hS : nodesOfMask (maskOfNodes b.1) = b.1 := beq_iff_eq.mp hm
        have h253 : (253 : UInt8) ≠ 249 := by decide
        simp only [decodeBallot, h253, ite_false, ite_true, Serialize.decodeNat_encodeNat, Option.bind_some,
          hS, if_pos h, ConsensusValSerial.decode_encode, Option.map_some]
      · have h253 : (253 : UInt8) ≠ 249 := by decide
        simp only [decodeBallot, h253, ite_false, ite_true, Serialize.decodeNat_encodeNat, Option.bind_some,
          if_pos h, decodeNats_encodeNats, ConsensusValSerial.decode_encode, Option.map_some]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeRow_encodeBallot (n : ℕ) (b : Ballot) :
    decodeRow n (encodeBallot b) = none := by
  unfold encodeBallot
  by_cases he : b.1.isEmpty = true
  · simp [he, decodeRow]
  · simp only [he, Bool.false_eq_true, ite_false]
    cases hp : packQuorum5 b.1 with
    | some idx =>
      dsimp only
      obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
      split_ifs
      · have hto := toUInt8_toNat_of_lt (show 211 + idx < 256 by omega)
        have hne : (211 + idx).toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
        have h1 : ¬ (211 + idx).toUInt8.toNat < 27 := by omega
        have h2 : ¬ (211 + idx).toUInt8.toNat < 210 := by omega
        have h3 : ¬ (211 + idx).toUInt8.toNat < 147 := by omega
        simp only [decodeRow, hne, ite_false, h1, h2, h3, decide_false, Bool.and_false,
          Bool.false_and, Bool.false_eq_true, ite_self]
      · simp [decodeRow]
      · simp [decodeRow]
    | none => dsimp only; split_ifs <;> simp [decodeRow]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeOwnRow_encodeBallot (n : ℕ) (b : Ballot) :
    decodeOwnRow n (encodeBallot b) = none := by
  unfold encodeBallot
  by_cases he : b.1.isEmpty = true
  · simp [he, decodeOwnRow]
  · simp only [he, Bool.false_eq_true, ite_false]
    cases hp : packQuorum5 b.1 with
    | some idx =>
      dsimp only
      obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
      split_ifs
      · have hto := toUInt8_toNat_of_lt (show 211 + idx < 256 by omega)
        have h1 : ¬ (211 + idx).toUInt8.toNat < 48 := by omega
        have h2 : ¬ (211 + idx).toUInt8.toNat < 189 := by omega
        simp only [decodeOwnRow, h1, h2, decide_false, Bool.and_false, Bool.false_and,
          Bool.false_eq_true, ite_false, ite_self]
      · simp [decodeOwnRow]
      · simp [decodeOwnRow]
    | none => dsimp only; split_ifs <;> simp [decodeOwnRow]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeCommitRow_encodeBallot (b : Ballot) :
    decodeCommitRow (encodeBallot b) = none := by
  unfold encodeBallot
  by_cases he : b.1.isEmpty = true
  · simp only [he, ite_true]; cases ConsensusValSerial.encode b.2 <;> simp [decodeCommitRow]
  · simp only [he, Bool.false_eq_true, ite_false]
    cases hp : packQuorum5 b.1 with
    | some idx =>
      dsimp only
      obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
      split_ifs
      · have hto := toUInt8_toNat_of_lt (show 211 + idx < 256 by omega)
        have h1 : ¬ (211 + idx).toUInt8.toNat ≤ 188 := by omega
        have hne : (211 + idx).toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
        cases ConsensusValSerial.encode b.2 with
        | nil => simp only [decodeCommitRow, h1, decide_false, Bool.and_false, Bool.false_eq_true, ite_false]
        | cons _ _ => simp only [decodeCommitRow, hne, ite_false]
      · simp [decodeCommitRow]
      · simp [decodeCommitRow]
    | none => dsimp only; split_ifs <;> simp [decodeCommitRow]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeBallot_encodeRow (n : ℕ) (b : Row) :
    decodeBallot n (encodeRow b) = none := by
  unfold encodeRow
  cases b.2 with
  | full l =>
    dsimp only
    by_cases hempty : l.isEmpty = true
    · simp only [hempty, ite_true]
      cases hp : packQuorum5 b.1 with
      | some idx =>
        dsimp only
        obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
        have hto := toUInt8_toNat_of_lt (show 6 + idx < 256 by omega)
        have hne1 : (6 + idx).toUInt8 ≠ 249 := toUInt8_ne_const (by omega) (by simp; omega)
        have hne2 : (6 + idx).toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
        have hng : ¬ 211 ≤ (6 + idx).toUInt8.toNat := by omega
        simp only [decodeBallot, hne1, hne2, ite_false, hng, decide_false, Bool.false_and, Bool.false_eq_true]
      | none => dsimp only; split_ifs <;> simp [decodeBallot]
    · simp only [hempty, Bool.false_eq_true, ite_false]
      cases hp : packQuorum5 b.1 with
      | some idx =>
        obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
        cases hc : encodeComb16ValsM 7 l with
        | some p =>
          rcases p with ⟨rem, payload⟩
          have hrem := (decodeComb16ValsM_encodeComb16ValsM hc).1
          have hto := toUInt8_toNat_of_lt (show idx * 7 + rem < 256 by omega)
          have hne1 : (idx * 7 + rem).toUInt8 ≠ 249 := toUInt8_ne_const (by omega) (by simp; omega)
          have hne2 : (idx * 7 + rem).toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
          have hng : ¬ 211 ≤ (idx * 7 + rem).toUInt8.toNat := by omega
          simp only [decodeBallot, hne1, hne2, ite_false, hng, decide_false, Bool.false_and, Bool.false_eq_true]
        | none => split_ifs <;> simp [decodeBallot]
      | none => cases encodeComb16ValsM 7 l <;> split_ifs <;> simp [decodeBallot]
  | pref ps =>
    dsimp only
    cases hp : packQuorum5 b.1 with
    | some idx =>
      dsimp only
      obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
      split_ifs
      · have hto := toUInt8_toNat_of_lt (show 189 + idx < 256 by omega)
        have hne1 : (189 + idx).toUInt8 ≠ 249 := toUInt8_ne_const (by omega) (by simp; omega)
        have hne2 : (189 + idx).toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
        have hng : ¬ 211 ≤ (189 + idx).toUInt8.toNat := by omega
        simp only [decodeBallot, hne1, hne2, ite_false, hng, decide_false, Bool.false_and, Bool.false_eq_true]
      · simp [decodeBallot]
      · simp [decodeBallot]
    | none => dsimp only; split_ifs <;> simp [decodeBallot]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeOwnRow_encodeRow (n : ℕ) (b : Row) :
    decodeOwnRow n (encodeRow b) = none := by
  unfold encodeRow
  cases b.2 with
  | full l =>
    dsimp only
    by_cases hempty : l.isEmpty = true
    · simp only [hempty, ite_true]
      cases hp : packQuorum5 b.1 with
      | some idx =>
        dsimp only
        obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
        have hto := toUInt8_toNat_of_lt (show 6 + idx < 256 by omega)
        have hng : ¬ 27 ≤ (6 + idx).toUInt8.toNat := by omega
        simp only [decodeOwnRow, List.isEmpty_nil, ite_true, hng, decide_false, Bool.false_and,
          Bool.false_eq_true, ite_false]
      | none => dsimp only; split_ifs <;> simp [decodeOwnRow]
    · simp only [hempty, Bool.false_eq_true, ite_false]
      cases hp : packQuorum5 b.1 with
      | some idx =>
        obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
        cases hc : encodeComb16ValsM 7 l with
        | some p =>
          rcases p with ⟨rem, payload⟩
          obtain ⟨hrem, hne_p, -, -⟩ := decodeComb16ValsM_encodeComb16ValsM hc
          have hto := toUInt8_toNat_of_lt (show idx * 7 + rem < 256 by omega)
          have hemp : payload.isEmpty = false := by cases payload <;> simp_all
          have hng : ¬ 147 ≤ (idx * 7 + rem).toUInt8.toNat := by omega
          simp only [decodeOwnRow, hemp, Bool.false_eq_true, ite_false, hng, decide_false, Bool.false_and]
        | none => split_ifs <;> simp [decodeOwnRow]
      | none => cases encodeComb16ValsM 7 l <;> split_ifs <;> simp [decodeOwnRow]
  | pref ps =>
    dsimp only
    cases hp : packQuorum5 b.1 with
    | some idx =>
      dsimp only
      obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
      split_ifs
      · have hto := toUInt8_toNat_of_lt (show 189 + idx < 256 by omega)
        have h1 : ¬ (189 + idx).toUInt8.toNat < 48 := by omega
        have h2 : ¬ (189 + idx).toUInt8.toNat < 189 := by omega
        simp only [decodeOwnRow, h1, h2, decide_false, Bool.and_false, Bool.false_and,
          Bool.false_eq_true, ite_false, ite_self]
      · simp [decodeOwnRow]
      · simp [decodeOwnRow]
    | none => dsimp only; split_ifs <;> simp [decodeOwnRow]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeCommitRow_encodeRow (b : Row) :
    decodeCommitRow (encodeRow b) = none := by
  unfold encodeRow
  cases b.2 with
  | full l =>
    dsimp only
    by_cases hempty : l.isEmpty = true
    · simp only [hempty, ite_true]
      cases hp : packQuorum5 b.1 with
      | some idx =>
        dsimp only
        obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
        have hto := toUInt8_toNat_of_lt (show 6 + idx < 256 by omega)
        have h1 : ¬ 69 ≤ (6 + idx).toUInt8.toNat := by omega
        simp only [decodeCommitRow, h1, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]
      | none => dsimp only; split_ifs <;> simp [decodeCommitRow]
    · simp only [hempty, Bool.false_eq_true, ite_false]
      cases hp : packQuorum5 b.1 with
      | some idx =>
        obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
        cases hc : encodeComb16ValsM 7 l with
        | some p =>
          rcases p with ⟨rem, payload⟩
          obtain ⟨hrem, hne_p, -, -⟩ := decodeComb16ValsM_encodeComb16ValsM hc
          have hne : (idx * 7 + rem).toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
          cases payload with
          | nil => exact absurd rfl hne_p
          | cons _ _ => simp only [decodeCommitRow, hne, ite_false]
        | none => split_ifs <;> simp [decodeCommitRow]
      | none => cases encodeComb16ValsM 7 l <;> split_ifs <;> simp [decodeCommitRow]
  | pref ps =>
    dsimp only
    cases hp : packQuorum5 b.1 with
    | some idx =>
      dsimp only
      obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
      split_ifs
      · have hto := toUInt8_toNat_of_lt (show 189 + idx < 256 by omega)
        have h1 : ¬ (189 + idx).toUInt8.toNat ≤ 188 := by omega
        have hne : (189 + idx).toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
        cases ps.flatMap id with
        | nil => simp only [decodeCommitRow, h1, decide_false, Bool.and_false, Bool.false_eq_true, ite_false]
        | cons _ _ => simp only [decodeCommitRow, hne, ite_false]
      · simp [decodeCommitRow]
      · simp [decodeCommitRow]
    | none => dsimp only; split_ifs <;> simp [decodeCommitRow]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeActivated_encodeBallot (b : Ballot) :
    decodeActivated (encodeBallot b) = none := by
  unfold encodeBallot
  by_cases he : b.1.isEmpty = true
  · simp [he, decodeActivated]
  · simp only [he, Bool.false_eq_true, ite_false]
    cases hp : packQuorum5 b.1 with
    | some idx =>
      dsimp only
      obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
      split_ifs
      · exact decodeActivated_of_ne (toUInt8_ne_const (by omega) (by simp; omega))
      · simp [decodeActivated]
      · simp [decodeActivated]
    | none => dsimp only; split_ifs <;> simp [decodeActivated]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeActivated_encodeRow (b : Row) :
    decodeActivated (encodeRow b) = none := by
  unfold encodeRow
  cases b.2 with
  | full l =>
    dsimp only
    by_cases hempty : l.isEmpty = true
    · simp only [hempty, ite_true]
      cases hp : packQuorum5 b.1 with
      | some idx =>
        dsimp only
        obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
        exact decodeActivated_of_ne (toUInt8_ne_const (by omega) (by simp; omega))
      | none => dsimp only; split_ifs <;> simp [decodeActivated]
    · simp only [hempty, Bool.false_eq_true, ite_false]
      cases hp : packQuorum5 b.1 with
      | some idx =>
        obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
        cases hc : encodeComb16ValsM 7 l with
        | some p =>
          rcases p with ⟨rem, payload⟩
          have hrem := (decodeComb16ValsM_encodeComb16ValsM hc).1
          exact decodeActivated_of_ne (toUInt8_ne_const (by omega) (by simp; omega))
        | none => split_ifs <;> simp [decodeActivated]
      | none => cases encodeComb16ValsM 7 l <;> split_ifs <;> simp [decodeActivated]
  | pref ps =>
    dsimp only
    cases hp : packQuorum5 b.1 with
    | some idx =>
      dsimp only
      obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
      split_ifs
      · exact decodeActivated_of_ne (toUInt8_ne_const (by omega) (by simp; omega))
      · simp [decodeActivated]
      · simp [decodeActivated]
    | none => dsimp only; split_ifs <;> simp [decodeActivated]

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.decodeAck_encodeAck {n : ℕ} {S : List ℕ} (h : S.length ≤ n) :
    decodeAck n (encodeAck S) = some S := by
  unfold encodeAck
  cases hp : packQuorum5 S with
  | some idx =>
    obtain ⟨hlt, heq, hlen⟩ := packQuorum5_spec hp
    have h5 : 5 ≤ n := by omega
    have hto := toUInt8_toNat_of_lt (show 48 + idx < 256 by omega)
    have hne : (48 + idx).toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
    have hge : 48 ≤ (48 + idx).toUInt8.toNat := by omega
    have hlt2 : (48 + idx).toUInt8.toNat < 69 := by omega
    have hsub : (48 + idx).toUInt8.toNat - 48 = idx := by omega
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
    have hto := toUInt8_toNat_of_lt (show 48 + idx < 256 by omega)
    have hne : (48 + idx).toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
    have h1 : ¬ (48 + idx).toUInt8.toNat < 27 := by omega
    have h2 : ¬ 189 ≤ (48 + idx).toUInt8.toNat := by omega
    simp only [decodeRow, hne, ite_false, List.isEmpty_nil, ite_true, h1, h2, decide_false,
      Bool.and_false, Bool.false_and, Bool.false_eq_true]
  | none => split_ifs <;> simp [decodeRow]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeOwnRow_encodeAck (n : ℕ) (S : List ℕ) :
    decodeOwnRow n (encodeAck S) = none := by
  unfold encodeAck
  cases hp : packQuorum5 S with
  | some idx =>
    obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
    simp [decodeOwnRow]; omega
  | none => split_ifs <;> simp [decodeOwnRow]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeBallot_encodeAck (n : ℕ) (S : List ℕ) :
    decodeBallot n (encodeAck S) = none := by
  unfold encodeAck
  cases hp : packQuorum5 S with
  | some idx =>
    obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
    have hto := toUInt8_toNat_of_lt (show 48 + idx < 256 by omega)
    have hne1 : (48 + idx).toUInt8 ≠ 249 := toUInt8_ne_const (by omega) (by simp; omega)
    have hne2 : (48 + idx).toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
    have h1 : ¬ 211 ≤ (48 + idx).toUInt8.toNat := by omega
    simp only [decodeBallot, hne1, hne2, ite_false, h1, decide_false, Bool.false_and, Bool.false_eq_true]
  | none => split_ifs <;> simp [decodeBallot]

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.decodeCommitRow_encodeAck (S : List ℕ) :
    decodeCommitRow (encodeAck S) = none := by
  unfold encodeAck
  cases hp : packQuorum5 S with
  | some idx =>
    obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
    simp [decodeCommitRow]; omega
  | none => split_ifs <;> simp [decodeCommitRow]

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.decodeActivated_encodeAck (S : List ℕ) :
    decodeActivated (encodeAck S) = none := by
  unfold encodeAck
  cases hp : packQuorum5 S with
  | some idx =>
    obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
    exact decodeActivated_of_ne (toUInt8_ne_const (by omega) (by simp; omega))
  | none => split_ifs <;> simp [decodeActivated]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeAck_encodeRow (n : ℕ) (b : Row) :
    decodeAck n (encodeRow b) = none := by
  unfold encodeRow
  cases b.2 with
  | full l =>
    dsimp only
    by_cases hempty : l.isEmpty = true
    · simp only [hempty, ite_true]
      cases hp : packQuorum5 b.1 with
      | some idx =>
        obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
        have hto := toUInt8_toNat_of_lt (show 6 + idx < 256 by omega)
        have hne : (6 + idx).toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
        have hng : ¬ 48 ≤ (6 + idx).toUInt8.toNat := by omega
        simp only [decodeAck, hne, ite_false, hng, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true]
      | none => split_ifs <;> simp [decodeAck]
    · simp only [hempty, Bool.false_eq_true, ite_false]
      cases hp : packQuorum5 b.1 with
      | some idx =>
        obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
        cases hc : encodeComb16ValsM 7 l with
        | some p =>
          rcases p with ⟨rem, payload⟩
          obtain ⟨hrem, hne_p, -, -⟩ := decodeComb16ValsM_encodeComb16ValsM hc
          have hne : (idx * 7 + rem).toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
          have hemp : payload.isEmpty = false := by cases payload <;> simp_all
          simp only [decodeAck, hne, ite_false, hemp, Bool.false_and, Bool.false_eq_true]
        | none => split_ifs <;> simp [decodeAck]
      | none => cases encodeComb16ValsM 7 l <;> split_ifs <;> simp [decodeAck]
  | pref ps =>
    dsimp only
    cases hp : packQuorum5 b.1 with
    | some idx =>
      dsimp only
      obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
      split_ifs
      · have hto := toUInt8_toNat_of_lt (show 189 + idx < 256 by omega)
        have hne : (189 + idx).toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
        have hng : ¬ (189 + idx).toUInt8.toNat < 69 := by omega
        simp only [decodeAck, hne, ite_false, hng, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true]
      · simp [decodeAck]
      · simp [decodeAck]
    | none => dsimp only; split_ifs <;> simp [decodeAck]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeAck_encodeBallot (n : ℕ) (b : Ballot) :
    decodeAck n (encodeBallot b) = none := by
  unfold encodeBallot
  by_cases he : b.1.isEmpty = true
  · simp [he, decodeAck]
  · simp only [he, Bool.false_eq_true, ite_false]
    cases hp : packQuorum5 b.1 with
    | some idx =>
      dsimp only
      obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
      split_ifs
      · have hto := toUInt8_toNat_of_lt (show 211 + idx < 256 by omega)
        have hne : (211 + idx).toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
        have hng : ¬ (211 + idx).toUInt8.toNat < 69 := by omega
        simp only [decodeAck, hne, ite_false, hng, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true]
      · simp [decodeAck]
      · simp [decodeAck]
    | none => dsimp only; split_ifs <;> simp [decodeAck]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
private theorem flatMap_id_prefWidth_ne_63 {ps : List ByteString}
    (h : ps.all (fun p => p.length == prefWidth) = true) :
    (ps.flatMap id).length ≠ 63 := by
  have hfl : ∀ (xs : List ByteString), (∀ p ∈ xs, p.length = prefWidth) →
      (xs.flatMap id).length = xs.length * prefWidth := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons a l ih =>
      intro hl
      simp only [List.flatMap_cons, id_eq, List.length_append, List.length_cons,
        hl a List.mem_cons_self, ih (fun p hp => hl p (List.mem_cons_of_mem a hp)),
        Nat.add_mul, Nat.one_mul]
      omega
  rw [hfl ps (fun p hp => beq_iff_eq.mp (List.all_eq_true.mp h p hp))]
  simp only [prefWidth]
  omega

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeVoteSome_encodeRow (b : Row) :
    decodeVoteSome (encodeRow b) = none := by
  unfold encodeRow
  cases b.2 with
  | full l =>
    dsimp only
    by_cases hempty : l.isEmpty = true
    · simp only [hempty, ite_true]
      cases hp : packQuorum5 b.1 with
      | some idx =>
        dsimp only
        obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
        exact decodeVoteSome_of_ne (toUInt8_ne_const (by omega) (by simp; omega)) (.inr (by simp))
      | none => dsimp only; split_ifs <;> simp [decodeVoteSome]
    · simp only [hempty, Bool.false_eq_true, ite_false]
      cases hp : packQuorum5 b.1 with
      | some idx =>
        obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
        cases hc : encodeComb16ValsM 7 l with
        | some p =>
          rcases p with ⟨rem, payload⟩
          obtain ⟨hrem, -, hne63, -⟩ := decodeComb16ValsM_encodeComb16ValsM hc
          exact decodeVoteSome_of_ne (toUInt8_ne_const (by omega) (by simp; omega)) (.inr hne63)
        | none => split_ifs <;> simp [decodeVoteSome]
      | none => cases encodeComb16ValsM 7 l <;> split_ifs <;> simp [decodeVoteSome]
  | pref ps =>
    dsimp only
    cases hp : packQuorum5 b.1 with
    | some idx =>
      dsimp only
      obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
      split_ifs with hall
      · exact decodeVoteSome_of_ne (toUInt8_ne_const (by omega) (by simp; omega))
          (.inr (flatMap_id_prefWidth_ne_63 hall))
      · simp [decodeVoteSome]
      · simp [decodeVoteSome]
    | none => dsimp only; split_ifs <;> simp [decodeVoteSome]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeVoteSome_encodeBallot (b : Ballot) :
    decodeVoteSome (encodeBallot b) = none := by
  unfold encodeBallot
  by_cases he : b.1.isEmpty = true
  · simp only [he, ite_true]
    exact decodeVoteSome_of_ne (by decide) (.inl (by decide))
  · simp only [he, Bool.false_eq_true, ite_false]
    cases hp : packQuorum5 b.1 with
    | some idx =>
      dsimp only
      obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
      split_ifs with hcond
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact decodeVoteSome_of_ne (toUInt8_ne_const (by omega) (by simp; omega)) (.inr hcond.2)
      · simp [decodeVoteSome]
      · simp [decodeVoteSome]
    | none => dsimp only; split_ifs <;> simp [decodeVoteSome]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeVoteSome_encodeAck (S : List ℕ) :
    decodeVoteSome (encodeAck S) = none := by
  unfold encodeAck
  cases hp : packQuorum5 S with
  | some idx =>
    obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
    exact decodeVoteSome_of_ne (toUInt8_ne_const (by omega) (by simp; omega)) (.inr (by simp))
  | none => split_ifs <;> rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeRow_encodeVote (n : ℕ) (o : Option ConsensusVal) :
    decodeRow n (encodeVote o) = none := by
  cases o with
  | none => rfl
  | some v =>
    simp only [encodeVote]
    cases ConsensusValSerial.encode v with
    | nil => rfl
    | cons b q =>
      dsimp only
      split_ifs with hb
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
        have hne : b ≠ 253 := fun hc => by rw [hc] at hb; simp at hb
        have hemp : q.isEmpty = false := by cases q <;> simp_all
        have hmod : ¬ q.length % prefWidth = 0 := by rw [hb.2]; decide
        have h63 : decide (q.length ≠ 63) = false := by rw [hb.2]; decide
        simp only [decodeRow, hne, ite_false, hemp, Bool.false_eq_true, decodeComb16ValsM, h63,
          decide_false, Bool.and_false, Option.map_none, hmod, ite_self]
      · simp [decodeRow]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeOwnRow_encodeVote (n : ℕ) (o : Option ConsensusVal) :
    decodeOwnRow n (encodeVote o) = none := by
  cases o with
  | none => rfl
  | some v =>
    simp only [encodeVote]
    cases ConsensusValSerial.encode v with
    | nil => rfl
    | cons b q =>
      dsimp only
      split_ifs with hb
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
        have hemp : q.isEmpty = false := by cases q <;> simp_all
        simp [decodeOwnRow, hemp, decodeComb16ValsM, hb.2]
      · simp [decodeOwnRow]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeBallot_encodeVote (n : ℕ) (o : Option ConsensusVal) :
    decodeBallot n (encodeVote o) = none := by
  cases o with
  | none => rfl
  | some v =>
    simp only [encodeVote]
    cases ConsensusValSerial.encode v with
    | nil => rfl
    | cons b q =>
      dsimp only
      split_ifs with hb
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
        have hne1 : b ≠ 249 := fun hc => by rw [hc] at hb; simp at hb
        have hne2 : b ≠ 253 := fun hc => by rw [hc] at hb; simp at hb
        simp [decodeBallot, hne1, hne2, hb.2]
      · simp [decodeBallot]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeAck_encodeVote (n : ℕ) (o : Option ConsensusVal) :
    decodeAck n (encodeVote o) = none := by
  cases o with
  | none => rfl
  | some v =>
    simp only [encodeVote]
    cases ConsensusValSerial.encode v with
    | nil => rfl
    | cons b q =>
      dsimp only
      split_ifs with hb
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
        have hne : b ≠ 253 := fun hc => by rw [hc] at hb; simp at hb
        have hemp : q.isEmpty = false := by cases q <;> simp_all
        simp [decodeAck, hne, hemp]
      · simp [decodeAck]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeCommitRow_encodeVote (o : Option ConsensusVal) :
    decodeCommitRow (encodeVote o) = none := by
  cases o with
  | none => rfl
  | some v =>
    simp only [encodeVote]
    cases ConsensusValSerial.encode v with
    | nil => rfl
    | cons b q =>
      dsimp only
      split_ifs with hb
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
        have hne : b ≠ 253 := fun hc => by rw [hc] at hb; simp at hb
        cases q with
        | nil => simp at hb
        | cons _ _ => simp [decodeCommitRow, hne]
      · simp [decodeCommitRow]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.encodeVote_ne_single {o : Option ConsensusVal} {c : UInt8}
    (h1 : c ≠ 3) (h2 : c ≠ 252) : encodeVote o ≠ [c] := by
  cases o with
  | none => intro h; simp [encodeVote] at h; exact h1 h.symm
  | some v =>
    simp only [encodeVote]
    cases ConsensusValSerial.encode v with
    | nil => intro h; simp at h; exact h2 h.symm
    | cons b r =>
      dsimp only
      split_ifs with hb
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
        intro h; have := (List.cons.inj h).2; rw [this] at hb; simp at hb
      · simp

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.encodeVote_ne_high {o : Option ConsensusVal} {c : UInt8} {q : ByteString}
    (hc : c = 248 ∨ c = 249 ∨ c = 250 ∨ c = 251 ∨ c = 253) : encodeVote o ≠ c :: q := by
  cases o with
  | none =>
    intro h; simp [encodeVote] at h
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact absurd h.1 (by decide)
  | some v =>
    simp only [encodeVote]
    cases ConsensusValSerial.encode v with
    | nil =>
      intro h; simp at h
      rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact absurd h.1 (by decide)
    | cons b r =>
      dsimp only
      split_ifs with hb
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
        intro h
        have h1 := (List.cons.inj h).1
        rw [h1] at hb
        rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp at hb
      · intro h
        have h1 := (List.cons.inj h).1
        rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact absurd h1 (by decide)

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.encodeRow_ne_single {b : Row} {c : UInt8}
    (h1 : c.toNat < 6 ∨ 27 ≤ c.toNat) (h2 : c.toNat < 189 ∨ 210 ≤ c.toNat) :
    encodeRow b ≠ [c] := by
  unfold encodeRow
  cases b.2 with
  | full l =>
    dsimp only
    by_cases hempty : l.isEmpty = true
    · simp only [hempty, ite_true]
      cases hp : packQuorum5 b.1 with
      | some idx =>
        dsimp only
        obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
        have hne := toUInt8_ne_const (a := 6 + idx) (c := c) (by omega) (by omega)
        intro h; exact hne (List.cons.inj h).1
      | none => dsimp only; split_ifs <;> simp
    · simp only [hempty, Bool.false_eq_true, ite_false]
      cases hp : packQuorum5 b.1 with
      | some idx =>
        obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
        cases hc : encodeComb16ValsM 7 l with
        | some p =>
          rcases p with ⟨rem, payload⟩
          have hne_p := (decodeComb16ValsM_encodeComb16ValsM hc).2.1
          intro h; exact hne_p (List.cons.inj h).2
        | none => split_ifs <;> simp
      | none => cases encodeComb16ValsM 7 l <;> split_ifs <;> simp
  | pref ps =>
    dsimp only
    cases hp : packQuorum5 b.1 with
    | some idx =>
      dsimp only
      obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
      split_ifs
      · have hne := toUInt8_ne_const (a := 189 + idx) (c := c) (by omega) (by omega)
        intro h; exact hne (List.cons.inj h).1
      · simp
      · simp
    | none => dsimp only; split_ifs <;> simp

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.encodeRow_ne_high {b : Row} {c : UInt8} {q : ByteString}
    (hc : c = 248 ∨ c = 249 ∨ c = 250 ∨ c = 251 ∨ c = 252) : encodeRow b ≠ c :: q := by
  unfold encodeRow
  cases b.2 with
  | full l =>
    dsimp only
    by_cases hempty : l.isEmpty = true
    · simp only [hempty, ite_true]
      cases hp : packQuorum5 b.1 with
      | some idx =>
        dsimp only
        obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
        have hne : (6 + idx).toUInt8 ≠ c := toUInt8_ne_const (by omega) (by rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega)
        intro h; exact hne (List.cons.inj h).1
      | none =>
        dsimp only
        split_ifs <;> (intro h; have h1 := (List.cons.inj h).1; rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact absurd h1 (by decide))
    · simp only [hempty, Bool.false_eq_true, ite_false]
      cases hp : packQuorum5 b.1 with
      | some idx =>
        obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
        cases hc' : encodeComb16ValsM 7 l with
        | some p =>
          rcases p with ⟨rem, payload⟩
          have hrem := (decodeComb16ValsM_encodeComb16ValsM hc').1
          have hne : (idx * 7 + rem).toUInt8 ≠ c := toUInt8_ne_const (by omega) (by rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega)
          intro h; exact hne (List.cons.inj h).1
        | none =>
          split_ifs <;> (intro h; have h1 := (List.cons.inj h).1; rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact absurd h1 (by decide))
      | none =>
        cases encodeComb16ValsM 7 l <;>
        · split_ifs <;> (intro h; have h1 := (List.cons.inj h).1; rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact absurd h1 (by decide))
  | pref ps =>
    dsimp only
    cases hp : packQuorum5 b.1 with
    | some idx =>
      dsimp only
      obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
      split_ifs
      · have hne : (189 + idx).toUInt8 ≠ c := toUInt8_ne_const (by omega) (by rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega)
        intro h; exact hne (List.cons.inj h).1
      · intro h; have h1 := (List.cons.inj h).1; rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact absurd h1 (by decide)
      · intro h; have h1 := (List.cons.inj h).1; rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact absurd h1 (by decide)
    | none =>
      dsimp only
      split_ifs <;> (intro h; have h1 := (List.cons.inj h).1; rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact absurd h1 (by decide))

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.encodeBallot_ne_single {b : Ballot} {c : UInt8}
    (hc : c.toNat < 211 ∨ (232 ≤ c.toNat ∧ c ≠ 249)) : encodeBallot b ≠ [c] := by
  unfold encodeBallot
  by_cases he : b.1.isEmpty = true
  · simp only [he, ite_true]
    intro h
    have h1 := (List.cons.inj h).1
    rcases hc with hlt | ⟨_, hne⟩
    · rw [← h1] at hlt; simp at hlt
    · exact hne h1.symm
  · simp only [he, Bool.false_eq_true, ite_false]
    cases hp : packQuorum5 b.1 with
    | some idx =>
      dsimp only
      obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
      split_ifs
      · have hne := toUInt8_ne_const (a := 211 + idx) (c := c) (by omega) (by rcases hc with hlt' | ⟨hge', _⟩ <;> omega)
        intro h; exact hne (List.cons.inj h).1
      · simp
      · simp
    | none => dsimp only; split_ifs <;> simp

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.encodeBallot_ne_high {b : Ballot} {c : UInt8} {q : ByteString}
    (hc : c = 248 ∨ c = 250 ∨ c = 251 ∨ c = 252) : encodeBallot b ≠ c :: q := by
  unfold encodeBallot
  by_cases he : b.1.isEmpty = true
  · simp only [he, ite_true]
    intro h; have h1 := (List.cons.inj h).1; rcases hc with rfl | rfl | rfl | rfl <;> exact absurd h1 (by decide)
  · simp only [he, Bool.false_eq_true, ite_false]
    cases hp : packQuorum5 b.1 with
    | some idx =>
      dsimp only
      obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
      split_ifs
      · have hne : (211 + idx).toUInt8 ≠ c := toUInt8_ne_const (by omega) (by rcases hc with rfl | rfl | rfl | rfl <;> simp <;> omega)
        intro h; exact hne (List.cons.inj h).1
      · intro h; have h1 := (List.cons.inj h).1; rcases hc with rfl | rfl | rfl | rfl <;> exact absurd h1 (by decide)
      · intro h; have h1 := (List.cons.inj h).1; rcases hc with rfl | rfl | rfl | rfl <;> exact absurd h1 (by decide)
    | none =>
      dsimp only
      split_ifs <;> (intro h; have h1 := (List.cons.inj h).1; rcases hc with rfl | rfl | rfl | rfl <;> exact absurd h1 (by decide))

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.encodeAck_ne_single {S : List ℕ} {c : UInt8}
    (hc : c.toNat < 48 ∨ 69 ≤ c.toNat) : encodeAck S ≠ [c] := by
  unfold encodeAck
  cases hp : packQuorum5 S with
  | some idx =>
    obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
    have hne := toUInt8_ne_const (a := 48 + idx) (c := c) (by omega) (by omega)
    intro h; exact hne (List.cons.inj h).1
  | none => split_ifs <;> simp

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.encodeAck_ne_high {S : List ℕ} {c : UInt8} {q : ByteString}
    (hc : c = 248 ∨ c = 249 ∨ c = 250 ∨ c = 251 ∨ c = 252) : encodeAck S ≠ c :: q := by
  unfold encodeAck
  cases hp : packQuorum5 S with
  | some idx =>
    obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
    have hne : (48 + idx).toUInt8 ≠ c := toUInt8_ne_const (by omega) (by rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega)
    intro h; exact hne (List.cons.inj h).1
  | none =>
    split_ifs <;> (intro h; have h1 := (List.cons.inj h).1; rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact absurd h1 (by decide))

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.encodeCastOwn_ne_single {S : List ℕ} {v : ConsensusVal} {L : List ConsensusVal}
    {c : UInt8} (h1 : c.toNat < 6 ∨ 48 ≤ c.toNat) (h2 : c.toNat < 189 ∨ 210 ≤ c.toNat) :
    encodeCastOwn S v L ≠ [c] := by
  unfold encodeCastOwn
  cases hp : packQuorum5 S with
  | none => exact encodeRow_ne_single (by omega) h2
  | some idx =>
    obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
    split_ifs
    · have hne := toUInt8_ne_const (a := 27 + idx) (c := c) (by omega) (by omega)
      intro h; exact hne (List.cons.inj h).1
    · cases hc : encodeComb16ValsM 2 L with
      | some p =>
        have hne_p := (decodeComb16ValsM_encodeComb16ValsM hc).2.1
        intro h; exact hne_p (List.cons.inj h).2
      | none => exact encodeRow_ne_single (by omega) h2

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.encodeCastOwn_ne_high {S : List ℕ} {v : ConsensusVal} {L : List ConsensusVal}
    {c : UInt8} {q : ByteString} (hc : c = 248 ∨ c = 249 ∨ c = 250 ∨ c = 251 ∨ c = 252) :
    encodeCastOwn S v L ≠ c :: q := by
  unfold encodeCastOwn
  cases hp : packQuorum5 S with
  | none => exact encodeRow_ne_high hc
  | some idx =>
    obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
    split_ifs
    · have hne : (27 + idx).toUInt8 ≠ c := toUInt8_ne_const (by omega) (by rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega)
      intro h; exact hne (List.cons.inj h).1
    · cases hc' : encodeComb16ValsM 2 L with
      | some p =>
        rcases p with ⟨rem, payload⟩
        have hrem := (decodeComb16ValsM_encodeComb16ValsM hc').1
        have hne : (147 + idx * 2 + rem).toUInt8 ≠ c := toUInt8_ne_const (by omega) (by rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega)
        intro h; exact hne (List.cons.inj h).1
      | none => exact encodeRow_ne_high hc

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeActivated_encodeCastOwn (S : List ℕ) (v : ConsensusVal)
    (L : List ConsensusVal) : decodeActivated (encodeCastOwn S v L) = none := by
  unfold encodeCastOwn
  cases hp : packQuorum5 S with
  | none => exact decodeActivated_encodeRow _
  | some idx =>
    obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
    split_ifs
    · exact decodeActivated_of_ne (toUInt8_ne_const (by omega) (by simp; omega))
    · cases hc : encodeComb16ValsM 2 L with
      | none => exact decodeActivated_encodeRow _
      | some p =>
        rcases p with ⟨rem, payload⟩
        have hrem := (decodeComb16ValsM_encodeComb16ValsM hc).1
        exact decodeActivated_of_ne (toUInt8_ne_const (by omega) (by simp; omega))

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeVoteSome_encodeCastOwn (S : List ℕ) (v : ConsensusVal)
    (L : List ConsensusVal) : decodeVoteSome (encodeCastOwn S v L) = none := by
  unfold encodeCastOwn
  cases hp : packQuorum5 S with
  | none => exact decodeVoteSome_encodeRow _
  | some idx =>
    obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
    split_ifs
    · exact decodeVoteSome_of_ne (toUInt8_ne_const (by omega) (by simp; omega)) (.inr (by simp))
    · cases hc : encodeComb16ValsM 2 L with
      | none => exact decodeVoteSome_encodeRow _
      | some p =>
        rcases p with ⟨rem, payload⟩
        obtain ⟨hrem, -, hne63, -⟩ := decodeComb16ValsM_encodeComb16ValsM hc
        exact decodeVoteSome_of_ne (toUInt8_ne_const (by omega) (by simp; omega)) (.inr hne63)

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeBallot_encodeCastOwn (n : ℕ) (S : List ℕ) (v : ConsensusVal)
    (L : List ConsensusVal) : decodeBallot n (encodeCastOwn S v L) = none := by
  unfold encodeCastOwn
  cases hp : packQuorum5 S with
  | none => exact decodeBallot_encodeRow n _
  | some idx =>
    obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
    split_ifs
    · have hto := toUInt8_toNat_of_lt (show 27 + idx < 256 by omega)
      have hne1 : (27 + idx).toUInt8 ≠ 249 := toUInt8_ne_const (by omega) (by simp; omega)
      have hne2 : (27 + idx).toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
      have hng : ¬ 211 ≤ (27 + idx).toUInt8.toNat := by omega
      simp only [decodeBallot, hne1, hne2, ite_false, hng, decide_false, Bool.false_and, Bool.false_eq_true]
    · cases hc : encodeComb16ValsM 2 L with
      | none => exact decodeBallot_encodeRow n _
      | some p =>
        rcases p with ⟨rem, payload⟩
        have hrem := (decodeComb16ValsM_encodeComb16ValsM hc).1
        have hto := toUInt8_toNat_of_lt (show 147 + idx * 2 + rem < 256 by omega)
        have hne1 : (147 + idx * 2 + rem).toUInt8 ≠ 249 := toUInt8_ne_const (by omega) (by simp; omega)
        have hne2 : (147 + idx * 2 + rem).toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
        have hng : ¬ 211 ≤ (147 + idx * 2 + rem).toUInt8.toNat := by omega
        simp only [decodeBallot, hne1, hne2, ite_false, hng, decide_false, Bool.false_and, Bool.false_eq_true]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeAck_encodeCastOwn (n : ℕ) (S : List ℕ) (v : ConsensusVal)
    (L : List ConsensusVal) : decodeAck n (encodeCastOwn S v L) = none := by
  unfold encodeCastOwn
  cases hp : packQuorum5 S with
  | none => exact decodeAck_encodeRow n _
  | some idx =>
    obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
    split_ifs
    · have hto := toUInt8_toNat_of_lt (show 27 + idx < 256 by omega)
      have hne : (27 + idx).toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
      have hng : ¬ 48 ≤ (27 + idx).toUInt8.toNat := by omega
      simp only [decodeAck, hne, ite_false, hng, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true]
    · cases hc : encodeComb16ValsM 2 L with
      | none => exact decodeAck_encodeRow n _
      | some p =>
        rcases p with ⟨rem, payload⟩
        obtain ⟨hrem, hne_p, -, -⟩ := decodeComb16ValsM_encodeComb16ValsM hc
        have hne : (147 + idx * 2 + rem).toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
        have hemp : payload.isEmpty = false := by cases payload <;> simp_all
        simp only [decodeAck, hne, ite_false, hemp, Bool.false_and, Bool.false_eq_true]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeCommitRow_encodeCastOwn (S : List ℕ) (v : ConsensusVal)
    (L : List ConsensusVal) : decodeCommitRow (encodeCastOwn S v L) = none := by
  unfold encodeCastOwn
  cases hp : packQuorum5 S with
  | none => exact decodeCommitRow_encodeRow _
  | some idx =>
    obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
    split_ifs
    · have hto := toUInt8_toNat_of_lt (show 27 + idx < 256 by omega)
      have hng : ¬ 69 ≤ (27 + idx).toUInt8.toNat := by omega
      simp only [decodeCommitRow, hng, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]
    · cases hc : encodeComb16ValsM 2 L with
      | none => exact decodeCommitRow_encodeRow _
      | some p =>
        rcases p with ⟨rem, payload⟩
        obtain ⟨hrem, hne_p, -, -⟩ := decodeComb16ValsM_encodeComb16ValsM hc
        have hne : (147 + idx * 2 + rem).toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
        cases payload with
        | nil => exact absurd rfl hne_p
        | cons _ _ => simp only [decodeCommitRow, hne, ite_false]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeOwnRow_length {n : ℕ} {p : ByteString} {b : FullRow}
    (h : decodeOwnRow n p = some b) : b.1.length ≤ n := by
  unfold decodeOwnRow at h
  cases p with
  | nil => cases h
  | cons tag r =>
    simp only at h
    split_ifs at h with h1 h2 h3
    · have hb := Option.some.inj h
      subst hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      rw [unpackQuorum5_len (by omega)]
      exact h2.2
    · obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.1 h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
      rw [unpackQuorum5_len (by omega)]
      exact h3.2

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
    by_cases hempty : l.isEmpty = true
    · simp only [hempty, ite_true]
      cases l with
      | cons _ _ => simp at hempty
      | nil =>
        cases hp : packQuorum5 S with
        | some idx =>
          dsimp only
          obtain ⟨hlt, heq, hlen⟩ := packQuorum5_spec hp
          have h5 : 5 ≤ n := by omega
          have hto := toUInt8_toNat_of_lt (show 6 + idx < 256 by omega)
          have hne : (6 + idx).toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
          have hge : 6 ≤ (6 + idx).toUInt8.toNat := by omega
          have hlt2 : (6 + idx).toUInt8.toNat < 27 := by omega
          have hsub : (6 + idx).toUInt8.toNat - 6 = idx := by omega
          simp only [decodeRow, hne, ite_false, List.isEmpty_nil, hge, hlt2, h5, decide_true,
            Bool.and_self, ite_true, hsub, heq]
        | none =>
          dsimp only
          split_ifs with hm
          · have hS : nodesOfMask (maskOfNodes S) = S := beq_iff_eq.mp hm
            have hnat := Serialize.decodeNat_encodeNat (maskOfNodes S) []
            rw [List.append_nil] at hnat
            simp [decodeRow, hnat, hS, h]
          · have h1 : (0 : ℕ) ≤ (Serialize.encodeNat S.length ++ (encodeNats S ++ encodeRowValues [])).length :=
              Nat.zero_le _
            simp only [decodeRow, ite_true, Serialize.decodeNat_encodeNat, Option.bind_some,
              if_pos h, decodeNats_encodeNats, rowValues_decode_encode [] h1, Option.map_some]
    · simp only [hempty, Bool.false_eq_true, ite_false]
      cases hp : packQuorum5 S with
      | some idx =>
        obtain ⟨hlt, heq, hlen⟩ := packQuorum5_spec hp
        cases hc : encodeComb16ValsM 7 l with
        | some p =>
          rcases p with ⟨rem, payload⟩
          obtain ⟨hrem, hne_p, -, hdec⟩ := decodeComb16ValsM_encodeComb16ValsM hc
          have h5 : 5 ≤ n := by omega
          have hto := toUInt8_toNat_of_lt (show idx * 7 + rem < 256 by omega)
          have hne : (idx * 7 + rem).toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
          have hemp : payload.isEmpty = false := by cases payload <;> simp_all
          have hlt2 : (idx * 7 + rem).toUInt8.toNat < 147 := by omega
          have hdiv : (idx * 7 + rem).toUInt8.toNat / 7 = idx := by omega
          have hmod : (idx * 7 + rem).toUInt8.toNat % 7 = rem := by omega
          simp only [decodeRow, hne, ite_false, hemp, Bool.false_eq_true, hlt2, h5, decide_true,
            Bool.and_self, ite_true, hdiv, hmod, heq, hdec, Option.map_some]
        | none =>
          split_ifs with hm
          · have hS : nodesOfMask (maskOfNodes S) = S := beq_iff_eq.mp hm
            have h1 : l.length ≤ (Serialize.encodeNat (maskOfNodes S) ++ encodeRowValues l).length := by
              have := rowValues_length_le l; simp only [List.length_append]; omega
            simp only [decodeRow, ite_true, Serialize.decodeNat_encodeNat, Option.bind_some, hS,
              if_pos h, rowValues_decode_encode l h1, Option.map_some]
          · have h1 : l.length ≤ (Serialize.encodeNat S.length ++ (encodeNats S ++ encodeRowValues l)).length := by
              have := rowValues_length_le l; simp only [List.length_append]; omega
            simp only [decodeRow, ite_true, Serialize.decodeNat_encodeNat, Option.bind_some, if_pos h,
              decodeNats_encodeNats, rowValues_decode_encode l h1, Option.map_some]
      | none =>
        cases encodeComb16ValsM 7 l <;>
        · split_ifs with hm
          · have hS : nodesOfMask (maskOfNodes S) = S := beq_iff_eq.mp hm
            have h1 : l.length ≤ (Serialize.encodeNat (maskOfNodes S) ++ encodeRowValues l).length := by
              have := rowValues_length_le l; simp only [List.length_append]; omega
            simp only [decodeRow, ite_true, Serialize.decodeNat_encodeNat, Option.bind_some, hS,
              if_pos h, rowValues_decode_encode l h1, Option.map_some]
          · have h1 : l.length ≤ (Serialize.encodeNat S.length ++ (encodeNats S ++ encodeRowValues l)).length := by
              have := rowValues_length_le l; simp only [List.length_append]; omega
            simp only [decodeRow, ite_true, Serialize.decodeNat_encodeNat, Option.bind_some, if_pos h,
              decodeNats_encodeNats, rowValues_decode_encode l h1, Option.map_some]
  | pref ps =>
    dsimp only
    cases hp : packQuorum5 S with
    | some idx =>
      dsimp only
      obtain ⟨hlt, heq, hlen⟩ := packQuorum5_spec hp
      have h5 : 5 ≤ n := by omega
      split_ifs with hall hm
      · have hlenP : ∀ p ∈ ps, p.length = prefWidth := fun p hp =>
          beq_iff_eq.mp (List.all_eq_true.mp hall p hp)
        have hfl := flatMap_id_fixed_length hlenP
        have hpos : 0 < prefWidth := by decide
        have hto := toUInt8_toNat_of_lt (show 189 + idx < 256 by omega)
        have hne : (189 + idx).toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
        have hge : 189 ≤ (189 + idx).toUInt8.toNat := by omega
        have hlt2 : (189 + idx).toUInt8.toNat < 210 := by omega
        have hnot27 : ¬ (189 + idx).toUInt8.toNat < 27 := by omega
        have hnot147 : ¬ (189 + idx).toUInt8.toNat < 147 := by omega
        have hsub : (189 + idx).toUInt8.toNat - 189 = idx := by omega
        cases hps : ps with
        | nil =>
          simp only [List.flatMap_nil, decodeRow, hne, ite_false, List.isEmpty_nil, hnot27,
            decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, hge, hlt2, h5,
            decide_true, Bool.and_self, ite_true, hsub, heq]
        | cons p0 ps' =>
          have hne_flat : (ps.flatMap id).isEmpty = false := by
            cases hfm : ps.flatMap id with
            | nil =>
              have h0 := congrArg List.length hfm
              rw [hfl, hps] at h0
              simp only [List.length_cons, List.length_nil, prefWidth] at h0
              omega
            | cons _ _ => rfl
          have hmod : (ps.flatMap id).length % prefWidth = 0 := by rw [hfl]; exact Nat.mul_mod_right _ _
          have hdiv : (ps.flatMap id).length / prefWidth = ps.length := by rw [hfl]; exact Nat.mul_div_right _ hpos
          rw [← hps]
          simp only [decodeRow, hne, ite_false, hne_flat, Bool.false_eq_true, hnot147, decide_false,
            Bool.false_and, hge, hlt2, h5, hmod, decide_true, Bool.and_self, ite_true, hdiv, hsub,
            heq, splitFixed_flatMap_id hlenP]
      · have hS : nodesOfMask (maskOfNodes S) = S := beq_iff_eq.mp hm
        simp only [decodeRow, ite_true, Serialize.decodeNat_encodeNat, Option.bind_some, hS,
          if_pos h, decodePrefixes_encodePrefixes, Option.map_some]
      · simp only [decodeRow, ite_true, Serialize.decodeNat_encodeNat, Option.bind_some, if_pos h,
          decodeNats_encodeNats, decodePrefixes_encodePrefixes, Option.map_some]
    | none =>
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
      (decodeOwnRow n (encodeCastOwn S v L) = none ∧ decodeRow n (encodeCastOwn S v L) = some (S, .full (v :: L))) := by
  unfold encodeCastOwn
  cases hp : packQuorum5 S with
  | none =>
    exact .inr ⟨decodeOwnRow_encodeRow n _, decodeRow_encodeRow h⟩
  | some idx =>
    obtain ⟨hlt, heq, hlen⟩ := packQuorum5_spec hp
    have h5 : 5 ≤ n := by omega
    split_ifs with he
    · cases L with
      | nil =>
        left
        have hto := toUInt8_toNat_of_lt (show 27 + idx < 256 by omega)
        have hne : (27 + idx).toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
        have hge : 27 ≤ (27 + idx).toUInt8.toNat := by omega
        have hlt2 : (27 + idx).toUInt8.toNat < 48 := by omega
        have hsub : (27 + idx).toUInt8.toNat - 27 = idx := by omega
        have hnot27 : ¬ (27 + idx).toUInt8.toNat < 27 := by omega
        have hnot189 : ¬ 189 ≤ (27 + idx).toUInt8.toNat := by omega
        refine ⟨?_, ?_⟩
        · simp only [decodeOwnRow, List.isEmpty_nil, ite_true, hge, hlt2, h5, decide_true,
            Bool.and_self, hsub, heq]
        · simp only [decodeRow, hne, ite_false, List.isEmpty_nil, ite_true, hnot27, hnot189,
            decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true]
      | cons _ _ => simp at he
    · cases hc : encodeComb16ValsM 2 L with
      | none => exact .inr ⟨decodeOwnRow_encodeRow n _, decodeRow_encodeRow h⟩
      | some p =>
        rcases p with ⟨rem, payload⟩
        obtain ⟨hrem, hne_p, -, hdec⟩ := decodeComb16ValsM_encodeComb16ValsM hc
        left
        have hto := toUInt8_toNat_of_lt (show 147 + idx * 2 + rem < 256 by omega)
        have hne : (147 + idx * 2 + rem).toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
        have hemp : payload.isEmpty = false := by cases payload <;> simp_all
        have hge : 147 ≤ (147 + idx * 2 + rem).toUInt8.toNat := by omega
        have hlt2 : (147 + idx * 2 + rem).toUInt8.toNat < 189 := by omega
        have hnot147 : ¬ (147 + idx * 2 + rem).toUInt8.toNat < 147 := by omega
        have hnot189 : ¬ 189 ≤ (147 + idx * 2 + rem).toUInt8.toNat := by omega
        have hdiv : ((147 + idx * 2 + rem).toUInt8.toNat - 147) / 2 = idx := by omega
        have hmod : ((147 + idx * 2 + rem).toUInt8.toNat - 147) % 2 = rem := by omega
        refine ⟨?_, ?_⟩
        · simp only [decodeOwnRow, hemp, Bool.false_eq_true, ite_false, hge, hlt2, h5,
            decide_true, Bool.and_self, ite_true, hdiv, hmod, heq, hdec, Option.map_some]
        · simp only [decodeRow, hne, ite_false, hemp, Bool.false_eq_true, hnot147, hnot189,
            decide_false, Bool.false_and]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeRow_length {n : ℕ} {p : ByteString} {b : Row} (h : decodeRow n p = some b) :
    b.1.length ≤ n := by
  unfold decodeRow at h
  cases p with
  | nil => cases h
  | cons tag r =>
    simp only at h
    split_ifs at h with h1 h2 h3 h4 h5 h6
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
    · have hb := Option.some.inj h; subst hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
      rw [unpackQuorum5_len (by omega)]
      exact h3.2
    · have hb := Option.some.inj h; subst hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
      rw [unpackQuorum5_len (by omega)]
      exact h4.2
    · obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h5
      rw [unpackQuorum5_len (by omega)]
      exact h5.2
    · have hb := Option.some.inj h; subst hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h6
      rw [unpackQuorum5_len (by omega)]
      exact h6.1.2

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

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.isCommitVal_iff {v : ConsensusVal} {o : Option Ballot} :
    isCommitVal v o = true ↔ ∃ b, o = some b ∧ b.2 = v := by
  cases o with
  | none => simp [isCommitVal]
  | some b =>
    simp only [isCommitVal, isVoteFor_iff, Option.some.injEq]
    constructor
    · intro h; exact ⟨b, rfl, h⟩
    · rintro ⟨c, hc, rfl⟩; cases hc; rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.findValIdx_spec {v : ConsensusVal} {L : List ConsensusVal} {idx : ℕ}
    (h : findValIdx v L = some idx) : L[idx]? = some v := by
  induction L generalizing idx with
  | nil => cases h
  | cons w ws ih =>
    unfold findValIdx at h
    split_ifs at h with hv
    · cases h
      have hw : w = v := Option.some.inj (isVoteFor_iff.1 hv)
      simp [hw]
    · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
      simpa using ih hk

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.rowValIdx_spec {v : ConsensusVal} {r : Option Row} {idx : ℕ}
    (h : rowValIdx v r = some idx) :
    ∃ S L, r = some (S, .full L) ∧ L[idx]? = some v := by
  cases r with
  | none => cases h
  | some p =>
    rcases p with ⟨S, body⟩
    cases body with
    | pref _ => cases h
    | full L => exact ⟨S, L, rfl, findValIdx_spec h⟩

/-- Participant `j` has confirmed a commit to value `v` (via full state, positive vote +
`CommitVote`, or full Hop-2 row + `CommitRow idx`). -/
def _root_.Das.Fast.ConfirmsVal (F : Fast) (v : ConsensusVal) (j : ℕ) : Prop :=
  (∃ b, (j, some b) ∈ F.grp.stateMsgs ∧ b.2 = v) ∨
    ((j, some v) ∈ F.voteMsgs ∧ j ∈ F.grp.commitVoteMsgs) ∨
    (∃ idx S L, (j, idx) ∈ F.grp.commitRowMsgs ∧ (j, (S, .full L)) ∈ F.grp.rowMsgs ∧ L[idx]? = some v)

/-- The node knows that `v` is decided by the group commit phase: either confirmed by a quorum of
participants, or confirmed by `stateFull S` with confirmation or `Ack S` from every member of a
quorum `S`. -/
def _root_.Das.Fast.GrpDecided (F : Fast) (v : ConsensusVal) : Prop :=
  (∃ q, IsQuorum q ∧ ∀ j ∈ q, F.ConfirmsVal v j) ∨
    (∃ S, IsQuorum S ∧
      (∀ j ∈ stateFull S, F.ConfirmsVal v j) ∧
      ∀ j ∈ S, F.ConfirmsVal v j ∨ (j, S) ∈ F.grp.ackMsgs)

/-- The node knows that no commit to `v` can be decided: a quorum of nodes has another state than
a commit to `v`. -/
def _root_.Das.Group.Dead [ConsensusValSerial] (G : Group) (v : ConsensusVal) : Prop :=
  IsQuorum (G.states fun o => !isCommitVal v o)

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
theorem _root_.Das.Group.Dead.mono {G G' : Group} {v : ConsensusVal} (hd : G.Dead v)
    (h : G.stateMsgs ⊆ G'.stateMsgs) : G'.Dead v :=
  is_quorum_superset hd (Group.states_mono h _)

variable [ConsensusValSerial] in
private theorem _root_.Das.Fast.confirmsVal_spec {F : Fast} {v : ConsensusVal} {j : ℕ}
    (h : F.confirmsVal v j = true) : F.ConfirmsVal v j := by
  unfold Fast.confirmsVal at h
  rw [Bool.or_eq_true, Bool.or_eq_true] at h
  rcases h with (h1 | h2) | h3
  · rw [inNats_iff] at h1
    obtain ⟨-, o, ho, hc⟩ := Group.mem_states.1 h1
    obtain ⟨b, rfl, rfl⟩ := isCommitVal_iff.1 hc
    exact .inl ⟨b, ho, rfl⟩
  · rw [Bool.and_eq_true, inNats_iff, inNats_iff] at h2
    obtain ⟨-, o, ho, hv⟩ := Fast.mem_voters.1 h2.1
    rw [isVoteFor_iff.1 hv] at ho
    exact .inr (.inl ⟨ho, h2.2⟩)
  · rw [List.any_eq_true] at h3
    obtain ⟨⟨a, idx⟩, hcm, h4⟩ := h3
    rw [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h4
    rcases h4 with ⟨rfl, ⟨c, S, body⟩, hrm, h5⟩
    rw [Bool.and_eq_true, decide_eq_true_eq] at h5
    rcases h5 with ⟨rfl, h6⟩
    cases body with
    | pref _ => cases h6
    | full L =>
      cases hget : L[idx]? with
      | none => simp [hget] at h6
      | some w =>
        simp only [hget] at h6
        have hw : w = v := Option.some.inj (isVoteFor_iff.1 h6)
        exact .inr (.inr ⟨idx, S, L, hcm, hrm, hw ▸ hget⟩)

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.grpDecided_spec {F : Fast} {v : ConsensusVal} (h : F.grpDecided = some v) :
    F.GrpDecided v := by
  unfold Fast.grpDecided at h
  dsimp only at h
  cases h1 : F.valCands.find? (fun v => isQuorumB (participants.filter fun j => F.confirmsVal v j)) with
  | some w =>
    rw [h1] at h
    cases h
    have hf := List.find?_some h1
    rw [isQuorumB_eq, decide_eq_true_iff] at hf
    refine .inl ⟨_, hf, fun j hj => Fast.confirmsVal_spec (List.mem_filter.1 hj).2⟩
  | none =>
    rw [h1] at h
    change ((F.grp.ackMsgs.map Prod.snd).findSome? _) = some v at h
    obtain ⟨S, -, hS⟩ := List.exists_of_findSome?_eq_some h
    split_ifs at hS with hq
    rw [isQuorumB_eq, decide_eq_true_iff] at hq
    have hf := List.find?_some hS
    rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hf
    refine .inr ⟨S, hq, fun j hj => Fast.confirmsVal_spec (hf.1 j hj), fun j hj => ?_⟩
    have h2 := hf.2 j hj
    rw [Bool.or_eq_true, inNats_iff] at h2
    rcases h2 with h2 | h2
    · exact .inl (Fast.confirmsVal_spec h2)
    · obtain ⟨-, T, h3, h4⟩ := Group.mem_acks.1 h2
      rw [decide_eq_true_eq] at h4
      subst h4
      exact .inr h3

variable [ConsensusValSerial] in
/-- A value that is not open is never decided. -/
theorem _root_.Das.Group.dead_of_not_open {G : Group} {v : ConsensusVal}
    (hq : isQuorumB (G.states fun _ => true) = true)
    (h : ∀ b ∈ G.open, b.2 ≠ v) : G.Dead v := by
  rw [isQuorumB_eq, decide_eq_true_iff] at hq
  by_cases hw : ∃ b ∈ G.stateMsgs.filterMap Prod.snd, b.2 = v
  · obtain ⟨b, hb, rfl⟩ := hw
    by_contra hc
    unfold Group.Dead at hc
    refine h b (List.mem_filter.2 ⟨hb, ?_⟩) rfl
    rw [isQuorumB_eq, decide_eq_false hc]
    rfl
  · refine is_quorum_superset hq fun n hn => ?_
    obtain ⟨h1, o, h2, -⟩ := Group.mem_states.1 hn
    refine Group.mem_states.2 ⟨h1, o, h2, ?_⟩
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro hv
    obtain ⟨b, rfl, rfl⟩ := isCommitVal_iff.1 hv
    exact hw ⟨b, List.mem_filterMap.2 ⟨_, h2, rfl⟩, rfl⟩

omit [ConsensusInputConfig] in
theorem _root_.Das.rowFull_sublist_rowKeep (S : List ℕ) :
    (rowFull S).Sublist (rowKeep S) := by
  unfold rowFull
  cases h : rowKeep S with
  | nil => exact List.Sublist.refl _
  | cons a rest =>
    cases rest with
    | nil => exact List.Sublist.refl _
    | cons b rest' =>
      dsimp only
      split_ifs
      · exact List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.refl _))
      · exact List.Sublist.refl _

omit [ConsensusInputConfig] in
theorem _root_.Das.mem_rowKeep_mem {S : List ℕ} {j : ℕ} (h : j ∈ rowKeep S) :
    j ∈ participants ∧ j ∈ S := by
  have h1 := List.mem_filter.1 (List.mem_of_mem_drop h)
  exact ⟨h1.1, (inNats_iff _ _).1 h1.2⟩

omit [ConsensusInputConfig] in
theorem _root_.Das.mem_rowFull_mem {S : List ℕ} {j : ℕ} (h : j ∈ rowFull S) :
    j ∈ participants ∧ j ∈ S :=
  mem_rowKeep_mem ((rowFull_sublist_rowKeep S).subset h)

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.Fast.mem_rowSenders {F : Fast} {S : List ℕ} {j : ℕ} :
    j ∈ F.rowSenders S ↔ j ∈ S ∧ ∃ body, (j, (S, body)) ∈ F.grp.rowMsgs := by
  unfold Fast.rowSenders
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨a, T, K⟩, h, rfl⟩
    obtain ⟨h1, h2⟩ := List.mem_filter.1 h
    rw [Bool.and_eq_true, inNats_iff, decide_eq_true_eq] at h2
    obtain ⟨h2, rfl⟩ := h2
    exact ⟨h2, K, h1⟩
  · rintro ⟨h1, K, h2⟩
    refine ⟨_, List.mem_filter.2 ⟨h2, ?_⟩, rfl⟩
    rw [Bool.and_eq_true, inNats_iff, decide_eq_true_eq]
    exact ⟨h1, rfl⟩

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
/-- Each member of `S` has voted for `v` or cast a row for `S`, every `rowFull S` full row contains
`v`, and `v` is the smallest common value of every full-full pair and every full-prefix pair. -/
theorem _root_.Das.Fast.certifies_spec {F : Fast} {S : List ℕ} {v : ConsensusVal}
    (h : F.certifies S v = true) :
    (∀ j ∈ S, (j, some v) ∈ F.voteMsgs ∨ ∃ body, (j, (S, body)) ∈ F.grp.rowMsgs) ∧
    (∀ j ∈ rowFull S, ∀ L, (j, (S, .full L)) ∈ F.grp.rowMsgs → v ∈ L ∧
      (∀ k ∈ rowFull S, j ≠ k → ∀ K, (k, (S, .full K)) ∈ F.grp.rowMsgs → minVal (common L K) = some v) ∧
      (∀ k ∈ rowKeep S, k ∉ rowFull S → ∀ P, (k, (S, .pref P)) ∈ F.grp.rowMsgs →
        minVal (commonPref L P) = some v)) := by
  unfold Fast.certifies at h
  dsimp only at h
  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  refine ⟨fun j hj => ?_, fun j hj L hL => ?_⟩
  · have h1 := h.1.1 j hj
    rw [Bool.or_eq_true, inNats_iff, inNats_iff] at h1
    rcases h1 with h1 | h1
    · obtain ⟨-, o, h2, h3⟩ := Fast.mem_voters.1 h1
      rw [isVoteFor_iff.1 h3] at h2
      exact .inl h2
    · exact .inr (Fast.mem_rowSenders.1 h1).2
  · have h1 := h.1.2 (j, L) (Fast.mem_lists.2 ⟨hL, hj⟩)
    rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h1
    refine ⟨mem_of_isValid h1.1.1, fun k hk hne K hK => ?_, fun k hk hnf P hP => ?_⟩
    · have h2 := h1.1.2 (k, K) (Fast.mem_lists.2 ⟨hK, hk⟩)
      rw [Bool.or_eq_true, decide_eq_true_eq] at h2
      exact isVoteFor_iff.1 (h2.resolve_left hne)
    · have h2 := h1.2 (k, P) (Fast.mem_prefLists.2 ⟨hP, hk, hnf⟩)
      exact isVoteFor_iff.1 h2

variable [ConsensusValSerial] in
/-- A commit of `nid` is either a value-only vote-quorum commit `([], v)` or a group commit for a
quorum with `nid` whose reports certify its value. -/
theorem _root_.Das.Fast.commit_spec {nid : ℕ} {F : Fast} {b : Ballot} (h : F.commit nid = some b) :
    (b.1 = [] ∧ IsQuorum (F.voters (isVoteFor b.2))) ∨
      (IsQuorum b.1 ∧ nid ∈ b.1 ∧ (∃ e ∈ F.grp.rowMsgs, e.2.1 = b.1) ∧ F.certifies b.1 b.2 = true) := by
  unfold Fast.commit at h
  cases hvq : F.voteQuorum with
  | some v =>
    rw [hvq] at h
    cases h
    have hf := List.find?_some hvq
    rw [isQuorumB_eq, decide_eq_true_iff] at hf
    exact .inl ⟨rfl, hf⟩
  | none =>
    rw [hvq] at h
    obtain ⟨S, hS, h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hS
    split_ifs at h with hc
    rw [Bool.and_eq_true, isQuorumB_eq, decide_eq_true_iff, inNats_iff] at hc
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 h
    exact .inr ⟨hc.1, hc.2, ⟨e, he, rfl⟩, (Option.filter_eq_some_iff.1 hv).2⟩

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
    · next b _ =>
      by_cases h1 : (!tro && !F.grp.stateSent) = true
      · simp only [h1, ite_true]
        by_cases h2 : hasVotedFor b.2 F.vote = true
        · simp only [h2, ite_true]
        · simp only [h2, Bool.false_eq_true, ite_false]
          split
          · rfl
          · split_ifs <;> rfl
      · simp only [h1, Bool.false_eq_true, ite_false]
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
      by_cases h1 : (!tro && !F.grp.stateSent) = true
      · simp only [h1, ite_true] at h
        by_cases h2 : hasVotedFor c.2 F.vote = true
        · simp only [h2, ite_true] at h; cases h; exact .inr hc
        · simp only [h2, Bool.false_eq_true, ite_false] at h
          split at h
          · cases h; exact .inr hc
          · split_ifs at h <;> (cases h; exact .inr hc)
      · simp only [h1, Bool.false_eq_true, ite_false] at h; cases h; exact .inr hc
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
    · have hc : (!tro && !F.grp.stateSent) = false := by simp [h]
      simp [hc]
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

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.mem_fix {nid : ℕ} {tro : Bool} {F : Fast} {p : ByteString}
    (h : p ∈ (F.fix nid tro).2) :
    (∃ o, (F.fix nid tro).1.grp.state = some o ∧ (F.fix nid tro).1.grp.stateSent = true ∧ p = encodeState o) ∨
      (∃ b, (F.fix nid tro).1.grp.state = some (some b) ∧ p = encodeAck b.1) ∨
      (∃ b, (F.fix nid tro).1.grp.state = some (some b) ∧ F.vote = some (some b.2) ∧ p = encodeCommitVote) ∨
      ∃ b idx S L, (F.fix nid tro).1.grp.state = some (some b) ∧ F.grp.row = some (S, .full L) ∧
        L[idx]? = some b.2 ∧ p = encodeCommitRow idx := by
  unfold Fast.fix at h ⊢
  split at h
  · next b hb =>
    split_ifs at h ⊢
    · exact .inl ⟨some b, by simpa using hb, rfl, List.mem_singleton.1 h⟩
    · simp at h
  · simp at h
  · split at h
    · next b _ =>
      by_cases h1 : (!tro && !F.grp.stateSent) = true
      · simp only [h1, ite_true] at h ⊢
        by_cases h2 : hasVotedFor b.2 F.vote = true
        · simp only [h2, ite_true] at h ⊢
          have hv : F.vote = some (some b.2) := by
            cases hv0 : F.vote with
            | none => simp [hasVotedFor, hv0] at h2
            | some o =>
              cases o with
              | none => simp [hasVotedFor, hv0] at h2
              | some w =>
                simp only [hasVotedFor, hv0, bytesEqual_eq, decide_eq_true_eq, encode_inj_iff] at h2
                rw [h2]
          exact .inr (.inr (.inl ⟨b, rfl, hv, List.mem_singleton.1 h⟩))
        · simp only [h2, Bool.false_eq_true, ite_false] at h ⊢
          cases hr : rowValIdx b.2 F.grp.row with
          | some idx =>
            simp only [hr] at h ⊢
            obtain ⟨S, L, hrow, hget⟩ := rowValIdx_spec hr
            exact .inr (.inr (.inr ⟨b, idx, S, L, rfl, hrow, hget, List.mem_singleton.1 h⟩))
          | none =>
            simp only [hr] at h ⊢
            by_cases hack : (!b.1.isEmpty && !inNats nid (stateFull b.1)) = true
            · simp only [hack, ite_true] at h ⊢
              exact .inr (.inl ⟨b, rfl, List.mem_singleton.1 h⟩)
            · simp only [hack, Bool.false_eq_true, ite_false] at h ⊢
              exact .inl ⟨some b, rfl, trivial, List.mem_singleton.1 h⟩
      · simp only [h1, Bool.false_eq_true, ite_false] at h ⊢
        exact .inl ⟨some b, rfl, trivial, List.mem_singleton.1 h⟩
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
      by_cases hcond : (!tro && !F.grp.stateSent) = true
      · simp only [hcond, ite_true] at h hs ⊢
        by_cases hv : hasVotedFor b.2 F.vote = true
        · simp only [hv, ite_true] at hs; cases hs
        · simp only [hv, Bool.false_eq_true, ite_false] at h hs ⊢
          cases hr : rowValIdx b.2 F.grp.row with
          | some idx => simp [hr] at hs
          | none =>
            simp only [hr] at h hs ⊢
            by_cases hack : (!b.1.isEmpty && !inNats nid (stateFull b.1)) = true
            · simp only [hack, ite_true] at hs; cases hs
            · simp only [hack, Bool.false_eq_true, ite_false] at h ⊢
              cases h; exact .inr (List.mem_singleton_self _)
      · simp only [hcond, Bool.false_eq_true, ite_false] at h hs ⊢
        cases h; exact .inr (List.mem_singleton_self _)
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
    (G.recvOwnRowRaw src b).commitVoteMsgs = G.commitVoteMsgs ∧
    (G.recvOwnRowRaw src b).commitRowMsgs = G.commitRowMsgs ∧
    G.ownRowMsgs ⊆ (G.recvOwnRowRaw src b).ownRowMsgs ∧
    ∀ e ∈ (G.recvOwnRowRaw src b).ownRowMsgs, e ∈ G.ownRowMsgs ∨ e = (src, b) := by
  unfold Group.recvOwnRowRaw
  split_ifs
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.subset_append_left _ _, fun _ h =>
      (List.mem_append.1 h).imp id List.mem_singleton.1⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Group.recvCommitVote_fields (src : ℕ) (G : Group) :
    (G.recvCommitVote src).row = G.row ∧ (G.recvCommitVote src).state = G.state ∧
    (G.recvCommitVote src).stateSent = G.stateSent ∧
    (G.recvCommitVote src).ownRowMsgs = G.ownRowMsgs ∧
    (G.recvCommitVote src).rowMsgs = G.rowMsgs ∧
    (G.recvCommitVote src).stateMsgs = G.stateMsgs ∧
    (G.recvCommitVote src).ackMsgs = G.ackMsgs ∧
    (G.recvCommitVote src).commitRowMsgs = G.commitRowMsgs ∧
    G.commitVoteMsgs ⊆ (G.recvCommitVote src).commitVoteMsgs ∧
    ∀ j ∈ (G.recvCommitVote src).commitVoteMsgs, j ∈ G.commitVoteMsgs ∨ j = src := by
  unfold Group.recvCommitVote
  split_ifs
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.subset_append_left _ _, fun _ h =>
      (List.mem_append.1 h).imp id List.mem_singleton.1⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Group.recvCommitRow_fields (src idx : ℕ) (G : Group) :
    (G.recvCommitRow src idx).row = G.row ∧ (G.recvCommitRow src idx).state = G.state ∧
    (G.recvCommitRow src idx).stateSent = G.stateSent ∧
    (G.recvCommitRow src idx).ownRowMsgs = G.ownRowMsgs ∧
    (G.recvCommitRow src idx).rowMsgs = G.rowMsgs ∧
    (G.recvCommitRow src idx).stateMsgs = G.stateMsgs ∧
    (G.recvCommitRow src idx).ackMsgs = G.ackMsgs ∧
    (G.recvCommitRow src idx).commitVoteMsgs = G.commitVoteMsgs ∧
    G.commitRowMsgs ⊆ (G.recvCommitRow src idx).commitRowMsgs ∧
    ∀ e ∈ (G.recvCommitRow src idx).commitRowMsgs, e ∈ G.commitRowMsgs ∨ e = (src, idx) := by
  unfold Group.recvCommitRow
  split_ifs
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.subset_append_left _ _, fun _ h =>
      (List.mem_append.1 h).imp id List.mem_singleton.1⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Group.recv_fields (src : ℕ) (G : Group) :
    (∀ b, (G.recvRow src b).row = G.row ∧ (G.recvRow src b).state = G.state ∧
      (G.recvRow src b).stateSent = G.stateSent ∧
      (G.recvRow src b).ownRowMsgs = G.ownRowMsgs ∧
      (G.recvRow src b).stateMsgs = G.stateMsgs ∧ (G.recvRow src b).ackMsgs = G.ackMsgs ∧
      (G.recvRow src b).commitVoteMsgs = G.commitVoteMsgs ∧
      (G.recvRow src b).commitRowMsgs = G.commitRowMsgs ∧
      G.rowMsgs ⊆ (G.recvRow src b).rowMsgs ∧
      ∀ e ∈ (G.recvRow src b).rowMsgs, e ∈ G.rowMsgs ∨ e = (src, b)) ∧
    (∀ o, (G.recvState src o).row = G.row ∧ (G.recvState src o).state = G.state ∧
      (G.recvState src o).stateSent = G.stateSent ∧
      (G.recvState src o).ownRowMsgs = G.ownRowMsgs ∧
      (G.recvState src o).rowMsgs = G.rowMsgs ∧ (G.recvState src o).ackMsgs = G.ackMsgs ∧
      (G.recvState src o).commitVoteMsgs = G.commitVoteMsgs ∧
      (G.recvState src o).commitRowMsgs = G.commitRowMsgs ∧
      G.stateMsgs ⊆ (G.recvState src o).stateMsgs ∧
      ∀ e ∈ (G.recvState src o).stateMsgs, e ∈ G.stateMsgs ∨ e = (src, o)) ∧
    ∀ S, (G.recvAck src S).row = G.row ∧ (G.recvAck src S).state = G.state ∧
      (G.recvAck src S).stateSent = G.stateSent ∧
      (G.recvAck src S).ownRowMsgs = G.ownRowMsgs ∧
      (G.recvAck src S).rowMsgs = G.rowMsgs ∧ (G.recvAck src S).stateMsgs = G.stateMsgs ∧
      (G.recvAck src S).commitVoteMsgs = G.commitVoteMsgs ∧
      (G.recvAck src S).commitRowMsgs = G.commitRowMsgs ∧
      G.ackMsgs ⊆ (G.recvAck src S).ackMsgs ∧
      ∀ e ∈ (G.recvAck src S).ackMsgs, e ∈ G.ackMsgs ∨ e = (src, S) := by
  refine ⟨fun b => ?_, fun o => ?_, fun S => ?_⟩
  · unfold Group.recvRow
    split_ifs
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.subset_append_left _ _, fun _ h =>
        (List.mem_append.1 h).imp id List.mem_singleton.1⟩
  · unfold Group.recvState
    split_ifs
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.subset_append_left _ _, fun _ h =>
        (List.mem_append.1 h).imp id List.mem_singleton.1⟩
  · unfold Group.recvAck
    split_ifs
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.subset_append_left _ _, fun _ h =>
        (List.mem_append.1 h).imp id List.mem_singleton.1⟩

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Handling a message changes the state of the group decision only by `recvRow`, `recvOwnRow`,
`recvInput` resolving an own-row, `recvState`, `recvAck`, `recvCommitVote`, or `recvCommitRow`. -/
theorem handleMsg_grp (msg : Message) (s : Node) :
    (s.handleMsg msg).fast.grp = s.fast.grp ∨
    (∃ b, decodeRow participants.length msg.2 = some b ∧
      (s.handleMsg msg).fast.grp = s.fast.grp.recvRow msg.1 b) ∨
    (∃ q v b, msg.2 = 248 :: q ∧ ConsensusValSerial.decode q = some v ∧
      (msg.1, b) ∈ s.fast.grp.ownRowMsgs ∧
      (s.handleMsg msg).fast.grp = s.fast.grp.recvRow msg.1 (b.1, .full (v :: b.2))) ∨
    (∃ b, decodeOwnRow participants.length msg.2 = some b ∧
      (s.handleMsg msg).fast.grp = (s.fast.recvOwnRow msg.1 b).grp) ∨
    (msg.2 = [4] ∧ (s.handleMsg msg).fast.grp = s.fast.grp.recvState msg.1 none) ∨
    (∃ b, decodeBallot participants.length msg.2 = some b ∧
      (s.handleMsg msg).fast.grp = s.fast.grp.recvState msg.1 (some b)) ∨
    (∃ S, decodeAck participants.length msg.2 = some S ∧
      (s.handleMsg msg).fast.grp = s.fast.grp.recvAck msg.1 S) ∨
    (msg.2 = encodeCommitVote ∧ (s.handleMsg msg).fast.grp = s.fast.grp.recvCommitVote msg.1) ∨
    ∃ idx, decodeCommitRow msg.2 = some idx ∧
      (s.handleMsg msg).fast.grp = s.fast.grp.recvCommitRow msg.1 idx := by
  have hV : ∀ (src : ℕ) (o : Option ConsensusVal) (F : Fast),
      (F.recvVote src o).grp = F.grp := fun src o F => by
    unfold Fast.recvVote
    split_ifs <;> rfl
  obtain ⟨src, p⟩ := msg
  unfold Node.handleMsg
  split
  · exact .inl rfl
  · rcases Fast.recv_cases participants.length src p s.fast with heq |
        ⟨q, v, rfl, hv, heq⟩ | ⟨bl, hbl, heq⟩ | ⟨b, q, -, -, heq⟩ | ⟨v, -, heq⟩ |
        ⟨idx, hidx, heq⟩ | ⟨bl, hbl, heq⟩ | ⟨bl, hbl, heq⟩ | ⟨S, hS, heq⟩ | ⟨-, heq⟩ |
        ⟨rfl, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨rfl, heq⟩ | ⟨-, heq⟩ <;> rw [heq]
    · exact .inl rfl
    · unfold Fast.recvInput
      dsimp only
      split_ifs with hin hvo
      · exact .inl rfl
      · rw [hV]
        dsimp only
        cases hf : s.fast.grp.ownRowMsgs.find? (fun m => decide (m.1 = src)) with
        | none => exact .inl rfl
        | some e =>
          have hmem := List.mem_of_find?_eq_some hf
          have heq : e.1 = src := by have := List.find?_some hf; simpa using this
          exact .inr (.inr (.inl ⟨q, v, e.2, rfl, hv, heq ▸ hmem, rfl⟩))
      · dsimp only
        cases hf : s.fast.grp.ownRowMsgs.find? (fun m => decide (m.1 = src)) with
        | none => exact .inl rfl
        | some e =>
          have hmem := List.mem_of_find?_eq_some hf
          have heq : e.1 = src := by have := List.find?_some hf; simpa using this
          exact .inr (.inr (.inl ⟨q, v, e.2, rfl, hv, heq ▸ hmem, rfl⟩))
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨bl, hbl, rfl⟩)))))
    · exact .inl rfl
    · exact .inl (hV _ _ _)
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨idx, hidx, rfl⟩)))))))
    · exact .inr (.inl ⟨bl, hbl, rfl⟩)
    · exact .inr (.inr (.inr (.inl ⟨bl, hbl, rfl⟩)))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨S, hS, rfl⟩))))))
    · exact .inl (Fast.recvVoteOwn_fields _ _).2.2.2.2.2.1
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))))
    · exact .inl rfl
    · exact .inl (hV _ _ _)
    · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
    · exact .inl rfl

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Dispatch lemma for `Fast.recv` on a valid `encodeRow`. -/
private theorem handleMsg_encodeRow_fast (src : ℕ) (s : Node) (b : Row)
    (hb : b.1.length ≤ participants.length) :
    (s.handleMsg (src, encodeRow b)).fast =
      { s.fast.recvVote src none with grp := s.fast.grp.recvRow src b } := by
  have h1 : decodeActivated (encodeRow b) = none := decodeActivated_encodeRow b
  have hdec := decodeRow_encodeRow hb
  have hcr := decodeCommitRow_encodeRow b
  have hv := decodeVoteSome_encodeRow b
  cases hp : encodeRow b with
  | nil => rw [hp] at hdec; simp [decodeRow] at hdec
  | cons c r =>
    rw [hp] at h1 hdec hcr hv
    have h248 : c ≠ 248 := fun h => encodeRow_ne_high (.inl rfl) (hp.trans (by rw [h]))
    have h249 : c ≠ 249 := fun h => encodeRow_ne_high (.inr (.inl rfl)) (hp.trans (by rw [h]))
    have h250 : c ≠ 250 := fun h => encodeRow_ne_high (.inr (.inr (.inl rfl))) (hp.trans (by rw [h]))
    have h251 : c ≠ 251 := fun h => encodeRow_ne_high (.inr (.inr (.inr (.inl rfl)))) (hp.trans (by rw [h]))
    have h252 : c ≠ 252 := fun h => encodeRow_ne_high (.inr (.inr (.inr (.inr rfl)))) (hp.trans (by rw [h]))
    by_cases h253 : c = 253
    · subst h253
      simp [Node.handleMsg, h1, Fast.recv, hcr, hdec]
    · by_cases hemp : r.isEmpty = true
      · rw [List.isEmpty_iff] at hemp; subst hemp
        have h0 : c ≠ 0 := fun h => encodeRow_ne_single (c := 0) (.inl (by decide)) (.inl (by decide)) (hp.trans (by rw [h]))
        have h1' : c ≠ 1 := fun h => encodeRow_ne_single (c := 1) (.inl (by decide)) (.inl (by decide)) (hp.trans (by rw [h]))
        have h2' : c ≠ 2 := fun h => encodeRow_ne_single (c := 2) (.inl (by decide)) (.inl (by decide)) (hp.trans (by rw [h]))
        have h3' : c ≠ 3 := fun h => encodeRow_ne_single (c := 3) (.inl (by decide)) (.inl (by decide)) (hp.trans (by rw [h]))
        have h4' : c ≠ 4 := fun h => encodeRow_ne_single (c := 4) (.inl (by decide)) (.inl (by decide)) (hp.trans (by rw [h]))
        have h5' : c ≠ 5 := fun h => encodeRow_ne_single (c := 5) (.inl (by decide)) (.inl (by decide)) (hp.trans (by rw [h]))
        simp [Node.handleMsg, h1, Fast.recv, h248, h249, h250, h251, h252, h253,
          h0, h1', h2', h3', h4', h5', hcr, hdec]
      · have hne63 : (r.length == 63) = false := by
          rw [beq_eq_false_iff_ne]
          intro h63
          unfold decodeRow at hdec
          simp only [h253, ite_false, hemp, Bool.false_eq_true] at hdec
          split_ifs at hdec with hlt147 hge189
          · simp [decodeComb16ValsM, h63] at hdec
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hge189
            rw [h63] at hge189
            exact absurd hge189.2 (by decide)
        simp [Node.handleMsg, h1, Fast.recv, h248, h249, h250, h251, h252, h253, hemp, hne63, hdec]

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Dispatch lemma for `Fast.recv` on a valid `encodeBallot`. -/
private theorem handleMsg_encodeBallot_fast (src : ℕ) (s : Node) (b : Ballot)
    (hb : b.1.length ≤ participants.length) :
    (s.handleMsg (src, encodeBallot b)).fast =
      { s.fast with grp := s.fast.grp.recvState src (some b), lock := s.fast.lock.recvCand src b.2 } := by
  have h1 : decodeActivated (encodeBallot b) = none := decodeActivated_encodeBallot b
  have hdec := decodeBallot_encodeBallot hb
  have hrow := decodeRow_encodeBallot participants.length b
  have hown := decodeOwnRow_encodeBallot participants.length b
  have hcr := decodeCommitRow_encodeBallot b
  cases hp : encodeBallot b with
  | nil => rw [hp] at hdec; simp [decodeBallot] at hdec
  | cons c r =>
    rw [hp] at h1 hdec hrow hown hcr
    have h248 : c ≠ 248 := fun h => encodeBallot_ne_high (.inl rfl) (hp.trans (by rw [h]))
    have h250 : c ≠ 250 := fun h => encodeBallot_ne_high (.inr (.inl rfl)) (hp.trans (by rw [h]))
    have h251 : c ≠ 251 := fun h => encodeBallot_ne_high (.inr (.inr (.inl rfl))) (hp.trans (by rw [h]))
    have h252 : c ≠ 252 := fun h => encodeBallot_ne_high (.inr (.inr (.inr rfl))) (hp.trans (by rw [h]))
    by_cases h249 : c = 249
    · subst h249
      simp [Node.handleMsg, h1, Fast.recv, hdec]
    · by_cases h253 : c = 253
      · subst h253
        simp [Node.handleMsg, h1, Fast.recv, hcr, hrow, hdec]
      · have hne63 : (r.length == 63) = false := by
          rw [beq_eq_false_iff_ne]
          intro h63
          simp [decodeBallot, h249, h253, h63] at hdec
        have hemp : r.isEmpty = false := by
          cases hr : r with
          | nil => simp [decodeBallot, h249, h253, hr] at hdec
          | cons _ _ => rfl
        simp [Node.handleMsg, h1, Fast.recv, h248, h249, h250, h251, h252, h253, hemp, hne63, hrow, hown, hdec]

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
  refine ⟨fun b hb => ?_, fun o ho => ?_⟩
  · rw [encodeCast, handleMsg_encodeRow_fast src s b hb]
    exact hC b _
  · cases o with
    | none =>
      have h2 : (s.handleMsg (src, encodeState none)).fast.grp = s.fast.grp.recvState src none := by
        simp [Node.handleMsg, encodeState, decodeActivated, Fast.recv]
      rw [h2]
      exact hM none _
    | some b =>
      rw [encodeState, handleMsg_encodeBallot_fast src s b (ho b rfl)]
      exact hM (some b) _

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Dispatch lemma for `Fast.recv` on a valid `encodeCastOwn`. -/
private theorem handleMsg_encodeCastOwn_fast (src : ℕ) (s : Node) (S : List ℕ) (v : ConsensusVal)
    (L : List ConsensusVal) (hS : S.length ≤ participants.length) :
    (decodeOwnRow participants.length (encodeCastOwn S v L) = some (S, L) ∧
      (s.handleMsg (src, encodeCastOwn S v L)).fast = s.fast.recvOwnRow src (S, L)) ∨
    (decodeRow participants.length (encodeCastOwn S v L) = some (S, .full (v :: L)) ∧
      (s.handleMsg (src, encodeCastOwn S v L)).fast =
        { s.fast.recvVote src none with grp := s.fast.grp.recvRow src (S, .full (v :: L)) }) := by
  have h1 : decodeActivated (encodeCastOwn S v L) = none := decodeActivated_encodeCastOwn S v L
  have hcr := decodeCommitRow_encodeCastOwn S v L
  rcases encodeCastOwn_decode (v := v) (L := L) hS with ⟨hown, hrow⟩ | ⟨hown, hrow⟩
  · refine .inl ⟨hown, ?_⟩
    cases hp : encodeCastOwn S v L with
    | nil => rw [hp] at hown; simp [decodeOwnRow] at hown
    | cons c r =>
      rw [hp] at h1 hcr hown hrow
      have h248 : c ≠ 248 := fun h => encodeCastOwn_ne_high (.inl rfl) (hp.trans (by rw [h]))
      have h249 : c ≠ 249 := fun h => encodeCastOwn_ne_high (.inr (.inl rfl)) (hp.trans (by rw [h]))
      have h250 : c ≠ 250 := fun h => encodeCastOwn_ne_high (.inr (.inr (.inl rfl))) (hp.trans (by rw [h]))
      have h251 : c ≠ 251 := fun h => encodeCastOwn_ne_high (.inr (.inr (.inr (.inl rfl)))) (hp.trans (by rw [h]))
      have h252 : c ≠ 252 := fun h => encodeCastOwn_ne_high (.inr (.inr (.inr (.inr rfl)))) (hp.trans (by rw [h]))
      have h253 : c ≠ 253 := by
        rintro rfl
        simp [decodeOwnRow] at hown
      by_cases hemp : r.isEmpty = true
      · rw [List.isEmpty_iff] at hemp; subst hemp
        have h0 : c ≠ 0 := fun h => encodeCastOwn_ne_single (c := 0) (.inl (by decide)) (.inl (by decide)) (hp.trans (by rw [h]))
        have h1' : c ≠ 1 := fun h => encodeCastOwn_ne_single (c := 1) (.inl (by decide)) (.inl (by decide)) (hp.trans (by rw [h]))
        have h2' : c ≠ 2 := fun h => encodeCastOwn_ne_single (c := 2) (.inl (by decide)) (.inl (by decide)) (hp.trans (by rw [h]))
        have h3' : c ≠ 3 := fun h => encodeCastOwn_ne_single (c := 3) (.inl (by decide)) (.inl (by decide)) (hp.trans (by rw [h]))
        have h4' : c ≠ 4 := fun h => encodeCastOwn_ne_single (c := 4) (.inl (by decide)) (.inl (by decide)) (hp.trans (by rw [h]))
        have h5' : c ≠ 5 := fun h => encodeCastOwn_ne_single (c := 5) (.inl (by decide)) (.inl (by decide)) (hp.trans (by rw [h]))
        simp [Node.handleMsg, h1, Fast.recv, h248, h249, h250, h251, h252, h253, h0, h1', h2', h3', h4', h5', hcr, hrow, hown]
      · have hne63 : (r.length == 63) = false := by
          rw [beq_eq_false_iff_ne]
          intro h63
          unfold decodeOwnRow at hown
          simp only [hemp, Bool.false_eq_true, ite_false] at hown
          split_ifs at hown
          simp [decodeComb16ValsM, h63] at hown
        simp [Node.handleMsg, h1, Fast.recv, h248, h249, h250, h251, h252, h253, hemp, hne63, hrow, hown]
  · refine .inr ⟨hrow, ?_⟩
    unfold encodeCastOwn at hrow ⊢
    cases hp : packQuorum5 S with
    | none =>
      exact handleMsg_encodeRow_fast src s (S, .full (v :: L)) hS
    | some idx =>
      simp only [hp] at hrow ⊢
      split_ifs at hrow ⊢ with hL
      · exfalso
        obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
        have hto := toUInt8_toNat_of_lt (show 27 + idx < 256 by omega)
        have hne : (27 + idx).toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
        have h1' : ¬ (27 + idx).toUInt8.toNat < 27 := by omega
        have h2' : ¬ 189 ≤ (27 + idx).toUInt8.toNat := by omega
        simp only [decodeRow, hne, ite_false, List.isEmpty_nil, ite_true, h1', h2', decide_false,
          Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false] at hrow
        cases hrow
      · cases hc : encodeComb16ValsM 2 L with
        | none => exact handleMsg_encodeRow_fast src s (S, .full (v :: L)) hS
        | some p =>
          exfalso
          rcases p with ⟨rem, payload⟩
          obtain ⟨hrem, hne_p, -, -⟩ := decodeComb16ValsM_encodeComb16ValsM hc
          obtain ⟨hlt, -, -⟩ := packQuorum5_spec hp
          have hto := toUInt8_toNat_of_lt (show 147 + idx * 2 + rem < 256 by omega)
          have hne : (147 + idx * 2 + rem).toUInt8 ≠ 253 := toUInt8_ne_const (by omega) (by simp; omega)
          have hemp : payload.isEmpty = false := by cases payload <;> simp_all
          have h1' : ¬ (147 + idx * 2 + rem).toUInt8.toNat < 147 := by omega
          have h2' : ¬ 189 ≤ (147 + idx * 2 + rem).toUInt8.toNat := by omega
          simp only [hc, decodeRow, hne, ite_false, hemp, Bool.false_eq_true, h1', h2', decide_false,
            Bool.false_and, ite_false] at hrow
          cases hrow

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
    split_ifs with h
    · rw [inNats_iff] at h
      obtain ⟨⟨a, w⟩, h1, rfl⟩ := List.mem_map.1 h
      exact ⟨w, h1⟩
    · exact ⟨b, List.mem_append_right _ (List.mem_singleton_self _)⟩
  have hO : ∀ b (G : Group), ∃ w, (src, w) ∈ (G.recvOwnRowRaw src b).ownRowMsgs := fun b G => by
    unfold Group.recvOwnRowRaw
    split_ifs with h
    · rw [inNats_iff] at h
      obtain ⟨⟨a, w⟩, h1, rfl⟩ := List.mem_map.1 h
      exact ⟨w, h1⟩
    · exact ⟨b, List.mem_append_right _ (List.mem_singleton_self _)⟩
  rcases handleMsg_encodeCastOwn_fast src s S v L hS with ⟨-, hfast⟩ | ⟨-, hfast⟩
  · rw [hfast]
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
        rw [((Group.recv_fields src _).1 _).2.2.2.1]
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
  · rw [hfast]
    exact ⟨.inl (hC _ _), fun _ => hC _ _⟩

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Handling an input from `src` when an `ownRowMsgs` entry for `src` is already recorded records
a full row for `src` (provided no input from `src` was recorded yet). -/
theorem handleMsg_input_resolves_ownRow (src : ℕ) (s : Node) (v : ConsensusVal)
    (hno : ¬ ∃ w, (src, w) ∈ s.fast.inMsgs)
    (hown : ∃ b, (src, b) ∈ s.fast.grp.ownRowMsgs) :
    ∃ c, (src, c) ∈ (s.handleMsg (src, encodeInput v)).fast.grp.rowMsgs := by
  have h1 : decodeActivated (encodeInput v) = none := rfl
  simp only [Node.handleMsg, h1, encodeInput, Fast.recv, ite_true, ConsensusValSerial.decode_encode]
  change ∃ c, (src, c) ∈ (s.fast.recvInput src v).grp.rowMsgs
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
    split_ifs with h
    · rw [inNats_iff] at h
      obtain ⟨⟨a, w⟩, h1, rfl⟩ := List.mem_map.1 h
      exact ⟨w, h1⟩
    · exact ⟨(e.2.1, .full (v :: e.2.2)), List.mem_append_right _ (List.mem_singleton_self _)⟩

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- A decoded positive commit records a candidate under the same sender. -/
theorem handleMsg_commit_cand_rec (src : ℕ) (s : Node) (b : Ballot)
    (hb : b.1.length ≤ participants.length) :
    ∃ w, (src, w) ∈ (s.handleMsg (src, encodeState (some b))).fast.lock.candMsgs := by
  rw [encodeState, handleMsg_encodeBallot_fast src s b hb]
  unfold Lock.recvCand
  split_ifs with h
  · rw [inNats_iff] at h
    obtain ⟨⟨a, w⟩, h1, rfl⟩ := List.mem_map.1 h
    exact ⟨w, h1⟩
  · exact ⟨b.2, List.mem_append_right _ (List.mem_singleton_self _)⟩

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Handling a vote, a row, or an own-input-omitted row of `src` leaves a vote recorded. -/
theorem handleMsg_vote_rec (src : ℕ) (s : Node) :
    (∀ o, ∃ w, (src, w) ∈ (s.handleMsg (src, encodeVote o)).fast.voteMsgs) ∧
    (∀ b : Row, b.1.length ≤ participants.length →
      ∃ w, (src, w) ∈ (s.handleMsg (src, encodeCast b)).fast.voteMsgs) ∧
    ∀ (S : List ℕ) (v : ConsensusVal) (L : List ConsensusVal), S.length ≤ participants.length →
      ∃ w, (src, w) ∈ (s.handleMsg (src, encodeCastOwn S v L)).fast.voteMsgs := by
  have hC : ∀ o (F : Fast), ∃ w, (src, w) ∈ (F.recvVote src o).voteMsgs := fun v F => by
    unfold Fast.recvVote
    split_ifs with h
    · rw [inNats_iff] at h
      obtain ⟨⟨a, w⟩, h1, rfl⟩ := List.mem_map.1 h
      exact ⟨w, h1⟩
    · exact ⟨v, List.mem_append_right _ (List.mem_singleton_self _)⟩
  refine ⟨fun o => ?_, fun b hb => ?_, fun S v L hS => ?_⟩
  · have h1 : decodeActivated (encodeVote o) = none := by
      cases o with
      | none => rfl
      | some v =>
        simp only [encodeVote]
        cases ConsensusValSerial.encode v with
        | nil => rfl
        | cons c r =>
          dsimp only
          split_ifs with hb
          · exact decodeActivated_of_ne (fun h => by rw [h] at hb; simp at hb)
          · rfl
    have h2 : (s.handleMsg (src, encodeVote o)).fast.voteMsgs = (s.fast.recvVote src o).voteMsgs := by
      cases o with
      | none => simp [Node.handleMsg, encodeVote, decodeActivated, Fast.recv]
      | some v =>
        have hv := decodeVoteSome_encodeVote_some v
        cases hp : encodeVote (some v) with
        | nil => rw [hp] at hv; simp [decodeVoteSome] at hv
        | cons c r =>
          rw [hp] at h1 hv
          by_cases h252 : c = 252
          · subst h252
            simp [Node.handleMsg, h1, Fast.recv, hv]
          · have hlt248 : c.toNat < 248 ∧ r.length = 63 := by
              unfold decodeVoteSome at hv
              simp only [h252, ite_false] at hv
              split_ifs at hv with hc
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
              exact hc
            have h248 : c ≠ 248 := fun h => by rw [h] at hlt248; simp at hlt248
            have h249 : c ≠ 249 := fun h => by rw [h] at hlt248; simp at hlt248
            have h250 : c ≠ 250 := fun h => by rw [h] at hlt248; simp at hlt248
            have h251 : c ≠ 251 := fun h => by rw [h] at hlt248; simp at hlt248
            have h253 : c ≠ 253 := fun h => by rw [h] at hlt248; simp at hlt248
            have hemp : r.isEmpty = false := by cases r <;> simp_all
            simp [Node.handleMsg, h1, Fast.recv, h248, h249, h250, h251, h252, h253, hemp, hlt248.2, hv]
    rw [h2]
    exact hC o _
  · rw [encodeCast, handleMsg_encodeRow_fast src s b hb]
    exact hC none _
  · rcases handleMsg_encodeCastOwn_fast src s S v L hS with ⟨-, hfast⟩ | ⟨-, hfast⟩
    · rw [hfast, (Fast.recvOwnRow_fields _ _ _).2.2.2.2.2.2.1]
      exact hC none _
    · rw [hfast]
      exact hC none _

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Handling `encodeVoteOwn` records `src` in `voteOwnMsgs`, and immediately records a vote if an
input from `src` is already recorded. -/
theorem handleMsg_voteOwn_rec (src : ℕ) (s : Node) :
    src ∈ (s.handleMsg (src, encodeVoteOwn)).fast.voteOwnMsgs ∧
    ((∃ w, (src, w) ∈ s.fast.inMsgs) →
      ∃ o, (src, o) ∈ (s.handleMsg (src, encodeVoteOwn)).fast.voteMsgs) := by
  have h1 : decodeActivated [0] = none := rfl
  have hfast : (s.handleMsg (src, encodeVoteOwn)).fast = s.fast.recvVoteOwn src := by
    simp [Node.handleMsg, encodeVoteOwn, h1, Fast.recv]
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
/-- Handling an input from `src` when `src ∈ voteOwnMsgs` records a vote for `src` (provided no
input from `src` was recorded yet). -/
theorem handleMsg_input_resolves_voteOwn (src : ℕ) (s : Node) (v : ConsensusVal)
    (hno : ¬ ∃ w, (src, w) ∈ s.fast.inMsgs)
    (hvo : src ∈ s.fast.voteOwnMsgs) :
    ∃ o, (src, o) ∈ (s.handleMsg (src, encodeInput v)).fast.voteMsgs := by
  have h1 : decodeActivated (encodeInput v) = none := rfl
  simp only [Node.handleMsg, h1, encodeInput, Fast.recv, ite_true, ConsensusValSerial.decode_encode]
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
  ((s.fixed nid).sendInput s.proposal).1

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
/-- The fast choice after a send: the recorded messages are kept, the vote and the row are those of
`castVote`, and the state that of `Fast.fix`. -/
theorem fastSend_fast (nid : ℕ) (s : Node) :
    (s.fastSend nid).1.fast.inMsgs = s.fast.inMsgs ∧
    (s.fastSend nid).1.fast.voteMsgs = s.fast.voteMsgs ∧
    (s.fastSend nid).1.fast.pingMsgs = s.fast.pingMsgs ∧
    (s.fastSend nid).1.fast.vote = ((s.preCast nid).castVote
      nid s.proposal s.validVotes (s.troOutputs.lookup 0).isSome).1.vote ∧
    (s.fastSend nid).1.fast.grp = { s.fast.grp with
      row := ((s.preCast nid).castVote nid s.proposal s.validVotes (s.troOutputs.lookup 0).isSome).1.grp.row,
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
    rw [show ((s.fast.fix nid (s.troOutputs.lookup 0).isSome).1.sendInput s.proposal).1 =
      s.preCast nid from rfl, h4]

variable [ConsensusValSerial] in
/-- What the node has sent, after a send. -/
theorem fastSend_sent (nid : ℕ) (s : Node) :
    (s.fastSend nid).1.fast.inSent = (s.preCast nid).inSent ∧
    (s.fastSend nid).1.fast.pingSent = (((s.preCast nid).castVote
      nid s.proposal s.validVotes (s.troOutputs.lookup 0).isSome).1.sendPing s.validVotes).1.pingSent := by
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
  rw [h1]
  exact h1

variable [ConsensusValSerial] in
theorem preSend_ping (nid : ℕ) (s : Node) :
    ((s.preCast nid).castVote nid s.proposal s.validVotes (s.troOutputs.lookup 0).isSome).1.pingSent =
      s.fast.pingSent ∧
    ((s.preCast nid).castVote nid s.proposal s.validVotes (s.troOutputs.lookup 0).isSome).1.inMsgs =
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
/-- A node with the valid inputs of a quorum has sent its ping after a send. -/
theorem fastSend_ping_ready {nid : ℕ} {s : Node} (h : s.fast.ready s.validVotes = true) :
    (s.fastSend nid).1.fast.pingSent = true := by
  rw [(fastSend_sent nid s).2]
  refine Fast.sendPing_ready ?_
  unfold Fast.ready at h ⊢
  rw [(preSend_ping nid s).2]
  exact h

variable [ConsensusValSerial] in
/-- The lock after a send. -/
theorem fastSend_lock (nid : ℕ) (s : Node) :
    (s.fastSend nid).1.fast.lock = (s.fast.lock.send (s.fastSend nid).1.candInput
      (s.troOutputs.lookup 0).isSome).1 ∧
    ∀ q ∈ (s.fast.lock.send (s.fastSend nid).1.candInput (s.troOutputs.lookup 0).isSome).2,
      q ∈ (s.fastSend nid).2 ∨
        ∃ b, q = encodeCand b.2 ∧ (s.fastSend nid).1.fast.grp.state = some (some b) ∧
          encodeState (some b) ∈ (s.fastSend nid).2 := by
  have h : (((s.preCast nid).castVote nid s.proposal s.validVotes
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
theorem fastSend_row {nid : ℕ} {s : Node} {b : Row} (h : (s.fastSend nid).1.fast.grp.row = some b) :
    s.fast.grp.row = some b ∨ ((s.fastSend nid).1.fast.vote = some none ∧ s.fast.vote = none ∧
      b.1 = (s.fast.validInputs s.validVotes).map Prod.fst ∧
      (∀ L, b.2 = .full L → L ⊆ s.validVotes) ∧
      (nid ∈ rowFull b.1 → ∃ L, b.2 = .full L) ∧
      (nid ∈ rowKeep b.1 → nid ∉ rowFull b.1 → ∃ P, b.2 = .pref P) ∧
      s.fast.ready s.validVotes = true ∧
      (s.fast.validInputs s.validVotes).length ≠ participants.length) := by
  rw [(fastSend_fast nid s).2.2.2.2] at h
  have h1 := Fast.castVote_row h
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
/-- A node votes or casts a row once it has the valid inputs of a quorum and its ping has come back. -/
theorem fastSend_vote_ready {nid : ℕ} {s : Node} (hr : s.fast.ready s.validVotes = true)
    (hp : nid ∈ s.fast.pingMsgs) : (s.fastSend nid).1.fast.vote ≠ none := by
  rw [(fastSend_fast nid s).2.2.2.1]
  refine Fast.castVote_ready ?_ ?_
  · unfold Fast.ready at hr ⊢
    rw [(preCast_fields nid s).2.1]
    exact hr
  · rw [(preCast_fields nid s).2.2.2.1]
    exact hp

omit [ConsensusCommittee] in
theorem _root_.Das.Fast.mem_backers [ConsensusValSerial] {F : Fast} {v : ConsensusVal} {j : ℕ} :
    j ∈ F.backers v ↔ j ∈ participants ∧
      ((j, some v) ∈ F.voteMsgs ∨ ∃ b : Row, (j, b) ∈ F.grp.rowMsgs) := by
  unfold Fast.backers
  rw [List.mem_filter, Bool.or_eq_true, inNats_iff, inNats_iff]
  refine and_congr_right fun hp => or_congr ?_ ?_
  · rw [Fast.mem_voters]
    constructor
    · rintro ⟨-, o, h2, h3⟩
      rw [isVoteFor_iff.1 h3] at h2
      exact h2
    · exact fun h => ⟨hp, _, h, isVoteFor_iff.2 rfl⟩
  · rw [Group.mem_casters]
    exact ⟨fun ⟨_, b, h2, _⟩ => ⟨b, h2⟩, fun ⟨b, h2⟩ => ⟨hp, b, h2, rfl⟩⟩

omit [ConsensusCommittee] in
theorem _root_.Das.Fast.backers_mono [ConsensusValSerial] {F F' : Fast}
    (h1 : F.voteMsgs ⊆ F'.voteMsgs) (h2 : F.grp.rowMsgs ⊆ F'.grp.rowMsgs) (v : ConsensusVal) :
    F.backers v ⊆ F'.backers v := fun _ hj =>
  Fast.mem_backers.2 ⟨(Fast.mem_backers.1 hj).1, (Fast.mem_backers.1 hj).2.imp (fun h => h1 h)
    fun ⟨b, h3⟩ => ⟨b, h2 h3⟩⟩

/-- Where a candidate comes from: the commit of the node; or it is valid and backed by a weak quorum, and no
commit to another value can be decided. If none can be decided, it can also be the vote of the node, or its TRO
output if it has not voted for a value. -/
theorem candInput_spec [ConsensusValSerial] {s : Node} {v : ConsensusVal}
    (h : s.candInput = some v) :
    (∃ b, s.fast.grp.state = some (some b) ∧ b.2 = v) ∨
      (v ∈ s.validVotes ∧ IsWeakQuorum (s.fast.backers v) ∧
        ∀ w, w ≠ v → s.fast.grp.Dead w) ∨
      ((∀ w, s.fast.grp.Dead w) ∧ (s.fast.vote = some (some v) ∨
        ((∀ w, s.fast.vote ≠ some (some w)) ∧ s.troInput 0 = some v))) := by
  unfold candInput at h
  split at h
  · next b hb _ => exact .inl ⟨b, hb, Option.some.inj h⟩
  · split_ifs at h with hq
    split at h
    · next ho =>
      refine .inr (.inr ⟨fun w => Group.dead_of_not_open hq (by rw [ho]; simp), ?_⟩)
      unfold fallback at h
      split at h
      · next w hw =>
        obtain ⟨-, -, rfl⟩ := Option.map_eq_some_iff.1 h
        exact .inl hw
      · next hne => exact .inr ⟨hne, h⟩
    · next b l ho =>
      split_ifs at h with hc
      rw [Bool.and_eq_true, Bool.and_eq_true, isWeakQuorumB_eq, decide_eq_true_iff, List.all_eq_true] at hc
      cases h
      refine .inr (.inl ⟨mem_of_isValid hc.1.1, hc.2, fun w hne => Group.dead_of_not_open hq ?_⟩)
      intro c hm
      rw [ho] at hm
      rcases List.mem_cons.1 hm with rfl | hm
      · exact Ne.symm hne
      · have hcv : c.2 = b.2 := Option.some.inj (isVoteFor_iff.1 (hc.1.2 c hm))
        rw [hcv]
        exact Ne.symm hne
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

variable [ConsensusValSerial] in
/-- The messages of the fast choice. -/
theorem mem_fastSend {nid : ℕ} {s : Node} {p : ByteString} (h : p ∈ (s.fastSend nid).2) :
    ((∃ v, s.proposal = some v ∧ p = encodeInput v) ∨ p = encodePing ∨
      (∃ o, (s.fastSend nid).1.fast.vote = some o ∧ p = encodeVote o) ∨
      ∃ v, s.proposal = some v ∧ (s.fastSend nid).1.fast.vote = some (some v) ∧ p = encodeVoteOwn) ∨
      ((∃ v, (s.fastSend nid).1.fast.lock.cand = some v ∧ p = encodeCand v) ∨
      ∃ o, (s.fastSend nid).1.fast.lock.mark = some o ∧ p = encodeMark o) ∨
      (∃ b, (s.fastSend nid).1.fast.grp.row = some b ∧
        (s.fastSend nid).1.fast.vote = some none ∧ p = encodeCast b) ∨
      (∃ S v L, s.proposal = some v ∧ (s.fastSend nid).1.fast.grp.row = some (S, .full (v :: L)) ∧
        (s.fastSend nid).1.fast.vote = some none ∧ p = encodeCastOwn S v L) ∨
      (∃ o, (s.fastSend nid).1.fast.grp.state = some o ∧
        (s.fastSend nid).1.fast.grp.stateSent = true ∧ p = encodeState o) ∨
      (∃ b, (s.fastSend nid).1.fast.grp.state = some (some b) ∧ p = encodeAck b.1) ∨
      (∃ b, (s.fastSend nid).1.fast.grp.state = some (some b) ∧
        (s.fastSend nid).1.fast.vote = some (some b.2) ∧ p = encodeCommitVote) ∨
      ∃ b idx S L, (s.fastSend nid).1.fast.grp.state = some (some b) ∧
        s.fast.grp.row = some (S, .full L) ∧
        L[idx]? = some b.2 ∧ p = encodeCommitRow idx := by
  rcases List.mem_append.1 h with h | h
  swap
  · exact .inr (.inl (Lock.mem_send (List.mem_filter.1 h).1))
  rcases List.mem_append.1 h with h | h
  swap
  · exact .inl (.inr (.inl (Fast.mem_sendPing h)))
  rcases List.mem_append.1 h with h | h
  swap
  · rcases Fast.mem_castVote h with ⟨o, h1, h2⟩ | ⟨v, hp, h1, h2⟩ | ⟨b, h1, h2, h3⟩ |
        ⟨S, v, L, hp, h1, h2, h3⟩
    · exact .inl (.inr (.inr (.inl ⟨o, (fastSend_fast nid s).2.2.2.1.trans h1, h2⟩)))
    · exact .inl (.inr (.inr (.inr ⟨v, hp, (fastSend_fast nid s).2.2.2.1.trans h1, h2⟩)))
    · refine .inr (.inr (.inl ⟨b, ?_, (fastSend_fast nid s).2.2.2.1.trans h2, h3⟩))
      rw [(fastSend_fast nid s).2.2.2.2]
      exact h1
    · refine .inr (.inr (.inr (.inl ⟨S, v, L, hp, ?_, (fastSend_fast nid s).2.2.2.1.trans h2, h3⟩)))
      rw [(fastSend_fast nid s).2.2.2.2]
      exact h1
  rcases List.mem_append.1 h with h | h
  · rcases Fast.mem_fix h with ⟨o, h1, h1s, h2⟩ | ⟨b, h1, h2⟩ | ⟨b, h1, hv, h2⟩ |
        ⟨b, idx, S, L, h1, hr, hget, h2⟩
    · refine .inr (.inr (.inr (.inr (.inl ⟨o, ?_, ?_, h2⟩))))
      · rw [(fastSend_fast nid s).2.2.2.2]
        exact h1
      · rw [(fastSend_fast nid s).2.2.2.2]
        exact h1s
    · refine .inr (.inr (.inr (.inr (.inr (.inl ⟨b, ?_, h2⟩)))))
      rw [(fastSend_fast nid s).2.2.2.2]
      exact h1
    · refine .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨b, ?_, fastSend_vote_mono hv, h2⟩))))))
      rw [(fastSend_fast nid s).2.2.2.2]
      exact h1
    · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨b, idx, S, L, ?_, hr, hget, h2⟩))))))
      rw [(fastSend_fast nid s).2.2.2.2]
      exact h1
  · unfold Fast.sendInput at h
    split at h
    · next v _ hv => exact .inl (.inl ⟨v, hv, List.mem_singleton.1 h⟩)
    · simp at h

variable [ConsensusValSerial] in
/-- A new row and a newly broadcast full state are sent. -/
theorem fastSend_grp_new {nid : ℕ} {s : Node} :
    (∀ b, (s.fastSend nid).1.fast.grp.row = some b →
      s.fast.grp.row = some b ∨ encodeCast b ∈ (s.fastSend nid).2 ∨
        ∃ v L, s.proposal = some v ∧ b = (b.1, .full (v :: L)) ∧
          (s.fastSend nid).1.fast.inSent = true ∧ encodeCastOwn b.1 v L ∈ (s.fastSend nid).2) ∧
    ∀ o, (s.fastSend nid).1.fast.grp.state = some o →
      (s.fastSend nid).1.fast.grp.stateSent = true →
      (s.fast.grp.state = some o ∧ s.fast.grp.stateSent = true) ∨ encodeState o ∈ (s.fastSend nid).2 := by
  have hrow := (fastSend_fast nid s).2.2.2.2
  refine ⟨fun b h => ?_, fun o h hs => ?_⟩
  · rw [hrow] at h
    rcases Fast.castVote_new h with h | h | ⟨v, L, hp, hb, hown⟩
    · exact .inl ((preCast_fields nid s).2.2.1.symm.trans h)
    · exact .inr (.inl (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))))
    · refine .inr (.inr ⟨v, L, hp, hb, ?_,
        List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hown))⟩)
      rw [(fastSend_sent nid s).1]
      unfold preCast Fast.sendInput
      cases hfi : (s.fixed nid).inSent <;> simp [hfi, hp]
  · rw [hrow] at h hs
    exact (Fast.fix_new h hs).imp id fun h => List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ h)))

variable [ConsensusValSerial] in
/-- A new vote is sent, as a vote, own-proposal vote, or with the row of the node. -/
theorem fastSend_vote_new {nid : ℕ} {s : Node} {o : Option ConsensusVal}
    (h : (s.fastSend nid).1.fast.vote = some o) :
    s.fast.vote = some o ∨ encodeVote o ∈ (s.fastSend nid).2 ∨
      (∃ v, s.proposal = some v ∧ o = some v ∧ (s.fastSend nid).1.fast.inSent = true ∧
        encodeVoteOwn ∈ (s.fastSend nid).2) ∨
      (o = none ∧ ∃ b, (s.fastSend nid).1.fast.grp.row = some b ∧
        (encodeCast b ∈ (s.fastSend nid).2 ∨
          ∃ v L, s.proposal = some v ∧ b = (b.1, .full (v :: L)) ∧
            encodeCastOwn b.1 v L ∈ (s.fastSend nid).2)) := by
  rw [(fastSend_fast nid s).2.2.2.1] at h
  rw [(fastSend_fast nid s).2.2.2.2]
  have hm : ((s.preCast nid).castVote nid s.proposal s.validVotes (s.troOutputs.lookup 0).isSome).2 ⊆
      (s.fastSend nid).2 := fun _ h =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
  rcases Fast.castVote_vote_new h with h | h | ⟨v, hp, ho, hvo⟩ | ⟨h1, b, h2, h3 | ⟨v, L, hp, hb, h3⟩⟩
  · exact .inl ((preCast_fields nid s).1.symm.trans h)
  · exact .inr (.inl (hm h))
  · refine .inr (.inr (.inl ⟨v, hp, ho, ?_, hm hvo⟩))
    rw [(fastSend_sent nid s).1]
    unfold preCast Fast.sendInput
    cases hfi : (s.fixed nid).inSent <;> simp [hfi, hp]
  · exact .inr (.inr (.inr ⟨h1, b, h2, .inl (hm h3)⟩))
  · exact .inr (.inr (.inr ⟨h1, b, h2, .inr ⟨v, L, hp, hb, hm h3⟩⟩))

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
theorem decodeActivated_input (q : ByteString) : decodeActivated (248 :: q) = none := rfl

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
theorem decodeActivated_encodeInput (v : ConsensusVal) :
    decodeActivated (encodeInput v) = none := decodeActivated_input _

omit [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
theorem decodeActivated_encodePing : decodeActivated encodePing = none := rfl

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
theorem decodeActivated_encodeVote (o : Option ConsensusVal) :
    decodeActivated (encodeVote o) = none := by
  cases o with
  | none => rfl
  | some v =>
    simp only [encodeVote]
    cases ConsensusValSerial.encode v with
    | nil => rfl
    | cons c r =>
      dsimp only
      split_ifs with hb
      · exact decodeActivated_of_ne (fun h => by rw [h] at hb; simp at hb)
      · rfl

/-- The messages of `J`: a send by an honest node broadcasts `<Activated, r>` for the newly
activated rounds, its input, its ping, its vote and the messages of the group decision and of the lock, and byzantine nodes send
anything. -/
theorem step_sent {st st' : (impl f).State} (h : (impl f).sem.step st st') :
    ∀ msg ∈ st'.1.1.sent, msg ∈ st.1.1.sent ∨ nodeIsByz msg.1 = true ∨
      (∃ r ∈ ((impl f).node st msg.1).activate.2, msg.2 = encodeActivated r ∧
        (impl f).node st' msg.1 = (((impl f).node st msg.1).activate.1.fastSend msg.1).1) ∨
      (∃ v, ((impl f).node st msg.1).proposal = some v ∧ msg.2 = encodeInput v) ∨
      msg.2 = encodePing ∨
      (∃ o, ((impl f).node st' msg.1).fast.vote = some o ∧ msg.2 = encodeVote o) ∨
      (∃ v, ((impl f).node st msg.1).proposal = some v ∧
        ((impl f).node st' msg.1).fast.vote = some (some v) ∧ msg.2 = encodeVoteOwn) ∨
      (∃ v, ((impl f).node st' msg.1).fast.lock.cand = some v ∧ msg.2 = encodeCand v) ∨
      (∃ o, ((impl f).node st' msg.1).fast.lock.mark = some o ∧ msg.2 = encodeMark o) ∨
      (∃ b, ((impl f).node st' msg.1).fast.grp.row = some b ∧
        ((impl f).node st' msg.1).fast.vote = some none ∧ msg.2 = encodeCast b) ∨
      (∃ S v L, ((impl f).node st msg.1).proposal = some v ∧
        ((impl f).node st' msg.1).fast.grp.row = some (S, .full (v :: L)) ∧
        ((impl f).node st' msg.1).fast.vote = some none ∧ msg.2 = encodeCastOwn S v L) ∨
      (∃ o, ((impl f).node st' msg.1).fast.grp.state = some o ∧
        ((impl f).node st' msg.1).fast.grp.stateSent = true ∧ msg.2 = encodeState o) ∨
      (∃ b, ((impl f).node st' msg.1).fast.grp.state = some (some b) ∧ msg.2 = encodeAck b.1) ∨
      (∃ b, ((impl f).node st' msg.1).fast.grp.state = some (some b) ∧
        ((impl f).node st' msg.1).fast.vote = some (some b.2) ∧ msg.2 = encodeCommitVote) ∨
      ∃ b idx S L, ((impl f).node st' msg.1).fast.grp.state = some (some b) ∧
        ((impl f).node st msg.1).fast.grp.row = some (S, .full L) ∧
        L[idx]? = some b.2 ∧ msg.2 = encodeCommitRow idx := by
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
                ⟨o, ho, hos, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨b, hb, hv, rfl⟩ | ⟨b, idx, S, L, hb, hr, hget, rfl⟩
              · rw [(Node.activate_eq _).1] at hv
                exact .inr (.inr (.inr (.inl ⟨v, hv, rfl⟩)))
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
              · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨b, ?_, rfl⟩))))))))))))
                exact (congrArg (fun x : Node => x.fast.grp.state) hnode).trans hb
              · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨b, ?_, ?_, rfl⟩)))))))))))))
                · exact (congrArg (fun x : Node => x.fast.grp.state) hnode).trans hb
                · exact (congrArg (fun x : Node => x.fast.vote) hnode).trans hv
              · rw [(Node.activate_eq _).1] at hr
                refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨b, idx, S, L, ?_, hr, hget, rfl⟩)))))))))))))
                exact (congrArg (fun x : Node => x.fast.grp.state) hnode).trans hb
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

/-- Invariants of the fast choice. Honest nodes send their proposal as input and their vote as vote,
and the recorded inputs and votes of honest nodes are their proposals and votes. The value of a vote is a
valid vote and has been proposed. One input is recorded for each sender. -/
structure FastInv (st : (impl f).State) : Prop where
  sent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ q, msg.2 = 248 :: q →
    ∃ v, ((impl f).node st msg.1).proposal = some v ∧ q = ConsensusValSerial.encode v
  recv : ∀ n, ∀ e ∈ ((impl f).node st n).fast.inMsgs, nodeIsByz e.1 = false →
    ((impl f).node st e.1).proposal = some e.2
  blankSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → msg.2 = [3] →
    ((impl f).node st msg.1).fast.vote = some none
  voteSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ v, decodeVoteSome msg.2 = some v →
    ((impl f).node st msg.1).fast.vote = some (some v)
  castSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ b,
    decodeRow participants.length msg.2 = some b →
    ((impl f).node st msg.1).fast.vote = some none
  ownCastSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ b,
    decodeOwnRow participants.length msg.2 = some b →
    ((impl f).node st msg.1).fast.vote = some none
  voteOwnSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → msg.2 = encodeVoteOwn →
    ∃ v, ((impl f).node st msg.1).proposal = some v ∧
      ((impl f).node st msg.1).fast.vote = some (some v)
  voteOwnRecv : ∀ n, ∀ j ∈ ((impl f).node st n).fast.voteOwnMsgs, nodeIsByz j = false →
    ∃ v, ((impl f).node st j).proposal = some v ∧ ((impl f).node st j).fast.vote = some (some v)
  voteRecv : ∀ n, ∀ e ∈ ((impl f).node st n).fast.voteMsgs, nodeIsByz e.1 = false →
    ((impl f).node st e.1).fast.vote = some e.2
  vote : ∀ n v, ((impl f).node st n).fast.vote = some (some v) →
    n ∈ participants ∧ v ∈ ((impl f).node st n).validVotes ∧ FastProposed f st v
  nodup : ∀ n, (((impl f).node st n).fast.inMsgs.map Prod.fst).Nodup

theorem das_fastInv {st : (impl f).State} (hval : (impl f).sem.ValidState st) : FastInv st := by
  induction hval with
  | init =>
    refine ⟨fun msg hm => ?_, fun n e h => ?_, fun msg hm => ?_, fun msg hm => ?_, fun msg hm => ?_,
      fun msg hm => ?_, fun msg hm => ?_, fun n j h => ?_, fun n e h => ?_, fun n v h => ?_,
      fun n => ?_⟩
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
    have hin : ∀ n v, (∃ j ∈ participants, (j, v) ∈ ((impl f).node st n).fast.inMsgs) →
        FastProposed f st' v := by
      rintro n v ⟨j, hj, h2⟩
      refine hfp v ?_
      cases hb : nodeIsByz j with
      | true => exact .inr (.inl ⟨j, hj, hb⟩)
      | false => exact .inl ⟨j, hb, ih.recv n _ h2 hb⟩
    refine ⟨fun msg hm hh q hq => ?_, fun n e h hh => ?_, fun msg hm hh hq => ?_,
      fun msg hm hh q hq => ?_, fun msg hm hh c hc => ?_, fun msg hm hh c hc => ?_,
      fun msg hm hh hq => ?_, fun n j h hh => ?_,
      fun n e h hh => ?_, fun n v h => ?_, fun n => ?_⟩
    -- 1. sent
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, hv, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ |
          ⟨S, v, L, -, -, -, he⟩ | ⟨o, -, -, he⟩ | ⟨b, -, he⟩ | ⟨b, -, -, he⟩ |
          ⟨b, idx, S, L, -, -, -, he⟩
      · obtain ⟨v, h1, h2⟩ := ih.sent msg hm hh q hq
        exact ⟨v, hpm _ _ h1, h2⟩
      · rw [hh] at hb; cases hb
      · rw [hq] at he; simp [encodeActivated] at he
      · rw [hq] at he
        simp only [encodeInput, List.cons.injEq, true_and] at he
        exact ⟨v, hpm _ _ hv, he⟩
      · rw [hq] at he; simp [encodePing] at he
      · rw [hq] at he; exact absurd he.symm (encodeVote_ne_high (.inl rfl))
      · rw [hq] at he; simp [encodeVoteOwn] at he
      · rw [hq] at he; simp [encodeCand] at he
      · rw [hq] at he; cases o <;> simp [encodeMark] at he
      · rw [hq] at he; exact absurd he.symm (encodeRow_ne_high (.inl rfl))
      · rw [hq] at he; exact absurd he.symm (encodeCastOwn_ne_high (.inl rfl))
      · rw [hq] at he
        cases o with
        | none => simp [encodeState] at he
        | some b => exact absurd he.symm (encodeBallot_ne_high (.inl rfl))
      · rw [hq] at he; exact absurd he.symm (encodeAck_ne_high (.inl rfl))
      · rw [hq] at he; simp [encodeCommitVote] at he
      · rw [hq] at he; exact absurd he.symm (encodeCommitRow_ne_high (.inl rfl))
    -- 2. recv
    · have hold : e ∈ ((impl f).node st n).fast.inMsgs →
          ((impl f).node st' e.1).proposal = some e.2 := fun h => hpm _ _ (ih.recv n e h hh)
      rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · rw [e1, (Node.fastSend_fast _ _).1] at h; exact hold h
      · rw [e1] at h
        rcases Node.handleMsg_inMsgs h with h | ⟨q, rfl, hd⟩
        · exact hold h
        · obtain ⟨v, h1, rfl⟩ := ih.sent _ hm hh q rfl
          rw [ConsensusValSerial.decode_encode] at hd
          rw [← hd]
          exact hpm _ _ h1
    -- 3. blankSent
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, hv, he⟩ | he |
          ⟨o, ho, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ |
          ⟨S, v, L, -, -, -, he⟩ | ⟨o, -, -, he⟩ | ⟨b, -, he⟩ | ⟨b, -, -, he⟩ |
          ⟨b, idx, S, L, -, -, -, he⟩
      · exact step_vote_mono hstep (ih.blankSent msg hm hh hq)
      · rw [hh] at hb; cases hb
      · rw [hq] at he; simp [encodeActivated] at he
      · rw [hq] at he; simp [encodeInput] at he
      · rw [hq] at he; simp [encodePing] at he
      · rw [hq] at he
        cases o with
        | none => exact ho
        | some v =>
          exact absurd he.symm (by
            simp only [encodeVote]
            cases hev : ConsensusValSerial.encode v with
            | nil => simp
            | cons b r =>
              dsimp only
              split_ifs with hb
              · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
                intro h; have := (List.cons.inj h).2; rw [this] at hb; simp at hb
              · simp)
      · rw [hq] at he; simp [encodeVoteOwn] at he
      · rw [hq] at he; simp [encodeCand] at he
      · rw [hq] at he; cases o <;> simp [encodeMark] at he
      · rw [hq] at he; exact absurd he.symm (encodeRow_ne_single (.inl (by decide)) (.inl (by decide)))
      · rw [hq] at he; exact absurd he.symm (encodeCastOwn_ne_single (.inl (by decide)) (.inl (by decide)))
      · rw [hq] at he
        cases o with
        | none => simp [encodeState] at he
        | some b => exact absurd he.symm (encodeBallot_ne_single (.inl (by decide)))
      · rw [hq] at he; exact absurd he.symm (encodeAck_ne_single (.inl (by decide)))
      · rw [hq] at he; simp [encodeCommitVote] at he
      · rw [hq] at he; exact absurd he.symm (encodeCommitRow_ne_tag (.inl (by decide)))
    -- 4. voteSent
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, hv, he⟩ | he |
          ⟨o, ho, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ |
          ⟨S, v, L, -, -, -, he⟩ | ⟨o, -, -, he⟩ | ⟨b, -, he⟩ | ⟨b, -, -, he⟩ |
          ⟨b, idx, S, L, -, -, -, he⟩
      · exact step_vote_mono hstep (ih.voteSent msg hm hh q hq)
      · rw [hh] at hb; cases hb
      · rw [he] at hq; simp [encodeActivated, decodeVoteSome] at hq
      · rw [he] at hq; simp [encodeInput, decodeVoteSome] at hq
      · rw [he] at hq; simp [encodePing, decodeVoteSome] at hq
      · rw [he] at hq
        cases o with
        | none => simp [encodeVote, decodeVoteSome] at hq
        | some v =>
          rw [decodeVoteSome_encodeVote_some] at hq
          cases hq
          exact ho
      · rw [he] at hq; simp [encodeVoteOwn, decodeVoteSome] at hq
      · rw [he] at hq; simp [encodeCand, decodeVoteSome] at hq
      · rw [he] at hq; cases o <;> simp [encodeMark, decodeVoteSome] at hq
      · rw [he, encodeCast, decodeVoteSome_encodeRow] at hq; cases hq
      · rw [he, decodeVoteSome_encodeCastOwn] at hq; cases hq
      · rw [he] at hq
        cases o with
        | none => simp [encodeState, decodeVoteSome] at hq
        | some b => rw [encodeState, decodeVoteSome_encodeBallot] at hq; cases hq
      · rw [he, decodeVoteSome_encodeAck] at hq; cases hq
      · rw [he] at hq; simp [encodeCommitVote, decodeVoteSome] at hq
      · rw [he, decodeVoteSome_encodeCommitRow] at hq; cases hq
    -- 5. castSent
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, hv, he⟩ | he |
          ⟨o, ho, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, hv, he⟩ |
          ⟨S, v, L, -, -, hv, he⟩ | ⟨o, -, -, he⟩ | ⟨b, -, he⟩ | ⟨b, -, -, he⟩ |
          ⟨b, idx, S, L, -, -, -, he⟩
      · exact step_vote_mono hstep (ih.castSent msg hm hh c hc)
      · rw [hh] at hb; cases hb
      · rw [he] at hc; simp [encodeActivated, decodeRow] at hc
      · rw [he] at hc; simp [encodeInput, decodeRow] at hc
      · rw [he] at hc; simp [encodePing, decodeRow] at hc
      · rw [he, decodeRow_encodeVote] at hc; cases hc
      · rw [he] at hc; simp [encodeVoteOwn, decodeRow] at hc
      · rw [he] at hc; simp [encodeCand, decodeRow] at hc
      · rw [he] at hc; cases o <;> simp [encodeMark, decodeRow] at hc
      · exact hv
      · exact hv
      · rw [he] at hc
        cases o with
        | none => simp [encodeState, decodeRow] at hc
        | some b => rw [encodeState, decodeRow_encodeBallot] at hc; cases hc
      · rw [he, decodeRow_encodeAck] at hc; cases hc
      · rw [he] at hc; simp [encodeCommitVote, decodeRow] at hc
      · rw [he, decodeRow_encodeCommitRow] at hc; cases hc
    -- 6. ownCastSent
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, hv, he⟩ | he |
          ⟨o, ho, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ |
          ⟨S, v, L, -, -, hv, he⟩ | ⟨o, -, -, he⟩ | ⟨b, -, he⟩ | ⟨b, -, -, he⟩ |
          ⟨b, idx, S, L, -, -, -, he⟩
      · exact step_vote_mono hstep (ih.ownCastSent msg hm hh c hc)
      · rw [hh] at hb; cases hb
      · rw [he] at hc; simp [encodeActivated, decodeOwnRow] at hc
      · rw [he] at hc; simp [encodeInput, decodeOwnRow] at hc
      · rw [he] at hc; simp [encodePing, decodeOwnRow] at hc
      · rw [he, decodeOwnRow_encodeVote] at hc; cases hc
      · rw [he] at hc; simp [encodeVoteOwn, decodeOwnRow] at hc
      · rw [he] at hc; simp [encodeCand, decodeOwnRow] at hc
      · rw [he] at hc; cases o <;> simp [encodeMark, decodeOwnRow] at hc
      · rw [he, encodeCast, decodeOwnRow_encodeRow] at hc; cases hc
      · exact hv
      · rw [he] at hc
        cases o with
        | none => simp [encodeState, decodeOwnRow] at hc
        | some b => rw [encodeState, decodeOwnRow_encodeBallot] at hc; cases hc
      · rw [he, decodeOwnRow_encodeAck] at hc; cases hc
      · rw [he] at hc; simp [encodeCommitVote, decodeOwnRow] at hc
      · rw [he, decodeOwnRow_encodeCommitRow] at hc; cases hc
    -- 7. voteOwnSent
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, hv, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, hpv, hv, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ |
          ⟨S, v, L, -, -, -, he⟩ | ⟨o, -, -, he⟩ | ⟨b, -, he⟩ | ⟨b, -, -, he⟩ |
          ⟨b, idx, S, L, -, -, -, he⟩
      · obtain ⟨v, h1, h2⟩ := ih.voteOwnSent msg hm hh hq
        exact ⟨v, hpm _ _ h1, step_vote_mono hstep h2⟩
      · rw [hh] at hb; cases hb
      · rw [hq] at he; simp [encodeVoteOwn, encodeActivated] at he
      · rw [hq] at he; simp [encodeVoteOwn, encodeInput] at he
      · rw [hq] at he; simp [encodeVoteOwn, encodePing] at he
      · rw [hq] at he; exact absurd he.symm (encodeVote_ne_single (by decide) (by decide))
      · exact ⟨v, hpm _ _ hpv, hv⟩
      · rw [hq] at he; simp [encodeVoteOwn, encodeCand] at he
      · rw [hq] at he; cases o <;> simp [encodeVoteOwn, encodeMark] at he
      · rw [hq] at he; exact absurd he.symm (encodeRow_ne_single (.inl (by decide)) (.inl (by decide)))
      · rw [hq] at he; exact absurd he.symm (encodeCastOwn_ne_single (.inl (by decide)) (.inl (by decide)))
      · rw [hq] at he
        cases o with
        | none => simp [encodeVoteOwn, encodeState] at he
        | some b => exact absurd he.symm (encodeBallot_ne_single (.inl (by decide)))
      · rw [hq] at he; exact absurd he.symm (encodeAck_ne_single (.inl (by decide)))
      · rw [hq] at he; simp [encodeVoteOwn, encodeCommitVote] at he
      · rw [hq] at he; exact absurd he.symm (encodeCommitRow_ne_tag (.inl (by decide)))
    -- 8. voteOwnRecv
    · have hold : j ∈ ((impl f).node st n).fast.voteOwnMsgs →
          ∃ v, ((impl f).node st' j).proposal = some v ∧
            ((impl f).node st' j).fast.vote = some (some v) := fun h => by
        obtain ⟨v, h1, h2⟩ := ih.voteOwnRecv n j h hh
        exact ⟨v, hpm _ _ h1, step_vote_mono hstep h2⟩
      rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · rw [e1, Node.fastSend_voteOwnMsgs] at h; exact hold h
      · rw [e1] at h
        rcases (Node.handleMsg_voteOwnMsgs msg _).2 j h with h | rfl
        · exact hold h
        · obtain ⟨v, h1, h2⟩ := ih.voteOwnSent _ hm hh rfl
          exact ⟨v, hpm _ _ h1, step_vote_mono hstep h2⟩
    -- 9. voteRecv
    · have hold : e ∈ ((impl f).node st n).fast.voteMsgs →
          ((impl f).node st' e.1).fast.vote = some e.2 := fun h =>
        step_vote_mono hstep (ih.voteRecv n e h hh)
      rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · rw [e1, (Node.fastSend_fast _ _).2.1] at h; exact hold h
      · rw [e1] at h
        rcases Node.handleMsg_voteMsgs h with h | ⟨rfl, hd⟩ | ⟨v, hsrc, hdec, hv⟩ |
            ⟨b, hsrc, hdec, hd⟩ | ⟨b, hsrc, hdec, hd⟩ | ⟨v, rfl, hinv, hv⟩ |
            ⟨q, v, rfl, hdq, hvo, hv⟩
        · exact hold h
        · rw [hd]; exact step_vote_mono hstep (ih.blankSent _ hm hh rfl)
        · rw [hv, ← hsrc]; exact step_vote_mono hstep (ih.voteSent msg hm (hsrc ▸ hh) v hdec)
        · rw [hd, ← hsrc]; exact step_vote_mono hstep (ih.castSent msg hm (hsrc ▸ hh) b hdec)
        · rw [hd, ← hsrc]; exact step_vote_mono hstep (ih.ownCastSent msg hm (hsrc ▸ hh) b hdec)
        · rw [hv]
          have hvp := ih.recv n _ hinv hh
          obtain ⟨v', hv'p, hv'v⟩ := ih.voteOwnSent _ hm hh rfl
          rw [hvp] at hv'p
          cases hv'p
          exact step_vote_mono hstep hv'v
        · rw [hv]
          obtain ⟨w, hwp, rfl⟩ := ih.sent _ hm hh q rfl
          rw [ConsensusValSerial.decode_encode] at hdq
          cases hdq
          obtain ⟨v', hv'p, hv'v⟩ := ih.voteOwnRecv n _ hvo hh
          rw [hwp] at hv'p
          cases hv'p
          exact step_vote_mono hstep hv'v
    · rcases step_vote_new hstep h with h | ⟨h1, -, -, h2, h3⟩
      · obtain ⟨h1, h2, h3⟩ := ih.vote n v h
        exact ⟨h1, hvm n h2, hfp v h3⟩
      · exact ⟨h1, hvm n h2, hin n v h3⟩
    · rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1]; exact ih.nodup n
      · rw [e1, (Node.fastSend_fast _ _).1]; exact ih.nodup n
      · rw [e1]; exact (Node.handleMsg_msgs msg _).2.2 (ih.nodup n)

/-! ### The group decision -/

/-- The state of the group decision of a node changes only by deliveries and sends. -/
theorem step_grp {st st' : (impl f).State} (hstep : (impl f).sem.step st st') (n : ℕ) :
    ((impl f).node st' n).fast.grp = ((impl f).node st n).fast.grp ∨ (n ∈ participants ∧
      (((impl f).node st' n).fast = (((impl f).node st n).fastSend n).1.fast ∨
        ∃ msg ∈ st.1.1.sent, (impl f).node st' n = ((impl f).node st n).handleMsg msg)) :=
  (step_fast hstep n).imp (fun h => by rw [h]) id

/-- The reports of the honest members of the group of `b` certify its value: each has voted for it or cast a
row for the group, every honest member of `rowFull b.1` that cast a row includes `b.2` in its full list,
and `b.2` is the smallest common value of every full-full pair and every full-prefix pair. -/
structure Certified (st : (impl f).State) (b : Ballot) : Prop where
  report : ∀ j ∈ b.1, nodeIsByz j = false → ((impl f).node st j).fast.vote = some (some b.2) ∨
    ∃ body, ((impl f).node st j).fast.grp.row = some (b.1, body)
  keep : ∀ j ∈ rowFull b.1, nodeIsByz j = false → ((impl f).node st j).fast.vote = some (some b.2) ∨
    ∃ L, ((impl f).node st j).fast.grp.row = some (b.1, .full L) ∧ b.2 ∈ L
  pairFull : ∀ j ∈ rowFull b.1, ∀ k ∈ rowFull b.1, j ≠ k → nodeIsByz j = false → nodeIsByz k = false →
    ∀ L K, ((impl f).node st j).fast.grp.row = some (b.1, .full L) →
      ((impl f).node st k).fast.grp.row = some (b.1, .full K) → minVal (common L K) = some b.2
  pairPref : ∀ j ∈ rowFull b.1, ∀ k ∈ rowKeep b.1, k ∉ rowFull b.1 →
    nodeIsByz j = false → nodeIsByz k = false →
    ∀ L P, ((impl f).node st j).fast.grp.row = some (b.1, .full L) →
      ((impl f).node st k).fast.grp.row = some (b.1, .pref P) → minVal (commonPref L P) = some b.2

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
    ∃ v, ((impl f).node st msg.1).proposal = some v ∧
      ((impl f).node st msg.1).fast.grp.row = some (c.1, .full (v :: c.2))
  rowRecv : ∀ n, ∀ e ∈ ((impl f).node st n).fast.grp.rowMsgs, nodeIsByz e.1 = false →
    ((impl f).node st e.1).fast.grp.row = some e.2
  ownRowRecv : ∀ n, ∀ e ∈ ((impl f).node st n).fast.grp.ownRowMsgs, nodeIsByz e.1 = false →
    ∃ v, ((impl f).node st e.1).proposal = some v ∧
      ((impl f).node st e.1).fast.grp.row = some (e.2.1, .full (v :: e.2.2))
  noneSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → msg.2 = [4] →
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
  commitVoteSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → msg.2 = encodeCommitVote →
    ∃ b, ((impl f).node st msg.1).fast.grp.state = some (some b) ∧
      ((impl f).node st msg.1).fast.vote = some (some b.2)
  commitVoteRecv : ∀ n, ∀ j ∈ ((impl f).node st n).fast.grp.commitVoteMsgs, nodeIsByz j = false →
    ∃ b, ((impl f).node st j).fast.grp.state = some (some b) ∧
      ((impl f).node st j).fast.vote = some (some b.2)
  commitRowSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ idx,
    decodeCommitRow msg.2 = some idx →
    ∃ b S L, ((impl f).node st msg.1).fast.grp.state = some (some b) ∧
      ((impl f).node st msg.1).fast.grp.row = some (S, .full L) ∧ L[idx]? = some b.2
  commitRowRecv : ∀ n, ∀ e ∈ ((impl f).node st n).fast.grp.commitRowMsgs, nodeIsByz e.1 = false →
    ∃ b S L, ((impl f).node st e.1).fast.grp.state = some (some b) ∧
      ((impl f).node st e.1).fast.grp.row = some (S, .full L) ∧ L[e.2]? = some b.2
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
    n ∈ participants ∧ b.1.length ≤ participants.length ∧
      ((b.1 = [] ∧ ∃ q, IsQuorum q ∧ ∀ j ∈ q, nodeIsByz j = false →
          ((impl f).node st j).fast.vote = some (some b.2)) ∨
        (IsQuorum b.1 ∧ n ∈ b.1 ∧ Certified st b))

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
    (F.recvOwnRow src b).grp.ackMsgs = F.grp.ackMsgs ∧
    (F.recvOwnRow src b).grp.commitVoteMsgs = F.grp.commitVoteMsgs ∧
    (F.recvOwnRow src b).grp.commitRowMsgs = F.grp.commitRowMsgs ∧
    (∀ e ∈ (F.recvOwnRow src b).grp.ownRowMsgs, e ∈ F.grp.ownRowMsgs ∨ e = (src, b)) ∧
    (∀ e ∈ (F.recvOwnRow src b).grp.rowMsgs, e ∈ F.grp.rowMsgs ∨
      ∃ v, (src, v) ∈ F.inMsgs ∧ e = (src, (b.1, .full (v :: b.2)))) := by
  have hVg : (F.recvVote src none).grp = F.grp := by unfold Fast.recvVote; split_ifs <;> rfl
  have hVi : (F.recvVote src none).inMsgs = F.inMsgs := Fast.recvVote_inMsgs _ _ _
  unfold Fast.recvOwnRow
  dsimp only
  rw [hVg, hVi]
  have hO := Group.recvOwnRowRaw_fields src b F.grp
  cases hf : F.inMsgs.find? fun m => decide (m.1 = src) with
  | none =>
    exact ⟨hO.1, hO.2.1, hO.2.2.1, hO.2.2.2.1 ▸ List.Subset.refl _, hO.2.2.2.2.2.2.2.2.1,
      hO.2.2.2.2.1, hO.2.2.2.2.2.1, hO.2.2.2.2.2.2.1, hO.2.2.2.2.2.2.2.1,
      hO.2.2.2.2.2.2.2.2.2, fun e he => .inl (hO.2.2.2.1 ▸ he)⟩
  | some p =>
    have hp1 : p.1 = src := by
      have := List.find?_some hf
      simpa using this
    have hpm : (src, p.2) ∈ F.inMsgs := hp1 ▸ List.mem_of_find?_eq_some hf
    have hR := (Group.recv_fields src (F.grp.recvOwnRowRaw src b)).1 (b.1, .full (p.2 :: b.2))
    refine ⟨hR.1.trans hO.1, hR.2.1.trans hO.2.1, hR.2.2.1.trans hO.2.2.1,
      hO.2.2.2.1 ▸ hR.2.2.2.2.2.2.2.2.1, hR.2.2.2.1 ▸ hO.2.2.2.2.2.2.2.2.1,
      hR.2.2.2.2.1.trans hO.2.2.2.2.1, hR.2.2.2.2.2.1.trans hO.2.2.2.2.2.1,
      hR.2.2.2.2.2.2.1.trans hO.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2.1.trans hO.2.2.2.2.2.2.2.1,
      fun e he => hO.2.2.2.2.2.2.2.2.2 e (hR.2.2.2.1 ▸ he), fun e he => ?_⟩
    rcases hR.2.2.2.2.2.2.2.2.2 e he with he | rfl
    · exact .inl (hO.2.2.2.1 ▸ he)
    · exact .inr ⟨p.2, hpm, rfl⟩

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
    ((impl f).node st n).fast.grp.commitVoteMsgs ⊆ ((impl f).node st' n).fast.grp.commitVoteMsgs ∧
    ((impl f).node st n).fast.grp.commitRowMsgs ⊆ ((impl f).node st' n).fast.grp.commitRowMsgs := by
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
    rcases Node.handleMsg_grp msg ((impl f).node st n) with e | ⟨b, -, e⟩ | ⟨q, v, b, -, -, -, e⟩ |
        ⟨b, -, e⟩ | ⟨-, e⟩ | ⟨b, -, e⟩ | ⟨S, -, e⟩ | ⟨-, e⟩ | ⟨idx, -, e⟩ <;> rw [e]
    · exact ⟨fun _ h => h, fun _ h => h, List.Subset.refl _, List.Subset.refl _, id,
        List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := (Group.recv_fields msg.1 ((impl f).node st n).fast.grp).1 b
      rw [h1, h2, h3, h4, h5, h6, h7, h8]
      exact ⟨fun _ h => h, fun _ h => h, h9, List.Subset.refl _, id, List.Subset.refl _,
        List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ :=
        (Group.recv_fields msg.1 ((impl f).node st n).fast.grp).1 (b.1, .full (v :: b.2))
      rw [h1, h2, h3, h4, h5, h6, h7, h8]
      exact ⟨fun _ h => h, fun _ h => h, h9, List.Subset.refl _, id, List.Subset.refl _,
        List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -⟩ :=
        Fast.recvOwnRow_grp_fields msg.1 b ((impl f).node st n).fast
      rw [h1, h2, h3, h6, h7, h8, h9]
      exact ⟨fun _ h => h, fun _ h => h, h4, List.Subset.refl _, id, List.Subset.refl _, h5,
        List.Subset.refl _, List.Subset.refl _⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := (Group.recv_fields msg.1 ((impl f).node st n).fast.grp).2.1 none
      rw [h1, h2, h3, h4, h5, h6, h7, h8]
      exact ⟨fun _ h => h, fun _ h => h, List.Subset.refl _, h9, id, List.Subset.refl _,
        List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ :=
        (Group.recv_fields msg.1 ((impl f).node st n).fast.grp).2.1 (some b)
      rw [h1, h2, h3, h4, h5, h6, h7, h8]
      exact ⟨fun _ h => h, fun _ h => h, List.Subset.refl _, h9, id, List.Subset.refl _,
        List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ :=
        (Group.recv_fields msg.1 ((impl f).node st n).fast.grp).2.2 S
      rw [h1, h2, h3, h4, h5, h6, h7, h8]
      exact ⟨fun _ h => h, fun _ h => h, List.Subset.refl _, List.Subset.refl _, id, h9,
        List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ :=
        Group.recvCommitVote_fields msg.1 ((impl f).node st n).fast.grp
      rw [h1, h2, h3, h4, h5, h6, h7, h8]
      exact ⟨fun _ h => h, fun _ h => h, List.Subset.refl _, List.Subset.refl _, id,
        List.Subset.refl _, List.Subset.refl _, h9, List.Subset.refl _⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ :=
        Group.recvCommitRow_fields msg.1 idx ((impl f).node st n).fast.grp
      rw [h1, h2, h3, h4, h5, h6, h7, h8]
      exact ⟨fun _ h => h, fun _ h => h, List.Subset.refl _, List.Subset.refl _, id,
        List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, h9⟩

omit [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
/-- Messages do not change the row, state, or `stateSent` flag of a node. -/
theorem handleMsg_grp_own (msg : Message) (s : Node) :
    (s.handleMsg msg).fast.grp.row = s.fast.grp.row ∧
      (s.handleMsg msg).fast.grp.state = s.fast.grp.state ∧
      (s.handleMsg msg).fast.grp.stateSent = s.fast.grp.stateSent := by
  rcases Node.handleMsg_grp msg s with e | ⟨b, -, e⟩ | ⟨q, v, b, -, -, -, e⟩ |
      ⟨b, -, e⟩ | ⟨-, e⟩ | ⟨b, -, e⟩ | ⟨S, -, e⟩ | ⟨-, e⟩ | ⟨idx, -, e⟩ <;> rw [e]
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
  · exact ⟨(Group.recvCommitVote_fields _ _).1, (Group.recvCommitVote_fields _ _).2.1,
      (Group.recvCommitVote_fields _ _).2.2.1⟩
  · exact ⟨(Group.recvCommitRow_fields _ _ _).1, (Group.recvCommitRow_fields _ _ _).2.1,
      (Group.recvCommitRow_fields _ _ _).2.2.1⟩

omit [TroConfig] in
/-- The reports of honest nodes that certify a value are kept. -/
theorem Certified.mono {st st' : (impl f).State} {b : Ballot} (h : Certified st b)
    (hv : ∀ j o, ((impl f).node st j).fast.vote = some o → ((impl f).node st' j).fast.vote = some o)
    (hr : ∀ j r, ((impl f).node st j).fast.grp.row = some r →
      ((impl f).node st' j).fast.grp.row = some r)
    (hb : ∀ j r, ((impl f).node st' j).fast.grp.row = some r →
      ((impl f).node st' j).fast.vote = some none) : Certified st' b := by
  have key : ∀ j ∈ b.1, nodeIsByz j = false → ∀ body,
      ((impl f).node st' j).fast.grp.row = some (b.1, body) →
      ((impl f).node st j).fast.grp.row = some (b.1, body) := fun j hj hh body hL => by
    rcases h.report j hj hh with h1 | ⟨K, h1⟩
    · have h2 := hb j _ hL
      rw [hv j _ h1] at h2
      cases h2
    · rw [← hL, hr j _ h1]
      exact h1
  refine ⟨fun j hj hh => (h.report j hj hh).imp (hv j _) fun ⟨body, h1⟩ => ⟨body, hr j _ h1⟩,
    fun j hj hh => (h.keep j hj hh).imp (hv j _) fun ⟨L, h1, h2⟩ => ⟨L, hr j _ h1, h2⟩,
    fun j hj k hk hne hjh hkh L K hL hK => ?_,
    fun j hj k hk hnf hjh hkh L P hL hP => ?_⟩
  · exact h.pairFull j hj k hk hne hjh hkh L K
      (key j (mem_rowFull_mem hj).2 hjh _ hL) (key k (mem_rowFull_mem hk).2 hkh _ hK)
  · exact h.pairPref j hj k hk hnf hjh hkh L P
      (key j (mem_rowFull_mem hj).2 hjh _ hL) (key k (mem_rowKeep_mem hk).2 hkh _ hP)

theorem das_groupInv {st : (impl f).State} (hval : (impl f).sem.ValidState st) : GroupInv st := by
  induction hval with
  | init =>
    refine ⟨fun msg hm => ?_, fun msg hm => ?_, fun n e h => ?_, fun n e h => ?_,
      fun msg hm => ?_, fun msg hm => ?_, fun n e h => ?_, fun msg hm => ?_, fun n e h => ?_,
      fun msg hm => ?_, fun n j h => ?_, fun msg hm => ?_, fun n e h => ?_,
      fun n h => ?_, fun n v h => ?_, fun n e h => ?_, fun n e h => ?_, fun n v h => ?_⟩
    all_goals first
      | simp [MvaImplWithRbcTro.sem, MvaImplWithRbcTro.init, MvaImplWithRBC.init,
          MvaImpl.init] at hm
      | simp [node_init, Node.init] at h
  | @step st st' hv0 hstep ih =>
    have F := das_fastInv hv0
    have M := fun n => step_grp_mono hstep n fun b hb => by rw [(ih.row n b hb).1]; simp
    have hpm : ∀ j v, ((impl f).node st j).proposal = some v →
        ((impl f).node st' j).proposal = some v := fun j v h => by
      rw [← das_propose_mono (.single hstep) j (by simp [h])]
      exact h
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
        rcases Node.fastSend_row h with h | ⟨h1, -, h2, h3, hrf, hrp, h4, h5⟩
        · exact hold h
        · refine ⟨by rw [e1]; exact h1, ?_, hn, ?_, fun L hL => List.Subset.trans (h3 L hL) (hvm n),
            hrf, hrp, Fast.pos_of_ready f (F.nodup n) h4 h5⟩
          · rw [h2, List.length_map]; exact Fast.validInputs_length_le _ _
          · rw [h2]
            intro j hj
            obtain ⟨⟨j', v⟩, h6, rfl⟩ := List.mem_map.1 hj
            exact (Fast.mem_validInputs h6).1
      · rw [e1, (handleMsg_grp_own _ _).1] at h; exact hold h
    refine ⟨fun msg hm hh c hc => ?_, fun msg hm hh c hc => ?_, fun n e h hh => ?_,
      fun n e h hh => ?_, fun msg hm hh hq => ?_, fun msg hm hh c hc => ?_, fun n e h hh => ?_,
      fun msg hm hh S hS => ?_, fun n e h hh => ?_, fun msg hm hh hq => ?_, fun n j h hh => ?_,
      fun msg hm hh idx hc => ?_, fun n e h hh => ?_, fun n h => ?_,
      hrow, fun n e h => ?_, fun n e h => ?_, fun n b h => ?_⟩
    -- 1. rowSent
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, hb, -, he⟩ |
          ⟨S, v, L, -, hb, -, he⟩ | ⟨o, -, -, he⟩ | ⟨b, -, he⟩ | ⟨b, -, -, he⟩ |
          ⟨b, idx, S, L, -, -, -, he⟩
      · exact (M _).1 _ (ih.rowSent msg hm hh c hc)
      · rw [hh] at hb; cases hb
      · rw [he] at hc; simp [encodeActivated, decodeRow] at hc
      · rw [he] at hc; simp [encodeInput, decodeRow] at hc
      · rw [he] at hc; simp [encodePing, decodeRow] at hc
      · rw [he, decodeRow_encodeVote] at hc; cases hc
      · rw [he] at hc; simp [encodeVoteOwn, decodeRow] at hc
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
      · rw [he, decodeRow_encodeAck] at hc; cases hc
      · rw [he] at hc; simp [encodeCommitVote, decodeRow] at hc
      · rw [he, decodeRow_encodeCommitRow] at hc; cases hc
    -- 2. ownRowSent
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ |
          ⟨S, v, L, hpv, hb, -, he⟩ | ⟨o, -, -, he⟩ | ⟨b, -, he⟩ | ⟨b, -, -, he⟩ |
          ⟨b, idx, S, L, -, -, -, he⟩
      · obtain ⟨v, h1, h2⟩ := ih.ownRowSent msg hm hh c hc
        exact ⟨v, hpm _ _ h1, (M _).1 _ h2⟩
      · rw [hh] at hb; cases hb
      · rw [he] at hc; simp [encodeActivated, decodeOwnRow] at hc
      · rw [he] at hc; simp [encodeInput, decodeOwnRow] at hc
      · rw [he] at hc; simp [encodePing, decodeOwnRow] at hc
      · rw [he, decodeOwnRow_encodeVote] at hc; cases hc
      · rw [he] at hc; simp [encodeVoteOwn, decodeOwnRow] at hc
      · rw [he] at hc; simp [encodeCand, decodeOwnRow] at hc
      · rw [he] at hc; cases o <;> simp [encodeMark, decodeOwnRow] at hc
      · rw [he, encodeCast, decodeOwnRow_encodeRow] at hc; cases hc
      · rcases encodeCastOwn_decode (v := v) (L := L) (hrow _ _ hb).2.1 with ⟨hsome, -⟩ | ⟨hnone, -⟩
        · rw [he, hsome] at hc; cases hc
          exact ⟨v, hpm _ _ hpv, hb⟩
        · rw [he, hnone] at hc; cases hc
      · rw [he] at hc
        cases o with
        | none => simp [encodeState, decodeOwnRow] at hc
        | some b => rw [encodeState, decodeOwnRow_encodeBallot] at hc; cases hc
      · rw [he, decodeOwnRow_encodeAck] at hc; cases hc
      · rw [he] at hc; simp [encodeCommitVote, decodeOwnRow] at hc
      · rw [he, decodeOwnRow_encodeCommitRow] at hc; cases hc
    -- 3. rowRecv
    · have hold : e ∈ ((impl f).node st n).fast.grp.rowMsgs →
          ((impl f).node st' e.1).fast.grp.row = some e.2 := fun h =>
        (M _).1 _ (ih.rowRecv n e h hh)
      rcases step_grp hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · rw [e1, (Node.fastSend_fast _ _).2.2.2.2] at h; exact hold h
      · rw [e1] at h
        rcases Node.handleMsg_grp msg ((impl f).node st n) with e2 | ⟨b, hd, e2⟩ |
            ⟨q, v, b, hmq, hdv, hown, e2⟩ | ⟨b, hd, e2⟩ | ⟨-, e2⟩ | ⟨b, -, e2⟩ | ⟨S, -, e2⟩ |
            ⟨-, e2⟩ | ⟨idx, -, e2⟩ <;>
          rw [e2] at h
        · exact hold h
        · rcases ((Group.recv_fields _ _).1 _).2.2.2.2.2.2.2.2.2 _ h with h | rfl
          · exact hold h
          · exact (M _).1 _ (ih.rowSent msg hm hh b hd)
        · rcases ((Group.recv_fields _ _).1 _).2.2.2.2.2.2.2.2.2 _ h with h | rfl
          · exact hold h
          · obtain ⟨w, hwp, hqe⟩ := F.sent msg hm hh q hmq
            rw [hqe, ConsensusValSerial.decode_encode] at hdv
            cases hdv
            obtain ⟨v', hv'p, hv'r⟩ := ih.ownRowRecv n _ hown hh
            rw [hwp] at hv'p
            cases hv'p
            exact (M _).1 _ hv'r
        · rcases (Fast.recvOwnRow_grp_fields _ _ _).2.2.2.2.2.2.2.2.2.2 _ h with h | ⟨v, hvin, rfl⟩
          · exact hold h
          · have hvp := F.recv n _ hvin hh
            obtain ⟨v', hv'p, hv'r⟩ := ih.ownRowSent msg hm hh b hd
            rw [hvp] at hv'p
            cases hv'p
            exact (M _).1 _ hv'r
        · rw [((Group.recv_fields _ _).2.1 _).2.2.2.2.1] at h; exact hold h
        · rw [((Group.recv_fields _ _).2.1 _).2.2.2.2.1] at h; exact hold h
        · rw [((Group.recv_fields _ _).2.2 _).2.2.2.2.1] at h; exact hold h
        · rw [(Group.recvCommitVote_fields _ _).2.2.2.2.1] at h; exact hold h
        · rw [(Group.recvCommitRow_fields _ _ _).2.2.2.2.1] at h; exact hold h
    -- 4. ownRowRecv
    · have hold : e ∈ ((impl f).node st n).fast.grp.ownRowMsgs →
          ∃ v, ((impl f).node st' e.1).proposal = some v ∧
            ((impl f).node st' e.1).fast.grp.row = some (e.2.1, .full (v :: e.2.2)) := fun h => by
        obtain ⟨v, h1, h2⟩ := ih.ownRowRecv n e h hh
        exact ⟨v, hpm _ _ h1, (M _).1 _ h2⟩
      rcases step_grp hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · rw [e1, (Node.fastSend_fast _ _).2.2.2.2] at h; exact hold h
      · rw [e1] at h
        rcases Node.handleMsg_grp msg ((impl f).node st n) with e2 | ⟨b, -, e2⟩ |
            ⟨q, v, b, -, -, -, e2⟩ | ⟨b, hd, e2⟩ | ⟨-, e2⟩ | ⟨b, -, e2⟩ | ⟨S, -, e2⟩ |
            ⟨-, e2⟩ | ⟨idx, -, e2⟩ <;>
          rw [e2] at h
        · exact hold h
        · rw [((Group.recv_fields _ _).1 _).2.2.2.1] at h; exact hold h
        · rw [((Group.recv_fields _ _).1 _).2.2.2.1] at h; exact hold h
        · rcases (Fast.recvOwnRow_grp_fields _ _ _).2.2.2.2.2.2.2.2.2.1 _ h with h | rfl
          · exact hold h
          · obtain ⟨v, h1, h2⟩ := ih.ownRowSent msg hm hh b hd
            exact ⟨v, hpm _ _ h1, (M _).1 _ h2⟩
        · rw [((Group.recv_fields _ _).2.1 _).2.2.2.1] at h; exact hold h
        · rw [((Group.recv_fields _ _).2.1 _).2.2.2.1] at h; exact hold h
        · rw [((Group.recv_fields _ _).2.2 _).2.2.2.1] at h; exact hold h
        · rw [(Group.recvCommitVote_fields _ _).2.2.2.1] at h; exact hold h
        · rw [(Group.recvCommitRow_fields _ _ _).2.2.2.1] at h; exact hold h
    -- 5. noneSent
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ |
          ⟨S, v, L, -, -, -, he⟩ | ⟨o, ho, -, he⟩ | ⟨b, -, he⟩ | ⟨b, -, -, he⟩ |
          ⟨b, idx, S, L, -, -, -, he⟩
      · exact (M _).2.1 _ (ih.noneSent msg hm hh hq)
      · rw [hh] at hb; cases hb
      · rw [hq] at he; simp [encodeActivated] at he
      · rw [hq] at he; simp [encodeInput] at he
      · rw [hq] at he; simp [encodePing] at he
      · rw [hq] at he; exact absurd he.symm (encodeVote_ne_single (by decide) (by decide))
      · rw [hq] at he; simp [encodeVoteOwn] at he
      · rw [hq] at he; simp [encodeCand] at he
      · rw [hq] at he; cases o <;> simp [encodeMark] at he
      · rw [hq] at he; exact absurd he.symm (encodeRow_ne_single (.inl (by decide)) (.inl (by decide)))
      · rw [hq] at he; exact absurd he.symm (encodeCastOwn_ne_single (.inl (by decide)) (.inl (by decide)))
      · rw [hq] at he
        cases o with
        | none => exact ho
        | some v => exact absurd he.symm (encodeBallot_ne_single (.inl (by decide)))
      · rw [hq] at he; exact absurd he.symm (encodeAck_ne_single (.inl (by decide)))
      · rw [hq] at he; simp [encodeCommitVote] at he
      · rw [hq] at he; exact absurd he.symm (encodeCommitRow_ne_tag (.inl (by decide)))
    -- 6. stateSent
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ |
          ⟨S, v, L, -, -, -, he⟩ | ⟨o, ho, hos, he⟩ | ⟨b, -, he⟩ | ⟨b, -, -, he⟩ |
          ⟨b, idx, S, L, -, -, -, he⟩
      · obtain ⟨b, h1, h1s, h2⟩ := ih.stateSent msg hm hh c hc
        exact ⟨b, (M _).2.1 _ h1, (M _).2.2.2.2.1 h1s, h2⟩
      · rw [hh] at hb; cases hb
      · rw [he] at hc; simp [encodeActivated, decodeBallot] at hc
      · rw [he] at hc; simp [encodeInput, decodeBallot] at hc
      · rw [he] at hc; simp [encodePing, decodeBallot] at hc
      · rw [he, decodeBallot_encodeVote] at hc; cases hc
      · rw [he] at hc; simp [encodeVoteOwn, decodeBallot] at hc
      · rw [he] at hc; simp [encodeCand, decodeBallot] at hc
      · rw [he] at hc; cases o <;> simp [encodeMark, decodeBallot] at hc
      · rw [he, encodeCast, decodeBallot_encodeRow] at hc; cases hc
      · rw [he, decodeBallot_encodeCastOwn] at hc; cases hc
      · rw [he] at hc
        cases o with
        | none => simp [encodeState, decodeBallot] at hc
        | some b => exact ⟨b, ho, hos, he⟩
      · rw [he, decodeBallot_encodeAck] at hc; cases hc
      · rw [he] at hc; simp [encodeCommitVote, decodeBallot] at hc
      · rw [he, decodeBallot_encodeCommitRow] at hc; cases hc
    -- 7. stateRecv
    · have hold : e ∈ ((impl f).node st n).fast.grp.stateMsgs →
          ((impl f).node st' e.1).fast.grp.state = some e.2 := fun h =>
        (M _).2.1 _ (ih.stateRecv n e h hh)
      rcases step_grp hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · rw [e1, (Node.fastSend_fast _ _).2.2.2.2] at h; exact hold h
      · rw [e1] at h
        rcases Node.handleMsg_grp msg ((impl f).node st n) with e2 | ⟨b, -, e2⟩ |
            ⟨q, v, b, -, -, -, e2⟩ | ⟨b, -, e2⟩ | ⟨hq, e2⟩ | ⟨b, hd, e2⟩ | ⟨S, -, e2⟩ |
            ⟨-, e2⟩ | ⟨idx, -, e2⟩ <;>
          rw [e2] at h
        · exact hold h
        · rw [((Group.recv_fields _ _).1 _).2.2.2.2.1] at h; exact hold h
        · rw [((Group.recv_fields _ _).1 _).2.2.2.2.1] at h; exact hold h
        · rw [(Fast.recvOwnRow_grp_fields _ _ _).2.2.2.2.2.1] at h; exact hold h
        · rcases ((Group.recv_fields _ _).2.1 _).2.2.2.2.2.2.2.2.2 _ h with h | rfl
          · exact hold h
          · exact (M _).2.1 _ (ih.noneSent msg hm hh hq)
        · rcases ((Group.recv_fields _ _).2.1 _).2.2.2.2.2.2.2.2.2 _ h with h | rfl
          · exact hold h
          · obtain ⟨c, h1, -, h2⟩ := ih.stateSent msg hm hh b hd
            rw [← hlen (ih.commit _ _ h1).2.1 h2 hd]
            exact (M _).2.1 _ h1
        · rw [((Group.recv_fields _ _).2.2 _).2.2.2.2.2.1] at h; exact hold h
        · rw [(Group.recvCommitVote_fields _ _).2.2.2.2.2.1] at h; exact hold h
        · rw [(Group.recvCommitRow_fields _ _ _).2.2.2.2.2.1] at h; exact hold h
    -- 8. ackSent
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ |
          ⟨S', v, L, -, -, -, he⟩ | ⟨o, -, -, he⟩ | ⟨b, hb, he⟩ | ⟨b, -, -, he⟩ |
          ⟨b, idx, S', L, -, -, -, he⟩
      · obtain ⟨b, h1, h2⟩ := ih.ackSent msg hm hh S hS
        exact ⟨b, (M _).2.1 _ h1, h2⟩
      · rw [hh] at hb; cases hb
      · rw [he] at hS; simp [encodeActivated, decodeAck] at hS
      · rw [he] at hS; simp [encodeInput, decodeAck] at hS
      · rw [he] at hS; simp [encodePing, decodeAck] at hS
      · rw [he, decodeAck_encodeVote] at hS; cases hS
      · rw [he] at hS; simp [encodeVoteOwn, decodeAck] at hS
      · rw [he] at hS; simp [encodeCand, decodeAck] at hS
      · rw [he] at hS; cases o <;> simp [encodeMark, decodeAck] at hS
      · rw [he, encodeCast, decodeAck_encodeRow] at hS; cases hS
      · rw [he, decodeAck_encodeCastOwn] at hS; cases hS
      · rw [he] at hS
        cases o with
        | none => simp [encodeState, decodeAck] at hS
        | some b => rw [encodeState, decodeAck_encodeBallot] at hS; cases hS
      · exact ⟨b, hb, he⟩
      · rw [he] at hS; simp [encodeCommitVote, decodeAck] at hS
      · rw [he, decodeAck_encodeCommitRow] at hS; cases hS
    -- 9. ackRecv
    · have hold : e ∈ ((impl f).node st n).fast.grp.ackMsgs →
          ∃ b, ((impl f).node st' e.1).fast.grp.state = some (some b) ∧ b.1 = e.2 := fun h => by
        obtain ⟨b, h1, h2⟩ := ih.ackRecv n e h hh
        exact ⟨b, (M _).2.1 _ h1, h2⟩
      rcases step_grp hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · rw [e1, (Node.fastSend_fast _ _).2.2.2.2] at h; exact hold h
      · rw [e1] at h
        rcases Node.handleMsg_grp msg ((impl f).node st n) with e2 | ⟨b, -, e2⟩ |
            ⟨q, v, b, -, -, -, e2⟩ | ⟨b, -, e2⟩ | ⟨-, e2⟩ | ⟨b, -, e2⟩ | ⟨S, hd, e2⟩ |
            ⟨-, e2⟩ | ⟨idx, -, e2⟩ <;>
          rw [e2] at h
        · exact hold h
        · rw [((Group.recv_fields _ _).1 _).2.2.2.2.2.1] at h; exact hold h
        · rw [((Group.recv_fields _ _).1 _).2.2.2.2.2.1] at h; exact hold h
        · rw [(Fast.recvOwnRow_grp_fields _ _ _).2.2.2.2.2.2.1] at h; exact hold h
        · rw [((Group.recv_fields _ _).2.1 _).2.2.2.2.2.1] at h; exact hold h
        · rw [((Group.recv_fields _ _).2.1 _).2.2.2.2.2.1] at h; exact hold h
        · rcases ((Group.recv_fields _ _).2.2 _).2.2.2.2.2.2.2.2.2 _ h with h | rfl
          · exact hold h
          · obtain ⟨c, h1, h2⟩ := ih.ackSent msg hm hh S hd
            exact ⟨c, (M _).2.1 _ h1, hlenA (ih.commit _ _ h1).2.1 h2 hd⟩
        · rw [(Group.recvCommitVote_fields _ _).2.2.2.2.2.2.1] at h; exact hold h
        · rw [(Group.recvCommitRow_fields _ _ _).2.2.2.2.2.2.1] at h; exact hold h
    -- 10. commitVoteSent
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ |
          ⟨S, v, L, -, -, -, he⟩ | ⟨o, -, -, he⟩ | ⟨b, -, he⟩ | ⟨b, hb, hv, he⟩ |
          ⟨b, idx, S, L, -, -, -, he⟩
      · obtain ⟨b, h1, h2⟩ := ih.commitVoteSent msg hm hh hq
        exact ⟨b, (M _).2.1 _ h1, step_vote_mono hstep h2⟩
      · rw [hh] at hb; cases hb
      · rw [hq] at he; simp [encodeCommitVote, encodeActivated] at he
      · rw [hq] at he; simp [encodeCommitVote, encodeInput] at he
      · rw [hq] at he; simp [encodeCommitVote, encodePing] at he
      · rw [hq] at he; exact absurd he.symm (encodeVote_ne_single (by decide) (by decide))
      · rw [hq] at he; simp [encodeCommitVote, encodeVoteOwn] at he
      · rw [hq] at he; simp [encodeCommitVote, encodeCand] at he
      · rw [hq] at he; cases o <;> simp [encodeCommitVote, encodeMark] at he
      · rw [hq] at he; exact absurd he.symm (encodeRow_ne_single (.inl (by decide)) (.inl (by decide)))
      · rw [hq] at he; exact absurd he.symm (encodeCastOwn_ne_single (.inl (by decide)) (.inl (by decide)))
      · rw [hq] at he
        cases o with
        | none => simp [encodeCommitVote, encodeState] at he
        | some b => exact absurd he.symm (encodeBallot_ne_single (.inl (by decide)))
      · rw [hq] at he; exact absurd he.symm (encodeAck_ne_single (.inl (by decide)))
      · exact ⟨b, hb, hv⟩
      · rw [hq] at he; exact absurd he.symm (encodeCommitRow_ne_tag (.inl (by decide)))
    -- 11. commitVoteRecv
    · have hold : j ∈ ((impl f).node st n).fast.grp.commitVoteMsgs →
          ∃ b, ((impl f).node st' j).fast.grp.state = some (some b) ∧
            ((impl f).node st' j).fast.vote = some (some b.2) := fun h => by
        obtain ⟨b, h1, h2⟩ := ih.commitVoteRecv n j h hh
        exact ⟨b, (M _).2.1 _ h1, step_vote_mono hstep h2⟩
      rcases step_grp hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · rw [e1, (Node.fastSend_fast _ _).2.2.2.2] at h; exact hold h
      · rw [e1] at h
        rcases Node.handleMsg_grp msg ((impl f).node st n) with e2 | ⟨b, -, e2⟩ |
            ⟨q, v, b, -, -, -, e2⟩ | ⟨b, -, e2⟩ | ⟨-, e2⟩ | ⟨b, -, e2⟩ | ⟨S, -, e2⟩ |
            ⟨hq, e2⟩ | ⟨idx, -, e2⟩ <;>
          rw [e2] at h
        · exact hold h
        · rw [((Group.recv_fields _ _).1 _).2.2.2.2.2.2.1] at h; exact hold h
        · rw [((Group.recv_fields _ _).1 _).2.2.2.2.2.2.1] at h; exact hold h
        · rw [(Fast.recvOwnRow_grp_fields _ _ _).2.2.2.2.2.2.2.1] at h; exact hold h
        · rw [((Group.recv_fields _ _).2.1 _).2.2.2.2.2.2.1] at h; exact hold h
        · rw [((Group.recv_fields _ _).2.1 _).2.2.2.2.2.2.1] at h; exact hold h
        · rw [((Group.recv_fields _ _).2.2 _).2.2.2.2.2.2.1] at h; exact hold h
        · rcases (Group.recvCommitVote_fields _ _).2.2.2.2.2.2.2.2.2 _ h with h | rfl
          · exact hold h
          · obtain ⟨b, h1, h2⟩ := ih.commitVoteSent msg hm hh hq
            exact ⟨b, (M _).2.1 _ h1, step_vote_mono hstep h2⟩
        · rw [(Group.recvCommitRow_fields _ _ _).2.2.2.2.2.2.2.1] at h; exact hold h
    -- 12. commitRowSent
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ |
          ⟨S, v, L, -, -, -, he⟩ | ⟨o, -, -, he⟩ | ⟨b, -, he⟩ | ⟨b, -, -, he⟩ |
          ⟨b, idx', S, L, hb, hr, hget, he⟩
      · obtain ⟨b, S, L, h1, h2, h3⟩ := ih.commitRowSent msg hm hh idx hc
        exact ⟨b, S, L, (M _).2.1 _ h1, (M _).1 _ h2, h3⟩
      · rw [hh] at hb; cases hb
      · rw [he] at hc; simp [encodeActivated, decodeCommitRow] at hc
      · rw [he] at hc; cases hev : ConsensusValSerial.encode v <;> simp [encodeInput, decodeCommitRow, hev] at hc
      · rw [he] at hc; simp [encodePing, decodeCommitRow] at hc
      · rw [he, decodeCommitRow_encodeVote] at hc; cases hc
      · rw [he] at hc; simp [encodeVoteOwn, decodeCommitRow] at hc
      · rw [he] at hc; cases hev : ConsensusValSerial.encode v <;> simp [encodeCand, decodeCommitRow, hev] at hc
      · rw [he] at hc
        cases o with
        | none => simp [encodeMark, decodeCommitRow] at hc
        | some v => cases hev : ConsensusValSerial.encode v <;> simp [encodeMark, decodeCommitRow, hev] at hc
      · rw [he, encodeCast, decodeCommitRow_encodeRow] at hc; cases hc
      · rw [he, decodeCommitRow_encodeCastOwn] at hc; cases hc
      · rw [he] at hc
        cases o with
        | none => simp [encodeState, decodeCommitRow] at hc
        | some b => rw [encodeState, decodeCommitRow_encodeBallot] at hc; cases hc
      · rw [he, decodeCommitRow_encodeAck] at hc; cases hc
      · rw [he] at hc; simp [encodeCommitVote, decodeCommitRow] at hc
      · rw [he, decodeCommitRow_encodeCommitRow] at hc
        cases hc
        exact ⟨b, S, L, hb, (M _).1 _ hr, hget⟩
    -- 13. commitRowRecv
    · have hold : e ∈ ((impl f).node st n).fast.grp.commitRowMsgs →
          ∃ b S L, ((impl f).node st' e.1).fast.grp.state = some (some b) ∧
            ((impl f).node st' e.1).fast.grp.row = some (S, .full L) ∧ L[e.2]? = some b.2 := fun h => by
        obtain ⟨b, S, L, h1, h2, h3⟩ := ih.commitRowRecv n e h hh
        exact ⟨b, S, L, (M _).2.1 _ h1, (M _).1 _ h2, h3⟩
      rcases step_grp hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · rw [e1, (Node.fastSend_fast _ _).2.2.2.2] at h; exact hold h
      · rw [e1] at h
        rcases Node.handleMsg_grp msg ((impl f).node st n) with e2 | ⟨b, -, e2⟩ |
            ⟨q, v, b, -, -, -, e2⟩ | ⟨b, -, e2⟩ | ⟨-, e2⟩ | ⟨b, -, e2⟩ | ⟨S, -, e2⟩ |
            ⟨-, e2⟩ | ⟨idx, hd, e2⟩ <;>
          rw [e2] at h
        · exact hold h
        · rw [((Group.recv_fields _ _).1 _).2.2.2.2.2.2.2.1] at h; exact hold h
        · rw [((Group.recv_fields _ _).1 _).2.2.2.2.2.2.2.1] at h; exact hold h
        · rw [(Fast.recvOwnRow_grp_fields _ _ _).2.2.2.2.2.2.2.2.1] at h; exact hold h
        · rw [((Group.recv_fields _ _).2.1 _).2.2.2.2.2.2.2.1] at h; exact hold h
        · rw [((Group.recv_fields _ _).2.1 _).2.2.2.2.2.2.2.1] at h; exact hold h
        · rw [((Group.recv_fields _ _).2.2 _).2.2.2.2.2.2.2.1] at h; exact hold h
        · rw [(Group.recvCommitVote_fields _ _).2.2.2.2.2.2.2.1] at h; exact hold h
        · rcases (Group.recvCommitRow_fields _ _ _).2.2.2.2.2.2.2.2.2 _ h with h | rfl
          · exact hold h
          · obtain ⟨b, S, L, h1, h2, h3⟩ := ih.commitRowSent msg hm hh idx hd
            exact ⟨b, S, L, (M _).2.1 _ h1, (M _).1 _ h2, h3⟩
    -- 14. noneStateSent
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
            by_cases h1 : (!(((impl f).node st n).troOutputs.lookup 0).isSome &&
                !((impl f).node st n).fast.grp.stateSent) = true
            · simp only [h1, ite_true] at h
              by_cases h2 : hasVotedFor b.2 ((impl f).node st n).fast.vote = true
              · simp only [h2, ite_true] at h; cases h
              · simp only [h2, Bool.false_eq_true, ite_false] at h
                cases hr : rowValIdx b.2 ((impl f).node st n).fast.grp.row with
                | some idx => simp [hr] at h
                | none => simp only [hr] at h; split_ifs at h <;> cases h
            · simp only [h1, Bool.false_eq_true, ite_false] at h; cases h
          | none =>
            simp only [hc] at h ⊢
            split_ifs at h ⊢
            · rfl
            · simp [hg] at h
      · rw [e1, (handleMsg_grp_own _ _).2.1] at h
        rw [e1, (handleMsg_grp_own _ _).2.2]
        exact ih.noneStateSent n h
    -- 16. rowLen
    · rcases step_grp hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact ih.rowLen n e h
      · rw [e1, (Node.fastSend_fast _ _).2.2.2.2] at h; exact ih.rowLen n e h
      · rw [e1] at h
        rcases Node.handleMsg_grp msg ((impl f).node st n) with e2 | ⟨b, hd, e2⟩ |
            ⟨q, v, b, -, -, hown, e2⟩ | ⟨b, hd, e2⟩ | ⟨-, e2⟩ | ⟨b, -, e2⟩ | ⟨S, -, e2⟩ |
            ⟨-, e2⟩ | ⟨idx, -, e2⟩ <;>
          rw [e2] at h
        · exact ih.rowLen n e h
        · rcases ((Group.recv_fields _ _).1 _).2.2.2.2.2.2.2.2.2 _ h with h | rfl
          · exact ih.rowLen n e h
          · exact decodeRow_length hd
        · rcases ((Group.recv_fields _ _).1 _).2.2.2.2.2.2.2.2.2 _ h with h | rfl
          · exact ih.rowLen n e h
          · exact ih.ownRowLen n (msg.1, b) hown
        · rcases (Fast.recvOwnRow_grp_fields _ _ _).2.2.2.2.2.2.2.2.2.2 _ h with h | ⟨v, -, rfl⟩
          · exact ih.rowLen n e h
          · simpa using decodeOwnRow_length hd
        · rw [((Group.recv_fields _ _).2.1 _).2.2.2.2.1] at h; exact ih.rowLen n e h
        · rw [((Group.recv_fields _ _).2.1 _).2.2.2.2.1] at h; exact ih.rowLen n e h
        · rw [((Group.recv_fields _ _).2.2 _).2.2.2.2.1] at h; exact ih.rowLen n e h
        · rw [(Group.recvCommitVote_fields _ _).2.2.2.2.1] at h; exact ih.rowLen n e h
        · rw [(Group.recvCommitRow_fields _ _ _).2.2.2.2.1] at h; exact ih.rowLen n e h
    -- 17. ownRowLen
    · rcases step_grp hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact ih.ownRowLen n e h
      · rw [e1, (Node.fastSend_fast _ _).2.2.2.2] at h; exact ih.ownRowLen n e h
      · rw [e1] at h
        rcases Node.handleMsg_grp msg ((impl f).node st n) with e2 | ⟨b, -, e2⟩ |
            ⟨q, v, b, -, -, -, e2⟩ | ⟨b, hd, e2⟩ | ⟨-, e2⟩ | ⟨b, -, e2⟩ | ⟨S, -, e2⟩ |
            ⟨-, e2⟩ | ⟨idx, -, e2⟩ <;>
          rw [e2] at h
        · exact ih.ownRowLen n e h
        · rw [((Group.recv_fields _ _).1 _).2.2.2.1] at h; exact ih.ownRowLen n e h
        · rw [((Group.recv_fields _ _).1 _).2.2.2.1] at h; exact ih.ownRowLen n e h
        · rcases (Fast.recvOwnRow_grp_fields _ _ _).2.2.2.2.2.2.2.2.2.1 _ h with h | rfl
          · exact ih.ownRowLen n e h
          · exact decodeOwnRow_length hd
        · rw [((Group.recv_fields _ _).2.1 _).2.2.2.1] at h; exact ih.ownRowLen n e h
        · rw [((Group.recv_fields _ _).2.1 _).2.2.2.1] at h; exact ih.ownRowLen n e h
        · rw [((Group.recv_fields _ _).2.2 _).2.2.2.1] at h; exact ih.ownRowLen n e h
        · rw [(Group.recvCommitVote_fields _ _).2.2.2.1] at h; exact ih.ownRowLen n e h
        · rw [(Group.recvCommitRow_fields _ _ _).2.2.2.1] at h; exact ih.ownRowLen n e h
    -- 18. commit
    · have hcert : Certified st b → Certified st' b := fun h =>
        h.mono (fun _ _ => step_vote_mono hstep) (fun j => (M j).1) fun j r hr => (hrow j r hr).1
      have hold : ((impl f).node st n).fast.grp.state = some (some b) → n ∈ participants ∧
          b.1.length ≤ participants.length ∧
          ((b.1 = [] ∧ ∃ q, IsQuorum q ∧ ∀ j ∈ q, nodeIsByz j = false →
              ((impl f).node st' j).fast.vote = some (some b.2)) ∨
            (IsQuorum b.1 ∧ n ∈ b.1 ∧ Certified st' b)) := fun h => by
        obtain ⟨h1, h2, h3⟩ := ih.commit n b h
        refine ⟨h1, h2, h3.imp (fun ⟨hnil, q, hq, hv⟩ =>
          ⟨hnil, q, hq, fun j hj hh => step_vote_mono hstep (hv j hj hh)⟩)
          (fun ⟨hq, hmem, hc⟩ => ⟨hq, hmem, hcert hc⟩)⟩
      rcases step_grp hstep n with e1 | ⟨hn, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · rw [e1, (Node.fastSend_fast _ _).2.2.2.2] at h
        rcases Fast.fix_commit h with h | h
        · exact hold h
        · rcases Fast.commit_spec h with ⟨hnil, hq⟩ | ⟨h1, h2, ⟨e, he, h3⟩, h4⟩
          · refine ⟨hn, by simp [hnil], .inl ⟨hnil, _, hq, fun j hj hh => ?_⟩⟩
            obtain ⟨-, o, hvo, hvfor⟩ := Fast.mem_voters.1 hj
            rw [isVoteFor_iff.1 hvfor] at hvo
            exact step_vote_mono hstep (F.voteRecv n _ hvo hh)
          · obtain ⟨h5, h6⟩ := Fast.certifies_spec h4
            refine ⟨hn, h3 ▸ ih.rowLen n e he, .inr ⟨h1, h2, hcert ?_⟩⟩
            have key : ∀ j ∈ b.1, nodeIsByz j = false → ∀ body,
                ((impl f).node st j).fast.grp.row = some (b.1, body) →
                (j, (b.1, body)) ∈ ((impl f).node st n).fast.grp.rowMsgs := fun j hj hh body hL => by
              rcases h5 j hj with h7 | ⟨K, h7⟩
              · have h8 := F.voteRecv n _ h7 hh
                rw [(ih.row j _ hL).1] at h8
                cases h8
              · have h8 := ih.rowRecv n _ h7 hh
                rw [hL] at h8
                cases h8
                exact h7
            refine ⟨fun j hj hh => ?_, fun j hj hh => ?_,
              fun j hj k hk hne hjh hkh L K hL hK => ?_,
              fun j hj k hk hnf hjh hkh L P hL hP => ?_⟩
            · rcases h5 j hj with h7 | ⟨body, h7⟩
              · exact .inl (F.voteRecv n _ h7 hh)
              · exact .inr ⟨body, ih.rowRecv n _ h7 hh⟩
            · rcases h5 j (mem_rowFull_mem hj).2 with h7 | ⟨body, h7⟩
              · exact .inl (F.voteRecv n _ h7 hh)
              · have hr := ih.rowRecv n _ h7 hh
                obtain ⟨L, rfl⟩ := (ih.row j _ hr).2.2.2.2.2.1 hj
                exact .inr ⟨L, hr, (h6 j hj L h7).1⟩
            · exact (h6 j hj L (key j (mem_rowFull_mem hj).2 hjh _ hL)).2.1 k hk hne K
                (key k (mem_rowFull_mem hk).2 hkh _ hK)
            · exact (h6 j hj L (key j (mem_rowFull_mem hj).2 hjh _ hL)).2.2 k hk hnf P
                (key k (mem_rowKeep_mem hk).2 hkh _ hP)
      · rw [e1, (handleMsg_grp_own _ _).2.1] at h; exact hold h

end FastInv

end Das
