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
theorem _root_.Das.Fast.recvFlush_fields (src : ℕ) (F : Fast) :
    (F.recvFlush src).inMsgs = F.inMsgs ∧ (F.recvFlush src).voteMsgs = F.voteMsgs ∧
      (F.recvFlush src).pick = F.pick ∧ (F.recvFlush src).vote = F.vote ∧
      (F.recvFlush src).early = F.early ∧ (F.recvFlush src).earlyMsgs = F.earlyMsgs ∧
      (F.recvFlush src).voteEarlyMsgs = F.voteEarlyMsgs ∧
      (F.recvFlush src).grp = F.grp ∧ (F.recvFlush src).lock = F.lock ∧
      (F.recvFlush src).earlySelfMsgs = F.earlySelfMsgs ∧
      (F.recvFlush src).decEarlyMsgs = F.decEarlyMsgs := by
  unfold Fast.recvFlush
  split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.recvEarlySelf_fields (src : ℕ) (F : Fast) :
    (F.recvEarlySelf src).inMsgs = F.inMsgs ∧ (F.recvEarlySelf src).voteMsgs = F.voteMsgs ∧
      (F.recvEarlySelf src).pick = F.pick ∧ (F.recvEarlySelf src).vote = F.vote ∧
      (F.recvEarlySelf src).early = F.early ∧ (F.recvEarlySelf src).earlyMsgs = F.earlyMsgs ∧
      (F.recvEarlySelf src).voteEarlyMsgs = F.voteEarlyMsgs ∧
      (F.recvEarlySelf src).grp = F.grp ∧ (F.recvEarlySelf src).lock = F.lock ∧
      (F.recvEarlySelf src).decEarlyMsgs = F.decEarlyMsgs ∧
      F.earlySelfMsgs ⊆ (F.recvEarlySelf src).earlySelfMsgs ∧
      ∀ x ∈ (F.recvEarlySelf src).earlySelfMsgs, x ∈ F.earlySelfMsgs ∨ x = src := by
  unfold Fast.recvEarlySelf
  split_ifs
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.subset_cons_self _ _,
      fun _ h => (List.mem_cons.1 h).symm⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.recvDecEarly_fields (src : ℕ) (F : Fast) :
    (F.recvDecEarly src).inMsgs = F.inMsgs ∧ (F.recvDecEarly src).voteMsgs = F.voteMsgs ∧
      (F.recvDecEarly src).pick = F.pick ∧ (F.recvDecEarly src).vote = F.vote ∧
      (F.recvDecEarly src).early = F.early ∧ (F.recvDecEarly src).earlyMsgs = F.earlyMsgs ∧
      (F.recvDecEarly src).voteEarlyMsgs = F.voteEarlyMsgs ∧
      (F.recvDecEarly src).grp = F.grp ∧ (F.recvDecEarly src).lock = F.lock ∧
      (F.recvDecEarly src).earlySelfMsgs = F.earlySelfMsgs ∧
      F.decEarlyMsgs ⊆ (F.recvDecEarly src).decEarlyMsgs ∧
      ∀ x ∈ (F.recvDecEarly src).decEarlyMsgs, x ∈ F.decEarlyMsgs ∨ x = src := by
  unfold Fast.recvDecEarly
  split_ifs
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.subset_cons_self _ _,
      fun _ h => (List.mem_cons.1 h).symm⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.resolveConfirm_fields (src : ℕ) (F : Fast) :
    (F.resolveConfirm src).inMsgs = F.inMsgs ∧ (F.resolveConfirm src).voteMsgs = F.voteMsgs ∧
      (F.resolveConfirm src).pick = F.pick ∧ (F.resolveConfirm src).vote = F.vote ∧
      (F.resolveConfirm src).early = F.early ∧ (F.resolveConfirm src).earlyMsgs = F.earlyMsgs ∧
      (F.resolveConfirm src).voteEarlyMsgs = F.voteEarlyMsgs ∧
      (F.resolveConfirm src).grp.ballot = F.grp.ballot ∧
      (F.resolveConfirm src).grp.ballotMsgs = F.grp.ballotMsgs ∧
      (F.resolveConfirm src).grp.state = F.grp.state ∧
      (F.resolveConfirm src).grp.confirmMsgs = F.grp.confirmMsgs ∧
      (F.resolveConfirm src).grp.castEarlyMsgs = F.grp.castEarlyMsgs ∧
      (F.resolveConfirm src).grp.castSelfMsgs = F.grp.castSelfMsgs ∧
      (F.resolveConfirm src).earlySelfMsgs = F.earlySelfMsgs ∧
      (F.resolveConfirm src).decEarlyMsgs = F.decEarlyMsgs := by
  unfold Fast.resolveConfirm
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · dsimp only
    split_ifs
    · unfold Group.recvState
      split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.resolveVoteEarly_fast (src : ℕ) (F : Fast) :
    (F.resolveVoteEarly src).inMsgs = F.inMsgs ∧
      (F.resolveVoteEarly src).pick = F.pick ∧ (F.resolveVoteEarly src).vote = F.vote ∧
      (F.resolveVoteEarly src).early = F.early ∧ (F.resolveVoteEarly src).earlyMsgs = F.earlyMsgs ∧
      (F.resolveVoteEarly src).voteEarlyMsgs = F.voteEarlyMsgs ∧
      F.voteMsgs ⊆ (F.resolveVoteEarly src).voteMsgs ∧
      (∀ e ∈ (F.resolveVoteEarly src).voteMsgs, e ∈ F.voteMsgs ∨
        (e.1 = src ∧ src ∈ F.voteEarlyMsgs ∧ ∃ v, (src, v) ∈ F.earlyMsgs ∧ e.2 = some v)) ∧
      (F.resolveVoteEarly src).earlySelfMsgs = F.earlySelfMsgs ∧
      (F.resolveVoteEarly src).decEarlyMsgs = F.decEarlyMsgs := by
  unfold Fast.resolveVoteEarly
  cases hf : F.earlyMsgs.find? (fun m => decide (m.1 = src)) with
  | none =>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h, rfl, rfl⟩
  | some p =>
    dsimp only
    have hmem := List.mem_of_find?_eq_some hf
    have hsrc : p.1 = src := by simpa using List.find?_some hf
    have hpair : (src, p.2) ∈ F.earlyMsgs := hsrc ▸ hmem
    set F1 : Fast := if inNats src F.voteEarlyMsgs then F.recvVote src (some p.2) else F
    have hF1 : F1.inMsgs = F.inMsgs ∧ F1.pick = F.pick ∧ F1.vote = F.vote ∧
        F1.early = F.early ∧ F1.earlyMsgs = F.earlyMsgs ∧ F1.voteEarlyMsgs = F.voteEarlyMsgs ∧
        F.voteMsgs ⊆ F1.voteMsgs ∧
        (∀ e ∈ F1.voteMsgs, e ∈ F.voteMsgs ∨
          (e.1 = src ∧ src ∈ F.voteEarlyMsgs ∧ ∃ v, (src, v) ∈ F.earlyMsgs ∧ e.2 = some v)) ∧
        F1.earlySelfMsgs = F.earlySelfMsgs ∧ F1.decEarlyMsgs = F.decEarlyMsgs := by
      dsimp only [F1]
      split_ifs with hs
      · unfold Fast.recvVote
        split_ifs
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h, rfl, rfl⟩
        · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, List.subset_append_left _ _, fun e he => ?_, rfl, rfl⟩
          rcases List.mem_append.1 he with h | h
          · exact .inl h
          · rw [List.mem_singleton.1 h]
            exact .inr ⟨rfl, (inNats_iff _ _).1 hs, p.2, hpair, rfl⟩
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h, rfl, rfl⟩
    set L1 : Lock := if inNats src F1.lock.candEarlyMsgs then F1.lock.recvCand src p.2 else F1.lock
    set F2 : Fast := { F1 with lock := L1 }
    cases hc : F2.grp.castEarlyMsgs.find? (fun m => decide (m.1 = src)) with
    | none => exact hF1
    | some q =>
      rcases q with ⟨a, S⟩
      dsimp only
      have hr := Fast.resolveConfirm_fields src { F2 with grp := F2.grp.recvBallot src (S, p.2) }
      exact ⟨hr.1.trans hF1.1, hr.2.2.1.trans hF1.2.1, hr.2.2.2.1.trans hF1.2.2.1,
        hr.2.2.2.2.1.trans hF1.2.2.2.1, hr.2.2.2.2.2.1.trans hF1.2.2.2.2.1,
        hr.2.2.2.2.2.2.1.trans hF1.2.2.2.2.2.1,
        by change F.voteMsgs ⊆ (Fast.resolveConfirm src _).voteMsgs; rw [hr.2.1]; exact hF1.2.2.2.2.2.2.1,
        fun e he => hF1.2.2.2.2.2.2.2.1 e (by rw [← hr.2.1]; exact he),
        hr.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hF1.2.2.2.2.2.2.2.2.1,
        hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hF1.2.2.2.2.2.2.2.2.2⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.recvEarly_fast (src : ℕ) (v : ConsensusVal) (F : Fast) :
    (F.recvEarly src v).inMsgs = F.inMsgs ∧ (F.recvEarly src v).pick = F.pick ∧
      (F.recvEarly src v).vote = F.vote ∧ (F.recvEarly src v).early = F.early ∧
      F.earlyMsgs ⊆ (F.recvEarly src v).earlyMsgs ∧
      F.voteMsgs ⊆ (F.recvEarly src v).voteMsgs ∧
      (F.recvEarly src v).voteEarlyMsgs = F.voteEarlyMsgs ∧
      (∀ e ∈ (F.recvEarly src v).earlyMsgs, e ∈ F.earlyMsgs ∨ e = (src, v)) ∧
      (∀ e ∈ (F.recvEarly src v).voteMsgs, e ∈ F.voteMsgs ∨
        (e.1 = src ∧ src ∈ F.voteEarlyMsgs ∧ ∃ w, (src, w) ∈ (F.recvEarly src v).earlyMsgs ∧ e.2 = some w)) ∧
      (F.recvEarly src v).earlySelfMsgs = F.earlySelfMsgs ∧
      (F.recvEarly src v).decEarlyMsgs = F.decEarlyMsgs := by
  unfold Fast.recvEarly
  dsimp only
  have hfl := Fast.recvFlush_fields src F
  split_ifs
  · obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := Fast.resolveVoteEarly_fast src (F.recvFlush src)
    refine ⟨r1.trans hfl.1, r2.trans hfl.2.2.1, r3.trans hfl.2.2.2.1, r4.trans hfl.2.2.2.2.1,
      (r5.trans hfl.2.2.2.2.2.1) ▸ List.Subset.refl _, hfl.2.1 ▸ r7,
      r6.trans hfl.2.2.2.2.2.2.1, fun _ h => .inl ((r5.trans hfl.2.2.2.2.2.1) ▸ h), ?_,
      r9.trans hfl.2.2.2.2.2.2.2.2.2.1, r10.trans hfl.2.2.2.2.2.2.2.2.2.2⟩
    intro e he
    rcases r8 e he with h | ⟨h1, h2, w, hw, h3⟩
    · exact .inl (hfl.2.1 ▸ h)
    · exact .inr ⟨h1, hfl.2.2.2.2.2.2.1 ▸ h2, w, r5.symm ▸ hw, h3⟩
  · set F2 : Fast := { F.recvFlush src with earlyMsgs := (F.recvFlush src).earlyMsgs ++ [(src, v)] }
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := Fast.resolveVoteEarly_fast src F2
    refine ⟨r1.trans hfl.1, r2.trans hfl.2.2.1, r3.trans hfl.2.2.2.1, r4.trans hfl.2.2.2.2.1,
      r5 ▸ hfl.2.2.2.2.2.1 ▸ List.subset_append_left _ _, hfl.2.1 ▸ r7,
      r6.trans hfl.2.2.2.2.2.2.1, ?_, ?_,
      r9.trans hfl.2.2.2.2.2.2.2.2.2.1, r10.trans hfl.2.2.2.2.2.2.2.2.2.2⟩
    · intro e he
      rw [r5] at he
      change e ∈ (F.recvFlush src).earlyMsgs ++ [(src, v)] at he
      rw [hfl.2.2.2.2.2.1] at he
      exact (List.mem_append.1 he).imp id List.mem_singleton.1
    · intro e he
      rcases r8 e he with h | ⟨h1, h2, w, hw, h3⟩
      · exact .inl (hfl.2.1 ▸ h)
      · exact .inr ⟨h1, hfl.2.2.2.2.2.2.1 ▸ h2, w, r5.symm ▸ hw, h3⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.resolveInput_fast (src : ℕ) (F : Fast) :
    (F.resolveInput src).inMsgs = F.inMsgs ∧
      F.voteMsgs ⊆ (F.resolveInput src).voteMsgs ∧
      (F.resolveInput src).pick = F.pick ∧ (F.resolveInput src).vote = F.vote ∧
      (F.resolveInput src).early = F.early ∧
      F.earlyMsgs ⊆ (F.resolveInput src).earlyMsgs ∧
      (F.resolveInput src).voteEarlyMsgs = F.voteEarlyMsgs ∧
      (F.resolveInput src).earlySelfMsgs = F.earlySelfMsgs ∧
      (F.resolveInput src).decEarlyMsgs = F.decEarlyMsgs ∧
      (∀ e ∈ (F.resolveInput src).earlyMsgs, e ∈ F.earlyMsgs ∨
        (e.1 = src ∧ src ∈ F.earlySelfMsgs ∧ (src, e.2) ∈ F.inMsgs)) ∧
      (∀ e ∈ (F.resolveInput src).voteMsgs, e ∈ F.voteMsgs ∨
        (e.1 = src ∧ src ∈ F.voteEarlyMsgs ∧
          ∃ w, (src, w) ∈ (F.resolveInput src).earlyMsgs ∧ e.2 = some w)) := by
  unfold Fast.resolveInput
  cases hi : F.inMsgs.find? (fun m => decide (m.1 = src)) with
  | none =>
    exact ⟨rfl, List.Subset.refl _, rfl, rfl, rfl, List.Subset.refl _, rfl, rfl, rfl,
      fun _ h => .inl h, fun _ h => .inl h⟩
  | some pv =>
    dsimp only
    have hvin : (src, pv.2) ∈ F.inMsgs := by
      have h1 : pv.1 = src := by simpa using List.find?_some hi
      exact h1 ▸ List.mem_of_find?_eq_some hi
    set F1 : Fast := if inNats src F.earlySelfMsgs then F.recvEarly src pv.2 else F
    have hF1 : F1.inMsgs = F.inMsgs ∧ F.voteMsgs ⊆ F1.voteMsgs ∧ F1.pick = F.pick ∧
        F1.vote = F.vote ∧ F1.early = F.early ∧ F.earlyMsgs ⊆ F1.earlyMsgs ∧
        F1.voteEarlyMsgs = F.voteEarlyMsgs ∧ F1.earlySelfMsgs = F.earlySelfMsgs ∧
        F1.decEarlyMsgs = F.decEarlyMsgs ∧
        (∀ e ∈ F1.earlyMsgs, e ∈ F.earlyMsgs ∨ (e.1 = src ∧ src ∈ F.earlySelfMsgs ∧ (src, e.2) ∈ F.inMsgs)) ∧
        (∀ e ∈ F1.voteMsgs, e ∈ F.voteMsgs ∨
          (e.1 = src ∧ src ∈ F.voteEarlyMsgs ∧ ∃ w, (src, w) ∈ F1.earlyMsgs ∧ e.2 = some w)) := by
      dsimp only [F1]
      split_ifs with hes
      · obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := Fast.recvEarly_fast src pv.2 F
        refine ⟨e1, e6, e2, e3, e4, e5, e7, e10, e11, ?_, e9⟩
        intro e he
        rcases e8 e he with h | rfl
        · exact .inl h
        · exact .inr ⟨rfl, (inNats_iff _ _).1 hes, hvin⟩
      · exact ⟨rfl, List.Subset.refl _, rfl, rfl, rfl, List.Subset.refl _, rfl, rfl, rfl,
          fun _ h => .inl h, fun _ h => .inl h⟩
    set L1 : Lock := if inNats src F1.lock.candSelfMsgs then F1.lock.recvCand src pv.2 else F1.lock
    set F2 : Fast := { F1 with lock := L1 }
    cases hs : F2.grp.castSelfMsgs.find? (fun m => decide (m.1 = src)) with
    | none => exact hF1
    | some pS =>
      dsimp only
      have hr := Fast.resolveConfirm_fields src { F2 with grp := F2.grp.recvBallot src (pS.2, pv.2) }
      refine ⟨hr.1.trans hF1.1, by change F.voteMsgs ⊆ (Fast.resolveConfirm src _).voteMsgs; rw [hr.2.1]; exact hF1.2.1,
        hr.2.2.1.trans hF1.2.2.1, hr.2.2.2.1.trans hF1.2.2.2.1, hr.2.2.2.2.1.trans hF1.2.2.2.2.1,
        by change F.earlyMsgs ⊆ (Fast.resolveConfirm src _).earlyMsgs; rw [hr.2.2.2.2.2.1]; exact hF1.2.2.2.2.2.1,
        hr.2.2.2.2.2.2.1.trans hF1.2.2.2.2.2.2.1,
        hr.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hF1.2.2.2.2.2.2.2.1,
        hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hF1.2.2.2.2.2.2.2.2.1,
        fun e he => hF1.2.2.2.2.2.2.2.2.2.1 e (by rw [← hr.2.2.2.2.2.1]; exact he),
        fun e he => ?_⟩
      rcases hF1.2.2.2.2.2.2.2.2.2.2 e (by rw [← hr.2.1]; exact he) with h | ⟨h1, h2, w, hw, h3⟩
      · exact .inl h
      · exact .inr ⟨h1, h2, w, hr.2.2.2.2.2.1.symm ▸ hw, h3⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.recvVoteEarly_fast (src : ℕ) (F : Fast) :
    (F.recvVoteEarly src).inMsgs = F.inMsgs ∧ (F.recvVoteEarly src).pick = F.pick ∧
      (F.recvVoteEarly src).vote = F.vote ∧ (F.recvVoteEarly src).early = F.early ∧
      (F.recvVoteEarly src).earlyMsgs = F.earlyMsgs ∧
      F.voteMsgs ⊆ (F.recvVoteEarly src).voteMsgs ∧
      F.voteEarlyMsgs ⊆ (F.recvVoteEarly src).voteEarlyMsgs ∧
      (∀ x ∈ (F.recvVoteEarly src).voteEarlyMsgs, x ∈ F.voteEarlyMsgs ∨ x = src) ∧
      (∀ e ∈ (F.recvVoteEarly src).voteMsgs, e ∈ F.voteMsgs ∨
        (e.1 = src ∧ src ∈ (F.recvVoteEarly src).voteEarlyMsgs ∧ ∃ w, (src, w) ∈ F.earlyMsgs ∧ e.2 = some w)) ∧
      (F.recvVoteEarly src).earlySelfMsgs = F.earlySelfMsgs ∧
      (F.recvVoteEarly src).decEarlyMsgs = F.decEarlyMsgs := by
  unfold Fast.recvVoteEarly
  dsimp only
  split_ifs
  · obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := Fast.resolveVoteEarly_fast src F
    refine ⟨r1, r2, r3, r4, r5, r7, r6 ▸ List.Subset.refl _,
      fun _ h => .inl (r6 ▸ h), fun e he => (r8 e he).imp id fun ⟨h1, h2, w, hw, h3⟩ =>
        ⟨h1, r6.symm ▸ h2, w, hw, h3⟩, r9, r10⟩
  · set F1 : Fast := { F with voteEarlyMsgs := src :: F.voteEarlyMsgs }
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := Fast.resolveVoteEarly_fast src F1
    refine ⟨r1, r2, r3, r4, r5, r7, r6 ▸ List.subset_cons_self _ _, ?_, ?_, r9, r10⟩
    · intro x hx
      rw [r6] at hx
      exact (List.mem_cons.1 hx).symm
    · intro e he
      rcases r8 e he with h | ⟨h1, h2, w, hw, h3⟩
      · exact .inl h
      · exact .inr ⟨h1, r6.symm ▸ h2, w, hw, h3⟩

/-- Predicate for payloads that carry a ballot cast (and therefore imply a blank vote `some none`). -/
def _root_.Das.IsCastPayload (p : ByteString) : Prop :=
  (∃ q, p = 8 :: q) ∨
  (∃ b0 : UInt8, p = [18, b0]) ∨
  (∃ b0 : UInt8, 26 ≤ b0.toNat ∧ b0.toNat < 218 ∧ p = [b0]) ∨
  (∃ (b0 c : UInt8) (cs : ByteString), 26 ≤ b0.toNat ∧ b0.toNat < 154 ∧ p = b0 :: c :: cs)

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- An input recorded when handling a message was recorded before, or is the content of the
message. -/
theorem handleMsg_inMsgs {msg : Message} {s : Node} {e : ℕ × ConsensusVal}
    (h : e ∈ (s.handleMsg msg).fast.inMsgs) :
    e ∈ s.fast.inMsgs ∨
      ∃ q, msg = (e.1, 1 :: q) ∧ ConsensusValSerial.decode q = some e.2 := by
  obtain ⟨src, p⟩ := msg
  unfold Node.handleMsg at h
  split at h
  · exact .inl h
  · simp only [Fast.recv] at h
    split at h
    · split at h
      · next v hv =>
        rw [(Fast.resolveInput_fast _ _).1] at h
        unfold Fast.recvInput at h
        split_ifs at h
        · exact .inl h
        · rcases List.mem_append.1 h with h | h
          · exact .inl h
          · rw [List.mem_singleton.1 h]
            exact .inr ⟨_, rfl, hv⟩
      · exact .inl h
    · rw [(Fast.recvFlush_fields _ _).1] at h; exact .inl h
    · rw [Fast.recvVote_inMsgs] at h; exact .inl h
    · split at h
      · rw [Fast.recvVote_inMsgs] at h; exact .inl h
      · exact .inl h
    · split at h
      · rw [(Fast.resolveConfirm_fields _ _).1] at h
        change e ∈ (Fast.recvVote _ _ _).inMsgs at h
        rw [Fast.recvVote_inMsgs] at h; exact .inl h
      · exact .inl h
    · exact .inl h
    · split at h <;> exact .inl h
    · rw [(Fast.resolveConfirm_fields _ _).1] at h; exact .inl h
    · split at h
      · rw [(Fast.recvEarly_fast _ _ _).1] at h; exact .inl h
      · exact .inl h
    · rw [(Fast.recvVoteEarly_fast _ _).1] at h; exact .inl h
    · rw [(Fast.resolveVoteEarly_fast _ _).1] at h; exact .inl h
    · rw [(Fast.resolveConfirm_fields _ _).1] at h; exact .inl h
    · rw [(Fast.resolveInput_fast _ _).1, (Fast.recvEarlySelf_fields _ _).1,
        (Fast.recvFlush_fields _ _).1] at h; exact .inl h
    · rw [(Fast.resolveInput_fast _ _).1] at h; exact .inl h
    · rw [(Fast.resolveVoteEarly_fast _ _).1] at h
      change e ∈ (s.fast.recvDecEarly src).inMsgs at h
      rw [(Fast.recvDecEarly_fields _ _).1] at h; exact .inl h
    · split_ifs at h
      · rw [(Fast.resolveVoteEarly_fast _ _).1] at h
        change e ∈ (Fast.recvVote _ _ _).inMsgs at h
        rw [Fast.recvVote_inMsgs] at h; exact .inl h
      · exact .inl h
    · split_ifs at h
      · rw [(Fast.resolveInput_fast _ _).1] at h
        change e ∈ (Fast.recvVote _ _ _).inMsgs at h
        rw [Fast.recvVote_inMsgs] at h; exact .inl h
      · exact .inl h
      · rw [(Fast.resolveVoteEarly_fast _ _).1] at h
        change e ∈ (Fast.recvVote _ _ _).inMsgs at h
        rw [Fast.recvVote_inMsgs] at h; exact .inl h
      · exact .inl h
      · exact .inl h
    · split_ifs at h
      · split at h
        · rw [(Fast.resolveConfirm_fields _ _).1] at h
          change e ∈ (Fast.recvVote _ _ _).inMsgs at h
          rw [Fast.recvVote_inMsgs] at h; exact .inl h
        · exact .inl h
      · exact .inl h
      · exact .inl h

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem handleMsg_inMsgs_mono (msg : Message) (s : Node) :
    s.fast.inMsgs ⊆ (s.handleMsg msg).fast.inMsgs := by
  obtain ⟨src, p⟩ := msg
  unfold Node.handleMsg
  split
  · exact List.Subset.refl _
  · simp only [Fast.recv]
    split
    · split
      · rw [(Fast.resolveInput_fast _ _).1]
        unfold Fast.recvInput
        split_ifs
        · exact List.Subset.refl _
        · exact List.subset_append_left _ _
      · exact List.Subset.refl _
    · rw [(Fast.recvFlush_fields _ _).1]
    · rw [Fast.recvVote_inMsgs]
    · split
      · rw [Fast.recvVote_inMsgs]
      · exact List.Subset.refl _
    · split
      · rw [(Fast.resolveConfirm_fields _ _).1]
        change s.fast.inMsgs ⊆ (Fast.recvVote _ _ _).inMsgs
        rw [Fast.recvVote_inMsgs]
      · exact List.Subset.refl _
    · exact List.Subset.refl _
    · split <;> exact List.Subset.refl _
    · rw [(Fast.resolveConfirm_fields _ _).1]
    · split
      · rw [(Fast.recvEarly_fast _ _ _).1]
      · exact List.Subset.refl _
    · rw [(Fast.recvVoteEarly_fast _ _).1]
    · rw [(Fast.resolveVoteEarly_fast _ _).1]
    · rw [(Fast.resolveConfirm_fields _ _).1]
    · rw [(Fast.resolveInput_fast _ _).1, (Fast.recvEarlySelf_fields _ _).1,
        (Fast.recvFlush_fields _ _).1]
    · rw [(Fast.resolveInput_fast _ _).1]
    · rw [(Fast.resolveVoteEarly_fast _ _).1]
      change s.fast.inMsgs ⊆ (s.fast.recvDecEarly src).inMsgs
      rw [(Fast.recvDecEarly_fields _ _).1]
    · split_ifs
      · rw [(Fast.resolveVoteEarly_fast _ _).1]
        change s.fast.inMsgs ⊆ (Fast.recvVote _ _ _).inMsgs
        rw [Fast.recvVote_inMsgs]
      · exact List.Subset.refl _
    · split_ifs
      · rw [(Fast.resolveInput_fast _ _).1]
        change s.fast.inMsgs ⊆ (Fast.recvVote _ _ _).inMsgs
        rw [Fast.recvVote_inMsgs]
      · exact List.Subset.refl _
      · rw [(Fast.resolveVoteEarly_fast _ _).1]
        change s.fast.inMsgs ⊆ (Fast.recvVote _ _ _).inMsgs
        rw [Fast.recvVote_inMsgs]
      · exact List.Subset.refl _
      · exact List.Subset.refl _
    · split_ifs
      · split
        · rw [(Fast.resolveConfirm_fields _ _).1]
          change s.fast.inMsgs ⊆ (Fast.recvVote _ _ _).inMsgs
          rw [Fast.recvVote_inMsgs]
        · exact List.Subset.refl _
      · exact List.Subset.refl _
      · exact List.Subset.refl _

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem handleMsg_inMsgs_nodup (msg : Message) (s : Node)
    (hn : ∀ j v w, (j, v) ∈ s.fast.inMsgs → (j, w) ∈ s.fast.inMsgs → v = w) :
    ∀ j v w, (j, v) ∈ (s.handleMsg msg).fast.inMsgs → (j, w) ∈ (s.handleMsg msg).fast.inMsgs → v = w := by
  obtain ⟨src, p⟩ := msg
  intro j v w
  unfold Node.handleMsg
  split
  · exact hn j v w
  · simp only [Fast.recv]
    split
    · split
      · rw [(Fast.resolveInput_fast _ _).1]
        unfold Fast.recvInput
        split_ifs with hmem
        · exact hn j v w
        · intro hv hw
          dsimp only at hv hw
          have hnot : ∀ x, (src, x) ∉ s.fast.inMsgs := fun x hx =>
            hmem ((inNats_iff _ _).2 (List.mem_map.2 ⟨(src, x), hx, rfl⟩))
          rcases List.mem_append.1 hv with hv1 | hv1
          · rcases List.mem_append.1 hw with hw1 | hw1
            · exact hn j v w hv1 hw1
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.1 hw1)
              exact absurd hv1 (hnot v)
          · rcases List.mem_append.1 hw with hw1 | hw1
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.1 hv1)
              exact absurd hw1 (hnot w)
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.1 hv1)
              exact (Prod.mk.inj (List.mem_singleton.1 hw1)).2.symm
      · exact hn j v w
    · rw [(Fast.recvFlush_fields _ _).1]; exact hn j v w
    · rw [Fast.recvVote_inMsgs]; exact hn j v w
    · split
      · rw [Fast.recvVote_inMsgs]; exact hn j v w
      · exact hn j v w
    · split
      · rw [(Fast.resolveConfirm_fields _ _).1]
        intro hv hw
        change (j, v) ∈ (Fast.recvVote _ _ _).inMsgs at hv
        change (j, w) ∈ (Fast.recvVote _ _ _).inMsgs at hw
        rw [Fast.recvVote_inMsgs] at hv hw; exact hn j v w hv hw
      · exact hn j v w
    · exact hn j v w
    · split <;> exact hn j v w
    · rw [(Fast.resolveConfirm_fields _ _).1]; exact hn j v w
    · split
      · rw [(Fast.recvEarly_fast _ _ _).1]; exact hn j v w
      · exact hn j v w
    · rw [(Fast.recvVoteEarly_fast _ _).1]; exact hn j v w
    · rw [(Fast.resolveVoteEarly_fast _ _).1]; exact hn j v w
    · rw [(Fast.resolveConfirm_fields _ _).1]; exact hn j v w
    · rw [(Fast.resolveInput_fast _ _).1, (Fast.recvEarlySelf_fields _ _).1,
        (Fast.recvFlush_fields _ _).1]; exact hn j v w
    · rw [(Fast.resolveInput_fast _ _).1]; exact hn j v w
    · rw [(Fast.resolveVoteEarly_fast _ _).1]
      intro hv hw
      change (j, v) ∈ (s.fast.recvDecEarly src).inMsgs at hv
      change (j, w) ∈ (s.fast.recvDecEarly src).inMsgs at hw
      rw [(Fast.recvDecEarly_fields _ _).1] at hv hw; exact hn j v w hv hw
    · split_ifs
      · rw [(Fast.resolveVoteEarly_fast _ _).1]
        intro hv hw
        change (j, v) ∈ (Fast.recvVote _ _ _).inMsgs at hv
        change (j, w) ∈ (Fast.recvVote _ _ _).inMsgs at hw
        rw [Fast.recvVote_inMsgs] at hv hw; exact hn j v w hv hw
      · exact hn j v w
    · split_ifs
      · rw [(Fast.resolveInput_fast _ _).1]
        intro hv hw
        change (j, v) ∈ (Fast.recvVote _ _ _).inMsgs at hv
        change (j, w) ∈ (Fast.recvVote _ _ _).inMsgs at hw
        rw [Fast.recvVote_inMsgs] at hv hw; exact hn j v w hv hw
      · exact hn j v w
      · rw [(Fast.resolveVoteEarly_fast _ _).1]
        intro hv hw
        change (j, v) ∈ (Fast.recvVote _ _ _).inMsgs at hv
        change (j, w) ∈ (Fast.recvVote _ _ _).inMsgs at hw
        rw [Fast.recvVote_inMsgs] at hv hw; exact hn j v w hv hw
      · exact hn j v w
      · exact hn j v w
    · split_ifs
      · split
        · rw [(Fast.resolveConfirm_fields _ _).1]
          intro hv hw
          change (j, v) ∈ (Fast.recvVote _ _ _).inMsgs at hv
          change (j, w) ∈ (Fast.recvVote _ _ _).inMsgs at hw
          rw [Fast.recvVote_inMsgs] at hv hw; exact hn j v w hv hw
        · exact hn j v w
      · exact hn j v w
      · exact hn j v w

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.decodeActivated_cons_ge26 (b0 : UInt8) (q : ByteString) (hlo : 26 ≤ b0.toNat) :
    decodeActivated (b0 :: q) = none := by
  generalize hp : b0 :: q = p
  unfold decodeActivated
  split
  · have h := (List.cons.inj hp).1; rw [h] at hlo; exact absurd hlo (by decide)
  · rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.Fast.recv_singleton_castSelf (n src : ℕ) (b0 : UInt8) (F : Fast)
    (hlo : 26 ≤ b0.toNat) (hhi : b0.toNat < 154) :
    F.recv n src [b0] =
      if (maskToList (b0.toNat - 26)).length ≤ n then
        ({ F.recvVote src none with grp := F.grp.recvCastSelf src (maskToList (b0.toNat - 26)) }).resolveInput src
      else F := by
  generalize hp : [b0] = p
  unfold Fast.recv
  split
  · have h := (List.cons.inj hp).1; rw [h] at hlo; exact absurd hlo (by decide)
  · have h := (List.cons.inj hp).1; rw [h] at hlo; exact absurd hlo (by decide)
  · have h := (List.cons.inj hp).1; rw [h] at hlo; exact absurd hlo (by decide)
  · have h := (List.cons.inj hp).1; rw [h] at hlo; exact absurd hlo (by decide)
  · have h := (List.cons.inj hp).1; rw [h] at hlo; exact absurd hlo (by decide)
  · have h := (List.cons.inj hp).1; rw [h] at hlo; exact absurd hlo (by decide)
  · have h := (List.cons.inj hp).1; rw [h] at hlo; exact absurd hlo (by decide)
  · cases hp
  · have h := (List.cons.inj hp).1; rw [h] at hlo; exact absurd hlo (by decide)
  · have h := (List.cons.inj hp).1; rw [h] at hlo; exact absurd hlo (by decide)
  · have h := (List.cons.inj hp).1; rw [h] at hlo; exact absurd hlo (by decide)
  · have h := (List.cons.inj hp).1; rw [h] at hlo; exact absurd hlo (by decide)
  · have h := (List.cons.inj hp).1; rw [h] at hlo; exact absurd hlo (by decide)
  · have h := (List.cons.inj hp).1; rw [h] at hlo; exact absurd hlo (by decide)
  · have h := (List.cons.inj hp).1; rw [h] at hlo; exact absurd hlo (by decide)
  · cases (List.cons.inj hp).2
  · cases hp
    have hcond : (26 ≤ b0.toNat && b0.toNat < 154) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hlo, hhi⟩
    simp only [hcond, ↓reduceIte]
  · cases (List.cons.inj hp).2

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.Fast.recv_singleton_castEarly (n src : ℕ) (b0 : UInt8) (F : Fast)
    (hlo : 154 ≤ b0.toNat) (hhi : b0.toNat < 218) :
    F.recv n src [b0] =
      if (maskToList (2 * (b0.toNat - 154) + 1)).length ≤ n then
        ({ F.recvVote src none with grp := F.grp.recvCastEarly src (maskToList (2 * (b0.toNat - 154) + 1)) }).resolveVoteEarly src
      else F := by
  generalize hp : [b0] = p
  unfold Fast.recv
  split
  · have h := (List.cons.inj hp).1; rw [h] at hlo; exact absurd hlo (by decide)
  · have h := (List.cons.inj hp).1; rw [h] at hlo; exact absurd hlo (by decide)
  · have h := (List.cons.inj hp).1; rw [h] at hlo; exact absurd hlo (by decide)
  · have h := (List.cons.inj hp).1; rw [h] at hlo; exact absurd hlo (by decide)
  · have h := (List.cons.inj hp).1; rw [h] at hlo; exact absurd hlo (by decide)
  · have h := (List.cons.inj hp).1; rw [h] at hlo; exact absurd hlo (by decide)
  · have h := (List.cons.inj hp).1; rw [h] at hlo; exact absurd hlo (by decide)
  · cases hp
  · have h := (List.cons.inj hp).1; rw [h] at hlo; exact absurd hlo (by decide)
  · have h := (List.cons.inj hp).1; rw [h] at hlo; exact absurd hlo (by decide)
  · have h := (List.cons.inj hp).1; rw [h] at hlo; exact absurd hlo (by decide)
  · have h := (List.cons.inj hp).1; rw [h] at hlo; exact absurd hlo (by decide)
  · have h := (List.cons.inj hp).1; rw [h] at hlo; exact absurd hlo (by decide)
  · have h := (List.cons.inj hp).1; rw [h] at hlo; exact absurd hlo (by decide)
  · have h := (List.cons.inj hp).1; rw [h] at hlo; exact absurd hlo (by decide)
  · cases (List.cons.inj hp).2
  · cases hp
    have h1 : ¬ (26 ≤ b0.toNat && b0.toNat < 154) = true := by simp; omega
    have h2 : (154 ≤ b0.toNat && b0.toNat < 218) = true := by simp; omega
    simp [h1, h2]
  · cases (List.cons.inj hp).2

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.Fast.recv_cons2_cast (n src : ℕ) (b0 c : UInt8) (cs : ByteString) (F : Fast)
    (hlo : 26 ≤ b0.toNat) (hhi : b0.toNat < 154) :
    F.recv n src (b0 :: c :: cs) =
      if (maskToList (b0.toNat - 26)).length ≤ n then
        match ConsensusValSerial.decode (c :: cs) with
        | some v => ({ F.recvVote src none with grp := F.grp.recvBallot src (maskToList (b0.toNat - 26), v) }).resolveConfirm src
        | none => F
      else F := by
  generalize hp : b0 :: c :: cs = p
  unfold Fast.recv
  split
  · have h := (List.cons.inj hp).1; rw [h] at hlo; exact absurd hlo (by decide)
  · cases (List.cons.inj hp).2
  · cases (List.cons.inj hp).2
  · have h := (List.cons.inj hp).1; rw [h] at hlo; exact absurd hlo (by decide)
  · have h := (List.cons.inj hp).1; rw [h] at hlo; exact absurd hlo (by decide)
  · cases (List.cons.inj hp).2
  · have h := (List.cons.inj hp).1; rw [h] at hlo; exact absurd hlo (by decide)
  · cases hp
  · have h := (List.cons.inj hp).1; rw [h] at hlo; exact absurd hlo (by decide)
  · cases (List.cons.inj hp).2
  · cases (List.cons.inj hp).2
  · cases (List.cons.inj hp).2
  · cases (List.cons.inj hp).2
  · cases (List.cons.inj hp).2
  · cases (List.cons.inj hp).2
  · have h := (List.cons.inj hp).1; rw [h] at hlo; exact absurd hlo (by decide)
  · cases (List.cons.inj hp).2
  · cases hp
    have hcond : (26 ≤ b0.toNat && b0.toNat < 154) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hlo, hhi⟩
    simp only [hcond, ↓reduceIte]
    rfl

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- A vote recorded when handling a message was recorded before, or is the content of the
message (or resolved from `VoteEarly`). -/
theorem handleMsg_voteMsgs {msg : Message} {s : Node} {e : ℕ × Option ConsensusVal}
    (h : e ∈ (s.handleMsg msg).fast.voteMsgs) :
    e ∈ s.fast.voteMsgs ∨ (msg = (e.1, [3]) ∧ e.2 = none) ∨
      (∃ q v, msg = (e.1, 4 :: q) ∧ ConsensusValSerial.decode q = some v ∧ e.2 = some v) ∨
      (e.1 = msg.1 ∧ IsCastPayload msg.2 ∧ e.2 = none) ∨
      (e.1 = msg.1 ∧ msg.1 ∈ (s.handleMsg msg).fast.voteEarlyMsgs ∧
        ∃ w, (msg.1, w) ∈ (s.handleMsg msg).fast.earlyMsgs ∧ e.2 = some w) := by
  have hV_ve : ∀ (src : ℕ) (o : Option ConsensusVal) (F : Fast),
      (F.recvVote src o).voteEarlyMsgs = F.voteEarlyMsgs ∧
      (F.recvVote src o).earlyMsgs = F.earlyMsgs := fun src o F => by
    unfold Fast.recvVote; split_ifs <;> exact ⟨rfl, rfl⟩
  obtain ⟨src, p⟩ := msg
  revert h
  unfold Node.handleMsg
  split
  · intro h; exact .inl h
  · simp only [Fast.recv]
    split
    · split
      · next v _ =>
        intro h
        have hr := Fast.resolveInput_fast src (s.fast.recvInput src v)
        rcases hr.2.2.2.2.2.2.2.2.2.2 e h with h | ⟨h1, h2, w, hw, h3⟩
        · rw [Fast.recvInput_voteMsgs] at h; exact .inl h
        · exact .inr (.inr (.inr (.inr ⟨h1, hr.2.2.2.2.2.2.1.symm ▸ h2, w, hw, h3⟩)))
      · intro h; exact .inl h
    · intro h; rw [(Fast.recvFlush_fields _ _).2.1] at h; exact .inl h
    · intro h
      rcases Fast.mem_recvVote h with h | rfl
      · exact .inl h
      · exact .inr (.inl ⟨rfl, rfl⟩)
    · split
      · next v hv =>
        intro h
        rcases Fast.mem_recvVote h with h | rfl
        · exact .inl h
        · exact .inr (.inr (.inl ⟨_, v, rfl, hv, rfl⟩))
      · intro h; exact .inl h
    · split
      · intro h
        rw [(Fast.resolveConfirm_fields _ _).2.1] at h
        rcases Fast.mem_recvVote h with h | rfl
        · exact .inl h
        · exact .inr (.inr (.inr (.inl ⟨rfl, .inl ⟨_, rfl⟩, rfl⟩)))
      · intro h; exact .inl h
    · intro h; exact .inl h
    · split <;> (intro h; exact .inl h)
    · intro h; rw [(Fast.resolveConfirm_fields _ _).2.1] at h; exact .inl h
    · split
      · next v _ =>
        intro h
        rcases (Fast.recvEarly_fast src v s.fast).2.2.2.2.2.2.2.2.1 e h with h | ⟨h1, h2, w, hw, h3⟩
        · exact .inl h
        · exact .inr (.inr (.inr (.inr ⟨h1, (Fast.recvEarly_fast src v s.fast).2.2.2.2.2.2.1.symm ▸ h2, w, hw, h3⟩)))
      · intro h; exact .inl h
    · intro h
      rcases (Fast.recvVoteEarly_fast src s.fast).2.2.2.2.2.2.2.2.1 e h with h | ⟨h1, h2, w, hw, h3⟩
      · exact .inl h
      · exact .inr (.inr (.inr (.inr ⟨h1, h2, w, (Fast.recvVoteEarly_fast src s.fast).2.2.2.2.1.symm ▸ hw, h3⟩)))
    · intro h
      have hr := Fast.resolveVoteEarly_fast src { s.fast with lock := s.fast.lock.recvCandEarly src }
      rcases hr.2.2.2.2.2.2.2.1 e h with h | ⟨h1, h2, w, hw, h3⟩
      · exact .inl h
      · exact .inr (.inr (.inr (.inr ⟨h1, hr.2.2.2.2.2.1.symm ▸ h2, w, hr.2.2.2.2.1.symm ▸ hw, h3⟩)))
    · intro h; rw [(Fast.resolveConfirm_fields _ _).2.1] at h; exact .inl h
    · intro h
      have hr := Fast.resolveInput_fast src ((s.fast.recvFlush src).recvEarlySelf src)
      rcases hr.2.2.2.2.2.2.2.2.2.2 e h with h | ⟨h1, h2, w, hw, h3⟩
      · rw [(Fast.recvEarlySelf_fields _ _).2.1, (Fast.recvFlush_fields _ _).2.1] at h; exact .inl h
      · exact .inr (.inr (.inr (.inr ⟨h1, hr.2.2.2.2.2.2.1.symm ▸ h2, w, hw, h3⟩)))
    · intro h
      have hr := Fast.resolveInput_fast src { s.fast with lock := s.fast.lock.recvCandSelf src }
      rcases hr.2.2.2.2.2.2.2.2.2.2 e h with h | ⟨h1, h2, w, hw, h3⟩
      · exact .inl h
      · exact .inr (.inr (.inr (.inr ⟨h1, hr.2.2.2.2.2.2.1.symm ▸ h2, w, hw, h3⟩)))
    · intro h
      have hr := Fast.resolveVoteEarly_fast src { s.fast.recvDecEarly src with lock := s.fast.lock.recvCandEarly src }
      rcases hr.2.2.2.2.2.2.2.1 e h with h | ⟨h1, h2, w, hw, h3⟩
      · change e ∈ (s.fast.recvDecEarly src).voteMsgs at h
        rw [(Fast.recvDecEarly_fields _ _).2.1] at h; exact .inl h
      · exact .inr (.inr (.inr (.inr ⟨h1, hr.2.2.2.2.2.1.symm ▸ h2, w, hr.2.2.2.2.1.symm ▸ hw, h3⟩)))
    · next b0 _ =>
      split_ifs
      · intro h
        set F1 : Fast := { s.fast.recvVote src none with grp := s.fast.grp.recvCastEarly src (maskToList b0.toNat) }
        have hr := Fast.resolveVoteEarly_fast src F1
        rcases hr.2.2.2.2.2.2.2.1 e h with h | ⟨h1, h2, w, hw, h3⟩
        · rcases Fast.mem_recvVote h with h | rfl
          · exact .inl h
          · exact .inr (.inr (.inr (.inl ⟨rfl, .inr (.inl ⟨b0, rfl⟩), rfl⟩)))
        · exact .inr (.inr (.inr (.inr ⟨h1, hr.2.2.2.2.2.1.symm ▸ h2, w, hr.2.2.2.2.1.symm ▸ hw, h3⟩)))
      · intro h; exact .inl h
    · next b0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      split_ifs with h1 _ h2 _
      · intro h
        rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1
        have hr := Fast.resolveInput_fast src
          { s.fast.recvVote src none with grp := s.fast.grp.recvCastSelf src (maskToList (b0.toNat - 26)) }
        rcases hr.2.2.2.2.2.2.2.2.2.2 e h with h | ⟨h1r, h2r, w, hw, h3r⟩
        · rcases Fast.mem_recvVote h with h | rfl
          · exact .inl h
          · exact .inr (.inr (.inr (.inl ⟨rfl, .inr (.inr (.inl ⟨b0, h1.1, by omega, rfl⟩)), rfl⟩)))
        · exact .inr (.inr (.inr (.inr ⟨h1r, hr.2.2.2.2.2.2.1.symm ▸ h2r, w, hw, h3r⟩)))
      · intro h; exact .inl h
      · intro h
        rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h2
        have hr := Fast.resolveVoteEarly_fast src
          { s.fast.recvVote src none with grp := s.fast.grp.recvCastEarly src (maskToList (2 * (b0.toNat - 154) + 1)) }
        rcases hr.2.2.2.2.2.2.2.1 e h with h | ⟨h1r, h2r, w, hw, h3r⟩
        · rcases Fast.mem_recvVote h with h | rfl
          · exact .inl h
          · exact .inr (.inr (.inr (.inl ⟨rfl, .inr (.inr (.inl ⟨b0, by omega, h2.2, rfl⟩)), rfl⟩)))
        · exact .inr (.inr (.inr (.inr ⟨h1r, hr.2.2.2.2.2.1.symm ▸ h2r, w, hr.2.2.2.2.1.symm ▸ hw, h3r⟩)))
      · intro h; exact .inl h
      · intro h; exact .inl h
    · split_ifs with h1 _
      · split
        · intro h
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1
          rw [(Fast.resolveConfirm_fields _ _).2.1] at h
          rcases Fast.mem_recvVote h with h | rfl
          · exact .inl h
          · exact .inr (.inr (.inr (.inl ⟨rfl, .inr (.inr (.inr ⟨_, _, _, h1.1, h1.2, rfl⟩)), rfl⟩)))
        · intro h; exact .inl h
      · intro h; exact .inl h
      · intro h; exact .inl h

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem handleMsg_earlyMsgs {msg : Message} {s : Node} {e : ℕ × ConsensusVal}
    (h : e ∈ (s.handleMsg msg).fast.earlyMsgs) :
    e ∈ s.fast.earlyMsgs ∨
      (∃ q, msg = (e.1, 13 :: q) ∧ ConsensusValSerial.decode q = some e.2) ∨
      (e.1 = msg.1 ∧ msg.1 ∈ (s.handleMsg msg).fast.earlySelfMsgs ∧
        (msg.1, e.2) ∈ (s.handleMsg msg).fast.inMsgs) := by
  obtain ⟨src, p⟩ := msg
  revert h
  unfold Node.handleMsg
  split
  · intro h; exact .inl h
  · simp only [Fast.recv]
    split
    · split
      · next v _ =>
        intro h
        have hr := Fast.resolveInput_fast src (s.fast.recvInput src v)
        rcases hr.2.2.2.2.2.2.2.2.2.1 e h with h | ⟨h1, h2, h3⟩
        · unfold Fast.recvInput at h; split_ifs at h <;> exact .inl h
        · exact .inr (.inr ⟨h1, hr.2.2.2.2.2.2.2.1.symm ▸ h2, hr.1.symm ▸ h3⟩)
      · intro h; exact .inl h
    · intro h; rw [(Fast.recvFlush_fields _ _).2.2.2.2.2.1] at h; exact .inl h
    · intro h; unfold Fast.recvVote at h; split_ifs at h <;> exact .inl h
    · split
      · intro h; unfold Fast.recvVote at h; split_ifs at h <;> exact .inl h
      · intro h; exact .inl h
    · split
      · intro h
        rw [(Fast.resolveConfirm_fields _ _).2.2.2.2.2.1] at h
        change e ∈ (Fast.recvVote _ _ _).earlyMsgs at h
        unfold Fast.recvVote at h; split_ifs at h <;> exact .inl h
      · intro h; exact .inl h
    · intro h; exact .inl h
    · split <;> (intro h; exact .inl h)
    · intro h; rw [(Fast.resolveConfirm_fields _ _).2.2.2.2.2.1] at h; exact .inl h
    · split
      · next v hv =>
        intro h
        rcases (Fast.recvEarly_fast src v s.fast).2.2.2.2.2.2.2.1 e h with h | rfl
        · exact .inl h
        · exact .inr (.inl ⟨_, rfl, hv⟩)
      · intro h; exact .inl h
    · intro h; rw [(Fast.recvVoteEarly_fast _ _).2.2.2.2.1] at h; exact .inl h
    · intro h; rw [(Fast.resolveVoteEarly_fast _ _).2.2.2.2.1] at h; exact .inl h
    · intro h; rw [(Fast.resolveConfirm_fields _ _).2.2.2.2.2.1] at h; exact .inl h
    · intro h
      have hr := Fast.resolveInput_fast src ((s.fast.recvFlush src).recvEarlySelf src)
      rcases hr.2.2.2.2.2.2.2.2.2.1 e h with h | ⟨h1, h2, h3⟩
      · rw [(Fast.recvEarlySelf_fields _ _).2.2.2.2.2.1, (Fast.recvFlush_fields _ _).2.2.2.2.2.1] at h
        exact .inl h
      · exact .inr (.inr ⟨h1, hr.2.2.2.2.2.2.2.1.symm ▸ h2, hr.1.symm ▸ h3⟩)
    · intro h
      have hr := Fast.resolveInput_fast src { s.fast with lock := s.fast.lock.recvCandSelf src }
      rcases hr.2.2.2.2.2.2.2.2.2.1 e h with h | ⟨h1, h2, h3⟩
      · exact .inl h
      · exact .inr (.inr ⟨h1, hr.2.2.2.2.2.2.2.1.symm ▸ h2, hr.1.symm ▸ h3⟩)
    · intro h
      rw [(Fast.resolveVoteEarly_fast _ _).2.2.2.2.1] at h
      change e ∈ (s.fast.recvDecEarly src).earlyMsgs at h
      rw [(Fast.recvDecEarly_fields _ _).2.2.2.2.2.1] at h; exact .inl h
    · split_ifs
      · intro h
        rw [(Fast.resolveVoteEarly_fast _ _).2.2.2.2.1] at h
        change e ∈ (Fast.recvVote _ _ _).earlyMsgs at h
        unfold Fast.recvVote at h; split_ifs at h <;> exact .inl h
      · intro h; exact .inl h
    · split_ifs
      · intro h
        set F1 : Fast := { s.fast.recvVote src none with grp := s.fast.grp.recvCastSelf src (maskToList _) }
        have hr := Fast.resolveInput_fast src F1
        rcases hr.2.2.2.2.2.2.2.2.2.1 e h with h | ⟨h1, h2, h3⟩
        · change e ∈ (Fast.recvVote _ _ _).earlyMsgs at h
          unfold Fast.recvVote at h; split_ifs at h <;> exact .inl h
        · exact .inr (.inr ⟨h1, hr.2.2.2.2.2.2.2.1.symm ▸ h2, hr.1.symm ▸ h3⟩)
      · intro h; exact .inl h
      · intro h
        rw [(Fast.resolveVoteEarly_fast _ _).2.2.2.2.1] at h
        change e ∈ (Fast.recvVote _ _ _).earlyMsgs at h
        unfold Fast.recvVote at h; split_ifs at h <;> exact .inl h
      · intro h; exact .inl h
      · intro h; exact .inl h
    · split_ifs
      · split
        · intro h
          rw [(Fast.resolveConfirm_fields _ _).2.2.2.2.2.1] at h
          change e ∈ (Fast.recvVote _ _ _).earlyMsgs at h
          unfold Fast.recvVote at h; split_ifs at h <;> exact .inl h
        · intro h; exact .inl h
      · intro h; exact .inl h
      · intro h; exact .inl h

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem handleMsg_voteEarlyMsgs {msg : Message} {s : Node} {x : ℕ}
    (h : x ∈ (s.handleMsg msg).fast.voteEarlyMsgs) :
    x ∈ s.fast.voteEarlyMsgs ∨ msg = (x, [14]) := by
  obtain ⟨src, p⟩ := msg
  unfold Node.handleMsg at h
  split at h
  · exact .inl h
  · simp only [Fast.recv] at h
    split at h
    · split at h
      · rw [(Fast.resolveInput_fast _ _).2.2.2.2.2.2.1] at h
        unfold Fast.recvInput at h; split_ifs at h <;> exact .inl h
      · exact .inl h
    · rw [(Fast.recvFlush_fields _ _).2.2.2.2.2.2.1] at h; exact .inl h
    · unfold Fast.recvVote at h; split_ifs at h <;> exact .inl h
    · split at h
      · unfold Fast.recvVote at h; split_ifs at h <;> exact .inl h
      · exact .inl h
    · split at h
      · rw [(Fast.resolveConfirm_fields _ _).2.2.2.2.2.2.1] at h
        change x ∈ (Fast.recvVote _ _ _).voteEarlyMsgs at h
        unfold Fast.recvVote at h; split_ifs at h <;> exact .inl h
      · exact .inl h
    · exact .inl h
    · split at h <;> exact .inl h
    · rw [(Fast.resolveConfirm_fields _ _).2.2.2.2.2.2.1] at h; exact .inl h
    · split at h
      · rw [(Fast.recvEarly_fast _ _ _).2.2.2.2.2.2.1] at h; exact .inl h
      · exact .inl h
    · rcases (Fast.recvVoteEarly_fast src s.fast).2.2.2.2.2.2.2.1 x h with h | rfl
      · exact .inl h
      · exact .inr rfl
    · rw [(Fast.resolveVoteEarly_fast _ _).2.2.2.2.2.1] at h; exact .inl h
    · rw [(Fast.resolveConfirm_fields _ _).2.2.2.2.2.2.1] at h; exact .inl h
    · rw [(Fast.resolveInput_fast _ _).2.2.2.2.2.2.1, (Fast.recvEarlySelf_fields _ _).2.2.2.2.2.2.1,
        (Fast.recvFlush_fields _ _).2.2.2.2.2.2.1] at h; exact .inl h
    · rw [(Fast.resolveInput_fast _ _).2.2.2.2.2.2.1] at h; exact .inl h
    · rw [(Fast.resolveVoteEarly_fast _ _).2.2.2.2.2.1] at h
      change x ∈ (s.fast.recvDecEarly src).voteEarlyMsgs at h
      rw [(Fast.recvDecEarly_fields _ _).2.2.2.2.2.2.1] at h; exact .inl h
    · split_ifs at h
      · rw [(Fast.resolveVoteEarly_fast _ _).2.2.2.2.2.1] at h
        change x ∈ (Fast.recvVote _ _ _).voteEarlyMsgs at h
        unfold Fast.recvVote at h; split_ifs at h <;> exact .inl h
      · exact .inl h
    · split_ifs at h
      · rw [(Fast.resolveInput_fast _ _).2.2.2.2.2.2.1] at h
        change x ∈ (Fast.recvVote _ _ _).voteEarlyMsgs at h
        unfold Fast.recvVote at h; split_ifs at h <;> exact .inl h
      · exact .inl h
      · rw [(Fast.resolveVoteEarly_fast _ _).2.2.2.2.2.1] at h
        change x ∈ (Fast.recvVote _ _ _).voteEarlyMsgs at h
        unfold Fast.recvVote at h; split_ifs at h <;> exact .inl h
      · exact .inl h
      · exact .inl h
    · split_ifs at h
      · split at h
        · rw [(Fast.resolveConfirm_fields _ _).2.2.2.2.2.2.1] at h
          change x ∈ (Fast.recvVote _ _ _).voteEarlyMsgs at h
          unfold Fast.recvVote at h; split_ifs at h <;> exact .inl h
        · exact .inl h
      · exact .inl h
      · exact .inl h

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem handleMsg_earlySelfMsgs {msg : Message} {s : Node} {x : ℕ}
    (h : x ∈ (s.handleMsg msg).fast.earlySelfMsgs) :
    x ∈ s.fast.earlySelfMsgs ∨ msg = (x, [17]) := by
  obtain ⟨src, p⟩ := msg
  unfold Node.handleMsg at h
  split at h
  · exact .inl h
  · simp only [Fast.recv] at h
    split at h
    · split at h
      · rw [(Fast.resolveInput_fast _ _).2.2.2.2.2.2.2.1] at h
        unfold Fast.recvInput at h; split_ifs at h <;> exact .inl h
      · exact .inl h
    · rw [(Fast.recvFlush_fields _ _).2.2.2.2.2.2.2.2.2.1] at h; exact .inl h
    · unfold Fast.recvVote at h; split_ifs at h <;> exact .inl h
    · split at h
      · unfold Fast.recvVote at h; split_ifs at h <;> exact .inl h
      · exact .inl h
    · split at h
      · rw [(Fast.resolveConfirm_fields _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h
        change x ∈ (Fast.recvVote _ _ _).earlySelfMsgs at h
        unfold Fast.recvVote at h; split_ifs at h <;> exact .inl h
      · exact .inl h
    · exact .inl h
    · split at h <;> exact .inl h
    · rw [(Fast.resolveConfirm_fields _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h; exact .inl h
    · split at h
      · rw [(Fast.recvEarly_fast _ _ _).2.2.2.2.2.2.2.2.2.1] at h; exact .inl h
      · exact .inl h
    · rw [(Fast.recvVoteEarly_fast _ _).2.2.2.2.2.2.2.2.2.1] at h; exact .inl h
    · rw [(Fast.resolveVoteEarly_fast _ _).2.2.2.2.2.2.2.2.1] at h; exact .inl h
    · rw [(Fast.resolveConfirm_fields _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h; exact .inl h
    · rw [(Fast.resolveInput_fast _ _).2.2.2.2.2.2.2.1] at h
      rcases (Fast.recvEarlySelf_fields src (s.fast.recvFlush src)).2.2.2.2.2.2.2.2.2.2.2 x h with h | rfl
      · rw [(Fast.recvFlush_fields _ _).2.2.2.2.2.2.2.2.2.1] at h; exact .inl h
      · exact .inr rfl
    · rw [(Fast.resolveInput_fast _ _).2.2.2.2.2.2.2.1] at h; exact .inl h
    · rw [(Fast.resolveVoteEarly_fast _ _).2.2.2.2.2.2.2.2.1] at h
      change x ∈ (s.fast.recvDecEarly src).earlySelfMsgs at h
      rw [(Fast.recvDecEarly_fields _ _).2.2.2.2.2.2.2.2.2.1] at h; exact .inl h
    · split_ifs at h
      · rw [(Fast.resolveVoteEarly_fast _ _).2.2.2.2.2.2.2.2.1] at h
        change x ∈ (Fast.recvVote _ _ _).earlySelfMsgs at h
        unfold Fast.recvVote at h; split_ifs at h <;> exact .inl h
      · exact .inl h
    · split_ifs at h
      · rw [(Fast.resolveInput_fast _ _).2.2.2.2.2.2.2.1] at h
        change x ∈ (Fast.recvVote _ _ _).earlySelfMsgs at h
        unfold Fast.recvVote at h; split_ifs at h <;> exact .inl h
      · exact .inl h
      · rw [(Fast.resolveVoteEarly_fast _ _).2.2.2.2.2.2.2.2.1] at h
        change x ∈ (Fast.recvVote _ _ _).earlySelfMsgs at h
        unfold Fast.recvVote at h; split_ifs at h <;> exact .inl h
      · exact .inl h
      · exact .inl h
    · split_ifs at h
      · split at h
        · rw [(Fast.resolveConfirm_fields _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h
          change x ∈ (Fast.recvVote _ _ _).earlySelfMsgs at h
          unfold Fast.recvVote at h; split_ifs at h <;> exact .inl h
        · exact .inl h
      · exact .inl h
      · exact .inl h

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem handleMsg_decEarlyMsgs {msg : Message} {s : Node} {x : ℕ}
    (h : x ∈ (s.handleMsg msg).fast.decEarlyMsgs) :
    x ∈ s.fast.decEarlyMsgs ∨ msg = (x, [21]) := by
  obtain ⟨src, p⟩ := msg
  unfold Node.handleMsg at h
  split at h
  · exact .inl h
  · simp only [Fast.recv] at h
    split at h
    · split at h
      · rw [(Fast.resolveInput_fast _ _).2.2.2.2.2.2.2.2.1] at h
        unfold Fast.recvInput at h; split_ifs at h <;> exact .inl h
      · exact .inl h
    · rw [(Fast.recvFlush_fields _ _).2.2.2.2.2.2.2.2.2.2] at h; exact .inl h
    · unfold Fast.recvVote at h; split_ifs at h <;> exact .inl h
    · split at h
      · unfold Fast.recvVote at h; split_ifs at h <;> exact .inl h
      · exact .inl h
    · split at h
      · rw [(Fast.resolveConfirm_fields _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.2] at h
        change x ∈ (Fast.recvVote _ _ _).decEarlyMsgs at h
        unfold Fast.recvVote at h; split_ifs at h <;> exact .inl h
      · exact .inl h
    · exact .inl h
    · split at h <;> exact .inl h
    · rw [(Fast.resolveConfirm_fields _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.2] at h; exact .inl h
    · split at h
      · rw [(Fast.recvEarly_fast _ _ _).2.2.2.2.2.2.2.2.2.2] at h; exact .inl h
      · exact .inl h
    · rw [(Fast.recvVoteEarly_fast _ _).2.2.2.2.2.2.2.2.2.2] at h; exact .inl h
    · rw [(Fast.resolveVoteEarly_fast _ _).2.2.2.2.2.2.2.2.2] at h; exact .inl h
    · rw [(Fast.resolveConfirm_fields _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.2] at h; exact .inl h
    · rw [(Fast.resolveInput_fast _ _).2.2.2.2.2.2.2.2.1, (Fast.recvEarlySelf_fields _ _).2.2.2.2.2.2.2.2.2.1,
        (Fast.recvFlush_fields _ _).2.2.2.2.2.2.2.2.2.2] at h; exact .inl h
    · rw [(Fast.resolveInput_fast _ _).2.2.2.2.2.2.2.2.1] at h; exact .inl h
    · rw [(Fast.resolveVoteEarly_fast _ _).2.2.2.2.2.2.2.2.2] at h
      change x ∈ (s.fast.recvDecEarly src).decEarlyMsgs at h
      rcases (Fast.recvDecEarly_fields src s.fast).2.2.2.2.2.2.2.2.2.2.2 x h with h | rfl
      · exact .inl h
      · exact .inr rfl
    · split_ifs at h
      · rw [(Fast.resolveVoteEarly_fast _ _).2.2.2.2.2.2.2.2.2] at h
        change x ∈ (Fast.recvVote _ _ _).decEarlyMsgs at h
        unfold Fast.recvVote at h; split_ifs at h <;> exact .inl h
      · exact .inl h
    · split_ifs at h
      · rw [(Fast.resolveInput_fast _ _).2.2.2.2.2.2.2.2.1] at h
        change x ∈ (Fast.recvVote _ _ _).decEarlyMsgs at h
        unfold Fast.recvVote at h; split_ifs at h <;> exact .inl h
      · exact .inl h
      · rw [(Fast.resolveVoteEarly_fast _ _).2.2.2.2.2.2.2.2.2] at h
        change x ∈ (Fast.recvVote _ _ _).decEarlyMsgs at h
        unfold Fast.recvVote at h; split_ifs at h <;> exact .inl h
      · exact .inl h
      · exact .inl h
    · split_ifs at h
      · split at h
        · rw [(Fast.resolveConfirm_fields _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.2] at h
          change x ∈ (Fast.recvVote _ _ _).decEarlyMsgs at h
          unfold Fast.recvVote at h; split_ifs at h <;> exact .inl h
        · exact .inl h
      · exact .inl h
      · exact .inl h

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Handling a message does not change the choice, vote, or early vote, and keeps recorded votes/early votes. -/
theorem handleMsg_fast (msg : Message) (s : Node) :
    (s.handleMsg msg).fast.pick = s.fast.pick ∧ (s.handleMsg msg).fast.vote = s.fast.vote ∧
      s.fast.voteMsgs ⊆ (s.handleMsg msg).fast.voteMsgs ∧
      (s.handleMsg msg).fast.early = s.fast.early ∧
      s.fast.earlyMsgs ⊆ (s.handleMsg msg).fast.earlyMsgs ∧
      s.fast.voteEarlyMsgs ⊆ (s.handleMsg msg).fast.voteEarlyMsgs ∧
      s.fast.earlySelfMsgs ⊆ (s.handleMsg msg).fast.earlySelfMsgs ∧
      s.fast.decEarlyMsgs ⊆ (s.handleMsg msg).fast.decEarlyMsgs := by
  have hV : ∀ (src : ℕ) (o : Option ConsensusVal) (F : Fast),
      (F.recvVote src o).pick = F.pick ∧ (F.recvVote src o).vote = F.vote ∧
      (F.recvVote src o).early = F.early ∧ (F.recvVote src o).earlyMsgs = F.earlyMsgs ∧
      (F.recvVote src o).voteEarlyMsgs = F.voteEarlyMsgs ∧
      (F.recvVote src o).earlySelfMsgs = F.earlySelfMsgs ∧
      (F.recvVote src o).decEarlyMsgs = F.decEarlyMsgs := fun src o F => by
    unfold Fast.recvVote
    split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h0 : s.fast.pick = s.fast.pick ∧ s.fast.vote = s.fast.vote ∧
      s.fast.voteMsgs ⊆ s.fast.voteMsgs ∧ s.fast.early = s.fast.early ∧
      s.fast.earlyMsgs ⊆ s.fast.earlyMsgs ∧ s.fast.voteEarlyMsgs ⊆ s.fast.voteEarlyMsgs ∧
      s.fast.earlySelfMsgs ⊆ s.fast.earlySelfMsgs ∧ s.fast.decEarlyMsgs ⊆ s.fast.decEarlyMsgs :=
    ⟨rfl, rfl, List.Subset.refl _, rfl, List.Subset.refl _, List.Subset.refl _,
      List.Subset.refl _, List.Subset.refl _⟩
  unfold Node.handleMsg
  split
  · exact h0
  · simp only [Fast.recv]
    split
    · split
      · next v _ =>
        have hr := Fast.resolveInput_fast msg.1 (s.fast.recvInput msg.1 v)
        have hi : (s.fast.recvInput msg.1 v).pick = s.fast.pick ∧
            (s.fast.recvInput msg.1 v).vote = s.fast.vote ∧
            (s.fast.recvInput msg.1 v).voteMsgs = s.fast.voteMsgs ∧
            (s.fast.recvInput msg.1 v).early = s.fast.early ∧
            (s.fast.recvInput msg.1 v).earlyMsgs = s.fast.earlyMsgs ∧
            (s.fast.recvInput msg.1 v).voteEarlyMsgs = s.fast.voteEarlyMsgs ∧
            (s.fast.recvInput msg.1 v).earlySelfMsgs = s.fast.earlySelfMsgs ∧
            (s.fast.recvInput msg.1 v).decEarlyMsgs = s.fast.decEarlyMsgs := by
          unfold Fast.recvInput; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact ⟨hr.2.2.1.trans hi.1, hr.2.2.2.1.trans hi.2.1,
          hi.2.2.1 ▸ hr.2.1, hr.2.2.2.2.1.trans hi.2.2.2.1,
          hi.2.2.2.2.1 ▸ hr.2.2.2.2.2.1,
          (hr.2.2.2.2.2.2.1.trans hi.2.2.2.2.2.1) ▸ List.Subset.refl _,
          (hr.2.2.2.2.2.2.2.1.trans hi.2.2.2.2.2.2.1) ▸ List.Subset.refl _,
          (hr.2.2.2.2.2.2.2.2.1.trans hi.2.2.2.2.2.2.2) ▸ List.Subset.refl _⟩
      · exact h0
    · have hf := Fast.recvFlush_fields msg.1 s.fast
      exact ⟨hf.2.2.1, hf.2.2.2.1, hf.2.1 ▸ List.Subset.refl _, hf.2.2.2.2.1,
        hf.2.2.2.2.2.1 ▸ List.Subset.refl _, hf.2.2.2.2.2.2.1 ▸ List.Subset.refl _,
        hf.2.2.2.2.2.2.2.2.2.1 ▸ List.Subset.refl _, hf.2.2.2.2.2.2.2.2.2.2 ▸ List.Subset.refl _⟩
    · have hv := hV msg.1 none s.fast
      exact ⟨hv.1, hv.2.1, Fast.recvVote_subset _ _ _, hv.2.2.1,
        hv.2.2.2.1 ▸ List.Subset.refl _, hv.2.2.2.2.1 ▸ List.Subset.refl _,
        hv.2.2.2.2.2.1 ▸ List.Subset.refl _, hv.2.2.2.2.2.2 ▸ List.Subset.refl _⟩
    · split
      · next v _ =>
        have hv := hV msg.1 (some v) s.fast
        exact ⟨hv.1, hv.2.1, Fast.recvVote_subset _ _ _, hv.2.2.1,
          hv.2.2.2.1 ▸ List.Subset.refl _, hv.2.2.2.2.1 ▸ List.Subset.refl _,
          hv.2.2.2.2.2.1 ▸ List.Subset.refl _, hv.2.2.2.2.2.2 ▸ List.Subset.refl _⟩
      · exact h0
    · split
      · next b _ =>
        have hr := Fast.resolveConfirm_fields msg.1 { s.fast.recvVote msg.1 none with grp := s.fast.grp.recvBallot msg.1 b }
        have hv := hV msg.1 none s.fast
        refine ⟨hr.2.2.1.trans hv.1, hr.2.2.2.1.trans hv.2.1, ?_, hr.2.2.2.2.1.trans hv.2.2.1, ?_, ?_, ?_, ?_⟩
        · rw [hr.2.1]; exact Fast.recvVote_subset _ _ _
        · rw [hr.2.2.2.2.2.1, hv.2.2.2.1]
        · rw [hr.2.2.2.2.2.2.1, hv.2.2.2.2.1]
        · rw [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.1]
        · rw [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hv.2.2.2.2.2.2]
      · exact h0
    · exact h0
    · split <;> exact h0
    · have hr := Fast.resolveConfirm_fields msg.1 { s.fast with grp := s.fast.grp.recvConfirm msg.1 }
      refine ⟨hr.2.2.1, hr.2.2.2.1, ?_, hr.2.2.2.2.1, ?_, ?_, ?_, ?_⟩
      · rw [hr.2.1]
      · rw [hr.2.2.2.2.2.1]
      · rw [hr.2.2.2.2.2.2.1]
      · rw [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      · rw [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    · split
      · next v _ =>
        have he := Fast.recvEarly_fast msg.1 v s.fast
        exact ⟨he.2.1, he.2.2.1, he.2.2.2.2.2.1, he.2.2.2.1, he.2.2.2.2.1,
          he.2.2.2.2.2.2.1 ▸ List.Subset.refl _,
          he.2.2.2.2.2.2.2.2.2.1 ▸ List.Subset.refl _,
          he.2.2.2.2.2.2.2.2.2.2 ▸ List.Subset.refl _⟩
      · exact h0
    · have he := Fast.recvVoteEarly_fast msg.1 s.fast
      exact ⟨he.2.1, he.2.2.1, he.2.2.2.2.2.1, he.2.2.2.1,
        he.2.2.2.2.1 ▸ List.Subset.refl _, he.2.2.2.2.2.2.1,
        he.2.2.2.2.2.2.2.2.2.1 ▸ List.Subset.refl _,
        he.2.2.2.2.2.2.2.2.2.2 ▸ List.Subset.refl _⟩
    · have hr := Fast.resolveVoteEarly_fast msg.1 { s.fast with lock := s.fast.lock.recvCandEarly msg.1 }
      refine ⟨hr.2.1, hr.2.2.1, hr.2.2.2.2.2.2.1, hr.2.2.2.1, ?_, ?_, ?_, ?_⟩
      · rw [hr.2.2.2.2.1]
      · rw [hr.2.2.2.2.2.1]
      · rw [hr.2.2.2.2.2.2.2.2.1]
      · rw [hr.2.2.2.2.2.2.2.2.2]
    · have hr := Fast.resolveConfirm_fields msg.1 { s.fast with lock := s.fast.lock.recvCandBallot msg.1 }
      refine ⟨hr.2.2.1, hr.2.2.2.1, ?_, hr.2.2.2.2.1, ?_, ?_, ?_, ?_⟩
      · rw [hr.2.1]
      · rw [hr.2.2.2.2.2.1]
      · rw [hr.2.2.2.2.2.2.1]
      · rw [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      · rw [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    · have hf := Fast.recvFlush_fields msg.1 s.fast
      have he := Fast.recvEarlySelf_fields msg.1 (s.fast.recvFlush msg.1)
      have hr := Fast.resolveInput_fast msg.1 ((s.fast.recvFlush msg.1).recvEarlySelf msg.1)
      refine ⟨hr.2.2.1.trans (he.2.2.1.trans hf.2.2.1),
        hr.2.2.2.1.trans (he.2.2.2.1.trans hf.2.2.2.1),
        (he.2.1.trans hf.2.1) ▸ hr.2.1,
        hr.2.2.2.2.1.trans (he.2.2.2.2.1.trans hf.2.2.2.2.1),
        (he.2.2.2.2.2.1.trans hf.2.2.2.2.2.1) ▸ hr.2.2.2.2.2.1,
        (hr.2.2.2.2.2.2.1.trans (he.2.2.2.2.2.2.1.trans hf.2.2.2.2.2.2.1)) ▸ List.Subset.refl _,
        hr.2.2.2.2.2.2.2.1 ▸ hf.2.2.2.2.2.2.2.2.2.1 ▸ he.2.2.2.2.2.2.2.2.2.2.1,
        (hr.2.2.2.2.2.2.2.2.1.trans (he.2.2.2.2.2.2.2.2.2.1.trans hf.2.2.2.2.2.2.2.2.2.2)) ▸ List.Subset.refl _⟩
    · have hr := Fast.resolveInput_fast msg.1 { s.fast with lock := s.fast.lock.recvCandSelf msg.1 }
      exact ⟨hr.2.2.1, hr.2.2.2.1, hr.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1,
        by rw [hr.2.2.2.2.2.2.1], by rw [hr.2.2.2.2.2.2.2.1],
        by rw [hr.2.2.2.2.2.2.2.2.1]⟩
    · have hd := Fast.recvDecEarly_fields msg.1 s.fast
      have hr := Fast.resolveVoteEarly_fast msg.1 { s.fast.recvDecEarly msg.1 with lock := s.fast.lock.recvCandEarly msg.1 }
      exact ⟨hr.2.1.trans hd.2.2.1, hr.2.2.1.trans hd.2.2.2.1,
        hd.2.1 ▸ hr.2.2.2.2.2.2.1, hr.2.2.2.1.trans hd.2.2.2.2.1,
        by rw [hr.2.2.2.2.1, hd.2.2.2.2.2.1],
        by rw [hr.2.2.2.2.2.1, hd.2.2.2.2.2.2.1],
        by rw [hr.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.1],
        by rw [hr.2.2.2.2.2.2.2.2.2]; exact hd.2.2.2.2.2.2.2.2.2.2.1⟩
    · next b0 _ =>
      split_ifs
      · have hr := Fast.resolveVoteEarly_fast msg.1
          { s.fast.recvVote msg.1 none with grp := s.fast.grp.recvCastEarly msg.1 (maskToList b0.toNat) }
        have hv := hV msg.1 none s.fast
        refine ⟨hr.2.1.trans hv.1, hr.2.2.1.trans hv.2.1,
          List.Subset.trans (Fast.recvVote_subset _ _ _) hr.2.2.2.2.2.2.1,
          hr.2.2.2.1.trans hv.2.2.1, ?_, ?_, ?_, ?_⟩
        · rw [hr.2.2.2.2.1, hv.2.2.2.1]
        · rw [hr.2.2.2.2.2.1, hv.2.2.2.2.1]
        · rw [hr.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.1]
        · rw [hr.2.2.2.2.2.2.2.2.2, hv.2.2.2.2.2.2]
      · exact h0
    · next b0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      split_ifs
      · have hr := Fast.resolveInput_fast msg.1
          { s.fast.recvVote msg.1 none with grp := s.fast.grp.recvCastSelf msg.1 (maskToList (b0.toNat - 26)) }
        have hv := hV msg.1 none s.fast
        refine ⟨hr.2.2.1.trans hv.1, hr.2.2.2.1.trans hv.2.1,
          List.Subset.trans (Fast.recvVote_subset _ _ _) hr.2.1,
          hr.2.2.2.2.1.trans hv.2.2.1, hv.2.2.2.1 ▸ hr.2.2.2.2.2.1, ?_, ?_, ?_⟩
        · rw [hr.2.2.2.2.2.2.1, hv.2.2.2.2.1]
        · rw [hr.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.1]
        · rw [hr.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2]
      · exact h0
      · have hr := Fast.resolveVoteEarly_fast msg.1
          { s.fast.recvVote msg.1 none with grp := s.fast.grp.recvCastEarly msg.1 (maskToList (2 * (b0.toNat - 154) + 1)) }
        have hv := hV msg.1 none s.fast
        refine ⟨hr.2.1.trans hv.1, hr.2.2.1.trans hv.2.1,
          List.Subset.trans (Fast.recvVote_subset _ _ _) hr.2.2.2.2.2.2.1,
          hr.2.2.2.1.trans hv.2.2.1, ?_, ?_, ?_, ?_⟩
        · rw [hr.2.2.2.2.1, hv.2.2.2.1]
        · rw [hr.2.2.2.2.2.1, hv.2.2.2.2.1]
        · rw [hr.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.1]
        · rw [hr.2.2.2.2.2.2.2.2.2, hv.2.2.2.2.2.2]
      · exact h0
      · exact h0
    · split_ifs
      · split
        · have hv := hV msg.1 none s.fast
          refine ⟨(Fast.resolveConfirm_fields _ _).2.2.1.trans hv.1,
            (Fast.resolveConfirm_fields _ _).2.2.2.1.trans hv.2.1, ?_,
            (Fast.resolveConfirm_fields _ _).2.2.2.2.1.trans hv.2.2.1, ?_, ?_, ?_, ?_⟩
          · rw [(Fast.resolveConfirm_fields _ _).2.1]; exact Fast.recvVote_subset _ _ _
          · rw [(Fast.resolveConfirm_fields _ _).2.2.2.2.2.1, hv.2.2.2.1]
          · rw [(Fast.resolveConfirm_fields _ _).2.2.2.2.2.2.1, hv.2.2.2.2.1]
          · rw [(Fast.resolveConfirm_fields _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.1]
          · rw [(Fast.resolveConfirm_fields _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.2, hv.2.2.2.2.2.2]
        · exact h0
      · exact h0
      · exact h0

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.mem_of_isValid {votes : List ConsensusVal} {v : ConsensusVal}
    (h : isValid votes v = true) : v ∈ votes := by
  simp only [isValid, List.any_eq_true, bytesEqual_eq, decide_eq_true_eq] at h
  obtain ⟨w, hw, hwe⟩ := h
  exact encode_inj_iff.1 hwe ▸ hw

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.isValid_of_mem {votes : List ConsensusVal} {v : ConsensusVal}
    (h : v ∈ votes) : isValid votes v = true := by
  simp only [isValid, List.any_eq_true, bytesEqual_eq, decide_eq_true_eq]
  exact ⟨v, h, rfl⟩

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.Fast.validInputs_head?_of_leader {votes : List ConsensusVal} {F : Fast}
    {leader : ℕ} {v : ConsensusVal}
    (hph : participants.head? = some leader)
    (hnodup : ∀ j w1 w2, (j, w1) ∈ F.inMsgs → (j, w2) ∈ F.inMsgs → w1 = w2)
    (hin : (leader, v) ∈ F.inMsgs) (hv : v ∈ votes) :
    (F.validInputs votes).head? = some (leader, v) := by
  cases hp : participants with
  | nil => rw [hp] at hph; cases hph
  | cons p ps =>
    rw [hp] at hph
    have hpl : p = leader := Option.some.inj hph
    subst hpl
    have hfind : ∃ m, F.inMsgs.find? (fun m => decide (m.1 = p)) = some m :=
      Option.ne_none_iff_exists'.1 fun hn => by
        have := List.find?_eq_none.1 hn (p, v) hin
        simp at this
    obtain ⟨m, hm⟩ := hfind
    have hm1 : m.1 = p := by simpa using List.find?_some hm
    have hm2 : m.2 = v := hnodup p m.2 v (hm1 ▸ List.mem_of_find?_eq_some hm) hin
    simp [Fast.validInputs, hp, hm, hm2, isValid_of_mem hv]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.isVoteFor_iff {v : ConsensusVal} {o : Option ConsensusVal} :
    isVoteFor v o = true ↔ o = some v := by
  cases o with
  | none => simp [isVoteFor]
  | some w => simp [isVoteFor, bytesEqual_eq, encode_inj_iff]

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

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.Against.mono {F F' : Fast} {v : ConsensusVal} (h : F.Against v)
    (hs : F.voteMsgs ⊆ F'.voteMsgs) : F'.Against v := by
  obtain ⟨q, hq, hsub⟩ := h
  refine ⟨q, hq, fun n hn => ?_⟩
  obtain ⟨h1, o, h2, h3⟩ := Fast.mem_voters.1 (hsub hn)
  exact Fast.mem_voters.2 ⟨h1, o, hs h2, h3⟩

/-- A weak quorum disagrees with early vote `v` (via an early vote, positive vote, or cast ballot). -/
abbrev _root_.Das.Fast.EarlyAgainst [ConsensusValSerial] (F : Fast) (v : ConsensusVal) : Prop :=
  IsWeakQuorum (F.earlyAgainst v)

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.mem_earlyAgainst {F : Fast} {v : ConsensusVal} {n : ℕ} :
    n ∈ F.earlyAgainst v ↔ n ∈ participants ∧
      ((∃ u, (n, u) ∈ F.earlyMsgs ∧ u ≠ v) ∨
       (∃ u, (n, some u) ∈ F.voteMsgs ∧ u ≠ v) ∨
       (∃ b, (n, b) ∈ F.grp.ballotMsgs ∧ b.2 ≠ v)) := by
  simp only [Fast.earlyAgainst, List.mem_filter, Bool.or_eq_true, List.any_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ((⟨⟨a, u⟩, h1, rfl, h2⟩ | ⟨⟨a, o⟩, h1, rfl, h2⟩) | ⟨⟨a, b⟩, h1, rfl, h2⟩)
    · exact .inl ⟨u, h1, fun he => by subst he; rw [isVoteFor_iff.2 rfl] at h2; cases h2⟩
    · cases o with
      | none => cases h2
      | some u =>
        simp only [Bool.not_eq_true'] at h2
        exact .inr (.inl ⟨u, h1, fun he => by subst he; rw [isVoteFor_iff.2 rfl] at h2; cases h2⟩)
    · exact .inr (.inr ⟨b, h1, fun he => by rw [he, isVoteFor_iff.2 rfl] at h2; cases h2⟩)
  · rintro (⟨u, h1, hne⟩ | ⟨u, h1, hne⟩ | ⟨b, h1, hne⟩)
    · exact .inl (.inl ⟨(n, u), h1, rfl, Bool.eq_false_iff.2 fun h => hne (Option.some.inj (isVoteFor_iff.1 h))⟩)
    · exact .inl (.inr ⟨(n, some u), h1, rfl, by rw [Bool.not_eq_true', Bool.eq_false_iff]; intro h; exact hne (Option.some.inj (isVoteFor_iff.1 h))⟩)
    · exact .inr ⟨(n, b), h1, rfl, Bool.eq_false_iff.2 fun h => hne (Option.some.inj (isVoteFor_iff.1 h))⟩

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.EarlyAgainst.mono {F F' : Fast} {v : ConsensusVal} (h : F.EarlyAgainst v)
    (he : F.earlyMsgs ⊆ F'.earlyMsgs) (hv : F.voteMsgs ⊆ F'.voteMsgs)
    (hb : F.grp.ballotMsgs ⊆ F'.grp.ballotMsgs) : F'.EarlyAgainst v := by
  refine is_weak_quorum_superset h fun n hn => ?_
  obtain ⟨hp, h1 | h1 | h1⟩ := Fast.mem_earlyAgainst.1 hn
  · obtain ⟨u, hu, hne⟩ := h1
    exact Fast.mem_earlyAgainst.2 ⟨hp, .inl ⟨u, he hu, hne⟩⟩
  · obtain ⟨u, hu, hne⟩ := h1
    exact Fast.mem_earlyAgainst.2 ⟨hp, .inr (.inl ⟨u, hv hu, hne⟩)⟩
  · obtain ⟨b, hb', hne⟩ := h1
    exact Fast.mem_earlyAgainst.2 ⟨hp, .inr (.inr ⟨b, hb hb', hne⟩)⟩

variable [ConsensusValSerial] in
/-- The chosen value is the early vote, the ordinary vote, or a valid vote that is the recorded vote
of a participant. -/
theorem _root_.Das.Fast.choice_spec {votes : List ConsensusVal} {F : Fast}
    {o : Option ConsensusVal} {v : ConsensusVal} (h : F.choice votes o = some v) :
    (F.early = some v ∨ o = some v ∨ (v ∈ votes ∧ ((∃ j ∈ participants, (j, v) ∈ F.inMsgs) ∨
      ∃ j ∈ participants, (j, some v) ∈ F.voteMsgs))) ∧
    (∀ w, o = some w → v = w ∨ F.early = some v ∨ F.Against w) ∧
    (∀ u, F.early = some u → v = u ∨ F.EarlyAgainst u) := by
  have hord : ∀ (o' : Option ConsensusVal) (h0 : (match o' with
      | some w => if isWeakQuorumB (F.voters fun o'' => !isVoteFor w o'') then none else some w
      | none => F.votedValues.find? fun w =>
          !isWeakQuorumB (F.voters fun o'' => !isVoteFor w o'') && isValid votes w) = some v),
      (o' = some v ∨ (v ∈ votes ∧ ((∃ j ∈ participants, (j, v) ∈ F.inMsgs) ∨
        ∃ j ∈ participants, (j, some v) ∈ F.voteMsgs))) ∧
      ∀ w, o' = some w → v = w ∨ F.Against w := by
    intro o' h0
    cases o' with
    | some w =>
      dsimp only at h0
      split_ifs at h0
      cases h0
      exact ⟨.inl rfl, fun w' hw' => .inl (Option.some.inj hw')⟩
    | none =>
      refine ⟨.inr ?_, fun w hw => by cases hw⟩
      have h1 := List.find?_some h0
      rw [Bool.and_eq_true] at h1
      refine ⟨mem_of_isValid h1.2, .inr ?_⟩
      obtain ⟨j, hj, hb⟩ := List.mem_filterMap.1 (List.mem_of_find?_eq_some h0)
      obtain ⟨m, hm1, hm2⟩ := Option.bind_eq_some_iff.1 hb
      have h2 := List.find?_some hm1
      simp only [decide_eq_true_eq] at h2
      refine ⟨j, hj, ?_⟩
      rw [← h2, ← hm2]
      exact List.mem_of_find?_eq_some hm1
  unfold Fast.choice at h
  cases he : F.early with
  | none =>
    rw [he] at h
    dsimp only at h
    obtain ⟨h1, h2⟩ := hord o h
    exact ⟨.inr h1, fun w hw => (h2 w hw).imp id .inr, fun u hu => by cases hu⟩
  | some u =>
    rw [he] at h
    dsimp only at h
    split_ifs at h with hne
    · cases h
      exact ⟨.inl rfl, fun w _ => .inr (.inl rfl), fun u' hu' => .inl (Option.some.inj hu')⟩
    · have hea : F.EarlyAgainst u := by
        simpa [Fast.EarlyAgainst, isWeakQuorumB_eq] using hne
      obtain ⟨h1, h2⟩ := hord o h
      exact ⟨.inr h1, fun w hw => (h2 w hw).imp id .inr, fun u' hu' => by
        cases Option.some.inj hu'; exact .inr hea⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.sendInput_fields (o : Option ConsensusVal) [ConsensusValSerial] (F : Fast) :
    (F.sendInput o).1 = { F with inSent := (F.sendInput o).1.inSent } := by
  unfold Fast.sendInput
  split <;> rfl

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.sendEarly_fields (nid : ℕ) (proposal : Option ConsensusVal) (votes : List ConsensusVal) (F : Fast) :
    (F.sendEarly nid proposal votes).1 = { F with
      early := (F.sendEarly nid proposal votes).1.early
      flushSent := (F.sendEarly nid proposal votes).1.flushSent } := by
  unfold Fast.sendEarly
  split_ifs
  · split
    · split <;> rfl
    · rfl
  · rfl

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.sendEarly_early {nid : ℕ} {proposal : Option ConsensusVal} {votes : List ConsensusVal} {F : Fast} {v : ConsensusVal}
    (h : (F.sendEarly nid proposal votes).1.early = some v) :
    F.early = some v ∨ (F.early = none ∧ F.vote = none ∧ F.lock.cand = none ∧
      v ∈ votes ∧ ∃ leader, participants.head? = some leader ∧ (leader, v) ∈ F.inMsgs) := by
  unfold Fast.sendEarly at h
  split_ifs at h with hc
  · cases hph : participants.head? with
    | none => rw [hph] at h; exact .inl h
    | some leader =>
      rw [hph] at h
      dsimp only at h
      cases hf : F.inMsgs.find? (fun m => decide (m.1 = leader) && isValid votes m.2) with
      | none => rw [hf] at h; exact .inl h
      | some p =>
        rw [hf] at h
        dsimp only at h
        cases h
        have hmem := List.mem_of_find?_eq_some hf
        have hpred := List.find?_some hf
        rw [Bool.and_eq_true, decide_eq_true_eq] at hpred
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
        exact .inr ⟨hc.1.1.1, hc.1.1.2, hc.1.2, mem_of_isValid hpred.2, leader, rfl, hpred.1 ▸ hmem⟩
  · exact .inl h

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.sendEarly_mono {nid : ℕ} {proposal : Option ConsensusVal} {votes : List ConsensusVal} {F : Fast} {v : ConsensusVal}
    (h : F.early = some v) : (F.sendEarly nid proposal votes).1.early = some v := by
  unfold Fast.sendEarly
  simp [h]

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.mem_sendEarly {nid : ℕ} {proposal : Option ConsensusVal} {votes : List ConsensusVal} {F : Fast} {p : ByteString}
    (h : p ∈ (F.sendEarly nid proposal votes).2) :
    (∃ v, (F.sendEarly nid proposal votes).1.early = some v ∧ p = encodeEarly v) ∨
      (∃ v, (F.sendEarly nid proposal votes).1.early = some v ∧ (nid, v) ∈ F.inMsgs ∧ p = encodeEarlySelf) := by
  unfold Fast.sendEarly at h ⊢
  split_ifs at h ⊢
  · cases hph : participants.head? with
    | none => rw [hph] at h; simp at h
    | some leader =>
      rw [hph] at h
      dsimp only at h ⊢
      cases hf : F.inMsgs.find? (fun m => decide (m.1 = leader) && isValid votes m.2) with
      | none => rw [hf] at h; simp at h
      | some m =>
        rw [hf] at h
        dsimp only at h ⊢
        have hp := List.mem_singleton.1 h
        split_ifs at hp with hself
        · have hln : leader = nid :=
            of_decide_eq_true (Bool.and_eq_true _ _ ▸ (Bool.and_eq_true _ _ ▸ hself).1).2
          have hmem := List.mem_of_find?_eq_some hf
          have hpred := List.find?_some hf
          have hm1 : m.1 = leader := of_decide_eq_true (Bool.and_eq_true _ _ ▸ hpred).1
          exact .inr ⟨m.2, rfl, (hm1.trans hln) ▸ hmem, hp⟩
        · exact .inl ⟨m.2, rfl, hp⟩
  · simp at h

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.sendFlush_fields (votes : List ConsensusVal) (F : Fast) :
    (F.sendFlush votes).1 = { F with flushSent := (F.sendFlush votes).1.flushSent } := by
  unfold Fast.sendFlush
  split_ifs <;> rfl

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.castVote_fields (nid : ℕ) (votes : List ConsensusVal) (tro : Bool)
    (F : Fast) :
    (F.castVote nid votes tro).1 = { F with
      vote := (F.castVote nid votes tro).1.vote
      grp := { F.grp with ballot := (F.castVote nid votes tro).1.grp.ballot } } := by
  unfold Fast.castVote
  cases F.vote with
  | some _ => rfl
  | none =>
    dsimp only
    by_cases h1 : tro = true
    · rw [if_pos h1]
    · rw [if_neg h1]
      by_cases h2 : (decide ((F.validInputs votes).length = participants.length) ||
          (decide (6 ≤ participants.length) && decide ((F.validInputs votes).length + 1 = participants.length))) = true
      · rw [if_pos h2]
      · rw [if_neg h2]
        by_cases h3 : (F.ready votes &&
            (decide (F.inMsgs.length = participants.length) ||
              (F.flushSent && (F.flushed nid || F.headless)))) = true
        · rw [if_pos h3]
          cases (F.validInputs votes).head? <;> rfl
        · rw [if_neg h3]

variable [ConsensusValSerial] in
/-- A new ballot is cast together with a blank vote, by a node without the TRO output of round `0`. Its
value is a valid vote and the recorded input of a participant. -/
theorem _root_.Das.Fast.castVote_ballot {nid : ℕ} {votes : List ConsensusVal} {tro : Bool} {F : Fast}
    {b : Ballot} (h : (F.castVote nid votes tro).1.grp.ballot = some b) :
    F.grp.ballot = some b ∨ ((F.castVote nid votes tro).1.vote = some none ∧ F.vote = none ∧
      b.1.length ≤ participants.length ∧ b.2 ∈ votes ∧
      ∃ j ∈ participants, (j, b.2) ∈ F.inMsgs) := by
  unfold Fast.castVote at h ⊢
  cases h0 : F.vote with
  | some _ => rw [h0] at h; dsimp only at h; exact .inl h
  | none =>
    rw [h0] at h
    dsimp only at h ⊢
    by_cases h1 : tro = true
    · rw [if_pos h1] at h; exact .inl h
    · rw [if_neg h1] at h ⊢
      by_cases h2 : (decide ((F.validInputs votes).length = participants.length) ||
          (decide (6 ≤ participants.length) && decide ((F.validInputs votes).length + 1 = participants.length))) = true
      · rw [if_pos h2] at h; exact .inl h
      · rw [if_neg h2] at h ⊢
        by_cases h3 : (F.ready votes &&
            (decide (F.inMsgs.length = participants.length) ||
              (F.flushSent && (F.flushed nid || F.headless)))) = true
        · rw [if_pos h3] at h ⊢
          cases hm : (F.validInputs votes).head? with
          | none => rw [hm] at h; exact .inl h
          | some m =>
            rw [hm] at h
            dsimp only at h ⊢
            cases h
            refine .inr ⟨rfl, rfl, ?_, ?_⟩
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
        · rw [if_neg h3] at h; exact .inl h

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.castVote_ballot_mono {nid : ℕ} {votes : List ConsensusVal} {tro : Bool}
    {F : Fast} (hv : ∀ b, F.grp.ballot = some b → F.vote ≠ none) {b : Ballot}
    (h : F.grp.ballot = some b) : (F.castVote nid votes tro).1.grp.ballot = some b := by
  unfold Fast.castVote
  split
  · exact h
  · next h0 => exact absurd h0 (hv b h)

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.castVote_ballot_head {nid : ℕ} {votes : List ConsensusVal} {tro : Bool}
    {F : Fast} {b : Ballot} (h : (F.castVote nid votes tro).1.grp.ballot = some b) :
    F.grp.ballot = some b ∨ (F.validInputs votes).head?.map Prod.snd = some b.2 := by
  unfold Fast.castVote at h
  cases h0 : F.vote with
  | some _ => rw [h0] at h; dsimp only at h; exact .inl h
  | none =>
    rw [h0] at h; dsimp only at h
    by_cases h1 : tro = true
    · rw [if_pos h1] at h; exact .inl h
    · rw [if_neg h1] at h
      by_cases h2 : (decide ((F.validInputs votes).length = participants.length) ||
          (decide (6 ≤ participants.length) && decide ((F.validInputs votes).length + 1 = participants.length))) = true
      · rw [if_pos h2] at h; exact .inl h
      · rw [if_neg h2] at h
        by_cases h3 : (F.ready votes &&
            (decide (F.inMsgs.length = participants.length) ||
              (F.flushSent && (F.flushed nid || F.headless)))) = true
        · rw [if_pos h3] at h
          cases hm : (F.validInputs votes).head? with
          | none => rw [hm] at h; exact .inl h
          | some m => rw [hm] at h; dsimp only at h; cases h; exact .inr (by simp [hm])
        · rw [if_neg h3] at h; exact .inl h

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.castVote_vote_head {nid : ℕ} {votes : List ConsensusVal} {tro : Bool}
    {F : Fast} {v : ConsensusVal} (h : (F.castVote nid votes tro).1.vote = some (some v)) :
    F.vote = some (some v) ∨ (F.validInputs votes).head?.map Prod.snd = some v := by
  unfold Fast.castVote at h
  cases h0 : F.vote with
  | some _ => rw [h0] at h; dsimp only at h; exact .inl (h0.symm.trans h)
  | none =>
    rw [h0] at h; dsimp only at h
    by_cases h1 : tro = true
    · rw [if_pos h1] at h; cases h
    · rw [if_neg h1] at h
      by_cases h2 : (decide ((F.validInputs votes).length = participants.length) ||
          (decide (6 ≤ participants.length) && decide ((F.validInputs votes).length + 1 = participants.length))) = true
      · rw [if_pos h2] at h; exact .inr (Option.some.inj h)
      · rw [if_neg h2] at h
        by_cases h3 : (F.ready votes &&
            (decide (F.inMsgs.length = participants.length) ||
              (F.flushSent && (F.flushed nid || F.headless)))) = true
        · rw [if_pos h3] at h
          cases hm : (F.validInputs votes).head? <;> (rw [hm] at h; cases h)
        · rw [if_neg h3] at h; rw [h0] at h; cases h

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
    F.pick = some v ∨ (F.clear nid = true ∧ ∃ o, F.vote = some o ∧ F.choice votes o = some v) := by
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
  cases h0 : F.vote with
  | some _ => rw [h0] at h; dsimp only at h; exact .inl (h0.symm.trans h)
  | none =>
    rw [h0] at h; dsimp only at h
    by_cases h1 : tro = true
    · rw [if_pos h1] at h; cases h
    · rw [if_neg h1] at h
      by_cases h2 : (decide ((F.validInputs votes).length = participants.length) ||
          (decide (6 ≤ participants.length) && decide ((F.validInputs votes).length + 1 = participants.length))) = true
      · rw [if_pos h2] at h
        refine .inr ⟨rfl, by simpa using h1, ?_⟩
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
      · rw [if_neg h2] at h
        by_cases h3 : (F.ready votes &&
            (decide (F.inMsgs.length = participants.length) ||
              (F.flushSent && (F.flushed nid || F.headless)))) = true
        · rw [if_pos h3] at h
          cases hm : (F.validInputs votes).head? <;> (rw [hm] at h; cases h)
        · rw [if_neg h3] at h; rw [h0] at h; cases h

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.castVote_mono {nid : ℕ} {votes : List ConsensusVal} {tro : Bool} {F : Fast}
    {o : Option ConsensusVal} (h : F.vote = some o) :
    (F.castVote nid votes tro).1.vote = some o := by
  unfold Fast.castVote
  rw [h]
  exact h

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
private theorem foldl_mask_le (f : ℕ → Bool) (a : ℕ) (l : List ℕ) :
    l.foldl (fun x j => if f j then x + 2 ^ j else x) a ≤ a + (l.map (2 ^ ·)).sum := by
  induction l generalizing a with
  | nil => simp
  | cons j l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have h := ih (if f j then a + 2 ^ j else a)
    cases hfj : f j
    · simp only [hfj, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact Nat.le_trans h (Nat.add_le_add_left (Nat.le_add_left _ _) _)
    · simp only [hfj, ↓reduceIte] at h ⊢
      simpa [Nat.add_assoc] using h

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.listToMask_lt (l : List ℕ) : listToMask l < 128 := by
  have h1 := foldl_mask_le (fun j => inNats j l) 0 (List.range 7)
  have h2 : ((List.range 7).map (2 ^ ·)).sum = 127 := by decide
  unfold listToMask
  omega

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.listToMask_toUInt8_toNat (l : List ℕ) :
    (listToMask l).toUInt8.toNat = listToMask l := by
  have hlt := listToMask_lt l
  simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt (by omega : listToMask l < 256)]

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.mem_castVote {nid : ℕ} {votes : List ConsensusVal} {tro : Bool} {F : Fast}
    {p : ByteString} (h : p ∈ (F.castVote nid votes tro).2) :
    (∃ o, (F.castVote nid votes tro).1.vote = some o ∧ p = encodeVote o) ∨
      (∃ v, F.early = some v ∧ (F.castVote nid votes tro).1.vote = some (some v) ∧
        p = encodeVoteEarly) ∨
      (∃ b, (F.castVote nid votes tro).1.grp.ballot = some b ∧
        (F.castVote nid votes tro).1.vote = some none ∧ p = encodeCast b) ∨
      (∃ (b : Ballot) (m : UInt8), (F.castVote nid votes tro).1.grp.ballot = some b ∧
        (F.castVote nid votes tro).1.vote = some none ∧
        F.early = some b.2 ∧ m.toNat < 128 ∧ b.1 = maskToList m.toNat ∧ p = encodeCastEarly m) ∨
      (∃ (b : Ballot) (m : UInt8), (F.castVote nid votes tro).1.grp.ballot = some b ∧
        (F.castVote nid votes tro).1.vote = some none ∧
        (nid, b.2) ∈ F.inMsgs ∧ m.toNat < 128 ∧ b.1 = maskToList m.toNat ∧ p = encodeCastSelf m) := by
  unfold Fast.castVote at h ⊢
  cases hfv : F.vote with
  | some _ => rw [hfv] at h; simp at h
  | none =>
    rw [hfv] at h
    dsimp only at h ⊢
    by_cases h1 : tro = true
    · rw [if_pos h1] at h ⊢
      exact .inl ⟨_, rfl, List.mem_singleton.1 h⟩
    · rw [if_neg h1] at h ⊢
      by_cases h2 : (decide ((F.validInputs votes).length = participants.length) ||
          (decide (6 ≤ participants.length) && decide ((F.validInputs votes).length + 1 = participants.length))) = true
      · rw [if_pos h2] at h ⊢
        have hp := List.mem_singleton.1 h
        cases he : F.early with
        | none =>
          rw [he] at hp
          exact .inl ⟨_, rfl, hp⟩
        | some e =>
          cases ho : (F.validInputs votes).head?.map Prod.snd with
          | none =>
            rw [he, ho] at hp
            exact .inl ⟨_, rfl, hp⟩
          | some v =>
            rw [he, ho] at hp
            dsimp only at hp
            split_ifs at hp with hbe
            · have heq : e = v := encode_inj_iff.1 (by simpa [bytesEqual_eq] using hbe)
              exact .inr (.inl ⟨v, by rw [heq], by simp [ho], hp⟩)
            · exact .inl ⟨some v, by simp [ho], hp⟩
      · rw [if_neg h2] at h ⊢
        by_cases h3 : (F.ready votes &&
            (decide (F.inMsgs.length = participants.length) ||
              (F.flushSent && (F.flushed nid || F.headless)))) = true
        · rw [if_pos h3] at h ⊢
          cases hm : (F.validInputs votes).head? with
          | some m =>
            rw [hm] at h
            dsimp only at h ⊢
            have hp := List.mem_singleton.1 h
            set S := (F.validInputs votes).map Prod.fst
            set mask := listToMask S
            by_cases hsm : decide (S = maskToList mask) = true
            · rw [if_pos hsm] at hp
              have hlt : mask.toUInt8.toNat < 128 := by rw [listToMask_toUInt8_toNat]; exact listToMask_lt S
              have hml : S = maskToList mask.toUInt8.toNat := by
                rw [listToMask_toUInt8_toNat]; exact of_decide_eq_true hsm
              by_cases hear : F.early.any (fun e => bytesEqual (ConsensusValSerial.encode e) (ConsensusValSerial.encode m.2)) = true
              · rw [if_pos hear] at hp
                cases he : F.early with
                | none => simp [he] at hear
                | some e =>
                  rw [he] at hear
                  have heq : e = m.2 := encode_inj_iff.1 (by simpa [bytesEqual_eq] using hear)
                  exact .inr (.inr (.inr (.inl ⟨(S, m.2), mask.toUInt8, rfl, rfl, congrArg some heq, hlt, hml, hp⟩)))
              · rw [if_neg hear] at hp
                by_cases hself : (F.inSent && decide (m.1 = nid)) = true
                · rw [if_pos hself] at hp
                  have hmn : m.1 = nid := of_decide_eq_true (Bool.and_eq_true _ _ ▸ hself).2
                  obtain ⟨j', -, hb⟩ := List.mem_filterMap.1 (List.mem_of_head? hm)
                  obtain ⟨m', hm1, hm2⟩ := Option.bind_eq_some_iff.1 hb
                  have h4 : m'.1 = j' := by simpa using List.find?_some hm1
                  split_ifs at hm2
                  cases hm2
                  dsimp only at hmn
                  subst hmn
                  have hin : (m'.1, m'.2) ∈ F.inMsgs := List.mem_of_find?_eq_some hm1
                  rw [h4] at hin
                  exact .inr (.inr (.inr (.inr ⟨(S, m'.2), mask.toUInt8, rfl, rfl, hin, hlt, hml, hp⟩)))
                · rw [if_neg hself] at hp
                  exact .inr (.inr (.inl ⟨(S, m.2), rfl, rfl, hp⟩))
            · rw [if_neg hsm] at hp
              exact .inr (.inr (.inl ⟨(S, m.2), rfl, rfl, hp⟩))
          | none =>
            rw [hm] at h
            exact .inl ⟨_, rfl, List.mem_singleton.1 h⟩
        · rw [if_neg h3] at h; simp at h

variable [ConsensusValSerial] in
/-- A new ballot is sent (full or compact `CastEarly`/`CastSelf`). -/
theorem _root_.Das.Fast.castVote_new {nid : ℕ} {votes : List ConsensusVal} {tro : Bool} {F : Fast}
    {b : Ballot} (h : (F.castVote nid votes tro).1.grp.ballot = some b) :
    F.grp.ballot = some b ∨
      encodeCast b ∈ (F.castVote nid votes tro).2 ∨
      (∃ m : UInt8, m.toNat < 128 ∧ b.1 = maskToList m.toNat ∧
        F.early = some b.2 ∧ encodeCastEarly m ∈ (F.castVote nid votes tro).2) ∨
      (∃ m : UInt8, m.toNat < 128 ∧ b.1 = maskToList m.toNat ∧
        F.inSent = true ∧ encodeCastSelf m ∈ (F.castVote nid votes tro).2) := by
  unfold Fast.castVote at h ⊢
  cases hfv : F.vote with
  | some _ => rw [hfv] at h; exact .inl h
  | none =>
    rw [hfv] at h; dsimp only at h ⊢
    by_cases h1 : tro = true
    · rw [if_pos h1] at h; exact .inl h
    · rw [if_neg h1] at h ⊢
      by_cases h2 : (decide ((F.validInputs votes).length = participants.length) ||
          (decide (6 ≤ participants.length) && decide ((F.validInputs votes).length + 1 = participants.length))) = true
      · rw [if_pos h2] at h; exact .inl h
      · rw [if_neg h2] at h ⊢
        by_cases h3 : (F.ready votes &&
            (decide (F.inMsgs.length = participants.length) ||
              (F.flushSent && (F.flushed nid || F.headless)))) = true
        · rw [if_pos h3] at h ⊢
          cases hm : (F.validInputs votes).head? with
          | none => rw [hm] at h; exact .inl h
          | some m =>
            rw [hm] at h
            dsimp only at h ⊢
            cases h
            set S := (F.validInputs votes).map Prod.fst
            set mask := listToMask S
            by_cases hsm : decide (S = maskToList mask) = true
            · rw [if_pos hsm]
              have hlt : mask.toUInt8.toNat < 128 := by rw [listToMask_toUInt8_toNat]; exact listToMask_lt S
              have hml : S = maskToList mask.toUInt8.toNat := by
                rw [listToMask_toUInt8_toNat]; exact of_decide_eq_true hsm
              by_cases hear : F.early.any (fun e => bytesEqual (ConsensusValSerial.encode e) (ConsensusValSerial.encode m.2)) = true
              · rw [if_pos hear]
                cases he : F.early with
                | none => simp [he] at hear
                | some e =>
                  rw [he] at hear
                  have heq : e = m.2 := encode_inj_iff.1 (by simpa [bytesEqual_eq] using hear)
                  exact .inr (.inr (.inl ⟨mask.toUInt8, hlt, hml, congrArg some heq, List.mem_singleton_self _⟩))
              · rw [if_neg hear]
                by_cases hself : (F.inSent && decide (m.1 = nid)) = true
                · rw [if_pos hself]
                  have hin : F.inSent = true := (Bool.and_eq_true _ _ ▸ hself).1
                  exact .inr (.inr (.inr ⟨mask.toUInt8, hlt, hml, hin, List.mem_singleton_self _⟩))
                · rw [if_neg hself]
                  exact .inr (.inl (List.mem_singleton_self _))
            · rw [if_neg hsm]
              exact .inr (.inl (List.mem_singleton_self _))
        · rw [if_neg h3] at h; exact .inl h

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Resolving a pending `MarkSelf` only adds to `markMsgs`. -/
theorem _root_.Das.Lock.resolveMark_fields (src : ℕ) (L : Lock) :
    (L.resolveMark src).cand = L.cand ∧ (L.resolveMark src).mark = L.mark ∧
      (L.resolveMark src).value = L.value ∧ (L.resolveMark src).candMsgs = L.candMsgs ∧
      (L.resolveMark src).markSelfMsgs = L.markSelfMsgs ∧
      L.markMsgs ⊆ (L.resolveMark src).markMsgs ∧
      ∀ e ∈ (L.resolveMark src).markMsgs, e ∈ L.markMsgs ∨
        (e.1 = src ∧ src ∈ L.markSelfMsgs ∧ ∃ v, (src, v) ∈ L.candMsgs ∧ e.2 = some v) := by
  unfold Lock.resolveMark
  split_ifs with hs
  · cases hf : L.candMsgs.find? (fun m => decide (m.1 = src)) with
    | none => exact ⟨rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h⟩
    | some p =>
      have hmem := List.mem_of_find?_eq_some hf
      have hsrc : p.1 = src := by simpa using List.find?_some hf
      have hpair : (src, p.2) ∈ L.candMsgs := hsrc ▸ hmem
      unfold Lock.recvMark
      split_ifs
      · exact ⟨rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h⟩
      · refine ⟨rfl, rfl, rfl, rfl, rfl, List.subset_append_left _ _, fun e he => ?_⟩
        rcases List.mem_append.1 he with h | h
        · exact .inl h
        · rw [List.mem_singleton.1 h]
          exact .inr ⟨rfl, (inNats_iff _ _).1 hs, p.2, hpair, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
@[simp] theorem _root_.Das.Lock.resolveMark_compact (src : ℕ) (L : Lock) :
    (L.resolveMark src).candEarlyMsgs = L.candEarlyMsgs ∧
      (L.resolveMark src).candBallotMsgs = L.candBallotMsgs ∧
      (L.resolveMark src).candSelfMsgs = L.candSelfMsgs := by
  unfold Lock.resolveMark
  split_ifs
  · split
    · unfold Lock.recvMark; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
@[simp] theorem _root_.Das.Lock.recvCand_compact (src : ℕ) (v : ConsensusVal) (L : Lock) :
    (L.recvCand src v).candEarlyMsgs = L.candEarlyMsgs ∧
      (L.recvCand src v).candBallotMsgs = L.candBallotMsgs ∧
      (L.recvCand src v).candSelfMsgs = L.candSelfMsgs := by
  unfold Lock.recvCand; dsimp only; split_ifs <;> exact Lock.resolveMark_compact _ _

omit [ConsensusParticipant] [ConsensusCommittee] in
@[simp] theorem _root_.Das.Lock.recvMarkSelf_compact (src : ℕ) (L : Lock) :
    (L.recvMarkSelf src).candEarlyMsgs = L.candEarlyMsgs ∧
      (L.recvMarkSelf src).candBallotMsgs = L.candBallotMsgs ∧
      (L.recvMarkSelf src).candSelfMsgs = L.candSelfMsgs := by
  unfold Lock.recvMarkSelf; dsimp only; split_ifs <;> exact Lock.resolveMark_compact _ _

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
@[simp] theorem _root_.Das.Lock.recv_compact (src : ℕ) (p : ByteString) (L : Lock) :
    (L.recv src p).candEarlyMsgs = L.candEarlyMsgs ∧
      (L.recv src p).candBallotMsgs = L.candBallotMsgs ∧
      (L.recv src p).candSelfMsgs = L.candSelfMsgs := by
  unfold Lock.recv
  split
  · split
    · exact Lock.recvCand_compact _ _ _
    · exact ⟨rfl, rfl, rfl⟩
  · unfold Lock.recvMark; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  · split
    · unfold Lock.recvMark; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  · exact Lock.recvMarkSelf_compact _ _
  · exact ⟨rfl, rfl, rfl⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Lock.recvCandEarly_fields (src : ℕ) (L : Lock) :
    (L.recvCandEarly src).cand = L.cand ∧ (L.recvCandEarly src).mark = L.mark ∧
      (L.recvCandEarly src).value = L.value ∧ (L.recvCandEarly src).candMsgs = L.candMsgs ∧
      (L.recvCandEarly src).markMsgs = L.markMsgs ∧
      (L.recvCandEarly src).markSelfMsgs = L.markSelfMsgs ∧
      (L.recvCandEarly src).candBallotMsgs = L.candBallotMsgs ∧
      (L.recvCandEarly src).candSelfMsgs = L.candSelfMsgs ∧
      L.candEarlyMsgs ⊆ (L.recvCandEarly src).candEarlyMsgs ∧
      ∀ x ∈ (L.recvCandEarly src).candEarlyMsgs, x ∈ L.candEarlyMsgs ∨ x = src := by
  unfold Lock.recvCandEarly
  split_ifs
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.subset_cons_self _ _, fun _ h => (List.mem_cons.1 h).symm⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Lock.recvCandBallot_fields (src : ℕ) (L : Lock) :
    (L.recvCandBallot src).cand = L.cand ∧ (L.recvCandBallot src).mark = L.mark ∧
      (L.recvCandBallot src).value = L.value ∧ (L.recvCandBallot src).candMsgs = L.candMsgs ∧
      (L.recvCandBallot src).markMsgs = L.markMsgs ∧
      (L.recvCandBallot src).markSelfMsgs = L.markSelfMsgs ∧
      (L.recvCandBallot src).candEarlyMsgs = L.candEarlyMsgs ∧
      (L.recvCandBallot src).candSelfMsgs = L.candSelfMsgs ∧
      L.candBallotMsgs ⊆ (L.recvCandBallot src).candBallotMsgs ∧
      ∀ x ∈ (L.recvCandBallot src).candBallotMsgs, x ∈ L.candBallotMsgs ∨ x = src := by
  unfold Lock.recvCandBallot
  split_ifs
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.subset_cons_self _ _, fun _ h => (List.mem_cons.1 h).symm⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Lock.recvCandSelf_fields (src : ℕ) (L : Lock) :
    (L.recvCandSelf src).cand = L.cand ∧ (L.recvCandSelf src).mark = L.mark ∧
      (L.recvCandSelf src).value = L.value ∧ (L.recvCandSelf src).candMsgs = L.candMsgs ∧
      (L.recvCandSelf src).markMsgs = L.markMsgs ∧
      (L.recvCandSelf src).markSelfMsgs = L.markSelfMsgs ∧
      (L.recvCandSelf src).candEarlyMsgs = L.candEarlyMsgs ∧
      (L.recvCandSelf src).candBallotMsgs = L.candBallotMsgs ∧
      L.candSelfMsgs ⊆ (L.recvCandSelf src).candSelfMsgs ∧
      ∀ x ∈ (L.recvCandSelf src).candSelfMsgs, x ∈ L.candSelfMsgs ∨ x = src := by
  unfold Lock.recvCandSelf
  split_ifs
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.subset_cons_self _ _, fun _ h => (List.mem_cons.1 h).symm⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.Lock.recvCand_fields (src : ℕ) (v : ConsensusVal) (L : Lock) :
    (L.recvCand src v).cand = L.cand ∧ (L.recvCand src v).mark = L.mark ∧
      (L.recvCand src v).value = L.value ∧
      L.candMsgs ⊆ (L.recvCand src v).candMsgs ∧
      L.markMsgs ⊆ (L.recvCand src v).markMsgs ∧
      (L.recvCand src v).markSelfMsgs = L.markSelfMsgs ∧
      (∀ e ∈ (L.recvCand src v).candMsgs, e ∈ L.candMsgs ∨ e = (src, v)) ∧
      (∀ e ∈ (L.recvCand src v).markMsgs, e ∈ L.markMsgs ∨
        (e.1 = src ∧ src ∈ L.markSelfMsgs ∧ ∃ w, (src, w) ∈ (L.recvCand src v).candMsgs ∧ e.2 = some w)) := by
  unfold Lock.recvCand
  dsimp only
  split_ifs
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := Lock.resolveMark_fields src L
    refine ⟨h1, h2, h3, h4 ▸ List.Subset.refl _, h6, h5, fun _ h => .inl (h4 ▸ h), ?_⟩
    intro e he
    rcases h7 e he with h | ⟨h8, h9, w, hw, h10⟩
    · exact .inl h
    · exact .inr ⟨h8, h9, w, h4.symm ▸ hw, h10⟩
  · set L' : Lock := { L with candMsgs := L.candMsgs ++ [(src, v)] }
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := Lock.resolveMark_fields src L'
    refine ⟨h1, h2, h3, h4 ▸ List.subset_append_left _ _, h6, h5, ?_, ?_⟩
    · intro e he
      rw [h4] at he
      exact (List.mem_append.1 he).imp id List.mem_singleton.1
    · intro e he
      rcases h7 e he with h | ⟨h8, h9, w, hw, h10⟩
      · exact .inl h
      · exact .inr ⟨h8, h9, w, h4.symm ▸ hw, h10⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.Lock.recvMarkSelf_fields (src : ℕ) (L : Lock) :
    (L.recvMarkSelf src).cand = L.cand ∧ (L.recvMarkSelf src).mark = L.mark ∧
      (L.recvMarkSelf src).value = L.value ∧ (L.recvMarkSelf src).candMsgs = L.candMsgs ∧
      L.markMsgs ⊆ (L.recvMarkSelf src).markMsgs ∧
      L.markSelfMsgs ⊆ (L.recvMarkSelf src).markSelfMsgs ∧
      (∀ x ∈ (L.recvMarkSelf src).markSelfMsgs, x ∈ L.markSelfMsgs ∨ x = src) ∧
      (∀ e ∈ (L.recvMarkSelf src).markMsgs, e ∈ L.markMsgs ∨
        (e.1 = src ∧ src ∈ (L.recvMarkSelf src).markSelfMsgs ∧ ∃ w, (src, w) ∈ L.candMsgs ∧ e.2 = some w)) := by
  unfold Lock.recvMarkSelf
  dsimp only
  split_ifs
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := Lock.resolveMark_fields src L
    refine ⟨h1, h2, h3, h4, h6, h5 ▸ List.Subset.refl _, fun _ h => .inl (h5 ▸ h), ?_⟩
    intro e he
    rcases h7 e he with h | ⟨h8, h9, w, hw, h10⟩
    · exact .inl h
    · exact .inr ⟨h8, h5.symm ▸ h9, w, hw, h10⟩
  · set L' : Lock := { L with markSelfMsgs := src :: L.markSelfMsgs }
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := Lock.resolveMark_fields src L'
    refine ⟨h1, h2, h3, h4, h6, h5 ▸ List.subset_cons_self _ _, ?_, ?_⟩
    · intro x hx
      rw [h5] at hx
      exact (List.mem_cons.1 hx).symm
    · intro e he
      rcases h7 e he with h | ⟨h8, h9, w, hw, h10⟩
      · exact .inl h
      · exact .inr ⟨h8, h5.symm ▸ h9, w, hw, h10⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- A message only adds to the recorded candidates, marks and mark-self flags. -/
theorem _root_.Das.Lock.recv_fields (src : ℕ) (p : ByteString) (L : Lock) :
    (L.recv src p).cand = L.cand ∧ (L.recv src p).mark = L.mark ∧
      (L.recv src p).value = L.value ∧ L.candMsgs ⊆ (L.recv src p).candMsgs ∧
      L.markMsgs ⊆ (L.recv src p).markMsgs ∧ L.markSelfMsgs ⊆ (L.recv src p).markSelfMsgs := by
  have hM : ∀ o, (L.recvMark src o).cand = L.cand ∧ (L.recvMark src o).mark = L.mark ∧
      (L.recvMark src o).value = L.value ∧ L.candMsgs ⊆ (L.recvMark src o).candMsgs ∧
      L.markMsgs ⊆ (L.recvMark src o).markMsgs ∧ L.markSelfMsgs ⊆ (L.recvMark src o).markSelfMsgs := fun o => by
    unfold Lock.recvMark
    split_ifs
    · exact ⟨rfl, rfl, rfl, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
    · exact ⟨rfl, rfl, rfl, List.Subset.refl _, List.subset_append_left _ _, List.Subset.refl _⟩
  have h0 : L.cand = L.cand ∧ L.mark = L.mark ∧ L.value = L.value ∧ L.candMsgs ⊆ L.candMsgs ∧
      L.markMsgs ⊆ L.markMsgs ∧ L.markSelfMsgs ⊆ L.markSelfMsgs :=
    ⟨rfl, rfl, rfl, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
  unfold Lock.recv
  split
  · split
    · next v _ =>
      obtain ⟨h1, h2, h3, h4, h5, h6, -, -⟩ := Lock.recvCand_fields src v L
      exact ⟨h1, h2, h3, h4, h5, h6 ▸ List.Subset.refl _⟩
    · exact h0
  · exact hM _
  · split
    · exact hM _
    · exact h0
  · obtain ⟨h1, h2, h3, h4, h5, h6, -, -⟩ := Lock.recvMarkSelf_fields src L
    exact ⟨h1, h2, h3, h4 ▸ List.Subset.refl _, h5, h6⟩
  · exact h0

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.Lock.recv_candMsgs {src : ℕ} {p : ByteString} {L : Lock} {e : ℕ × ConsensusVal}
    (h : e ∈ (L.recv src p).candMsgs) :
    e ∈ L.candMsgs ∨ ∃ q, src = e.1 ∧ p = 5 :: q ∧ ConsensusValSerial.decode q = some e.2 := by
  have hM : ∀ o, (L.recvMark src o).candMsgs = L.candMsgs := fun o => by
    unfold Lock.recvMark
    split_ifs <;> rfl
  unfold Lock.recv at h
  split at h
  · split at h
    · next v hv =>
      rcases (Lock.recvCand_fields src v L).2.2.2.2.2.2.1 e h with h | rfl
      · exact .inl h
      · exact .inr ⟨_, rfl, rfl, hv⟩
    · exact .inl h
  · rw [hM] at h
    exact .inl h
  · split at h
    · rw [hM] at h
      exact .inl h
    · exact .inl h
  · rw [(Lock.recvMarkSelf_fields src L).2.2.2.1] at h
    exact .inl h
  · exact .inl h

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.Lock.recv_markSelfMsgs {src : ℕ} {p : ByteString} {L : Lock} {x : ℕ}
    (h : x ∈ (L.recv src p).markSelfMsgs) :
    x ∈ L.markSelfMsgs ∨ (src = x ∧ p = [12]) := by
  have hM : ∀ o, (L.recvMark src o).markSelfMsgs = L.markSelfMsgs := fun o => by
    unfold Lock.recvMark
    split_ifs <;> rfl
  unfold Lock.recv at h
  split at h
  · split at h
    · rw [(Lock.recvCand_fields src _ L).2.2.2.2.2.1] at h
      exact .inl h
    · exact .inl h
  · rw [hM] at h
    exact .inl h
  · split at h
    · rw [hM] at h
      exact .inl h
    · exact .inl h
  · rcases (Lock.recvMarkSelf_fields src L).2.2.2.2.2.2.1 x h with h | rfl
    · exact .inl h
    · exact .inr ⟨rfl, rfl⟩
  · exact .inl h

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.Lock.recv_markMsgs {src : ℕ} {p : ByteString} {L : Lock}
    {e : ℕ × Option ConsensusVal} (h : e ∈ (L.recv src p).markMsgs) :
    e ∈ L.markMsgs ∨ (src = e.1 ∧ p = [6] ∧ e.2 = none) ∨
      (∃ q v, src = e.1 ∧ p = 7 :: q ∧ ConsensusValSerial.decode q = some v ∧ e.2 = some v) ∨
      (e.1 = src ∧ src ∈ (L.recv src p).markSelfMsgs ∧
        ∃ w, (src, w) ∈ (L.recv src p).candMsgs ∧ e.2 = some w) := by
  have hM : ∀ o, e ∈ (L.recvMark src o).markMsgs → e ∈ L.markMsgs ∨ e = (src, o) := fun o h => by
    unfold Lock.recvMark at h
    split_ifs at h
    · exact .inl h
    · exact (List.mem_append.1 h).imp id List.mem_singleton.1
  revert h
  unfold Lock.recv
  split
  · split
    · next v hv =>
      intro h
      rcases (Lock.recvCand_fields src v L).2.2.2.2.2.2.2 e h with h | ⟨h1, h2, w, hw, h3⟩
      · exact .inl h
      · exact .inr (.inr (.inr ⟨h1, (Lock.recvCand_fields src v L).2.2.2.2.2.1.symm ▸ h2, w, hw, h3⟩))
    · intro h; exact .inl h
  · intro h
    rcases hM _ h with h | rfl
    · exact .inl h
    · exact .inr (.inl ⟨rfl, rfl, rfl⟩)
  · split
    · next v hv =>
      intro h
      rcases hM _ h with h | rfl
      · exact .inl h
      · exact .inr (.inr (.inl ⟨_, v, rfl, rfl, hv, rfl⟩))
    · intro h; exact .inl h
  · intro h
    rcases (Lock.recvMarkSelf_fields src L).2.2.2.2.2.2.2 e h with h | ⟨h1, h2, w, hw, h3⟩
    · exact .inl h
    · exact .inr (.inr (.inr ⟨h1, h2, w, (Lock.recvMarkSelf_fields src L).2.2.2.1.symm ▸ hw, h3⟩))
  · intro h; exact .inl h

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.Fast.resolveConfirm_lock (src : ℕ) (F : Fast) :
    (F.resolveConfirm src).lock.cand = F.lock.cand ∧
    (F.resolveConfirm src).lock.mark = F.lock.mark ∧
    (F.resolveConfirm src).lock.value = F.lock.value ∧
    (F.resolveConfirm src).lock.markSelfMsgs = F.lock.markSelfMsgs ∧
    (F.resolveConfirm src).lock.candEarlyMsgs = F.lock.candEarlyMsgs ∧
    (F.resolveConfirm src).lock.candBallotMsgs = F.lock.candBallotMsgs ∧
    (F.resolveConfirm src).lock.candSelfMsgs = F.lock.candSelfMsgs ∧
    F.lock.candMsgs ⊆ (F.resolveConfirm src).lock.candMsgs ∧
    F.lock.markMsgs ⊆ (F.resolveConfirm src).lock.markMsgs ∧
    (∀ e ∈ (F.resolveConfirm src).lock.candMsgs, e ∈ F.lock.candMsgs ∨
      (e.1 = src ∧ (src ∈ (F.resolveConfirm src).grp.confirmMsgs ∨
          src ∈ (F.resolveConfirm src).lock.candBallotMsgs) ∧
        ∃ b, (src, b) ∈ (F.resolveConfirm src).grp.ballotMsgs ∧ b.2 = e.2)) ∧
    (∀ e ∈ (F.resolveConfirm src).lock.markMsgs, e ∈ F.lock.markMsgs ∨
      (e.1 = src ∧ src ∈ (F.resolveConfirm src).lock.markSelfMsgs ∧
        ∃ w, (src, w) ∈ (F.resolveConfirm src).lock.candMsgs ∧ e.2 = some w)) := by
  unfold Fast.resolveConfirm
  cases hm : F.grp.ballotMsgs.find? (fun m => decide (m.1 = src)) with
  | none =>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, List.Subset.refl _,
      fun _ h => .inl h, fun _ h => .inl h⟩
  | some p =>
    dsimp only
    have hmem := List.mem_of_find?_eq_some hm
    have hsrc : p.1 = src := by simpa using List.find?_some hm
    have hbal : (src, p.2) ∈ F.grp.ballotMsgs := hsrc ▸ hmem
    have hgb : (if inNats src F.grp.confirmMsgs then F.grp.recvState src (some p.2) else F.grp).ballotMsgs =
        F.grp.ballotMsgs := by
      split_ifs
      · unfold Group.recvState; split_ifs <;> rfl
      · rfl
    have hgc : (if inNats src F.grp.confirmMsgs then F.grp.recvState src (some p.2) else F.grp).confirmMsgs =
        F.grp.confirmMsgs := by
      split_ifs
      · unfold Group.recvState; split_ifs <;> rfl
      · rfl
    by_cases hc : (inNats src F.grp.confirmMsgs || inNats src F.lock.candBallotMsgs) = true
    · simp only [hc, ↓reduceIte]
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := Lock.recvCand_fields src p.2.2 F.lock
      have hcmp := Lock.recvCand_compact src p.2.2 F.lock
      refine ⟨h1, h2, h3, h6, hcmp.1, hcmp.2.1, hcmp.2.2, h4, h5, ?_, ?_⟩
      · intro e he
        rcases h7 e he with h | rfl
        · exact .inl h
        · refine .inr ⟨rfl, ?_, p.2, hgb.symm ▸ hbal, rfl⟩
          rw [Bool.or_eq_true, inNats_iff, inNats_iff] at hc
          exact hc.imp (fun h => hgc.symm ▸ h) (fun h => hcmp.2.1.symm ▸ h)
      · intro e he
        rcases h8 e he with h | ⟨e1, hms, w, hw, he2⟩
        · exact .inl h
        · exact .inr ⟨e1, h6.symm ▸ hms, w, hw, he2⟩
    · simp only [hc, ↓reduceIte]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, List.Subset.refl _,
        fun _ h => .inl h, fun _ h => .inl h⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.Fast.resolveVoteEarly_lock (src : ℕ) (F : Fast) :
    (F.resolveVoteEarly src).lock.cand = F.lock.cand ∧
    (F.resolveVoteEarly src).lock.mark = F.lock.mark ∧
    (F.resolveVoteEarly src).lock.value = F.lock.value ∧
    (F.resolveVoteEarly src).lock.markSelfMsgs = F.lock.markSelfMsgs ∧
    (F.resolveVoteEarly src).lock.candEarlyMsgs = F.lock.candEarlyMsgs ∧
    (F.resolveVoteEarly src).lock.candBallotMsgs = F.lock.candBallotMsgs ∧
    (F.resolveVoteEarly src).lock.candSelfMsgs = F.lock.candSelfMsgs ∧
    F.lock.candMsgs ⊆ (F.resolveVoteEarly src).lock.candMsgs ∧
    F.lock.markMsgs ⊆ (F.resolveVoteEarly src).lock.markMsgs ∧
    (∀ e ∈ (F.resolveVoteEarly src).lock.candMsgs, e ∈ F.lock.candMsgs ∨
      (e.1 = src ∧ src ∈ (F.resolveVoteEarly src).lock.candEarlyMsgs ∧
        (src, e.2) ∈ (F.resolveVoteEarly src).earlyMsgs) ∨
      (e.1 = src ∧ (src ∈ (F.resolveVoteEarly src).grp.confirmMsgs ∨
          src ∈ (F.resolveVoteEarly src).lock.candBallotMsgs) ∧
        ∃ b, (src, b) ∈ (F.resolveVoteEarly src).grp.ballotMsgs ∧ b.2 = e.2)) ∧
    (∀ e ∈ (F.resolveVoteEarly src).lock.markMsgs, e ∈ F.lock.markMsgs ∨
      (e.1 = src ∧ src ∈ (F.resolveVoteEarly src).lock.markSelfMsgs ∧
        ∃ w, (src, w) ∈ (F.resolveVoteEarly src).lock.candMsgs ∧ e.2 = some w)) := by
  unfold Fast.resolveVoteEarly
  cases hf : F.earlyMsgs.find? (fun m => decide (m.1 = src)) with
  | none =>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, List.Subset.refl _,
      fun _ h => .inl h, fun _ h => .inl h⟩
  | some p =>
    dsimp only
    have hmem := List.mem_of_find?_eq_some hf
    have hsrc : p.1 = src := by simpa using List.find?_some hf
    have hpair : (src, p.2) ∈ F.earlyMsgs := hsrc ▸ hmem
    set F1 : Fast := if inNats src F.voteEarlyMsgs then F.recvVote src (some p.2) else F
    have hF1 : F1.lock = F.lock ∧ F1.earlyMsgs = F.earlyMsgs := by
      dsimp only [F1]; split_ifs
      · unfold Fast.recvVote; split_ifs <;> exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    set L1 : Lock := if inNats src F1.lock.candEarlyMsgs then F1.lock.recvCand src p.2 else F1.lock
    set F2 : Fast := { F1 with lock := L1 }
    have hL1 : L1.cand = F.lock.cand ∧ L1.mark = F.lock.mark ∧ L1.value = F.lock.value ∧
        L1.markSelfMsgs = F.lock.markSelfMsgs ∧ L1.candEarlyMsgs = F.lock.candEarlyMsgs ∧
        L1.candBallotMsgs = F.lock.candBallotMsgs ∧ L1.candSelfMsgs = F.lock.candSelfMsgs ∧
        F.lock.candMsgs ⊆ L1.candMsgs ∧ F.lock.markMsgs ⊆ L1.markMsgs ∧
        (∀ e ∈ L1.candMsgs, e ∈ F.lock.candMsgs ∨
          (e.1 = src ∧ src ∈ F.lock.candEarlyMsgs ∧ (src, e.2) ∈ F.earlyMsgs)) ∧
        (∀ e ∈ L1.markMsgs, e ∈ F.lock.markMsgs ∨
          (e.1 = src ∧ src ∈ F.lock.markSelfMsgs ∧ ∃ w, (src, w) ∈ L1.candMsgs ∧ e.2 = some w)) := by
      dsimp only [L1]; rw [hF1.1]
      split_ifs with hce
      · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := Lock.recvCand_fields src p.2 F.lock
        have hcmp := Lock.recvCand_compact src p.2 F.lock
        refine ⟨a1, a2, a3, a6, hcmp.1, hcmp.2.1, hcmp.2.2, a4, a5, ?_, a8⟩
        intro e he
        rcases a7 e he with h | rfl
        · exact .inl h
        · exact .inr ⟨rfl, (inNats_iff _ _).1 hce, hpair⟩
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, List.Subset.refl _,
          fun _ h => .inl h, fun _ h => .inl h⟩
    cases hc : F2.grp.castEarlyMsgs.find? (fun m => decide (m.1 = src)) with
    | none =>
      refine ⟨hL1.1, hL1.2.1, hL1.2.2.1, hL1.2.2.2.1, hL1.2.2.2.2.1, hL1.2.2.2.2.2.1,
        hL1.2.2.2.2.2.2.1, hL1.2.2.2.2.2.2.2.1, hL1.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
      · intro e he
        rcases hL1.2.2.2.2.2.2.2.2.2.1 e he with h | ⟨h1, h2, h3⟩
        · exact .inl h
        · exact .inr (.inl ⟨h1, hL1.2.2.2.2.1.symm ▸ h2, hF1.2.symm ▸ h3⟩)
      · intro e he
        rcases hL1.2.2.2.2.2.2.2.2.2.2 e he with h | ⟨h1, h2, w, hw, h3⟩
        · exact .inl h
        · exact .inr ⟨h1, hL1.2.2.2.1.symm ▸ h2, w, hw, h3⟩
    | some q =>
      set F3 : Fast := { F2 with grp := F2.grp.recvBallot src (q.2, p.2) }
      obtain ⟨r1, r2, r3, r4, r5, r6, r6s, r7, r8, r9, r10⟩ := Fast.resolveConfirm_lock src F3
      have hrf := Fast.resolveConfirm_fields src F3
      have hF3e : F3.earlyMsgs = F.earlyMsgs := hF1.2
      refine ⟨r1.trans hL1.1, r2.trans hL1.2.1, r3.trans hL1.2.2.1, r4.trans hL1.2.2.2.1,
        r5.trans hL1.2.2.2.2.1, r6.trans hL1.2.2.2.2.2.1, r6s.trans hL1.2.2.2.2.2.2.1,
        List.Subset.trans hL1.2.2.2.2.2.2.2.1 r7, List.Subset.trans hL1.2.2.2.2.2.2.2.2.1 r8, ?_, ?_⟩
      · intro e he
        rcases r9 e he with h | h
        · rcases hL1.2.2.2.2.2.2.2.2.2.1 e h with h | ⟨h1, h2, h3⟩
          · exact .inl h
          · exact .inr (.inl ⟨h1, (r5.trans hL1.2.2.2.2.1).symm ▸ h2,
              (hrf.2.2.2.2.2.1.trans hF3e).symm ▸ h3⟩)
        · exact .inr (.inr h)
      · intro e he
        rcases r10 e he with h | h
        · rcases hL1.2.2.2.2.2.2.2.2.2.2 e h with h | ⟨h1, h2, w, hw, h3⟩
          · exact .inl h
          · exact .inr ⟨h1, (r4.trans hL1.2.2.2.1).symm ▸ h2, w, r7 hw, h3⟩
        · exact .inr h

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.Fast.recvEarly_lock (src : ℕ) (v : ConsensusVal) (F : Fast) :
    (F.recvEarly src v).lock.cand = F.lock.cand ∧
    (F.recvEarly src v).lock.mark = F.lock.mark ∧
    (F.recvEarly src v).lock.value = F.lock.value ∧
    (F.recvEarly src v).lock.markSelfMsgs = F.lock.markSelfMsgs ∧
    (F.recvEarly src v).lock.candEarlyMsgs = F.lock.candEarlyMsgs ∧
    (F.recvEarly src v).lock.candBallotMsgs = F.lock.candBallotMsgs ∧
    (F.recvEarly src v).lock.candSelfMsgs = F.lock.candSelfMsgs ∧
    F.lock.candMsgs ⊆ (F.recvEarly src v).lock.candMsgs ∧
    F.lock.markMsgs ⊆ (F.recvEarly src v).lock.markMsgs ∧
    (∀ e ∈ (F.recvEarly src v).lock.candMsgs, e ∈ F.lock.candMsgs ∨
      (e.1 = src ∧ src ∈ (F.recvEarly src v).lock.candEarlyMsgs ∧
        (src, e.2) ∈ (F.recvEarly src v).earlyMsgs) ∨
      (e.1 = src ∧ (src ∈ (F.recvEarly src v).grp.confirmMsgs ∨
          src ∈ (F.recvEarly src v).lock.candBallotMsgs) ∧
        ∃ b, (src, b) ∈ (F.recvEarly src v).grp.ballotMsgs ∧ b.2 = e.2)) ∧
    (∀ e ∈ (F.recvEarly src v).lock.markMsgs, e ∈ F.lock.markMsgs ∨
      (e.1 = src ∧ src ∈ (F.recvEarly src v).lock.markSelfMsgs ∧
        ∃ w, (src, w) ∈ (F.recvEarly src v).lock.candMsgs ∧ e.2 = some w)) := by
  unfold Fast.recvEarly; dsimp only
  have hfl : (F.recvFlush src).lock = F.lock := (Fast.recvFlush_fields src F).2.2.2.2.2.2.2.2.1
  split_ifs
  · simpa only [hfl] using Fast.resolveVoteEarly_lock src (F.recvFlush src)
  · simpa only [hfl] using Fast.resolveVoteEarly_lock src
      { F.recvFlush src with earlyMsgs := (F.recvFlush src).earlyMsgs ++ [(src, v)] }

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.Fast.resolveInput_lock (src : ℕ) (F : Fast) :
    (F.resolveInput src).lock.cand = F.lock.cand ∧
    (F.resolveInput src).lock.mark = F.lock.mark ∧
    (F.resolveInput src).lock.value = F.lock.value ∧
    (F.resolveInput src).lock.markSelfMsgs = F.lock.markSelfMsgs ∧
    (F.resolveInput src).lock.candEarlyMsgs = F.lock.candEarlyMsgs ∧
    (F.resolveInput src).lock.candBallotMsgs = F.lock.candBallotMsgs ∧
    (F.resolveInput src).lock.candSelfMsgs = F.lock.candSelfMsgs ∧
    F.lock.candMsgs ⊆ (F.resolveInput src).lock.candMsgs ∧
    F.lock.markMsgs ⊆ (F.resolveInput src).lock.markMsgs ∧
    (∀ e ∈ (F.resolveInput src).lock.candMsgs, e ∈ F.lock.candMsgs ∨
      (e.1 = src ∧ src ∈ (F.resolveInput src).lock.candEarlyMsgs ∧
        (src, e.2) ∈ (F.resolveInput src).earlyMsgs) ∨
      (e.1 = src ∧ src ∈ (F.resolveInput src).lock.candSelfMsgs ∧
        (src, e.2) ∈ (F.resolveInput src).inMsgs) ∨
      (e.1 = src ∧ (src ∈ (F.resolveInput src).grp.confirmMsgs ∨
          src ∈ (F.resolveInput src).lock.candBallotMsgs) ∧
        ∃ b, (src, b) ∈ (F.resolveInput src).grp.ballotMsgs ∧ b.2 = e.2)) ∧
    (∀ e ∈ (F.resolveInput src).lock.markMsgs, e ∈ F.lock.markMsgs ∨
      (e.1 = src ∧ src ∈ (F.resolveInput src).lock.markSelfMsgs ∧
        ∃ w, (src, w) ∈ (F.resolveInput src).lock.candMsgs ∧ e.2 = some w)) := by
  unfold Fast.resolveInput
  cases hi : F.inMsgs.find? (fun m => decide (m.1 = src)) with
  | none =>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, List.Subset.refl _,
      fun _ h => .inl h, fun _ h => .inl h⟩
  | some pv =>
    dsimp only
    have hvin : (src, pv.2) ∈ F.inMsgs := by
      have h1 : pv.1 = src := by simpa using List.find?_some hi
      exact h1 ▸ List.mem_of_find?_eq_some hi
    set F1 : Fast := if inNats src F.earlySelfMsgs then F.recvEarly src pv.2 else F
    have hF1 : F1.lock.cand = F.lock.cand ∧ F1.lock.mark = F.lock.mark ∧
        F1.lock.value = F.lock.value ∧ F1.lock.markSelfMsgs = F.lock.markSelfMsgs ∧
        F1.lock.candEarlyMsgs = F.lock.candEarlyMsgs ∧
        F1.lock.candBallotMsgs = F.lock.candBallotMsgs ∧
        F1.lock.candSelfMsgs = F.lock.candSelfMsgs ∧
        F.lock.candMsgs ⊆ F1.lock.candMsgs ∧ F.lock.markMsgs ⊆ F1.lock.markMsgs ∧
        (∀ e ∈ F1.lock.candMsgs, e ∈ F.lock.candMsgs ∨
          (e.1 = src ∧ src ∈ F1.lock.candEarlyMsgs ∧ (src, e.2) ∈ F1.earlyMsgs) ∨
          (e.1 = src ∧ (src ∈ F1.grp.confirmMsgs ∨ src ∈ F1.lock.candBallotMsgs) ∧
            ∃ b, (src, b) ∈ F1.grp.ballotMsgs ∧ b.2 = e.2)) ∧
        (∀ e ∈ F1.lock.markMsgs, e ∈ F.lock.markMsgs ∨
          (e.1 = src ∧ src ∈ F1.lock.markSelfMsgs ∧ ∃ w, (src, w) ∈ F1.lock.candMsgs ∧ e.2 = some w)) ∧
        F1.inMsgs = F.inMsgs := by
      dsimp only [F1]
      split_ifs
      · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := Fast.recvEarly_lock src pv.2 F
        exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, (Fast.recvEarly_fast src pv.2 F).1⟩
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, List.Subset.refl _,
          fun _ h => .inl h, fun _ h => .inl h, rfl⟩
    set L1 : Lock := if inNats src F1.lock.candSelfMsgs then F1.lock.recvCand src pv.2 else F1.lock
    set F2 : Fast := { F1 with lock := L1 }
    have hL1 : L1.cand = F.lock.cand ∧ L1.mark = F.lock.mark ∧ L1.value = F.lock.value ∧
        L1.markSelfMsgs = F.lock.markSelfMsgs ∧ L1.candEarlyMsgs = F.lock.candEarlyMsgs ∧
        L1.candBallotMsgs = F.lock.candBallotMsgs ∧ L1.candSelfMsgs = F.lock.candSelfMsgs ∧
        F.lock.candMsgs ⊆ L1.candMsgs ∧ F.lock.markMsgs ⊆ L1.markMsgs ∧
        (∀ e ∈ L1.candMsgs, e ∈ F.lock.candMsgs ∨
          (e.1 = src ∧ src ∈ L1.candEarlyMsgs ∧ (src, e.2) ∈ F1.earlyMsgs) ∨
          (e.1 = src ∧ src ∈ L1.candSelfMsgs ∧ (src, e.2) ∈ F1.inMsgs) ∨
          (e.1 = src ∧ (src ∈ F1.grp.confirmMsgs ∨ src ∈ L1.candBallotMsgs) ∧
            ∃ b, (src, b) ∈ F1.grp.ballotMsgs ∧ b.2 = e.2)) ∧
        (∀ e ∈ L1.markMsgs, e ∈ F.lock.markMsgs ∨
          (e.1 = src ∧ src ∈ L1.markSelfMsgs ∧ ∃ w, (src, w) ∈ L1.candMsgs ∧ e.2 = some w)) := by
      dsimp only [L1]
      split_ifs with hcs
      · obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := Lock.recvCand_fields src pv.2 F1.lock
        have hcmp := Lock.recvCand_compact src pv.2 F1.lock
        refine ⟨b1.trans hF1.1, b2.trans hF1.2.1, b3.trans hF1.2.2.1,
          b6.trans hF1.2.2.2.1, hcmp.1.trans hF1.2.2.2.2.1,
          hcmp.2.1.trans hF1.2.2.2.2.2.1, hcmp.2.2.trans hF1.2.2.2.2.2.2.1,
          List.Subset.trans hF1.2.2.2.2.2.2.2.1 b4, List.Subset.trans hF1.2.2.2.2.2.2.2.2.1 b5, ?_, ?_⟩
        · intro e he
          rcases b7 e he with h | rfl
          · rcases hF1.2.2.2.2.2.2.2.2.2.1 e h with h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
            · exact .inl h
            · exact .inr (.inl ⟨h1, hcmp.1.symm ▸ h2, h3⟩)
            · exact .inr (.inr (.inr ⟨h1, h2.imp id fun h => hcmp.2.1.symm ▸ h, h3⟩))
          · exact .inr (.inr (.inl ⟨rfl, hcmp.2.2.symm ▸ (inNats_iff _ _).1 hcs, hF1.2.2.2.2.2.2.2.2.2.2.2.symm ▸ hvin⟩))
        · intro e he
          rcases b8 e he with h | ⟨h1, h2, w, hw, h3⟩
          · rcases hF1.2.2.2.2.2.2.2.2.2.2.1 e h with h | ⟨h1, h2, w, hw, h3⟩
            · exact .inl h
            · exact .inr ⟨h1, b6.symm ▸ h2, w, b4 hw, h3⟩
          · exact .inr ⟨h1, b6.symm ▸ h2, w, hw, h3⟩
      · refine ⟨hF1.1, hF1.2.1, hF1.2.2.1, hF1.2.2.2.1, hF1.2.2.2.2.1, hF1.2.2.2.2.2.1,
          hF1.2.2.2.2.2.2.1, hF1.2.2.2.2.2.2.2.1, hF1.2.2.2.2.2.2.2.2.1, ?_, hF1.2.2.2.2.2.2.2.2.2.2.1⟩
        intro e he
        rcases hF1.2.2.2.2.2.2.2.2.2.1 e he with h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inr h))
    cases hs : F2.grp.castSelfMsgs.find? (fun m => decide (m.1 = src)) with
    | none => exact hL1
    | some pS =>
      set F3 : Fast := { F2 with grp := F2.grp.recvBallot src (pS.2, pv.2) }
      obtain ⟨r1, r2, r3, r4, r5, r6, r6s, r7, r8, r9, r10⟩ := Fast.resolveConfirm_lock src F3
      have hrf := Fast.resolveConfirm_fields src F3
      have hgb : F1.grp.ballotMsgs ⊆ F3.grp.ballotMsgs := by
        change F1.grp.ballotMsgs ⊆ (F1.grp.recvBallot src _).ballotMsgs
        unfold Group.recvBallot; split_ifs
        · exact List.Subset.refl _
        · exact List.subset_append_left _ _
      have hgc : F3.grp.confirmMsgs = F1.grp.confirmMsgs := by
        change (F1.grp.recvBallot src _).confirmMsgs = F1.grp.confirmMsgs
        unfold Group.recvBallot; split_ifs <;> rfl
      refine ⟨r1.trans hL1.1, r2.trans hL1.2.1, r3.trans hL1.2.2.1, r4.trans hL1.2.2.2.1,
        r5.trans hL1.2.2.2.2.1, r6.trans hL1.2.2.2.2.2.1, r6s.trans hL1.2.2.2.2.2.2.1,
        List.Subset.trans hL1.2.2.2.2.2.2.2.1 r7, List.Subset.trans hL1.2.2.2.2.2.2.2.2.1 r8, ?_, ?_⟩
      · intro e he
        rcases r9 e he with h | h
        · rcases hL1.2.2.2.2.2.2.2.2.2.1 e h with h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, b, hb, hb2⟩
          · exact .inl h
          · exact .inr (.inl ⟨h1, r5.symm ▸ h2, hrf.2.2.2.2.2.1.symm ▸ h3⟩)
          · exact .inr (.inr (.inl ⟨h1, r6s.symm ▸ h2, hrf.1.symm ▸ h3⟩))
          · exact .inr (.inr (.inr ⟨h1, h2.imp (fun h => hrf.2.2.2.2.2.2.2.2.2.2.1.symm ▸ hgc.symm ▸ h)
              (fun h => r6.symm ▸ h), b, hrf.2.2.2.2.2.2.2.2.1.symm ▸ hgb hb, hb2⟩))
        · exact .inr (.inr (.inr h))
      · intro e he
        rcases r10 e he with h | h
        · rcases hL1.2.2.2.2.2.2.2.2.2.2 e h with h | ⟨h1, h2, w, hw, h3⟩
          · exact .inl h
          · exact .inr ⟨h1, r4.symm ▸ h2, w, r7 hw, h3⟩
        · exact .inr h

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Handling a message preserves lock decisions and expands lock message tables cleanly. -/
theorem handleMsg_lock (msg : Message) (s : Node) :
    (s.handleMsg msg).fast.lock.cand = s.fast.lock.cand ∧
    (s.handleMsg msg).fast.lock.mark = s.fast.lock.mark ∧
    (s.handleMsg msg).fast.lock.value = s.fast.lock.value ∧
    s.fast.lock.candMsgs ⊆ (s.handleMsg msg).fast.lock.candMsgs ∧
    s.fast.lock.markMsgs ⊆ (s.handleMsg msg).fast.lock.markMsgs ∧
    s.fast.lock.markSelfMsgs ⊆ (s.handleMsg msg).fast.lock.markSelfMsgs ∧
    s.fast.lock.candEarlyMsgs ⊆ (s.handleMsg msg).fast.lock.candEarlyMsgs ∧
    s.fast.lock.candBallotMsgs ⊆ (s.handleMsg msg).fast.lock.candBallotMsgs ∧
    s.fast.lock.candSelfMsgs ⊆ (s.handleMsg msg).fast.lock.candSelfMsgs ∧
    (∀ e ∈ (s.handleMsg msg).fast.lock.candMsgs, e ∈ s.fast.lock.candMsgs ∨
      (∃ q, msg = (e.1, 5 :: q) ∧ ConsensusValSerial.decode q = some e.2) ∨
      (e.1 = msg.1 ∧ msg.1 ∈ (s.handleMsg msg).fast.lock.candEarlyMsgs ∧
        (msg.1, e.2) ∈ (s.handleMsg msg).fast.earlyMsgs) ∨
      (e.1 = msg.1 ∧ msg.1 ∈ (s.handleMsg msg).fast.lock.candSelfMsgs ∧
        (msg.1, e.2) ∈ (s.handleMsg msg).fast.inMsgs) ∨
      (e.1 = msg.1 ∧ (msg.1 ∈ (s.handleMsg msg).fast.grp.confirmMsgs ∨
          msg.1 ∈ (s.handleMsg msg).fast.lock.candBallotMsgs) ∧
        ∃ b, (msg.1, b) ∈ (s.handleMsg msg).fast.grp.ballotMsgs ∧ b.2 = e.2)) ∧
    (∀ x ∈ (s.handleMsg msg).fast.lock.markSelfMsgs, x ∈ s.fast.lock.markSelfMsgs ∨ msg = (x, [12])) ∧
    (∀ x ∈ (s.handleMsg msg).fast.lock.candEarlyMsgs,
      x ∈ s.fast.lock.candEarlyMsgs ∨ msg = (x, [15]) ∨ msg = (x, [21])) ∧
    (∀ x ∈ (s.handleMsg msg).fast.lock.candBallotMsgs, x ∈ s.fast.lock.candBallotMsgs ∨ msg = (x, [16])) ∧
    (∀ x ∈ (s.handleMsg msg).fast.lock.candSelfMsgs, x ∈ s.fast.lock.candSelfMsgs ∨ msg = (x, [20])) ∧
    (∀ e ∈ (s.handleMsg msg).fast.lock.markMsgs, e ∈ s.fast.lock.markMsgs ∨
      (msg = (e.1, [6]) ∧ e.2 = none) ∨
      (∃ q v, msg = (e.1, 7 :: q) ∧ ConsensusValSerial.decode q = some v ∧ e.2 = some v) ∨
      (e.1 = msg.1 ∧ msg.1 ∈ (s.handleMsg msg).fast.lock.markSelfMsgs ∧
        ∃ w, (msg.1, w) ∈ (s.handleMsg msg).fast.lock.candMsgs ∧ e.2 = some w)) := by
  have hV : ∀ (src : ℕ) (o : Option ConsensusVal) (F : Fast),
      (F.recvVote src o).lock = F.lock := fun src o F => by
    unfold Fast.recvVote; split_ifs <;> rfl
  have hI : ∀ (src : ℕ) (v : ConsensusVal) (F : Fast),
      (F.recvInput src v).lock = F.lock := fun src v F => by
    unfold Fast.recvInput; split_ifs <;> rfl
  have hRC_of : ∀ (F : Fast), F.lock = s.fast.lock →
      (F.resolveConfirm msg.1).lock.cand = s.fast.lock.cand ∧
      (F.resolveConfirm msg.1).lock.mark = s.fast.lock.mark ∧
      (F.resolveConfirm msg.1).lock.value = s.fast.lock.value ∧
      s.fast.lock.candMsgs ⊆ (F.resolveConfirm msg.1).lock.candMsgs ∧
      s.fast.lock.markMsgs ⊆ (F.resolveConfirm msg.1).lock.markMsgs ∧
      s.fast.lock.markSelfMsgs ⊆ (F.resolveConfirm msg.1).lock.markSelfMsgs ∧
      s.fast.lock.candEarlyMsgs ⊆ (F.resolveConfirm msg.1).lock.candEarlyMsgs ∧
      s.fast.lock.candBallotMsgs ⊆ (F.resolveConfirm msg.1).lock.candBallotMsgs ∧
      s.fast.lock.candSelfMsgs ⊆ (F.resolveConfirm msg.1).lock.candSelfMsgs ∧
      (∀ e ∈ (F.resolveConfirm msg.1).lock.candMsgs, e ∈ s.fast.lock.candMsgs ∨
        (∃ q, msg = (e.1, 5 :: q) ∧ ConsensusValSerial.decode q = some e.2) ∨
        (e.1 = msg.1 ∧ msg.1 ∈ (F.resolveConfirm msg.1).lock.candEarlyMsgs ∧
          (msg.1, e.2) ∈ (F.resolveConfirm msg.1).earlyMsgs) ∨
        (e.1 = msg.1 ∧ msg.1 ∈ (F.resolveConfirm msg.1).lock.candSelfMsgs ∧
          (msg.1, e.2) ∈ (F.resolveConfirm msg.1).inMsgs) ∨
        (e.1 = msg.1 ∧ (msg.1 ∈ (F.resolveConfirm msg.1).grp.confirmMsgs ∨
            msg.1 ∈ (F.resolveConfirm msg.1).lock.candBallotMsgs) ∧
          ∃ b, (msg.1, b) ∈ (F.resolveConfirm msg.1).grp.ballotMsgs ∧ b.2 = e.2)) ∧
      (∀ x ∈ (F.resolveConfirm msg.1).lock.markSelfMsgs, x ∈ s.fast.lock.markSelfMsgs ∨ msg = (x, [12])) ∧
      (∀ x ∈ (F.resolveConfirm msg.1).lock.candEarlyMsgs,
        x ∈ s.fast.lock.candEarlyMsgs ∨ msg = (x, [15]) ∨ msg = (x, [21])) ∧
      (∀ x ∈ (F.resolveConfirm msg.1).lock.candBallotMsgs, x ∈ s.fast.lock.candBallotMsgs ∨ msg = (x, [16])) ∧
      (∀ x ∈ (F.resolveConfirm msg.1).lock.candSelfMsgs, x ∈ s.fast.lock.candSelfMsgs ∨ msg = (x, [20])) ∧
      (∀ e ∈ (F.resolveConfirm msg.1).lock.markMsgs, e ∈ s.fast.lock.markMsgs ∨
        (msg = (e.1, [6]) ∧ e.2 = none) ∨
        (∃ q v, msg = (e.1, 7 :: q) ∧ ConsensusValSerial.decode q = some v ∧ e.2 = some v) ∨
        (e.1 = msg.1 ∧ msg.1 ∈ (F.resolveConfirm msg.1).lock.markSelfMsgs ∧
          ∃ w, (msg.1, w) ∈ (F.resolveConfirm msg.1).lock.candMsgs ∧ e.2 = some w)) := by
    intro F hL
    obtain ⟨r1, r2, r3, r4, r5, r6, r6s, r7, r8, r9, r10⟩ := Fast.resolveConfirm_lock msg.1 F
    rw [hL] at r1 r2 r3 r4 r5 r6 r6s r7 r8 r9 r10
    exact ⟨r1, r2, r3, r7, r8, r4 ▸ List.Subset.refl _, r5 ▸ List.Subset.refl _,
      r6 ▸ List.Subset.refl _, r6s ▸ List.Subset.refl _,
      fun e he => (r9 e he).imp id fun h => .inr (.inr (.inr h)),
      fun _ h => .inl (r4 ▸ h), fun _ h => .inl (r5 ▸ h), fun _ h => .inl (r6 ▸ h),
      fun _ h => .inl (r6s ▸ h), fun e he => (r10 e he).imp id fun h => .inr (.inr h)⟩
  have hRI_of : ∀ (F : Fast), F.lock = s.fast.lock →
      (F.resolveInput msg.1).lock.cand = s.fast.lock.cand ∧
      (F.resolveInput msg.1).lock.mark = s.fast.lock.mark ∧
      (F.resolveInput msg.1).lock.value = s.fast.lock.value ∧
      s.fast.lock.candMsgs ⊆ (F.resolveInput msg.1).lock.candMsgs ∧
      s.fast.lock.markMsgs ⊆ (F.resolveInput msg.1).lock.markMsgs ∧
      s.fast.lock.markSelfMsgs ⊆ (F.resolveInput msg.1).lock.markSelfMsgs ∧
      s.fast.lock.candEarlyMsgs ⊆ (F.resolveInput msg.1).lock.candEarlyMsgs ∧
      s.fast.lock.candBallotMsgs ⊆ (F.resolveInput msg.1).lock.candBallotMsgs ∧
      s.fast.lock.candSelfMsgs ⊆ (F.resolveInput msg.1).lock.candSelfMsgs ∧
      (∀ e ∈ (F.resolveInput msg.1).lock.candMsgs, e ∈ s.fast.lock.candMsgs ∨
        (∃ q, msg = (e.1, 5 :: q) ∧ ConsensusValSerial.decode q = some e.2) ∨
        (e.1 = msg.1 ∧ msg.1 ∈ (F.resolveInput msg.1).lock.candEarlyMsgs ∧
          (msg.1, e.2) ∈ (F.resolveInput msg.1).earlyMsgs) ∨
        (e.1 = msg.1 ∧ msg.1 ∈ (F.resolveInput msg.1).lock.candSelfMsgs ∧
          (msg.1, e.2) ∈ (F.resolveInput msg.1).inMsgs) ∨
        (e.1 = msg.1 ∧ (msg.1 ∈ (F.resolveInput msg.1).grp.confirmMsgs ∨
            msg.1 ∈ (F.resolveInput msg.1).lock.candBallotMsgs) ∧
          ∃ b, (msg.1, b) ∈ (F.resolveInput msg.1).grp.ballotMsgs ∧ b.2 = e.2)) ∧
      (∀ x ∈ (F.resolveInput msg.1).lock.markSelfMsgs, x ∈ s.fast.lock.markSelfMsgs ∨ msg = (x, [12])) ∧
      (∀ x ∈ (F.resolveInput msg.1).lock.candEarlyMsgs,
        x ∈ s.fast.lock.candEarlyMsgs ∨ msg = (x, [15]) ∨ msg = (x, [21])) ∧
      (∀ x ∈ (F.resolveInput msg.1).lock.candBallotMsgs, x ∈ s.fast.lock.candBallotMsgs ∨ msg = (x, [16])) ∧
      (∀ x ∈ (F.resolveInput msg.1).lock.candSelfMsgs, x ∈ s.fast.lock.candSelfMsgs ∨ msg = (x, [20])) ∧
      (∀ e ∈ (F.resolveInput msg.1).lock.markMsgs, e ∈ s.fast.lock.markMsgs ∨
        (msg = (e.1, [6]) ∧ e.2 = none) ∨
        (∃ q v, msg = (e.1, 7 :: q) ∧ ConsensusValSerial.decode q = some v ∧ e.2 = some v) ∨
        (e.1 = msg.1 ∧ msg.1 ∈ (F.resolveInput msg.1).lock.markSelfMsgs ∧
          ∃ w, (msg.1, w) ∈ (F.resolveInput msg.1).lock.candMsgs ∧ e.2 = some w)) := by
    intro F hL
    obtain ⟨r1, r2, r3, r4, r5, r6, r6s, r7, r8, r9, r10⟩ := Fast.resolveInput_lock msg.1 F
    rw [hL] at r1 r2 r3 r4 r5 r6 r6s r7 r8 r9 r10
    exact ⟨r1, r2, r3, r7, r8, r4 ▸ List.Subset.refl _, r5 ▸ List.Subset.refl _,
      r6 ▸ List.Subset.refl _, r6s ▸ List.Subset.refl _,
      fun e he => (r9 e he).imp id fun h => .inr h,
      fun _ h => .inl (r4 ▸ h), fun _ h => .inl (r5 ▸ h), fun _ h => .inl (r6 ▸ h),
      fun _ h => .inl (r6s ▸ h), fun e he => (r10 e he).imp id fun h => .inr (.inr h)⟩
  have hRVE_of : ∀ (F : Fast), F.lock = s.fast.lock →
      (F.resolveVoteEarly msg.1).lock.cand = s.fast.lock.cand ∧
      (F.resolveVoteEarly msg.1).lock.mark = s.fast.lock.mark ∧
      (F.resolveVoteEarly msg.1).lock.value = s.fast.lock.value ∧
      s.fast.lock.candMsgs ⊆ (F.resolveVoteEarly msg.1).lock.candMsgs ∧
      s.fast.lock.markMsgs ⊆ (F.resolveVoteEarly msg.1).lock.markMsgs ∧
      s.fast.lock.markSelfMsgs ⊆ (F.resolveVoteEarly msg.1).lock.markSelfMsgs ∧
      s.fast.lock.candEarlyMsgs ⊆ (F.resolveVoteEarly msg.1).lock.candEarlyMsgs ∧
      s.fast.lock.candBallotMsgs ⊆ (F.resolveVoteEarly msg.1).lock.candBallotMsgs ∧
      s.fast.lock.candSelfMsgs ⊆ (F.resolveVoteEarly msg.1).lock.candSelfMsgs ∧
      (∀ e ∈ (F.resolveVoteEarly msg.1).lock.candMsgs, e ∈ s.fast.lock.candMsgs ∨
        (∃ q, msg = (e.1, 5 :: q) ∧ ConsensusValSerial.decode q = some e.2) ∨
        (e.1 = msg.1 ∧ msg.1 ∈ (F.resolveVoteEarly msg.1).lock.candEarlyMsgs ∧
          (msg.1, e.2) ∈ (F.resolveVoteEarly msg.1).earlyMsgs) ∨
        (e.1 = msg.1 ∧ msg.1 ∈ (F.resolveVoteEarly msg.1).lock.candSelfMsgs ∧
          (msg.1, e.2) ∈ (F.resolveVoteEarly msg.1).inMsgs) ∨
        (e.1 = msg.1 ∧ (msg.1 ∈ (F.resolveVoteEarly msg.1).grp.confirmMsgs ∨
            msg.1 ∈ (F.resolveVoteEarly msg.1).lock.candBallotMsgs) ∧
          ∃ b, (msg.1, b) ∈ (F.resolveVoteEarly msg.1).grp.ballotMsgs ∧ b.2 = e.2)) ∧
      (∀ x ∈ (F.resolveVoteEarly msg.1).lock.markSelfMsgs, x ∈ s.fast.lock.markSelfMsgs ∨ msg = (x, [12])) ∧
      (∀ x ∈ (F.resolveVoteEarly msg.1).lock.candEarlyMsgs,
        x ∈ s.fast.lock.candEarlyMsgs ∨ msg = (x, [15]) ∨ msg = (x, [21])) ∧
      (∀ x ∈ (F.resolveVoteEarly msg.1).lock.candBallotMsgs, x ∈ s.fast.lock.candBallotMsgs ∨ msg = (x, [16])) ∧
      (∀ x ∈ (F.resolveVoteEarly msg.1).lock.candSelfMsgs, x ∈ s.fast.lock.candSelfMsgs ∨ msg = (x, [20])) ∧
      (∀ e ∈ (F.resolveVoteEarly msg.1).lock.markMsgs, e ∈ s.fast.lock.markMsgs ∨
        (msg = (e.1, [6]) ∧ e.2 = none) ∨
        (∃ q v, msg = (e.1, 7 :: q) ∧ ConsensusValSerial.decode q = some v ∧ e.2 = some v) ∨
        (e.1 = msg.1 ∧ msg.1 ∈ (F.resolveVoteEarly msg.1).lock.markSelfMsgs ∧
          ∃ w, (msg.1, w) ∈ (F.resolveVoteEarly msg.1).lock.candMsgs ∧ e.2 = some w)) := by
    intro F hL
    obtain ⟨r1, r2, r3, r4, r5, r6, r6s, r7, r8, r9, r10⟩ := Fast.resolveVoteEarly_lock msg.1 F
    rw [hL] at r1 r2 r3 r4 r5 r6 r6s r7 r8 r9 r10
    refine ⟨r1, r2, r3, r7, r8, r4 ▸ List.Subset.refl _, r5 ▸ List.Subset.refl _,
      r6 ▸ List.Subset.refl _, r6s ▸ List.Subset.refl _, ?_,
      fun _ h => .inl (r4 ▸ h), fun _ h => .inl (r5 ▸ h), fun _ h => .inl (r6 ▸ h),
      fun _ h => .inl (r6s ▸ h), fun e he => (r10 e he).imp id fun h => .inr (.inr h)⟩
    intro e he
    rcases r9 e he with h | h | h
    · exact .inl h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inr h)))
  have hid : ∀ (F : Fast), F.lock = s.fast.lock →
      F.lock.cand = s.fast.lock.cand ∧ F.lock.mark = s.fast.lock.mark ∧
      F.lock.value = s.fast.lock.value ∧
      s.fast.lock.candMsgs ⊆ F.lock.candMsgs ∧ s.fast.lock.markMsgs ⊆ F.lock.markMsgs ∧
      s.fast.lock.markSelfMsgs ⊆ F.lock.markSelfMsgs ∧
      s.fast.lock.candEarlyMsgs ⊆ F.lock.candEarlyMsgs ∧
      s.fast.lock.candBallotMsgs ⊆ F.lock.candBallotMsgs ∧
      s.fast.lock.candSelfMsgs ⊆ F.lock.candSelfMsgs ∧
      (∀ e ∈ F.lock.candMsgs, e ∈ s.fast.lock.candMsgs ∨
        (∃ q, msg = (e.1, 5 :: q) ∧ ConsensusValSerial.decode q = some e.2) ∨
        (e.1 = msg.1 ∧ msg.1 ∈ F.lock.candEarlyMsgs ∧ (msg.1, e.2) ∈ F.earlyMsgs) ∨
        (e.1 = msg.1 ∧ msg.1 ∈ F.lock.candSelfMsgs ∧ (msg.1, e.2) ∈ F.inMsgs) ∨
        (e.1 = msg.1 ∧ (msg.1 ∈ F.grp.confirmMsgs ∨ msg.1 ∈ F.lock.candBallotMsgs) ∧
          ∃ b, (msg.1, b) ∈ F.grp.ballotMsgs ∧ b.2 = e.2)) ∧
      (∀ x ∈ F.lock.markSelfMsgs, x ∈ s.fast.lock.markSelfMsgs ∨ msg = (x, [12])) ∧
      (∀ x ∈ F.lock.candEarlyMsgs, x ∈ s.fast.lock.candEarlyMsgs ∨ msg = (x, [15]) ∨ msg = (x, [21])) ∧
      (∀ x ∈ F.lock.candBallotMsgs, x ∈ s.fast.lock.candBallotMsgs ∨ msg = (x, [16])) ∧
      (∀ x ∈ F.lock.candSelfMsgs, x ∈ s.fast.lock.candSelfMsgs ∨ msg = (x, [20])) ∧
      (∀ e ∈ F.lock.markMsgs, e ∈ s.fast.lock.markMsgs ∨
        (msg = (e.1, [6]) ∧ e.2 = none) ∨
        (∃ q v, msg = (e.1, 7 :: q) ∧ ConsensusValSerial.decode q = some v ∧ e.2 = some v) ∨
        (e.1 = msg.1 ∧ msg.1 ∈ F.lock.markSelfMsgs ∧
          ∃ w, (msg.1, w) ∈ F.lock.candMsgs ∧ e.2 = some w)) := by
    intro F hL; rw [hL]
    exact ⟨rfl, rfl, rfl, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _,
      List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, fun _ h => .inl h,
      fun _ h => .inl h, fun _ h => .inl h, fun _ h => .inl h, fun _ h => .inl h, fun _ h => .inl h⟩
  have hLrecv : ∀ (q : ByteString), msg.2 = q →
      let F : Fast := { s.fast with lock := s.fast.lock.recv msg.1 q }
      F.lock.cand = s.fast.lock.cand ∧ F.lock.mark = s.fast.lock.mark ∧
      F.lock.value = s.fast.lock.value ∧
      s.fast.lock.candMsgs ⊆ F.lock.candMsgs ∧ s.fast.lock.markMsgs ⊆ F.lock.markMsgs ∧
      s.fast.lock.markSelfMsgs ⊆ F.lock.markSelfMsgs ∧
      s.fast.lock.candEarlyMsgs ⊆ F.lock.candEarlyMsgs ∧
      s.fast.lock.candBallotMsgs ⊆ F.lock.candBallotMsgs ∧
      s.fast.lock.candSelfMsgs ⊆ F.lock.candSelfMsgs ∧
      (∀ e ∈ F.lock.candMsgs, e ∈ s.fast.lock.candMsgs ∨
        (∃ q', msg = (e.1, 5 :: q') ∧ ConsensusValSerial.decode q' = some e.2) ∨
        (e.1 = msg.1 ∧ msg.1 ∈ F.lock.candEarlyMsgs ∧ (msg.1, e.2) ∈ F.earlyMsgs) ∨
        (e.1 = msg.1 ∧ msg.1 ∈ F.lock.candSelfMsgs ∧ (msg.1, e.2) ∈ F.inMsgs) ∨
        (e.1 = msg.1 ∧ (msg.1 ∈ F.grp.confirmMsgs ∨ msg.1 ∈ F.lock.candBallotMsgs) ∧
          ∃ b, (msg.1, b) ∈ F.grp.ballotMsgs ∧ b.2 = e.2)) ∧
      (∀ x ∈ F.lock.markSelfMsgs, x ∈ s.fast.lock.markSelfMsgs ∨ msg = (x, [12])) ∧
      (∀ x ∈ F.lock.candEarlyMsgs, x ∈ s.fast.lock.candEarlyMsgs ∨ msg = (x, [15]) ∨ msg = (x, [21])) ∧
      (∀ x ∈ F.lock.candBallotMsgs, x ∈ s.fast.lock.candBallotMsgs ∨ msg = (x, [16])) ∧
      (∀ x ∈ F.lock.candSelfMsgs, x ∈ s.fast.lock.candSelfMsgs ∨ msg = (x, [20])) ∧
      (∀ e ∈ F.lock.markMsgs, e ∈ s.fast.lock.markMsgs ∨
        (msg = (e.1, [6]) ∧ e.2 = none) ∨
        (∃ q' v, msg = (e.1, 7 :: q') ∧ ConsensusValSerial.decode q' = some v ∧ e.2 = some v) ∨
        (e.1 = msg.1 ∧ msg.1 ∈ F.lock.markSelfMsgs ∧
          ∃ w, (msg.1, w) ∈ F.lock.candMsgs ∧ e.2 = some w)) := by
    intro q hq
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := Lock.recv_fields msg.1 q s.fast.lock
    have hcmp := Lock.recv_compact msg.1 q s.fast.lock
    refine ⟨f1, f2, f3, f4, f5, f6, hcmp.1 ▸ List.Subset.refl _, hcmp.2.1 ▸ List.Subset.refl _,
      hcmp.2.2 ▸ List.Subset.refl _, ?_, ?_, fun _ h => .inl (hcmp.1 ▸ h),
      fun _ h => .inl (hcmp.2.1 ▸ h), fun _ h => .inl (hcmp.2.2 ▸ h), ?_⟩
    · intro e he
      rcases Lock.recv_candMsgs he with h | ⟨q', h1, h2, hd⟩
      · exact .inl h
      · exact .inr (.inl ⟨q', Prod.ext h1 (hq.trans h2), hd⟩)
    · intro x hx
      rcases Lock.recv_markSelfMsgs hx with h | ⟨h1, h2⟩
      · exact .inl h
      · exact .inr (Prod.ext h1 (hq.trans h2))
    · intro e he
      rcases Lock.recv_markMsgs he with h | ⟨h1, h2, h3⟩ | ⟨q', v, h1, h2, hd, h3⟩ | h
      · exact .inl h
      · exact .inr (.inl ⟨Prod.ext h1 (hq.trans h2), h3⟩)
      · exact .inr (.inr (.inl ⟨q', v, Prod.ext h1 (hq.trans h2), hd, h3⟩))
      · exact .inr (.inr (.inr h))
  obtain ⟨src, p⟩ := msg
  unfold Node.handleMsg
  split
  · exact hid _ rfl
  · simp only [Fast.recv]
    split
    · split
      · exact hRI_of _ (hI _ _ _)
      · exact hid _ rfl
    · exact hid _ (Fast.recvFlush_fields _ _).2.2.2.2.2.2.2.2.1
    · exact hid _ (hV _ _ _)
    · split
      · exact hid _ (hV _ _ _)
      · exact hid _ rfl
    · split
      · exact hRC_of _ (hV _ _ _)
      · exact hid _ rfl
    · exact hid _ rfl
    · split <;> exact hid _ rfl
    · exact hRC_of _ rfl
    · split
      · unfold Fast.recvEarly; dsimp only
        split_ifs
        · exact hRVE_of _ (Fast.recvFlush_fields _ _).2.2.2.2.2.2.2.2.1
        · exact hRVE_of _ (Fast.recvFlush_fields _ _).2.2.2.2.2.2.2.2.1
      · exact hid _ rfl
    · unfold Fast.recvVoteEarly; dsimp only
      split_ifs <;> exact hRVE_of _ rfl
    · set F1 : Fast := { s.fast with lock := s.fast.lock.recvCandEarly src }
      obtain ⟨r1, r2, r3, r4, r5, r6, r6s, r7, r8, r9, r10⟩ := Fast.resolveVoteEarly_lock src F1
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c7s, c8, c9⟩ := Lock.recvCandEarly_fields src s.fast.lock
      refine ⟨r1.trans c1, r2.trans c2, r3.trans c3, c4 ▸ r7, c5 ▸ r8,
        (r4.trans c6) ▸ List.Subset.refl _, r5 ▸ c8, (r6.trans c7) ▸ List.Subset.refl _,
        (r6s.trans c7s) ▸ List.Subset.refl _, ?_,
        fun _ h => .inl ((r4.trans c6) ▸ h),
        fun x hx => (c9 x (r5 ▸ hx)).imp id fun h => .inl (by subst h; rfl),
        fun _ h => .inl ((r6.trans c7) ▸ h),
        fun _ h => .inl ((r6s.trans c7s) ▸ h),
        fun e he => (r10 e he).imp (fun h => c5 ▸ h) fun h => .inr (.inr h)⟩
      intro e he
      rcases r9 e he with h | h | h
      · exact .inl (c4 ▸ h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inr h)))
    · set F1 : Fast := { s.fast with lock := s.fast.lock.recvCandBallot src }
      obtain ⟨r1, r2, r3, r4, r5, r6, r6s, r7, r8, r9, r10⟩ := Fast.resolveConfirm_lock src F1
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c7s, c8, c9⟩ := Lock.recvCandBallot_fields src s.fast.lock
      exact ⟨r1.trans c1, r2.trans c2, r3.trans c3, c4 ▸ r7, c5 ▸ r8,
        (r4.trans c6) ▸ List.Subset.refl _, (r5.trans c7) ▸ List.Subset.refl _, r6 ▸ c8,
        (r6s.trans c7s) ▸ List.Subset.refl _,
        fun e he => (r9 e he).imp (fun h => c4 ▸ h) fun h => .inr (.inr (.inr h)),
        fun _ h => .inl ((r4.trans c6) ▸ h),
        fun _ h => .inl ((r5.trans c7) ▸ h),
        fun x hx => (c9 x (r6 ▸ hx)).imp id fun h => by subst h; rfl,
        fun _ h => .inl ((r6s.trans c7s) ▸ h),
        fun e he => (r10 e he).imp (fun h => c5 ▸ h) fun h => .inr (.inr h)⟩
    · exact hRI_of _ ((Fast.recvEarlySelf_fields _ _).2.2.2.2.2.2.2.2.1.trans
        (Fast.recvFlush_fields _ _).2.2.2.2.2.2.2.2.1)
    · set F1 : Fast := { s.fast with lock := s.fast.lock.recvCandSelf src }
      obtain ⟨r1, r2, r3, r4, r5, r6, r6s, r7, r8, r9, r10⟩ := Fast.resolveInput_lock src F1
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := Lock.recvCandSelf_fields src s.fast.lock
      exact ⟨r1.trans c1, r2.trans c2, r3.trans c3, c4 ▸ r7, c5 ▸ r8,
        (r4.trans c6) ▸ List.Subset.refl _, (r5.trans c7) ▸ List.Subset.refl _,
        (r6.trans c8) ▸ List.Subset.refl _, r6s ▸ c9,
        fun e he => (r9 e he).imp (fun h => c4 ▸ h) fun h => .inr h,
        fun _ h => .inl ((r4.trans c6) ▸ h),
        fun _ h => .inl ((r5.trans c7) ▸ h),
        fun _ h => .inl ((r6.trans c8) ▸ h),
        fun x hx => (c10 x (r6s ▸ hx)).imp id fun h => by subst h; rfl,
        fun e he => (r10 e he).imp (fun h => c5 ▸ h) fun h => .inr (.inr h)⟩
    · set F1 : Fast := { s.fast.recvDecEarly src with lock := s.fast.lock.recvCandEarly src }
      obtain ⟨r1, r2, r3, r4, r5, r6, r6s, r7, r8, r9, r10⟩ := Fast.resolveVoteEarly_lock src F1
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c7s, c8, c9⟩ := Lock.recvCandEarly_fields src s.fast.lock
      refine ⟨r1.trans c1, r2.trans c2, r3.trans c3, c4 ▸ r7, c5 ▸ r8,
        (r4.trans c6) ▸ List.Subset.refl _, r5 ▸ c8, (r6.trans c7) ▸ List.Subset.refl _,
        (r6s.trans c7s) ▸ List.Subset.refl _, ?_,
        fun _ h => .inl ((r4.trans c6) ▸ h),
        fun x hx => (c9 x (r5 ▸ hx)).imp id fun h => .inr (by subst h; rfl),
        fun _ h => .inl ((r6.trans c7) ▸ h),
        fun _ h => .inl ((r6s.trans c7s) ▸ h),
        fun e he => (r10 e he).imp (fun h => c5 ▸ h) fun h => .inr (.inr h)⟩
      intro e he
      rcases r9 e he with h | h | h
      · exact .inl (c4 ▸ h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inr h)))
    · split_ifs
      · exact hRVE_of _ (hV _ _ _)
      · exact hid _ rfl
    · split_ifs
      · exact hRI_of _ (hV _ _ _)
      · exact hid _ rfl
      · exact hRVE_of _ (hV _ _ _)
      · exact hid _ rfl
      · exact hLrecv _ rfl
    · split_ifs
      · split
        · exact hRC_of _ (hV _ _ _)
        · exact hid _ rfl
      · exact hid _ rfl
      · exact hLrecv _ rfl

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
      (∃ m, (L.send o tro).1.mark = some m ∧ p = encodeMark m) ∨
      (∃ v, (L.send o tro).1.cand = some v ∧ (L.send o tro).1.mark = some (some v) ∧
        p = encodeMarkSelf) := by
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
      · next v _ =>
        dsimp only at h
        have hp := List.mem_singleton.1 h
        split at hp
        · next w hw =>
          split_ifs at hp with hbe
          · have heq : w = v := encode_inj_iff.1 (by simpa [bytesEqual_eq] using hbe)
            exact .inr ⟨v, heq ▸ hw, rfl, hp⟩
          · exact .inl ⟨some v, rfl, hp⟩
        · exact .inl ⟨some v, rfl, hp⟩
      · split_ifs at h ⊢
        · exact .inl ⟨_, rfl, List.mem_singleton.1 h⟩
        · simp at h

variable [ConsensusValSerial] in
/-- A new candidate and a new mark are sent. -/
theorem _root_.Das.Lock.send_new {o : Option ConsensusVal} {tro : Bool} {L : Lock} :
    (∀ v, (L.send o tro).1.cand = some v → L.cand = some v ∨ encodeCand v ∈ (L.send o tro).2) ∧
    ∀ m, (L.send o tro).1.mark = some m → L.mark = some m ∨ encodeMark m ∈ (L.send o tro).2 ∨
      (∃ v, m = some v ∧ (L.send o tro).1.cand = some v ∧ encodeMarkSelf ∈ (L.send o tro).2) := by
  refine ⟨fun v h => ?_, fun m h => ?_⟩
  · rw [(Lock.send_fields o tro L).2.2.1] at h
    refine Or.imp id (fun h => List.mem_append_left _ h) ?_
    unfold Lock.sendCand at h ⊢
    split at h
    · cases h
      exact .inr (List.mem_singleton_self _)
    · exact .inl h
  · rw [(Lock.send_fields o tro L).2.2.2] at h
    have hc : (L.send o tro).1.cand = (L.sendCand o).1.cand := (Lock.send_fields o tro L).2.2.1
    have h0 : (L.sendCand o).1.mark = L.mark := by rw [Lock.sendCand_fields]
    rw [← h0, hc]
    unfold Lock.send
    dsimp only
    generalize (L.sendCand o).1 = L' at h ⊢
    unfold Lock.sendMark at h ⊢
    split at h
    · exact .inl h
    · split at h
      · next v _ =>
        cases h
        dsimp only
        split
        · next w hw =>
          split_ifs with hbe
          · have heq : w = v := encode_inj_iff.1 (by simpa [bytesEqual_eq] using hbe)
            exact .inr (.inr ⟨v, rfl, heq ▸ hw, List.mem_append_right _ (List.mem_singleton_self _)⟩)
          · exact .inr (.inl (List.mem_append_right _ (List.mem_singleton_self _)))
        · exact .inr (.inl (List.mem_append_right _ (List.mem_singleton_self _)))
      · split_ifs at h ⊢
        · cases h
          exact .inr (.inl (List.mem_append_right _ (List.mem_singleton_self _)))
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
/-- Handling a candidate, mark, or `MarkSelf` of `src` leaves the corresponding record present. -/
theorem handleMsg_lock_rec (src : ℕ) (s : Node) :
    (∀ v, ∃ w, (src, w) ∈ (s.handleMsg (src, encodeCand v)).fast.lock.candMsgs) ∧
    (∀ o, ∃ w, (src, w) ∈ (s.handleMsg (src, encodeMark o)).fast.lock.markMsgs) ∧
    (src ∈ (s.handleMsg (src, encodeMarkSelf)).fast.lock.markSelfMsgs ∧
      ((∃ v, (src, v) ∈ s.fast.lock.candMsgs) →
        ∃ w, (src, w) ∈ (s.handleMsg (src, encodeMarkSelf)).fast.lock.markMsgs)) ∧
    (∀ v, src ∈ s.fast.lock.markSelfMsgs →
      ∃ w, (src, w) ∈ (s.handleMsg (src, encodeCand v)).fast.lock.markMsgs) := by
  have hM : ∀ o (L : Lock), ∃ w, (src, w) ∈ (L.recvMark src o).markMsgs := fun o L => by
    unfold Lock.recvMark
    split_ifs with h
    · rw [inNats_iff] at h
      obtain ⟨⟨a, w⟩, h1, rfl⟩ := List.mem_map.1 h
      exact ⟨w, h1⟩
    · exact ⟨o, List.mem_append_right _ (List.mem_singleton_self _)⟩
  have hR : ∀ (L : Lock), src ∈ L.markSelfMsgs → (∃ v, (src, v) ∈ L.candMsgs) →
      ∃ w, (src, w) ∈ (L.resolveMark src).markMsgs := fun L hs ⟨v, hv⟩ => by
    unfold Lock.resolveMark
    rw [if_pos ((inNats_iff _ _).2 hs)]
    cases hf : L.candMsgs.find? (fun m => decide (m.1 = src)) with
    | none =>
      exact absurd (List.find?_eq_none.1 hf (src, v) hv) (by simp)
    | some p => exact hM (some p.2) L
  have hC : ∀ v (L : Lock), ∃ w, (src, w) ∈ (L.recvCand src v).candMsgs := fun v L => by
    unfold Lock.recvCand
    dsimp only
    rw [(Lock.resolveMark_fields src _).2.2.2.1]
    split_ifs with h
    · rw [inNats_iff] at h
      obtain ⟨⟨a, w⟩, h1, rfl⟩ := List.mem_map.1 h
      exact ⟨w, h1⟩
    · exact ⟨v, List.mem_append_right _ (List.mem_singleton_self _)⟩
  refine ⟨fun v => ?_, fun o => ?_, ⟨?_, fun hc => ?_⟩, fun v hs => ?_⟩
  · have h2 : (s.handleMsg (src, encodeCand v)).fast.lock = s.fast.lock.recvCand src v := by
      have hde := ConsensusValSerial.decode_encode v
      cases hq : ConsensusValSerial.encode v with
      | nil =>
        rw [hq] at hde
        simp [Node.handleMsg, decodeActivated, encodeCand, hq, Fast.recv, Lock.recv, hde]
      | cons c cs =>
        rw [hq] at hde
        simp [Node.handleMsg, decodeActivated, encodeCand, hq, Fast.recv, Lock.recv, hde]
    rw [h2]
    exact hC v _
  · have h2 : (s.handleMsg (src, encodeMark o)).fast.lock = s.fast.lock.recvMark src o := by
      cases o with
      | none => simp [Node.handleMsg, decodeActivated, encodeMark, Fast.recv, Lock.recv]
      | some v =>
        have hde := ConsensusValSerial.decode_encode v
        cases hq : ConsensusValSerial.encode v with
        | nil =>
          rw [hq] at hde
          simp [Node.handleMsg, decodeActivated, encodeMark, hq, Fast.recv, Lock.recv, hde]
        | cons c cs =>
          rw [hq] at hde
          simp [Node.handleMsg, decodeActivated, encodeMark, hq, Fast.recv, Lock.recv, hde]
    rw [h2]
    exact hM o _
  · have h2 : (s.handleMsg (src, encodeMarkSelf)).fast.lock = s.fast.lock.recvMarkSelf src := by
      simp [Node.handleMsg, decodeActivated, encodeMarkSelf, Fast.recv, Lock.recv]
    rw [h2]
    unfold Lock.recvMarkSelf
    dsimp only
    rw [(Lock.resolveMark_fields src _).2.2.2.2.1]
    split_ifs with h
    · exact (inNats_iff _ _).1 h
    · exact List.mem_cons_self
  · have h2 : (s.handleMsg (src, encodeMarkSelf)).fast.lock = s.fast.lock.recvMarkSelf src := by
      simp [Node.handleMsg, decodeActivated, encodeMarkSelf, Fast.recv, Lock.recv]
    rw [h2]
    unfold Lock.recvMarkSelf
    dsimp only
    split_ifs with h
    · exact hR _ ((inNats_iff _ _).1 h) hc
    · exact hR _ List.mem_cons_self hc
  · have h2 : (s.handleMsg (src, encodeCand v)).fast.lock = s.fast.lock.recvCand src v := by
      have hde := ConsensusValSerial.decode_encode v
      cases hq : ConsensusValSerial.encode v with
      | nil =>
        rw [hq] at hde
        simp [Node.handleMsg, decodeActivated, encodeCand, hq, Fast.recv, Lock.recv, hde]
      | cons c cs =>
        rw [hq] at hde
        simp [Node.handleMsg, decodeActivated, encodeCand, hq, Fast.recv, Lock.recv, hde]
    rw [h2]
    unfold Lock.recvCand
    dsimp only
    split_ifs with h
    · rw [inNats_iff] at h
      obtain ⟨⟨a, w⟩, h1, rfl⟩ := List.mem_map.1 h
      exact hR _ hs ⟨w, h1⟩
    · exact hR _ hs ⟨v, List.mem_append_right _ (List.mem_singleton_self _)⟩

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem handleMsg_candEarly_rec (src : ℕ) (s : Node) :
    src ∈ (s.handleMsg (src, encodeCandEarly)).fast.lock.candEarlyMsgs := by
  have h2 : (s.handleMsg (src, encodeCandEarly)).fast =
      ({ s.fast with lock := s.fast.lock.recvCandEarly src }).resolveVoteEarly src := by
    simp [Node.handleMsg, decodeActivated, encodeCandEarly, Fast.recv]
  rw [h2, (Fast.resolveVoteEarly_lock _ _).2.2.2.2.1]
  unfold Lock.recvCandEarly
  split_ifs with h
  · exact (inNats_iff _ _).1 h
  · exact List.mem_cons_self

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem handleMsg_decEarly_rec (src : ℕ) (s : Node) :
    src ∈ (s.handleMsg (src, encodeDecEarly)).fast.lock.candEarlyMsgs ∧
    src ∈ (s.handleMsg (src, encodeDecEarly)).fast.decEarlyMsgs := by
  have h2 : (s.handleMsg (src, encodeDecEarly)).fast =
      ({ s.fast.recvDecEarly src with lock := s.fast.lock.recvCandEarly src }).resolveVoteEarly src := by
    simp [Node.handleMsg, decodeActivated, encodeDecEarly, Fast.recv]
  constructor
  · rw [h2, (Fast.resolveVoteEarly_lock _ _).2.2.2.2.1]
    unfold Lock.recvCandEarly
    split_ifs with h
    · exact (inNats_iff _ _).1 h
    · exact List.mem_cons_self
  · rw [h2, (Fast.resolveVoteEarly_fast _ _).2.2.2.2.2.2.2.2.2]
    change src ∈ (s.fast.recvDecEarly src).decEarlyMsgs
    unfold Fast.recvDecEarly
    split_ifs with h
    · exact (inNats_iff _ _).1 h
    · exact List.mem_cons_self

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem handleMsg_candBallot_rec (src : ℕ) (s : Node) :
    src ∈ (s.handleMsg (src, encodeCandBallot)).fast.lock.candBallotMsgs := by
  have h2 : (s.handleMsg (src, encodeCandBallot)).fast =
      ({ s.fast with lock := s.fast.lock.recvCandBallot src }).resolveConfirm src := by
    simp [Node.handleMsg, decodeActivated, encodeCandBallot, Fast.recv]
  rw [h2, (Fast.resolveConfirm_lock _ _).2.2.2.2.2.1]
  unfold Lock.recvCandBallot
  split_ifs with h
  · exact (inNats_iff _ _).1 h
  · exact List.mem_cons_self

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem handleMsg_candSelf_rec (src : ℕ) (s : Node) :
    src ∈ (s.handleMsg (src, encodeCandSelf)).fast.lock.candSelfMsgs := by
  have h2 : (s.handleMsg (src, encodeCandSelf)).fast =
      ({ s.fast with lock := s.fast.lock.recvCandSelf src }).resolveInput src := by
    simp [Node.handleMsg, decodeActivated, encodeCandSelf, Fast.recv]
  rw [h2, (Fast.resolveInput_lock _ _).2.2.2.2.2.2.1]
  unfold Lock.recvCandSelf
  split_ifs with h
  · exact (inNats_iff _ _).1 h
  · exact List.mem_cons_self

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem handleMsg_earlySelf_rec (src : ℕ) (s : Node) :
    src ∈ (s.handleMsg (src, encodeEarlySelf)).fast.earlySelfMsgs := by
  have h2 : (s.handleMsg (src, encodeEarlySelf)).fast =
      ((s.fast.recvFlush src).recvEarlySelf src).resolveInput src := by
    simp [Node.handleMsg, decodeActivated, encodeEarlySelf, Fast.recv]
  rw [h2, (Fast.resolveInput_fast _ _).2.2.2.2.2.2.2.1]
  unfold Fast.recvEarlySelf
  split_ifs with h
  · exact (inNats_iff _ _).1 h
  · exact List.mem_cons_self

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
  dsimp only
  split_ifs with hm
  · have hlt : listToMask b.1 < 128 := listToMask_lt b.1
    have hnat : (listToMask b.1).toUInt8.toNat = listToMask b.1 := by
      simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt (by omega : listToMask b.1 < 256)]
    have heq : b.1 = maskToList (listToMask b.1) := of_decide_eq_true hm
    simp only [hnat, if_pos hlt, ← heq, if_pos h, ConsensusValSerial.decode_encode, Option.map_some]
  · simp only [show (128 : UInt8).toNat = 128 from rfl, show ¬ (128 < 128) from by omega,
      ite_false, ite_true, Serialize.decodeNat_encodeNat, Option.bind_some, if_pos h,
      decodeNats_encodeNats, ConsensusValSerial.decode_encode, Option.map_some]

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
      (G.recvBallot src b).stateMsgs = G.stateMsgs ∧ (G.recvBallot src b).confirmMsgs = G.confirmMsgs ∧
      G.ballotMsgs ⊆ (G.recvBallot src b).ballotMsgs ∧
      ∀ e ∈ (G.recvBallot src b).ballotMsgs, e ∈ G.ballotMsgs ∨ e = (src, b)) ∧
    (∀ o, (G.recvState src o).ballot = G.ballot ∧ (G.recvState src o).state = G.state ∧
      (G.recvState src o).ballotMsgs = G.ballotMsgs ∧ (G.recvState src o).confirmMsgs = G.confirmMsgs ∧
      G.stateMsgs ⊆ (G.recvState src o).stateMsgs ∧
      ∀ e ∈ (G.recvState src o).stateMsgs, e ∈ G.stateMsgs ∨ e = (src, o)) ∧
    ((G.recvConfirm src).ballot = G.ballot ∧ (G.recvConfirm src).state = G.state ∧
      (G.recvConfirm src).ballotMsgs = G.ballotMsgs ∧ (G.recvConfirm src).stateMsgs = G.stateMsgs ∧
      G.confirmMsgs ⊆ (G.recvConfirm src).confirmMsgs ∧
      ∀ x ∈ (G.recvConfirm src).confirmMsgs, x ∈ G.confirmMsgs ∨ x = src) := by
  refine ⟨fun b => ?_, fun o => ?_, ?_⟩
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
  · unfold Group.recvConfirm
    split_ifs
    · exact ⟨rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h⟩
    · exact ⟨rfl, rfl, rfl, rfl, List.subset_cons_self _ _, fun _ h => (List.mem_cons.1 h).symm⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
@[simp] theorem _root_.Das.Group.recvBallot_compact (src : ℕ) (b : Ballot) (G : Group) :
    (G.recvBallot src b).castEarlyMsgs = G.castEarlyMsgs ∧
      (G.recvBallot src b).castSelfMsgs = G.castSelfMsgs := by
  unfold Group.recvBallot; split_ifs <;> exact ⟨rfl, rfl⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
@[simp] theorem _root_.Das.Group.recvState_compact (src : ℕ) (o : Option Ballot) (G : Group) :
    (G.recvState src o).castEarlyMsgs = G.castEarlyMsgs ∧
      (G.recvState src o).castSelfMsgs = G.castSelfMsgs := by
  unfold Group.recvState; split_ifs <;> exact ⟨rfl, rfl⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
@[simp] theorem _root_.Das.Group.recvConfirm_compact (src : ℕ) (G : Group) :
    (G.recvConfirm src).castEarlyMsgs = G.castEarlyMsgs ∧
      (G.recvConfirm src).castSelfMsgs = G.castSelfMsgs := by
  unfold Group.recvConfirm; split_ifs <;> exact ⟨rfl, rfl⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Group.recvCastEarly_fields (src : ℕ) (S : List ℕ) (G : Group) :
    (G.recvCastEarly src S).ballot = G.ballot ∧ (G.recvCastEarly src S).state = G.state ∧
      (G.recvCastEarly src S).ballotMsgs = G.ballotMsgs ∧
      (G.recvCastEarly src S).stateMsgs = G.stateMsgs ∧
      (G.recvCastEarly src S).confirmMsgs = G.confirmMsgs ∧
      (G.recvCastEarly src S).castSelfMsgs = G.castSelfMsgs ∧
      G.castEarlyMsgs ⊆ (G.recvCastEarly src S).castEarlyMsgs ∧
      ∀ e ∈ (G.recvCastEarly src S).castEarlyMsgs, e ∈ G.castEarlyMsgs ∨ e = (src, S) := by
  unfold Group.recvCastEarly
  split_ifs
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, List.subset_append_left _ _, fun _ h =>
      (List.mem_append.1 h).imp id List.mem_singleton.1⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Group.recvCastSelf_fields (src : ℕ) (S : List ℕ) (G : Group) :
    (G.recvCastSelf src S).ballot = G.ballot ∧ (G.recvCastSelf src S).state = G.state ∧
      (G.recvCastSelf src S).ballotMsgs = G.ballotMsgs ∧
      (G.recvCastSelf src S).stateMsgs = G.stateMsgs ∧
      (G.recvCastSelf src S).confirmMsgs = G.confirmMsgs ∧
      (G.recvCastSelf src S).castEarlyMsgs = G.castEarlyMsgs ∧
      G.castSelfMsgs ⊆ (G.recvCastSelf src S).castSelfMsgs ∧
      ∀ e ∈ (G.recvCastSelf src S).castSelfMsgs, e ∈ G.castSelfMsgs ∨ e = (src, S) := by
  unfold Group.recvCastSelf
  split_ifs
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, List.subset_append_left _ _, fun _ h =>
      (List.mem_append.1 h).imp id List.mem_singleton.1⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.resolveConfirm_grp (src : ℕ) (F : Fast) :
    (F.resolveConfirm src).grp.ballot = F.grp.ballot ∧
    (F.resolveConfirm src).grp.state = F.grp.state ∧
    (F.resolveConfirm src).grp.ballotMsgs = F.grp.ballotMsgs ∧
    (F.resolveConfirm src).grp.confirmMsgs = F.grp.confirmMsgs ∧
    (F.resolveConfirm src).grp.castEarlyMsgs = F.grp.castEarlyMsgs ∧
    (F.resolveConfirm src).grp.castSelfMsgs = F.grp.castSelfMsgs ∧
    F.grp.stateMsgs ⊆ (F.resolveConfirm src).grp.stateMsgs ∧
    ∀ e ∈ (F.resolveConfirm src).grp.stateMsgs, e ∈ F.grp.stateMsgs ∨
      (e.1 = src ∧ src ∈ F.grp.confirmMsgs ∧ ∃ b, (src, b) ∈ F.grp.ballotMsgs ∧ e.2 = some b) := by
  unfold Fast.resolveConfirm
  cases hm : F.grp.ballotMsgs.find? (fun m => decide (m.1 = src)) with
  | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h⟩
  | some p =>
    dsimp only
    have hmem := List.mem_of_find?_eq_some hm
    have hsrc : p.1 = src := by simpa using List.find?_some hm
    split_ifs with hs
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (Group.recv_fields src F.grp).2.1 (some p.2)
      have hcmp := Group.recvState_compact src (some p.2) F.grp
      refine ⟨h1, h2, h3, h4, hcmp.1, hcmp.2, h5, fun e he => (h6 e he).imp id fun h => ?_⟩
      rw [h]
      exact ⟨rfl, (inNats_iff _ _).1 hs, p.2, hsrc ▸ hmem, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.resolveVoteEarly_grp (src : ℕ) (F : Fast) :
    (F.resolveVoteEarly src).grp.ballot = F.grp.ballot ∧
    (F.resolveVoteEarly src).grp.state = F.grp.state ∧
    (F.resolveVoteEarly src).grp.confirmMsgs = F.grp.confirmMsgs ∧
    (F.resolveVoteEarly src).grp.castEarlyMsgs = F.grp.castEarlyMsgs ∧
    (F.resolveVoteEarly src).grp.castSelfMsgs = F.grp.castSelfMsgs ∧
    F.grp.ballotMsgs ⊆ (F.resolveVoteEarly src).grp.ballotMsgs ∧
    F.grp.stateMsgs ⊆ (F.resolveVoteEarly src).grp.stateMsgs ∧
    (∀ e ∈ (F.resolveVoteEarly src).grp.ballotMsgs, e ∈ F.grp.ballotMsgs ∨
      (e.1 = src ∧ ∃ S v, (src, S) ∈ F.grp.castEarlyMsgs ∧ (src, v) ∈ F.earlyMsgs ∧ e.2 = (S, v))) ∧
    (∀ e ∈ (F.resolveVoteEarly src).grp.stateMsgs, e ∈ F.grp.stateMsgs ∨
      (e.1 = src ∧ src ∈ F.grp.confirmMsgs ∧
        ∃ b, (src, b) ∈ (F.resolveVoteEarly src).grp.ballotMsgs ∧ e.2 = some b)) := by
  unfold Fast.resolveVoteEarly
  cases hf : F.earlyMsgs.find? (fun m => decide (m.1 = src)) with
  | none =>
    exact ⟨rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, List.Subset.refl _,
      fun _ h => .inl h, fun _ h => .inl h⟩
  | some p =>
    dsimp only
    have hpair : (src, p.2) ∈ F.earlyMsgs := by
      have h1 : p.1 = src := by simpa using List.find?_some hf
      exact h1 ▸ List.mem_of_find?_eq_some hf
    set F1 : Fast := if inNats src F.voteEarlyMsgs then F.recvVote src (some p.2) else F
    have hF1g : F1.grp = F.grp := by
      dsimp only [F1]; split_ifs
      · unfold Fast.recvVote; split_ifs <;> rfl
      · rfl
    set L1 : Lock := if inNats src F1.lock.candEarlyMsgs then F1.lock.recvCand src p.2 else F1.lock
    set F2 : Fast := { F1 with lock := L1 }
    have hF2g : F2.grp = F.grp := hF1g
    cases hc : F2.grp.castEarlyMsgs.find? (fun m => decide (m.1 = src)) with
    | none =>
      rw [hF2g]
      exact ⟨rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, List.Subset.refl _,
        fun _ h => .inl h, fun _ h => .inl h⟩
    | some q =>
      rcases q with ⟨a, S⟩
      dsimp only
      have hqce : (src, S) ∈ F.grp.castEarlyMsgs := by
        have h1 : a = src := by simpa using List.find?_some hc
        rw [← hF2g]
        exact h1 ▸ List.mem_of_find?_eq_some hc
      set F3 : Fast := { F2 with grp := F2.grp.recvBallot src (S, p.2) }
      obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := Fast.resolveConfirm_grp src F3
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := (Group.recv_fields src F2.grp).1 (S, p.2)
      have hcmp := Group.recvBallot_compact src (S, p.2) F2.grp
      refine ⟨r1.trans (g1.trans (congrArg Group.ballot hF2g)),
        r2.trans (g2.trans (congrArg Group.state hF2g)),
        r4.trans (g4.trans (congrArg Group.confirmMsgs hF2g)),
        r5.trans (hcmp.1.trans (congrArg Group.castEarlyMsgs hF2g)),
        r6.trans (hcmp.2.trans (congrArg Group.castSelfMsgs hF2g)),
        by rw [r3]; exact hF2g ▸ g5, by rw [← hF2g, ← g3]; exact r7, ?_, ?_⟩
      · intro e he
        rw [r3] at he
        rcases g6 e he with h | rfl
        · exact .inl (hF2g ▸ h)
        · exact .inr ⟨rfl, S, p.2, hqce, hpair, rfl⟩
      · intro e he
        rcases r8 e he with h | ⟨h1, h2, b, hb, h3⟩
        · exact .inl (hF2g ▸ g3 ▸ h)
        · exact .inr ⟨h1, hF2g ▸ g4 ▸ h2, b, r3.symm ▸ hb, h3⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.recvEarly_grp (src : ℕ) (v : ConsensusVal) (F : Fast) :
    (F.recvEarly src v).grp.ballot = F.grp.ballot ∧
    (F.recvEarly src v).grp.state = F.grp.state ∧
    (F.recvEarly src v).grp.confirmMsgs = F.grp.confirmMsgs ∧
    (F.recvEarly src v).grp.castEarlyMsgs = F.grp.castEarlyMsgs ∧
    (F.recvEarly src v).grp.castSelfMsgs = F.grp.castSelfMsgs ∧
    F.grp.ballotMsgs ⊆ (F.recvEarly src v).grp.ballotMsgs ∧
    F.grp.stateMsgs ⊆ (F.recvEarly src v).grp.stateMsgs ∧
    (∀ e ∈ (F.recvEarly src v).grp.ballotMsgs, e ∈ F.grp.ballotMsgs ∨
      (e.1 = src ∧ ∃ S w, (src, S) ∈ F.grp.castEarlyMsgs ∧
        (src, w) ∈ (F.recvEarly src v).earlyMsgs ∧ e.2 = (S, w))) ∧
    (∀ e ∈ (F.recvEarly src v).grp.stateMsgs, e ∈ F.grp.stateMsgs ∨
      (e.1 = src ∧ src ∈ F.grp.confirmMsgs ∧
        ∃ b, (src, b) ∈ (F.recvEarly src v).grp.ballotMsgs ∧ e.2 = some b)) := by
  unfold Fast.recvEarly; dsimp only
  have hfl : (F.recvFlush src).grp = F.grp := (Fast.recvFlush_fields src F).2.2.2.2.2.2.2.1
  split_ifs
  · obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := Fast.resolveVoteEarly_grp src (F.recvFlush src)
    have hrf := (Fast.resolveVoteEarly_fast src (F.recvFlush src)).2.2.2.2.1
    rw [hfl] at r1 r2 r3 r4 r5 r6 r7 r8 r9
    exact ⟨r1, r2, r3, r4, r5, r6, r7, fun e he => (r8 e he).imp id fun ⟨h1, S, w, hS, hw, h2⟩ =>
      ⟨h1, S, w, hS, hrf.symm ▸ hw, h2⟩, r9⟩
  · set F2 : Fast := { F.recvFlush src with earlyMsgs := (F.recvFlush src).earlyMsgs ++ [(src, v)] }
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := Fast.resolveVoteEarly_grp src F2
    have hrf := (Fast.resolveVoteEarly_fast src F2).2.2.2.2.1
    have hF2g : F2.grp = F.grp := hfl
    rw [hF2g] at r1 r2 r3 r4 r5 r6 r7 r8 r9
    exact ⟨r1, r2, r3, r4, r5, r6, r7, fun e he => (r8 e he).imp id fun ⟨h1, S, w, hS, hw, h2⟩ =>
      ⟨h1, S, w, hS, hrf.symm ▸ hw, h2⟩, r9⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.resolveInput_grp (src : ℕ) (F : Fast) :
    (F.resolveInput src).grp.ballot = F.grp.ballot ∧
    (F.resolveInput src).grp.state = F.grp.state ∧
    (F.resolveInput src).grp.confirmMsgs = F.grp.confirmMsgs ∧
    (F.resolveInput src).grp.castEarlyMsgs = F.grp.castEarlyMsgs ∧
    (F.resolveInput src).grp.castSelfMsgs = F.grp.castSelfMsgs ∧
    F.grp.ballotMsgs ⊆ (F.resolveInput src).grp.ballotMsgs ∧
    F.grp.stateMsgs ⊆ (F.resolveInput src).grp.stateMsgs ∧
    (∀ e ∈ (F.resolveInput src).grp.ballotMsgs, e ∈ F.grp.ballotMsgs ∨
      (e.1 = src ∧ ∃ S v, (src, S) ∈ F.grp.castEarlyMsgs ∧
        (src, v) ∈ (F.resolveInput src).earlyMsgs ∧ e.2 = (S, v)) ∨
      (e.1 = src ∧ ∃ S v, (src, S) ∈ F.grp.castSelfMsgs ∧ (src, v) ∈ F.inMsgs ∧ e.2 = (S, v))) ∧
    (∀ e ∈ (F.resolveInput src).grp.stateMsgs, e ∈ F.grp.stateMsgs ∨
      (e.1 = src ∧ src ∈ F.grp.confirmMsgs ∧
        ∃ b, (src, b) ∈ (F.resolveInput src).grp.ballotMsgs ∧ e.2 = some b)) := by
  unfold Fast.resolveInput
  cases hi : F.inMsgs.find? (fun m => decide (m.1 = src)) with
  | none =>
    exact ⟨rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, List.Subset.refl _,
      fun _ h => .inl h, fun _ h => .inl h⟩
  | some pv =>
    dsimp only
    have hvin : (src, pv.2) ∈ F.inMsgs := by
      have h1 : pv.1 = src := by simpa using List.find?_some hi
      exact h1 ▸ List.mem_of_find?_eq_some hi
    set F1 : Fast := if inNats src F.earlySelfMsgs then F.recvEarly src pv.2 else F
    have hF1 : F1.grp.ballot = F.grp.ballot ∧ F1.grp.state = F.grp.state ∧
        F1.grp.confirmMsgs = F.grp.confirmMsgs ∧ F1.grp.castEarlyMsgs = F.grp.castEarlyMsgs ∧
        F1.grp.castSelfMsgs = F.grp.castSelfMsgs ∧
        F.grp.ballotMsgs ⊆ F1.grp.ballotMsgs ∧ F.grp.stateMsgs ⊆ F1.grp.stateMsgs ∧
        (∀ e ∈ F1.grp.ballotMsgs, e ∈ F.grp.ballotMsgs ∨
          (e.1 = src ∧ ∃ S w, (src, S) ∈ F.grp.castEarlyMsgs ∧ (src, w) ∈ F1.earlyMsgs ∧ e.2 = (S, w))) ∧
        (∀ e ∈ F1.grp.stateMsgs, e ∈ F.grp.stateMsgs ∨
          (e.1 = src ∧ src ∈ F.grp.confirmMsgs ∧ ∃ b, (src, b) ∈ F1.grp.ballotMsgs ∧ e.2 = some b)) := by
      dsimp only [F1]
      split_ifs
      · exact Fast.recvEarly_grp src pv.2 F
      · exact ⟨rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, List.Subset.refl _,
          fun _ h => .inl h, fun _ h => .inl h⟩
    set L1 : Lock := if inNats src F1.lock.candSelfMsgs then F1.lock.recvCand src pv.2 else F1.lock
    set F2 : Fast := { F1 with lock := L1 }
    cases hs : F2.grp.castSelfMsgs.find? (fun m => decide (m.1 = src)) with
    | none =>
      refine ⟨hF1.1, hF1.2.1, hF1.2.2.1, hF1.2.2.2.1, hF1.2.2.2.2.1,
        hF1.2.2.2.2.2.1, hF1.2.2.2.2.2.2.1, ?_, hF1.2.2.2.2.2.2.2.2⟩
      intro e he
      rcases hF1.2.2.2.2.2.2.2.1 e he with h | h
      · exact .inl h
      · exact .inr (.inl h)
    | some pS =>
      dsimp only
      have hScs : (src, pS.2) ∈ F.grp.castSelfMsgs := by
        have h1 : pS.1 = src := by simpa using List.find?_some hs
        rw [← hF1.2.2.2.2.1]
        exact h1 ▸ List.mem_of_find?_eq_some hs
      set F3 : Fast := { F2 with grp := F2.grp.recvBallot src (pS.2, pv.2) }
      obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := Fast.resolveConfirm_grp src F3
      have hrf := Fast.resolveConfirm_fields src F3
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := (Group.recv_fields src F1.grp).1 (pS.2, pv.2)
      have hcmp := Group.recvBallot_compact src (pS.2, pv.2) F1.grp
      refine ⟨r1.trans (g1.trans hF1.1), r2.trans (g2.trans hF1.2.1),
        r4.trans (g4.trans hF1.2.2.1), r5.trans (hcmp.1.trans hF1.2.2.2.1),
        r6.trans (hcmp.2.trans hF1.2.2.2.2.1),
        List.Subset.trans hF1.2.2.2.2.2.1 (r3 ▸ g5),
        List.Subset.trans hF1.2.2.2.2.2.2.1 (g3 ▸ r7), ?_, ?_⟩
      · intro e he
        rw [r3] at he
        rcases g6 e he with h | rfl
        · rcases hF1.2.2.2.2.2.2.2.1 e h with h | ⟨h1, S, w, hS, hw, h2⟩
          · exact .inl h
          · exact .inr (.inl ⟨h1, S, w, hS, hrf.2.2.2.2.2.1.symm ▸ hw, h2⟩)
        · exact .inr (.inr ⟨rfl, pS.2, pv.2, hScs, hvin, rfl⟩)
      · intro e he
        rcases r8 e he with h | ⟨h1, h2, b, hb, h3⟩
        · rcases hF1.2.2.2.2.2.2.2.2 e (g3 ▸ h) with h | ⟨h1, h2, b, hb, h3⟩
          · exact .inl h
          · exact .inr ⟨h1, h2, b, r3.symm ▸ g5 hb, h3⟩
        · exact .inr ⟨h1, hF1.2.2.1 ▸ g4 ▸ h2, b, r3.symm ▸ hb, h3⟩

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Handling a message preserves group decisions and expands group message tables cleanly. -/
theorem handleMsg_grp (msg : Message) (s : Node) :
    (s.handleMsg msg).fast.grp.ballot = s.fast.grp.ballot ∧
    (s.handleMsg msg).fast.grp.state = s.fast.grp.state ∧
    s.fast.grp.ballotMsgs ⊆ (s.handleMsg msg).fast.grp.ballotMsgs ∧
    s.fast.grp.stateMsgs ⊆ (s.handleMsg msg).fast.grp.stateMsgs ∧
    s.fast.grp.confirmMsgs ⊆ (s.handleMsg msg).fast.grp.confirmMsgs ∧
    s.fast.grp.castEarlyMsgs ⊆ (s.handleMsg msg).fast.grp.castEarlyMsgs ∧
    s.fast.grp.castSelfMsgs ⊆ (s.handleMsg msg).fast.grp.castSelfMsgs ∧
    (∀ e ∈ (s.handleMsg msg).fast.grp.ballotMsgs, e ∈ s.fast.grp.ballotMsgs ∨
      (∃ q b, msg = (e.1, 8 :: q) ∧ decodeBallot participants.length q = some b ∧ e.2 = b) ∨
      (∃ (b0 c : UInt8) (cs : ByteString) (v : ConsensusVal),
        msg = (e.1, b0 :: c :: cs) ∧ 26 ≤ b0.toNat ∧ b0.toNat < 154 ∧
        ConsensusValSerial.decode (c :: cs) = some v ∧ e.2 = (maskToList (b0.toNat - 26), v)) ∨
      (e.1 = msg.1 ∧ ∃ S v, (msg.1, S) ∈ (s.handleMsg msg).fast.grp.castEarlyMsgs ∧
        (msg.1, v) ∈ (s.handleMsg msg).fast.earlyMsgs ∧ e.2 = (S, v)) ∨
      (e.1 = msg.1 ∧ ∃ S v, (msg.1, S) ∈ (s.handleMsg msg).fast.grp.castSelfMsgs ∧
        (msg.1, v) ∈ (s.handleMsg msg).fast.inMsgs ∧ e.2 = (S, v))) ∧
    (∀ x ∈ (s.handleMsg msg).fast.grp.confirmMsgs, x ∈ s.fast.grp.confirmMsgs ∨
      msg = (x, [])) ∧
    (∀ e ∈ (s.handleMsg msg).fast.grp.castEarlyMsgs, e ∈ s.fast.grp.castEarlyMsgs ∨
      (∃ b0 : UInt8, msg = (e.1, [18, b0]) ∧ b0.toNat < 128 ∧ e.2 = maskToList b0.toNat) ∨
      (∃ b0 : UInt8, msg = (e.1, [b0]) ∧ 154 ≤ b0.toNat ∧ b0.toNat < 218 ∧
        e.2 = maskToList (2 * (b0.toNat - 154) + 1))) ∧
    (∀ e ∈ (s.handleMsg msg).fast.grp.castSelfMsgs, e ∈ s.fast.grp.castSelfMsgs ∨
      ∃ b0 : UInt8, msg = (e.1, [b0]) ∧ 26 ≤ b0.toNat ∧ b0.toNat < 154 ∧
        e.2 = maskToList (b0.toNat - 26)) ∧
    (∀ e ∈ (s.handleMsg msg).fast.grp.stateMsgs, e ∈ s.fast.grp.stateMsgs ∨
      (msg = (e.1, [9]) ∧ e.2 = none) ∨
      (∃ q b, msg = (e.1, 10 :: q) ∧ decodeBallot participants.length q = some b ∧ e.2 = some b) ∨
      (e.1 = msg.1 ∧ msg.1 ∈ (s.handleMsg msg).fast.grp.confirmMsgs ∧
        ∃ b, (msg.1, b) ∈ (s.handleMsg msg).fast.grp.ballotMsgs ∧ e.2 = some b)) := by
  have hV : ∀ (src : ℕ) (o : Option ConsensusVal) (F : Fast),
      (F.recvVote src o).grp = F.grp := fun src o F => by
    unfold Fast.recvVote; split_ifs <;> rfl
  have hI : ∀ (src : ℕ) (v : ConsensusVal) (F : Fast),
      (F.recvInput src v).grp = F.grp := fun src v F => by
    unfold Fast.recvInput; split_ifs <;> rfl
  have hid : ∀ (F : Fast), F.grp = s.fast.grp →
      F.grp.ballot = s.fast.grp.ballot ∧ F.grp.state = s.fast.grp.state ∧
      s.fast.grp.ballotMsgs ⊆ F.grp.ballotMsgs ∧ s.fast.grp.stateMsgs ⊆ F.grp.stateMsgs ∧
      s.fast.grp.confirmMsgs ⊆ F.grp.confirmMsgs ∧
      s.fast.grp.castEarlyMsgs ⊆ F.grp.castEarlyMsgs ∧
      s.fast.grp.castSelfMsgs ⊆ F.grp.castSelfMsgs ∧
      (∀ e ∈ F.grp.ballotMsgs, e ∈ s.fast.grp.ballotMsgs ∨
        (∃ q b, msg = (e.1, 8 :: q) ∧ decodeBallot participants.length q = some b ∧ e.2 = b) ∨
        (∃ (b0 c : UInt8) (cs : ByteString) (v : ConsensusVal),
          msg = (e.1, b0 :: c :: cs) ∧ 26 ≤ b0.toNat ∧ b0.toNat < 154 ∧
          ConsensusValSerial.decode (c :: cs) = some v ∧ e.2 = (maskToList (b0.toNat - 26), v)) ∨
        (e.1 = msg.1 ∧ ∃ S v, (msg.1, S) ∈ F.grp.castEarlyMsgs ∧ (msg.1, v) ∈ F.earlyMsgs ∧ e.2 = (S, v)) ∨
        (e.1 = msg.1 ∧ ∃ S v, (msg.1, S) ∈ F.grp.castSelfMsgs ∧ (msg.1, v) ∈ F.inMsgs ∧ e.2 = (S, v))) ∧
      (∀ x ∈ F.grp.confirmMsgs, x ∈ s.fast.grp.confirmMsgs ∨ msg = (x, [])) ∧
      (∀ e ∈ F.grp.castEarlyMsgs, e ∈ s.fast.grp.castEarlyMsgs ∨
        (∃ b0 : UInt8, msg = (e.1, [18, b0]) ∧ b0.toNat < 128 ∧ e.2 = maskToList b0.toNat) ∨
        (∃ b0 : UInt8, msg = (e.1, [b0]) ∧ 154 ≤ b0.toNat ∧ b0.toNat < 218 ∧
          e.2 = maskToList (2 * (b0.toNat - 154) + 1))) ∧
      (∀ e ∈ F.grp.castSelfMsgs, e ∈ s.fast.grp.castSelfMsgs ∨
        ∃ b0 : UInt8, msg = (e.1, [b0]) ∧ 26 ≤ b0.toNat ∧ b0.toNat < 154 ∧
          e.2 = maskToList (b0.toNat - 26)) ∧
      (∀ e ∈ F.grp.stateMsgs, e ∈ s.fast.grp.stateMsgs ∨
        (msg = (e.1, [9]) ∧ e.2 = none) ∨
        (∃ q b, msg = (e.1, 10 :: q) ∧ decodeBallot participants.length q = some b ∧ e.2 = some b) ∨
        (e.1 = msg.1 ∧ msg.1 ∈ F.grp.confirmMsgs ∧
          ∃ b, (msg.1, b) ∈ F.grp.ballotMsgs ∧ e.2 = some b)) := by
    intro F hG; rw [hG]
    exact ⟨rfl, rfl, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _,
      List.Subset.refl _, List.Subset.refl _, fun _ h => .inl h, fun _ h => .inl h,
      fun _ h => .inl h, fun _ h => .inl h, fun _ h => .inl h⟩
  have hRI_of : ∀ (F : Fast), F.grp = s.fast.grp →
      (F.resolveInput msg.1).grp.ballot = s.fast.grp.ballot ∧
      (F.resolveInput msg.1).grp.state = s.fast.grp.state ∧
      s.fast.grp.ballotMsgs ⊆ (F.resolveInput msg.1).grp.ballotMsgs ∧
      s.fast.grp.stateMsgs ⊆ (F.resolveInput msg.1).grp.stateMsgs ∧
      s.fast.grp.confirmMsgs ⊆ (F.resolveInput msg.1).grp.confirmMsgs ∧
      s.fast.grp.castEarlyMsgs ⊆ (F.resolveInput msg.1).grp.castEarlyMsgs ∧
      s.fast.grp.castSelfMsgs ⊆ (F.resolveInput msg.1).grp.castSelfMsgs ∧
      (∀ e ∈ (F.resolveInput msg.1).grp.ballotMsgs, e ∈ s.fast.grp.ballotMsgs ∨
        (∃ q b, msg = (e.1, 8 :: q) ∧ decodeBallot participants.length q = some b ∧ e.2 = b) ∨
        (∃ (b0 c : UInt8) (cs : ByteString) (v : ConsensusVal),
          msg = (e.1, b0 :: c :: cs) ∧ 26 ≤ b0.toNat ∧ b0.toNat < 154 ∧
          ConsensusValSerial.decode (c :: cs) = some v ∧ e.2 = (maskToList (b0.toNat - 26), v)) ∨
        (e.1 = msg.1 ∧ ∃ S v, (msg.1, S) ∈ (F.resolveInput msg.1).grp.castEarlyMsgs ∧
          (msg.1, v) ∈ (F.resolveInput msg.1).earlyMsgs ∧ e.2 = (S, v)) ∨
        (e.1 = msg.1 ∧ ∃ S v, (msg.1, S) ∈ (F.resolveInput msg.1).grp.castSelfMsgs ∧
          (msg.1, v) ∈ (F.resolveInput msg.1).inMsgs ∧ e.2 = (S, v))) ∧
      (∀ x ∈ (F.resolveInput msg.1).grp.confirmMsgs, x ∈ s.fast.grp.confirmMsgs ∨ msg = (x, [])) ∧
      (∀ e ∈ (F.resolveInput msg.1).grp.castEarlyMsgs, e ∈ s.fast.grp.castEarlyMsgs ∨
        (∃ b0 : UInt8, msg = (e.1, [18, b0]) ∧ b0.toNat < 128 ∧ e.2 = maskToList b0.toNat) ∨
        (∃ b0 : UInt8, msg = (e.1, [b0]) ∧ 154 ≤ b0.toNat ∧ b0.toNat < 218 ∧
          e.2 = maskToList (2 * (b0.toNat - 154) + 1))) ∧
      (∀ e ∈ (F.resolveInput msg.1).grp.castSelfMsgs, e ∈ s.fast.grp.castSelfMsgs ∨
        ∃ b0 : UInt8, msg = (e.1, [b0]) ∧ 26 ≤ b0.toNat ∧ b0.toNat < 154 ∧
          e.2 = maskToList (b0.toNat - 26)) ∧
      (∀ e ∈ (F.resolveInput msg.1).grp.stateMsgs, e ∈ s.fast.grp.stateMsgs ∨
        (msg = (e.1, [9]) ∧ e.2 = none) ∨
        (∃ q b, msg = (e.1, 10 :: q) ∧ decodeBallot participants.length q = some b ∧ e.2 = some b) ∨
        (e.1 = msg.1 ∧ msg.1 ∈ (F.resolveInput msg.1).grp.confirmMsgs ∧
          ∃ b, (msg.1, b) ∈ (F.resolveInput msg.1).grp.ballotMsgs ∧ e.2 = some b)) := by
    intro F hG
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := Fast.resolveInput_grp msg.1 F
    have hrf := Fast.resolveInput_fast msg.1 F
    rw [hG] at r1 r2 r3 r4 r5 r6 r7 r8 r9
    refine ⟨r1, r2, r6, r7, r3 ▸ List.Subset.refl _, r4 ▸ List.Subset.refl _, r5 ▸ List.Subset.refl _,
      ?_, fun _ h => .inl (r3 ▸ h), fun _ h => .inl (r4 ▸ h), fun _ h => .inl (r5 ▸ h), ?_⟩
    · intro e he
      rcases r8 e he with h | ⟨h1, S, v, hS, hv, h2⟩ | ⟨h1, S, v, hS, hv, h2⟩
      · exact .inl h
      · exact .inr (.inr (.inr (.inl ⟨h1, S, v, r4.symm ▸ hS, hv, h2⟩)))
      · exact .inr (.inr (.inr (.inr ⟨h1, S, v, r5.symm ▸ hS, hrf.1.symm ▸ hv, h2⟩)))
    · intro e he
      rcases r9 e he with h | ⟨h1, h2, b, hb, h3⟩
      · exact .inl h
      · exact .inr (.inr (.inr ⟨h1, r3.symm ▸ h2, b, hb, h3⟩))
  have hRVE_of : ∀ (F : Fast), F.grp = s.fast.grp →
      (F.resolveVoteEarly msg.1).grp.ballot = s.fast.grp.ballot ∧
      (F.resolveVoteEarly msg.1).grp.state = s.fast.grp.state ∧
      s.fast.grp.ballotMsgs ⊆ (F.resolveVoteEarly msg.1).grp.ballotMsgs ∧
      s.fast.grp.stateMsgs ⊆ (F.resolveVoteEarly msg.1).grp.stateMsgs ∧
      s.fast.grp.confirmMsgs ⊆ (F.resolveVoteEarly msg.1).grp.confirmMsgs ∧
      s.fast.grp.castEarlyMsgs ⊆ (F.resolveVoteEarly msg.1).grp.castEarlyMsgs ∧
      s.fast.grp.castSelfMsgs ⊆ (F.resolveVoteEarly msg.1).grp.castSelfMsgs ∧
      (∀ e ∈ (F.resolveVoteEarly msg.1).grp.ballotMsgs, e ∈ s.fast.grp.ballotMsgs ∨
        (∃ q b, msg = (e.1, 8 :: q) ∧ decodeBallot participants.length q = some b ∧ e.2 = b) ∨
        (∃ (b0 c : UInt8) (cs : ByteString) (v : ConsensusVal),
          msg = (e.1, b0 :: c :: cs) ∧ 26 ≤ b0.toNat ∧ b0.toNat < 154 ∧
          ConsensusValSerial.decode (c :: cs) = some v ∧ e.2 = (maskToList (b0.toNat - 26), v)) ∨
        (e.1 = msg.1 ∧ ∃ S v, (msg.1, S) ∈ (F.resolveVoteEarly msg.1).grp.castEarlyMsgs ∧
          (msg.1, v) ∈ (F.resolveVoteEarly msg.1).earlyMsgs ∧ e.2 = (S, v)) ∨
        (e.1 = msg.1 ∧ ∃ S v, (msg.1, S) ∈ (F.resolveVoteEarly msg.1).grp.castSelfMsgs ∧
          (msg.1, v) ∈ (F.resolveVoteEarly msg.1).inMsgs ∧ e.2 = (S, v))) ∧
      (∀ x ∈ (F.resolveVoteEarly msg.1).grp.confirmMsgs, x ∈ s.fast.grp.confirmMsgs ∨ msg = (x, [])) ∧
      (∀ e ∈ (F.resolveVoteEarly msg.1).grp.castEarlyMsgs, e ∈ s.fast.grp.castEarlyMsgs ∨
        (∃ b0 : UInt8, msg = (e.1, [18, b0]) ∧ b0.toNat < 128 ∧ e.2 = maskToList b0.toNat) ∨
        (∃ b0 : UInt8, msg = (e.1, [b0]) ∧ 154 ≤ b0.toNat ∧ b0.toNat < 218 ∧
          e.2 = maskToList (2 * (b0.toNat - 154) + 1))) ∧
      (∀ e ∈ (F.resolveVoteEarly msg.1).grp.castSelfMsgs, e ∈ s.fast.grp.castSelfMsgs ∨
        ∃ b0 : UInt8, msg = (e.1, [b0]) ∧ 26 ≤ b0.toNat ∧ b0.toNat < 154 ∧
          e.2 = maskToList (b0.toNat - 26)) ∧
      (∀ e ∈ (F.resolveVoteEarly msg.1).grp.stateMsgs, e ∈ s.fast.grp.stateMsgs ∨
        (msg = (e.1, [9]) ∧ e.2 = none) ∨
        (∃ q b, msg = (e.1, 10 :: q) ∧ decodeBallot participants.length q = some b ∧ e.2 = some b) ∨
        (e.1 = msg.1 ∧ msg.1 ∈ (F.resolveVoteEarly msg.1).grp.confirmMsgs ∧
          ∃ b, (msg.1, b) ∈ (F.resolveVoteEarly msg.1).grp.ballotMsgs ∧ e.2 = some b)) := by
    intro F hG
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := Fast.resolveVoteEarly_grp msg.1 F
    have hrf := Fast.resolveVoteEarly_fast msg.1 F
    rw [hG] at r1 r2 r3 r4 r5 r6 r7 r8 r9
    refine ⟨r1, r2, r6, r7, r3 ▸ List.Subset.refl _, r4 ▸ List.Subset.refl _, r5 ▸ List.Subset.refl _,
      ?_, fun _ h => .inl (r3 ▸ h), fun _ h => .inl (r4 ▸ h), fun _ h => .inl (r5 ▸ h), ?_⟩
    · intro e he
      rcases r8 e he with h | ⟨h1, S, v, hS, hv, h2⟩
      · exact .inl h
      · exact .inr (.inr (.inr (.inl ⟨h1, S, v, r4.symm ▸ hS, hrf.2.2.2.2.1.symm ▸ hv, h2⟩)))
    · intro e he
      rcases r9 e he with h | ⟨h1, h2, b, hb, h3⟩
      · exact .inl h
      · exact .inr (.inr (.inr ⟨h1, r3.symm ▸ h2, b, hb, h3⟩))
  obtain ⟨src, p⟩ := msg
  unfold Node.handleMsg
  split
  · exact hid _ rfl
  · simp only [Fast.recv]
    split
    · split
      · exact hRI_of _ (hI _ _ _)
      · exact hid _ rfl
    · exact hid _ (Fast.recvFlush_fields _ _).2.2.2.2.2.2.2.1
    · exact hid _ (hV _ _ _)
    · split
      · exact hid _ (hV _ _ _)
      · exact hid _ rfl
    · split
      · next b hb =>
        set F1 : Fast := { s.fast.recvVote src none with grp := s.fast.grp.recvBallot src b }
        obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := Fast.resolveConfirm_grp src F1
        obtain ⟨g1, g2, g3, g4, g5, g6⟩ := (Group.recv_fields src s.fast.grp).1 b
        have hcmp := Group.recvBallot_compact src b s.fast.grp
        have hF1g : F1.grp = s.fast.grp.recvBallot src b := rfl
        rw [hF1g] at r1 r2 r3 r4 r5 r6 r7 r8
        refine ⟨r1.trans g1, r2.trans g2, r3 ▸ g5, g3 ▸ r7, r4 ▸ g4 ▸ List.Subset.refl _,
          (r5.trans hcmp.1) ▸ List.Subset.refl _, (r6.trans hcmp.2) ▸ List.Subset.refl _,
          ?_, fun _ h => .inl (by rw [r4, g4] at h; exact h), fun _ h => .inl ((r5.trans hcmp.1) ▸ h),
          fun _ h => .inl ((r6.trans hcmp.2) ▸ h), ?_⟩
        · intro e he
          rw [r3] at he
          rcases g6 e he with h | rfl
          · exact .inl h
          · exact .inr (.inl ⟨_, b, rfl, hb, rfl⟩)
        · intro e he
          rcases r8 e he with h | ⟨h1, h2, c, hc, h3⟩
          · exact .inl (g3 ▸ h)
          · exact .inr (.inr (.inr ⟨h1, r4.symm ▸ h2, c, r3.symm ▸ hc, h3⟩))
      · exact hid _ rfl
    · obtain ⟨g1, g2, g3, g4, g5, g6⟩ := (Group.recv_fields src s.fast.grp).2.1 none
      have hcmp := Group.recvState_compact src none s.fast.grp
      refine ⟨g1, g2, g3 ▸ List.Subset.refl _, g5, g4 ▸ List.Subset.refl _,
        hcmp.1 ▸ List.Subset.refl _, hcmp.2 ▸ List.Subset.refl _,
        fun _ h => .inl (g3 ▸ h), fun _ h => .inl (g4 ▸ h),
        fun _ h => .inl (hcmp.1 ▸ h), fun _ h => .inl (hcmp.2 ▸ h), fun e he => ?_⟩
      rcases g6 e he with h | rfl
      · exact .inl h
      · exact .inr (.inl ⟨rfl, rfl⟩)
    · split
      · next b hb =>
        obtain ⟨g1, g2, g3, g4, g5, g6⟩ := (Group.recv_fields src s.fast.grp).2.1 (some b)
        have hcmp := Group.recvState_compact src (some b) s.fast.grp
        refine ⟨g1, g2, g3 ▸ List.Subset.refl _, g5, g4 ▸ List.Subset.refl _,
          hcmp.1 ▸ List.Subset.refl _, hcmp.2 ▸ List.Subset.refl _,
          fun _ h => .inl (g3 ▸ h), fun _ h => .inl (g4 ▸ h),
          fun _ h => .inl (hcmp.1 ▸ h), fun _ h => .inl (hcmp.2 ▸ h), fun e he => ?_⟩
        rcases g6 e he with h | rfl
        · exact .inl h
        · exact .inr (.inr (.inl ⟨_, b, rfl, hb, rfl⟩))
      · exact hid _ rfl
    · set F1 : Fast := { s.fast with grp := s.fast.grp.recvConfirm src }
      obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := Fast.resolveConfirm_grp src F1
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := (Group.recv_fields src s.fast.grp).2.2
      have hcmp := Group.recvConfirm_compact src s.fast.grp
      have hF1g : F1.grp = s.fast.grp.recvConfirm src := rfl
      rw [hF1g] at r1 r2 r3 r4 r5 r6 r7 r8
      refine ⟨r1.trans g1, r2.trans g2, r3 ▸ g3 ▸ List.Subset.refl _, g4 ▸ r7, r4 ▸ g5,
        (r5.trans hcmp.1) ▸ List.Subset.refl _, (r6.trans hcmp.2) ▸ List.Subset.refl _,
        fun _ h => .inl (by rw [r3, g3] at h; exact h), ?_, fun _ h => .inl ((r5.trans hcmp.1) ▸ h),
        fun _ h => .inl ((r6.trans hcmp.2) ▸ h), ?_⟩
      · intro x hx
        rw [r4] at hx
        rcases g6 x hx with h | rfl
        · exact .inl h
        · exact .inr rfl
      · intro e he
        rcases r8 e he with h | ⟨h1, h2, c, hc, h3⟩
        · exact .inl (g4 ▸ h)
        · exact .inr (.inr (.inr ⟨h1, r4.symm ▸ h2, c, r3.symm ▸ hc, h3⟩))
    · split
      · unfold Fast.recvEarly; dsimp only
        split_ifs
        · exact hRVE_of _ (Fast.recvFlush_fields _ _).2.2.2.2.2.2.2.1
        · exact hRVE_of _ (Fast.recvFlush_fields _ _).2.2.2.2.2.2.2.1
      · exact hid _ rfl
    · unfold Fast.recvVoteEarly; dsimp only
      split_ifs <;> exact hRVE_of _ rfl
    · exact hRVE_of _ rfl
    · set F1 : Fast := { s.fast with lock := s.fast.lock.recvCandBallot src }
      obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := Fast.resolveConfirm_grp src F1
      refine ⟨r1, r2, r3 ▸ List.Subset.refl _, r7, r4 ▸ List.Subset.refl _,
        r5 ▸ List.Subset.refl _, r6 ▸ List.Subset.refl _,
        fun _ h => .inl (r3 ▸ h), fun _ h => .inl (r4 ▸ h),
        fun _ h => .inl (r5 ▸ h), fun _ h => .inl (r6 ▸ h), ?_⟩
      intro e he
      rcases r8 e he with h | ⟨h1, h2, c, hc, h3⟩
      · exact .inl h
      · exact .inr (.inr (.inr ⟨h1, r4.symm ▸ h2, c, r3.symm ▸ hc, h3⟩))
    · exact hRI_of _ ((Fast.recvEarlySelf_fields _ _).2.2.2.2.2.2.2.1.trans
        (Fast.recvFlush_fields _ _).2.2.2.2.2.2.2.1)
    · exact hRI_of _ rfl
    · exact hRVE_of _ (Fast.recvDecEarly_fields _ _).2.2.2.2.2.2.2.1
    · next b0 _ =>
      split_ifs with hcond
      · have hlt : b0.toNat < 128 := of_decide_eq_true (Bool.and_eq_true _ _ ▸ hcond).1
        set F1 : Fast := { s.fast.recvVote src none with grp := s.fast.grp.recvCastEarly src (maskToList b0.toNat) }
        obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := Fast.resolveVoteEarly_grp src F1
        have hrf := Fast.resolveVoteEarly_fast src F1
        obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := Group.recvCastEarly_fields src (maskToList b0.toNat) s.fast.grp
        refine ⟨r1.trans g1, r2.trans g2, g3 ▸ r6, g4 ▸ r7, (r3.trans g5) ▸ List.Subset.refl _,
          r4 ▸ g7, (r5.trans g6) ▸ List.Subset.refl _, ?_, fun _ h => .inl ((r3.trans g5) ▸ h),
          ?_, fun _ h => .inl ((r5.trans g6) ▸ h), ?_⟩
        · intro e he
          rcases r8 e he with h | ⟨h1, S, v, hS, hv, h2⟩
          · exact .inl (g3 ▸ h)
          · exact .inr (.inr (.inr (.inl ⟨h1, S, v, r4.symm ▸ hS, hrf.2.2.2.2.1.symm ▸ hv, h2⟩)))
        · intro e he
          rw [r4] at he
          rcases g8 e he with h | rfl
          · exact .inl h
          · exact .inr (.inl ⟨b0, rfl, hlt, rfl⟩)
        · intro e he
          rcases r9 e he with h | ⟨h1, h2, c, hc, h3⟩
          · exact .inl (g4 ▸ h)
          · exact .inr (.inr (.inr ⟨h1, r3.symm ▸ h2, c, hc, h3⟩))
      · exact hid _ rfl
    · next b0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      split_ifs with h1 _ h2 _
      · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1
        obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := Fast.resolveInput_grp src
          { s.fast.recvVote src none with grp := s.fast.grp.recvCastSelf src (maskToList (b0.toNat - 26)) }
        have hrf := Fast.resolveInput_fast src
          { s.fast.recvVote src none with grp := s.fast.grp.recvCastSelf src (maskToList (b0.toNat - 26)) }
        obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := Group.recvCastSelf_fields src (maskToList (b0.toNat - 26)) s.fast.grp
        refine ⟨r1.trans g1, r2.trans g2, g3 ▸ r6, g4 ▸ r7, by rw [r3, g5],
          by rw [r4, g6], r5 ▸ g7, ?_, fun _ h => .inl (by rw [r3, g5] at h; exact h),
          fun _ h => .inl (by rw [r4, g6] at h; exact h), ?_, ?_⟩
        · intro e he
          rcases r8 e he with h | ⟨h1r, S, v, hS, hv, h2r⟩ | ⟨h1r, S, v, hS, hv, h2r⟩
          · exact .inl (g3 ▸ h)
          · exact .inr (.inr (.inr (.inl ⟨h1r, S, v, r4.symm ▸ hS, hv, h2r⟩)))
          · exact .inr (.inr (.inr (.inr ⟨h1r, S, v, r5.symm ▸ hS, hrf.1.symm ▸ hv, h2r⟩)))
        · intro e he
          rw [r5] at he
          rcases g8 e he with h | rfl
          · exact .inl h
          · exact .inr ⟨b0, rfl, h1.1, h1.2, rfl⟩
        · intro e he
          rcases r9 e he with h | ⟨h1r, h2r, c, hc, h3r⟩
          · exact .inl (g4 ▸ h)
          · exact .inr (.inr (.inr ⟨h1r, r3.symm ▸ h2r, c, hc, h3r⟩))
      · exact hid _ rfl
      · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h2
        obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := Fast.resolveVoteEarly_grp src
          { s.fast.recvVote src none with grp := s.fast.grp.recvCastEarly src (maskToList (2 * (b0.toNat - 154) + 1)) }
        have hrf := Fast.resolveVoteEarly_fast src
          { s.fast.recvVote src none with grp := s.fast.grp.recvCastEarly src (maskToList (2 * (b0.toNat - 154) + 1)) }
        obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := Group.recvCastEarly_fields src (maskToList (2 * (b0.toNat - 154) + 1)) s.fast.grp
        refine ⟨r1.trans g1, r2.trans g2, g3 ▸ r6, g4 ▸ r7, by rw [r3, g5],
          r4 ▸ g7, by rw [r5, g6], ?_, fun _ h => .inl (by rw [r3, g5] at h; exact h),
          ?_, fun _ h => .inl (by rw [r5, g6] at h; exact h), ?_⟩
        · intro e he
          rcases r8 e he with h | ⟨h1r, S, v, hS, hv, h2r⟩
          · exact .inl (g3 ▸ h)
          · exact .inr (.inr (.inr (.inl ⟨h1r, S, v, r4.symm ▸ hS, hrf.2.2.2.2.1.symm ▸ hv, h2r⟩)))
        · intro e he
          rw [r4] at he
          rcases g8 e he with h | rfl
          · exact .inl h
          · exact .inr (.inr ⟨b0, rfl, h2.1, h2.2, rfl⟩)
        · intro e he
          rcases r9 e he with h | ⟨h1r, h2r, c, hc, h3r⟩
          · exact .inl (g4 ▸ h)
          · exact .inr (.inr (.inr ⟨h1r, r3.symm ▸ h2r, c, hc, h3r⟩))
      · exact hid _ rfl
      · exact hid _ rfl
    · next b0 c cs _ _ _ _ _ _ _ =>
      split_ifs with h1 _
      · split
        · next v hv =>
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1
          obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := Fast.resolveConfirm_grp src
            { s.fast.recvVote src none with grp := s.fast.grp.recvBallot src (maskToList (b0.toNat - 26), v) }
          obtain ⟨g1, g2, g3, g4, g5, g6⟩ := (Group.recv_fields src s.fast.grp).1 (maskToList (b0.toNat - 26), v)
          have hcmp := Group.recvBallot_compact src (maskToList (b0.toNat - 26), v) s.fast.grp
          refine ⟨r1.trans g1, r2.trans g2, r3 ▸ g5, g3 ▸ r7, by rw [r4, g4],
            by rw [r5, hcmp.1], by rw [r6, hcmp.2],
            ?_, fun _ h => .inl (by rw [r4, g4] at h; exact h), fun _ h => .inl (by rw [r5, hcmp.1] at h; exact h),
            fun _ h => .inl (by rw [r6, hcmp.2] at h; exact h), ?_⟩
          · intro e he
            rw [r3] at he
            rcases g6 e he with h | rfl
            · exact .inl h
            · exact .inr (.inr (.inl ⟨b0, c, cs, v, rfl, h1.1, h1.2, hv, rfl⟩))
          · intro e he
            rcases r8 e he with h | ⟨h1r, h2r, c', hc', h3r⟩
            · exact .inl (g3 ▸ h)
            · exact .inr (.inr (.inr ⟨h1r, r4.symm ▸ h2r, c', r3.symm ▸ hc', h3r⟩))
        · exact hid _ rfl
      · exact hid _ rfl
      · exact hid _ rfl

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Handling a ballot, state, or `StateConfirm` of `src` leaves the corresponding records present. -/
theorem handleMsg_grp_rec (src : ℕ) (s : Node) :
    (∀ b : Ballot, b.1.length ≤ participants.length →
      ∃ c, (src, c) ∈ (s.handleMsg (src, encodeCast b)).fast.grp.ballotMsgs) ∧
    (∀ o : Option Ballot, (∀ b, o = some b → b.1.length ≤ participants.length) →
      ∃ c, (src, c) ∈ (s.handleMsg (src, encodeState o)).fast.grp.stateMsgs) ∧
    (src ∈ (s.handleMsg (src, encodeStateConfirm)).fast.grp.confirmMsgs ∧
      ((∃ b, (src, b) ∈ s.fast.grp.ballotMsgs) →
        (∃ c, (src, c) ∈ (s.handleMsg (src, encodeStateConfirm)).fast.grp.stateMsgs) ∧
        (∃ w, (src, w) ∈ (s.handleMsg (src, encodeStateConfirm)).fast.lock.candMsgs) ∧
        (src ∈ s.fast.lock.markSelfMsgs →
          ∃ w, (src, w) ∈ (s.handleMsg (src, encodeStateConfirm)).fast.lock.markMsgs))) ∧
    (∀ b : Ballot, b.1.length ≤ participants.length → src ∈ s.fast.grp.confirmMsgs →
      (∃ c, (src, c) ∈ (s.handleMsg (src, encodeCast b)).fast.grp.stateMsgs) ∧
      (∃ w, (src, w) ∈ (s.handleMsg (src, encodeCast b)).fast.lock.candMsgs) ∧
      (src ∈ s.fast.lock.markSelfMsgs →
        ∃ w, (src, w) ∈ (s.handleMsg (src, encodeCast b)).fast.lock.markMsgs)) := by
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
  have hLC : ∀ v (L : Lock), ∃ w, (src, w) ∈ (L.recvCand src v).candMsgs := fun v L => by
    unfold Lock.recvCand
    dsimp only
    rw [(Lock.resolveMark_fields src _).2.2.2.1]
    split_ifs with h
    · rw [inNats_iff] at h
      obtain ⟨⟨a, w⟩, h1, rfl⟩ := List.mem_map.1 h
      exact ⟨w, h1⟩
    · exact ⟨v, List.mem_append_right _ (List.mem_singleton_self _)⟩
  have hLM : ∀ v (L : Lock), src ∈ L.markSelfMsgs → ∃ w, (src, w) ∈ (L.recvCand src v).markMsgs := fun v L hs => by
    have hrm : ∀ o (L' : Lock), ∃ w, (src, w) ∈ (L'.recvMark src o).markMsgs := fun o L' => by
      unfold Lock.recvMark
      split_ifs with h
      · rw [inNats_iff] at h
        obtain ⟨⟨a, w⟩, h1, rfl⟩ := List.mem_map.1 h
        exact ⟨w, h1⟩
      · exact ⟨o, List.mem_append_right _ (List.mem_singleton_self _)⟩
    have hR : ∀ (L' : Lock), src ∈ L'.markSelfMsgs → (∃ u, (src, u) ∈ L'.candMsgs) →
        ∃ w, (src, w) ∈ (L'.resolveMark src).markMsgs := fun L' hs' ⟨u, hu⟩ => by
      unfold Lock.resolveMark
      rw [if_pos ((inNats_iff _ _).2 hs')]
      cases hf : L'.candMsgs.find? (fun m => decide (m.1 = src)) with
      | none => exact absurd (List.find?_eq_none.1 hf (src, u) hu) (by simp)
      | some p => exact hrm (some p.2) L'
    unfold Lock.recvCand
    dsimp only
    split_ifs with h
    · rw [inNats_iff] at h
      obtain ⟨⟨a, w⟩, h1, rfl⟩ := List.mem_map.1 h
      exact hR L hs ⟨w, h1⟩
    · exact hR _ hs ⟨v, List.mem_append_right _ (List.mem_singleton_self _)⟩
  have hRC : ∀ (F : Fast), src ∈ F.grp.confirmMsgs → (∃ b, (src, b) ∈ F.grp.ballotMsgs) →
      (∃ c, (src, c) ∈ (F.resolveConfirm src).grp.stateMsgs) ∧
      (∃ w, (src, w) ∈ (F.resolveConfirm src).lock.candMsgs) ∧
      (src ∈ F.lock.markSelfMsgs → ∃ w, (src, w) ∈ (F.resolveConfirm src).lock.markMsgs) := fun F hs ⟨b, hb⟩ => by
    unfold Fast.resolveConfirm
    cases hf : F.grp.ballotMsgs.find? (fun m => decide (m.1 = src)) with
    | none => exact absurd (List.find?_eq_none.1 hf (src, b) hb) (by simp)
    | some p =>
      dsimp only
      have hsc : inNats src F.grp.confirmMsgs = true := (inNats_iff _ _).2 hs
      simp only [hsc, ↓reduceIte, Bool.true_or]
      exact ⟨hM (some p.2) F.grp, hLC p.2.2 F.lock, hLM p.2.2 F.lock⟩
  have hCastEq : ∀ b : Ballot, b.1.length ≤ participants.length →
      (s.handleMsg (src, encodeCast b)).fast =
      ({ s.fast.recvVote src none with grp := s.fast.grp.recvBallot src b }).resolveConfirm src := by
    intro b hb
    unfold encodeCast
    dsimp only
    split_ifs with hc
    · have h1 := (Bool.and_eq_true _ _ ▸ hc).1
      have h2 := (Bool.and_eq_true _ _ ▸ hc).2
      have hbm : b.1 = maskToList (listToMask b.1) := of_decide_eq_true h1
      have hne : ConsensusValSerial.encode b.2 ≠ [] := by
        intro he; rw [he] at h2; cases h2
      cases hev : ConsensusValSerial.encode b.2 with
      | nil => exact absurd hev hne
      | cons c cs =>
        have hlt : listToMask b.1 < 128 := listToMask_lt b.1
        set b0 : UInt8 := (26 + listToMask b.1).toUInt8
        have hb0 : b0.toNat = 26 + listToMask b.1 := by
          simp [b0, UInt8.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 26 + listToMask b.1 < 256)]
        have hde : ConsensusValSerial.decode (c :: cs) = some b.2 := hev ▸ ConsensusValSerial.decode_encode b.2
        have hact : decodeActivated (b0 :: c :: cs) = none := decodeActivated_cons_ge26 b0 _ (by omega)
        have hbe : (maskToList (b0.toNat - 26), b.2) = b := by
          rw [show b0.toNat - 26 = listToMask b.1 by omega]; exact Prod.ext hbm.symm rfl
        have hle : (maskToList (b0.toNat - 26)).length ≤ participants.length := by
          rw [show b0.toNat - 26 = listToMask b.1 by omega, ← hbm]; exact hb
        rw [Node.handleMsg, hact]
        dsimp only
        rw [Fast.recv_cons2_cast _ _ _ _ _ _ (by omega) (by omega), if_pos hle, hde]
        dsimp only
        rw [hbe]
    · simp [Node.handleMsg, decodeActivated, Fast.recv, decodeBallot_encodeBallot hb]
  refine ⟨fun b hb => ?_, fun o ho => ?_, ⟨?_, fun hb => ?_⟩, fun b hb hs => ?_⟩
  · rw [hCastEq b hb, (Fast.resolveConfirm_fields _ _).2.2.2.2.2.2.2.2.1]
    exact hC b _
  · have h2 : (s.handleMsg (src, encodeState o)).fast.grp = s.fast.grp.recvState src o := by
      cases o with
      | none => simp [Node.handleMsg, decodeActivated, encodeState, Fast.recv]
      | some b =>
        simp [Node.handleMsg, decodeActivated, encodeState, Fast.recv,
          decodeBallot_encodeBallot (ho b rfl)]
    rw [h2]
    exact hM o _
  · have h2 : (s.handleMsg (src, encodeStateConfirm)).fast =
        ({ s.fast with grp := s.fast.grp.recvConfirm src }).resolveConfirm src := by
      simp [Node.handleMsg, decodeActivated, encodeStateConfirm, Fast.recv]
    rw [h2, (Fast.resolveConfirm_fields _ _).2.2.2.2.2.2.2.2.2.2.1]
    unfold Group.recvConfirm
    split_ifs with h
    · exact (inNats_iff _ _).1 h
    · exact List.mem_cons_self
  · have h2 : (s.handleMsg (src, encodeStateConfirm)).fast =
        ({ s.fast with grp := s.fast.grp.recvConfirm src }).resolveConfirm src := by
      simp [Node.handleMsg, decodeActivated, encodeStateConfirm, Fast.recv]
    rw [h2]
    have hconf : src ∈ (s.fast.grp.recvConfirm src).confirmMsgs := by
      unfold Group.recvConfirm
      split_ifs with h
      · exact (inNats_iff _ _).1 h
      · exact List.mem_cons_self
    have hbal : ∃ b, (src, b) ∈ (s.fast.grp.recvConfirm src).ballotMsgs := by
      rw [(Group.recv_fields src s.fast.grp).2.2.2.2.1]
      exact hb
    exact hRC { s.fast with grp := s.fast.grp.recvConfirm src } hconf hbal
  · rw [hCastEq b hb]
    have hconf : src ∈ (s.fast.grp.recvBallot src b).confirmMsgs := by
      rw [(Group.recv_fields src s.fast.grp).1 b |>.2.2.2.1]
      exact hs
    have hlock : (s.fast.recvVote src none).lock = s.fast.lock := by
      unfold Fast.recvVote
      split_ifs <;> rfl
    simpa only [hlock] using
      hRC { s.fast.recvVote src none with grp := s.fast.grp.recvBallot src b } hconf (hC b _)

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem handleMsg_castEarly_rec (src : ℕ) (s : Node) (m : UInt8)
    (hlt : m.toNat < 128) (hlen : (maskToList m.toNat).length ≤ participants.length) :
    ∃ S, (src, S) ∈ (s.handleMsg (src, encodeCastEarly m)).fast.grp.castEarlyMsgs := by
  have h2 : (s.handleMsg (src, encodeCastEarly m)).fast =
      ({ s.fast.recvVote src none with
        grp := s.fast.grp.recvCastEarly src (maskToList m.toNat) }).resolveVoteEarly src := by
    unfold encodeCastEarly
    split_ifs with hc
    · have hodd : m.toNat % 2 = 1 := of_decide_eq_true (Bool.and_eq_true _ _ ▸ hc).1
      set b0 : UInt8 := (154 + m.toNat / 2).toUInt8
      have hb0 : b0.toNat = 154 + m.toNat / 2 := by
        simp [b0, UInt8.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 154 + m.toNat / 2 < 256)]
      have hm : 2 * (b0.toNat - 154) + 1 = m.toNat := by omega
      have hact : decodeActivated [b0] = none := decodeActivated_cons_ge26 b0 [] (by omega)
      rw [Node.handleMsg, hact]
      dsimp only
      rw [Fast.recv_singleton_castEarly _ _ _ _ (by omega) (by omega), hm, if_pos hlen]
    · simp [Node.handleMsg, decodeActivated, Fast.recv, hlt, hlen]
  rw [h2, (Fast.resolveVoteEarly_grp _ _).2.2.2.1]
  unfold Group.recvCastEarly
  split_ifs with h
  · obtain ⟨⟨a, S⟩, h1, rfl⟩ := List.mem_map.1 ((inNats_iff _ _).1 h)
    exact ⟨S, h1⟩
  · exact ⟨maskToList m.toNat, List.mem_append_right _ (List.mem_singleton_self _)⟩

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem handleMsg_castSelf_rec (src : ℕ) (s : Node) (m : UInt8)
    (hlt : m.toNat < 128) (hlen : (maskToList m.toNat).length ≤ participants.length) :
    ∃ S, (src, S) ∈ (s.handleMsg (src, encodeCastSelf m)).fast.grp.castSelfMsgs := by
  have h2 : (s.handleMsg (src, encodeCastSelf m)).fast =
      ({ s.fast.recvVote src none with
        grp := s.fast.grp.recvCastSelf src (maskToList m.toNat) }).resolveInput src := by
    unfold encodeCastSelf
    set b0 : UInt8 := (26 + m.toNat % 128).toUInt8
    have hmod : m.toNat % 128 = m.toNat := Nat.mod_eq_of_lt hlt
    have hb0 : b0.toNat = 26 + m.toNat := by
      simp only [b0, hmod]
      simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 26 + m.toNat < 256)]
    have hm : b0.toNat - 26 = m.toNat := by omega
    have hact : decodeActivated [b0] = none := decodeActivated_cons_ge26 b0 [] (by omega)
    rw [Node.handleMsg, hact]
    dsimp only
    rw [Fast.recv_singleton_castSelf _ _ _ _ (by omega) (by omega), hm, if_pos hlen]
  rw [h2, (Fast.resolveInput_grp _ _).2.2.2.2.1]
  unfold Group.recvCastSelf
  split_ifs with h
  · obtain ⟨⟨a, S⟩, h1, rfl⟩ := List.mem_map.1 ((inNats_iff _ _).1 h)
    exact ⟨S, h1⟩
  · exact ⟨maskToList m.toNat, List.mem_append_right _ (List.mem_singleton_self _)⟩

/-! #### The send -/

/-- The state of the fast choice in which a node makes its choice at a send. -/
abbrev fixed [ConsensusValSerial] (s : Node) : Fast := s.fast.fix (s.troOutputs.lookup 0).isSome

/-- The state of the fast choice right before `castVote` in `fastSend`. -/
abbrev preCast [ConsensusValSerial] (nid : ℕ) (s : Node) : Fast :=
  (((s.fixed.choose nid s.validVotes).sendInput s.proposal).1.sendEarly nid s.proposal s.validVotes).1

variable [ConsensusValSerial] in
/-- The fast choice after a send: the recorded messages are kept, the choice is that of `choose`,
the early vote that of `sendEarly`, the vote and the ballot those of `castVote`, and the state that of `Group.fix`. -/
theorem fastSend_fast (nid : ℕ) (s : Node) :
    (s.fastSend nid).1.fast.inMsgs = s.fast.inMsgs ∧
    (s.fastSend nid).1.fast.voteMsgs = s.fast.voteMsgs ∧
    (s.fastSend nid).1.fast.pick = (s.fixed.choose nid s.validVotes).pick ∧
    (s.fastSend nid).1.fast.vote = ((s.preCast nid).castVote
      nid s.validVotes (s.troOutputs.lookup 0).isSome).1.vote ∧
    (s.fastSend nid).1.fast.grp = { s.fast.grp with
      ballot := ((s.preCast nid).castVote
        nid s.validVotes (s.troOutputs.lookup 0).isSome).1.grp.ballot,
      state := (s.fast.grp.fix s.fast.pick.isNone (s.troOutputs.lookup 0).isSome).1.state } ∧
    (s.fastSend nid).1.fast.early = (s.preCast nid).early ∧
    (s.fastSend nid).1.fast.earlyMsgs = s.fast.earlyMsgs ∧
    (s.fastSend nid).1.fast.voteEarlyMsgs = s.fast.voteEarlyMsgs ∧
    (s.fastSend nid).1.fast.earlySelfMsgs = s.fast.earlySelfMsgs ∧
    (s.fastSend nid).1.fast.decEarlyMsgs = s.fast.decEarlyMsgs := by
  have hfix : { s.fast with
      grp := (s.fast.grp.fix s.fast.pick.isNone (s.troOutputs.lookup 0).isSome).1 } = s.fixed := rfl
  unfold Node.fastSend
  dsimp only
  rw [hfix, Fast.sendFlush_fields]
  refine ⟨?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only
    rw [Fast.castVote_fields]
    dsimp only
    rw [Fast.sendEarly_fields]
    dsimp only
    rw [Fast.sendInput_fields]
    dsimp only
    rw [Fast.choose_fields]
    rfl
  · dsimp only
    rw [Fast.castVote_fields]
    dsimp only
    rw [Fast.sendEarly_fields]
    dsimp only
    rw [Fast.sendInput_fields]
    dsimp only
    rw [Fast.choose_fields]
    rfl
  · dsimp only
    rw [Fast.castVote_fields]
    dsimp only
    rw [Fast.sendEarly_fields]
    dsimp only
    rw [Fast.sendInput_fields]
  · dsimp only
    rw [Fast.castVote_fields]
    dsimp only
    have h : (s.preCast nid).grp =
        { s.fast.grp with
          state := (s.fast.grp.fix s.fast.pick.isNone (s.troOutputs.lookup 0).isSome).1.state } := by
      unfold preCast
      rw [Fast.sendEarly_fields]
      dsimp only
      rw [Fast.sendInput_fields]
      dsimp only
      rw [Fast.choose_fields]
      exact Group.fix_fields _ _ _
    rw [h]
  · dsimp only
    rw [Fast.castVote_fields]
  · dsimp only
    rw [Fast.castVote_fields]
    dsimp only
    rw [Fast.sendEarly_fields]
    dsimp only
    rw [Fast.sendInput_fields]
    dsimp only
    rw [Fast.choose_fields]
    rfl
  · dsimp only
    rw [Fast.castVote_fields]
    dsimp only
    rw [Fast.sendEarly_fields]
    dsimp only
    rw [Fast.sendInput_fields]
    dsimp only
    rw [Fast.choose_fields]
    rfl
  · dsimp only
    rw [Fast.castVote_fields]
    dsimp only
    rw [Fast.sendEarly_fields]
    dsimp only
    rw [Fast.sendInput_fields]
    dsimp only
    rw [Fast.choose_fields]
    rfl
  · dsimp only
    rw [Fast.castVote_fields]
    dsimp only
    rw [Fast.sendEarly_fields]
    dsimp only
    rw [Fast.sendInput_fields]
    dsimp only
    rw [Fast.choose_fields]
    rfl

variable [ConsensusValSerial] in
/-- The lock after a send, with `StateConfirm`, `CandEarly`, `DecEarly`, `CandBallot`, and `CandSelf` compact encodings. -/
theorem fastSend_lock (nid : ℕ) (s : Node) :
    (s.fastSend nid).1.fast.lock = (s.fast.lock.send (s.fastSend nid).1.candInput
      (s.troOutputs.lookup 0).isSome).1 ∧
    ∀ q ∈ (s.fast.lock.send (s.fastSend nid).1.candInput (s.troOutputs.lookup 0).isSome).2,
      q ∈ (s.fastSend nid).2 ∨
      (∃ b, (s.fastSend nid).1.fast.grp.state = some (some b) ∧
        (s.fastSend nid).1.fast.lock.cand = some b.2 ∧
        q = encodeCand b.2 ∧ encodeStateConfirm ∈ (s.fastSend nid).2) ∨
      (∃ v, (s.fastSend nid).1.fast.early = some v ∧
        (s.fastSend nid).1.fast.lock.cand = some v ∧
        q = encodeCand v ∧
        (encodeCandEarly ∈ (s.fastSend nid).2 ∨ encodeDecEarly ∈ (s.fastSend nid).2)) ∨
      (∃ b, (s.fastSend nid).1.fast.grp.ballot = some b ∧
        (s.fastSend nid).1.fast.lock.cand = some b.2 ∧
        q = encodeCand b.2 ∧ encodeCandBallot ∈ (s.fastSend nid).2) ∨
      (∃ v, (s.fastSend nid).1.fast.inSent = true ∧ s.proposal = some v ∧
        (s.fastSend nid).1.fast.lock.cand = some v ∧
        q = encodeCand v ∧ encodeCandSelf ∈ (s.fastSend nid).2) := by
  have hfix : { s.fast with
      grp := (s.fast.grp.fix s.fast.pick.isNone (s.troOutputs.lookup 0).isSome).1 } = s.fixed := rfl
  have h : ((s.preCast nid).castVote nid s.validVotes
      (s.troOutputs.lookup 0).isSome).1.lock = s.fast.lock := by
    rw [Fast.castVote_fields]
    dsimp only
    unfold preCast
    rw [Fast.sendEarly_fields]
    dsimp only
    rw [Fast.sendInput_fields]
    dsimp only
    rw [Fast.choose_fields]
    rfl
  have h' : (((s.preCast nid).castVote nid s.validVotes
      (s.troOutputs.lookup 0).isSome).1.sendFlush s.validVotes).1.lock = s.fast.lock := by
    rw [Fast.sendFlush_fields]
    exact h
  have hcand : (s.fastSend nid).1.candInput =
      Node.candInput { s with fast := (((s.preCast nid).castVote
        nid s.validVotes (s.troOutputs.lookup 0).isSome).1.sendFlush s.validVotes).1 } := rfl
  refine ⟨by rw [hcand, ← h']; unfold Node.fastSend; dsimp only; rw [hfix], fun q hq => ?_⟩
  rw [hcand, ← h'] at hq
  unfold Node.fastSend
  dsimp only
  rw [hfix]
  set p3F := (((s.preCast nid).castVote nid s.validVotes
      (s.troOutputs.lookup 0).isSome).1.sendFlush s.validVotes).1
  have hp3_early : p3F.early = (s.preCast nid).early := by
    dsimp only [p3F]; rw [Fast.sendFlush_fields, Fast.castVote_fields]
  have hp3_bal : p3F.grp.ballot = ((s.preCast nid).castVote nid s.validVotes
      (s.troOutputs.lookup 0).isSome).1.grp.ballot := by
    dsimp only [p3F]; rw [Fast.sendFlush_fields]
  split
  · next b hgs hgf hlc =>
    have hg3 : p3F.grp.state = some (some b) := by
      dsimp only [p3F]
      rw [Fast.sendFlush_fields, Fast.castVote_fields]
      dsimp only
      unfold preCast
      rw [Fast.sendEarly_fields, Fast.sendInput_fields, Fast.choose_fields]
      change (s.fast.grp.fix s.fast.pick.isNone (s.troOutputs.lookup 0).isSome).1.state = some (some b)
      exact hgf
    have hci : Node.candInput { s with fast := p3F } = some b.2 := by
      unfold Node.candInput
      simp [hg3]
    rw [hci] at hq
    unfold Lock.send at hq
    rcases List.mem_append.1 hq with h1 | h1
    · unfold Lock.sendCand at h1
      rw [hlc] at h1
      have hqeq : q = encodeCand b.2 := List.mem_singleton.1 h1
      refine .inr (.inl ⟨b, ?_, ?_, hqeq, ?_⟩)
      · exact hg3
      · change (p3F.lock.send (Node.candInput { s with fast := p3F })
            (s.troOutputs.lookup 0).isSome).1.cand = some b.2
        rw [hci, (Lock.send_fields _ _ _).2.2.1]
        simp [Lock.sendCand, hlc]
      · exact List.mem_append_right _ List.mem_cons_self
    · exact .inl (List.mem_append_right _ (List.mem_cons_of_mem _ h1))
  · next _ _ hlc _ =>
    cases hci : Node.candInput { s with fast := p3F } with
    | none =>
      rw [hci] at hq
      exact .inl (List.mem_append_right _ (List.mem_append_right _ hq))
    | some v =>
      rw [hci] at hq
      unfold Lock.send at hq
      rcases List.mem_append.1 hq with h1 | h1
      · unfold Lock.sendCand at h1
        rw [hlc] at h1
        have hqeq : q = encodeCand v := List.mem_singleton.1 h1
        have hcand_eq : (p3F.lock.send (some v) (s.troOutputs.lookup 0).isSome).1.cand = some v := by
          rw [(Lock.send_fields _ _ _).2.2.1]
          simp [Lock.sendCand, hlc]
        dsimp only
        split_ifs with hear heu hbal hself
        · cases he : p3F.early with
          | none => simp [he] at hear
          | some e =>
            rw [he] at hear
            have hev : e = v := encode_inj_iff.1 (by simpa [bytesEqual_eq] using hear)
            exact .inr (.inr (.inl ⟨v, congrArg some hev, hcand_eq, hqeq,
              .inr (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))⟩))
        · cases he : p3F.early with
          | none => simp [he] at hear
          | some e =>
            rw [he] at hear
            have hev : e = v := encode_inj_iff.1 (by simpa [bytesEqual_eq] using hear)
            exact .inr (.inr (.inl ⟨v, congrArg some hev, hcand_eq, hqeq,
              .inl (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))⟩))
        · cases hb : p3F.grp.ballot with
          | none => simp [hb] at hbal
          | some b =>
            rw [hb] at hbal
            have hbv : b.2 = v := encode_inj_iff.1 (by simpa [bytesEqual_eq] using hbal)
            exact .inr (.inr (.inr (.inl ⟨b, rfl, hbv ▸ hcand_eq, hbv ▸ hqeq,
              List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)⟩)))
        · have hs1 : p3F.inSent = true := (Bool.and_eq_true _ _ ▸ hself).1
          have hs2 := (Bool.and_eq_true _ _ ▸ hself).2
          cases hp : s.proposal with
          | none => simp [hp] at hs2
          | some prop =>
            rw [hp] at hs2
            have hpeq : prop = v := encode_inj_iff.1 (by simpa [bytesEqual_eq] using hs2)
            exact .inr (.inr (.inr (.inr ⟨v, hs1, congrArg some hpeq, hcand_eq, hqeq,
              List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)⟩)))
        · exact .inl (List.mem_append_right _ (List.mem_append_right _ (hqeq ▸ List.mem_cons_self)))
      · exact .inl (List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ h1)))
  · exact .inl (List.mem_append_right _ (List.mem_append_right _ hq))

variable [ConsensusValSerial] in
theorem fastSend_pick {nid : ℕ} {s : Node} {v : ConsensusVal}
    (h : (s.fastSend nid).1.fast.pick = some v) :
    s.fast.pick = some v ∨ (s.fixed.clear nid = true ∧
      ∃ o, s.fast.vote = some o ∧ s.fast.choice s.validVotes o = some v) := by
  have h1 := Fast.choose_pick ((fastSend_fast nid s).2.2.1.symm.trans h)
  rcases h1 with h1 | ⟨hc, o, ho, hch⟩
  · exact .inl h1
  · refine .inr ⟨hc, o, ho, ?_⟩
    have hfix : s.fixed.early = s.fast.early ∧ s.fixed.earlyMsgs = s.fast.earlyMsgs ∧
        s.fixed.voteMsgs = s.fast.voteMsgs ∧ s.fixed.grp.ballotMsgs = s.fast.grp.ballotMsgs := by
      refine ⟨rfl, rfl, rfl, ?_⟩
      change (s.fast.grp.fix _ _).1.ballotMsgs = _
      rw [Group.fix_fields]
    unfold Fast.choice Fast.earlyAgainst Fast.voters Fast.votedValues at hch ⊢
    rw [hfix.1, hfix.2.1, hfix.2.2.1, hfix.2.2.2] at hch
    exact hch

variable [ConsensusValSerial] in
theorem fastSend_pick_mono {nid : ℕ} {s : Node} {v : ConsensusVal} (h : s.fast.pick = some v) :
    (s.fastSend nid).1.fast.pick = some v :=
  (fastSend_fast nid s).2.2.1.trans (Fast.choose_pick_mono (F := s.fixed) h)

variable [ConsensusValSerial] in
theorem sendInput_choose_vote (nid : ℕ) (s : Node) :
    (s.preCast nid).vote = s.fast.vote ∧
    (s.preCast nid).inMsgs = s.fast.inMsgs ∧
    (s.preCast nid).grp.ballot = s.fast.grp.ballot ∧
    (s.preCast nid).lock = s.fast.lock := by
  unfold preCast
  rw [Fast.sendEarly_fields]
  dsimp only
  rw [Fast.sendInput_fields]
  dsimp only
  rw [Fast.choose_fields]
  refine ⟨rfl, rfl, ?_, rfl⟩
  change (s.fast.grp.fix _ _).1.ballot = _
  rw [Group.fix_fields]

variable [ConsensusValSerial] in
theorem fastSend_early_mono {nid : ℕ} {s : Node} {v : ConsensusVal} (h : s.fast.early = some v) :
    (s.fastSend nid).1.fast.early = some v := by
  rw [(fastSend_fast nid s).2.2.2.2.2.1]
  unfold preCast
  apply Fast.sendEarly_mono
  rw [Fast.sendInput_fields]
  dsimp only
  rw [Fast.choose_fields]
  exact h

variable [ConsensusValSerial] in
theorem fastSend_early {nid : ℕ} {s : Node} {v : ConsensusVal}
    (h : (s.fastSend nid).1.fast.early = some v) :
    s.fast.early = some v ∨ (s.fast.early = none ∧ s.fast.vote = none ∧ s.fast.lock.cand = none ∧
      v ∈ s.validVotes ∧ ∃ leader, participants.head? = some leader ∧ (leader, v) ∈ s.fast.inMsgs) := by
  rw [(fastSend_fast nid s).2.2.2.2.2.1] at h
  unfold preCast at h
  have h1 := Fast.sendEarly_early h
  have hf : ((s.fixed.choose nid s.validVotes).sendInput s.proposal).1.early = s.fast.early ∧
      ((s.fixed.choose nid s.validVotes).sendInput s.proposal).1.vote = s.fast.vote ∧
      ((s.fixed.choose nid s.validVotes).sendInput s.proposal).1.lock = s.fast.lock ∧
      ((s.fixed.choose nid s.validVotes).sendInput s.proposal).1.inMsgs = s.fast.inMsgs := by
    rw [Fast.sendInput_fields]; dsimp only; rw [Fast.choose_fields]; exact ⟨rfl, rfl, rfl, rfl⟩
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2] at h1
  exact h1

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
  · rw [(fastSend_fast nid s).2.2.2.2.1, h]
    exact Group.fix_tro

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.Fast.mem_earlyVoters {F : Fast} {v : ConsensusVal} {n : ℕ} :
    n ∈ F.earlyVoters v ↔ n ∈ participants ∧ (n, v) ∈ F.earlyMsgs := by
  simp only [Fast.earlyVoters, List.mem_filter, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨⟨a, u⟩, h1, rfl, h2⟩
    exact (Option.some.inj (isVoteFor_iff.1 h2)) ▸ h1
  · intro h
    exact ⟨(n, v), h, rfl, isVoteFor_iff.2 rfl⟩

/-- A quorum has cast an early vote for `v`; or a quorum has voted for a value or cast a ballot for `v`,
and the node itself or a weak quorum has cast a ballot for `v`. -/
def _root_.Das.Fast.Follow [ConsensusValSerial] (v : ConsensusVal) (F : Fast) : Prop :=
  IsQuorum (F.earlyVoters v) ∨
    (((∃ b, F.grp.ballot = some b ∧ b.2 = v) ∨
        IsWeakQuorum (F.grp.casters fun b => isVoteFor v (some b.2))) ∧
      IsQuorum (F.backers v))

theorem _root_.Das.Fast.follow_spec [ConsensusValSerial] {F : Fast} {v : ConsensusVal}
    (h : F.follow = some v) : F.Follow v := by
  unfold Fast.follow at h
  cases heq : F.earlyQuorum with
  | some w =>
    rw [heq] at h; cases h
    unfold Fast.earlyQuorum at heq
    split_ifs at heq
    have h1 := List.find?_some heq
    rw [isQuorumB_eq, decide_eq_true_iff] at h1
    exact .inl h1
  | none =>
    rw [heq] at h
    cases ho : F.ownFollow with
    | some w =>
      rw [ho] at h; cases h
      unfold Fast.ownFollow at ho
      cases hb : F.grp.ballot with
      | none => rw [hb] at ho; cases ho
      | some b =>
        rw [hb] at ho
        dsimp only at ho
        split_ifs at ho with hq
        cases ho
        rw [isQuorumB_eq, decide_eq_true_iff] at hq
        exact .inr ⟨.inl ⟨b, hb, rfl⟩, hq⟩
    | none =>
      rw [ho] at h
      have h1 := List.find?_some h
      rw [Bool.and_eq_true, isWeakQuorumB_eq, isQuorumB_eq, decide_eq_true_iff, decide_eq_true_iff] at h1
      exact .inr ⟨.inr h1.1, h1.2⟩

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
    (h : F.Follow v) (h0 : F.earlyMsgs ⊆ F'.earlyMsgs)
    (h1 : F.voteMsgs ⊆ F'.voteMsgs) (h2 : F.grp.ballotMsgs ⊆ F'.grp.ballotMsgs)
    (h3 : ∀ b, F.grp.ballot = some b → F'.grp.ballot = some b) :
    F'.Follow v := by
  rcases h with hq | h
  · left
    refine is_quorum_superset hq fun j hj => ?_
    obtain ⟨hp, hm⟩ := Fast.mem_earlyVoters.1 hj
    exact Fast.mem_earlyVoters.2 ⟨hp, h0 hm⟩
  · right
    refine ⟨h.1.imp (fun ⟨b, hb, he⟩ => ⟨b, h3 b hb, he⟩)
        (fun hw => is_weak_quorum_superset hw (Group.casters_mono h2 _)),
      is_quorum_superset h.2 fun j hj => ?_⟩
    obtain ⟨hp, hj⟩ := List.mem_filter.1 hj
    refine List.mem_filter.2 ⟨hp, ?_⟩
    rw [Bool.or_eq_true, inNats_iff, inNats_iff] at hj ⊢
    refine hj.imp (fun hj => ?_) fun hj => Group.casters_mono h2 _ hj
    obtain ⟨h3, o, h4, h5⟩ := Fast.mem_voters.1 hj
    exact Fast.mem_voters.2 ⟨h3, o, h1 h4, h5⟩

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- If all early votes known to the node are for `v`, then each participant has early-voted for `v`. -/
theorem _root_.Das.Fast.earlyUnanimous_spec {F : Fast} {v : ConsensusVal} (h : F.earlyUnanimous = some v) :
    ∀ n ∈ participants, (n, v) ∈ F.earlyMsgs := by
  intro n hn
  have h1 := List.find?_some h
  simp only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨⟨a, u⟩, h2, rfl, h3⟩ := h1 n hn
  have heq : u = v := Option.some.inj (isVoteFor_iff.1 h3)
  exact heq ▸ h2

/-- Where a candidate comes from: the ballot to which the node has committed, its choice, the value of
every fast decision that can be made (`Fast.Follow`), or a ballot
cast by a weak quorum if no other ballot can be decided. If none can be decided, it can also be the vote
of the node, or its TRO output if it has not voted for a value. -/
theorem candInput_spec [ConsensusValSerial] [ConsensusNodeAssump] [ConsensusAssump]
    {f : ℕ} [StandardConfig f]
    {s : Node} {v : ConsensusVal} (h : s.candInput = some v) :
    (∃ b, s.fast.grp.state = some (some b) ∧ b.2 = v) ∨ s.fast.pick = some v ∨ s.fast.Follow v ∨
      (∃ b, b.2 = v ∧ IsWeakQuorum (s.fast.grp.casters fun c => c.same b) ∧
        ∀ c : Ballot, IsQuorum c.1 → c ≠ b → s.fast.grp.Dead c) ∨
      ((∀ c : Ballot, IsQuorum c.1 → s.fast.grp.Dead c) ∧
        (s.fast.early = some v ∨ s.fast.vote = some (some v) ∨
          (s.fast.early = none ∧ (∀ w, s.fast.vote ≠ some (some w)) ∧ s.troInput 0 = some v))) := by
  unfold candInput at h
  split at h
  · next b hb => exact .inl ⟨b, hb, Option.some.inj h⟩
  · next h0 _ => exact .inr (.inl (h0.trans h))
  · split at h
    · next w hw =>
      cases h
      refine .inr (.inr (.inl (.inl (is_quorum_superset honest_set_quorum fun n hn => ?_))))
      have hnp := ((honest_set_correct n).1 hn).1
      exact Fast.mem_earlyVoters.2 ⟨hnp, Fast.earlyUnanimous_spec hw n hnp⟩
    split at h
    · next w hw =>
      cases h
      exact .inr (.inr (.inl (Fast.follow_spec hw)))
    split_ifs at h with hq
    replace hq := (Bool.and_eq_true _ _ ▸ hq).2
    split at h
    · next ho =>
      refine .inr (.inr (.inr (.inr ⟨fun c hc => Group.dead_of_not_open hq hc (by rw [ho]; simp), ?_⟩)))
      unfold fallback at h
      cases he : s.fast.early with
      | some w =>
        rw [he] at h
        obtain ⟨-, -, rfl⟩ := Option.map_eq_some_iff.1 h
        exact .inl rfl
      | none =>
        cases hv : s.fast.vote with
        | none =>
          rw [he, hv] at h
          exact .inr (.inr ⟨rfl, (fun w hw => by cases hw), h⟩)
        | some o =>
          cases o with
          | none =>
            rw [he, hv] at h
            exact .inr (.inr ⟨rfl, (fun w hw => by cases hw), h⟩)
          | some w =>
            rw [he, hv] at h
            obtain ⟨-, -, rfl⟩ := Option.map_eq_some_iff.1 h
            exact .inr (.inl rfl)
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
    ((∃ v, s.proposal = some v ∧ p = encodeInput v) ∨ p = encodeFlush ∨
      (∃ o, (s.fastSend nid).1.fast.vote = some o ∧ p = encodeVote o) ∨
      (∃ v, (s.fastSend nid).1.fast.early = some v ∧ p = encodeEarly v) ∨
      (∃ v, (s.fastSend nid).1.fast.early = some v ∧ (nid, v) ∈ s.fast.inMsgs ∧
        p = encodeEarlySelf) ∨
      (∃ v, (s.fastSend nid).1.fast.early = some v ∧
        (s.fastSend nid).1.fast.vote = some (some v) ∧ p = encodeVoteEarly)) ∨
      ((∃ v, (s.fastSend nid).1.fast.lock.cand = some v ∧ p = encodeCand v) ∨
      (∃ o, (s.fastSend nid).1.fast.lock.mark = some o ∧ p = encodeMark o) ∨
      (∃ v, (s.fastSend nid).1.fast.lock.cand = some v ∧
        (s.fastSend nid).1.fast.lock.mark = some (some v) ∧ p = encodeMarkSelf) ∨
      (∃ v, (s.fastSend nid).1.fast.early = some v ∧
        (s.fastSend nid).1.fast.lock.cand = some v ∧ p = encodeCandEarly) ∨
      (∃ v, (s.fastSend nid).1.fast.early = some v ∧
        (∀ k ∈ participants, (k, v) ∈ (s.fastSend nid).1.fast.earlyMsgs) ∧
        (s.fastSend nid).1.fast.lock.cand = some v ∧ p = encodeDecEarly) ∨
      (∃ b, (s.fastSend nid).1.fast.grp.ballot = some b ∧
        (s.fastSend nid).1.fast.lock.cand = some b.2 ∧ p = encodeCandBallot) ∨
      (∃ v, s.proposal = some v ∧
        (s.fastSend nid).1.fast.lock.cand = some v ∧ p = encodeCandSelf)) ∨
      ((∃ b, (s.fastSend nid).1.fast.grp.ballot = some b ∧
        (s.fastSend nid).1.fast.vote = some none ∧ p = encodeCast b) ∨
      (∃ (b : Ballot) (m : UInt8), (s.fastSend nid).1.fast.grp.ballot = some b ∧
        (s.fastSend nid).1.fast.vote = some none ∧
        (s.fastSend nid).1.fast.early = some b.2 ∧
        m.toNat < 128 ∧ b.1 = maskToList m.toNat ∧ p = encodeCastEarly m) ∨
      (∃ (b : Ballot) (m : UInt8), (s.fastSend nid).1.fast.grp.ballot = some b ∧
        (s.fastSend nid).1.fast.vote = some none ∧
        (nid, b.2) ∈ s.fast.inMsgs ∧
        m.toNat < 128 ∧ b.1 = maskToList m.toNat ∧ p = encodeCastSelf m) ∨
      (∃ o, (s.fastSend nid).1.fast.grp.state = some o ∧ p = encodeState o) ∨
      (∃ b, (s.fastSend nid).1.fast.grp.state = some (some b) ∧
        (s.fastSend nid).1.fast.lock.cand = some b.2 ∧ p = encodeStateConfirm)) := by
  have hfix : { s.fast with
      grp := (s.fast.grp.fix s.fast.pick.isNone (s.troOutputs.lookup 0).isSome).1 } = s.fixed := rfl
  unfold Node.fastSend at h
  dsimp only at h
  rw [hfix] at h
  set p3F := (((s.preCast nid).castVote nid s.validVotes
      (s.troOutputs.lookup 0).isSome).1.sendFlush s.validVotes).1
  have hp3_early : p3F.early = (s.preCast nid).early := by
    dsimp only [p3F]; rw [Fast.sendFlush_fields, Fast.castVote_fields]
  have hp3_earlyMsgs : p3F.earlyMsgs = (s.fastSend nid).1.fast.earlyMsgs := by
    rw [(fastSend_fast nid s).2.2.2.2.2.2.1]
    dsimp only [p3F]
    rw [Fast.sendFlush_fields, Fast.castVote_fields]; dsimp only
    unfold preCast; rw [Fast.sendEarly_fields]; dsimp only
    rw [Fast.sendInput_fields]; dsimp only; rw [Fast.choose_fields]; rfl
  have hp3_bal : p3F.grp.ballot = ((s.preCast nid).castVote nid s.validVotes
      (s.troOutputs.lookup 0).isSome).1.grp.ballot := by
    dsimp only [p3F]; rw [Fast.sendFlush_fields]
  rcases List.mem_append.1 h with h | h
  · rcases List.mem_append.1 h with h | h
    · rcases List.mem_append.1 h with h | h
      · rcases List.mem_append.1 h with h | h
        · unfold Fast.sendInput at h
          split at h
          · next v _ hv => exact .inl (.inl ⟨v, hv, List.mem_singleton.1 h⟩)
          · simp at h
        · rcases Fast.mem_sendEarly h with ⟨v, h1, h2⟩ | ⟨v, h1, h2, h3⟩
          · exact .inl (.inr (.inr (.inr (.inl ⟨v, (fastSend_fast nid s).2.2.2.2.2.1.trans h1, h2⟩))))
          · have hin : (nid, v) ∈ s.fast.inMsgs := by
              rw [Fast.sendInput_fields] at h2; dsimp only at h2; rw [Fast.choose_fields] at h2; exact h2
            exact .inl (.inr (.inr (.inr (.inr (.inl ⟨v, (fastSend_fast nid s).2.2.2.2.2.1.trans h1, hin, h3⟩)))))
      · rcases Fast.mem_castVote h with ⟨o, h1, h2⟩ | ⟨v, h1, h2, h3⟩ | ⟨b, h1, h2, h3⟩ |
            ⟨b, m, h1, h2, h3, h4, h5, h6⟩ | ⟨b, m, h1, h2, h3, h4, h5, h6⟩
        · exact .inl (.inr (.inr (.inl ⟨o, (fastSend_fast nid s).2.2.2.1.trans h1, h2⟩)))
        · exact .inl (.inr (.inr (.inr (.inr (.inr ⟨v, (fastSend_fast nid s).2.2.2.2.2.1.trans h1,
            (fastSend_fast nid s).2.2.2.1.trans h2, h3⟩)))))
        · refine .inr (.inr (.inl ⟨b, ?_, (fastSend_fast nid s).2.2.2.1.trans h2, h3⟩))
          rw [(fastSend_fast nid s).2.2.2.2.1]
          exact h1
        · refine .inr (.inr (.inr (.inl ⟨b, m, ?_, (fastSend_fast nid s).2.2.2.1.trans h2,
            (fastSend_fast nid s).2.2.2.2.2.1.trans h3, h4, h5, h6⟩)))
          rw [(fastSend_fast nid s).2.2.2.2.1]
          exact h1
        · refine .inr (.inr (.inr (.inr (.inl ⟨b, m, ?_, (fastSend_fast nid s).2.2.2.1.trans h2,
            (sendInput_choose_vote nid s).2.1 ▸ h3, h4, h5, h6⟩))))
          rw [(fastSend_fast nid s).2.2.2.2.1]
          exact h1
    · unfold Fast.sendFlush at h
      split_ifs at h
      · exact .inl (.inr (.inl (List.mem_singleton.1 h)))
      · simp at h
  · split at h
    · next b hgs hgf hlc =>
      have hg3 : p3F.grp.state = some (some b) := by
        dsimp only [p3F]
        rw [Fast.sendFlush_fields, Fast.castVote_fields]
        dsimp only
        unfold preCast
        rw [Fast.sendEarly_fields, Fast.sendInput_fields, Fast.choose_fields]
        change (s.fast.grp.fix s.fast.pick.isNone (s.troOutputs.lookup 0).isSome).1.state = some (some b)
        exact hgf
      have hci : Node.candInput { s with fast := p3F } = some b.2 := by
        unfold Node.candInput
        simp [hg3]
      rcases List.mem_cons.1 h with rfl | h
      · refine .inr (.inr (.inr (.inr (.inr (.inr ⟨b, ?_, ?_, rfl⟩)))))
        · rw [(fastSend_fast nid s).2.2.2.2.1]
          exact hgf
        · change (p3F.lock.send (Node.candInput { s with fast := p3F })
              (s.troOutputs.lookup 0).isSome).1.cand = some b.2
          rw [hci, (Lock.send_fields _ _ _).2.2.1]
          simp [Lock.sendCand, hlc]
      · have hm : p ∈ (p3F.lock.send (Node.candInput { s with fast := p3F })
              (s.troOutputs.lookup 0).isSome).2 := by
          rw [hci]
          exact List.mem_append_right _ h
        rcases Lock.mem_send hm with h1 | h1 | h1
        · exact .inr (.inl (.inl h1))
        · exact .inr (.inl (.inr (.inl h1)))
        · exact .inr (.inl (.inr (.inr (.inl h1))))
    · next _ _ hlc _ =>
      cases hci : Node.candInput { s with fast := p3F } with
      | none =>
        rw [hci] at h
        rcases List.mem_append.1 h with h | h
        · obtain ⟨o, h1, h2⟩ := Group.mem_fix h
          refine .inr (.inr (.inr (.inr (.inr (.inl ⟨o, ?_, h2⟩)))))
          rw [(fastSend_fast nid s).2.2.2.2.1]
          exact h1
        · rw [← hci] at h
          rcases Lock.mem_send h with h1 | h1 | h1
          · exact .inr (.inl (.inl h1))
          · exact .inr (.inl (.inr (.inl h1)))
          · exact .inr (.inl (.inr (.inr (.inl h1))))
      | some v =>
        rw [hci] at h
        rcases List.mem_append.1 h with h | h
        · obtain ⟨o, h1, h2⟩ := Group.mem_fix h
          refine .inr (.inr (.inr (.inr (.inr (.inl ⟨o, ?_, h2⟩)))))
          rw [(fastSend_fast nid s).2.2.2.2.1]
          exact h1
        · rcases List.mem_cons.1 h with rfl | h
          · have hcand_eq : (s.fastSend nid).1.fast.lock.cand = some v := by
              change (p3F.lock.send (Node.candInput { s with fast := p3F })
                  (s.troOutputs.lookup 0).isSome).1.cand = some v
              rw [hci, (Lock.send_fields _ _ _).2.2.1]
              simp [Lock.sendCand, hlc]
            split_ifs with hear heu hbal hself
            · cases he : p3F.early with
              | none => simp [he] at hear
              | some e =>
                rw [he] at hear
                have hev : e = v := encode_inj_iff.1 (by simpa [bytesEqual_eq] using hear)
                cases hu : p3F.earlyUnanimous with
                | none => simp [hu] at heu
                | some u =>
                  rw [hu] at heu
                  have huv : u = v := encode_inj_iff.1 (by simpa [bytesEqual_eq] using heu)
                  exact .inr (.inl (.inr (.inr (.inr (.inr (.inl ⟨v,
                    (fastSend_fast nid s).2.2.2.2.2.1.trans (hp3_early.symm.trans (hev ▸ he)),
                    fun k hk => hp3_earlyMsgs ▸ Fast.earlyUnanimous_spec (huv ▸ hu) k hk,
                    hcand_eq, rfl⟩))))))
            · cases he : p3F.early with
              | none => simp [he] at hear
              | some e =>
                rw [he] at hear
                have hev : e = v := encode_inj_iff.1 (by simpa [bytesEqual_eq] using hear)
                exact .inr (.inl (.inr (.inr (.inr (.inl ⟨v,
                  (fastSend_fast nid s).2.2.2.2.2.1.trans (hp3_early.symm.trans (hev ▸ he)),
                  hcand_eq, rfl⟩)))))
            · cases hb : p3F.grp.ballot with
              | none => simp [hb] at hbal
              | some b =>
                rw [hb] at hbal
                have hbv : b.2 = v := encode_inj_iff.1 (by simpa [bytesEqual_eq] using hbal)
                refine .inr (.inl (.inr (.inr (.inr (.inr (.inr (.inl ⟨b, ?_, hbv ▸ hcand_eq, rfl⟩)))))))
                rw [(fastSend_fast nid s).2.2.2.2.1]
                exact hp3_bal.symm.trans hb
            · have hs2 := (Bool.and_eq_true _ _ ▸ hself).2
              cases hp : s.proposal with
              | none => simp [hp] at hs2
              | some prop =>
                rw [hp] at hs2
                have hpeq : prop = v := encode_inj_iff.1 (by simpa [bytesEqual_eq] using hs2)
                exact .inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr ⟨v, congrArg some hpeq, hcand_eq, rfl⟩)))))))
            · exact .inr (.inl (.inl ⟨v, hcand_eq, rfl⟩))
          · have hm : p ∈ (p3F.lock.send (Node.candInput { s with fast := p3F })
                  (s.troOutputs.lookup 0).isSome).2 := by
              rw [hci]
              exact List.mem_append_right _ h
            rcases Lock.mem_send hm with h1 | h1 | h1
            · exact .inr (.inl (.inl h1))
            · exact .inr (.inl (.inr (.inl h1)))
            · exact .inr (.inl (.inr (.inr (.inl h1))))
    · rcases List.mem_append.1 h with h | h
      · obtain ⟨o, h1, h2⟩ := Group.mem_fix h
        refine .inr (.inr (.inr (.inr (.inr (.inl ⟨o, ?_, h2⟩)))))
        rw [(fastSend_fast nid s).2.2.2.2.1]
        exact h1
      · rcases Lock.mem_send h with h1 | h1 | h1
        · exact .inr (.inl (.inl h1))
        · exact .inr (.inl (.inr (.inl h1)))
        · exact .inr (.inl (.inr (.inr (.inl h1))))

variable [ConsensusValSerial] in
/-- A new ballot and a new state are sent (with compact `CastEarly`/`CastSelf` and `StateConfirm`). -/
theorem fastSend_grp_new {nid : ℕ} {s : Node} :
    (∀ b, (s.fastSend nid).1.fast.grp.ballot = some b →
      s.fast.grp.ballot = some b ∨
      encodeCast b ∈ (s.fastSend nid).2 ∨
      (∃ m : UInt8, m.toNat < 128 ∧ b.1 = maskToList m.toNat ∧
        (s.fastSend nid).1.fast.early = some b.2 ∧ encodeCastEarly m ∈ (s.fastSend nid).2) ∨
      (∃ m : UInt8, m.toNat < 128 ∧ b.1 = maskToList m.toNat ∧
        (s.fastSend nid).1.fast.inSent = true ∧ encodeCastSelf m ∈ (s.fastSend nid).2)) ∧
    ∀ o, (s.fastSend nid).1.fast.grp.state = some o →
      s.fast.grp.state = some o ∨ encodeState o ∈ (s.fastSend nid).2 ∨
      (∃ b, o = some b ∧ encodeStateConfirm ∈ (s.fastSend nid).2) := by
  have hfix : { s.fast with
      grp := (s.fast.grp.fix s.fast.pick.isNone (s.troOutputs.lookup 0).isSome).1 } = s.fixed := rfl
  have hmemCast : ∀ q, q ∈ ((s.preCast nid).castVote nid s.validVotes
      (s.troOutputs.lookup 0).isSome).2 → q ∈ (s.fastSend nid).2 := fun q hq => by
    unfold Node.fastSend; dsimp only; rw [hfix]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hq))
  have hinSent_eq : (s.fastSend nid).1.fast.inSent = (s.preCast nid).inSent := by
    unfold Node.fastSend; dsimp only; rw [hfix, Fast.sendFlush_fields, Fast.castVote_fields]
  rw [(fastSend_fast nid s).2.2.2.2.1]
  refine ⟨fun b h => ?_, fun o ho => ?_⟩
  · have h1 := Fast.castVote_new h
    rw [(sendInput_choose_vote nid s).2.2.1] at h1
    rcases h1 with h1 | h1 | ⟨m, hlt, hml, hear, hmem⟩ | ⟨m, hlt, hml, hin, hmem⟩
    · exact .inl h1
    · exact .inr (.inl (hmemCast _ h1))
    · exact .inr (.inr (.inl ⟨m, hlt, hml, (fastSend_fast nid s).2.2.2.2.2.1.trans hear, hmemCast _ hmem⟩))
    · exact .inr (.inr (.inr ⟨m, hlt, hml, hinSent_eq.trans hin, hmemCast _ hmem⟩))
  · rcases Group.fix_new ho with h | h
    · exact .inl h
    · unfold Node.fastSend
      dsimp only
      split
      · next b hgs hgf hlc =>
        have heq : o = some b := Option.some.inj (ho.symm.trans hgf)
        exact .inr (.inr ⟨b, heq, List.mem_append_right _ List.mem_cons_self⟩)
      · cases Node.candInput _
        · exact .inr (.inl (List.mem_append_right _ (List.mem_append_left _ h)))
        · exact .inr (.inl (List.mem_append_right _ (List.mem_append_left _ h)))
      · exact .inr (.inl (List.mem_append_right _ (List.mem_append_left _ h)))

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
theorem decodeActivated_input (q : ByteString) : decodeActivated (1 :: q) = none := rfl

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
theorem decodeActivated_encodeInput (v : ConsensusVal) :
    decodeActivated (encodeInput v) = none := rfl

omit [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
theorem decodeActivated_encodeFlush :
    decodeActivated encodeFlush = none := rfl

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
theorem decodeActivated_encodeVote (o : Option ConsensusVal) :
    decodeActivated (encodeVote o) = none := by
  cases o <;> rfl

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
theorem decodeActivated_encodeEarly (v : ConsensusVal) :
    decodeActivated (encodeEarly v) = none := rfl

omit [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
theorem decodeActivated_encodeVoteEarly :
    decodeActivated encodeVoteEarly = none := rfl

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
theorem encodeCast_ne_nil (b : Ballot) : encodeCast b ≠ [] := by
  unfold encodeCast; dsimp only; split_ifs <;> simp

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
theorem encodeCast_ne_head_lt26 (b : Ballot) (t : UInt8) (q : ByteString)
    (hlt : t.toNat < 26) (hne8 : t ≠ 8) : encodeCast b ≠ t :: q := by
  unfold encodeCast; dsimp only; split_ifs
  · intro h
    have h1 := congrArg UInt8.toNat (List.cons.inj h).1
    have hltm := listToMask_lt b.1
    rw [show (26 + listToMask b.1).toUInt8.toNat = 26 + listToMask b.1 by
      simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 26 + listToMask b.1 < 256)]] at h1
    omega
  · intro h; exact hne8 (List.cons.inj h).1.symm

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
theorem encodeCast_ne_singleton (b : Ballot) (b0 : UInt8) : encodeCast b ≠ [b0] := by
  unfold encodeCast; dsimp only; split_ifs with hc
  · have h2 := (Bool.and_eq_true _ _ ▸ hc).2
    cases hev : ConsensusValSerial.encode b.2 with
    | nil => rw [hev] at h2; cases h2
    | cons c cs => simp
  · unfold encodeBallot; dsimp only; split_ifs <;> simp

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
theorem encodeCast_eq_8 {b : Ballot} {q : ByteString} (h : encodeCast b = 8 :: q) :
    q = encodeBallot b := by
  unfold encodeCast at h; dsimp only at h; split_ifs at h
  · have h1 := congrArg UInt8.toNat (List.cons.inj h).1
    have hltm := listToMask_lt b.1
    rw [show (26 + listToMask b.1).toUInt8.toNat = 26 + listToMask b.1 by
      simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 26 + listToMask b.1 < 256)]] at h1
    change 26 + listToMask b.1 = 8 at h1; omega
  · exact (List.cons.inj h).2.symm

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
theorem encodeCast_eq_compact {b : Ballot} {b0 c : UInt8} {cs : ByteString}
    (h : encodeCast b = b0 :: c :: cs) (hge : 26 ≤ b0.toNat) :
    b.1 = maskToList (b0.toNat - 26) ∧ c :: cs = ConsensusValSerial.encode b.2 := by
  unfold encodeCast at h; dsimp only at h; split_ifs at h with hc
  · have h1 := congrArg UInt8.toNat (List.cons.inj h).1
    have h2 := (List.cons.inj h).2
    have hltm := listToMask_lt b.1
    rw [show (26 + listToMask b.1).toUInt8.toNat = 26 + listToMask b.1 by
      simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 26 + listToMask b.1 < 256)]] at h1
    have hbm : b.1 = maskToList (listToMask b.1) := of_decide_eq_true (Bool.and_eq_true _ _ ▸ hc).1
    exact ⟨by rw [show b0.toNat - 26 = listToMask b.1 by omega]; exact hbm, h2.symm⟩
  · have h1 := congrArg UInt8.toNat (List.cons.inj h).1
    change 8 = b0.toNat at h1; omega

omit [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
theorem encodeCastEarly_ne_nil (m : UInt8) : encodeCastEarly m ≠ [] := by
  unfold encodeCastEarly; split_ifs <;> simp

omit [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
theorem encodeCastEarly_ne_head_lt26 (m t : UInt8) (q : ByteString)
    (hlt : t.toNat < 26) (hne18 : t ≠ 18) : encodeCastEarly m ≠ t :: q := by
  unfold encodeCastEarly; split_ifs with hc
  · intro h
    have hltm : m.toNat < 128 := of_decide_eq_true (Bool.and_eq_true _ _ ▸ hc).2
    have h1 := congrArg UInt8.toNat (List.cons.inj h).1
    rw [show (154 + m.toNat / 2).toUInt8.toNat = 154 + m.toNat / 2 by
      simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 154 + m.toNat / 2 < 256)]] at h1
    omega
  · intro h; exact hne18 (List.cons.inj h).1.symm

omit [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
theorem encodeCastEarly_ne_cons2_ge26 (m b0 c : UInt8) (cs : ByteString)
    (hge : 26 ≤ b0.toNat) : encodeCastEarly m ≠ b0 :: c :: cs := by
  unfold encodeCastEarly; split_ifs
  · simp
  · intro h
    have h1 := congrArg UInt8.toNat (List.cons.inj h).1
    change 18 = b0.toNat at h1; omega

omit [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
theorem encodeCastEarly_eq_18 {m b0 : UInt8} (h : encodeCastEarly m = [18, b0]) : b0 = m := by
  unfold encodeCastEarly at h; split_ifs at h
  · simp at h
  · exact (List.cons.inj (List.cons.inj h).2).1.symm

omit [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
theorem encodeCastEarly_eq_singleton {m b0 : UInt8} (h : encodeCastEarly m = [b0]) :
    154 ≤ b0.toNat ∧ b0.toNat < 218 ∧ m.toNat = 2 * (b0.toNat - 154) + 1 := by
  unfold encodeCastEarly at h; split_ifs at h with hc
  · have hodd : m.toNat % 2 = 1 := of_decide_eq_true (Bool.and_eq_true _ _ ▸ hc).1
    have hltm : m.toNat < 128 := of_decide_eq_true (Bool.and_eq_true _ _ ▸ hc).2
    have h1 := congrArg UInt8.toNat (List.cons.inj h).1
    rw [show (154 + m.toNat / 2).toUInt8.toNat = 154 + m.toNat / 2 by
      simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 154 + m.toNat / 2 < 256)]] at h1
    omega
  · simp at h

omit [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
theorem encodeCastSelf_ne_nil (m : UInt8) : encodeCastSelf m ≠ [] := by
  simp [encodeCastSelf]

omit [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
theorem encodeCastSelf_ne_head_lt26 (m t : UInt8) (q : ByteString)
    (hlt : t.toNat < 26) : encodeCastSelf m ≠ t :: q := by
  unfold encodeCastSelf
  intro h
  have h1 := congrArg UInt8.toNat (List.cons.inj h).1
  have hltm : m.toNat % 128 < 128 := Nat.mod_lt _ (by omega)
  rw [show (26 + m.toNat % 128).toUInt8.toNat = 26 + m.toNat % 128 by
    simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 26 + m.toNat % 128 < 256)]] at h1
  omega

omit [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
theorem encodeCastSelf_ne_cons2 (m b0 c : UInt8) (cs : ByteString) :
    encodeCastSelf m ≠ b0 :: c :: cs := by
  simp [encodeCastSelf]

omit [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
theorem encodeCastSelf_eq_singleton {m b0 : UInt8} (hlt : m.toNat < 128)
    (h : encodeCastSelf m = [b0]) :
    26 ≤ b0.toNat ∧ b0.toNat < 154 ∧ m.toNat = b0.toNat - 26 := by
  unfold encodeCastSelf at h
  have h1 := congrArg UInt8.toNat (List.cons.inj h).1
  rw [Nat.mod_eq_of_lt hlt,
    show (26 + m.toNat).toUInt8.toNat = 26 + m.toNat by
      simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 26 + m.toNat < 256)]] at h1
  omega

omit [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
theorem not_isCastPayload_nil : ¬ IsCastPayload [] := by
  rintro (⟨q, h⟩ | ⟨b0, h⟩ | ⟨b0, -, -, h⟩ | ⟨b0, c, cs, -, -, h⟩) <;> cases h

omit [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
theorem not_isCastPayload_head_lt26 {t : UInt8} {q : ByteString}
    (hlt : t.toNat < 26) (hne8 : t ≠ 8) (hne18 : t ≠ 18) : ¬ IsCastPayload (t :: q) := by
  rintro (⟨q', h⟩ | ⟨b0, h⟩ | ⟨b0, hge, -, h⟩ | ⟨b0, c, cs, hge, -, h⟩)
  · exact hne8 (List.cons.inj h).1
  · exact hne18 (List.cons.inj h).1
  · have := congrArg UInt8.toNat (List.cons.inj h).1; omega
  · have := congrArg UInt8.toNat (List.cons.inj h).1; omega

/-- The messages of `J`: a send by an honest node broadcasts `<Activated, r>` for the newly
activated rounds, its input, its 1-byte flush, its vote, lock messages, and group messages;
byzantine nodes send anything. -/
theorem step_sent {st st' : (impl f).State} (h : (impl f).sem.step st st') :
    ∀ msg ∈ st'.1.1.sent, msg ∈ st.1.1.sent ∨ nodeIsByz msg.1 = true ∨
      (∃ r ∈ ((impl f).node st msg.1).activate.2, msg.2 = encodeActivated r ∧
        (impl f).node st' msg.1 = (((impl f).node st msg.1).activate.1.fastSend msg.1).1) ∨
      (∃ v, ((impl f).node st msg.1).proposal = some v ∧ msg.2 = encodeInput v) ∨
      (msg.2 = encodeFlush) ∨
      (∃ o, ((impl f).node st' msg.1).fast.vote = some o ∧ msg.2 = encodeVote o) ∨
      (∃ v, ((impl f).node st' msg.1).fast.early = some v ∧ msg.2 = encodeEarly v) ∨
      (∃ v, ((impl f).node st' msg.1).fast.early = some v ∧
        (msg.1, v) ∈ ((impl f).node st msg.1).fast.inMsgs ∧ msg.2 = encodeEarlySelf) ∨
      (∃ v, ((impl f).node st' msg.1).fast.early = some v ∧
        ((impl f).node st' msg.1).fast.vote = some (some v) ∧ msg.2 = encodeVoteEarly) ∨
      (∃ v, ((impl f).node st' msg.1).fast.lock.cand = some v ∧ msg.2 = encodeCand v) ∨
      (∃ o, ((impl f).node st' msg.1).fast.lock.mark = some o ∧ msg.2 = encodeMark o) ∨
      (∃ v, ((impl f).node st' msg.1).fast.lock.cand = some v ∧
        ((impl f).node st' msg.1).fast.lock.mark = some (some v) ∧ msg.2 = encodeMarkSelf) ∨
      (∃ v, ((impl f).node st' msg.1).fast.early = some v ∧
        ((impl f).node st' msg.1).fast.lock.cand = some v ∧ msg.2 = encodeCandEarly) ∨
      (∃ v, ((impl f).node st' msg.1).fast.early = some v ∧
        (∀ k ∈ participants, (k, v) ∈ ((impl f).node st' msg.1).fast.earlyMsgs) ∧
        ((impl f).node st' msg.1).fast.lock.cand = some v ∧ msg.2 = encodeDecEarly) ∨
      (∃ b, ((impl f).node st' msg.1).fast.grp.ballot = some b ∧
        ((impl f).node st' msg.1).fast.lock.cand = some b.2 ∧ msg.2 = encodeCandBallot) ∨
      (∃ v, ((impl f).node st msg.1).proposal = some v ∧
        ((impl f).node st' msg.1).fast.lock.cand = some v ∧ msg.2 = encodeCandSelf) ∨
      (∃ b, ((impl f).node st' msg.1).fast.grp.ballot = some b ∧
        ((impl f).node st' msg.1).fast.vote = some none ∧ msg.2 = encodeCast b) ∨
      (∃ (b : Ballot) (m : UInt8), ((impl f).node st' msg.1).fast.grp.ballot = some b ∧
        ((impl f).node st' msg.1).fast.vote = some none ∧
        ((impl f).node st' msg.1).fast.early = some b.2 ∧
        m.toNat < 128 ∧ b.1 = maskToList m.toNat ∧ msg.2 = encodeCastEarly m) ∨
      (∃ (b : Ballot) (m : UInt8), ((impl f).node st' msg.1).fast.grp.ballot = some b ∧
        ((impl f).node st' msg.1).fast.vote = some none ∧
        (msg.1, b.2) ∈ ((impl f).node st msg.1).fast.inMsgs ∧
        m.toNat < 128 ∧ b.1 = maskToList m.toNat ∧ msg.2 = encodeCastSelf m) ∨
      (∃ o, ((impl f).node st' msg.1).fast.grp.state = some o ∧ msg.2 = encodeState o) ∨
      (∃ b, ((impl f).node st' msg.1).fast.grp.state = some (some b) ∧
        ((impl f).node st' msg.1).fast.lock.cand = some b.2 ∧ msg.2 = encodeStateConfirm) := by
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
            · rcases Node.mem_fastSend hp with
                (⟨v, hv, rfl⟩ | rfl | ⟨o, ho, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨v, hev, hin, rfl⟩ | ⟨v, hev, hv, rfl⟩) |
                (⟨v, hv, rfl⟩ | ⟨o, ho, rfl⟩ | ⟨v, hc, hm', rfl⟩ | ⟨v, hev, hc, rfl⟩ |
                  ⟨v, hev, hall, hc, rfl⟩ | ⟨b, hb, hc, rfl⟩ | ⟨v, hpr, hc, rfl⟩) |
                (⟨b, hb, hv, rfl⟩ | ⟨b, m, hb, hv, hev, hlt, hml, rfl⟩ |
                  ⟨b, m, hb, hv, hin, hlt, hml, rfl⟩ | ⟨o, ho, rfl⟩ | ⟨b, hs, hc, rfl⟩)
              · rw [(Node.activate_eq _).1] at hv
                exact .inr (.inr (.inr (.inl ⟨v, hv, rfl⟩)))
              · exact .inr (.inr (.inr (.inr (.inl rfl))))
              · refine .inr (.inr (.inr (.inr (.inr (.inl ⟨o, ?_, rfl⟩)))))
                exact (congrArg (fun x : Node => x.fast.vote) hnode).trans ho
              · refine .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨v, ?_, rfl⟩))))))
                exact (congrArg (fun x : Node => x.fast.early) hnode).trans hv
              · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨v, ?_, ?_, rfl⟩)))))))
                · exact (congrArg (fun x : Node => x.fast.early) hnode).trans hev
                · rw [(Node.activate_eq _).1] at hin; exact hin
              · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨v, ?_, ?_, rfl⟩))))))))
                · exact (congrArg (fun x : Node => x.fast.early) hnode).trans hev
                · exact (congrArg (fun x : Node => x.fast.vote) hnode).trans hv
              · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨v, ?_, rfl⟩)))))))))
                exact (congrArg (fun x : Node => x.fast.lock.cand) hnode).trans hv
              · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨o, ?_, rfl⟩))))))))))
                exact (congrArg (fun x : Node => x.fast.lock.mark) hnode).trans ho
              · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨v, ?_, ?_, rfl⟩)))))))))))
                · exact (congrArg (fun x : Node => x.fast.lock.cand) hnode).trans hc
                · exact (congrArg (fun x : Node => x.fast.lock.mark) hnode).trans hm'
              · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨v, ?_, ?_, rfl⟩))))))))))))
                · exact (congrArg (fun x : Node => x.fast.early) hnode).trans hev
                · exact (congrArg (fun x : Node => x.fast.lock.cand) hnode).trans hc
              · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨v, ?_, ?_, ?_, rfl⟩)))))))))))))
                · exact (congrArg (fun x : Node => x.fast.early) hnode).trans hev
                · intro k hk; rw [congrArg (fun x : Node => x.fast.earlyMsgs) hnode]; exact hall k hk
                · exact (congrArg (fun x : Node => x.fast.lock.cand) hnode).trans hc
              · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨b, ?_, ?_, rfl⟩))))))))))))))
                · exact (congrArg (fun x : Node => x.fast.grp.ballot) hnode).trans hb
                · exact (congrArg (fun x : Node => x.fast.lock.cand) hnode).trans hc
              · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨v, ?_, ?_, rfl⟩)))))))))))))))
                · rw [(Node.activate_eq _).1] at hpr; exact hpr
                · exact (congrArg (fun x : Node => x.fast.lock.cand) hnode).trans hc
              · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨b, ?_, ?_, rfl⟩))))))))))))))))
                · exact (congrArg (fun x : Node => x.fast.grp.ballot) hnode).trans hb
                · exact (congrArg (fun x : Node => x.fast.vote) hnode).trans hv
              · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨b, m, ?_, ?_, ?_, hlt, hml, rfl⟩)))))))))))))))))
                · exact (congrArg (fun x : Node => x.fast.grp.ballot) hnode).trans hb
                · exact (congrArg (fun x : Node => x.fast.vote) hnode).trans hv
                · exact (congrArg (fun x : Node => x.fast.early) hnode).trans hev
              · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨b, m, ?_, ?_, ?_, hlt, hml, rfl⟩))))))))))))))))))
                · exact (congrArg (fun x : Node => x.fast.grp.ballot) hnode).trans hb
                · exact (congrArg (fun x : Node => x.fast.vote) hnode).trans hv
                · rw [(Node.activate_eq _).1] at hin; exact hin
              · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨o, ?_, rfl⟩)))))))))))))))))))
                exact (congrArg (fun x : Node => x.fast.grp.state) hnode).trans ho
              · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨b, ?_, ?_, rfl⟩)))))))))))))))))))
                · exact (congrArg (fun x : Node => x.fast.grp.state) hnode).trans hs
                · exact (congrArg (fun x : Node => x.fast.lock.cand) hnode).trans hc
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
        ∃ msg ∈ st.1.1.sent, (impl f).node st' n = ((impl f).node st n).handleMsg msg)) := by
  rcases step_fast hstep n with e1 | ⟨hn, e1 | ⟨msg, hm, e1⟩⟩
  · rw [e1]
    exact .inl rfl
  · refine .inr ⟨hn, .inl ⟨e1, ?_⟩⟩
    rw [e1]
    exact (Node.fastSend_lock _ _).1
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
    ((impl f).node st n).fast.lock.markSelfMsgs ⊆ ((impl f).node st' n).fast.lock.markSelfMsgs ∧
    ((impl f).node st n).fast.lock.candEarlyMsgs ⊆ ((impl f).node st' n).fast.lock.candEarlyMsgs ∧
    ((impl f).node st n).fast.lock.candBallotMsgs ⊆ ((impl f).node st' n).fast.lock.candBallotMsgs ∧
    ((impl f).node st n).fast.lock.candSelfMsgs ⊆ ((impl f).node st' n).fast.lock.candSelfMsgs := by
  rcases step_lock hstep n with e1 | ⟨-, ⟨-, e1⟩ | ⟨msg, -, e1⟩⟩
  · rw [e1]
    exact ⟨fun _ h => h, fun _ h => h, fun _ h => h, List.Subset.refl _, List.Subset.refl _,
      List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
  · rw [e1]
    have hms : ((((impl f).node st n).fast.lock.send
        (((impl f).node st n).fastSend n).1.candInput
        (((impl f).node st n).troOutputs.lookup 0).isSome).1).markSelfMsgs =
        ((impl f).node st n).fast.lock.markSelfMsgs ∧
      ((((impl f).node st n).fast.lock.send
        (((impl f).node st n).fastSend n).1.candInput
        (((impl f).node st n).troOutputs.lookup 0).isSome).1).candEarlyMsgs =
        ((impl f).node st n).fast.lock.candEarlyMsgs ∧
      ((((impl f).node st n).fast.lock.send
        (((impl f).node st n).fastSend n).1.candInput
        (((impl f).node st n).troOutputs.lookup 0).isSome).1).candBallotMsgs =
        ((impl f).node st n).fast.lock.candBallotMsgs ∧
      ((((impl f).node st n).fast.lock.send
        (((impl f).node st n).fastSend n).1.candInput
        (((impl f).node st n).troOutputs.lookup 0).isSome).1).candSelfMsgs =
        ((impl f).node st n).fast.lock.candSelfMsgs := by
      unfold Lock.send
      dsimp only
      rw [Lock.close_fields, Lock.sendMark_fields, Lock.sendCand_fields]
      exact ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨fun _ h => Lock.send_cand_mono h, fun _ h => Lock.send_mark_mono h,
      fun _ h => Lock.send_value_mono h, ?_, ?_, hms.1 ▸ List.Subset.refl _,
      hms.2.1 ▸ List.Subset.refl _, hms.2.2.1 ▸ List.Subset.refl _, hms.2.2.2 ▸ List.Subset.refl _⟩
    · rw [(Lock.send_fields _ _ _).1]
    · rw [(Lock.send_fields _ _ _).2.1]
  · rw [e1]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -, -, -, -, -⟩ := Node.handleMsg_lock msg ((impl f).node st n)
    exact ⟨fun _ h => h1.trans h, fun _ h => h2.trans h, fun _ h => h3.trans h, h4, h5, h6, h7, h8, h9⟩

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
    exact (Node.handleMsg_fast _ _).2.2.1

/-- The recorded inputs are kept. -/
theorem step_inMsgs_mono {st st' : (impl f).State} (hstep : (impl f).sem.step st st') (n : ℕ) :
    ((impl f).node st n).fast.inMsgs ⊆ ((impl f).node st' n).fast.inMsgs := by
  rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, -, e1⟩⟩
  · rw [e1]
  · rw [e1, (Node.fastSend_fast _ _).1]
  · rw [e1]
    exact Node.handleMsg_inMsgs_mono msg _

/-- An early vote, once cast, is kept. -/
theorem step_early_mono {st st' : (impl f).State} (hstep : (impl f).sem.step st st') {n : ℕ}
    {v : ConsensusVal} (h : ((impl f).node st n).fast.early = some v) :
    ((impl f).node st' n).fast.early = some v := by
  rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, -, e1⟩⟩
  · rw [e1]
    exact h
  · rw [e1]
    exact Node.fastSend_early_mono h
  · rw [e1, (Node.handleMsg_fast _ _).2.2.2.1]
    exact h

/-- The recorded early votes are kept. -/
theorem step_earlyMsgs_mono {st st' : (impl f).State} (hstep : (impl f).sem.step st st') (n : ℕ) :
    ((impl f).node st n).fast.earlyMsgs ⊆ ((impl f).node st' n).fast.earlyMsgs := by
  rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, -, e1⟩⟩
  · rw [e1]
  · rw [e1, (Node.fastSend_fast _ _).2.2.2.2.2.2.1]
  · rw [e1]
    exact (Node.handleMsg_fast _ _).2.2.2.2.1

/-- The recorded vote-early markers are kept. -/
theorem step_voteEarlyMsgs_mono {st st' : (impl f).State} (hstep : (impl f).sem.step st st') (n : ℕ) :
    ((impl f).node st n).fast.voteEarlyMsgs ⊆ ((impl f).node st' n).fast.voteEarlyMsgs := by
  rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, -, e1⟩⟩
  · rw [e1]
  · rw [e1, (Node.fastSend_fast _ _).2.2.2.2.2.2.2.1]
  · rw [e1]
    exact (Node.handleMsg_fast _ _).2.2.2.2.2.1

/-- The recorded early-self markers are kept. -/
theorem step_earlySelfMsgs_mono {st st' : (impl f).State} (hstep : (impl f).sem.step st st') (n : ℕ) :
    ((impl f).node st n).fast.earlySelfMsgs ⊆ ((impl f).node st' n).fast.earlySelfMsgs := by
  rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, -, e1⟩⟩
  · rw [e1]
  · rw [e1, (Node.fastSend_fast _ _).2.2.2.2.2.2.2.2.1]
  · rw [e1]
    exact (Node.handleMsg_fast _ _).2.2.2.2.2.2.1

/-- The recorded dec-early markers are kept. -/
theorem step_decEarlyMsgs_mono {st st' : (impl f).State} (hstep : (impl f).sem.step st st') (n : ℕ) :
    ((impl f).node st n).fast.decEarlyMsgs ⊆ ((impl f).node st' n).fast.decEarlyMsgs := by
  rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, -, e1⟩⟩
  · rw [e1]
  · rw [e1, (Node.fastSend_fast _ _).2.2.2.2.2.2.2.2.2]
  · rw [e1]
    exact (Node.handleMsg_fast _ _).2.2.2.2.2.2.2

/-- The recorded ballots are kept. -/
theorem step_ballotMsgs_mono {st st' : (impl f).State} (hstep : (impl f).sem.step st st') (n : ℕ) :
    ((impl f).node st n).fast.grp.ballotMsgs ⊆ ((impl f).node st' n).fast.grp.ballotMsgs := by
  rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, -, e1⟩⟩
  · rw [e1]
  · rw [e1, (Node.fastSend_fast _ _).2.2.2.2.1]
  · rw [e1]
    exact (Node.handleMsg_grp _ _).2.2.1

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
have proposed it. -/
def FastProposed (st : (impl f).State) (v : ConsensusVal) : Prop :=
  (∃ j, nodeIsByz j = false ∧ ((impl f).node st j).proposal = some v) ∨
    ∃ j ∈ participants, nodeIsByz j = true

/-- Invariants of the fast choice. Honest nodes send their proposal as input and their vote as vote,
and the recorded inputs and votes of honest nodes are their proposals and votes. The value of a vote
or of a choice is a valid vote and has been proposed. A node chooses after it has voted, and if it
has voted for `w`, it chooses `w` unless a weak quorum has voted otherwise. -/
structure FastInv (st : (impl f).State) : Prop where
  sent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ q, msg.2 = 1 :: q →
    ∃ v, ((impl f).node st msg.1).proposal = some v ∧ q = ConsensusValSerial.encode v
  recv : ∀ n, ∀ e ∈ ((impl f).node st n).fast.inMsgs, nodeIsByz e.1 = false →
    ((impl f).node st e.1).proposal = some e.2
  inNodup : ∀ n j v w, (j, v) ∈ ((impl f).node st n).fast.inMsgs →
    (j, w) ∈ ((impl f).node st n).fast.inMsgs → v = w
  blankSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → msg.2 = [3] →
    ((impl f).node st msg.1).fast.vote = some none
  voteSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ q, msg.2 = 4 :: q →
    ∃ v, ((impl f).node st msg.1).fast.vote = some (some v) ∧ q = ConsensusValSerial.encode v
  earlySent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ q, msg.2 = 13 :: q →
    ∃ v, ((impl f).node st msg.1).fast.early = some v ∧ q = ConsensusValSerial.encode v
  earlySelfSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → msg.2 = [17] →
    ∃ v, ((impl f).node st msg.1).fast.early = some v ∧
      ((impl f).node st msg.1).proposal = some v
  decEarlySent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → msg.2 = [21] →
    ∃ v, ((impl f).node st msg.1).fast.early = some v ∧
      ∀ k ∈ participants, (k, v) ∈ ((impl f).node st msg.1).fast.earlyMsgs
  voteEarlySent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → msg.2 = [14] →
    ∃ v, ((impl f).node st msg.1).fast.early = some v ∧
      ((impl f).node st msg.1).fast.vote = some (some v)
  castSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → IsCastPayload msg.2 →
    ((impl f).node st msg.1).fast.vote = some none
  earlySelfRecv : ∀ n, ∀ x ∈ ((impl f).node st n).fast.earlySelfMsgs, nodeIsByz x = false →
    ∃ v, ((impl f).node st x).fast.early = some v ∧ ((impl f).node st x).proposal = some v
  decEarlyRecv : ∀ n, ∀ x ∈ ((impl f).node st n).fast.decEarlyMsgs, nodeIsByz x = false →
    ∃ v, ((impl f).node st x).fast.early = some v ∧
      ∀ k ∈ participants, (k, v) ∈ ((impl f).node st x).fast.earlyMsgs
  earlyRecv : ∀ n, ∀ e ∈ ((impl f).node st n).fast.earlyMsgs, nodeIsByz e.1 = false →
    ((impl f).node st e.1).fast.early = some e.2
  voteEarlyRecv : ∀ n, ∀ x ∈ ((impl f).node st n).fast.voteEarlyMsgs, nodeIsByz x = false →
    ∃ v, ((impl f).node st x).fast.early = some v ∧ ((impl f).node st x).fast.vote = some (some v)
  voteRecv : ∀ n, ∀ e ∈ ((impl f).node st n).fast.voteMsgs, nodeIsByz e.1 = false →
    ((impl f).node st e.1).fast.vote = some e.2
  early : ∀ n v, ((impl f).node st n).fast.early = some v →
    n ∈ participants ∧ v ∈ ((impl f).node st n).validVotes ∧ FastProposed f st v ∧
      ∃ leader, participants.head? = some leader ∧ (leader, v) ∈ ((impl f).node st n).fast.inMsgs
  earlyVote : ∀ n v w, ((impl f).node st n).fast.early = some v →
    ((impl f).node st n).fast.vote = some (some w) → w = v
  vote : ∀ n v, ((impl f).node st n).fast.vote = some (some v) →
    n ∈ participants ∧ v ∈ ((impl f).node st n).validVotes ∧ FastProposed f st v
  pick : ∀ n v, ((impl f).node st n).fast.pick = some v →
    n ∈ participants ∧ v ∈ ((impl f).node st n).validVotes ∧ FastProposed f st v
  pickVote : ∀ n v, ((impl f).node st n).fast.pick = some v →
    ∃ o, ((impl f).node st n).fast.vote = some o ∧
      ∀ w, o = some w → v = w ∨ ((impl f).node st n).fast.Against w
  pickEarly : ∀ n v, ((impl f).node st n).fast.pick = some v →
    ∀ u, ((impl f).node st n).fast.early = some u →
      v = u ∨ ((impl f).node st n).fast.EarlyAgainst u

theorem das_fastInv {st : (impl f).State} (hval : (impl f).sem.ValidState st) : FastInv st := by
  induction hval with
  | init =>
    refine ⟨fun msg hm => ?_, fun n e h => ?_, fun n j v w h => ?_, fun msg hm => ?_,
      fun msg hm => ?_, fun msg hm => ?_, fun msg hm => ?_, fun msg hm => ?_, fun msg hm => ?_,
      fun msg hm => ?_, fun n x h => ?_, fun n x h => ?_, fun n e h => ?_,
      fun n x h => ?_, fun n e h => ?_, fun n v h => ?_, fun n v w h => ?_, fun n v h => ?_,
      fun n v h => ?_, fun n v h => ?_, fun n v h => ?_⟩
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
    have hrecv' : ∀ n, ∀ e ∈ ((impl f).node st' n).fast.inMsgs, nodeIsByz e.1 = false →
        ((impl f).node st' e.1).proposal = some e.2 := fun n e h hh => by
      have hold : e ∈ ((impl f).node st n).fast.inMsgs →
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
    have hearlySelfRecv' : ∀ n, ∀ x ∈ ((impl f).node st' n).fast.earlySelfMsgs, nodeIsByz x = false →
        ∃ v, ((impl f).node st' x).fast.early = some v ∧
          ((impl f).node st' x).proposal = some v := fun n x h hh => by
      have hold : x ∈ ((impl f).node st n).fast.earlySelfMsgs →
          ∃ v, ((impl f).node st' x).fast.early = some v ∧
            ((impl f).node st' x).proposal = some v := fun h => by
        obtain ⟨v, h1, h2⟩ := ih.earlySelfRecv n x h hh
        exact ⟨v, step_early_mono hstep h1, hpm _ _ h2⟩
      rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · rw [e1, (Node.fastSend_fast _ _).2.2.2.2.2.2.2.2.1] at h; exact hold h
      · rw [e1] at h
        rcases Node.handleMsg_earlySelfMsgs h with h | rfl
        · exact hold h
        · obtain ⟨v, h1, h2⟩ := ih.earlySelfSent _ hm hh rfl
          exact ⟨v, step_early_mono hstep h1, hpm _ _ h2⟩
    have hdecEarlyRecv' : ∀ n, ∀ x ∈ ((impl f).node st' n).fast.decEarlyMsgs, nodeIsByz x = false →
        ∃ v, ((impl f).node st' x).fast.early = some v ∧
          ∀ k ∈ participants, (k, v) ∈ ((impl f).node st' x).fast.earlyMsgs := fun n x h hh => by
      have hold : x ∈ ((impl f).node st n).fast.decEarlyMsgs →
          ∃ v, ((impl f).node st' x).fast.early = some v ∧
            ∀ k ∈ participants, (k, v) ∈ ((impl f).node st' x).fast.earlyMsgs := fun h => by
        obtain ⟨v, h1, h2⟩ := ih.decEarlyRecv n x h hh
        exact ⟨v, step_early_mono hstep h1, fun k hk => step_earlyMsgs_mono hstep x (h2 k hk)⟩
      rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · rw [e1, (Node.fastSend_fast _ _).2.2.2.2.2.2.2.2.2] at h; exact hold h
      · rw [e1] at h
        rcases Node.handleMsg_decEarlyMsgs h with h | rfl
        · exact hold h
        · obtain ⟨v, h1, h2⟩ := ih.decEarlySent _ hm hh rfl
          exact ⟨v, step_early_mono hstep h1, fun k hk => step_earlyMsgs_mono hstep _ (h2 k hk)⟩
    have hearlyRecv' : ∀ n, ∀ e ∈ ((impl f).node st' n).fast.earlyMsgs, nodeIsByz e.1 = false →
        ((impl f).node st' e.1).fast.early = some e.2 := fun n e h hh => by
      have hold : e ∈ ((impl f).node st n).fast.earlyMsgs →
          ((impl f).node st' e.1).fast.early = some e.2 := fun h =>
        step_early_mono hstep (ih.earlyRecv n e h hh)
      rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · rw [e1, (Node.fastSend_fast _ _).2.2.2.2.2.2.1] at h; exact hold h
      · rw [e1] at h
        rcases Node.handleMsg_earlyMsgs h with h | ⟨q, rfl, hd⟩ | ⟨hsrc, hes, hin'⟩
        · exact hold h
        · obtain ⟨v, h1, rfl⟩ := ih.earlySent _ hm hh q rfl
          rw [ConsensusValSerial.decode_encode] at hd
          rw [← hd]
          exact step_early_mono hstep h1
        · rw [← e1] at hes hin'
          have hhh : nodeIsByz msg.1 = false := hsrc ▸ hh
          obtain ⟨u, hu1, hu2⟩ := hearlySelfRecv' n msg.1 hes hhh
          have hu3 := hrecv' n (msg.1, e.2) hin' hhh
          have heq : e.2 = u := Option.some.inj (hu3.symm.trans hu2)
          rw [hsrc, heq]
          exact hu1
    have hvoteEarlyRecv' : ∀ n, ∀ x ∈ ((impl f).node st' n).fast.voteEarlyMsgs, nodeIsByz x = false →
        ∃ v, ((impl f).node st' x).fast.early = some v ∧
          ((impl f).node st' x).fast.vote = some (some v) := fun n x h hh => by
      have hold : x ∈ ((impl f).node st n).fast.voteEarlyMsgs →
          ∃ v, ((impl f).node st' x).fast.early = some v ∧
            ((impl f).node st' x).fast.vote = some (some v) := fun h => by
        obtain ⟨v, h1, h2⟩ := ih.voteEarlyRecv n x h hh
        exact ⟨v, step_early_mono hstep h1, step_vote_mono hstep h2⟩
      rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · rw [e1, (Node.fastSend_fast _ _).2.2.2.2.2.2.2.1] at h; exact hold h
      · rw [e1] at h
        rcases Node.handleMsg_voteEarlyMsgs h with h | rfl
        · exact hold h
        · obtain ⟨v, h1, h2⟩ := ih.voteEarlySent _ hm hh rfl
          exact ⟨v, step_early_mono hstep h1, step_vote_mono hstep h2⟩
    refine ⟨fun msg hm hh q hq => ?_, hrecv', fun n j v w hv hw => ?_,
      fun msg hm hh hq => ?_, fun msg hm hh q hq => ?_, fun msg hm hh q hq => ?_,
      fun msg hm hh hq => ?_, fun msg hm hh hq => ?_, fun msg hm hh hq => ?_,
      fun msg hm hh hq => ?_, hearlySelfRecv', hdecEarlyRecv', hearlyRecv', hvoteEarlyRecv',
      fun n e h hh => ?_, fun n v h => ?_, fun n v w hv hw => ?_, fun n v h => ?_,
      fun n v h => ?_, fun n v h => ?_, fun n v h u hu => ?_⟩
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, hv, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ |
          ⟨v, -, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, -, -, he⟩ | ⟨b, -, -, he⟩ | ⟨v, -, -, he⟩ |
          ⟨b, -, -, he⟩ | ⟨b, m, -, -, -, -, -, he⟩ | ⟨b, m, -, -, -, -, -, he⟩ |
          ⟨o, -, he⟩ | ⟨b, -, -, he⟩
      · obtain ⟨v, h1, h2⟩ := ih.sent msg hm hh q hq
        exact ⟨v, hpm _ _ h1, h2⟩
      · rw [hh] at hb; cases hb
      · rw [hq] at he; simp [encodeActivated] at he
      · rw [hq] at he
        simp only [encodeInput, List.cons.injEq, true_and] at he
        exact ⟨v, hpm _ _ hv, he⟩
      · rw [hq] at he; simp [encodeFlush] at he
      · rw [hq] at he; cases o <;> simp [encodeVote] at he
      · rw [hq] at he; simp [encodeEarly] at he
      · rw [hq] at he; simp [encodeEarlySelf] at he
      · rw [hq] at he; simp [encodeVoteEarly] at he
      · rw [hq] at he; simp [encodeCand] at he
      · rw [hq] at he; cases o <;> simp [encodeMark] at he
      · rw [hq] at he; simp [encodeMarkSelf] at he
      · rw [hq] at he; simp [encodeCandEarly] at he
      · rw [hq] at he; simp [encodeDecEarly] at he
      · rw [hq] at he; simp [encodeCandBallot] at he
      · rw [hq] at he; simp [encodeCandSelf] at he
      · exact absurd (hq ▸ he).symm (encodeCast_ne_head_lt26 _ 1 q (by decide) (by decide))
      · exact absurd (hq ▸ he).symm (encodeCastEarly_ne_head_lt26 _ 1 q (by decide) (by decide))
      · exact absurd (hq ▸ he).symm (encodeCastSelf_ne_head_lt26 _ 1 q (by decide))
      · rw [hq] at he; cases o <;> simp [encodeState] at he
      · rw [hq] at he; simp [encodeStateConfirm] at he
    · rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, -, e1⟩⟩
      · rw [e1] at hv hw; exact ih.inNodup n j v w hv hw
      · rw [e1, (Node.fastSend_fast _ _).1] at hv hw; exact ih.inNodup n j v w hv hw
      · rw [e1] at hv hw
        exact Node.handleMsg_inMsgs_nodup msg _ (ih.inNodup n) j v w hv hw
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, ho, he⟩ | ⟨v, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ |
          ⟨v, -, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, -, -, he⟩ | ⟨b, -, -, he⟩ | ⟨v, -, -, he⟩ |
          ⟨b, -, -, he⟩ | ⟨b, m, -, -, -, -, -, he⟩ | ⟨b, m, -, -, -, -, -, he⟩ |
          ⟨o, -, he⟩ | ⟨b, -, -, he⟩
      · exact step_vote_mono hstep (ih.blankSent msg hm hh hq)
      · rw [hh] at hb; cases hb
      · rw [hq] at he; simp [encodeActivated] at he
      · rw [hq] at he; simp [encodeInput] at he
      · rw [hq] at he; simp [encodeFlush] at he
      · rw [hq] at he
        cases o with
        | none => exact ho
        | some v => simp [encodeVote] at he
      · rw [hq] at he; simp [encodeEarly] at he
      · rw [hq] at he; simp [encodeEarlySelf] at he
      · rw [hq] at he; simp [encodeVoteEarly] at he
      · rw [hq] at he; simp [encodeCand] at he
      · rw [hq] at he; cases o <;> simp [encodeMark] at he
      · rw [hq] at he; simp [encodeMarkSelf] at he
      · rw [hq] at he; simp [encodeCandEarly] at he
      · rw [hq] at he; simp [encodeDecEarly] at he
      · rw [hq] at he; simp [encodeCandBallot] at he
      · rw [hq] at he; simp [encodeCandSelf] at he
      · exact absurd (hq ▸ he).symm (encodeCast_ne_head_lt26 _ 3 [] (by decide) (by decide))
      · exact absurd (hq ▸ he).symm (encodeCastEarly_ne_head_lt26 _ 3 [] (by decide) (by decide))
      · exact absurd (hq ▸ he).symm (encodeCastSelf_ne_head_lt26 _ 3 [] (by decide))
      · rw [hq] at he; cases o <;> simp [encodeState] at he
      · rw [hq] at he; simp [encodeStateConfirm] at he
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, ho, he⟩ | ⟨v, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ |
          ⟨v, -, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, -, -, he⟩ | ⟨b, -, -, he⟩ | ⟨v, -, -, he⟩ |
          ⟨b, -, -, he⟩ | ⟨b, m, -, -, -, -, -, he⟩ | ⟨b, m, -, -, -, -, -, he⟩ |
          ⟨o, -, he⟩ | ⟨b, -, -, he⟩
      · obtain ⟨v, h1, h2⟩ := ih.voteSent msg hm hh q hq
        exact ⟨v, step_vote_mono hstep h1, h2⟩
      · rw [hh] at hb; cases hb
      · rw [hq] at he; simp [encodeActivated] at he
      · rw [hq] at he; simp [encodeInput] at he
      · rw [hq] at he; simp [encodeFlush] at he
      · rw [hq] at he
        cases o with
        | none => simp [encodeVote] at he
        | some v =>
          simp only [encodeVote, List.cons.injEq, true_and] at he
          exact ⟨v, ho, he⟩
      · rw [hq] at he; simp [encodeEarly] at he
      · rw [hq] at he; simp [encodeEarlySelf] at he
      · rw [hq] at he; simp [encodeVoteEarly] at he
      · rw [hq] at he; simp [encodeCand] at he
      · rw [hq] at he; cases o <;> simp [encodeMark] at he
      · rw [hq] at he; simp [encodeMarkSelf] at he
      · rw [hq] at he; simp [encodeCandEarly] at he
      · rw [hq] at he; simp [encodeDecEarly] at he
      · rw [hq] at he; simp [encodeCandBallot] at he
      · rw [hq] at he; simp [encodeCandSelf] at he
      · exact absurd (hq ▸ he).symm (encodeCast_ne_head_lt26 _ 4 q (by decide) (by decide))
      · exact absurd (hq ▸ he).symm (encodeCastEarly_ne_head_lt26 _ 4 q (by decide) (by decide))
      · exact absurd (hq ▸ he).symm (encodeCastSelf_ne_head_lt26 _ 4 q (by decide))
      · rw [hq] at he; cases o <;> simp [encodeState] at he
      · rw [hq] at he; simp [encodeStateConfirm] at he
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, hv, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ |
          ⟨v, -, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, -, -, he⟩ | ⟨b, -, -, he⟩ | ⟨v, -, -, he⟩ |
          ⟨b, -, -, he⟩ | ⟨b, m, -, -, -, -, -, he⟩ | ⟨b, m, -, -, -, -, -, he⟩ |
          ⟨o, -, he⟩ | ⟨b, -, -, he⟩
      · obtain ⟨v, h1, h2⟩ := ih.earlySent msg hm hh q hq
        exact ⟨v, step_early_mono hstep h1, h2⟩
      · rw [hh] at hb; cases hb
      · rw [hq] at he; simp [encodeActivated] at he
      · rw [hq] at he; simp [encodeInput] at he
      · rw [hq] at he; simp [encodeFlush] at he
      · rw [hq] at he; cases o <;> simp [encodeVote] at he
      · rw [hq] at he
        simp only [encodeEarly, List.cons.injEq, true_and] at he
        exact ⟨v, hv, he⟩
      · rw [hq] at he; simp [encodeEarlySelf] at he
      · rw [hq] at he; simp [encodeVoteEarly] at he
      · rw [hq] at he; simp [encodeCand] at he
      · rw [hq] at he; cases o <;> simp [encodeMark] at he
      · rw [hq] at he; simp [encodeMarkSelf] at he
      · rw [hq] at he; simp [encodeCandEarly] at he
      · rw [hq] at he; simp [encodeDecEarly] at he
      · rw [hq] at he; simp [encodeCandBallot] at he
      · rw [hq] at he; simp [encodeCandSelf] at he
      · exact absurd (hq ▸ he).symm (encodeCast_ne_head_lt26 _ 13 q (by decide) (by decide))
      · exact absurd (hq ▸ he).symm (encodeCastEarly_ne_head_lt26 _ 13 q (by decide) (by decide))
      · exact absurd (hq ▸ he).symm (encodeCastSelf_ne_head_lt26 _ 13 q (by decide))
      · rw [hq] at he; cases o <;> simp [encodeState] at he
      · rw [hq] at he; simp [encodeStateConfirm] at he
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, he⟩ | ⟨v, hev, hin', he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ |
          ⟨v, -, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, -, -, he⟩ | ⟨b, -, -, he⟩ | ⟨v, -, -, he⟩ |
          ⟨b, -, -, he⟩ | ⟨b, m, -, -, -, -, -, he⟩ | ⟨b, m, -, -, -, -, -, he⟩ |
          ⟨o, -, he⟩ | ⟨b, -, -, he⟩
      · obtain ⟨v, h1, h2⟩ := ih.earlySelfSent msg hm hh hq
        exact ⟨v, step_early_mono hstep h1, hpm _ _ h2⟩
      · rw [hh] at hb; cases hb
      · rw [hq] at he; simp [encodeActivated] at he
      · rw [hq] at he; simp [encodeInput] at he
      · rw [hq] at he; simp [encodeFlush] at he
      · rw [hq] at he; cases o <;> simp [encodeVote] at he
      · rw [hq] at he; simp [encodeEarly] at he
      · exact ⟨v, hev, hpm _ _ (ih.recv msg.1 (msg.1, v) hin' hh)⟩
      · rw [hq] at he; simp [encodeVoteEarly] at he
      · rw [hq] at he; simp [encodeCand] at he
      · rw [hq] at he; cases o <;> simp [encodeMark] at he
      · rw [hq] at he; simp [encodeMarkSelf] at he
      · rw [hq] at he; simp [encodeCandEarly] at he
      · rw [hq] at he; simp [encodeDecEarly] at he
      · rw [hq] at he; simp [encodeCandBallot] at he
      · rw [hq] at he; simp [encodeCandSelf] at he
      · exact absurd (hq ▸ he).symm (encodeCast_ne_head_lt26 _ 17 [] (by decide) (by decide))
      · exact absurd (hq ▸ he).symm (encodeCastEarly_ne_head_lt26 _ 17 [] (by decide) (by decide))
      · exact absurd (hq ▸ he).symm (encodeCastSelf_ne_head_lt26 _ 17 [] (by decide))
      · rw [hq] at he; cases o <;> simp [encodeState] at he
      · rw [hq] at he; simp [encodeStateConfirm] at he
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ |
          ⟨v, -, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, hev, hall, -, he⟩ | ⟨b, -, -, he⟩ | ⟨v, -, -, he⟩ |
          ⟨b, -, -, he⟩ | ⟨b, m, -, -, -, -, -, he⟩ | ⟨b, m, -, -, -, -, -, he⟩ |
          ⟨o, -, he⟩ | ⟨b, -, -, he⟩
      · obtain ⟨v, h1, h2⟩ := ih.decEarlySent msg hm hh hq
        exact ⟨v, step_early_mono hstep h1, fun k hk => step_earlyMsgs_mono hstep _ (h2 k hk)⟩
      · rw [hh] at hb; cases hb
      · rw [hq] at he; simp [encodeActivated] at he
      · rw [hq] at he; simp [encodeInput] at he
      · rw [hq] at he; simp [encodeFlush] at he
      · rw [hq] at he; cases o <;> simp [encodeVote] at he
      · rw [hq] at he; simp [encodeEarly] at he
      · rw [hq] at he; simp [encodeEarlySelf] at he
      · rw [hq] at he; simp [encodeVoteEarly] at he
      · rw [hq] at he; simp [encodeCand] at he
      · rw [hq] at he; cases o <;> simp [encodeMark] at he
      · rw [hq] at he; simp [encodeMarkSelf] at he
      · rw [hq] at he; simp [encodeCandEarly] at he
      · exact ⟨v, hev, hall⟩
      · rw [hq] at he; simp [encodeCandBallot] at he
      · rw [hq] at he; simp [encodeCandSelf] at he
      · exact absurd (hq ▸ he).symm (encodeCast_ne_head_lt26 _ 21 [] (by decide) (by decide))
      · exact absurd (hq ▸ he).symm (encodeCastEarly_ne_head_lt26 _ 21 [] (by decide) (by decide))
      · exact absurd (hq ▸ he).symm (encodeCastSelf_ne_head_lt26 _ 21 [] (by decide))
      · rw [hq] at he; cases o <;> simp [encodeState] at he
      · rw [hq] at he; simp [encodeStateConfirm] at he
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, hev, hv, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ |
          ⟨v, -, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, -, -, he⟩ | ⟨b, -, -, he⟩ | ⟨v, -, -, he⟩ |
          ⟨b, -, -, he⟩ | ⟨b, m, -, -, -, -, -, he⟩ | ⟨b, m, -, -, -, -, -, he⟩ |
          ⟨o, -, he⟩ | ⟨b, -, -, he⟩
      · obtain ⟨v, h1, h2⟩ := ih.voteEarlySent msg hm hh hq
        exact ⟨v, step_early_mono hstep h1, step_vote_mono hstep h2⟩
      · rw [hh] at hb; cases hb
      · rw [hq] at he; simp [encodeActivated] at he
      · rw [hq] at he; simp [encodeInput] at he
      · rw [hq] at he; simp [encodeFlush] at he
      · rw [hq] at he; cases o <;> simp [encodeVote] at he
      · rw [hq] at he; simp [encodeEarly] at he
      · rw [hq] at he; simp [encodeEarlySelf] at he
      · exact ⟨v, hev, hv⟩
      · rw [hq] at he; simp [encodeCand] at he
      · rw [hq] at he; cases o <;> simp [encodeMark] at he
      · rw [hq] at he; simp [encodeMarkSelf] at he
      · rw [hq] at he; simp [encodeCandEarly] at he
      · rw [hq] at he; simp [encodeDecEarly] at he
      · rw [hq] at he; simp [encodeCandBallot] at he
      · rw [hq] at he; simp [encodeCandSelf] at he
      · exact absurd (hq ▸ he).symm (encodeCast_ne_head_lt26 _ 14 [] (by decide) (by decide))
      · exact absurd (hq ▸ he).symm (encodeCastEarly_ne_head_lt26 _ 14 [] (by decide) (by decide))
      · exact absurd (hq ▸ he).symm (encodeCastSelf_ne_head_lt26 _ 14 [] (by decide))
      · rw [hq] at he; cases o <;> simp [encodeState] at he
      · rw [hq] at he; simp [encodeStateConfirm] at he
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ |
          ⟨v, -, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, -, -, he⟩ | ⟨b, -, -, he⟩ | ⟨v, -, -, he⟩ |
          ⟨b, -, hv, he⟩ | ⟨b, m, -, hv, -, -, -, he⟩ | ⟨b, m, -, hv, -, -, -, he⟩ |
          ⟨o, -, he⟩ | ⟨b, -, -, he⟩
      · exact step_vote_mono hstep (ih.castSent msg hm hh hq)
      · rw [hh] at hb; cases hb
      · rw [he] at hq; exact absurd hq (not_isCastPayload_head_lt26 (by decide) (by decide) (by decide))
      · rw [he] at hq; exact absurd hq (not_isCastPayload_head_lt26 (by decide) (by decide) (by decide))
      · rw [he] at hq; exact absurd hq (not_isCastPayload_head_lt26 (by decide) (by decide) (by decide))
      · rw [he] at hq; cases o <;> exact absurd hq (not_isCastPayload_head_lt26 (by decide) (by decide) (by decide))
      · rw [he] at hq; exact absurd hq (not_isCastPayload_head_lt26 (by decide) (by decide) (by decide))
      · rw [he] at hq; exact absurd hq (not_isCastPayload_head_lt26 (by decide) (by decide) (by decide))
      · rw [he] at hq; exact absurd hq (not_isCastPayload_head_lt26 (by decide) (by decide) (by decide))
      · rw [he] at hq; exact absurd hq (not_isCastPayload_head_lt26 (by decide) (by decide) (by decide))
      · rw [he] at hq; cases o <;> exact absurd hq (not_isCastPayload_head_lt26 (by decide) (by decide) (by decide))
      · rw [he] at hq; exact absurd hq (not_isCastPayload_head_lt26 (by decide) (by decide) (by decide))
      · rw [he] at hq; exact absurd hq (not_isCastPayload_head_lt26 (by decide) (by decide) (by decide))
      · rw [he] at hq; exact absurd hq (not_isCastPayload_head_lt26 (by decide) (by decide) (by decide))
      · rw [he] at hq; exact absurd hq (not_isCastPayload_head_lt26 (by decide) (by decide) (by decide))
      · rw [he] at hq; exact absurd hq (not_isCastPayload_head_lt26 (by decide) (by decide) (by decide))
      · exact hv
      · exact hv
      · exact hv
      · rw [he] at hq; cases o <;> exact absurd hq (not_isCastPayload_head_lt26 (by decide) (by decide) (by decide))
      · rw [he] at hq; exact absurd hq not_isCastPayload_nil
    · have hold : e ∈ ((impl f).node st n).fast.voteMsgs →
          ((impl f).node st' e.1).fast.vote = some e.2 := fun h =>
        step_vote_mono hstep (ih.voteRecv n e h hh)
      rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · rw [e1, (Node.fastSend_fast _ _).2.1] at h; exact hold h
      · rw [e1] at h
        rcases Node.handleMsg_voteMsgs h with
          h | ⟨rfl, hd⟩ | ⟨q, v, rfl, hd, hv⟩ | ⟨hsrc, hc, hd⟩ | ⟨hsrc, hve, w, hw, he2⟩
        · exact hold h
        · rw [hd]
          exact step_vote_mono hstep (ih.blankSent _ hm hh rfl)
        · obtain ⟨w, h1, rfl⟩ := ih.voteSent _ hm hh q rfl
          rw [ConsensusValSerial.decode_encode] at hd
          rw [hv, ← hd]
          exact step_vote_mono hstep h1
        · rw [hd, hsrc]
          exact step_vote_mono hstep (ih.castSent _ hm (hsrc ▸ hh) hc)
        · rw [← e1] at hve hw
          have hhh : nodeIsByz msg.1 = false := hsrc ▸ hh
          obtain ⟨u, hu1, hu2⟩ := hvoteEarlyRecv' n msg.1 hve hhh
          have hu3 := hearlyRecv' n (msg.1, w) hw hhh
          have heq : w = u := Option.some.inj (hu3.symm.trans hu1)
          rw [he2, hsrc, heq]
          exact hu2
    · have hold : ((impl f).node st n).fast.early = some v →
          n ∈ participants ∧ v ∈ ((impl f).node st' n).validVotes ∧ FastProposed f st' v ∧
            ∃ leader, participants.head? = some leader ∧
              (leader, v) ∈ ((impl f).node st' n).fast.inMsgs := fun h => by
        obtain ⟨h1, h2, h3, leader, h4, h5⟩ := ih.early n v h
        exact ⟨h1, hvm n h2, hfp v h3, leader, h4, step_inMsgs_mono hstep n h5⟩
      rcases step_fast hstep n with e1 | ⟨hn, e1 | ⟨msg, -, e1⟩⟩
      · rw [e1] at h; exact hold h
      · rw [e1] at h
        rcases Node.fastSend_early h with h | ⟨-, -, -, h2, leader, hph, hmem⟩
        · exact hold h
        · exact ⟨hn, hvm n h2, hin n v ⟨leader, List.mem_of_head? hph, hmem⟩,
            leader, hph, step_inMsgs_mono hstep n hmem⟩
      · rw [e1, (Node.handleMsg_fast _ _).2.2.2.1] at h; exact hold h
    · rcases step_fast hstep n with e1 | ⟨hn, e1 | ⟨msg, -, e1⟩⟩
      · rw [e1] at hv hw; exact ih.earlyVote n v w hv hw
      · rw [e1] at hv hw
        have hpre : v ∈ ((impl f).node st n).validVotes ∧
            ∃ leader, participants.head? = some leader ∧
              (leader, v) ∈ ((impl f).node st n).fast.inMsgs := by
          rcases Node.fastSend_early hv with h1 | ⟨-, -, -, h2, leader, hph, hmem⟩
          · obtain ⟨-, h2, -, leader, hph, hmem⟩ := ih.early n v h1
            exact ⟨h2, leader, hph, hmem⟩
          · exact ⟨h2, leader, hph, hmem⟩
        rw [(Node.fastSend_fast _ _).2.2.2.1] at hw
        rcases Fast.castVote_vote_head hw with h1 | hhead
        · rw [(Node.sendInput_choose_vote _ _).1] at h1
          rcases Node.fastSend_early hv with hv0 | ⟨-, hvnone, -⟩
          · exact ih.earlyVote n v w hv0 h1
          · rw [hvnone] at h1; cases h1
        · obtain ⟨hvv, leader, hph, hmem⟩ := hpre
          have hvi : ((((impl f).node st n).preCast n).validInputs ((impl f).node st n).validVotes).head? =
              some (leader, v) := by
            apply Fast.validInputs_head?_of_leader hph
            · rw [(Node.sendInput_choose_vote _ _).2.1]; exact ih.inNodup n
            · rw [(Node.sendInput_choose_vote _ _).2.1]; exact hmem
            · exact hvv
          rw [hvi] at hhead
          exact (Option.some.inj hhead).symm
      · rw [e1, (Node.handleMsg_fast _ _).2.2.2.1] at hv
        rw [e1, (Node.handleMsg_fast _ _).2.1] at hw
        exact ih.earlyVote n v w hv hw
    · rcases step_vote_new hstep h with h | ⟨h1, -, -, h2, h3⟩
      · obtain ⟨h1, h2, h3⟩ := ih.vote n v h
        exact ⟨h1, hvm n h2, hfp v h3⟩
      · exact ⟨h1, hvm n h2, hin n v h3⟩
    · have hold : ((impl f).node st n).fast.pick = some v → n ∈ participants ∧
          v ∈ ((impl f).node st' n).validVotes ∧ FastProposed f st' v := fun h =>
        ⟨(ih.pick n v h).1, hvm n (ih.pick n v h).2.1, hfp v (ih.pick n v h).2.2⟩
      rcases step_fast hstep n with e1 | ⟨hn, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · rw [e1] at h
        rcases Node.fastSend_pick h with h | ⟨-, o, ho, hc⟩
        · exact hold h
        · rcases (Fast.choice_spec hc).1 with he | rfl | ⟨h1, h2 | ⟨j, hj, h2⟩⟩
          · obtain ⟨-, h1, h2, -⟩ := ih.early n v he
            exact ⟨hn, hvm n h1, hfp v h2⟩
          · obtain ⟨-, h1, h2⟩ := ih.vote n v ho
            exact ⟨hn, hvm n h1, hfp v h2⟩
          · exact ⟨hn, hvm n h1, hin n v h2⟩
          · refine ⟨hn, hvm n h1, hfp v ?_⟩
            cases hb : nodeIsByz j with
            | true => exact .inr ⟨j, hj, hb⟩
            | false => exact (ih.vote j v (ih.voteRecv n _ h2 hb)).2.2
      · rw [e1, (Node.handleMsg_fast _ _).1] at h; exact hold h
    · have hold : (∃ o, ((impl f).node st n).fast.vote = some o ∧
            ∀ w, o = some w → v = w ∨ ((impl f).node st n).fast.Against w) →
          ∃ o, ((impl f).node st' n).fast.vote = some o ∧
            ∀ w, o = some w → v = w ∨ ((impl f).node st' n).fast.Against w :=
        fun ⟨o, h1, h2⟩ => ⟨o, step_vote_mono hstep h1, fun w hw =>
          (h2 w hw).imp id fun h => h.mono (step_voteMsgs_mono hstep n)⟩
      refine hold ?_
      rcases step_fast hstep n with e1 | ⟨hn, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact ih.pickVote n v h
      · rw [e1] at h
        rcases Node.fastSend_pick h with h | ⟨-, o, ho, hc⟩
        · exact ih.pickVote n v h
        · refine ⟨o, ho, fun w hw => ?_⟩
          rcases (Fast.choice_spec hc).2.1 w hw with rfl | he | ha
          · exact .inl rfl
          · exact .inl (ih.earlyVote n v w he (hw ▸ ho)).symm
          · exact .inr ha
      · rw [e1, (Node.handleMsg_fast _ _).1] at h; exact ih.pickVote n v h
    · have hold : (v = u ∨ ((impl f).node st n).fast.EarlyAgainst u) →
          v = u ∨ ((impl f).node st' n).fast.EarlyAgainst u :=
        fun h => h.imp id fun ha =>
          ha.mono (step_earlyMsgs_mono hstep n) (step_voteMsgs_mono hstep n) (step_ballotMsgs_mono hstep n)
      refine hold ?_
      rcases step_fast hstep n with e1 | ⟨hn, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h hu; exact ih.pickEarly n v h u hu
      · rw [e1] at h hu
        rcases Node.fastSend_pick h with h | ⟨-, o, ho, hc⟩
        · rcases Node.fastSend_early hu with hu0 | ⟨-, hvnone, -⟩
          · exact ih.pickEarly n v h u hu0
          · obtain ⟨o, ho, -⟩ := ih.pickVote n v h
            rw [hvnone] at ho; cases ho
        · rcases Node.fastSend_early hu with hu0 | ⟨-, hvnone, -⟩
          · exact (Fast.choice_spec hc).2.2 u hu0
          · rw [hvnone] at ho; cases ho
      · rw [e1, (Node.handleMsg_fast _ _).1] at h
        rw [e1, (Node.handleMsg_fast _ _).2.2.2.1] at hu
        exact ih.pickEarly n v h u hu

/-! ### The group decision -/

/-- The state of the group decision of a node changes only by deliveries and sends. -/
theorem step_grp {st st' : (impl f).State} (hstep : (impl f).sem.step st st') (n : ℕ) :
    ((impl f).node st' n).fast.grp = ((impl f).node st n).fast.grp ∨ (n ∈ participants ∧
      (((impl f).node st' n).fast = (((impl f).node st n).fastSend n).1.fast ∨
        ∃ msg ∈ st.1.1.sent, (impl f).node st' n = ((impl f).node st n).handleMsg msg)) :=
  (step_fast hstep n).imp (fun h => by rw [h]) id

/-- Invariants of the group decision. -/
structure GroupInv (st : (impl f).State) : Prop where
  castSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ q, msg.2 = 8 :: q →
    ∃ b, ((impl f).node st msg.1).fast.grp.ballot = some b ∧ q = encodeBallot b
  castCompactSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false →
    ∀ (b0 c : UInt8) (cs : ByteString), 26 ≤ b0.toNat → b0.toNat < 154 → msg.2 = b0 :: c :: cs →
    ∃ b, ((impl f).node st msg.1).fast.grp.ballot = some b ∧
      b.1 = maskToList (b0.toNat - 26) ∧ c :: cs = ConsensusValSerial.encode b.2
  castEarlySent2 : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ b0 : UInt8, msg.2 = [18, b0] →
    ∃ b, ((impl f).node st msg.1).fast.grp.ballot = some b ∧
      ((impl f).node st msg.1).fast.early = some b.2 ∧ b.1 = maskToList b0.toNat
  castEarlySent1 : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false →
    ∀ b0 : UInt8, 154 ≤ b0.toNat → b0.toNat < 218 → msg.2 = [b0] →
    ∃ b, ((impl f).node st msg.1).fast.grp.ballot = some b ∧
      ((impl f).node st msg.1).fast.early = some b.2 ∧ b.1 = maskToList (2 * (b0.toNat - 154) + 1)
  castEarlyRecv : ∀ n, ∀ e ∈ ((impl f).node st n).fast.grp.castEarlyMsgs, nodeIsByz e.1 = false →
    ∃ v, ((impl f).node st e.1).fast.early = some v ∧
      ((impl f).node st e.1).fast.grp.ballot = some (e.2, v)
  castSelfSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false →
    ∀ b0 : UInt8, 26 ≤ b0.toNat → b0.toNat < 154 → msg.2 = [b0] →
    ∃ b, ((impl f).node st msg.1).fast.grp.ballot = some b ∧
      ((impl f).node st msg.1).proposal = some b.2 ∧ b.1 = maskToList (b0.toNat - 26)
  castSelfRecv : ∀ n, ∀ e ∈ ((impl f).node st n).fast.grp.castSelfMsgs, nodeIsByz e.1 = false →
    ∃ v, ((impl f).node st e.1).proposal = some v ∧
      ((impl f).node st e.1).fast.grp.ballot = some (e.2, v)
  castRecv : ∀ n, ∀ e ∈ ((impl f).node st n).fast.grp.ballotMsgs, nodeIsByz e.1 = false →
    ((impl f).node st e.1).fast.grp.ballot = some e.2
  noneSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → msg.2 = [9] →
    ((impl f).node st msg.1).fast.grp.state = some none
  stateSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ q, msg.2 = 10 :: q →
    ∃ b, ((impl f).node st msg.1).fast.grp.state = some (some b) ∧ q = encodeBallot b
  confirmSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → msg.2 = [] →
    ∃ b, ((impl f).node st msg.1).fast.grp.state = some (some b) ∧
      ((impl f).node st msg.1).fast.lock.cand = some b.2
  confirmRecv : ∀ n, ∀ x ∈ ((impl f).node st n).fast.grp.confirmMsgs, nodeIsByz x = false →
    ∃ b, ((impl f).node st x).fast.grp.state = some (some b) ∧
      ((impl f).node st x).fast.lock.cand = some b.2
  stateRecv : ∀ n, ∀ e ∈ ((impl f).node st n).fast.grp.stateMsgs, nodeIsByz e.1 = false →
    ((impl f).node st e.1).fast.grp.state = some e.2
  ballot : ∀ n b, ((impl f).node st n).fast.grp.ballot = some b →
    ((impl f).node st n).fast.vote = some none ∧ b.1.length ≤ participants.length ∧
      n ∈ participants ∧ b.2 ∈ ((impl f).node st n).validVotes ∧ FastProposed f st b.2
  earlyBallot : ∀ n v b, ((impl f).node st n).fast.early = some v →
    ((impl f).node st n).fast.grp.ballot = some b → b.2 = v
  commit : ∀ n b, ((impl f).node st n).fast.grp.state = some (some b) →
    ((impl f).node st n).fast.pick = none ∧ ((impl f).node st n).fast.grp.ballot = some b ∧
      IsQuorum b.1 ∧ ∀ j ∈ b.1, (j, b) ∈ ((impl f).node st n).fast.grp.ballotMsgs
  clear : ∀ n v, ((impl f).node st n).fast.pick = some v → ((impl f).node st n).fast.Clear n

/-- The ballot, state, and recorded messages of a node are kept. -/
theorem step_grp_mono {st st' : (impl f).State} (hstep : (impl f).sem.step st st') (n : ℕ)
    (hv : ∀ b, ((impl f).node st n).fast.grp.ballot = some b →
      ((impl f).node st n).fast.vote ≠ none) :
    (∀ b, ((impl f).node st n).fast.grp.ballot = some b →
      ((impl f).node st' n).fast.grp.ballot = some b) ∧
    (∀ o, ((impl f).node st n).fast.grp.state = some o →
      ((impl f).node st' n).fast.grp.state = some o) ∧
    ((impl f).node st n).fast.grp.ballotMsgs ⊆ ((impl f).node st' n).fast.grp.ballotMsgs ∧
    ((impl f).node st n).fast.grp.stateMsgs ⊆ ((impl f).node st' n).fast.grp.stateMsgs ∧
    ((impl f).node st n).fast.grp.confirmMsgs ⊆ ((impl f).node st' n).fast.grp.confirmMsgs ∧
    ((impl f).node st n).fast.grp.castEarlyMsgs ⊆ ((impl f).node st' n).fast.grp.castEarlyMsgs ∧
    ((impl f).node st n).fast.grp.castSelfMsgs ⊆ ((impl f).node st' n).fast.grp.castSelfMsgs := by
  rcases step_grp hstep n with e1 | ⟨-, e1 | ⟨msg, -, e1⟩⟩
  · rw [e1]
    exact ⟨fun _ h => h, fun _ h => h, List.Subset.refl _, List.Subset.refl _,
      List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
  · rw [e1, (Node.fastSend_fast _ _).2.2.2.2.1]
    refine ⟨fun b h => ?_, fun o h => Group.fix_mono h, List.Subset.refl _, List.Subset.refl _,
      List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
    obtain ⟨h1, -, h2, -⟩ := Node.sendInput_choose_vote n ((impl f).node st n)
    refine Fast.castVote_ballot_mono (fun b hb => ?_) (h2.trans h)
    rw [h1]
    exact hv b (h2.symm.trans hb)
  · rw [e1]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, -, -, -, -⟩ := Node.handleMsg_grp msg ((impl f).node st n)
    exact ⟨fun _ h => h1.trans h, fun _ h => h2.trans h, h3, h4, h5, h6, h7⟩

/-- Messages do not change the ballot and the state of a node. -/
theorem handleMsg_grp_own (msg : Message) (s : Node) :
    (s.handleMsg msg).fast.grp.ballot = s.fast.grp.ballot ∧
      (s.handleMsg msg).fast.grp.state = s.fast.grp.state :=
  ⟨(Node.handleMsg_grp msg s).1, (Node.handleMsg_grp msg s).2.1⟩

theorem das_groupInv {st : (impl f).State} (hval : (impl f).sem.ValidState st) : GroupInv st := by
  induction hval with
  | init =>
    refine ⟨fun msg hm => ?_, fun msg hm => ?_, fun msg hm => ?_, fun msg hm => ?_,
      fun n e h => ?_, fun msg hm => ?_, fun n e h => ?_, fun n e h => ?_, fun msg hm => ?_,
      fun msg hm => ?_, fun msg hm => ?_, fun n x h => ?_, fun n e h => ?_,
      fun n v h => ?_, fun n v b h => ?_, fun n v h => ?_, fun n v h => ?_⟩
    all_goals first
      | simp [MvaImplWithRbcTro.sem, MvaImplWithRbcTro.init, MvaImplWithRBC.init,
          MvaImpl.init] at hm
      | simp [node_init, Node.init] at h
  | @step st st' hv0 hstep ih =>
    have F := das_fastInv hv0
    have F' := das_fastInv (.step hv0 hstep)
    have M := fun n => step_grp_mono hstep n fun b hb => by rw [(ih.ballot n b hb).1]; simp
    have ML := step_lock_mono hstep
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
    have hcastEarlyRecv' : ∀ n, ∀ e ∈ ((impl f).node st' n).fast.grp.castEarlyMsgs, nodeIsByz e.1 = false →
        ∃ v, ((impl f).node st' e.1).fast.early = some v ∧
          ((impl f).node st' e.1).fast.grp.ballot = some (e.2, v) := fun n e h hh => by
      have hold : e ∈ ((impl f).node st n).fast.grp.castEarlyMsgs →
          ∃ v, ((impl f).node st' e.1).fast.early = some v ∧
            ((impl f).node st' e.1).fast.grp.ballot = some (e.2, v) := fun h => by
        obtain ⟨v, h1, h2⟩ := ih.castEarlyRecv n e h hh
        exact ⟨v, step_early_mono hstep h1, (M _).1 _ h2⟩
      rcases step_grp hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · rw [e1, (Node.fastSend_fast _ _).2.2.2.2.1] at h; exact hold h
      · rw [e1] at h
        rcases (Node.handleMsg_grp msg ((impl f).node st n)).2.2.2.2.2.2.2.2.2.1 e h with
            h | ⟨b0, hq, -, he2⟩ | ⟨b0, hq, hge, hlt, he2⟩
        · exact hold h
        · have hfst : msg.1 = e.1 := congrArg Prod.fst hq
          have hsnd : msg.2 = [18, b0] := congrArg Prod.snd hq
          obtain ⟨b, hb, hear, hbl⟩ := ih.castEarlySent2 msg hm (hfst.symm ▸ hh) b0 hsnd
          have hbe : b = (e.2, b.2) := Prod.ext (hbl.trans he2.symm) rfl
          exact ⟨b.2, hfst ▸ step_early_mono hstep hear, hfst ▸ (M _).1 _ (hbe ▸ hb)⟩
        · have hfst : msg.1 = e.1 := congrArg Prod.fst hq
          have hsnd : msg.2 = [b0] := congrArg Prod.snd hq
          obtain ⟨b, hb, hear, hbl⟩ := ih.castEarlySent1 msg hm (hfst.symm ▸ hh) b0 hge hlt hsnd
          have hbe : b = (e.2, b.2) := Prod.ext (hbl.trans he2.symm) rfl
          exact ⟨b.2, hfst ▸ step_early_mono hstep hear, hfst ▸ (M _).1 _ (hbe ▸ hb)⟩
    have hcastSelfRecv' : ∀ n, ∀ e ∈ ((impl f).node st' n).fast.grp.castSelfMsgs, nodeIsByz e.1 = false →
        ∃ v, ((impl f).node st' e.1).proposal = some v ∧
          ((impl f).node st' e.1).fast.grp.ballot = some (e.2, v) := fun n e h hh => by
      have hold : e ∈ ((impl f).node st n).fast.grp.castSelfMsgs →
          ∃ v, ((impl f).node st' e.1).proposal = some v ∧
            ((impl f).node st' e.1).fast.grp.ballot = some (e.2, v) := fun h => by
        obtain ⟨v, h1, h2⟩ := ih.castSelfRecv n e h hh
        exact ⟨v, hpm _ _ h1, (M _).1 _ h2⟩
      rcases step_grp hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · rw [e1, (Node.fastSend_fast _ _).2.2.2.2.1] at h; exact hold h
      · rw [e1] at h
        rcases (Node.handleMsg_grp msg ((impl f).node st n)).2.2.2.2.2.2.2.2.2.2.1 e h with
            h | ⟨b0, hq, hge, hlt, he2⟩
        · exact hold h
        · have hfst : msg.1 = e.1 := congrArg Prod.fst hq
          have hsnd : msg.2 = [b0] := congrArg Prod.snd hq
          obtain ⟨b, hb, hpr, hbl⟩ := ih.castSelfSent msg hm (hfst.symm ▸ hh) b0 hge hlt hsnd
          have hbe : b = (e.2, b.2) := Prod.ext (hbl.trans he2.symm) rfl
          exact ⟨b.2, hfst ▸ hpm _ _ hpr, hfst ▸ (M _).1 _ (hbe ▸ hb)⟩
    have hcastRecv' : ∀ n, ∀ e ∈ ((impl f).node st' n).fast.grp.ballotMsgs, nodeIsByz e.1 = false →
        ((impl f).node st' e.1).fast.grp.ballot = some e.2 := fun n e h hh => by
      have hold : e ∈ ((impl f).node st n).fast.grp.ballotMsgs →
            ((impl f).node st' e.1).fast.grp.ballot = some e.2 := fun h =>
          (M _).1 _ (ih.castRecv n e h hh)
      rcases step_grp hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · rw [e1, (Node.fastSend_fast _ _).2.2.2.2.1] at h; exact hold h
      · rw [e1] at h
        rcases (Node.handleMsg_grp msg ((impl f).node st n)).2.2.2.2.2.2.2.1 e h with
            h | ⟨q, b, hq, hd, rfl⟩ | ⟨b0, c, cs, v, hq, hge, hlt, hd, he2⟩ |
            ⟨hsrc, S, v, hce, hev, he2⟩ | ⟨hsrc, S, v, hcs, hin, he2⟩
        · exact hold h
        · obtain ⟨c, h1, h2⟩ := ih.castSent msg hm (by simpa [hq] using hh) q (by simp [hq])
          rw [← hlen (ih.ballot _ _ h1).2.1 h2 hd]
          simpa [hq] using (M _).1 _ h1
        · have hfst : msg.1 = e.1 := congrArg Prod.fst hq
          have hsnd : msg.2 = b0 :: c :: cs := congrArg Prod.snd hq
          obtain ⟨b, hb, hb1, hb2⟩ := ih.castCompactSent msg hm (hfst.symm ▸ hh) b0 c cs hge hlt hsnd
          rw [hb2, ConsensusValSerial.decode_encode] at hd
          have hv : b.2 = v := Option.some.inj hd
          have hbe : b = e.2 := by rw [he2]; exact Prod.ext hb1 hv
          exact hfst ▸ (M _).1 _ (hbe ▸ hb)
        · rw [← e1] at hce hev
          have hhh : nodeIsByz msg.1 = false := hsrc ▸ hh
          obtain ⟨u, hu1, hu2⟩ := hcastEarlyRecv' n (msg.1, S) hce hhh
          have hu3 := F'.earlyRecv n (msg.1, v) hev hhh
          have heq : v = u := Option.some.inj (hu3.symm.trans hu1)
          rw [hsrc, he2, heq]
          exact hu2
        · rw [← e1] at hcs hin
          have hhh : nodeIsByz msg.1 = false := hsrc ▸ hh
          obtain ⟨u, hu1, hu2⟩ := hcastSelfRecv' n (msg.1, S) hcs hhh
          have hu3 := F'.recv n (msg.1, v) hin hhh
          have heq : v = u := Option.some.inj (hu3.symm.trans hu1)
          rw [hsrc, he2, heq]
          exact hu2
    have hconfRecv' : ∀ n, ∀ x ∈ ((impl f).node st' n).fast.grp.confirmMsgs, nodeIsByz x = false →
        ∃ b, ((impl f).node st' x).fast.grp.state = some (some b) ∧
          ((impl f).node st' x).fast.lock.cand = some b.2 := fun n x h hh => by
      have hold : x ∈ ((impl f).node st n).fast.grp.confirmMsgs →
            ∃ b, ((impl f).node st' x).fast.grp.state = some (some b) ∧
              ((impl f).node st' x).fast.lock.cand = some b.2 := fun h => by
        obtain ⟨b, h1, h2⟩ := ih.confirmRecv n x h hh
        exact ⟨b, (M _).2.1 _ h1, (ML _).1 _ h2⟩
      rcases step_grp hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · rw [e1, (Node.fastSend_fast _ _).2.2.2.2.1] at h; exact hold h
      · rw [e1] at h
        rcases (Node.handleMsg_grp msg ((impl f).node st n)).2.2.2.2.2.2.2.2.1 x h with h | hq
        · exact hold h
        · obtain ⟨b, h1, h2⟩ := ih.confirmSent msg hm (by simpa [hq] using hh) (by simp [hq])
          have h1' := (M _).2.1 _ h1
          have h2' := (ML _).1 _ h2
          exact ⟨b, by simpa [hq] using h1', by simpa [hq] using h2'⟩
    have hcommit' : ∀ n b, ((impl f).node st' n).fast.grp.state = some (some b) →
        ((impl f).node st' n).fast.pick = none ∧ ((impl f).node st' n).fast.grp.ballot = some b ∧
          IsQuorum b.1 ∧ ∀ j ∈ b.1, (j, b) ∈ ((impl f).node st' n).fast.grp.ballotMsgs := fun n b h => by
      have hold : ((impl f).node st n).fast.grp.state = some (some b) →
          ((impl f).node st' n).fast.pick = none →
          ((impl f).node st' n).fast.pick = none ∧ ((impl f).node st' n).fast.grp.ballot = some b ∧
            IsQuorum b.1 ∧ ∀ j ∈ b.1, (j, b) ∈ ((impl f).node st' n).fast.grp.ballotMsgs :=
        fun h hp => by
          obtain ⟨-, h2, h3, h4⟩ := ih.commit n b h
          exact ⟨hp, (M n).1 _ h2, h3, fun j hj => (M n).2.2.1 (h4 j hj)⟩
      rcases step_fast hstep n with e1 | ⟨hn, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h
        refine hold h ?_
        rw [e1]
        exact (ih.commit n b h).1
      · have hp : ((impl f).node st' n).fast.pick = none := by
          by_contra hne
          obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hne
          rw [e1] at hv h
          rw [(Node.fastSend_fast _ _).2.2.2.2.1] at h
          rcases Node.fastSend_pick hv with hv | ⟨hc, -⟩
          · rcases Group.fix_commit h with h | ⟨h, -⟩
            · rw [(ih.commit n b h).1] at hv; cases hv
            · rw [hv] at h; cases h
          · exact (Fast.clear_spec hc).2 b h
        have h' := h
        rw [e1, (Node.fastSend_fast _ _).2.2.2.2.1] at h'
        rcases Group.fix_commit h' with h1 | ⟨-, h2, h3, h4⟩
        · exact hold h1 hp
        · exact ⟨hp, (M n).1 _ h2, h3, fun j hj => (M n).2.2.1 (h4 j hj)⟩
      · rw [e1, (handleMsg_grp_own _ _).2] at h
        refine hold h ?_
        rw [e1, (Node.handleMsg_fast _ _).1]
        exact (ih.commit n b h).1
    have hge_ne : ∀ (b0 k : UInt8) (l1 l2 : ByteString), 26 ≤ b0.toNat → k.toNat < 26 → b0 :: l1 ≠ k :: l2 :=
      fun b0 k l1 l2 hge hlt h => by have := congrArg UInt8.toNat (List.cons.inj h).1; omega
    refine ⟨fun msg hm hh q hq => ?_, fun msg hm hh b0 c cs hge hlt hq => ?_,
      fun msg hm hh b0 hq => ?_, fun msg hm hh b0 hge hlt hq => ?_, hcastEarlyRecv',
      fun msg hm hh b0 hge hlt hq => ?_, hcastSelfRecv', hcastRecv', fun msg hm hh hq => ?_,
      fun msg hm hh q hq => ?_, fun msg hm hh hq => ?_, hconfRecv', fun n e h hh => ?_,
      fun n b h => ?_, fun n v b hv hb => ?_, hcommit', fun n v h => ?_⟩
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ |
          ⟨v, -, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, -, -, he⟩ | ⟨b, -, -, he⟩ | ⟨v, -, -, he⟩ |
          ⟨b, hb, -, he⟩ | ⟨b, m, -, -, -, -, -, he⟩ | ⟨b, m, -, -, -, -, -, he⟩ |
          ⟨o, -, he⟩ | ⟨b, -, -, he⟩
      · obtain ⟨b, h1, h2⟩ := ih.castSent msg hm hh q hq
        exact ⟨b, (M _).1 _ h1, h2⟩
      · rw [hh] at hb; cases hb
      · rw [hq] at he; simp [encodeActivated] at he
      · rw [hq] at he; simp [encodeInput] at he
      · rw [hq] at he; simp [encodeFlush] at he
      · rw [hq] at he; cases o <;> simp [encodeVote] at he
      · rw [hq] at he; simp [encodeEarly] at he
      · rw [hq] at he; simp [encodeEarlySelf] at he
      · rw [hq] at he; simp [encodeVoteEarly] at he
      · rw [hq] at he; simp [encodeCand] at he
      · rw [hq] at he; cases o <;> simp [encodeMark] at he
      · rw [hq] at he; simp [encodeMarkSelf] at he
      · rw [hq] at he; simp [encodeCandEarly] at he
      · rw [hq] at he; simp [encodeDecEarly] at he
      · rw [hq] at he; simp [encodeCandBallot] at he
      · rw [hq] at he; simp [encodeCandSelf] at he
      · exact ⟨b, hb, encodeCast_eq_8 (hq ▸ he).symm⟩
      · exact absurd (hq ▸ he).symm (encodeCastEarly_ne_head_lt26 _ 8 q (by decide) (by decide))
      · exact absurd (hq ▸ he).symm (encodeCastSelf_ne_head_lt26 _ 8 q (by decide))
      · rw [hq] at he; cases o <;> simp [encodeState] at he
      · rw [hq] at he; simp [encodeStateConfirm] at he
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ |
          ⟨v, -, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, -, -, he⟩ | ⟨b, -, -, he⟩ | ⟨v, -, -, he⟩ |
          ⟨b, hb, -, he⟩ | ⟨b, m, -, -, -, -, -, he⟩ | ⟨b, m, -, -, -, -, -, he⟩ |
          ⟨o, -, he⟩ | ⟨b, -, -, he⟩
      · obtain ⟨b, h1, h2, h3⟩ := ih.castCompactSent msg hm hh b0 c cs hge hlt hq
        exact ⟨b, (M _).1 _ h1, h2, h3⟩
      · rw [hh] at hb; cases hb
      · exact absurd (hq ▸ he) (hge_ne _ 0 _ _ hge (by decide))
      · exact absurd (hq ▸ he) (hge_ne _ 1 _ _ hge (by decide))
      · exact absurd (hq ▸ he) (hge_ne _ 2 _ _ hge (by decide))
      · cases o <;> exact absurd (hq ▸ he) (hge_ne _ _ _ _ hge (by decide))
      · exact absurd (hq ▸ he) (hge_ne _ 13 _ _ hge (by decide))
      · exact absurd (hq ▸ he) (hge_ne _ 17 _ _ hge (by decide))
      · exact absurd (hq ▸ he) (hge_ne _ 14 _ _ hge (by decide))
      · exact absurd (hq ▸ he) (hge_ne _ 5 _ _ hge (by decide))
      · cases o <;> exact absurd (hq ▸ he) (hge_ne _ _ _ _ hge (by decide))
      · exact absurd (hq ▸ he) (hge_ne _ 12 _ _ hge (by decide))
      · exact absurd (hq ▸ he) (hge_ne _ 15 _ _ hge (by decide))
      · exact absurd (hq ▸ he) (hge_ne _ 21 _ _ hge (by decide))
      · exact absurd (hq ▸ he) (hge_ne _ 16 _ _ hge (by decide))
      · exact absurd (hq ▸ he) (hge_ne _ 20 _ _ hge (by decide))
      · obtain ⟨h1, h2⟩ := encodeCast_eq_compact (hq ▸ he).symm hge
        exact ⟨b, hb, h1, h2⟩
      · exact absurd (hq ▸ he).symm (encodeCastEarly_ne_cons2_ge26 m b0 c cs hge)
      · exact absurd (hq ▸ he).symm (encodeCastSelf_ne_cons2 m b0 c cs)
      · cases o <;> exact absurd (hq ▸ he) (hge_ne _ _ _ _ hge (by decide))
      · rw [hq] at he; simp [encodeStateConfirm] at he
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ |
          ⟨v, -, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, -, -, he⟩ | ⟨b, -, -, he⟩ | ⟨v, -, -, he⟩ |
          ⟨b, -, -, he⟩ | ⟨b, m, hb, -, hev, -, hml, he⟩ | ⟨b, m, -, -, -, -, -, he⟩ |
          ⟨o, -, he⟩ | ⟨b, -, -, he⟩
      · obtain ⟨b, h1, h2, h3⟩ := ih.castEarlySent2 msg hm hh b0 hq
        exact ⟨b, (M _).1 _ h1, step_early_mono hstep h2, h3⟩
      · rw [hh] at hb; cases hb
      · rw [hq] at he; simp [encodeActivated] at he
      · rw [hq] at he; simp [encodeInput] at he
      · rw [hq] at he; simp [encodeFlush] at he
      · rw [hq] at he; cases o <;> simp [encodeVote] at he
      · rw [hq] at he; simp [encodeEarly] at he
      · rw [hq] at he; simp [encodeEarlySelf] at he
      · rw [hq] at he; simp [encodeVoteEarly] at he
      · rw [hq] at he; simp [encodeCand] at he
      · rw [hq] at he; cases o <;> simp [encodeMark] at he
      · rw [hq] at he; simp [encodeMarkSelf] at he
      · rw [hq] at he; simp [encodeCandEarly] at he
      · rw [hq] at he; simp [encodeDecEarly] at he
      · rw [hq] at he; simp [encodeCandBallot] at he
      · rw [hq] at he; simp [encodeCandSelf] at he
      · exact absurd (hq ▸ he).symm (encodeCast_ne_head_lt26 _ 18 [b0] (by decide) (by decide))
      · have hbm := encodeCastEarly_eq_18 (hq ▸ he).symm
        subst hbm
        exact ⟨b, hb, hev, hml⟩
      · exact absurd (hq ▸ he).symm (encodeCastSelf_ne_head_lt26 _ 18 [b0] (by decide))
      · rw [hq] at he; cases o <;> simp [encodeState] at he
      · rw [hq] at he; simp [encodeStateConfirm] at he
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ |
          ⟨v, -, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, -, -, he⟩ | ⟨b, -, -, he⟩ | ⟨v, -, -, he⟩ |
          ⟨b, -, -, he⟩ | ⟨b, m, hb, -, hev, -, hml, he⟩ | ⟨b, m, -, -, -, hltm, -, he⟩ |
          ⟨o, -, he⟩ | ⟨b, -, -, he⟩
      · obtain ⟨b, h1, h2, h3⟩ := ih.castEarlySent1 msg hm hh b0 hge hlt hq
        exact ⟨b, (M _).1 _ h1, step_early_mono hstep h2, h3⟩
      · rw [hh] at hb; cases hb
      · exact absurd (hq ▸ he) (hge_ne _ 0 _ _ (by omega) (by decide))
      · exact absurd (hq ▸ he) (hge_ne _ 1 _ _ (by omega) (by decide))
      · exact absurd (hq ▸ he) (hge_ne _ 2 _ _ (by omega) (by decide))
      · cases o <;> exact absurd (hq ▸ he) (hge_ne _ _ _ _ (by omega) (by decide))
      · exact absurd (hq ▸ he) (hge_ne _ 13 _ _ (by omega) (by decide))
      · exact absurd (hq ▸ he) (hge_ne _ 17 _ _ (by omega) (by decide))
      · exact absurd (hq ▸ he) (hge_ne _ 14 _ _ (by omega) (by decide))
      · exact absurd (hq ▸ he) (hge_ne _ 5 _ _ (by omega) (by decide))
      · cases o <;> exact absurd (hq ▸ he) (hge_ne _ _ _ _ (by omega) (by decide))
      · exact absurd (hq ▸ he) (hge_ne _ 12 _ _ (by omega) (by decide))
      · exact absurd (hq ▸ he) (hge_ne _ 15 _ _ (by omega) (by decide))
      · exact absurd (hq ▸ he) (hge_ne _ 21 _ _ (by omega) (by decide))
      · exact absurd (hq ▸ he) (hge_ne _ 16 _ _ (by omega) (by decide))
      · exact absurd (hq ▸ he) (hge_ne _ 20 _ _ (by omega) (by decide))
      · exact absurd (hq ▸ he).symm (encodeCast_ne_singleton b b0)
      · obtain ⟨-, -, hm'⟩ := encodeCastEarly_eq_singleton (hq ▸ he).symm
        exact ⟨b, hb, hev, hm' ▸ hml⟩
      · obtain ⟨-, hlt154, -⟩ := encodeCastSelf_eq_singleton hltm (hq ▸ he).symm
        omega
      · cases o <;> exact absurd (hq ▸ he) (hge_ne _ _ _ _ (by omega) (by decide))
      · rw [hq] at he; simp [encodeStateConfirm] at he
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ |
          ⟨v, -, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, -, -, he⟩ | ⟨b, -, -, he⟩ | ⟨v, -, -, he⟩ |
          ⟨b, -, -, he⟩ | ⟨b, m, -, -, -, -, -, he⟩ | ⟨b, m, hb, -, hin, hltm, hml, he⟩ |
          ⟨o, -, he⟩ | ⟨b, -, -, he⟩
      · obtain ⟨b, h1, h2, h3⟩ := ih.castSelfSent msg hm hh b0 hge hlt hq
        exact ⟨b, (M _).1 _ h1, hpm _ _ h2, h3⟩
      · rw [hh] at hb; cases hb
      · exact absurd (hq ▸ he) (hge_ne _ 0 _ _ hge (by decide))
      · exact absurd (hq ▸ he) (hge_ne _ 1 _ _ hge (by decide))
      · exact absurd (hq ▸ he) (hge_ne _ 2 _ _ hge (by decide))
      · cases o <;> exact absurd (hq ▸ he) (hge_ne _ _ _ _ hge (by decide))
      · exact absurd (hq ▸ he) (hge_ne _ 13 _ _ hge (by decide))
      · exact absurd (hq ▸ he) (hge_ne _ 17 _ _ hge (by decide))
      · exact absurd (hq ▸ he) (hge_ne _ 14 _ _ hge (by decide))
      · exact absurd (hq ▸ he) (hge_ne _ 5 _ _ hge (by decide))
      · cases o <;> exact absurd (hq ▸ he) (hge_ne _ _ _ _ hge (by decide))
      · exact absurd (hq ▸ he) (hge_ne _ 12 _ _ hge (by decide))
      · exact absurd (hq ▸ he) (hge_ne _ 15 _ _ hge (by decide))
      · exact absurd (hq ▸ he) (hge_ne _ 21 _ _ hge (by decide))
      · exact absurd (hq ▸ he) (hge_ne _ 16 _ _ hge (by decide))
      · exact absurd (hq ▸ he) (hge_ne _ 20 _ _ hge (by decide))
      · exact absurd (hq ▸ he).symm (encodeCast_ne_singleton b b0)
      · obtain ⟨hge154, -, -⟩ := encodeCastEarly_eq_singleton (hq ▸ he).symm
        omega
      · obtain ⟨-, -, hm'⟩ := encodeCastSelf_eq_singleton hltm (hq ▸ he).symm
        exact ⟨b, hb, hpm _ _ (F.recv msg.1 (msg.1, b.2) hin hh), hm' ▸ hml⟩
      · cases o <;> exact absurd (hq ▸ he) (hge_ne _ _ _ _ hge (by decide))
      · rw [hq] at he; simp [encodeStateConfirm] at he
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ |
          ⟨v, -, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, -, -, he⟩ | ⟨b, -, -, he⟩ | ⟨v, -, -, he⟩ |
          ⟨b, -, -, he⟩ | ⟨b, m, -, -, -, -, -, he⟩ | ⟨b, m, -, -, -, -, -, he⟩ |
          ⟨o, ho, he⟩ | ⟨b, -, -, he⟩
      · exact (M _).2.1 _ (ih.noneSent msg hm hh hq)
      · rw [hh] at hb; cases hb
      · rw [hq] at he; simp [encodeActivated] at he
      · rw [hq] at he; simp [encodeInput] at he
      · rw [hq] at he; simp [encodeFlush] at he
      · rw [hq] at he; cases o <;> simp [encodeVote] at he
      · rw [hq] at he; simp [encodeEarly] at he
      · rw [hq] at he; simp [encodeEarlySelf] at he
      · rw [hq] at he; simp [encodeVoteEarly] at he
      · rw [hq] at he; simp [encodeCand] at he
      · rw [hq] at he; cases o <;> simp [encodeMark] at he
      · rw [hq] at he; simp [encodeMarkSelf] at he
      · rw [hq] at he; simp [encodeCandEarly] at he
      · rw [hq] at he; simp [encodeDecEarly] at he
      · rw [hq] at he; simp [encodeCandBallot] at he
      · rw [hq] at he; simp [encodeCandSelf] at he
      · exact absurd (hq ▸ he).symm (encodeCast_ne_head_lt26 _ 9 [] (by decide) (by decide))
      · exact absurd (hq ▸ he).symm (encodeCastEarly_ne_head_lt26 _ 9 [] (by decide) (by decide))
      · exact absurd (hq ▸ he).symm (encodeCastSelf_ne_head_lt26 _ 9 [] (by decide))
      · rw [hq] at he
        cases o with
        | none => exact ho
        | some v => simp [encodeState] at he
      · rw [hq] at he; simp [encodeStateConfirm] at he
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ |
          ⟨v, -, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, -, -, he⟩ | ⟨b, -, -, he⟩ | ⟨v, -, -, he⟩ |
          ⟨b, -, -, he⟩ | ⟨b, m, -, -, -, -, -, he⟩ | ⟨b, m, -, -, -, -, -, he⟩ |
          ⟨o, ho, he⟩ | ⟨b, -, -, he⟩
      · obtain ⟨b, h1, h2⟩ := ih.stateSent msg hm hh q hq
        exact ⟨b, (M _).2.1 _ h1, h2⟩
      · rw [hh] at hb; cases hb
      · rw [hq] at he; simp [encodeActivated] at he
      · rw [hq] at he; simp [encodeInput] at he
      · rw [hq] at he; simp [encodeFlush] at he
      · rw [hq] at he; cases o <;> simp [encodeVote] at he
      · rw [hq] at he; simp [encodeEarly] at he
      · rw [hq] at he; simp [encodeEarlySelf] at he
      · rw [hq] at he; simp [encodeVoteEarly] at he
      · rw [hq] at he; simp [encodeCand] at he
      · rw [hq] at he; cases o <;> simp [encodeMark] at he
      · rw [hq] at he; simp [encodeMarkSelf] at he
      · rw [hq] at he; simp [encodeCandEarly] at he
      · rw [hq] at he; simp [encodeDecEarly] at he
      · rw [hq] at he; simp [encodeCandBallot] at he
      · rw [hq] at he; simp [encodeCandSelf] at he
      · exact absurd (hq ▸ he).symm (encodeCast_ne_head_lt26 _ 10 q (by decide) (by decide))
      · exact absurd (hq ▸ he).symm (encodeCastEarly_ne_head_lt26 _ 10 q (by decide) (by decide))
      · exact absurd (hq ▸ he).symm (encodeCastSelf_ne_head_lt26 _ 10 q (by decide))
      · rw [hq] at he
        cases o with
        | none => simp [encodeState] at he
        | some b =>
          simp only [encodeState, List.cons.injEq, true_and] at he
          exact ⟨b, ho, he⟩
      · rw [hq] at he; simp [encodeStateConfirm] at he
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ |
          ⟨v, -, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, -, -, he⟩ | ⟨b, -, -, he⟩ | ⟨v, -, -, he⟩ |
          ⟨b, -, -, he⟩ | ⟨b, m, -, -, -, -, -, he⟩ | ⟨b, m, -, -, -, -, -, he⟩ |
          ⟨o, -, he⟩ | ⟨b, hs, hc, he⟩
      · obtain ⟨b, h1, h2⟩ := ih.confirmSent msg hm hh hq
        exact ⟨b, (M _).2.1 _ h1, (ML _).1 _ h2⟩
      · rw [hh] at hb; cases hb
      · rw [hq] at he; simp [encodeActivated] at he
      · rw [hq] at he; simp [encodeInput] at he
      · rw [hq] at he; simp [encodeFlush] at he
      · rw [hq] at he; cases o <;> simp [encodeVote] at he
      · rw [hq] at he; simp [encodeEarly] at he
      · rw [hq] at he; simp [encodeEarlySelf] at he
      · rw [hq] at he; simp [encodeVoteEarly] at he
      · rw [hq] at he; simp [encodeCand] at he
      · rw [hq] at he; cases o <;> simp [encodeMark] at he
      · rw [hq] at he; simp [encodeMarkSelf] at he
      · rw [hq] at he; simp [encodeCandEarly] at he
      · rw [hq] at he; simp [encodeDecEarly] at he
      · rw [hq] at he; simp [encodeCandBallot] at he
      · rw [hq] at he; simp [encodeCandSelf] at he
      · exact absurd (hq ▸ he).symm (encodeCast_ne_nil b)
      · exact absurd (hq ▸ he).symm (encodeCastEarly_ne_nil m)
      · exact absurd (hq ▸ he).symm (encodeCastSelf_ne_nil m)
      · rw [hq] at he; cases o <;> simp [encodeState] at he
      · exact ⟨b, hs, hc⟩
    · have hold : e ∈ ((impl f).node st n).fast.grp.stateMsgs →
          ((impl f).node st' e.1).fast.grp.state = some e.2 := fun h =>
        (M _).2.1 _ (ih.stateRecv n e h hh)
      rcases step_grp hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · rw [e1, (Node.fastSend_fast _ _).2.2.2.2.1] at h; exact hold h
      · rw [e1] at h
        rcases (Node.handleMsg_grp msg ((impl f).node st n)).2.2.2.2.2.2.2.2.2.2.2 e h with
            h | ⟨hq, he2⟩ | ⟨q, b, hq, hd, he2⟩ | ⟨hsrc, hcm, b, hbm, he2⟩
        · exact hold h
        · rw [he2]
          have hfst : msg.1 = e.1 := congrArg Prod.fst hq
          have hsnd : msg.2 = [9] := congrArg Prod.snd hq
          exact hfst ▸ (M _).2.1 _ (ih.noneSent msg hm (hfst.symm ▸ hh) hsnd)
        · rw [he2]
          have hfst : msg.1 = e.1 := congrArg Prod.fst hq
          have hsnd : msg.2 = 10 :: q := congrArg Prod.snd hq
          obtain ⟨c, h1, h2⟩ := ih.stateSent msg hm (hfst.symm ▸ hh) q hsnd
          rw [← hlen (ih.ballot _ _ (ih.commit _ _ h1).2.1).2.1 h2 hd]
          exact hfst ▸ (M _).2.1 _ h1
        · rw [he2]
          rw [← e1] at hcm hbm
          have hhh : nodeIsByz msg.1 = false := hsrc ▸ hh
          obtain ⟨c, hst, -⟩ := hconfRecv' n msg.1 hcm hhh
          have hbal1 := (hcommit' msg.1 c hst).2.1
          have hbal2 := hcastRecv' n (msg.1, b) hbm hhh
          have heq : b = c := Option.some.inj (hbal2.symm.trans hbal1)
          rw [hsrc, heq]
          exact hst
    · have hold : ((impl f).node st n).fast.grp.ballot = some b →
          ((impl f).node st' n).fast.vote = some none ∧ b.1.length ≤ participants.length ∧
            n ∈ participants ∧ b.2 ∈ ((impl f).node st' n).validVotes ∧ FastProposed f st' b.2 :=
        fun h => by
          obtain ⟨h1, h2, h3, h4, h5⟩ := ih.ballot n b h
          exact ⟨step_vote_mono hstep h1, h2, h3, hvm n h4, hfp _ h5⟩
      rcases step_grp hstep n with e1 | ⟨hn, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · have h' := h
        rw [e1, (Node.fastSend_fast _ _).2.2.2.2.1] at h'
        obtain ⟨g1, g2, g3, -⟩ := Node.sendInput_choose_vote n ((impl f).node st n)
        rcases Fast.castVote_ballot h' with h1 | ⟨h1, -, h2, h3, j, hj, h4⟩
        · rw [g3] at h1; exact hold h1
        · rw [g2] at h4
          refine ⟨?_, h2, hn, hvm n h3, hfp _ ?_⟩
          · rw [e1, (Node.fastSend_fast _ _).2.2.2.1]; exact h1
          · cases hb : nodeIsByz j with
            | true => exact .inr ⟨j, hj, hb⟩
            | false => exact .inl ⟨j, hb, F.recv n _ h4 hb⟩
      · rw [e1, (handleMsg_grp_own _ _).1] at h; exact hold h
    · rcases step_fast hstep n with e1 | ⟨hn, e1 | ⟨msg, -, e1⟩⟩
      · rw [e1] at hv hb; exact ih.earlyBallot n v b hv hb
      · rw [e1] at hv hb
        have hpre : v ∈ ((impl f).node st n).validVotes ∧
            ∃ leader, participants.head? = some leader ∧
              (leader, v) ∈ ((impl f).node st n).fast.inMsgs := by
          rcases Node.fastSend_early hv with h1 | ⟨-, -, -, h2, leader, hph, hmem⟩
          · obtain ⟨-, h2, -, leader, hph, hmem⟩ := F.early n v h1
            exact ⟨h2, leader, hph, hmem⟩
          · exact ⟨h2, leader, hph, hmem⟩
        rw [(Node.fastSend_fast _ _).2.2.2.2.1] at hb
        rcases Fast.castVote_ballot_head hb with h1 | hhead
        · rw [(Node.sendInput_choose_vote _ _).2.2.1] at h1
          rcases Node.fastSend_early hv with hv0 | ⟨-, hvnone, -⟩
          · exact ih.earlyBallot n v b hv0 h1
          · have hvn := (ih.ballot n b h1).1
            rw [hvnone] at hvn; cases hvn
        · obtain ⟨hvv, leader, hph, hmem⟩ := hpre
          have hvi : ((((impl f).node st n).preCast n).validInputs ((impl f).node st n).validVotes).head? =
              some (leader, v) := by
            apply Fast.validInputs_head?_of_leader hph
            · rw [(Node.sendInput_choose_vote _ _).2.1]; exact F.inNodup n
            · rw [(Node.sendInput_choose_vote _ _).2.1]; exact hmem
            · exact hvv
          rw [hvi] at hhead
          exact (Option.some.inj hhead).symm
      · rw [e1, (Node.handleMsg_fast _ _).2.2.2.1] at hv
        rw [e1, (handleMsg_grp_own _ _).1] at hb
        exact ih.earlyBallot n v b hv hb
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
            change (Group.fix _ _ _).1.ballotMsgs = _
            rw [Group.fix_fields]
          unfold Fast.Clear at h1 ⊢
          rw [h2] at h1
          exact h1
      · rw [e1, (Node.handleMsg_fast _ _).1] at h; exact ih.clear n v h

end FastInv

end Das
