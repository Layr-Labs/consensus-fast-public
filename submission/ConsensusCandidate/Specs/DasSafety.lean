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
theorem _root_.Das.Fast.recvVote_ownVoteMsgs (src : ℕ) (o : Option ConsensusVal) (F : Fast) :
    (F.recvVote src o).ownVoteMsgs = F.ownVoteMsgs := by
  unfold Fast.recvVote
  split_ifs <;> rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.recvVote_chunkVoteMsgs (src : ℕ) (o : Option ConsensusVal) (F : Fast) :
    (F.recvVote src o).chunkVoteMsgs = F.chunkVoteMsgs := by
  unfold Fast.recvVote
  split_ifs <;> rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.recvInput_inMsgs (src : ℕ) (v : ConsensusVal) (F : Fast) :
    (F.recvInput src v).inMsgs =
      if inNats src (F.inMsgs.map Prod.fst) then F.inMsgs else F.inMsgs ++ [(src, v)] := by
  unfold Fast.recvInput
  split_ifs <;> simp [Fast.recvVote_inMsgs]

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.recvInput_ownVoteMsgs (src : ℕ) (v : ConsensusVal) (F : Fast) :
    (F.recvInput src v).ownVoteMsgs = F.ownVoteMsgs := by
  unfold Fast.recvInput
  split_ifs <;> simp [Fast.recvVote_ownVoteMsgs]

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.recvInput_chunkVoteMsgs (src : ℕ) (v : ConsensusVal) (F : Fast) :
    (F.recvInput src v).chunkVoteMsgs = F.chunkVoteMsgs := by
  unfold Fast.recvInput
  split_ifs <;> simp [Fast.recvVote_chunkVoteMsgs]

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
theorem _root_.Das.Fast.recvInput_voteMsgs_subset (src : ℕ) (v : ConsensusVal) (F : Fast) :
    F.voteMsgs ⊆ (F.recvInput src v).voteMsgs := by
  unfold Fast.recvInput
  split_ifs
  · exact List.Subset.refl _
  · dsimp only
    exact Fast.recvVote_subset src (some v) { F with inMsgs := F.inMsgs ++ [(src, v)] }
  · exact List.Subset.refl _

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.mem_recvInput_voteMsgs {src : ℕ} {v : ConsensusVal} {F : Fast}
    {e : ℕ × Option ConsensusVal} (h : e ∈ (F.recvInput src v).voteMsgs) :
    e ∈ F.voteMsgs ∨ (src ∈ F.ownVoteMsgs ∧ e = (src, some v)) := by
  unfold Fast.recvInput at h
  split_ifs at h with h1 h2
  · exact .inl h
  · rcases Fast.mem_recvVote h with h | rfl
    · exact .inl h
    · exact .inr ⟨(inNats_iff _ _).1 h2, rfl⟩
  · exact .inl h

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.recvVoteOwn_inMsgs (src : ℕ) (F : Fast) :
    (F.recvVoteOwn src).inMsgs = F.inMsgs := by
  unfold Fast.recvVoteOwn
  dsimp only
  split
  · rw [Fast.recvVote_inMsgs]
    split_ifs <;> rfl
  · split_ifs <;> rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.recvVoteOwn_ownVoteMsgs (src : ℕ) (F : Fast) :
    F.ownVoteMsgs ⊆ (F.recvVoteOwn src).ownVoteMsgs ∧
      ∀ a ∈ (F.recvVoteOwn src).ownVoteMsgs, a ∈ F.ownVoteMsgs ∨ a = src := by
  unfold Fast.recvVoteOwn
  dsimp only
  split
  · rw [Fast.recvVote_ownVoteMsgs]
    split_ifs
    · exact ⟨List.Subset.refl _, fun _ h => .inl h⟩
    · exact ⟨List.subset_append_left _ _, fun _ h => (List.mem_append.1 h).imp id List.mem_singleton.1⟩
  · split_ifs
    · exact ⟨List.Subset.refl _, fun _ h => .inl h⟩
    · exact ⟨List.subset_append_left _ _, fun _ h => (List.mem_append.1 h).imp id List.mem_singleton.1⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.recvVoteOwn_mem (src : ℕ) (F : Fast) :
    src ∈ (F.recvVoteOwn src).ownVoteMsgs := by
  unfold Fast.recvVoteOwn
  dsimp only
  split
  · rw [Fast.recvVote_ownVoteMsgs]
    split_ifs with h
    · exact (inNats_iff _ _).1 h
    · exact List.mem_append_right _ (List.mem_singleton_self _)
  · split_ifs with h
    · exact (inNats_iff _ _).1 h
    · exact List.mem_append_right _ (List.mem_singleton_self _)

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.recvVoteOwn_voteMsgs_subset (src : ℕ) (F : Fast) :
    F.voteMsgs ⊆ (F.recvVoteOwn src).voteMsgs := by
  unfold Fast.recvVoteOwn
  dsimp only
  split
  · next a v _ =>
    have hsub := Fast.recvVote_subset src (some v)
      (if inNats src F.ownVoteMsgs then F else { F with ownVoteMsgs := F.ownVoteMsgs ++ [src] })
    split_ifs at hsub ⊢ <;> exact hsub
  · split_ifs <;> exact List.Subset.refl _

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.recvVoteOwn_chunkVoteMsgs (src : ℕ) (F : Fast) :
    (F.recvVoteOwn src).chunkVoteMsgs = F.chunkVoteMsgs := by
  unfold Fast.recvVoteOwn
  dsimp only
  split
  · rw [Fast.recvVote_chunkVoteMsgs]
    split_ifs <;> rfl
  · split_ifs <;> rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.recvChunkVote_fields (src idx pos : ℕ) (F : Fast) :
    (F.recvChunkVote src idx pos).inMsgs = F.inMsgs ∧
    (F.recvChunkVote src idx pos).inSent = F.inSent ∧
    (F.recvChunkVote src idx pos).pingSent = F.pingSent ∧
    (F.recvChunkVote src idx pos).pingMsgs = F.pingMsgs ∧
    (F.recvChunkVote src idx pos).vote = F.vote ∧
    (F.recvChunkVote src idx pos).ownVoteMsgs = F.ownVoteMsgs ∧
    (F.recvChunkVote src idx pos).grp = F.grp ∧
    (F.recvChunkVote src idx pos).lock = F.lock ∧
    (F.recvChunkVote src idx pos).bootTicks = F.bootTicks ∧
    F.voteMsgs ⊆ (F.recvChunkVote src idx pos).voteMsgs ∧
    F.chunkVoteMsgs ⊆ (F.recvChunkVote src idx pos).chunkVoteMsgs ∧
    (∀ e ∈ (F.recvChunkVote src idx pos).chunkVoteMsgs,
      e ∈ F.chunkVoteMsgs ∨ e = (src, idx, pos)) := by
  have hV : ∀ (v : ConsensusVal) (F0 : Fast),
      (F0.recvVote src (some v)).inMsgs = F0.inMsgs ∧
      (F0.recvVote src (some v)).inSent = F0.inSent ∧
      (F0.recvVote src (some v)).pingSent = F0.pingSent ∧
      (F0.recvVote src (some v)).pingMsgs = F0.pingMsgs ∧
      (F0.recvVote src (some v)).vote = F0.vote ∧
      (F0.recvVote src (some v)).ownVoteMsgs = F0.ownVoteMsgs ∧
      (F0.recvVote src (some v)).grp = F0.grp ∧
      (F0.recvVote src (some v)).lock = F0.lock ∧
      (F0.recvVote src (some v)).bootTicks = F0.bootTicks ∧
      F0.voteMsgs ⊆ (F0.recvVote src (some v)).voteMsgs ∧
      (F0.recvVote src (some v)).chunkVoteMsgs = F0.chunkVoteMsgs := fun v F0 => by
    unfold Fast.recvVote
    split_ifs
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.subset_append_left _ _, rfl⟩
  unfold Fast.recvChunkVote
  dsimp only
  set F1 : Fast :=
    if F.chunkVoteMsgs.any fun m => decide (m.1 = src) && decide (m.2.1 = idx) && decide (m.2.2 = pos) then F
    else { F with chunkVoteMsgs := F.chunkVoteMsgs ++ [(src, idx, pos)] }
  have hF1 : F1.inMsgs = F.inMsgs ∧ F1.inSent = F.inSent ∧ F1.pingSent = F.pingSent ∧
      F1.pingMsgs = F.pingMsgs ∧ F1.vote = F.vote ∧ F1.ownVoteMsgs = F.ownVoteMsgs ∧
      F1.grp = F.grp ∧ F1.lock = F.lock ∧ F1.bootTicks = F.bootTicks ∧
      F1.voteMsgs = F.voteMsgs ∧ F.chunkVoteMsgs ⊆ F1.chunkVoteMsgs ∧
      ∀ e ∈ F1.chunkVoteMsgs, e ∈ F.chunkVoteMsgs ∨ e = (src, idx, pos) := by
    unfold F1
    split_ifs
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.subset_append_left _ _,
        fun _ h => (List.mem_append.1 h).imp id List.mem_singleton.1⟩
  cases hch : F1.grp.chunkOf src idx with
  | none =>
    simp only [hch]
    exact ⟨hF1.1, hF1.2.1, hF1.2.2.1, hF1.2.2.2.1, hF1.2.2.2.2.1, hF1.2.2.2.2.2.1,
      hF1.2.2.2.2.2.2.1, hF1.2.2.2.2.2.2.2.1, hF1.2.2.2.2.2.2.2.2.1,
      by rw [hF1.2.2.2.2.2.2.2.2.2.1], hF1.2.2.2.2.2.2.2.2.2.2.1, hF1.2.2.2.2.2.2.2.2.2.2.2⟩
  | some c =>
    simp only [hch]
    cases hp : c[pos]? with
    | none =>
      simp only [hp]
      exact ⟨hF1.1, hF1.2.1, hF1.2.2.1, hF1.2.2.2.1, hF1.2.2.2.2.1, hF1.2.2.2.2.2.1,
        hF1.2.2.2.2.2.2.1, hF1.2.2.2.2.2.2.2.1, hF1.2.2.2.2.2.2.2.2.1,
        by rw [hF1.2.2.2.2.2.2.2.2.2.1], hF1.2.2.2.2.2.2.2.2.2.2.1, hF1.2.2.2.2.2.2.2.2.2.2.2⟩
    | some v =>
      simp only [hp]
      have hv := hV v F1
      refine ⟨hv.1.trans hF1.1, hv.2.1.trans hF1.2.1, hv.2.2.1.trans hF1.2.2.1,
        hv.2.2.2.1.trans hF1.2.2.2.1, hv.2.2.2.2.1.trans hF1.2.2.2.2.1,
        hv.2.2.2.2.2.1.trans hF1.2.2.2.2.2.1, hv.2.2.2.2.2.2.1.trans hF1.2.2.2.2.2.2.1,
        hv.2.2.2.2.2.2.2.1.trans hF1.2.2.2.2.2.2.2.1,
        hv.2.2.2.2.2.2.2.2.1.trans hF1.2.2.2.2.2.2.2.2.1,
        by rw [← hF1.2.2.2.2.2.2.2.2.2.1]; exact hv.2.2.2.2.2.2.2.2.2.1,
        by rw [hv.2.2.2.2.2.2.2.2.2.2]; exact hF1.2.2.2.2.2.2.2.2.2.2.1,
        fun e he => hF1.2.2.2.2.2.2.2.2.2.2.2 e (hv.2.2.2.2.2.2.2.2.2.2 ▸ he)⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.recvChunkVote_mem (src idx pos : ℕ) (F : Fast) :
    (src, idx, pos) ∈ (F.recvChunkVote src idx pos).chunkVoteMsgs := by
  unfold Fast.recvChunkVote
  dsimp only
  set F1 : Fast :=
    if F.chunkVoteMsgs.any fun m => decide (m.1 = src) && decide (m.2.1 = idx) && decide (m.2.2 = pos) then F
    else { F with chunkVoteMsgs := F.chunkVoteMsgs ++ [(src, idx, pos)] }
  have hmem : (src, idx, pos) ∈ F1.chunkVoteMsgs := by
    unfold F1
    split_ifs with h
    · obtain ⟨⟨a, i, p⟩, hm, ha⟩ := List.any_eq_true.1 h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ha
      exact hm
    · exact List.mem_append_right _ (List.mem_singleton_self _)
  cases hch : F1.grp.chunkOf src idx with
  | none => simp only [hch]; exact hmem
  | some c =>
    simp only [hch]
    cases hp : c[pos]? with
    | none => simp only [hp]; exact hmem
    | some v => simp only [hp, Fast.recvVote_chunkVoteMsgs]; exact hmem

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.mem_recvChunkVote_voteMsgs {src idx pos : ℕ} {F : Fast}
    {e : ℕ × Option ConsensusVal} (h : e ∈ (F.recvChunkVote src idx pos).voteMsgs) :
    e ∈ F.voteMsgs ∨ ∃ c v, F.grp.chunkOf src idx = some c ∧ c[pos]? = some v ∧ e = (src, some v) := by
  unfold Fast.recvChunkVote at h
  dsimp only at h
  set F1 : Fast :=
    if F.chunkVoteMsgs.any fun m => decide (m.1 = src) && decide (m.2.1 = idx) && decide (m.2.2 = pos) then F
    else { F with chunkVoteMsgs := F.chunkVoteMsgs ++ [(src, idx, pos)] }
  have hgrp : F1.grp = F.grp := by unfold F1; split_ifs <;> rfl
  have hvm : F1.voteMsgs = F.voteMsgs := by unfold F1; split_ifs <;> rfl
  cases hch : F1.grp.chunkOf src idx with
  | none =>
    simp only [hch] at h
    exact .inl (hvm ▸ h)
  | some c =>
    simp only [hch] at h
    cases hp : c[pos]? with
    | none =>
      simp only [hp] at h
      exact .inl (hvm ▸ h)
    | some v =>
      simp only [hp] at h
      rcases Fast.mem_recvVote h with h | rfl
      · exact .inl (hvm ▸ h)
      · exact .inr ⟨c, v, hgrp ▸ hch, hp, rfl⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.recvPreRowChunk_fields (src idx : ℕ) (vals : List ConsensusVal) (F : Fast) :
    (F.recvPreRowChunk src idx vals).inMsgs = F.inMsgs ∧
    (F.recvPreRowChunk src idx vals).inSent = F.inSent ∧
    (F.recvPreRowChunk src idx vals).pingSent = F.pingSent ∧
    F.pingMsgs ⊆ (F.recvPreRowChunk src idx vals).pingMsgs ∧
    (idx = 0 → src ∈ (F.recvPreRowChunk src idx vals).pingMsgs) ∧
    (F.recvPreRowChunk src idx vals).vote = F.vote ∧
    (F.recvPreRowChunk src idx vals).ownVoteMsgs = F.ownVoteMsgs ∧
    (F.recvPreRowChunk src idx vals).chunkVoteMsgs = F.chunkVoteMsgs ∧
    (F.recvPreRowChunk src idx vals).grp = F.grp.recvChunk src idx vals ∧
    (F.recvPreRowChunk src idx vals).lock = F.lock ∧
    (F.recvPreRowChunk src idx vals).bootTicks = F.bootTicks ∧
    F.voteMsgs ⊆ (F.recvPreRowChunk src idx vals).voteMsgs := by
  have hV : ∀ (v : ConsensusVal) (F0 : Fast),
      (F0.recvVote src (some v)).inMsgs = F0.inMsgs ∧
      (F0.recvVote src (some v)).inSent = F0.inSent ∧
      (F0.recvVote src (some v)).pingSent = F0.pingSent ∧
      (F0.recvVote src (some v)).pingMsgs = F0.pingMsgs ∧
      (F0.recvVote src (some v)).vote = F0.vote ∧
      (F0.recvVote src (some v)).ownVoteMsgs = F0.ownVoteMsgs ∧
      (F0.recvVote src (some v)).chunkVoteMsgs = F0.chunkVoteMsgs ∧
      (F0.recvVote src (some v)).grp = F0.grp ∧
      (F0.recvVote src (some v)).lock = F0.lock ∧
      (F0.recvVote src (some v)).bootTicks = F0.bootTicks ∧
      F0.voteMsgs ⊆ (F0.recvVote src (some v)).voteMsgs := fun v F0 => by
    unfold Fast.recvVote
    split_ifs
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.subset_append_left _ _⟩
  unfold Fast.recvPreRowChunk
  dsimp only
  set F1 : Fast := { F with grp := F.grp.recvChunk src idx vals }
  set F2 : Fast := if idx = 0 then { F1 with pingMsgs := src :: F1.pingMsgs } else F1
  have hF2 : F2.inMsgs = F.inMsgs ∧ F2.inSent = F.inSent ∧ F2.pingSent = F.pingSent ∧
      F.pingMsgs ⊆ F2.pingMsgs ∧ (idx = 0 → src ∈ F2.pingMsgs) ∧ F2.vote = F.vote ∧
      F2.ownVoteMsgs = F.ownVoteMsgs ∧ F2.chunkVoteMsgs = F.chunkVoteMsgs ∧
      F2.grp = F.grp.recvChunk src idx vals ∧ F2.lock = F.lock ∧ F2.bootTicks = F.bootTicks ∧
      F2.voteMsgs = F.voteMsgs := by
    unfold F2 F1
    split_ifs with h0
    · exact ⟨rfl, rfl, rfl, List.subset_cons_self _ _, fun _ => List.mem_cons_self,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, List.Subset.refl _, fun h => absurd h h0,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases hch : F2.grp.chunkOf src idx with
  | none =>
    simp only [hch]
    exact ⟨hF2.1, hF2.2.1, hF2.2.2.1, hF2.2.2.2.1, hF2.2.2.2.2.1, hF2.2.2.2.2.2.1,
      hF2.2.2.2.2.2.2.1, hF2.2.2.2.2.2.2.2.1, hF2.2.2.2.2.2.2.2.2.1, hF2.2.2.2.2.2.2.2.2.2.1,
      hF2.2.2.2.2.2.2.2.2.2.2.1, by rw [hF2.2.2.2.2.2.2.2.2.2.2.2]⟩
  | some c =>
    simp only [hch]
    cases hf : F2.chunkVoteMsgs.find? (fun m => decide (m.1 = src) && decide (m.2.1 = idx) && decide (m.2.2 < c.length)) with
    | none =>
      simp only [hf]
      exact ⟨hF2.1, hF2.2.1, hF2.2.2.1, hF2.2.2.2.1, hF2.2.2.2.2.1, hF2.2.2.2.2.2.1,
        hF2.2.2.2.2.2.2.1, hF2.2.2.2.2.2.2.2.1, hF2.2.2.2.2.2.2.2.2.1, hF2.2.2.2.2.2.2.2.2.2.1,
        hF2.2.2.2.2.2.2.2.2.2.2.1, by rw [hF2.2.2.2.2.2.2.2.2.2.2.2]⟩
    | some m =>
      simp only [hf]
      cases hp : c[m.2.2]? with
      | none =>
        simp only [hp]
        exact ⟨hF2.1, hF2.2.1, hF2.2.2.1, hF2.2.2.2.1, hF2.2.2.2.2.1, hF2.2.2.2.2.2.1,
          hF2.2.2.2.2.2.2.1, hF2.2.2.2.2.2.2.2.1, hF2.2.2.2.2.2.2.2.2.1, hF2.2.2.2.2.2.2.2.2.2.1,
          hF2.2.2.2.2.2.2.2.2.2.2.1, by rw [hF2.2.2.2.2.2.2.2.2.2.2.2]⟩
      | some v =>
        simp only [hp]
        have hv := hV v F2
        exact ⟨hv.1.trans hF2.1, hv.2.1.trans hF2.2.1, hv.2.2.1.trans hF2.2.2.1,
          by rw [hv.2.2.2.1]; exact hF2.2.2.2.1,
          fun h0 => by rw [hv.2.2.2.1]; exact hF2.2.2.2.2.1 h0,
          hv.2.2.2.2.1.trans hF2.2.2.2.2.2.1,
          hv.2.2.2.2.2.1.trans hF2.2.2.2.2.2.2.1,
          hv.2.2.2.2.2.2.1.trans hF2.2.2.2.2.2.2.2.1,
          hv.2.2.2.2.2.2.2.1.trans hF2.2.2.2.2.2.2.2.2.1,
          hv.2.2.2.2.2.2.2.2.1.trans hF2.2.2.2.2.2.2.2.2.2.1,
          hv.2.2.2.2.2.2.2.2.2.1.trans hF2.2.2.2.2.2.2.2.2.2.2.1,
          by rw [← hF2.2.2.2.2.2.2.2.2.2.2.2]; exact hv.2.2.2.2.2.2.2.2.2.2⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.mem_recvPreRowChunk_voteMsgs {src idx : ℕ} {vals : List ConsensusVal}
    {F : Fast} {e : ℕ × Option ConsensusVal} (h : e ∈ (F.recvPreRowChunk src idx vals).voteMsgs) :
    e ∈ F.voteMsgs ∨
      ∃ pos c v, (src, idx, pos) ∈ F.chunkVoteMsgs ∧
        (F.grp.recvChunk src idx vals).chunkOf src idx = some c ∧ c[pos]? = some v ∧
        e = (src, some v) := by
  unfold Fast.recvPreRowChunk at h
  dsimp only at h
  set F1 : Fast := { F with grp := F.grp.recvChunk src idx vals }
  set F2 : Fast := if idx = 0 then { F1 with pingMsgs := src :: F1.pingMsgs } else F1
  have hgrp : F2.grp = F.grp.recvChunk src idx vals := by unfold F2 F1; split_ifs <;> rfl
  have hcv : F2.chunkVoteMsgs = F.chunkVoteMsgs := by unfold F2 F1; split_ifs <;> rfl
  have hvm : F2.voteMsgs = F.voteMsgs := by unfold F2 F1; split_ifs <;> rfl
  cases hch : F2.grp.chunkOf src idx with
  | none => simp only [hch] at h; exact .inl (hvm ▸ h)
  | some c =>
    simp only [hch] at h
    cases hf : F2.chunkVoteMsgs.find? (fun m => decide (m.1 = src) && decide (m.2.1 = idx) && decide (m.2.2 < c.length)) with
    | none => simp only [hf] at h; exact .inl (hvm ▸ h)
    | some m =>
      simp only [hf] at h
      cases hp : c[m.2.2]? with
      | none => simp only [hp] at h; exact .inl (hvm ▸ h)
      | some v =>
        simp only [hp] at h
        rcases Fast.mem_recvVote h with h | rfl
        · exact .inl (hvm ▸ h)
        · have hmem := hcv ▸ List.mem_of_find?_eq_some hf
          have hpred := List.find?_some hf
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
          obtain ⟨⟨h1, h2⟩, -⟩ := hpred
          obtain ⟨a, i, p⟩ := m
          dsimp only at h1 h2 hp hmem
          subst h1 h2
          exact .inr ⟨p, c, v, hmem, hgrp ▸ hch, hp, rfl⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
/-- Every buffered chunk-referenced vote whose chunk has arrived with a valid index has
materialized in `voteMsgs`. -/
def _root_.Das.Fast.ChunkVoteResolved (F : Fast) : Prop :=
  ∀ src idx pos c, (src, idx, pos) ∈ F.chunkVoteMsgs →
    F.grp.chunkOf src idx = some c → pos < c.length → ∃ o, (src, o) ∈ F.voteMsgs

omit [ConsensusParticipant] [ConsensusCommittee] in
/-- Every buffered self-proposal vote whose sender's input has arrived has materialized in
`voteMsgs`. -/
def _root_.Das.Fast.OwnVoteResolved (F : Fast) : Prop :=
  ∀ src, src ∈ F.ownVoteMsgs → (∃ v, (src, v) ∈ F.inMsgs) → ∃ o, (src, o) ∈ F.voteMsgs

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.recvVote_mem (src : ℕ) (o : Option ConsensusVal) (F : Fast) :
    ∃ w, (src, w) ∈ (F.recvVote src o).voteMsgs := by
  unfold Fast.recvVote
  split_ifs with h
  · obtain ⟨⟨a, w⟩, h1, rfl⟩ := List.mem_map.1 ((inNats_iff _ _).1 h)
    exact ⟨w, h1⟩
  · exact ⟨o, List.mem_append_right _ (List.mem_singleton_self _)⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.recvInput_resolved (src : ℕ) (v : ConsensusVal) {F : Fast}
    (h : F.OwnVoteResolved) : (F.recvInput src v).OwnVoteResolved := by
  intro j hj ⟨w, hw⟩
  rw [Fast.recvInput_ownVoteMsgs] at hj
  rw [Fast.recvInput_inMsgs] at hw
  unfold Fast.recvInput
  split_ifs with h1 h2
  · rw [if_pos h1] at hw
    exact h j hj ⟨w, hw⟩
  · rw [if_neg h1] at hw
    by_cases he : j = src
    · subst he
      exact Fast.recvVote_mem j (some v) _
    · rcases List.mem_append.1 hw with hw | hw
      · obtain ⟨o, ho⟩ := h j hj ⟨w, hw⟩
        exact ⟨o, Fast.recvVote_subset src (some v) { F with inMsgs := F.inMsgs ++ [(src, v)] } ho⟩
      · cases List.mem_singleton.1 hw
        exact absurd rfl he
  · rw [if_neg h1] at hw
    rcases List.mem_append.1 hw with hw | hw
    · exact h j hj ⟨w, hw⟩
    · cases List.mem_singleton.1 hw
      exact absurd ((inNats_iff _ _).2 hj) h2

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.recvVoteOwn_resolved (src : ℕ) {F : Fast}
    (h : F.OwnVoteResolved) : (F.recvVoteOwn src).OwnVoteResolved := by
  intro j hj ⟨w, hw⟩
  rw [Fast.recvVoteOwn_inMsgs] at hw
  rcases (Fast.recvVoteOwn_ownVoteMsgs src F).2 j hj with hj' | rfl
  · obtain ⟨o, ho⟩ := h j hj' ⟨w, hw⟩
    exact ⟨o, Fast.recvVoteOwn_voteMsgs_subset src F ho⟩
  · unfold Fast.recvVoteOwn
    dsimp only
    split
    · next a u _ => exact Fast.recvVote_mem j (some u) _
    · next hnone =>
      exfalso
      have hmem : (j, w) ∈ (if inNats j F.ownVoteMsgs then F
          else { F with ownVoteMsgs := F.ownVoteMsgs ++ [j] }).inMsgs := by
        split_ifs <;> exact hw
      have hbad := List.find?_eq_none.1 hnone (j, w) hmem
      simp at hbad

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Fast.mem_recvVoteOwn_voteMsgs {src : ℕ} {F : Fast}
    {e : ℕ × Option ConsensusVal} (h : e ∈ (F.recvVoteOwn src).voteMsgs) :
    e ∈ F.voteMsgs ∨ ∃ v, (src, v) ∈ F.inMsgs ∧ e = (src, some v) := by
  unfold Fast.recvVoteOwn at h
  dsimp only at h
  split at h
  · next a v hf =>
    have hmem := List.mem_of_find?_eq_some hf
    have ha : a = src := of_decide_eq_true (by simpa using List.find?_some hf)
    subst ha
    have hin : (a, v) ∈ F.inMsgs := by split_ifs at hmem <;> exact hmem
    rcases Fast.mem_recvVote h with h | rfl
    · exact .inl (by split_ifs at h <;> exact h)
    · exact .inr ⟨v, hin, rfl⟩
  · exact .inl (by split_ifs at h <;> exact h)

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

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- An input recorded when handling a message was recorded before, or is the content of the
message. -/
theorem handleMsg_inMsgs {msg : Message} {s : Node} {e : ℕ × ConsensusVal}
    (h : e ∈ (s.handleMsg msg).fast.inMsgs) :
    e ∈ s.fast.inMsgs ∨
      ∃ q, msg = (e.1, 231 :: q) ∧ ConsensusValSerial.decode q = some e.2 := by
  obtain ⟨src, p⟩ := msg
  unfold Node.handleMsg at h
  split at h
  · exact .inl h
  · simp only [Fast.recv] at h
    split at h
    · split at h
      · next v hv =>
        rw [Fast.recvInput_inMsgs] at h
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
    · rw [Fast.recvVoteOwn_inMsgs] at h
      exact .inl h
    · exact .inl h
    · split at h <;> exact .inl h
    · exact .inl h
    · split at h
      · rw [(Fast.recvChunkVote_fields _ _ _ _).1] at h
        exact .inl h
      · split at h
        · rw [Fast.recvVote_inMsgs] at h
          exact .inl h
        · split at h
          · change e ∈ (Fast.recvVote _ _ _).inMsgs at h
            rw [Fast.recvVote_inMsgs] at h
            exact .inl h
          · split at h
            · change e ∈ (Fast.recvVote _ _ _).inMsgs at h
              rw [Fast.recvVote_inMsgs] at h
              exact .inl h
            · split at h
              · rw [(Fast.recvPreRowChunk_fields _ _ _ _).1] at h
                exact .inl h
              · exact .inl h

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- A self-proposal vote recorded when handling a message was recorded before, or is `encodeVoteOwn`. -/
theorem handleMsg_ownVoteMsgs {msg : Message} {s : Node} {src : ℕ}
    (h : src ∈ (s.handleMsg msg).fast.ownVoteMsgs) :
    src ∈ s.fast.ownVoteMsgs ∨ msg = (src, [235]) := by
  obtain ⟨a, p⟩ := msg
  unfold Node.handleMsg at h
  split at h
  · exact .inl h
  · simp only [Fast.recv] at h
    split at h
    · split at h
      · rw [Fast.recvInput_ownVoteMsgs] at h; exact .inl h
      · exact .inl h
    · exact .inl h
    · rw [Fast.recvVote_ownVoteMsgs] at h; exact .inl h
    · rcases (Fast.recvVoteOwn_ownVoteMsgs a s.fast).2 src h with h | rfl
      · exact .inl h
      · exact .inr rfl
    · exact .inl h
    · split at h <;> exact .inl h
    · exact .inl h
    · split at h
      · rw [(Fast.recvChunkVote_fields _ _ _ _).2.2.2.2.2.1] at h; exact .inl h
      · split at h
        · rw [Fast.recvVote_ownVoteMsgs] at h; exact .inl h
        · split at h
          · change src ∈ (Fast.recvVote _ _ _).ownVoteMsgs at h
            rw [Fast.recvVote_ownVoteMsgs] at h; exact .inl h
          · split at h
            · change src ∈ (Fast.recvVote _ _ _).ownVoteMsgs at h
              rw [Fast.recvVote_ownVoteMsgs] at h; exact .inl h
            · split at h
              · rw [(Fast.recvPreRowChunk_fields _ _ _ _).2.2.2.2.2.2.1] at h; exact .inl h
              · exact .inl h

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- A chunk-referenced vote recorded when handling a message was recorded before, or is a
decoded `decodeChunkVote` payload. -/
theorem handleMsg_chunkVoteMsgs {msg : Message} {s : Node} {e : ℕ × ℕ × ℕ}
    (h : e ∈ (s.handleMsg msg).fast.chunkVoteMsgs) :
    e ∈ s.fast.chunkVoteMsgs ∨ (msg.1 = e.1 ∧ decodeChunkVote msg.2 = some (e.2.1, e.2.2)) := by
  obtain ⟨a, p⟩ := msg
  unfold Node.handleMsg at h
  split at h
  · exact .inl h
  · simp only [Fast.recv] at h
    split at h
    · split at h
      · rw [Fast.recvInput_chunkVoteMsgs] at h; exact .inl h
      · exact .inl h
    · exact .inl h
    · rw [Fast.recvVote_chunkVoteMsgs] at h; exact .inl h
    · rw [Fast.recvVoteOwn_chunkVoteMsgs] at h; exact .inl h
    · exact .inl h
    · split at h <;> exact .inl h
    · exact .inl h
    · split at h
      · next idx pos hd =>
        rcases (Fast.recvChunkVote_fields a idx pos s.fast).2.2.2.2.2.2.2.2.2.2.2 e h with h | rfl
        · exact .inl h
        · exact .inr ⟨rfl, hd⟩
      · split at h
        · rw [Fast.recvVote_chunkVoteMsgs] at h; exact .inl h
        · split at h
          · change e ∈ (Fast.recvVote _ _ _).chunkVoteMsgs at h
            rw [Fast.recvVote_chunkVoteMsgs] at h; exact .inl h
          · split at h
            · change e ∈ (Fast.recvVote _ _ _).chunkVoteMsgs at h
              rw [Fast.recvVote_chunkVoteMsgs] at h; exact .inl h
            · split at h
              · rw [(Fast.recvPreRowChunk_fields _ _ _ _).2.2.2.2.2.2.2.1] at h; exact .inl h
              · exact .inl h

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Handling a message keeps recorded chunk-referenced votes. -/
theorem handleMsg_chunkVote_mono (msg : Message) (s : Node) :
    s.fast.chunkVoteMsgs ⊆ (s.handleMsg msg).fast.chunkVoteMsgs := by
  obtain ⟨src, p⟩ := msg
  unfold Node.handleMsg
  split
  · exact List.Subset.refl _
  · simp only [Fast.recv]
    split
    · split
      · rw [Fast.recvInput_chunkVoteMsgs]
      · exact List.Subset.refl _
    · exact List.Subset.refl _
    · rw [Fast.recvVote_chunkVoteMsgs]
    · rw [Fast.recvVoteOwn_chunkVoteMsgs]
    · exact List.Subset.refl _
    · split <;> exact List.Subset.refl _
    · exact List.Subset.refl _
    · split
      · exact (Fast.recvChunkVote_fields _ _ _ _).2.2.2.2.2.2.2.2.2.2.1
      · split
        · rw [Fast.recvVote_chunkVoteMsgs]
        · split
          · change s.fast.chunkVoteMsgs ⊆ (Fast.recvVote _ _ _).chunkVoteMsgs
            rw [Fast.recvVote_chunkVoteMsgs]
          · split
            · change s.fast.chunkVoteMsgs ⊆ (Fast.recvVote _ _ _).chunkVoteMsgs
              rw [Fast.recvVote_chunkVoteMsgs]
            · split
              · rw [(Fast.recvPreRowChunk_fields _ _ _ _).2.2.2.2.2.2.2.1]
              · exact List.Subset.refl _

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- A vote recorded when handling a message was recorded before, or is the content of the
message (directly, or by resolving a buffered self-proposal vote). -/
theorem handleMsg_voteMsgs {msg : Message} {s : Node} {e : ℕ × Option ConsensusVal}
    (h : e ∈ (s.handleMsg msg).fast.voteMsgs) :
    e ∈ s.fast.voteMsgs ∨ (msg = (e.1, [233]) ∧ e.2 = none) ∨
      (∃ v, msg.1 = e.1 ∧ decodeVoteSome msg.2 = some v ∧ e.2 = some v) ∨
      (∃ b, msg.1 = e.1 ∧ decodeRow participants.length msg.2 = some b ∧ e.2 = none) ∨
      (∃ S nc tail, msg.1 = e.1 ∧ decodeStreamRow participants.length msg.2 = some (S, nc, tail) ∧
        e.2 = none) ∨
      (∃ q v, msg = (e.1, 231 :: q) ∧ ConsensusValSerial.decode q = some v ∧
        e.1 ∈ s.fast.ownVoteMsgs ∧ e.2 = some v) ∨
      (∃ v, msg = (e.1, [235]) ∧ (e.1, v) ∈ s.fast.inMsgs ∧ e.2 = some v) ∨
      (∃ idx pos c v, msg.1 = e.1 ∧ decodeChunkVote msg.2 = some (idx, pos) ∧
        s.fast.grp.chunkOf e.1 idx = some c ∧ c[pos]? = some v ∧ e.2 = some v) ∨
      (∃ idx vals pos c v, msg.1 = e.1 ∧ decodePreRow msg.2 = some (idx, vals) ∧
        (e.1, idx, pos) ∈ s.fast.chunkVoteMsgs ∧
        (s.fast.grp.recvChunk e.1 idx vals).chunkOf e.1 idx = some c ∧ c[pos]? = some v ∧
        e.2 = some v) := by
  obtain ⟨src, p⟩ := msg
  unfold Node.handleMsg at h
  split at h
  · exact .inl h
  · simp only [Fast.recv] at h
    split at h
    · split at h
      · next v hv =>
        rcases Fast.mem_recvInput_voteMsgs h with h | ⟨ho, rfl⟩
        · exact .inl h
        · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, v, rfl, hv, ho, rfl⟩)))))
      · exact .inl h
    · exact .inl h
    · rcases Fast.mem_recvVote h with h | rfl
      · exact .inl h
      · exact .inr (.inl ⟨rfl, rfl⟩)
    · rcases Fast.mem_recvVoteOwn_voteMsgs h with h | ⟨v, hv, rfl⟩
      · exact .inl h
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨v, rfl, hv, rfl⟩))))))
    · exact .inl h
    · split at h <;> exact .inl h
    · exact .inl h
    · split at h
      · next idx pos hd =>
        rcases Fast.mem_recvChunkVote_voteMsgs h with h | ⟨c, v, hc, hp, rfl⟩
        · exact .inl h
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨idx, pos, c, v, rfl, hd, hc, hp, rfl⟩)))))))
      · split at h
        · next v hv =>
          rcases Fast.mem_recvVote h with h | rfl
          · exact .inl h
          · exact .inr (.inr (.inl ⟨v, rfl, hv, rfl⟩))
        · split at h
          · next b hb =>
            rcases Fast.mem_recvVote h with h | rfl
            · exact .inl h
            · exact .inr (.inr (.inr (.inl ⟨b, rfl, hb, rfl⟩)))
          · split at h
            · next S nc tail hs =>
              rcases Fast.mem_recvVote h with h | rfl
              · exact .inl h
              · exact .inr (.inr (.inr (.inr (.inl ⟨S, nc, tail, rfl, hs, rfl⟩))))
            · split at h
              · next idx vals hd =>
                rcases Fast.mem_recvPreRowChunk_voteMsgs h with h | ⟨pos, c, v, hcv, hc, hp, rfl⟩
                · exact .inl h
                · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨idx, vals, pos, c, v, rfl, hd, hcv, hc, hp, rfl⟩)))))))
              · exact .inl h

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
  have h0 : (s.fast.inSent = s.fast.inSent ∧ s.fast.pingSent = s.fast.pingSent) ∧
      s.fast.vote = s.fast.vote ∧ s.fast.voteMsgs ⊆ s.fast.voteMsgs :=
    ⟨⟨rfl, rfl⟩, rfl, List.Subset.refl _⟩
  unfold Node.handleMsg
  split
  · exact h0
  · simp only [Fast.recv]
    split
    · split
      · refine ⟨?_, ?_, Fast.recvInput_voteMsgs_subset _ _ _⟩ <;>
          unfold Fast.recvInput <;> split_ifs <;>
          first | exact ⟨rfl, rfl⟩ | rfl | exact (hV _ _ _).1 | exact (hV _ _ _).2.1
      · exact h0
    · exact h0
    · exact hV _ _ _
    · refine ⟨?_, ?_, Fast.recvVoteOwn_voteMsgs_subset _ _⟩ <;>
        unfold Fast.recvVoteOwn <;> dsimp only <;> split <;>
        (try simp only [(hV _ _ _).1.1, (hV _ _ _).1.2, (hV _ _ _).2.1]) <;>
        split_ifs <;> first | exact ⟨rfl, rfl⟩ | rfl
    · exact h0
    · split <;> exact h0
    · exact h0
    · split
      · next idx pos _ =>
        have hf := Fast.recvChunkVote_fields msg.1 idx pos s.fast
        exact ⟨⟨hf.2.1, hf.2.2.1⟩, hf.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.1⟩
      · split
        · exact hV _ _ _
        · split
          · exact hV _ _ _
          · split
            · exact hV _ _ _
            · split
              · next idx vals _ =>
                have hf := Fast.recvPreRowChunk_fields msg.1 idx vals s.fast
                exact ⟨⟨hf.2.1, hf.2.2.1⟩, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2⟩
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
  have h0 : s.fast.inMsgs ⊆ s.fast.inMsgs ∧ s.fast.pingMsgs ⊆ s.fast.pingMsgs ∧
      ((s.fast.inMsgs.map Prod.fst).Nodup → (s.fast.inMsgs.map Prod.fst).Nodup) :=
    ⟨List.Subset.refl _, List.Subset.refl _, id⟩
  unfold Node.handleMsg
  split
  · exact h0
  · simp only [Fast.recv]
    split
    · split
      · next v _ =>
        refine ⟨?_, ?_, Fast.recvInput_unique _ _ _⟩
        · rw [Fast.recvInput_inMsgs]
          split_ifs
          · exact List.Subset.refl _
          · exact List.subset_append_left _ _
        · unfold Fast.recvInput
          split_ifs
          · exact List.Subset.refl _
          · dsimp only
            exact (hV msg.1 (some v) { s.fast with inMsgs := s.fast.inMsgs ++ [(msg.1, v)] }).2.1
          · exact List.Subset.refl _
      · exact h0
    · exact ⟨List.Subset.refl _, List.subset_cons_self _ _, id⟩
    · exact hV _ _ _
    · refine ⟨by rw [Fast.recvVoteOwn_inMsgs], ?_, by rw [Fast.recvVoteOwn_inMsgs]; exact id⟩
      unfold Fast.recvVoteOwn
      dsimp only
      split
      · next a v _ =>
        have hsub := (hV msg.1 (some v)
          (if inNats msg.1 s.fast.ownVoteMsgs then s.fast
            else { s.fast with ownVoteMsgs := s.fast.ownVoteMsgs ++ [msg.1] })).2.1
        split_ifs at hsub ⊢ <;> exact hsub
      · split_ifs <;> exact List.Subset.refl _
    · exact h0
    · split <;> exact h0
    · exact h0
    · split
      · next idx pos _ =>
        have hf := Fast.recvChunkVote_fields msg.1 idx pos s.fast
        exact ⟨by rw [hf.1], by rw [hf.2.2.2.1], by rw [hf.1]; exact id⟩
      · split
        · exact hV _ _ _
        · split
          · exact hV _ _ _
          · split
            · exact hV _ _ _
            · split
              · next idx vals _ =>
                have hf := Fast.recvPreRowChunk_fields msg.1 idx vals s.fast
                exact ⟨by rw [hf.1], hf.2.2.2.1, by rw [hf.1]; exact id⟩
              · exact h0

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Handling a message keeps recorded self-proposal votes. -/
theorem handleMsg_ownVote_mono (msg : Message) (s : Node) :
    s.fast.ownVoteMsgs ⊆ (s.handleMsg msg).fast.ownVoteMsgs := by
  obtain ⟨src, p⟩ := msg
  unfold Node.handleMsg
  split
  · exact List.Subset.refl _
  · simp only [Fast.recv]
    split
    · split
      · rw [Fast.recvInput_ownVoteMsgs]
      · exact List.Subset.refl _
    · exact List.Subset.refl _
    · rw [Fast.recvVote_ownVoteMsgs]
    · exact (Fast.recvVoteOwn_ownVoteMsgs src s.fast).1
    · exact List.Subset.refl _
    · split <;> exact List.Subset.refl _
    · exact List.Subset.refl _
    · split
      · rw [(Fast.recvChunkVote_fields _ _ _ _).2.2.2.2.2.1]
      · split
        · rw [Fast.recvVote_ownVoteMsgs]
        · split
          · change s.fast.ownVoteMsgs ⊆ (Fast.recvVote _ _ _).ownVoteMsgs
            rw [Fast.recvVote_ownVoteMsgs]
          · split
            · change s.fast.ownVoteMsgs ⊆ (Fast.recvVote _ _ _).ownVoteMsgs
              rw [Fast.recvVote_ownVoteMsgs]
            · split
              · rw [(Fast.recvPreRowChunk_fields _ _ _ _).2.2.2.2.2.2.1]
              · exact List.Subset.refl _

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
theorem _root_.Das.Fast.sendPreRow_fields (nid : ℕ) (prop : Option ConsensusVal)
    (votes : List ConsensusVal) (F : Fast) :
    (F.sendPreRow nid prop votes).1 = { F with
      pingSent := (F.sendPreRow nid prop votes).1.pingSent
      grp := { F.grp with sentChunks := (F.sendPreRow nid prop votes).1.grp.sentChunks } } := by
  rcases F with ⟨inMsgs, inSent, pingSent, pingMsgs, vote, voteMsgs, ownVoteMsgs, chunkVoteMsgs, grp, lock, bootTicks⟩
  cases vote <;> cases prop <;> unfold Fast.sendPreRow <;> dsimp only <;> split_ifs <;> rfl

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.sendPreRow_chunks (nid : ℕ) (prop : Option ConsensusVal)
    (votes : List ConsensusVal) (F : Fast) :
    (F.sendPreRow nid prop votes).1.grp.sentChunks = F.grp.sentChunks ∨
      ∃ c, c ⊆ votes ∧ F.vote = none ∧
        (F.sendPreRow nid prop votes).1.grp.sentChunks = F.grp.sentChunks ++ [c] ∧
        encodePreRow F.grp.sentChunks.length c ∈ (F.sendPreRow nid prop votes).2 := by
  unfold Fast.sendPreRow
  cases hv : F.vote with
  | some _ =>
    simp only [hv]
    split_ifs <;> exact .inl rfl
  | none =>
    cases prop with
    | none =>
      simp only [hv]
      split_ifs <;> exact .inl rfl
    | some v =>
      simp only [hv]
      by_cases h0 : (!F.pingSent && (decide (preRowStep ≤ votes.length) ||
          decide (2 ≤ (F.validInputs votes).length) || F.ready votes)) = true
      · rw [if_pos h0]
        split_ifs with hcond
        · rw [List.isEmpty_iff] at hcond
          refine .inr ⟨nextChunkVals v votes [], List.filter_subset_self _, trivial, ?_, ?_⟩
          · simp [hcond]
          · simp [hcond]
        · exact .inl rfl
      · rw [if_neg h0]
        split_ifs with hcond
        · exact .inr ⟨nextChunkVals v votes F.grp.sentChunks, List.filter_subset_self _, trivial,
            rfl, List.mem_singleton_self _⟩
        · exact .inl rfl

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.sendPreRow_chunks_voted {nid : ℕ} {prop : Option ConsensusVal}
    {votes : List ConsensusVal} {F : Fast} (h : F.vote ≠ none) :
    (F.sendPreRow nid prop votes).1.grp.sentChunks = F.grp.sentChunks := by
  rcases Fast.sendPreRow_chunks nid prop votes F with he | ⟨-, -, hv, -, -⟩
  · exact he
  · exact absurd hv h

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.mem_sendPreRow {nid : ℕ} {prop : Option ConsensusVal}
    {votes : List ConsensusVal} {F : Fast} {p : ByteString}
    (h : p ∈ (F.sendPreRow nid prop votes).2) :
    p = encodePing ∨ ∃ idx c,
      (F.sendPreRow nid prop votes).1.grp.sentChunks[idx]? = some c ∧ p = encodePreRow idx c := by
  unfold Fast.sendPreRow at h ⊢
  cases hv : F.vote <;> cases prop <;> simp only [hv] at h ⊢
  · by_cases h0 : (!F.pingSent && (decide (preRowStep ≤ votes.length) ||
        decide (2 ≤ (F.validInputs votes).length) || F.ready votes)) = true
    · simp only [if_pos h0] at h ⊢
      exact .inl (List.mem_singleton.1 h)
    · simp only [if_neg h0] at h ⊢
      simp at h
  · by_cases h0 : (!F.pingSent && (decide (preRowStep ≤ votes.length) ||
        decide (2 ≤ (F.validInputs votes).length) || F.ready votes)) = true
    · simp only [if_pos h0] at h ⊢
      split_ifs at h ⊢
      · exact .inr ⟨0, _, rfl, List.mem_singleton.1 h⟩
      · exact .inl (List.mem_singleton.1 h)
    · simp only [if_neg h0] at h ⊢
      split_ifs at h ⊢
      · refine .inr ⟨F.grp.sentChunks.length, _, ?_, List.mem_singleton.1 h⟩
        simp
      · simp at h
  · split_ifs at h ⊢
    · exact .inl (List.mem_singleton.1 h)
    · simp at h
  · split_ifs at h ⊢
    · exact .inl (List.mem_singleton.1 h)
    · simp at h

variable [ConsensusValSerial] in
/-- A new ping is sent, as `encodePing` or pre-row chunk 0. -/
theorem _root_.Das.Fast.sendPreRow_new {nid : ℕ} {prop : Option ConsensusVal}
    {votes : List ConsensusVal} {F : Fast}
    (h : (F.sendPreRow nid prop votes).1.pingSent = true) :
    F.pingSent = true ∨ ∃ p ∈ (F.sendPreRow nid prop votes).2, PingPayload p := by
  unfold Fast.sendPreRow at h ⊢
  cases hv : F.vote <;> cases prop <;> simp only [hv] at h ⊢
  · split_ifs at h ⊢
    · exact .inr ⟨_, List.mem_singleton_self _, .inl rfl⟩
    · exact .inl h
  · by_cases h0 : (!F.pingSent && (decide (preRowStep ≤ votes.length) ||
        decide (2 ≤ (F.validInputs votes).length) || F.ready votes)) = true
    · simp only [if_pos h0] at h ⊢
      split_ifs at h ⊢
      · exact .inr ⟨_, List.mem_singleton_self _, .inr ⟨_, rfl⟩⟩
      · exact .inr ⟨_, List.mem_singleton_self _, .inl rfl⟩
    · simp only [if_neg h0] at h ⊢
      split_ifs at h ⊢ <;> exact .inl h
  · split_ifs at h ⊢
    · exact .inr ⟨_, List.mem_singleton_self _, .inl rfl⟩
    · exact .inl h
  · split_ifs at h ⊢
    · exact .inr ⟨_, List.mem_singleton_self _, .inl rfl⟩
    · exact .inl h

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.sendPreRow_mono {nid : ℕ} {prop : Option ConsensusVal}
    {votes : List ConsensusVal} {F : Fast} (h : F.pingSent = true) :
    (F.sendPreRow nid prop votes).1.pingSent = true := by
  unfold Fast.sendPreRow
  cases hv : F.vote <;> cases prop <;> simp only [hv] <;> split_ifs <;> first | rfl | exact h

variable [ConsensusValSerial] in
/-- A node with the valid inputs of a quorum has sent its ping after a send. -/
theorem _root_.Das.Fast.sendPreRow_ready {nid : ℕ} {prop : Option ConsensusVal}
    {votes : List ConsensusVal} {F : Fast} (h : F.ready votes = true) :
    (F.sendPreRow nid prop votes).1.pingSent = true := by
  unfold Fast.sendPreRow
  by_cases hc : (!F.pingSent && (decide (preRowStep ≤ votes.length) ||
      decide (2 ≤ (F.validInputs votes).length) || F.ready votes)) = true
  · rw [if_pos hc]
    cases hv : F.vote <;> cases prop <;> simp only [hv] <;> split_ifs <;> rfl
  · rw [if_neg hc]
    have hp : F.pingSent = true := by
      cases hps : F.pingSent
      · simp [hps, h] at hc
      · rfl
    cases hv : F.vote <;> cases prop <;> simp only [hv] <;> (try split_ifs) <;> exact hp

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.castVote_fields (nid : ℕ) (proposal : Option ConsensusVal)
    (votes : List ConsensusVal) (tro : Bool) (F : Fast) :
    (F.castVote nid proposal votes tro).1 = { F with
      vote := (F.castVote nid proposal votes tro).1.vote
      grp := { F.grp with row := (F.castVote nid proposal votes tro).1.grp.row } } := by
  unfold Fast.castVote
  cases hv : F.vote
  · dsimp only
    cases hm : minVal ((F.validInputs votes).map Prod.snd) <;> simp only [hm] <;> split_ifs <;> rfl
  · rfl

variable [ConsensusValSerial] in
/-- A new row is cast together with a blank vote, by a node with the valid inputs of a quorum of nodes, but
not of all participants. Its values come from `sentChunks` and `votes`. -/
theorem _root_.Das.Fast.castVote_row {nid : ℕ} {proposal : Option ConsensusVal}
    {votes : List ConsensusVal} {tro : Bool} {F : Fast}
    {b : Row} (h : (F.castVote nid proposal votes tro).1.grp.row = some b) :
    F.grp.row = some b ∨ ((F.castVote nid proposal votes tro).1.vote = some none ∧ F.vote = none ∧
      b.1 = (F.validInputs votes).map Prod.fst ∧ (compactReporter b.1 nid = false → b.2 ⊆ F.grp.sentChunks.flatten ++ votes) ∧
      F.ready votes = true ∧ (F.validInputs votes).length ≠ participants.length) := by
  unfold Fast.castVote at h ⊢
  cases h0 : F.vote with
  | some _ =>
    simp only [h0] at h
    exact .inl h
  | none =>
    simp only [h0] at h ⊢
    by_cases h1 : tro = true
    · rw [if_pos h1] at h
      exact .inl h
    · rw [if_neg h1] at h ⊢
      by_cases h2 : (decide ((F.validInputs votes).length = participants.length) ||
          validatedMinimumAdvertised nid (F.validInputs votes) votes) = true
      · rw [if_pos h2] at h
        exact .inl h
      · rw [if_neg h2] at h ⊢
        by_cases h3 : (F.ready votes && ((inNats nid F.pingMsgs && F.rowWindowOpen nid (F.validInputs votes).length) ||
            decide (participants.length ≤ F.inMsgs.length) ||
            F.inMsgs.any fun m => !isValid votes m.2)) = true
        · rw [if_pos h3] at h ⊢
          rw [Bool.and_eq_true] at h3
          cases hm : minVal ((F.validInputs votes).map Prod.snd) with
          | none =>
            simp only [hm] at h
            exact .inl h
          | some v =>
            simp only [hm] at h ⊢
            split_ifs at h ⊢ with hk hnc
            · cases h
              refine .inr ⟨rfl, trivial, rfl, ?_, h3.1, fun he => h2 (by simp [he])⟩
              intro _
              refine List.Subset.trans ?_ (List.subset_append_right _ _)
              unfold rowValues
              rw [if_pos hk]
              exact List.filter_subset_self _
            · cases h
              refine .inr ⟨rfl, trivial, rfl, ?_, h3.1, fun he => h2 (by simp [he])⟩
              intro hc
              dsimp only at hc ⊢
              simp only [streamTail, hc, Bool.false_eq_true, if_false]
              exact List.append_subset.2 ⟨List.subset_append_left _ _,
                List.Subset.trans (List.filter_subset_self _) (List.subset_append_right _ _)⟩
            · cases h
              exact .inr ⟨rfl, trivial, rfl, fun _ => List.nil_subset _, h3.1, fun he => h2 (by simp [he])⟩
        · rw [if_neg h3] at h
          exact .inl h

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.castVote_row_mono {nid : ℕ} {proposal : Option ConsensusVal}
    {votes : List ConsensusVal} {tro : Bool}
    {F : Fast} (hv : ∀ b, F.grp.row = some b → F.vote ≠ none) {b : Row}
    (h : F.grp.row = some b) : (F.castVote nid proposal votes tro).1.grp.row = some b := by
  unfold Fast.castVote
  split
  · exact h
  · next h0 => exact absurd h0 (hv b h)

variable [ConsensusValSerial] in
/-- A new vote is blank, or for a valid vote that is the recorded input of a participant; in the
second case the node does not have the TRO output of round `0`. -/
theorem _root_.Das.Fast.castVote_vote {nid : ℕ} {proposal : Option ConsensusVal}
    {votes : List ConsensusVal} {tro : Bool} {F : Fast}
    {v : ConsensusVal} (h : (F.castVote nid proposal votes tro).1.vote = some (some v)) :
    F.vote = some (some v) ∨ (F.vote = none ∧ tro = false ∧ v ∈ votes ∧
      ∃ j ∈ participants, (j, v) ∈ F.inMsgs) := by
  unfold Fast.castVote at h
  cases h0 : F.vote with
  | some _ =>
    simp only [h0] at h
    exact .inl h
  | none =>
    simp only [h0] at h
    by_cases h1 : tro = true
    · rw [if_pos h1] at h; cases h
    · rw [if_neg h1] at h
      by_cases h2 : (decide ((F.validInputs votes).length = participants.length) ||
          validatedMinimumAdvertised nid (F.validInputs votes) votes) = true
      · rw [if_pos h2] at h
        refine .inr ⟨rfl, by simpa using h1, ?_⟩
        obtain ⟨⟨j, w⟩, he, hw⟩ := List.mem_map.1 (minVal_mem (Option.some.inj h))
        dsimp only at hw
        subst hw
        obtain ⟨h4, h5, h6⟩ := Fast.mem_validInputs he
        exact ⟨h6, j, h4, h5⟩
      · rw [if_neg h2] at h
        cases hm : minVal ((F.validInputs votes).map Prod.snd) <;> simp only [hm] at h <;>
          split_ifs at h <;> first | cases h | (rw [h0] at h; cases h)

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.castVote_mono {nid : ℕ} {proposal : Option ConsensusVal}
    {votes : List ConsensusVal} {tro : Bool} {F : Fast}
    {o : Option ConsensusVal} (h : F.vote = some o) :
    (F.castVote nid proposal votes tro).1.vote = some o := by
  unfold Fast.castVote
  rw [h]
  exact h

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.findInChunk_spec {e : ByteString} {k : ℕ} {c : List ConsensusVal} {pos : ℕ}
    (h : findInChunk e k c = some pos) :
    k ≤ pos ∧ pos < 8 ∧ ∃ w, c[pos - k]? = some w ∧ ConsensusValSerial.encode w = e := by
  induction c generalizing k with
  | nil => simp [findInChunk] at h
  | cons w rest ih =>
    unfold findInChunk at h
    split_ifs at h with hlt heq
    · cases h
      rw [bytesEqual_eq, decide_eq_true_eq] at heq
      exact ⟨le_rfl, hlt, w, by simp, heq⟩
    · obtain ⟨hle, hlt', u, hu, he⟩ := ih h
      have hsub : pos - k = (pos - (k + 1)) + 1 := by omega
      exact ⟨by omega, hlt', u, by rw [hsub]; exact hu, he⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.findChunkValAux_spec {e : ByteString} {k : ℕ}
    {chunks : List (List ConsensusVal)} {idx pos : ℕ}
    (h : findChunkValAux e k chunks = some (idx, pos)) :
    k ≤ idx ∧ idx < 4 ∧ pos < 8 ∧
      ∃ c w, chunks[idx - k]? = some c ∧ c[pos]? = some w ∧ ConsensusValSerial.encode w = e := by
  induction chunks generalizing k with
  | nil => simp [findChunkValAux] at h
  | cons c rest ih =>
    unfold findChunkValAux at h
    split_ifs at h with hlt
    · cases hf : findInChunk e 0 c with
      | some p =>
        rw [hf] at h
        cases h
        obtain ⟨-, hplt, w, hw, he⟩ := findInChunk_spec hf
        exact ⟨le_rfl, hlt, hplt, c, w, by simp, by simpa using hw, he⟩
      | none =>
        rw [hf] at h
        obtain ⟨hle, hilt, hplt, c', w, hc', hw, he⟩ := ih h
        have hsub : idx - k = (idx - (k + 1)) + 1 := by omega
        exact ⟨by omega, hilt, hplt, c', w, by rw [hsub]; exact hc', hw, he⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.findChunkVal_spec {v : ConsensusVal} {chunks : List (List ConsensusVal)}
    {idx pos : ℕ} (h : findChunkVal v chunks = some (idx, pos)) :
    idx < 4 ∧ pos < 8 ∧ ∃ c, chunks[idx]? = some c ∧ c[pos]? = some v := by
  obtain ⟨-, hi, hp, c, w, hc, hw, he⟩ := findChunkValAux_spec h
  rw [encode_inj_iff] at he
  subst w
  exact ⟨hi, hp, c, by simpa using hc, hw⟩

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.mem_castVote {nid : ℕ} {proposal : Option ConsensusVal}
    {votes : List ConsensusVal} {tro : Bool} {F : Fast}
    {p : ByteString} (h : p ∈ (F.castVote nid proposal votes tro).2) :
    (∃ o, (F.castVote nid proposal votes tro).1.vote = some o ∧
      (p = encodeVote o ∨
        (∃ v, o = some v ∧ proposal = some v ∧ p = encodeVoteOwn) ∨
        (∃ v idx pos c, o = some v ∧ idx < 4 ∧ pos < 8 ∧
          F.grp.sentChunks[idx]? = some c ∧ c[pos]? = some v ∧ p = encodeChunkVote idx pos))) ∨
      (∃ b, (F.castVote nid proposal votes tro).1.grp.row = some b ∧
        (F.castVote nid proposal votes tro).1.vote = some none ∧ p = encodeCast b) ∨
      ∃ S tail, (F.castVote nid proposal votes tro).1.grp.row = some (S, F.grp.sentChunks.flatten ++ tail) ∧
        (F.castVote nid proposal votes tro).1.vote = some none ∧
        p = encodeStreamRow S F.grp.sentChunks.length tail := by
  unfold Fast.castVote at h ⊢
  cases h0 : F.vote with
  | some _ => simp [h0] at h
  | none =>
    simp only [h0] at h ⊢
    by_cases h1 : tro = true
    · simp only [if_pos h1] at h ⊢
      exact .inl ⟨none, rfl, .inl (List.mem_singleton.1 h)⟩
    · simp only [if_neg h1] at h ⊢
      by_cases h2 : (decide ((F.validInputs votes).length = participants.length) ||
          validatedMinimumAdvertised nid (F.validInputs votes) votes) = true
      · simp only [if_pos h2] at h ⊢
        cases hm : minVal ((F.validInputs votes).map Prod.snd) with
        | none =>
          simp only [hm] at h ⊢
          exact .inl ⟨none, rfl, .inl (List.mem_singleton.1 h)⟩
        | some v =>
          simp only [hm] at h ⊢
          cases proposal with
          | none =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            cases hfc : findChunkVal v F.grp.sentChunks with
            | none =>
              rw [hfc] at h
              exact .inl ⟨some v, rfl, .inl (List.mem_singleton.1 h)⟩
            | some ip =>
              rw [hfc] at h
              obtain ⟨hi, hp, c, hc, hcv⟩ := findChunkVal_spec hfc
              exact .inl ⟨some v, rfl, .inr (.inr ⟨v, ip.1, ip.2, c, rfl, hi, hp, hc, hcv,
                List.mem_singleton.1 h⟩)⟩
          | some pv =>
            split_ifs at h with hown
            · rw [Bool.and_eq_true, bytesEqual_eq, decide_eq_true_eq, encode_inj_iff] at hown
              exact .inl ⟨some v, rfl, .inr (.inl ⟨v, rfl, congrArg some hown.2.symm,
                List.mem_singleton.1 h⟩)⟩
            · cases hfc : findChunkVal v F.grp.sentChunks with
              | none =>
                rw [hfc] at h
                exact .inl ⟨some v, rfl, .inl (List.mem_singleton.1 h)⟩
              | some ip =>
                rw [hfc] at h
                obtain ⟨hi, hp, c, hc, hcv⟩ := findChunkVal_spec hfc
                exact .inl ⟨some v, rfl, .inr (.inr ⟨v, ip.1, ip.2, c, rfl, hi, hp, hc, hcv,
                  List.mem_singleton.1 h⟩)⟩
      · simp only [if_neg h2] at h ⊢
        cases hm : minVal ((F.validInputs votes).map Prod.snd) <;> simp only [hm] at h ⊢
        · split_ifs at h ⊢
          · exact .inl ⟨none, rfl, .inl (List.mem_singleton.1 h)⟩
          · simp at h
        · split_ifs at h ⊢
          · exact .inr (.inl ⟨_, rfl, rfl, List.mem_singleton.1 h⟩)
          · exact .inr (.inr ⟨_, _, rfl, rfl, List.mem_singleton.1 h⟩)
          · exact .inr (.inl ⟨_, rfl, rfl, List.mem_singleton.1 h⟩)
          · simp at h

variable [ConsensusValSerial] in
/-- A new row is sent, either directly or as a streamed row referencing `sentChunks`. -/
theorem _root_.Das.Fast.castVote_new {nid : ℕ} {proposal : Option ConsensusVal}
    {votes : List ConsensusVal} {tro : Bool} {F : Fast}
    {b : Row} (h : (F.castVote nid proposal votes tro).1.grp.row = some b) :
    F.grp.row = some b ∨ encodeCast b ∈ (F.castVote nid proposal votes tro).2 ∨
      ∃ tail, b.2 = F.grp.sentChunks.flatten ++ tail ∧
        encodeStreamRow b.1 F.grp.sentChunks.length tail ∈ (F.castVote nid proposal votes tro).2 := by
  unfold Fast.castVote at h ⊢
  cases h0 : F.vote with
  | some _ =>
    simp only [h0] at h
    exact .inl h
  | none =>
    simp only [h0] at h ⊢
    by_cases h1 : tro = true
    · simp only [if_pos h1] at h ⊢; exact .inl h
    · simp only [if_neg h1] at h ⊢
      by_cases h2 : (decide ((F.validInputs votes).length = participants.length) ||
          validatedMinimumAdvertised nid (F.validInputs votes) votes) = true
      · simp only [if_pos h2] at h ⊢; exact .inl h
      · simp only [if_neg h2] at h ⊢
        cases hm : minVal ((F.validInputs votes).map Prod.snd) <;> simp only [hm] at h ⊢
        · split_ifs at h ⊢ <;> exact .inl h
        · split_ifs at h ⊢
          · cases h; exact .inr (.inl (List.mem_singleton_self _))
          · cases h; exact .inr (.inr ⟨_, rfl, List.mem_singleton_self _⟩)
          · cases h; exact .inr (.inl (List.mem_singleton_self _))
          · exact .inl h

variable [ConsensusValSerial] in
/-- A new vote is sent, as a vote, a self-vote (when `inSent`), or with a row. -/
theorem _root_.Das.Fast.castVote_vote_new {nid : ℕ} {proposal : Option ConsensusVal}
    {votes : List ConsensusVal} {tro : Bool}
    {F : Fast} {o : Option ConsensusVal} (h : (F.castVote nid proposal votes tro).1.vote = some o) :
    F.vote = some o ∨ encodeVote o ∈ (F.castVote nid proposal votes tro).2 ∨
      (∃ v, o = some v ∧ F.inSent = true ∧ proposal = some v ∧
        encodeVoteOwn ∈ (F.castVote nid proposal votes tro).2) ∨
      (∃ v idx pos c, o = some v ∧ idx < 4 ∧ pos < 8 ∧
        F.grp.sentChunks[idx]? = some c ∧ c[pos]? = some v ∧
        encodeChunkVote idx pos ∈ (F.castVote nid proposal votes tro).2) ∨
      (o = none ∧ ∃ b, (F.castVote nid proposal votes tro).1.grp.row = some b ∧
        (encodeCast b ∈ (F.castVote nid proposal votes tro).2 ∨
          ∃ tail, b.2 = F.grp.sentChunks.flatten ++ tail ∧
            encodeStreamRow b.1 F.grp.sentChunks.length tail ∈ (F.castVote nid proposal votes tro).2)) := by
  unfold Fast.castVote at h ⊢
  cases h0 : F.vote with
  | some _ =>
    simp only [h0] at h
    exact .inl h
  | none =>
    simp only [h0] at h ⊢
    by_cases h1 : tro = true
    · simp only [if_pos h1] at h ⊢
      cases h; exact .inr (.inl (List.mem_singleton_self _))
    · simp only [if_neg h1] at h ⊢
      by_cases h2 : (decide ((F.validInputs votes).length = participants.length) ||
          validatedMinimumAdvertised nid (F.validInputs votes) votes) = true
      · simp only [if_pos h2] at h ⊢
        cases h
        cases hm : minVal ((F.validInputs votes).map Prod.snd) with
        | none =>
          simp only [hm]
          exact .inr (.inl (List.mem_singleton_self _))
        | some v =>
          simp only [hm]
          cases proposal with
          | none =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases hfc : findChunkVal v F.grp.sentChunks with
            | none =>
              dsimp only
              exact .inr (.inl (List.mem_singleton_self _))
            | some ip =>
              dsimp only
              obtain ⟨hi, hp, c, hc, hcv⟩ := findChunkVal_spec hfc
              exact .inr (.inr (.inr (.inl ⟨v, ip.1, ip.2, c, rfl, hi, hp, hc, hcv,
                List.mem_singleton_self _⟩)))
          | some pv =>
            split_ifs with hown
            · rw [Bool.and_eq_true, bytesEqual_eq, decide_eq_true_eq, encode_inj_iff] at hown
              exact .inr (.inr (.inl ⟨v, rfl, hown.1, congrArg some hown.2.symm, List.mem_singleton_self _⟩))
            · cases hfc : findChunkVal v F.grp.sentChunks with
              | none =>
                dsimp only
                exact .inr (.inl (List.mem_singleton_self _))
              | some ip =>
                dsimp only
                obtain ⟨hi, hp, c, hc, hcv⟩ := findChunkVal_spec hfc
                exact .inr (.inr (.inr (.inl ⟨v, ip.1, ip.2, c, rfl, hi, hp, hc, hcv,
                  List.mem_singleton_self _⟩)))
      · simp only [if_neg h2] at h ⊢
        cases hm : minVal ((F.validInputs votes).map Prod.snd) <;> simp only [hm] at h ⊢
        · split_ifs at h ⊢
          · cases h; exact .inr (.inl (List.mem_singleton_self _))
          · simp [h0] at h
        · split_ifs at h ⊢
          · cases h; exact .inr (.inr (.inr (.inr ⟨rfl, _, rfl, .inl (List.mem_singleton_self _)⟩)))
          · cases h; exact .inr (.inr (.inr (.inr ⟨rfl, _, rfl, .inr ⟨_, rfl, List.mem_singleton_self _⟩⟩)))
          · cases h; exact .inr (.inr (.inr (.inr ⟨rfl, _, rfl, .inl (List.mem_singleton_self _)⟩)))
          · simp [h0] at h

variable [ConsensusValSerial] in
/-- A ready node with its ping back may bind its row once its second page is absent or acknowledged locally. -/
theorem _root_.Das.Fast.castVote_ready {nid : ℕ} {proposal : Option ConsensusVal}
    {votes : List ConsensusVal} {tro : Bool} {F : Fast}
    (hr : F.ready votes = true) (hp : nid ∈ F.pingMsgs)
    (page : (F.grp.sentChunks[1]? = none ∨ ∃ c, ((nid, 1), c) ∈ F.grp.chunkMsgs)) :
    (F.castVote nid proposal votes tro).1.vote ≠ none := by
  have hg : F.rowWindowOpen nid (F.validInputs votes).length = true := by
    rcases page with h | ⟨c, hc⟩
    · simp [Fast.rowWindowOpen, h]
    · have h := (inPairs_iff (nid, 1) (F.grp.chunkMsgs.map Prod.fst)).2 (List.mem_map.2 ⟨((nid, 1), c), hc, rfl⟩)
      simp [Fast.rowWindowOpen, h]
  unfold Fast.castVote
  cases h0 : F.vote with
  | some _ => simp [h0]
  | none =>
    simp only [h0]
    by_cases h1 : tro = true
    · simp [if_pos h1]
    · simp only [if_neg h1]
      by_cases h2 : (decide ((F.validInputs votes).length = participants.length) ||
          validatedMinimumAdvertised nid (F.validInputs votes) votes) = true
      · simp only [if_pos h2]; simp
      · simp only [if_neg h2]
        cases hm : minVal ((F.validInputs votes).map Prod.snd) <;> simp only [hm]
        · split_ifs with h3
          · simp
          · simp [hr, (inNats_iff _ _).2 hp, hg] at h3
        · split_ifs with h3
          · simp
          · simp
          · simp
          · simp [hr, (inNats_iff _ _).2 hp, hg] at h3

omit [ConsensusCommittee] in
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
  · simp only [Fast.recv]
    split
    · split
      · unfold Fast.recvInput
        split_ifs <;> first | exact .inl rfl | exact .inl (hV _ _ _)
      · exact .inl rfl
    · exact .inl rfl
    · exact .inl (hV _ _ _)
    · unfold Fast.recvVoteOwn
      dsimp only
      split
      · rw [hV]; split_ifs <;> exact .inl rfl
      · split_ifs <;> exact .inl rfl
    · exact .inl rfl
    · split
      · next v hv =>
        right
        simp [Lock.recv, hv]
      · exact .inl rfl
    · exact .inl rfl
    · split
      · exact .inl (Fast.recvChunkVote_fields _ _ _ _).2.2.2.2.2.2.2.1
      · split
        · exact .inl (hV _ _ _)
        · split
          · exact .inl (hV _ _ _)
          · split
            · exact .inl (hV _ _ _)
            · split
              · exact .inl (Fast.recvPreRowChunk_fields _ _ _ _).2.2.2.2.2.2.2.2.2.1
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
  · exact h0

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.Lock.recv_candMsgs {n src : ℕ} {p : ByteString} {L : Lock} {e : ℕ × ConsensusVal}
    (h : e ∈ (L.recv n src p).candMsgs) :
    e ∈ L.candMsgs ∨
      (∃ q, src = e.1 ∧ p = 236 :: q ∧ ConsensusValSerial.decode q = some e.2) ∨
      ∃ q, src = e.1 ∧ p = 243 :: q ∧ ConsensusValSerial.decode q = some e.2 := by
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
  · split at h
    · next v hv =>
      rcases hC _ h with h | rfl
      · exact .inl h
      · exact .inr (.inl ⟨_, rfl, rfl, hv⟩)
    · exact .inl h
  · rw [hM] at h
    exact .inl h
  · split at h
    · rw [hM] at h
      exact .inl h
    · exact .inl h
  · split at h
    · next v hv =>
      rcases hC _ h with h | rfl
      · exact .inl h
      · exact .inr (.inr ⟨_, rfl, rfl, hv⟩)
    · exact .inl h
  · exact .inl h

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.Lock.recv_markMsgs {n src : ℕ} {p : ByteString} {L : Lock}
    {e : ℕ × Option ConsensusVal} (h : e ∈ (L.recv n src p).markMsgs) :
    e ∈ L.markMsgs ∨ (src = e.1 ∧ p = [237] ∧ e.2 = none) ∨
      ∃ q v, src = e.1 ∧ p = 238 :: q ∧ ConsensusValSerial.decode q = some v ∧ e.2 = some v := by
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
  · split at h
    · rw [hC] at h
      exact .inl h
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
    · rw [hC] at h
      exact .inl h
    · exact .inl h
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
      have hcv : decodeChunkVote (236 :: ConsensusValSerial.encode v) = none := by
        unfold decodeChunkVote
        cases ConsensusValSerial.encode v <;> simp
      simp [encodeCand, Fast.recv, hcv, decodeVoteSome, decodeRow, decodeStreamRow, decodePreRow, Lock.recv, ConsensusValSerial.decode_encode]
    rw [h2]
    exact hC v _
  · have h1 : decodeActivated (encodeMark o) = none := by
      cases o <;> rfl
    have h2 : (s.handleMsg (src, encodeMark o)).fast.lock = s.fast.lock.recvMark src o := by
      simp only [Node.handleMsg, h1]
      cases o with
      | none => simp [encodeMark, Fast.recv, decodeChunkVote, decodeVoteSome, decodeRow, decodeStreamRow, decodePreRow, Lock.recv]
      | some v =>
        have hcv : decodeChunkVote (238 :: ConsensusValSerial.encode v) = none := by
          unfold decodeChunkVote
          cases ConsensusValSerial.encode v <;> simp
        simp [encodeMark, Fast.recv, hcv, decodeVoteSome, decodeRow, decodeStreamRow, decodePreRow, Lock.recv, ConsensusValSerial.decode_encode]
    rw [h2]
    exact hM o _

/-! #### The group decision -/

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
theorem _root_.Das.findListIdx_spec {S : List ℕ} :
    ∀ {i : ℕ} {l : List (List ℕ)} {k : ℕ},
      findListIdx S i l = some k → i ≤ k ∧ k < i + l.length ∧ l[k - i]? = some S
  | _, [], _, h => by simp [findListIdx] at h
  | i, q :: rest, k, h => by
    unfold findListIdx at h
    split_ifs at h with hq
    · cases h
      exact ⟨Nat.le_refl _, by simp, by simp [beq_iff_eq.1 hq]⟩
    · obtain ⟨h1, h2, h3⟩ := findListIdx_spec h
      have hsub : k - i = (k - (i + 1)) + 1 := by omega
      exact ⟨by omega, by simp; omega, by rw [hsub]; simpa using h3⟩

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.quorum5Index_spec {S : List ℕ} {k : ℕ} (h : quorum5Index S = some k) :
    k < 21 ∧ quorum5List[k]? = some S := by
  obtain ⟨-, h2, h3⟩ := findListIdx_spec h
  exact ⟨by simpa [quorum5List] using h2, by simpa using h3⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.encodeRow_head (b : Row) :
    ∃ h r, encodeRow b = h :: r ∧
      ((156 ≤ h.toNat ∧ h.toNat < 177) ∨ (239 ≤ h.toNat ∧ h.toNat ≤ 241)) := by
  unfold encodeRow
  by_cases he : b.2.isEmpty = true
  · rw [if_pos he]
    cases hq : quorum5Index b.1 with
    | none =>
      dsimp only
      by_cases hm : (nodesOfMask (maskOfNodes b.1) == b.1) = true
      · rw [if_pos hm]; exact ⟨241, _, rfl, .inr (by decide)⟩
      · rw [if_neg hm]; exact ⟨240, _, rfl, .inr (by decide)⟩
    | some k =>
      dsimp only
      obtain ⟨hk, -⟩ := quorum5Index_spec hq
      have hto : (UInt8.ofNat (156 + k)).toNat = 156 + k := by
        change (156 + k) % 256 = 156 + k; omega
      exact ⟨UInt8.ofNat (156 + k), [], rfl, .inl ⟨by omega, by omega⟩⟩
  · rw [if_neg he]
    by_cases hm : (nodesOfMask (maskOfNodes b.1) == b.1) = true
    · rw [if_pos hm]; exact ⟨239, _, rfl, .inr (by decide)⟩
    · rw [if_neg hm]; exact ⟨240, _, rfl, .inr (by decide)⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.encodeRow_ne_cons (b : Row) {h : UInt8} {r : ByteString}
    (hh : (177 ≤ h.toNat ∧ h.toNat < 239) ∨ 242 ≤ h.toNat) : encodeRow b ≠ h :: r := by
  intro he
  obtain ⟨h', r', hhead, hb⟩ := encodeRow_head b
  rw [hhead] at he
  cases he
  omega

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.encodeRow_ne_nil (b : Row) : encodeRow b ≠ [] := by
  obtain ⟨h', r', hhead, -⟩ := encodeRow_head b
  rw [hhead]; simp

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeActivated_encodeRow (b : Row) :
    decodeActivated (encodeRow b) = none := by
  obtain ⟨h, r, he, hb⟩ := encodeRow_head b
  rw [he]; unfold decodeActivated
  split
  · exfalso; rcases hb with ⟨_, h2⟩ | ⟨h1, _⟩ <;> simp_all
  · rfl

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

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeRow_compact (n : ℕ) {b : UInt8} (h1 : 156 ≤ b.toNat) (h2 : b.toNat < 177) :
    decodeRow n [b] =
      (quorum5List[b.toNat - 156]?).bind fun S => if S.length ≤ n then some (S, []) else none := by
  unfold decodeRow
  split
  · next p h => cases h; simp at h2
  · next p h => cases h; simp at h2
  · next p h => cases h; simp at h2
  · next b' p _ _ _ h => cases h; simp [h1, h2]
  · next h => cases h

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeRow_encodeRow {n : ℕ} {b : Row} (h : b.1.length ≤ n) :
    decodeRow n (encodeRow b) = some b := by
  unfold encodeRow
  by_cases he : b.2.isEmpty = true
  · rw [if_pos he]
    cases b with
    | mk S L =>
      cases L with
      | nil =>
        cases hq : quorum5Index S with
        | some k =>
          dsimp only
          obtain ⟨hk, hget⟩ := quorum5Index_spec hq
          have hto : (UInt8.ofNat (156 + k)).toNat = 156 + k := by
            change (156 + k) % 256 = 156 + k; omega
          rw [decodeRow_compact n (by omega) (by omega), hto, Nat.add_sub_cancel_left, hget]
          simp [h]
        | none =>
          dsimp only
          by_cases hm' : (nodesOfMask (maskOfNodes S) == S) = true
          · rw [if_pos hm']
            have hS : nodesOfMask (maskOfNodes S) = S := beq_iff_eq.mp hm'
            have hnat := Serialize.decodeNat_encodeNat (maskOfNodes S) []
            rw [List.append_nil] at hnat
            simp [decodeRow, hnat, hS, h]
          · rw [if_neg hm']
            have h1 : ([] : List ConsensusVal).length ≤
                (Serialize.encodeNat S.length ++ (encodeNats S ++ encodeRowValues [])).length := by simp
            simp only [decodeRow, Serialize.decodeNat_encodeNat, Option.bind_some, if_pos h,
              decodeNats_encodeNats, rowValues_decode_encode [] h1, Option.map_some]
      | cons _ _ => simp at he
  · rw [if_neg he]
    by_cases hm : (nodesOfMask (maskOfNodes b.1) == b.1) = true
    · rw [if_pos hm]
      have hS : nodesOfMask (maskOfNodes b.1) = b.1 := beq_iff_eq.mp hm
      have h1 : b.2.length ≤ (Serialize.encodeNat (maskOfNodes b.1) ++ encodeRowValues b.2).length := by
        have := rowValues_length_le b.2
        simp only [List.length_append]
        omega
      simp only [decodeRow, Serialize.decodeNat_encodeNat, Option.bind_some, hS, if_pos h,
        rowValues_decode_encode b.2 h1, Option.map_some]
    · rw [if_neg hm]
      have h1 : b.2.length ≤ (Serialize.encodeNat b.1.length ++ (encodeNats b.1 ++ encodeRowValues b.2)).length := by
        have := rowValues_length_le b.2
        simp only [List.length_append]
        omega
      simp only [decodeRow, Serialize.decodeNat_encodeNat, Option.bind_some, if_pos h,
        decodeNats_encodeNats, rowValues_decode_encode b.2 h1, Option.map_some]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeRow_length {n : ℕ} {p : ByteString} {b : Row} (h : decodeRow n p = some b) :
    b.1.length ≤ n := by
  unfold decodeRow at h
  split at h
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
  · split_ifs at h with hrange
    obtain ⟨S, -, h⟩ := Option.bind_eq_some_iff.1 h
    split_ifs at h with hle
    cases h
    exact hle
  · cases h

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodePreRow_encodePreRow (idx : ℕ) (vals : List ConsensusVal) :
    decodePreRow (encodePreRow idx vals) = some (idx, vals) := by
  unfold encodePreRow
  split_ifs with he
  · cases vals with
    | nil =>
      have hnat := Serialize.decodeNat_encodeNat idx []
      rw [List.append_nil] at hnat
      simp [decodePreRow, hnat]
    | cons _ _ => simp at he
  · have h1 : vals.length ≤ (Serialize.encodeNat idx ++ encodeRowValues vals).length := by
      have := rowValues_length_le vals
      simp only [List.length_append]
      omega
    simp only [decodePreRow, Serialize.decodeNat_encodeNat, Option.bind_some,
      rowValues_decode_encode vals h1, Option.map_some]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.encodeVoteSome_head (v : ConsensusVal) :
    ∃ b r, encodeVoteSome v = b :: r ∧ (b.toNat < 156 ∨ b = 234) := by
  unfold encodeVoteSome
  cases h : ConsensusValSerial.encode v with
  | nil => exact ⟨234, [], rfl, .inr rfl⟩
  | cons b r =>
    dsimp only
    split_ifs with hlt
    · exact ⟨b, r, rfl, .inl hlt⟩
    · exact ⟨234, b :: r, rfl, .inr rfl⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeVoteSome_encodeVoteSome (v : ConsensusVal) :
    decodeVoteSome (encodeVoteSome v) = some v := by
  unfold encodeVoteSome
  cases h : ConsensusValSerial.encode v with
  | nil =>
    simp only [decodeVoteSome, ite_true]
    rw [← h, ConsensusValSerial.decode_encode]
  | cons b r =>
    dsimp only
    split_ifs with hlt
    · have hne : b ≠ 234 := fun he => by subst he; simp at hlt
      simp only [decodeVoteSome, hne, hlt, ite_false, ite_true]
      rw [← h, ConsensusValSerial.decode_encode]
    · simp only [decodeVoteSome, ite_true]
      rw [← h, ConsensusValSerial.decode_encode]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeVoteSome_of_ge {b : UInt8} {r : ByteString}
    (h1 : 156 ≤ b.toNat) (h2 : b ≠ 234) : decodeVoteSome (b :: r) = none := by
  have hlt : ¬ b.toNat < 156 := by omega
  simp [decodeVoteSome, h2, hlt]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.encodeVoteSome_ne_cons (v : ConsensusVal) {b : UInt8} {r : ByteString}
    (h1 : 156 ≤ b.toNat) (h2 : b ≠ 234) : encodeVoteSome v ≠ b :: r := by
  intro he
  obtain ⟨b', r', hhead, hb⟩ := encodeVoteSome_head v
  rw [hhead] at he
  cases he
  rcases hb with hlt | rfl
  · omega
  · exact h2 rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.encodeVoteSome_ne_nil (v : ConsensusVal) : encodeVoteSome v ≠ [] := by
  obtain ⟨b', r', hhead, -⟩ := encodeVoteSome_head v
  rw [hhead]; simp

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.encodeChunkVote_head {idx pos : ℕ} (hi : idx < 4) (hp : pos < 8) :
    ∃ b, encodeChunkVote idx pos = [b] ∧ 198 ≤ b.toNat ∧ b.toNat < 230 := by
  have hto : (UInt8.ofNat (198 + idx * 8 + pos)).toNat = 198 + idx * 8 + pos := by
    change (198 + idx * 8 + pos) % 256 = 198 + idx * 8 + pos
    omega
  exact ⟨UInt8.ofNat (198 + idx * 8 + pos), rfl, by omega, by omega⟩

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.decodeChunkVote_encodeChunkVote {idx pos : ℕ} (hi : idx < 4) (hp : pos < 8) :
    decodeChunkVote (encodeChunkVote idx pos) = some (idx, pos) := by
  unfold encodeChunkVote decodeChunkVote
  have hto : (UInt8.ofNat (198 + idx * 8 + pos)).toNat = 198 + idx * 8 + pos := by
    change (198 + idx * 8 + pos) % 256 = 198 + idx * 8 + pos
    omega
  simp only [hto, Bool.and_eq_true, decide_eq_true_eq]
  have h1 : 198 ≤ 198 + idx * 8 + pos := by omega
  have h2 : 198 + idx * 8 + pos < 230 := by omega
  rw [if_pos ⟨h1, h2⟩]
  congr 1
  ext <;> omega

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.encodeChunkVote_ne_cons {idx pos : ℕ} (hi : idx < 4) (hp : pos < 8)
    {b : UInt8} {r : ByteString} (hb : 230 ≤ b.toNat) : encodeChunkVote idx pos ≠ b :: r := by
  intro he
  obtain ⟨b', hhead, -, hlt⟩ := encodeChunkVote_head hi hp
  rw [hhead] at he
  cases he
  omega

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.decodeChunkVote_of_ge {b : UInt8} {r : ByteString} (h : 230 ≤ b.toNat) :
    decodeChunkVote (b :: r) = none := by
  cases r with
  | nil =>
    unfold decodeChunkVote
    have : ¬ (198 ≤ b.toNat ∧ b.toNat < 230) := by omega
    simp [this]
  | cons _ _ => rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeChunkVote_encodeVoteSome (v : ConsensusVal) :
    decodeChunkVote (encodeVoteSome v) = none := by
  obtain ⟨b, r, he, hb⟩ := encodeVoteSome_head v
  rw [he]
  cases r with
  | nil =>
    unfold decodeChunkVote
    rcases hb with hlt | rfl
    · have : ¬ (198 ≤ b.toNat ∧ b.toNat < 230) := by omega
      simp [this]
    · decide
  | cons _ _ => rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeChunkVote_encodeRow (b : Row) :
    decodeChunkVote (encodeRow b) = none := by
  obtain ⟨h, r, he, hb⟩ := encodeRow_head b
  rw [he]
  cases r with
  | nil =>
    unfold decodeChunkVote
    have : ¬ (198 ≤ h.toNat ∧ h.toNat < 230) := by omega
    simp [this]
  | cons _ _ => rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeChunkVote_encodePreRow (idx : ℕ) (vals : List ConsensusVal) :
    decodeChunkVote (encodePreRow idx vals) = none := by
  unfold encodePreRow; split_ifs <;> exact decodeChunkVote_of_ge (by decide)

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.decodeActivated_encodeChunkVote {idx pos : ℕ} (hi : idx < 4) (hp : pos < 8) :
    decodeActivated (encodeChunkVote idx pos) = none := by
  obtain ⟨b, he, -, hlt⟩ := encodeChunkVote_head hi hp
  rw [he]; unfold decodeActivated
  split
  · simp_all
  · rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeVoteSome_encodeChunkVote {idx pos : ℕ} (hi : idx < 4) (hp : pos < 8) :
    decodeVoteSome (encodeChunkVote idx pos) = none := by
  obtain ⟨b, he, hge, hlt⟩ := encodeChunkVote_head hi hp
  rw [he]
  exact decodeVoteSome_of_ge (by omega) (fun h => by subst h; simp at hlt)

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeRow_encodeChunkVote (n : ℕ) {idx pos : ℕ} (hi : idx < 4) (hp : pos < 8) :
    decodeRow n (encodeChunkVote idx pos) = none := by
  obtain ⟨b, he, hge, hlt⟩ := encodeChunkVote_head hi hp
  rw [he]; unfold decodeRow
  split
  · simp_all
  · simp_all
  · simp_all
  · next b' p' _ _ _ h =>
    cases h
    have : ¬ (156 ≤ b.toNat ∧ b.toNat < 177) := by omega
    simp [this]
  · rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeStreamRow_encodeChunkVote (n : ℕ) {idx pos : ℕ} (hi : idx < 4) (hp : pos < 8) :
    decodeStreamRow n (encodeChunkVote idx pos) = none := by
  obtain ⟨b, he, hge, hlt⟩ := encodeChunkVote_head hi hp
  rw [he]; unfold decodeStreamRow
  split
  · simp_all
  · simp_all
  · simp_all
  · simp_all
  · simp_all
  · simp_all
  · simp_all
  · next b' p' _ _ _ _ _ _ _ h =>
    cases h
    have : ¬ (177 ≤ b.toNat ∧ b.toNat < 198) := by omega
    simp [this]
  · rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodePreRow_encodeChunkVote {idx pos : ℕ} (hi : idx < 4) (hp : pos < 8) :
    decodePreRow (encodeChunkVote idx pos) = none := by
  obtain ⟨b, he, -, hlt⟩ := encodeChunkVote_head hi hp
  rw [he]; unfold decodePreRow
  split <;> first | rfl | simp_all

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.encodeStreamRowGeneral_head (S : List ℕ) (nc : ℕ) (tail : List ConsensusVal) :
    ∃ b r, encodeStreamRowGeneral S nc tail = b :: r ∧
      ((177 ≤ b.toNat ∧ b.toNat < 198) ∨ (247 ≤ b.toNat ∧ b.toNat ≤ 253)) := by
  unfold encodeStreamRowGeneral
  by_cases h4 : (tail.isEmpty && decide (nc = 4)) = true
  · rw [if_pos h4]
    cases hq : quorum5Index S with
    | some k =>
      dsimp only
      obtain ⟨hk, -⟩ := quorum5Index_spec hq
      have hto : (UInt8.ofNat (177 + k)).toNat = 177 + k := by
        change (177 + k) % 256 = 177 + k; omega
      exact ⟨UInt8.ofNat (177 + k), [], rfl, .inl ⟨by omega, by omega⟩⟩
    | none =>
      dsimp only
      by_cases hm' : (nodesOfMask (maskOfNodes S) == S) = true
      · rw [if_pos hm']; exact ⟨250, _, rfl, .inr (by decide)⟩
      · rw [if_neg hm']; exact ⟨253, _, rfl, .inr (by decide)⟩
  · rw [if_neg h4]
    by_cases hm : (nodesOfMask (maskOfNodes S) == S) = true
    · rw [if_pos hm]
      by_cases hfast : (tail.isEmpty && decide (1 ≤ nc) && decide (nc ≤ 5)) = true
      · rw [if_pos hfast]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hfast
        have hcases : nc = 1 ∨ nc = 2 ∨ nc = 3 ∨ nc = 4 ∨ nc = 5 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl
        · exact ⟨247, _, rfl, .inr (by decide)⟩
        · exact ⟨248, _, rfl, .inr (by decide)⟩
        · exact ⟨249, _, rfl, .inr (by decide)⟩
        · exact ⟨250, _, rfl, .inr (by decide)⟩
        · exact ⟨251, _, rfl, .inr (by decide)⟩
      · rw [if_neg hfast]; exact ⟨252, _, rfl, .inr (by decide)⟩
    · rw [if_neg hm]; exact ⟨253, _, rfl, .inr (by decide)⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.encodeStreamRow_head (S : List ℕ) (nc : ℕ) (tail : List ConsensusVal) :
    ∃ b r, encodeStreamRow S nc tail = b :: r ∧
      ((177 ≤ b.toNat ∧ b.toNat < 198) ∨ (247 ≤ b.toNat ∧ b.toNat ≤ 253)) := by
  unfold encodeStreamRow
  split
  · cases hi : quorum5Index S with
    | none => exact encodeStreamRowGeneral_head S nc tail
    | some k =>
      obtain ⟨hk,_⟩ := quorum5Index_spec hi
      have hto : (UInt8.ofNat (177 + k)).toNat = 177 + k := by
        change (177 + k) % 256 = 177 + k
        omega
      exact ⟨_,_,rfl,.inl ⟨by omega,by omega⟩⟩
  · exact encodeStreamRowGeneral_head S nc tail

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeChunkVote_encodeStreamRow (S : List ℕ) (nc : ℕ) (tail : List ConsensusVal) :
    decodeChunkVote (encodeStreamRow S nc tail) = none := by
  obtain ⟨b, r, he, hb⟩ := encodeStreamRow_head S nc tail
  rw [he]
  cases r with
  | nil =>
    unfold decodeChunkVote
    have : ¬ (198 ≤ b.toNat ∧ b.toNat < 230) := by omega
    simp [this]
  | cons _ _ => rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.encodeStreamRow_ne_cons (S : List ℕ) (nc : ℕ) (tail : List ConsensusVal)
    {b : UInt8} {r : ByteString} (hb : 198 ≤ b.toNat ∧ b.toNat < 247) :
    encodeStreamRow S nc tail ≠ b :: r := by
  intro he
  obtain ⟨b', r', hhead, hge⟩ := encodeStreamRow_head S nc tail
  rw [hhead] at he
  cases he
  omega

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.encodeStreamRow_ne_nil (S : List ℕ) (nc : ℕ) (tail : List ConsensusVal) :
    encodeStreamRow S nc tail ≠ [] := by
  obtain ⟨b', r', hhead, -⟩ := encodeStreamRow_head S nc tail
  rw [hhead]; simp

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeStreamRow_compact_tail (n : ℕ) (p : ByteString) {b : UInt8}
    (h1 : 177 ≤ b.toNat) (h2 : b.toNat < 198) :
    decodeStreamRow n (b :: p) =
      (quorum5List[b.toNat - 177]?).bind fun S => if S.length ≤ n then (shortStreamValues p).map (fun l => (S, 4, l)) else none := by
  unfold decodeStreamRow
  split
  · next p h => cases h; simp at h2
  · next p h => cases h; simp at h2
  · next p h => cases h; simp at h2
  · next p h => cases h; simp at h2
  · next p h => cases h; simp at h2
  · next p h => cases h; simp at h2
  · next p h => cases h; simp at h2
  · next b' p _ _ _ _ _ _ _ h => cases h; simp [h1, h2]
  · next h => cases h

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeStreamRow_compact (n : ℕ) {b : UInt8}
    (h1 : 177 ≤ b.toNat) (h2 : b.toNat < 198) :
    decodeStreamRow n [b] =
      (quorum5List[b.toNat - 177]?).bind fun S => if S.length ≤ n then some (S, 4, []) else none := by
  simpa [shortStreamValues,decodeFixedVals] using decodeStreamRow_compact_tail n [] h1 h2

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeStreamRow_encodeStreamRowGeneral {n : ℕ} {S : List ℕ} {nc : ℕ}
    {tail : List ConsensusVal} (h : S.length ≤ n) :
    decodeStreamRow n (encodeStreamRowGeneral S nc tail) = some (S, nc, tail) := by
  unfold encodeStreamRowGeneral
  by_cases h4 : (tail.isEmpty && decide (nc = 4)) = true
  · rw [if_pos h4]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
    obtain ⟨ht, rfl⟩ := h4
    cases tail with
    | nil =>
      cases hq : quorum5Index S with
      | some k =>
        dsimp only
        obtain ⟨hk, hget⟩ := quorum5Index_spec hq
        have hto : (UInt8.ofNat (177 + k)).toNat = 177 + k := by
          change (177 + k) % 256 = 177 + k; omega
        rw [decodeStreamRow_compact n (by omega) (by omega), hto, Nat.add_sub_cancel_left, hget]
        simp [h]
      | none =>
        dsimp only
        by_cases hm' : (nodesOfMask (maskOfNodes S) == S) = true
        · rw [if_pos hm']
          have hS : nodesOfMask (maskOfNodes S) = S := beq_iff_eq.mp hm'
          have hnat := Serialize.decodeNat_encodeNat (maskOfNodes S) []
          rw [List.append_nil] at hnat
          simp [decodeStreamRow, hnat, hS, h]
        · rw [if_neg hm']
          have h1 : ([] : List ConsensusVal).length ≤
              (Serialize.encodeNat S.length ++ (encodeNats S ++ (Serialize.encodeNat 4 ++ encodeRowValues []))).length := by simp
          simp only [decodeStreamRow, Serialize.decodeNat_encodeNat, Option.bind_some, if_pos h,
            decodeNats_encodeNats, rowValues_decode_encode [] h1, Option.map_some]
    | cons _ _ => simp at ht
  · rw [if_neg h4]
    by_cases hm : (nodesOfMask (maskOfNodes S) == S) = true
    · rw [if_pos hm]
      have hS : nodesOfMask (maskOfNodes S) = S := beq_iff_eq.mp hm
      by_cases hfast : (tail.isEmpty && decide (1 ≤ nc) && decide (nc ≤ 5)) = true
      · rw [if_pos hfast]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hfast
        obtain ⟨⟨ht, h1⟩, h5⟩ := hfast
        cases tail with
        | nil =>
          have hnat := Serialize.decodeNat_encodeNat (maskOfNodes S) []
          rw [List.append_nil] at hnat
          have hcases : nc = 1 ∨ nc = 2 ∨ nc = 3 ∨ nc = 4 ∨ nc = 5 := by omega
          rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
            simp [decodeStreamRow, hnat, hS, h]
        | cons _ _ => simp at ht
      · rw [if_neg hfast]
        have h1 : tail.length ≤
            (Serialize.encodeNat (maskOfNodes S) ++ (Serialize.encodeNat nc ++ encodeRowValues tail)).length := by
          have := rowValues_length_le tail
          simp only [List.length_append]
          omega
        simp only [decodeStreamRow, Serialize.decodeNat_encodeNat, Option.bind_some, hS, if_pos h,
          rowValues_decode_encode tail h1, Option.map_some]
    · rw [if_neg hm]
      have h1 : tail.length ≤
          (Serialize.encodeNat S.length ++ (encodeNats S ++ (Serialize.encodeNat nc ++ encodeRowValues tail))).length := by
        have := rowValues_length_le tail
        simp only [List.length_append]
        omega
      simp only [decodeStreamRow, Serialize.decodeNat_encodeNat, Option.bind_some, if_pos h,
        decodeNats_encodeNats, rowValues_decode_encode tail h1, Option.map_some]

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeStreamRow_encodeStreamRow {n : ℕ} {S : List ℕ} {nc : ℕ}
    {tail : List ConsensusVal} (h : S.length ≤ n) :
    decodeStreamRow n (encodeStreamRow S nc tail) = some (S, nc, tail) := by
  unfold encodeStreamRow
  split
  · rename_i hc
    cases hi : quorum5Index S with
    | none => exact decodeStreamRow_encodeStreamRowGeneral h
    | some k =>
      rw [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hnc,ht⟩ := hc
      subst nc
      have widths : ∀ v ∈ tail, (ConsensusValSerial.encode v).length = 4 :=
        fun v hv => beq_iff_eq.1 (List.all_eq_true.1 ht v hv)
      obtain ⟨hk,hget⟩ := quorum5Index_spec hi
      have hto : (UInt8.ofNat (177 + k)).toNat = 177 + k := by
        change (177 + k) % 256 = 177 + k
        omega
      rw [decodeStreamRow_compact_tail n _ (by omega) (by omega), hto, Nat.add_sub_cancel_left, hget]
      simp only [Option.bind_some,if_pos h,shortStreamValues,row_flat_length widths]
      have hl : 4 * tail.length / 4 = tail.length := by omega
      have hm : 4 * tail.length % 4 = 0 := by omega
      simp [hl,hm,fixed_row_values widths]
  · exact decodeStreamRow_encodeStreamRowGeneral h

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeStreamRow_length {n : ℕ} {p : ByteString} {S : List ℕ} {nc : ℕ}
    {tail : List ConsensusVal} (h : decodeStreamRow n p = some (S, nc, tail)) :
    S.length ≤ n := by
  unfold decodeStreamRow at h
  split at h
  · obtain ⟨m, -, h⟩ := Option.bind_eq_some_iff.1 h
    split_ifs at h with hm
    cases h
    rw [Bool.and_eq_true, decide_eq_true_eq] at hm
    exact hm.2
  · obtain ⟨m, -, h⟩ := Option.bind_eq_some_iff.1 h
    split_ifs at h with hm
    cases h
    rw [Bool.and_eq_true, decide_eq_true_eq] at hm
    exact hm.2
  · obtain ⟨m, -, h⟩ := Option.bind_eq_some_iff.1 h
    split_ifs at h with hm
    cases h
    rw [Bool.and_eq_true, decide_eq_true_eq] at hm
    exact hm.2
  · obtain ⟨m, -, h⟩ := Option.bind_eq_some_iff.1 h
    split_ifs at h with hm
    cases h
    rw [Bool.and_eq_true, decide_eq_true_eq] at hm
    exact hm.2
  · obtain ⟨m, -, h⟩ := Option.bind_eq_some_iff.1 h
    split_ifs at h with hm
    cases h
    rw [Bool.and_eq_true, decide_eq_true_eq] at hm
    exact hm.2
  · obtain ⟨m, -, h⟩ := Option.bind_eq_some_iff.1 h
    split_ifs at h with hm
    obtain ⟨n', -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨v, -, hv⟩ := Option.map_eq_some_iff.1 h
    cases hv
    exact hm
  · obtain ⟨m, -, h⟩ := Option.bind_eq_some_iff.1 h
    split_ifs at h with hm
    obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨n', -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨v, -, hv⟩ := Option.map_eq_some_iff.1 h
    cases hv
    exact (decodeNats_length hl).le.trans hm
  · split_ifs at h with hrange
    obtain ⟨S', -, h⟩ := Option.bind_eq_some_iff.1 h
    split_ifs at h with hle
    obtain ⟨_,_,he⟩ := Option.map_eq_some_iff.1 h
    cases he
    exact hle
  · cases h

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeActivated_encodePreRow (idx : ℕ) (vals : List ConsensusVal) :
    decodeActivated (encodePreRow idx vals) = none := by
  unfold encodePreRow; split_ifs <;> rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeActivated_encodeStreamRow (S : List ℕ) (nc : ℕ) (tail : List ConsensusVal) :
    decodeActivated (encodeStreamRow S nc tail) = none := by
  obtain ⟨b, r, he, hb⟩ := encodeStreamRow_head S nc tail
  rw [he]; unfold decodeActivated
  split
  · exfalso; rcases hb with ⟨_, h2⟩ | ⟨h1, _⟩ <;> simp_all
  · rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeActivated_encodeVoteSome (v : ConsensusVal) :
    decodeActivated (encodeVoteSome v) = none := by
  obtain ⟨b, r, he, hb⟩ := encodeVoteSome_head v
  rw [he]; unfold decodeActivated
  split
  · rcases hb with hlt | h234 <;> simp_all
  · rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeVoteSome_encodeRow (b : Row) :
    decodeVoteSome (encodeRow b) = none := by
  obtain ⟨h, r, he, hb⟩ := encodeRow_head b
  rw [he]
  exact decodeVoteSome_of_ge (by omega) (fun e => by subst e; rcases hb with ⟨_, h2⟩ | ⟨h1, _⟩ <;> simp at *)

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeVoteSome_encodePreRow (idx : ℕ) (vals : List ConsensusVal) :
    decodeVoteSome (encodePreRow idx vals) = none := by
  unfold encodePreRow; split_ifs <;> rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeVoteSome_encodeStreamRow (S : List ℕ) (nc : ℕ) (tail : List ConsensusVal) :
    decodeVoteSome (encodeStreamRow S nc tail) = none := by
  obtain ⟨b, r, he, hb⟩ := encodeStreamRow_head S nc tail
  rw [he]
  exact decodeVoteSome_of_ge (by omega) (fun e => by subst e; rcases hb with ⟨_, h2⟩ | ⟨h1, _⟩ <;> simp at *)

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeRow_encodeVoteSome (n : ℕ) (v : ConsensusVal) :
    decodeRow n (encodeVoteSome v) = none := by
  obtain ⟨b, r, he, hb⟩ := encodeVoteSome_head v
  rw [he]; unfold decodeRow
  split
  · rcases hb with hlt | h234 <;> simp_all
  · rcases hb with hlt | h234 <;> simp_all
  · rcases hb with hlt | h234 <;> simp_all
  · next b' p' _ _ _ h =>
    cases h
    have : ¬ (156 ≤ b.toNat ∧ b.toNat < 177) := by
      rcases hb with hlt | rfl
      · omega
      · decide
    simp [this]
  · rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeRow_encodePreRow (n idx : ℕ) (vals : List ConsensusVal) :
    decodeRow n (encodePreRow idx vals) = none := by
  unfold encodePreRow
  split_ifs <;> rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeRow_encodeStreamRow (n : ℕ) (S : List ℕ) (nc : ℕ) (tail : List ConsensusVal) :
    decodeRow n (encodeStreamRow S nc tail) = none := by
  obtain ⟨b, r, he, hb⟩ := encodeStreamRow_head S nc tail
  rw [he]; unfold decodeRow
  split
  · exfalso; rcases hb with ⟨_, h2⟩ | ⟨h1, _⟩ <;> simp_all
  · exfalso; rcases hb with ⟨_, h2⟩ | ⟨h1, _⟩ <;> simp_all
  · exfalso; rcases hb with ⟨_, h2⟩ | ⟨h1, _⟩ <;> simp_all
  · next b' p' _ _ _ h =>
    cases h
    have : ¬ (156 ≤ b.toNat ∧ b.toNat < 177) := by omega
    simp [this]
  · rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeStreamRow_encodeVoteSome (n : ℕ) (v : ConsensusVal) :
    decodeStreamRow n (encodeVoteSome v) = none := by
  obtain ⟨b, r, he, hb⟩ := encodeVoteSome_head v
  rw [he]; unfold decodeStreamRow
  split
  · rcases hb with hlt | h234 <;> simp_all
  · rcases hb with hlt | h234 <;> simp_all
  · rcases hb with hlt | h234 <;> simp_all
  · rcases hb with hlt | h234 <;> simp_all
  · rcases hb with hlt | h234 <;> simp_all
  · rcases hb with hlt | h234 <;> simp_all
  · rcases hb with hlt | h234 <;> simp_all
  · next b' p' _ _ _ _ _ _ _ h =>
    cases h
    have : ¬ (177 ≤ b.toNat ∧ b.toNat < 198) := by
      rcases hb with hlt | rfl
      · omega
      · decide
    simp [this]
  · rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeStreamRow_encodePreRow (n idx : ℕ) (vals : List ConsensusVal) :
    decodeStreamRow n (encodePreRow idx vals) = none := by
  unfold encodePreRow
  split_ifs <;> rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodeStreamRow_encodeRow (n : ℕ) (b : Row) :
    decodeStreamRow n (encodeRow b) = none := by
  obtain ⟨h, r, he, hb⟩ := encodeRow_head b
  rw [he]; unfold decodeStreamRow
  split
  · exfalso; rcases hb with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp_all
  · exfalso; rcases hb with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp_all
  · exfalso; rcases hb with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp_all
  · exfalso; rcases hb with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp_all
  · exfalso; rcases hb with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp_all
  · exfalso; rcases hb with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp_all
  · exfalso; rcases hb with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp_all
  · next b' p' _ _ _ _ _ _ _ heq =>
    cases heq
    have : ¬ (177 ≤ h.toNat ∧ h.toNat < 198) := by omega
    simp [this]
  · rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodePreRow_encodeVoteSome (v : ConsensusVal) :
    decodePreRow (encodeVoteSome v) = none := by
  obtain ⟨b, r, he, hb⟩ := encodeVoteSome_head v
  rw [he]; unfold decodePreRow
  split <;> first | rfl | (rcases hb with hlt | h234 <;> simp_all)

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodePreRow_encodeRow (b : Row) :
    decodePreRow (encodeRow b) = none := by
  obtain ⟨h, r, he, hb⟩ := encodeRow_head b
  rw [he]; unfold decodePreRow
  split
  · exfalso; rcases hb with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp_all
  · exfalso; rcases hb with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp_all
  · rfl

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.decodePreRow_encodeStreamRow (S : List ℕ) (nc : ℕ) (tail : List ConsensusVal) :
    decodePreRow (encodeStreamRow S nc tail) = none := by
  obtain ⟨b, r, he, hb⟩ := encodeStreamRow_head S nc tail
  rw [he]; unfold decodePreRow
  split
  · exfalso; rcases hb with ⟨_, h2⟩ | ⟨h1, _⟩ <;> simp_all
  · exfalso; rcases hb with ⟨_, h2⟩ | ⟨h1, _⟩ <;> simp_all
  · rfl

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Handling a ping payload (`encodePing` or pre-row chunk 0) records its sender. -/
theorem handleMsg_ping (src : ℕ) (s : Node) {p : ByteString} (hp : PingPayload p) :
    src ∈ (s.handleMsg (src, p)).fast.pingMsgs := by
  rcases hp with rfl | ⟨vals, rfl⟩
  · have h1 : decodeActivated encodePing = none := by simp [encodePing, decodeActivated]
    simp only [Node.handleMsg, h1]
    simp [encodePing, Fast.recv]
  · have h1 : decodeActivated (encodePreRow 0 vals) = none := decodeActivated_encodePreRow 0 vals
    have hcv : decodeChunkVote (encodePreRow 0 vals) = none := decodeChunkVote_encodePreRow 0 vals
    have h2 : decodeRow participants.length (encodePreRow 0 vals) = none :=
      decodeRow_encodePreRow _ 0 vals
    have h3 : decodeStreamRow participants.length (encodePreRow 0 vals) = none :=
      decodeStreamRow_encodePreRow _ 0 vals
    have h4 : decodePreRow (encodePreRow 0 vals) = some (0, vals) :=
      decodePreRow_encodePreRow 0 vals
    have h5 : (s.handleMsg (src, encodePreRow 0 vals)).fast =
        s.fast.recvPreRowChunk src 0 vals := by
      simp only [Node.handleMsg, h1]
      unfold encodePreRow at hcv h2 h3 h4 ⊢
      split_ifs at hcv h2 h3 h4 ⊢ <;> simp [Fast.recv, decodeVoteSome, hcv, h2, h3, h4]
    rw [h5]
    exact (Fast.recvPreRowChunk_fields src 0 vals s.fast).2.2.2.2.1 rfl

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
theorem _root_.Das.Group.mem_states {G : Group} {p : Option ConsensusVal → Bool} {n : ℕ} :
    n ∈ G.states p ↔ n ∈ participants ∧ ∃ o, (n, o) ∈ G.stateMsgs ∧ p o = true := by
  simp only [Group.states, List.mem_filter, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨⟨a, o⟩, h1, rfl, h2⟩
    exact ⟨o, h1, h2⟩
  · rintro ⟨o, h1, h2⟩
    exact ⟨_, h1, rfl, h2⟩

/-- The node knows that `v` is decided by the group stage: full commits for `v` from a weak quorum,
and full commits for `v` or compact commit acks from a quorum. -/
def _root_.Das.Group.Decided [ConsensusValSerial] (G : Group) (v : ConsensusVal) : Prop :=
  (G.state = some (some v) ∨ IsWeakQuorum (G.states (isVoteFor v))) ∧
    IsQuorum (participants.filter fun j => inNats j (G.states (isVoteFor v)) || inNats j G.ackMsgs)

/-- The node knows that `v` is never decided: a quorum of nodes has another state than the commit
to `v`. -/
def _root_.Das.Group.Dead [ConsensusValSerial] (G : Group) (v : ConsensusVal) : Prop :=
  IsQuorum (G.states fun o => !isVoteFor v o)

omit [ConsensusCommittee] in
theorem _root_.Das.Group.states_mono {G G' : Group} (h : G.stateMsgs ⊆ G'.stateMsgs)
    (p : Option ConsensusVal → Bool) : G.states p ⊆ G'.states p := fun _ hn =>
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
theorem _root_.Das.Group.decided_spec {G : Group} {v : ConsensusVal} (h : G.decided = some v) :
    G.Decided v := by
  have h1 := List.find?_some h
  rw [Bool.and_eq_true, Bool.or_eq_true, isWeakQuorumB_eq, isQuorumB_eq,
    decide_eq_true_iff, decide_eq_true_iff] at h1
  refine ⟨h1.1.imp (fun hv => ?_) id, h1.2⟩
  cases hs : G.state with
  | none => simp [hs, Option.join, isVoteFor] at hv
  | some o =>
    cases o with
    | none => simp [hs, Option.join, isVoteFor] at hv
    | some w =>
      simp only [hs, Option.join] at hv
      rw [Option.some.inj (isVoteFor_iff.1 hv)]

variable [ConsensusValSerial] in
/-- A committed value that is not open is never decided. -/
theorem _root_.Das.Group.dead_of_not_open {G : Group} {v : ConsensusVal}
    (hq : isQuorumB (G.states fun _ => true) = true) (h : v ∉ G.open) :
    G.Dead v := by
  rw [isQuorumB_eq, decide_eq_true_iff] at hq
  by_cases hw : v ∈ G.stateMsgs.filterMap Prod.snd
  · by_contra hc
    unfold Group.Dead at hc
    refine h (List.mem_filter.2 ⟨hw, ?_⟩)
    rw [isQuorumB_eq, decide_eq_false hc]
    rfl
  · refine is_quorum_superset hq fun n hn => ?_
    obtain ⟨h1, o, h2, -⟩ := Group.mem_states.1 hn
    refine Group.mem_states.2 ⟨h1, o, h2, ?_⟩
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro hv
    rw [isVoteFor_iff] at hv
    exact hw (List.mem_filterMap.2 ⟨_, h2, hv⟩)

omit [ConsensusInputConfig] in
theorem _root_.Das.mem_rowKeep_mem {S : List ℕ} {j : ℕ} (h : j ∈ rowKeep S) :
    j ∈ participants ∧ j ∈ S := by
  have h1 := List.mem_filter.1 h
  exact ⟨h1.1, (inNats_iff _ _).1 h1.2⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.Fast.mem_rowSenders {F : Fast} {S : List ℕ} {j : ℕ} :
    j ∈ F.rowSenders S ↔ j ∈ S ∧ ∃ L, (j, (S, L)) ∈ F.grp.rowMsgs := by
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
    (j, L) ∈ F.lists S ↔ (j, (S, L)) ∈ F.grp.rowMsgs ∧ j ∈ rowKeep S := by
  unfold Fast.lists
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨a, T, K⟩, h, he⟩
    obtain ⟨h1, h2⟩ := List.mem_filter.1 h
    rw [Bool.and_eq_true, inNats_iff, decide_eq_true_eq] at h2
    cases he
    obtain ⟨h2, rfl⟩ := h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨_, List.mem_filter.2 ⟨h1, ?_⟩, rfl⟩
    rw [Bool.and_eq_true, inNats_iff, decide_eq_true_eq]
    exact ⟨h2, rfl⟩

variable [ConsensusValSerial] in
/-- Each member of `S` has voted for `v` or cast a row for `S`, each full report contains `v`, and each ordered pair chooses `v` from a full report. -/
theorem _root_.Das.Fast.certifies_spec {F : Fast} {S : List ℕ} {v : ConsensusVal}
    (h : F.certifies S v = true) :
    (∀ j ∈ S, (j, some v) ∈ F.voteMsgs ∨ ∃ L, (j, (S, L)) ∈ F.grp.rowMsgs) ∧
    ∀ j ∈ rowKeep S, ∀ L, (j, (S, L)) ∈ F.grp.rowMsgs → (compactReporter S j = false → v ∈ L) ∧
      ∀ k ∈ rowKeep S, j ≠ k → ∀ K, (k, (S, K)) ∈ F.grp.rowMsgs → pairChoice S j L k K = some v := by
  unfold Fast.certifies at h
  dsimp only at h
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  refine ⟨fun j hj => ?_, fun j hj L hL => ?_⟩
  · have h1 := h.1 j hj
    rw [Bool.or_eq_true, inNats_iff, inNats_iff] at h1
    rcases h1 with h1 | h1
    · obtain ⟨-, o, h2, h3⟩ := Fast.mem_voters.1 h1
      rw [isVoteFor_iff.1 h3] at h2
      exact .inl h2
    · exact .inr (Fast.mem_rowSenders.1 h1).2
  · have h1 := h.2 (j, L) (Fast.mem_lists.2 ⟨hL, hj⟩)
    rw [Bool.and_eq_true, List.all_eq_true] at h1
    refine ⟨(fun hc => mem_of_isValid (by simpa [rowMatches,hc] using h1.1)), fun k hk hne K hK => ?_⟩
    have h2 := h1.2 (k, K) (Fast.mem_lists.2 ⟨hK, hk⟩)
    rw [Bool.or_eq_true, decide_eq_true_eq] at h2
    exact isVoteFor_iff.1 (h2.resolve_left hne)

variable [ConsensusValSerial] in
/-- A commit value is either voted for by a quorum or certified by the reports of a quorum. -/
theorem _root_.Das.Fast.ordinaryCommit_spec {F : Fast} {v : ConsensusVal} (h : F.ordinaryCommit = some v) :
    IsQuorum (F.voters (isVoteFor v)) ∨ ∃ S, IsQuorum S ∧ F.certifies S v = true := by
  unfold Fast.ordinaryCommit at h
  cases hf : (F.voteMsgs.filterMap Prod.snd).find? (fun w => isQuorumB (F.voters (isVoteFor w))) with
  | some w =>
    rw [hf] at h
    cases h
    have hw := List.find?_some hf
    rw [isQuorumB_eq, decide_eq_true_iff] at hw
    exact .inl hw
  | none =>
    rw [hf] at h
    obtain ⟨S, -, hS⟩ := List.exists_of_findSome?_eq_some h
    split_ifs at hS with hc
    rw [isQuorumB_eq, decide_eq_true_iff] at hc
    exact .inr ⟨S, hc, (Option.filter_eq_some_iff.1 hS).2⟩

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.commit_spec {F : Fast} {v : ConsensusVal} (h : F.commit = some v) :
    IsQuorum (F.voters (isVoteFor v)) ∨
      (∃ S, IsQuorum S ∧ F.certifies S v = true) ∨ ∃ S, IsQuorum S ∧ F.hybridCertifies S v = true := by
  unfold Fast.commit at h
  cases ho : F.ordinaryCommit with
  | some w =>
    rw [ho] at h
    cases h
    exact (F.ordinaryCommit_spec ho).imp id Or.inl
  | none =>
    rw [ho] at h
    obtain ⟨S, _, hS⟩ := List.exists_of_findSome?_eq_some h
    split_ifs at hS with hq
    rw [isQuorumB_eq, decide_eq_true_iff] at hq
    have hp := List.find?_some hS
    exact .inr (.inr ⟨S, hq, hp⟩)

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.hybrid_spec {F : Fast} {S : List ℕ} {v : ConsensusVal}
    (h : F.hybridCertifies S v = true) :
    IsQuorum (F.mixedVoters S v) ∧ superQuorumSize ≤ (F.mixedVoters S v).length ∧
      ∀ j L, (j,L) ∈ F.matchingRows S v → ∀ k K, (k,K) ∈ F.matchingRows S v → j ≠ k →
        pairChoice S j L k K = some v := by
  unfold Fast.hybridCertifies at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, isQuorumB_eq] at h
  refine ⟨h.1.1,h.1.2,fun j L hj k K hk hne => ?_⟩
  have hp := List.all_eq_true.1 (List.all_eq_true.1 h.2 (j,L) hj) (k,K) hk
  rw [Bool.or_eq_true, decide_eq_true_eq] at hp
  exact isVoteFor_iff.1 (hp.resolve_left hne)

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
theorem _root_.Das.Fast.fix_commit {nid : ℕ} {tro : Bool} {F : Fast} {v : ConsensusVal}
    (h : (F.fix nid tro).1.grp.state = some (some v)) :
    F.grp.state = some (some v) ∨ F.commit = some v := by
  unfold Fast.fix at h
  split at h
  · split_ifs at h <;> exact .inl (by simpa [*] using h)
  · exact .inl h
  · split at h
    · next c hc =>
      split_ifs at h <;> (cases h; exact .inr hc)
    · split_ifs at h
      · cases h
      · exact .inl h

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.fix_mono {nid : ℕ} {tro : Bool} {F : Fast} {o : Option ConsensusVal}
    (h : F.grp.state = some o) : (F.fix nid tro).1.grp.state = some o := by
  unfold Fast.fix
  cases o with
  | none => rw [h]; exact h
  | some v =>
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
    · next v _ =>
      split_ifs with hc
      · simp [h] at hc
      · rfl
    · split_ifs <;> simp [h]

variable [ConsensusValSerial] in
theorem _root_.Das.Fast.fix_tro {nid : ℕ} {F : Fast} :
    (F.fix nid true).1.grp.state ≠ none ∧
      ((F.grp.state = some none → F.grp.stateSent = true) → (F.fix nid true).1.grp.stateSent = true) := by
  unfold Fast.fix
  split
  · next v h0 =>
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
      (∃ v, (F.fix nid tro).1.grp.state = some (some v) ∧ p = encodeAck) := by
  unfold Fast.fix at h ⊢
  split at h
  · next v hv =>
    split_ifs at h ⊢
    · exact .inl ⟨some v, by simpa using hv, rfl, List.mem_singleton.1 h⟩
    · simp at h
  · simp at h
  · split at h
    · next v _ =>
      split_ifs at h ⊢
      · exact .inr ⟨v, rfl, List.mem_singleton.1 h⟩
      · exact .inl ⟨some v, rfl, rfl, List.mem_singleton.1 h⟩
    · split_ifs at h ⊢
      · exact .inl ⟨none, rfl, rfl, List.mem_singleton.1 h⟩
      · simp at h

variable [ConsensusValSerial] in
/-- A newly broadcast full state is sent. -/
theorem _root_.Das.Fast.fix_new {nid : ℕ} {tro : Bool} {F : Fast} {o : Option ConsensusVal}
    (h : (F.fix nid tro).1.grp.state = some o) (hs : (F.fix nid tro).1.grp.stateSent = true) :
    (F.grp.state = some o ∧ F.grp.stateSent = true) ∨ encodeState o ∈ (F.fix nid tro).2 := by
  unfold Fast.fix at h hs ⊢
  cases hg : F.grp.state with
  | some x =>
    cases x with
    | some v =>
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
    cases hc : F.commit with
    | some v =>
      simp only [hc] at h hs ⊢
      split_ifs at h hs ⊢ with hcond
      cases h
      exact .inr (List.mem_singleton_self _)
    | none =>
      simp only [hc] at h hs ⊢
      split_ifs at h hs ⊢ with htro
      · cases h
        exact .inr (List.mem_singleton_self _)
      · simp [hg] at h

omit [ConsensusParticipant] [ConsensusCommittee] in
/-- A group state is assembled if every recorded streamed row whose chunks have all arrived has
materialized into `rowMsgs`. -/
def _root_.Das.Group.Assembled (G : Group) : Prop :=
  ∀ src S nc tail, (src, S, nc, tail) ∈ G.streamRows →
    (∀ idx < nc, ∃ c, ((src, idx), c) ∈ G.chunkMsgs) → ∃ r, (src, r) ∈ G.rowMsgs

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Group.chunkOf_mem {src idx : ℕ} {G : Group} {c : List ConsensusVal}
    (h : G.chunkOf src idx = some c) : ((src, idx), c) ∈ G.chunkMsgs := by
  unfold Group.chunkOf at h
  obtain ⟨⟨⟨s, i⟩, v⟩, hm, rfl⟩ := Option.map_eq_some_iff.1 h
  have hp := List.find?_some hm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  exact List.mem_of_find?_eq_some hm

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Group.chunkOf_exists {src idx : ℕ} {G : Group}
    (h : ∃ c, ((src, idx), c) ∈ G.chunkMsgs) : ∃ c, G.chunkOf src idx = some c := by
  obtain ⟨c, hc⟩ := h
  have hne : (G.chunkMsgs.find? fun m => decide (m.1.1 = src) && decide (m.1.2 = idx)) ≠ none := by
    intro h0
    have := List.find?_eq_none.1 h0 _ hc
    simp at this
  obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 hne
  exact ⟨m.2, by simp [Group.chunkOf, hm]⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Group.gatherChunks_exists {src : ℕ} {G : Group} {k : ℕ}
    (h : ∀ idx < k, ∃ c, ((src, idx), c) ∈ G.chunkMsgs) :
    ∃ pref, G.gatherChunks src k = some pref := by
  induction k with
  | zero => exact ⟨[], rfl⟩
  | succ k ih =>
    obtain ⟨acc, hacc⟩ := ih fun idx hlt => h idx (Nat.lt_succ_of_lt hlt)
    obtain ⟨c, hc⟩ := Group.chunkOf_exists (h k (Nat.lt_succ_self k))
    exact ⟨acc ++ c, by simp [Group.gatherChunks, hacc, hc]⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Group.gatherChunks_eq_flatten {src : ℕ} {G : Group}
    {cs : List (List ConsensusVal)} {k : ℕ} {pref : List ConsensusVal}
    (hk : k ≤ cs.length)
    (hc : ∀ idx < k, ∀ c, G.chunkOf src idx = some c → cs[idx]? = some c)
    (hg : G.gatherChunks src k = some pref) : pref = (cs.take k).flatten := by
  induction k generalizing pref with
  | zero =>
    cases hg
    simp
  | succ k ih =>
    unfold Group.gatherChunks at hg
    obtain ⟨acc, hacc, hbind⟩ := Option.bind_eq_some_iff.1 hg
    obtain ⟨c, hc0, rfl⟩ := Option.map_eq_some_iff.1 hbind
    have hacc_eq := ih (Nat.le_of_succ_le hk)
      (fun idx hlt => hc idx (Nat.lt_succ_of_lt hlt)) hacc
    have hget : cs[k]? = some c := hc k (Nat.lt_succ_self k) c hc0
    have htake : cs.take (k + 1) = cs.take k ++ [c] := by
      rw [List.take_succ, hget]
      simp
    rw [hacc_eq, htake, List.flatten_append, List.flatten_singleton]

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Group.recv_fields (src : ℕ) (G : Group) :
    (∀ b, (G.recvRow src b).row = G.row ∧ (G.recvRow src b).state = G.state ∧
      (G.recvRow src b).stateSent = G.stateSent ∧ (G.recvRow src b).sentChunks = G.sentChunks ∧
      (G.recvRow src b).stateMsgs = G.stateMsgs ∧ (G.recvRow src b).ackMsgs = G.ackMsgs ∧
      (G.recvRow src b).chunkMsgs = G.chunkMsgs ∧ (G.recvRow src b).streamRows = G.streamRows ∧
      G.rowMsgs ⊆ (G.recvRow src b).rowMsgs ∧
      ∀ e ∈ (G.recvRow src b).rowMsgs, e ∈ G.rowMsgs ∨ e = (src, b)) ∧
    (∀ o, (G.recvState src o).row = G.row ∧ (G.recvState src o).state = G.state ∧
      (G.recvState src o).stateSent = G.stateSent ∧ (G.recvState src o).sentChunks = G.sentChunks ∧
      (G.recvState src o).rowMsgs = G.rowMsgs ∧ (G.recvState src o).ackMsgs = G.ackMsgs ∧
      (G.recvState src o).chunkMsgs = G.chunkMsgs ∧ (G.recvState src o).streamRows = G.streamRows ∧
      G.stateMsgs ⊆ (G.recvState src o).stateMsgs ∧
      ∀ e ∈ (G.recvState src o).stateMsgs, e ∈ G.stateMsgs ∨ e = (src, o)) ∧
    ((G.recvAck src).row = G.row ∧ (G.recvAck src).state = G.state ∧
      (G.recvAck src).stateSent = G.stateSent ∧ (G.recvAck src).sentChunks = G.sentChunks ∧
      (G.recvAck src).rowMsgs = G.rowMsgs ∧ (G.recvAck src).stateMsgs = G.stateMsgs ∧
      (G.recvAck src).chunkMsgs = G.chunkMsgs ∧ (G.recvAck src).streamRows = G.streamRows ∧
      G.ackMsgs ⊆ (G.recvAck src).ackMsgs ∧
      ∀ e ∈ (G.recvAck src).ackMsgs, e ∈ G.ackMsgs ∨ e = src) := by
  refine ⟨fun b => ?_, fun o => ?_, ?_⟩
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

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Group.tryAssemble_fields (src : ℕ) (G : Group) :
    (G.tryAssemble src).row = G.row ∧ (G.tryAssemble src).state = G.state ∧
    (G.tryAssemble src).stateSent = G.stateSent ∧ (G.tryAssemble src).sentChunks = G.sentChunks ∧
    (G.tryAssemble src).stateMsgs = G.stateMsgs ∧ (G.tryAssemble src).ackMsgs = G.ackMsgs ∧
    (G.tryAssemble src).chunkMsgs = G.chunkMsgs ∧ (G.tryAssemble src).streamRows = G.streamRows ∧
    G.rowMsgs ⊆ (G.tryAssemble src).rowMsgs ∧
    ∀ e ∈ (G.tryAssemble src).rowMsgs, e ∈ G.rowMsgs ∨
      ∃ S nc tail pref, (src, S, nc, tail) ∈ G.streamRows ∧
        G.gatherChunks src nc = some pref ∧ e = (src, (S, pref ++ tail)) := by
  have h0 : G.row = G.row ∧ G.state = G.state ∧ G.stateSent = G.stateSent ∧
      G.sentChunks = G.sentChunks ∧ G.stateMsgs = G.stateMsgs ∧ G.ackMsgs = G.ackMsgs ∧
      G.chunkMsgs = G.chunkMsgs ∧ G.streamRows = G.streamRows ∧ G.rowMsgs ⊆ G.rowMsgs ∧
      ∀ e ∈ G.rowMsgs, e ∈ G.rowMsgs ∨
        ∃ S nc tail pref, (src, S, nc, tail) ∈ G.streamRows ∧
          G.gatherChunks src nc = some pref ∧ e = (src, (S, pref ++ tail)) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h⟩
  unfold Group.tryAssemble
  split_ifs
  · exact h0
  · split
    · exact h0
    · next s S nc tail hfind =>
      have hs : s = src := by simpa using List.find?_some hfind
      subst s
      have hmem := List.mem_of_find?_eq_some hfind
      split
      · exact h0
      · next pref hpref =>
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, hsub, hmemR⟩ :=
          (Group.recv_fields src G).1 (S, pref ++ tail)
        refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, hsub, fun e he => ?_⟩
        rcases hmemR e he with he | rfl
        · exact .inl he
        · exact .inr ⟨S, nc, tail, pref, hmem, hpref, rfl⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Group.find_streamRow {l : List (ℕ × List ℕ × ℕ × List ConsensusVal)}
    {src : ℕ} {S : List ℕ} {nc : ℕ} {tail : List ConsensusVal}
    (hn : (l.map Prod.fst).Nodup) (hm : (src, S, nc, tail) ∈ l) :
    (l.find? fun m => decide (m.1 = src)) = some (src, S, nc, tail) := by
  induction l with
  | nil => cases hm
  | cons m l ih =>
    have hnd := List.nodup_cons.1 hn
    rcases List.mem_cons.1 hm with he | hm
    · subst he
      simp
    · have hne : m.1 ≠ src := fun he =>
        hnd.1 (he.symm ▸ List.mem_map.2 ⟨(src, S, nc, tail), hm, rfl⟩)
      simpa [List.find?_cons, hne] using ih hnd.2 hm

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Group.tryAssemble_hit {src : ℕ} {S : List ℕ} {nc : ℕ}
    {tail : List ConsensusVal} {G : Group}
    (hn : (G.streamRows.map Prod.fst).Nodup) (hm : (src, S, nc, tail) ∈ G.streamRows)
    (hc : ∀ idx < nc, ∃ c, ((src, idx), c) ∈ G.chunkMsgs) :
    ∃ r, (src, r) ∈ (G.tryAssemble src).rowMsgs := by
  unfold Group.tryAssemble
  split_ifs with hr
  · obtain ⟨⟨a, r⟩, h1, rfl⟩ := List.mem_map.1 ((inNats_iff _ _).1 hr)
    exact ⟨r, h1⟩
  · rw [Group.find_streamRow hn hm]
    dsimp only
    obtain ⟨pref, hpref⟩ := Group.gatherChunks_exists hc
    rw [hpref]
    dsimp only
    unfold Group.recvRow
    rw [if_neg hr]
    exact ⟨(S, pref ++ tail), List.mem_append_right _ (List.mem_singleton_self _)⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Group.recvChunk_fields (src idx : ℕ) (vals : List ConsensusVal) (G : Group) :
    (G.recvChunk src idx vals).row = G.row ∧ (G.recvChunk src idx vals).state = G.state ∧
    (G.recvChunk src idx vals).stateSent = G.stateSent ∧
    (G.recvChunk src idx vals).sentChunks = G.sentChunks ∧
    (G.recvChunk src idx vals).stateMsgs = G.stateMsgs ∧
    (G.recvChunk src idx vals).ackMsgs = G.ackMsgs ∧
    (G.recvChunk src idx vals).streamRows = G.streamRows ∧
    G.rowMsgs ⊆ (G.recvChunk src idx vals).rowMsgs ∧
    G.chunkMsgs ⊆ (G.recvChunk src idx vals).chunkMsgs ∧
    (∀ e ∈ (G.recvChunk src idx vals).chunkMsgs, e ∈ G.chunkMsgs ∨ e = ((src, idx), vals)) ∧
    (∀ e ∈ (G.recvChunk src idx vals).rowMsgs, e ∈ G.rowMsgs ∨
      ∃ S nc tail pref, (src, S, nc, tail) ∈ G.streamRows ∧
        (if inPairs (src, idx) (G.chunkMsgs.map Prod.fst) then G
          else { G with chunkMsgs := G.chunkMsgs ++ [((src, idx), vals)] }).gatherChunks src nc =
            some pref ∧
        e = (src, (S, pref ++ tail))) ∧
    ((G.streamRows.map Prod.fst).Nodup → G.Assembled → (G.recvChunk src idx vals).Assembled) := by
  set G1 : Group :=
    if inPairs (src, idx) (G.chunkMsgs.map Prod.fst) then G
    else { G with chunkMsgs := G.chunkMsgs ++ [((src, idx), vals)] }
  have hG1 : G1.row = G.row ∧ G1.state = G.state ∧ G1.stateSent = G.stateSent ∧
      G1.sentChunks = G.sentChunks ∧ G1.stateMsgs = G.stateMsgs ∧ G1.ackMsgs = G.ackMsgs ∧
      G1.rowMsgs = G.rowMsgs ∧ G1.streamRows = G.streamRows ∧
      G.chunkMsgs ⊆ G1.chunkMsgs ∧
      ∀ e ∈ G1.chunkMsgs, e ∈ G.chunkMsgs ∨ e = ((src, idx), vals) := by
    unfold G1
    split_ifs
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.subset_append_left _ _, fun _ h =>
        (List.mem_append.1 h).imp id List.mem_singleton.1⟩
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, tsub, tmem⟩ := Group.tryAssemble_fields src G1
  refine ⟨t1.trans hG1.1, t2.trans hG1.2.1, t3.trans hG1.2.2.1, t4.trans hG1.2.2.2.1,
    t5.trans hG1.2.2.2.2.1, t6.trans hG1.2.2.2.2.2.1, t8.trans hG1.2.2.2.2.2.2.2.1,
    hG1.2.2.2.2.2.2.1 ▸ tsub, t7 ▸ hG1.2.2.2.2.2.2.2.2.1, t7 ▸ hG1.2.2.2.2.2.2.2.2.2,
    fun e he => ?_, fun hnd hass s S nc tail hs hc => ?_⟩
  · rcases tmem e he with he | ⟨S, nc, tail, pref, h1, h2, h3⟩
    · exact .inl (hG1.2.2.2.2.2.2.1 ▸ he)
    · exact .inr ⟨S, nc, tail, pref, hG1.2.2.2.2.2.2.2.1 ▸ h1, h2, h3⟩
  · change (s, S, nc, tail) ∈ (G1.tryAssemble src).streamRows at hs
    change ∀ idx < nc, ∃ c, ((s, idx), c) ∈ (G1.tryAssemble src).chunkMsgs at hc
    rw [t8] at hs
    rw [t7] at hc
    by_cases hss : s = src
    · subst hss
      exact Group.tryAssemble_hit (hG1.2.2.2.2.2.2.2.1.symm ▸ hnd) hs hc
    · have hc' : ∀ i < nc, ∃ c, ((s, i), c) ∈ G.chunkMsgs := fun i hi => by
        obtain ⟨c, hci⟩ := hc i hi
        rcases hG1.2.2.2.2.2.2.2.2.2 _ hci with hci | hci
        · exact ⟨c, hci⟩
        · cases hci
          exact absurd rfl hss
      obtain ⟨r, hr⟩ := hass s S nc tail (hG1.2.2.2.2.2.2.2.1 ▸ hs) hc'
      exact ⟨r, tsub (hG1.2.2.2.2.2.2.1.symm ▸ hr)⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem _root_.Das.Group.recvStreamRow_fields (src : ℕ) (S : List ℕ) (nc : ℕ)
    (tail : List ConsensusVal) (G : Group) :
    (G.recvStreamRow src S nc tail).row = G.row ∧ (G.recvStreamRow src S nc tail).state = G.state ∧
    (G.recvStreamRow src S nc tail).stateSent = G.stateSent ∧
    (G.recvStreamRow src S nc tail).sentChunks = G.sentChunks ∧
    (G.recvStreamRow src S nc tail).stateMsgs = G.stateMsgs ∧
    (G.recvStreamRow src S nc tail).ackMsgs = G.ackMsgs ∧
    (G.recvStreamRow src S nc tail).chunkMsgs = G.chunkMsgs ∧
    G.rowMsgs ⊆ (G.recvStreamRow src S nc tail).rowMsgs ∧
    G.streamRows ⊆ (G.recvStreamRow src S nc tail).streamRows ∧
    (∀ e ∈ (G.recvStreamRow src S nc tail).streamRows,
      e ∈ G.streamRows ∨ e = (src, S, nc, tail)) ∧
    (∀ e ∈ (G.recvStreamRow src S nc tail).rowMsgs, e ∈ G.rowMsgs ∨
      ∃ S' nc' tail' pref,
        (src, S', nc', tail') ∈ (G.recvStreamRow src S nc tail).streamRows ∧
        G.gatherChunks src nc' = some pref ∧ e = (src, (S', pref ++ tail'))) ∧
    ((G.streamRows.map Prod.fst).Nodup →
      ((G.recvStreamRow src S nc tail).streamRows.map Prod.fst).Nodup) ∧
    ((G.streamRows.map Prod.fst).Nodup → G.Assembled →
      (G.recvStreamRow src S nc tail).Assembled) := by
  set G1 : Group :=
    if inNats src (G.streamRows.map Prod.fst) then G
    else { G with streamRows := G.streamRows ++ [(src, S, nc, tail)] }
  have hG1 : G1.row = G.row ∧ G1.state = G.state ∧ G1.stateSent = G.stateSent ∧
      G1.sentChunks = G.sentChunks ∧ G1.stateMsgs = G.stateMsgs ∧ G1.ackMsgs = G.ackMsgs ∧
      G1.rowMsgs = G.rowMsgs ∧ G1.chunkMsgs = G.chunkMsgs ∧
      G.streamRows ⊆ G1.streamRows ∧
      (∀ e ∈ G1.streamRows, e ∈ G.streamRows ∨ e = (src, S, nc, tail)) ∧
      ((G.streamRows.map Prod.fst).Nodup → (G1.streamRows.map Prod.fst).Nodup) := by
    unfold G1
    split_ifs with hsr
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h, id⟩
    · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.subset_append_left _ _,
        fun _ h => (List.mem_append.1 h).imp id List.mem_singleton.1, fun hnd => ?_⟩
      simp only [List.map_append, List.map_cons, List.map_nil, Prod.fst]
      exact List.nodup_append.2 ⟨hnd, List.nodup_singleton _,
        by simpa using fun a ha (he : a = src) => hsr ((inNats_iff _ _).2 (he ▸ ha))⟩
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, tsub, tmem⟩ := Group.tryAssemble_fields src G1
  have hgather : ∀ k, G1.gatherChunks src k = G.gatherChunks src k := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      unfold Group.gatherChunks Group.chunkOf
      rw [ih, hG1.2.2.2.2.2.2.2.1]
  refine ⟨t1.trans hG1.1, t2.trans hG1.2.1, t3.trans hG1.2.2.1, t4.trans hG1.2.2.2.1,
    t5.trans hG1.2.2.2.2.1, t6.trans hG1.2.2.2.2.2.1, t7.trans hG1.2.2.2.2.2.2.2.1,
    hG1.2.2.2.2.2.2.1 ▸ tsub, t8 ▸ hG1.2.2.2.2.2.2.2.2.1, t8 ▸ hG1.2.2.2.2.2.2.2.2.2.1,
    fun e he => ?_, fun hnd => t8 ▸ hG1.2.2.2.2.2.2.2.2.2.2 hnd,
    fun hnd hass s S' nc' tail' hs hc => ?_⟩
  · rcases tmem e he with he | ⟨S', nc', tail', pref, h1, h2, h3⟩
    · exact .inl (hG1.2.2.2.2.2.2.1 ▸ he)
    · exact .inr ⟨S', nc', tail', pref, t8 ▸ h1, (hgather nc') ▸ h2, h3⟩
  · change (s, S', nc', tail') ∈ (G1.tryAssemble src).streamRows at hs
    change ∀ idx < nc', ∃ c, ((s, idx), c) ∈ (G1.tryAssemble src).chunkMsgs at hc
    rw [t8] at hs
    rw [t7] at hc
    by_cases hss : s = src
    · subst hss
      exact Group.tryAssemble_hit (hG1.2.2.2.2.2.2.2.2.2.2 hnd) hs hc
    · rcases hG1.2.2.2.2.2.2.2.2.2.1 _ hs with hs' | hEq
      · obtain ⟨r, hr⟩ := hass s S' nc' tail' hs' (hG1.2.2.2.2.2.2.2.1 ▸ hc)
        exact ⟨r, tsub (hG1.2.2.2.2.2.2.1.symm ▸ hr)⟩
      · cases hEq
        exact absurd rfl hss

omit [ConsensusParticipant] [ConsensusCommittee] in
variable [ConsensusValSerial] in
theorem _root_.Das.Fast.recv_other (n src : ℕ) {b : UInt8} {r : ByteString} (F : Fast)
    (hb : b ≠ 231 ∧ b ≠ 232 ∧ b ≠ 233 ∧ b ≠ 235 ∧ b ≠ 242 ∧ b ≠ 243) :
    F.recv n src (b :: r) =
      match decodeChunkVote (b :: r) with
      | some (idx, pos) => F.recvChunkVote src idx pos
      | none =>
        match decodeVoteSome (b :: r) with
        | some v => F.recvVote src (some v)
        | none =>
          match decodeRow n (b :: r) with
          | some row => { F.recvVote src none with grp := F.grp.recvRow src row }
          | none =>
            match decodeStreamRow n (b :: r) with
            | some (S, nc, tail) => { F.recvVote src none with grp := F.grp.recvStreamRow src S nc tail }
            | none =>
              match decodePreRow (b :: r) with
              | some (idx, vals) => F.recvPreRowChunk src idx vals
              | none => { F with lock := F.lock.recv n src (b :: r) } := by
  unfold Fast.recv
  split <;> first | rfl | (exfalso; simp_all)

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Handling a message changes the state of the group decision only by `recvRow`, `recvStreamRow`,
`recvChunk`, `recvState`, and `recvAck`. -/
theorem handleMsg_grp (msg : Message) (s : Node) :
    (s.handleMsg msg).fast.grp = s.fast.grp ∨
    (∃ b, decodeRow participants.length msg.2 = some b ∧
      (s.handleMsg msg).fast.grp = s.fast.grp.recvRow msg.1 b) ∨
    (∃ S nc tail, decodeStreamRow participants.length msg.2 = some (S, nc, tail) ∧
      (s.handleMsg msg).fast.grp = s.fast.grp.recvStreamRow msg.1 S nc tail) ∨
    (∃ idx vals, decodePreRow msg.2 = some (idx, vals) ∧
      (s.handleMsg msg).fast.grp = s.fast.grp.recvChunk msg.1 idx vals) ∨
    (msg.2 = [242] ∧ (s.handleMsg msg).fast.grp = s.fast.grp.recvState msg.1 none) ∨
    (∃ q v, msg.2 = 243 :: q ∧ ConsensusValSerial.decode q = some v ∧
      (s.handleMsg msg).fast.grp = s.fast.grp.recvState msg.1 (some v)) ∨
    (msg.2 = [] ∧ (s.handleMsg msg).fast.grp = s.fast.grp.recvAck msg.1) := by
  have hV : ∀ (src : ℕ) (o : Option ConsensusVal) (F : Fast),
      (F.recvVote src o).grp = F.grp := fun src o F => by
    unfold Fast.recvVote
    split_ifs <;> rfl
  obtain ⟨src, p⟩ := msg
  unfold Node.handleMsg
  split
  · exact .inl rfl
  · simp only [Fast.recv]
    split
    · split
      · unfold Fast.recvInput
        split_ifs <;> first | exact .inl rfl | exact .inl (hV _ _ _)
      · exact .inl rfl
    · exact .inl rfl
    · exact .inl (hV _ _ _)
    · unfold Fast.recvVoteOwn
      dsimp only
      split
      · rw [hV]; split_ifs <;> exact .inl rfl
      · split_ifs <;> exact .inl rfl
    · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
    · split
      · next v hv => exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, v, rfl, hv, rfl⟩)))))
      · exact .inl rfl
    · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))))
    · split
      · exact .inl (Fast.recvChunkVote_fields _ _ _ _).2.2.2.2.2.2.1
      · split
        · exact .inl (hV _ _ _)
        · split
          · next b hb => exact .inr (.inl ⟨b, hb, rfl⟩)
          · split
            · next S nc tail hs => exact .inr (.inr (.inl ⟨S, nc, tail, hs, rfl⟩))
            · split
              · next idx vals hp =>
                exact .inr (.inr (.inr (.inl ⟨idx, vals, hp,
                  (Fast.recvPreRowChunk_fields _ _ _ _).2.2.2.2.2.2.2.2.1⟩)))
              · exact .inl rfl

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Handling a row, pre-row chunk, streamed row, or state of `src` leaves one recorded. -/
theorem handleMsg_grp_rec (src : ℕ) (s : Node) :
    (∀ b : Row, b.1.length ≤ participants.length →
      ∃ c, (src, c) ∈ (s.handleMsg (src, encodeCast b)).fast.grp.rowMsgs) ∧
    (∀ o : Option ConsensusVal,
      ∃ c, (src, c) ∈ (s.handleMsg (src, encodeState o)).fast.grp.stateMsgs) ∧
    (∀ idx vals,
      ∃ c, ((src, idx), c) ∈ (s.handleMsg (src, encodePreRow idx vals)).fast.grp.chunkMsgs) ∧
    ∀ S nc tail, S.length ≤ participants.length →
      ∃ S' nc' tail', (src, S', nc', tail') ∈
        (s.handleMsg (src, encodeStreamRow S nc tail)).fast.grp.streamRows := by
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
  refine ⟨fun b hb => ?_, fun o => ?_, fun idx vals => ?_, fun S nc tail hS => ?_⟩
  · have h1 : decodeActivated (encodeCast b) = none := decodeActivated_encodeRow b
    have h2 : (s.handleMsg (src, encodeCast b)).fast.grp = s.fast.grp.recvRow src b := by
      rw [Node.handleMsg, h1]
      dsimp only
      rw [encodeCast]
      have hcv := decodeChunkVote_encodeRow b
      have hvs := decodeVoteSome_encodeRow b
      have hdec := decodeRow_encodeRow hb
      obtain ⟨h, r, he, hhb⟩ := encodeRow_head b
      rw [he] at hcv hvs hdec ⊢
      have hne : h ≠ 231 ∧ h ≠ 232 ∧ h ≠ 233 ∧ h ≠ 235 ∧ h ≠ 242 ∧ h ≠ 243 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro e; subst e; rcases hhb with ⟨_, h2⟩ | ⟨h1, h2⟩ <;> simp at *)
      rw [Fast.recv_other _ _ _ hne, hcv, hvs, hdec]
    rw [h2]
    exact hC b _
  · have h1 : decodeActivated (encodeState o) = none := by
      cases o <;> rfl
    have h2 : (s.handleMsg (src, encodeState o)).fast.grp = s.fast.grp.recvState src o := by
      simp only [Node.handleMsg, h1]
      cases o with
      | none => simp [encodeState, Fast.recv]
      | some v => simp [encodeState, Fast.recv, ConsensusValSerial.decode_encode]
    rw [h2]
    exact hM o _
  · have h1 : decodeActivated (encodePreRow idx vals) = none := decodeActivated_encodePreRow idx vals
    have h2 : (s.handleMsg (src, encodePreRow idx vals)).fast.grp =
        s.fast.grp.recvChunk src idx vals := by
      simp only [Node.handleMsg, h1]
      have hcv := decodeChunkVote_encodePreRow idx vals
      have hrow := decodeRow_encodePreRow participants.length idx vals
      have hsr := decodeStreamRow_encodePreRow participants.length idx vals
      have hdec := decodePreRow_encodePreRow idx vals
      have h3 : (s.fast.recv participants.length src (encodePreRow idx vals)) =
          s.fast.recvPreRowChunk src idx vals := by
        unfold encodePreRow at hcv hrow hsr hdec ⊢
        split_ifs at hcv hrow hsr hdec ⊢ <;> simp [Fast.recv, decodeVoteSome, hcv, hrow, hsr, hdec]
      rw [h3]
      exact (Fast.recvPreRowChunk_fields src idx vals s.fast).2.2.2.2.2.2.2.2.1
    rw [h2, Group.recvChunk, (Group.tryAssemble_fields src _).2.2.2.2.2.2.1]
    split_ifs with h
    · obtain ⟨⟨k, c⟩, h1, h2⟩ := List.mem_map.1 ((inPairs_iff _ _).1 h)
      dsimp only at h2
      subst h2
      exact ⟨c, h1⟩
    · exact ⟨vals, List.mem_append_right _ (List.mem_singleton_self _)⟩
  · have h1 : decodeActivated (encodeStreamRow S nc tail) = none :=
      decodeActivated_encodeStreamRow S nc tail
    have h2 : (s.handleMsg (src, encodeStreamRow S nc tail)).fast.grp =
        s.fast.grp.recvStreamRow src S nc tail := by
      rw [Node.handleMsg, h1]
      dsimp only
      have hcv := decodeChunkVote_encodeStreamRow S nc tail
      have hvs := decodeVoteSome_encodeStreamRow S nc tail
      have hrow := decodeRow_encodeStreamRow participants.length S nc tail
      have hdec := decodeStreamRow_encodeStreamRow (nc := nc) (tail := tail) hS
      obtain ⟨b, r, he, hb⟩ := encodeStreamRow_head S nc tail
      rw [he] at hcv hvs hrow hdec ⊢
      have hne : b ≠ 231 ∧ b ≠ 232 ∧ b ≠ 233 ∧ b ≠ 235 ∧ b ≠ 242 ∧ b ≠ 243 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro e; subst e; rcases hb with ⟨_, h2⟩ | ⟨h1, _⟩ <;> simp at *)
      rw [Fast.recv_other _ _ _ hne, hcv, hvs, hrow, hdec]
    rw [h2, Group.recvStreamRow, (Group.tryAssemble_fields src _).2.2.2.2.2.2.2.1]
    split_ifs with h
    · obtain ⟨⟨a, S', nc', tail'⟩, h1, rfl⟩ := List.mem_map.1 ((inNats_iff _ _).1 h)
      exact ⟨S', nc', tail', h1⟩
    · exact ⟨S, nc, tail, List.mem_append_right _ (List.mem_singleton_self _)⟩

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- A decoded positive commit records a candidate under the same sender. -/
theorem handleMsg_commit_cand_rec (src : ℕ) (s : Node) (v : ConsensusVal) :
    ∃ w, (src, w) ∈ (s.handleMsg (src, encodeState (some v))).fast.lock.candMsgs := by
  have h1 : decodeActivated (encodeState (some v)) = none := rfl
  have h2 : (s.handleMsg (src, encodeState (some v))).fast.lock =
      s.fast.lock.recvCand src v := by
    rw [Node.handleMsg]
    simp only [h1]
    simp [encodeState, Fast.recv, ConsensusValSerial.decode_encode]
  rw [h2]
  unfold Lock.recvCand
  split_ifs with h
  · rw [inNats_iff] at h
    obtain ⟨⟨a, w⟩, h1, rfl⟩ := List.mem_map.1 h
    exact ⟨w, h1⟩
  · exact ⟨v, List.mem_append_right _ (List.mem_singleton_self _)⟩

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Handling a vote, a row, or a streamed row of `src` leaves a vote recorded. -/
theorem handleMsg_vote_rec (src : ℕ) (s : Node) :
    (∀ o, ∃ w, (src, w) ∈ (s.handleMsg (src, encodeVote o)).fast.voteMsgs) ∧
    (∀ b : Row, b.1.length ≤ participants.length →
      ∃ w, (src, w) ∈ (s.handleMsg (src, encodeCast b)).fast.voteMsgs) ∧
    ∀ S nc tail, S.length ≤ participants.length →
      ∃ w, (src, w) ∈ (s.handleMsg (src, encodeStreamRow S nc tail)).fast.voteMsgs := by
  refine ⟨fun o => ?_, fun b hb => ?_, fun S nc tail hS => ?_⟩
  · cases o with
    | none =>
      have h1 : decodeActivated (encodeVote none) = none := rfl
      have h2 : (s.handleMsg (src, encodeVote none)).fast.voteMsgs =
          (s.fast.recvVote src none).voteMsgs := by
        simp only [Node.handleMsg, h1]
        simp [encodeVote, Fast.recv]
      rw [h2]
      exact Fast.recvVote_mem src none _
    | some v =>
      have h1 : decodeActivated (encodeVote (some v)) = none := decodeActivated_encodeVoteSome v
      have h2 : (s.handleMsg (src, encodeVote (some v))).fast.voteMsgs =
          (s.fast.recvVote src (some v)).voteMsgs := by
        rw [Node.handleMsg, h1]
        dsimp only
        rw [encodeVote]
        have hcv := decodeChunkVote_encodeVoteSome v
        have hvs := decodeVoteSome_encodeVoteSome v
        obtain ⟨b, r, he, hb⟩ := encodeVoteSome_head v
        rw [he] at hcv hvs ⊢
        revert hb
        unfold Fast.recv
        split <;> intro hb <;> first | (rcases hb with hlt | h234 <;> simp_all) | simp [hcv, hvs]
      rw [h2]
      exact Fast.recvVote_mem src (some v) _
  · have h1 : decodeActivated (encodeCast b) = none := decodeActivated_encodeRow b
    have h2 : (s.handleMsg (src, encodeCast b)).fast.voteMsgs =
        (s.fast.recvVote src none).voteMsgs := by
      rw [Node.handleMsg, h1]
      dsimp only
      rw [encodeCast]
      have hcv := decodeChunkVote_encodeRow b
      have hvs := decodeVoteSome_encodeRow b
      have hdec := decodeRow_encodeRow hb
      obtain ⟨h, r, he, hhb⟩ := encodeRow_head b
      rw [he] at hcv hvs hdec ⊢
      have hne : h ≠ 231 ∧ h ≠ 232 ∧ h ≠ 233 ∧ h ≠ 235 ∧ h ≠ 242 ∧ h ≠ 243 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro e; subst e; rcases hhb with ⟨_, h2⟩ | ⟨h1, h2⟩ <;> simp at *)
      rw [Fast.recv_other _ _ _ hne, hcv, hvs, hdec]
    rw [h2]
    exact Fast.recvVote_mem src none _
  · have h1 : decodeActivated (encodeStreamRow S nc tail) = none :=
      decodeActivated_encodeStreamRow S nc tail
    have h2 : (s.handleMsg (src, encodeStreamRow S nc tail)).fast.voteMsgs =
        (s.fast.recvVote src none).voteMsgs := by
      rw [Node.handleMsg, h1]
      dsimp only
      have hcv := decodeChunkVote_encodeStreamRow S nc tail
      have hvs := decodeVoteSome_encodeStreamRow S nc tail
      have hrow := decodeRow_encodeStreamRow participants.length S nc tail
      have hdec := decodeStreamRow_encodeStreamRow (nc := nc) (tail := tail) hS
      obtain ⟨b, r, he, hb⟩ := encodeStreamRow_head S nc tail
      rw [he] at hcv hvs hrow hdec ⊢
      have hne : b ≠ 231 ∧ b ≠ 232 ∧ b ≠ 233 ∧ b ≠ 235 ∧ b ≠ 242 ∧ b ≠ 243 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro e; subst e; rcases hb with ⟨_, h2⟩ | ⟨h1, _⟩ <;> simp at *)
      rw [Fast.recv_other _ _ _ hne, hcv, hvs, hrow, hdec]
    rw [h2]
    exact Fast.recvVote_mem src none _

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Handling `encodeVoteOwn` from `src` records `src` in `ownVoteMsgs`. -/
theorem handleMsg_ownVote_rec (src : ℕ) (s : Node) :
    src ∈ (s.handleMsg (src, encodeVoteOwn)).fast.ownVoteMsgs := by
  have h1 : decodeActivated encodeVoteOwn = none := rfl
  have h2 : (s.handleMsg (src, encodeVoteOwn)).fast = s.fast.recvVoteOwn src := by
    simp only [Node.handleMsg, h1]
    simp [encodeVoteOwn, Fast.recv]
  rw [h2]
  exact Fast.recvVoteOwn_mem src s.fast

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Handling `encodeChunkVote idx pos` from `src` records a chunk-referenced vote from `src`. -/
theorem handleMsg_chunkVote_rec (src : ℕ) (s : Node) {idx pos : ℕ} (hi : idx < 4) (hp : pos < 8) :
    (src, idx, pos) ∈ (s.handleMsg (src, encodeChunkVote idx pos)).fast.chunkVoteMsgs := by
  have h1 : decodeActivated (encodeChunkVote idx pos) = none := decodeActivated_encodeChunkVote hi hp
  have h2 : (s.handleMsg (src, encodeChunkVote idx pos)).fast = s.fast.recvChunkVote src idx pos := by
    rw [Node.handleMsg, h1]
    dsimp only
    have hdec := decodeChunkVote_encodeChunkVote hi hp
    obtain ⟨b, he, -, hlt⟩ := encodeChunkVote_head hi hp
    rw [he] at hdec ⊢
    revert hlt
    unfold Fast.recv
    split <;> intro hlt <;> first | simp_all | simp [hdec]
  rw [h2]
  exact Fast.recvChunkVote_mem src idx pos s.fast

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Handling any message preserves `Fast.OwnVoteResolved`. -/
theorem handleMsg_ownVoteResolved (msg : Message) {s : Node} (h : s.fast.OwnVoteResolved) :
    (s.handleMsg msg).fast.OwnVoteResolved := by
  have hV : ∀ (src : ℕ) (o : Option ConsensusVal) (F : Fast),
      F.OwnVoteResolved → (F.recvVote src o).OwnVoteResolved := fun src o F hF j hj ⟨w, hw⟩ => by
    rw [Fast.recvVote_ownVoteMsgs] at hj
    rw [Fast.recvVote_inMsgs] at hw
    obtain ⟨u, hu⟩ := hF j hj ⟨w, hw⟩
    exact ⟨u, Fast.recvVote_subset src o F hu⟩
  obtain ⟨src, p⟩ := msg
  unfold Node.handleMsg
  split
  · exact h
  · simp only [Fast.recv]
    split
    · split
      · exact Fast.recvInput_resolved _ _ h
      · exact h
    · exact h
    · exact hV _ _ _ h
    · exact Fast.recvVoteOwn_resolved _ h
    · exact h
    · split <;> exact h
    · exact h
    · split
      · next idx pos _ =>
        intro j hj ⟨w, hw⟩
        have hf := Fast.recvChunkVote_fields src idx pos s.fast
        rw [hf.2.2.2.2.2.1] at hj
        rw [hf.1] at hw
        obtain ⟨u, hu⟩ := h j hj ⟨w, hw⟩
        exact ⟨u, hf.2.2.2.2.2.2.2.2.2.1 hu⟩
      · split
        · exact hV _ _ _ h
        · split
          · exact hV _ _ _ h
          · split
            · exact hV _ _ _ h
            · split
              · next idx vals _ =>
                intro j hj ⟨w, hw⟩
                have hf := Fast.recvPreRowChunk_fields src idx vals s.fast
                rw [hf.2.2.2.2.2.2.1] at hj
                rw [hf.1] at hw
                obtain ⟨u, hu⟩ := h j hj ⟨w, hw⟩
                exact ⟨u, hf.2.2.2.2.2.2.2.2.2.2.2 hu⟩
              · exact h

omit [ConsensusCommittee] in
variable [ConsensusValSerial] in
/-- Handling any message preserves `Fast.ChunkVoteResolved`. -/
theorem handleMsg_chunkVoteResolved (msg : Message) {s : Node} (h : s.fast.ChunkVoteResolved) :
    (s.handleMsg msg).fast.ChunkVoteResolved := by
  have hkeep : ∀ (F' : Fast), F'.chunkVoteMsgs = s.fast.chunkVoteMsgs →
      F'.grp.chunkMsgs = s.fast.grp.chunkMsgs → s.fast.voteMsgs ⊆ F'.voteMsgs →
      F'.ChunkVoteResolved := fun F' h1 h2 h3 j idx pos c hmem hch hlt => by
    rw [h1] at hmem
    have hch' : s.fast.grp.chunkOf j idx = some c := by
      unfold Group.chunkOf at hch ⊢; rw [h2] at hch; exact hch
    obtain ⟨o, ho⟩ := h j idx pos c hmem hch' hlt
    exact ⟨o, h3 ho⟩
  have hV : ∀ (a : ℕ) (o : Option ConsensusVal) (F : Fast),
      F.ChunkVoteResolved → (F.recvVote a o).ChunkVoteResolved := fun a o F hF j idx pos c hm hc hl => by
    rw [Fast.recvVote_chunkVoteMsgs] at hm
    have hg : (F.recvVote a o).grp = F.grp := by unfold Fast.recvVote; split_ifs <;> rfl
    rw [hg] at hc
    obtain ⟨u, hu⟩ := hF j idx pos c hm hc hl
    exact ⟨u, Fast.recvVote_subset a o F hu⟩
  obtain ⟨src, p⟩ := msg
  unfold Node.handleMsg
  split
  · exact h
  · simp only [Fast.recv]
    split
    · split
      · apply hkeep _ (Fast.recvInput_chunkVoteMsgs _ _ _) _ (Fast.recvInput_voteMsgs_subset _ _ _)
        simp only [Fast.recvInput, Fast.recvVote]
        split_ifs <;> rfl
      · exact h
    · exact h
    · exact hV _ _ _ h
    · apply hkeep _ (Fast.recvVoteOwn_chunkVoteMsgs _ _) _ (Fast.recvVoteOwn_voteMsgs_subset _ _)
      unfold Fast.recvVoteOwn; dsimp only; split
      · unfold Fast.recvVote; split_ifs <;> rfl
      · split_ifs <;> rfl
    · exact hkeep _ rfl ((Group.recv_fields _ _).2.1 _).2.2.2.2.2.2.1 (List.Subset.refl _)
    · split
      · exact hkeep _ rfl ((Group.recv_fields _ _).2.1 _).2.2.2.2.2.2.1 (List.Subset.refl _)
      · exact h
    · exact hkeep _ rfl ((Group.recv_fields _ _).2.2).2.2.2.2.2.2.1 (List.Subset.refl _)
    · split
      · next idx pos _ =>
        intro j idx' pos' c hm hch hlt
        have hf := Fast.recvChunkVote_fields src idx pos s.fast
        rw [hf.2.2.2.2.2.2.1] at hch
        rcases hf.2.2.2.2.2.2.2.2.2.2.2 _ hm with hm | heq
        · obtain ⟨o, ho⟩ := h j idx' pos' c hm hch hlt
          exact ⟨o, hf.2.2.2.2.2.2.2.2.2.1 ho⟩
        · cases heq
          unfold Fast.recvChunkVote
          dsimp only
          have hch1 : (if s.fast.chunkVoteMsgs.any fun m => decide (m.1 = src) && decide (m.2.1 = idx) && decide (m.2.2 = pos) then s.fast
              else { s.fast with chunkVoteMsgs := s.fast.chunkVoteMsgs ++ [(src, idx, pos)] }).grp.chunkOf src idx =
              some c := by split_ifs <;> exact hch
          rw [hch1]
          dsimp only
          cases hp : c[pos]? with
          | none => exact absurd (List.getElem?_eq_none_iff.1 hp) (by omega)
          | some v => exact Fast.recvVote_mem src (some v) _
      · split
        · exact hV _ _ _ h
        · split
          · refine hkeep _ (Fast.recvVote_chunkVoteMsgs _ _ _) ?_ (Fast.recvVote_subset _ _ _)
            exact ((Group.recv_fields _ _).1 _).2.2.2.2.2.2.1
          · split
            · refine hkeep _ (Fast.recvVote_chunkVoteMsgs _ _ _) ?_ (Fast.recvVote_subset _ _ _)
              exact (Group.recvStreamRow_fields _ _ _ _ _).2.2.2.2.2.2.1
            · split
              · next idx vals _ =>
                intro j idx' pos' c hm hch hlt
                have hf := Fast.recvPreRowChunk_fields src idx vals s.fast
                rw [hf.2.2.2.2.2.2.2.1] at hm
                rw [hf.2.2.2.2.2.2.2.2.1] at hch
                by_cases hpair : j = src ∧ idx' = idx
                · obtain ⟨rfl, rfl⟩ := hpair
                  unfold Fast.recvPreRowChunk
                  dsimp only
                  set F1 : Fast := { s.fast with grp := s.fast.grp.recvChunk j idx' vals }
                  set F2 : Fast := if idx' = 0 then { F1 with pingMsgs := j :: F1.pingMsgs } else F1
                  have hF2g : F2.grp = s.fast.grp.recvChunk j idx' vals := by
                    unfold F2 F1; split_ifs <;> rfl
                  have hF2c : F2.chunkVoteMsgs = s.fast.chunkVoteMsgs := by
                    unfold F2 F1; split_ifs <;> rfl
                  rw [hF2g, hch]
                  dsimp only
                  cases hfind : F2.chunkVoteMsgs.find? (fun m => decide (m.1 = j) && decide (m.2.1 = idx') && decide (m.2.2 < c.length)) with
                  | none =>
                    exfalso
                    have hbad := List.find?_eq_none.1 hfind (j, idx', pos') (hF2c.symm ▸ hm)
                    simp [hlt] at hbad
                  | some m =>
                    dsimp only
                    have hpred := List.find?_some hfind
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
                    cases hp : c[m.2.2]? with
                    | none => exact absurd (List.getElem?_eq_none_iff.1 hp) (by omega)
                    | some v =>
                      dsimp only
                      exact Fast.recvVote_mem j (some v) _
                · have hch0 : s.fast.grp.chunkOf j idx' = some c := by
                    unfold Group.chunkOf at hch ⊢
                    rw [Group.recvChunk, (Group.tryAssemble_fields src _).2.2.2.2.2.2.1] at hch
                    split_ifs at hch
                    · exact hch
                    · rw [List.find?_append] at hch
                      cases hf0 : s.fast.grp.chunkMsgs.find? (fun m => decide (m.1.1 = j) && decide (m.1.2 = idx')) with
                      | some e => rw [hf0] at hch; simpa using hch
                      | none =>
                        rw [hf0, Option.none_or] at hch
                        simp only [List.find?_cons] at hch
                        have hff : (decide (src = j) && decide (idx = idx')) = false := by
                          cases h1 : decide (src = j) <;> cases h2 : decide (idx = idx') <;> simp_all
                        rw [hff] at hch
                        simp at hch
                  obtain ⟨o, ho⟩ := h j idx' pos' c hm hch0 hlt
                  exact ⟨o, hf.2.2.2.2.2.2.2.2.2.2.2 ho⟩
              · exact h

/-! #### The send -/

/-- The state of the fast choice of `nid` after the first step of a send. -/
abbrev fixed [ConsensusValSerial] (nid : ℕ) (s : Node) : Fast :=
  (s.fast.fix nid (s.troOutputs.lookup 0).isSome).1

/-- The state of the fast choice in which `nid` casts its vote at a send. -/
abbrev preCast [ConsensusValSerial] (nid : ℕ) (s : Node) : Fast :=
  ((s.fixed nid).sendInput s.pacedAdvertisement).1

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
theorem fastSend_ownVoteMsgs (nid : ℕ) (s : Node) :
    (s.fastSend nid).1.fast.ownVoteMsgs = s.fast.ownVoteMsgs := by
  unfold Node.fastSend
  dsimp only
  rw [Fast.sendPreRow_fields]
  dsimp only
  rw [Fast.castVote_fields]
  dsimp only
  rw [Fast.sendInput_fields]
  dsimp only
  rw [Fast.fix_fields]

variable [ConsensusValSerial] in
theorem fastSend_chunkVoteMsgs (nid : ℕ) (s : Node) :
    (s.fastSend nid).1.fast.chunkVoteMsgs = s.fast.chunkVoteMsgs := by
  unfold Node.fastSend
  dsimp only
  rw [Fast.sendPreRow_fields]
  dsimp only
  rw [Fast.castVote_fields]
  dsimp only
  rw [Fast.sendInput_fields]
  dsimp only
  rw [Fast.fix_fields]

variable [ConsensusValSerial] in
/-- The fast choice after a send: the recorded messages are kept, the vote and the row are those of
`castVote`, the state is that of `Fast.fix`, and `sentChunks` is updated by `sendPreRow`. -/
theorem fastSend_fast (nid : ℕ) (s : Node) :
    (s.fastSend nid).1.fast.inMsgs = s.fast.inMsgs ∧
    (s.fastSend nid).1.fast.voteMsgs = s.fast.voteMsgs ∧
    (s.fastSend nid).1.fast.pingMsgs = s.fast.pingMsgs ∧
    (s.fastSend nid).1.fast.vote = ((s.preCast nid).castVote
      nid s.ownReference s.validVotes (s.troOutputs.lookup 0).isSome).1.vote ∧
    (s.fastSend nid).1.fast.grp = { s.fast.grp with
      row := ((s.preCast nid).castVote nid s.ownReference s.validVotes (s.troOutputs.lookup 0).isSome).1.grp.row,
      state := (s.fixed nid).grp.state,
      stateSent := (s.fixed nid).grp.stateSent,
      sentChunks := (((s.preCast nid).castVote nid s.ownReference s.validVotes
        (s.troOutputs.lookup 0).isSome).1.sendPreRow nid s.advertisement s.validVotes).1.grp.sentChunks } := by
  obtain ⟨-, h1, -, h2, -, h3, h4, -⟩ := preCast_fields nid s
  unfold Node.fastSend
  dsimp only
  rw [Fast.sendPreRow_fields]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩ <;> dsimp only <;> rw [Fast.castVote_fields]
  · exact h1
  · exact h3
  · exact h2
  · dsimp only
    rw [show ((s.fast.fix nid (s.troOutputs.lookup 0).isSome).1.sendInput s.pacedAdvertisement).1 =
      s.preCast nid from rfl, h4]

variable [ConsensusValSerial] in
/-- What the node has sent, after a send. -/
theorem fastSend_sent (nid : ℕ) (s : Node) :
    (s.fastSend nid).1.fast.inSent = (s.preCast nid).inSent ∧
    (s.fastSend nid).1.fast.pingSent = (((s.preCast nid).castVote
      nid s.ownReference s.validVotes (s.troOutputs.lookup 0).isSome).1.sendPreRow
        nid s.advertisement s.validVotes).1.pingSent := by
  refine ⟨?_, rfl⟩
  unfold Node.fastSend
  dsimp only
  rw [Fast.sendPreRow_fields]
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
    ((s.preCast nid).castVote nid s.ownReference s.validVotes (s.troOutputs.lookup 0).isSome).1.pingSent =
      s.fast.pingSent ∧
    ((s.preCast nid).castVote nid s.ownReference s.validVotes (s.troOutputs.lookup 0).isSome).1.inMsgs =
      s.fast.inMsgs ∧
    ((s.preCast nid).castVote nid s.ownReference s.validVotes (s.troOutputs.lookup 0).isSome).1.grp.sentChunks =
      s.fast.grp.sentChunks := by
  rw [Fast.castVote_fields]
  exact ⟨(preCast_fields nid s).2.2.2.2.1, (preCast_fields nid s).2.1,
    by rw [(preCast_fields nid s).2.2.2.2.2.2.1]⟩

variable [ConsensusValSerial] in
theorem fastSend_pingSent_mono {nid : ℕ} {s : Node} (h : s.fast.pingSent = true) :
    (s.fastSend nid).1.fast.pingSent = true := by
  rw [(fastSend_sent nid s).2]
  exact Fast.sendPreRow_mono ((preSend_ping nid s).1.trans h)

variable [ConsensusValSerial] in
/-- A new ping is sent, as `encodePing` or pre-row chunk 0. -/
theorem fastSend_ping_new {nid : ℕ} {s : Node} (h : (s.fastSend nid).1.fast.pingSent = true) :
    s.fast.pingSent = true ∨ ∃ p ∈ (s.fastSend nid).2, PingPayload p := by
  rw [(fastSend_sent nid s).2] at h
  rcases Fast.sendPreRow_new h with h | ⟨p, hp, hpp⟩
  · exact .inl ((preSend_ping nid s).1.symm.trans h)
  · exact .inr ⟨p, List.mem_append_left _ (List.mem_append_right _ hp), hpp⟩

variable [ConsensusValSerial] in
/-- A node with the valid inputs of a quorum has sent its ping after a send. -/
theorem fastSend_ping_ready {nid : ℕ} {s : Node} (h : s.fast.ready s.validVotes = true) :
    (s.fastSend nid).1.fast.pingSent = true := by
  rw [(fastSend_sent nid s).2]
  refine Fast.sendPreRow_ready ?_
  unfold Fast.ready at h ⊢
  rw [(preSend_ping nid s).2.1]
  exact h

variable [ConsensusValSerial] in
/-- Pre-row chunks only grow by appending a single chunk of valid votes while the node has not
yet voted, emitting its `encodePreRow` message. -/
theorem fastSend_chunks (nid : ℕ) (s : Node) :
    (s.fastSend nid).1.fast.grp.sentChunks = s.fast.grp.sentChunks ∨
      ∃ c, c ⊆ s.validVotes ∧ (s.fastSend nid).1.fast.vote = none ∧
        (s.fastSend nid).1.fast.grp.sentChunks = s.fast.grp.sentChunks ++ [c] ∧
        encodePreRow s.fast.grp.sentChunks.length c ∈ (s.fastSend nid).2 := by
  rw [(fastSend_fast nid s).2.2.2.2]
  dsimp only
  rcases Fast.sendPreRow_chunks nid s.advertisement s.validVotes
      ((s.preCast nid).castVote nid s.ownReference s.validVotes (s.troOutputs.lookup 0).isSome).1 with h | ⟨c, hc, hv, he, hm⟩
  · exact .inl (h.trans (preSend_ping nid s).2.2)
  · rw [(preSend_ping nid s).2.2] at he hm
    exact .inr ⟨c, hc, (fastSend_fast nid s).2.2.2.1.trans hv, he,
      List.mem_append_left _ (List.mem_append_right _ hm)⟩

variable [ConsensusValSerial] in
theorem fastSend_chunks_voted {nid : ℕ} {s : Node} (h : (s.fastSend nid).1.fast.vote ≠ none) :
    (s.fastSend nid).1.fast.grp.sentChunks = s.fast.grp.sentChunks := by
  rcases fastSend_chunks nid s with he | ⟨-, -, hv, -, -⟩
  · exact he
  · exact absurd hv h

variable [ConsensusValSerial] in
/-- The lock after a send. -/
theorem fastSend_lock (nid : ℕ) (s : Node) :
    (s.fastSend nid).1.fast.lock = (s.fast.lock.send (s.fastSend nid).1.candInput
      (s.troOutputs.lookup 0).isSome).1 ∧
    ∀ q ∈ (s.fast.lock.send (s.fastSend nid).1.candInput (s.troOutputs.lookup 0).isSome).2,
      q ∈ (s.fastSend nid).2 ∨
        ∃ v, q = encodeCand v ∧ (s.fastSend nid).1.fast.grp.state = some (some v) ∧
          encodeState (some v) ∈ (s.fastSend nid).2 := by
  have h : (((s.preCast nid).castVote nid s.ownReference s.validVotes
      (s.troOutputs.lookup 0).isSome).1.sendPreRow nid s.advertisement s.validVotes).1.lock =
        s.fast.lock := by
    rw [Fast.sendPreRow_fields]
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
          | some v =>
            simp [Lock.carriedCandidate, hst, hft, hf] at hc
            refine ⟨v, hc, ?_, ?_⟩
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
      (compactReporter b.1 nid = false → b.2 ⊆ s.fast.grp.sentChunks.flatten ++ s.validVotes) ∧
      s.fast.ready s.validVotes = true ∧
      (s.fast.validInputs s.validVotes).length ≠ participants.length) := by
  rw [(fastSend_fast nid s).2.2.2.2] at h
  have h1 := Fast.castVote_row h
  rw [(preCast_fields nid s).1, (preCast_fields nid s).2.2.1,
    show (s.preCast nid).grp.sentChunks = s.fast.grp.sentChunks by
      rw [(preCast_fields nid s).2.2.2.2.2.2.1]] at h1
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
/-- A ready node with its ping back may bind its row once its second page is absent or acknowledged locally. -/
theorem fastSend_vote_ready {nid : ℕ} {s : Node} (hr : s.fast.ready s.validVotes = true)
    (hp : nid ∈ s.fast.pingMsgs)
    (page : (s.fast.grp.sentChunks[1]? = none ∨ ∃ c, ((nid, 1), c) ∈ s.fast.grp.chunkMsgs)) : (s.fastSend nid).1.fast.vote ≠ none := by
  rw [(fastSend_fast nid s).2.2.2.1]
  refine Fast.castVote_ready ?_ ?_ ?_
  · unfold Fast.ready at hr ⊢
    rw [(preCast_fields nid s).2.1]
    exact hr
  · rw [(preCast_fields nid s).2.2.2.1]
    exact hp
  · rw [(preCast_fields nid s).2.2.2.2.2.2.1]
    exact page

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
    s.fast.grp.state = some (some v) ∨
      (v ∈ s.validVotes ∧ IsWeakQuorum (s.fast.backers v) ∧
        ∀ w : ConsensusVal, w ≠ v → s.fast.grp.Dead w) ∨
      ((∀ w : ConsensusVal, s.fast.grp.Dead w) ∧ (s.fast.vote = some (some v) ∨
        ((∀ w, s.fast.vote ≠ some (some w)) ∧ s.troInput 0 = some v))) := by
  unfold candInput at h
  split at h
  · next w hw _ =>
    cases h
    exact .inl hw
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
    · next w l ho =>
      split_ifs at h with hc
      rw [Bool.and_eq_true, Bool.and_eq_true, isWeakQuorumB_eq, decide_eq_true_iff, List.all_eq_true] at hc
      cases h
      refine .inr (.inl ⟨mem_of_isValid hc.1.1, hc.2, fun u hne => Group.dead_of_not_open hq ?_⟩)
      rw [ho]
      intro hm
      rcases List.mem_cons.1 hm with rfl | hm
      · exact hne rfl
      · exact hne (Option.some.inj (isVoteFor_iff.1 (hc.1.2 u hm)))
  · cases h

variable [ConsensusValSerial] in
theorem fastSend_vote_mono {nid : ℕ} {s : Node} {o : Option ConsensusVal}
    (h : s.fast.vote = some o) : (s.fastSend nid).1.fast.vote = some o :=
  (fastSend_fast nid s).2.2.2.1.trans (Fast.castVote_mono ((preCast_fields nid s).1.trans h))

variable [ConsensusValSerial] in
/-- The messages of the fast choice. -/
theorem mem_fastSend {nid : ℕ} {s : Node} {p : ByteString} (h : p ∈ (s.fastSend nid).2) :
    ((∃ v, s.advertisement = some v ∧ p = encodeInput v) ∨ p = encodePing ∨
      ∃ o, (s.fastSend nid).1.fast.vote = some o ∧
        (p = encodeVote o ∨
          (∃ v, o = some v ∧ s.ownReference = some v ∧ p = encodeVoteOwn) ∨
          (∃ v idx pos c, o = some v ∧ idx < 4 ∧ pos < 8 ∧
            (s.fastSend nid).1.fast.grp.sentChunks[idx]? = some c ∧ c[pos]? = some v ∧
            p = encodeChunkVote idx pos))) ∨
      ((∃ v, (s.fastSend nid).1.fast.lock.cand = some v ∧ p = encodeCand v) ∨
      ∃ o, (s.fastSend nid).1.fast.lock.mark = some o ∧ p = encodeMark o) ∨
      (∃ b, (s.fastSend nid).1.fast.grp.row = some b ∧
        (s.fastSend nid).1.fast.vote = some none ∧ p = encodeCast b) ∨
      (∃ o, (s.fastSend nid).1.fast.grp.state = some o ∧
        (s.fastSend nid).1.fast.grp.stateSent = true ∧ p = encodeState o) ∨
      (∃ v, (s.fastSend nid).1.fast.grp.state = some (some v) ∧ p = encodeAck) ∨
      (∃ idx c, (s.fastSend nid).1.fast.grp.sentChunks[idx]? = some c ∧ p = encodePreRow idx c) ∨
      ∃ S tail, (s.fastSend nid).1.fast.grp.row =
        some (S, (s.fastSend nid).1.fast.grp.sentChunks.flatten ++ tail) ∧
        (s.fastSend nid).1.fast.vote = some none ∧
        p = encodeStreamRow S (s.fastSend nid).1.fast.grp.sentChunks.length tail := by
  rcases List.mem_append.1 h with h | h
  swap
  · exact .inr (.inl (Lock.mem_send (List.mem_filter.1 h).1))
  rcases List.mem_append.1 h with h | h
  swap
  · rcases Fast.mem_sendPreRow h with rfl | ⟨idx, c, hc, rfl⟩
    · exact .inl (.inr (.inl rfl))
    · refine .inr (.inr (.inr (.inr (.inr (.inl ⟨idx, c, ?_, rfl⟩)))))
      rw [(fastSend_fast nid s).2.2.2.2]
      exact hc
  rcases List.mem_append.1 h with h | h
  swap
  · rcases Fast.mem_castVote h with ⟨o, h1, h2⟩ | ⟨b, h1, h2, h3⟩ | ⟨S, tail, h1, h2, h3⟩
    · refine .inl (.inr (.inr ⟨o, (fastSend_fast nid s).2.2.2.1.trans h1, ?_⟩))
      rcases h2 with rfl | h2 | ⟨v, idx, pos, c, rfl, hi, hp, hc, hcv, rfl⟩
      · exact .inl rfl
      · exact .inr (.inl h2)
      · have hv : (s.fastSend nid).1.fast.vote = some (some v) :=
          (fastSend_fast nid s).2.2.2.1.trans h1
        have hsc : (s.fastSend nid).1.fast.grp.sentChunks = (s.preCast nid).grp.sentChunks := by
          rw [fastSend_chunks_voted (by rw [hv]; simp), (preCast_fields nid s).2.2.2.2.2.2.1]
        exact .inr (.inr ⟨v, idx, pos, c, rfl, hi, hp, by rw [hsc]; exact hc, hcv, rfl⟩)
    · refine .inr (.inr (.inl ⟨b, ?_, (fastSend_fast nid s).2.2.2.1.trans h2, h3⟩))
      rw [(fastSend_fast nid s).2.2.2.2]
      exact h1
    · have hv : (s.fastSend nid).1.fast.vote = some none :=
        (fastSend_fast nid s).2.2.2.1.trans h2
      have hsc : (s.fastSend nid).1.fast.grp.sentChunks = (s.preCast nid).grp.sentChunks := by
        rw [fastSend_chunks_voted (by rw [hv]; simp), (preCast_fields nid s).2.2.2.2.2.2.1]
      refine .inr (.inr (.inr (.inr (.inr (.inr ⟨S, tail, ?_, hv, ?_⟩)))))
      · rw [hsc, (fastSend_fast nid s).2.2.2.2]
        exact h1
      · rw [hsc]
        exact h3
  rcases List.mem_append.1 h with h | h
  · rcases Fast.mem_fix h with ⟨o, h1, h1s, h2⟩ | ⟨v, h1, h2⟩
    · refine .inr (.inr (.inr (.inl ⟨o, ?_, ?_, h2⟩)))
      · rw [(fastSend_fast nid s).2.2.2.2]
        exact h1
      · rw [(fastSend_fast nid s).2.2.2.2]
        exact h1s
    · refine .inr (.inr (.inr (.inr (.inl ⟨v, ?_, h2⟩))))
      rw [(fastSend_fast nid s).2.2.2.2]
      exact h1
  · unfold Fast.sendInput at h
    split at h
    · next v _ hv => exact .inl (.inl ⟨v, Node.pacedAdvertisement_origin hv, List.mem_singleton.1 h⟩)
    · simp at h

variable [ConsensusValSerial] in
/-- A new row and a newly broadcast full state are sent. -/
theorem fastSend_grp_new {nid : ℕ} {s : Node} :
    (∀ b, (s.fastSend nid).1.fast.grp.row = some b →
      s.fast.grp.row = some b ∨ encodeCast b ∈ (s.fastSend nid).2 ∨
        ∃ tail, b.2 = (s.fastSend nid).1.fast.grp.sentChunks.flatten ++ tail ∧
          encodeStreamRow b.1 (s.fastSend nid).1.fast.grp.sentChunks.length tail ∈
            (s.fastSend nid).2) ∧
    ∀ o, (s.fastSend nid).1.fast.grp.state = some o →
      (s.fastSend nid).1.fast.grp.stateSent = true →
      (s.fast.grp.state = some o ∧ s.fast.grp.stateSent = true) ∨ encodeState o ∈ (s.fastSend nid).2 := by
  refine ⟨fun b h => ?_, fun o h hs => ?_⟩
  · rcases fastSend_row h with hold | ⟨hv, -⟩
    · exact .inl hold
    · rw [(fastSend_fast nid s).2.2.2.2] at h
      have h1 := Fast.castVote_new h
      rw [(preCast_fields nid s).2.2.1] at h1
      rcases h1 with h1 | h1 | ⟨tail, h2, h3⟩
      · exact .inl h1
      · exact .inr (.inl (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h1))))
      · have hsc : (s.fastSend nid).1.fast.grp.sentChunks = (s.preCast nid).grp.sentChunks := by
          rw [fastSend_chunks_voted (by rw [hv]; simp), (preCast_fields nid s).2.2.2.2.2.2.1]
        rw [← hsc] at h2 h3
        exact .inr (.inr ⟨tail, h2,
          List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h3))⟩)
  · rw [(fastSend_fast nid s).2.2.2.2] at h hs
    exact (Fast.fix_new h hs).imp id fun h => List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ h)))

variable [ConsensusValSerial] in
/-- A new vote is sent, as a vote, a self-vote, or with the row of the node. -/
theorem fastSend_vote_new {nid : ℕ} {s : Node} {o : Option ConsensusVal}
    (h : (s.fastSend nid).1.fast.vote = some o) :
    s.fast.vote = some o ∨ encodeVote o ∈ (s.fastSend nid).2 ∨
      (∃ v, o = some v ∧ (s.fastSend nid).1.fast.inSent = true ∧ s.ownReference = some v ∧
        encodeVoteOwn ∈ (s.fastSend nid).2) ∨
      (∃ v idx pos c, o = some v ∧ idx < 4 ∧ pos < 8 ∧
        (s.fastSend nid).1.fast.grp.sentChunks[idx]? = some c ∧ c[pos]? = some v ∧
        encodeChunkVote idx pos ∈ (s.fastSend nid).2) ∨
      (o = none ∧ ∃ b, (s.fastSend nid).1.fast.grp.row = some b ∧
        (encodeCast b ∈ (s.fastSend nid).2 ∨
          ∃ tail, b.2 = (s.fastSend nid).1.fast.grp.sentChunks.flatten ++ tail ∧
            encodeStreamRow b.1 (s.fastSend nid).1.fast.grp.sentChunks.length tail ∈
              (s.fastSend nid).2)) := by
  have hv := h
  rw [(fastSend_fast nid s).2.2.2.1] at h
  have hm : ((s.preCast nid).castVote nid s.ownReference s.validVotes (s.troOutputs.lookup 0).isSome).2 ⊆
      (s.fastSend nid).2 := fun _ h =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
  rcases Fast.castVote_vote_new h with h | h | ⟨v, ho, hins, hp, hown⟩ |
      ⟨v, idx, pos, c, ho, hi, hp, hc, hcv, hcvMem⟩ | ⟨h1, b, h2, h3 | ⟨tail, h3, h4⟩⟩
  · exact .inl ((preCast_fields nid s).1.symm.trans h)
  · exact .inr (.inl (hm h))
  · exact .inr (.inr (.inl ⟨v, ho, (fastSend_sent nid s).1.trans hins, hp, hm hown⟩))
  · have hsc : (s.fastSend nid).1.fast.grp.sentChunks = (s.preCast nid).grp.sentChunks := by
      rw [fastSend_chunks_voted (by rw [hv]; simp), (preCast_fields nid s).2.2.2.2.2.2.1]
    exact .inr (.inr (.inr (.inl ⟨v, idx, pos, c, ho, hi, hp, by rw [hsc]; exact hc, hcv, hm hcvMem⟩)))
  · refine .inr (.inr (.inr (.inr ⟨h1, b, ?_, .inl (hm h3)⟩)))
    rw [(fastSend_fast nid s).2.2.2.2]
    exact h2
  · have hsc : (s.fastSend nid).1.fast.grp.sentChunks = (s.preCast nid).grp.sentChunks := by
      rw [fastSend_chunks_voted (by rw [hv]; simp), (preCast_fields nid s).2.2.2.2.2.2.1]
    rw [← hsc] at h3 h4
    refine .inr (.inr (.inr (.inr ⟨h1, b, ?_, .inr ⟨tail, h3, hm h4⟩⟩)))
    rw [(fastSend_fast nid s).2.2.2.2]
    exact h2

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
theorem decodeActivated_input (q : ByteString) : decodeActivated (231 :: q) = none := rfl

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
  | some v => exact decodeActivated_encodeVoteSome v

omit [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
theorem decodeActivated_encodeVoteOwn : decodeActivated encodeVoteOwn = none := rfl

/-- The messages of `J`: a send by an honest node broadcasts `<Activated, r>` for the newly
activated rounds, its input, its ping, its vote and the messages of the group decision and of the lock, and byzantine nodes send
anything. -/
theorem step_sent {st st' : (impl f).State} (h : (impl f).sem.step st st') :
    ∀ msg ∈ st'.1.1.sent, msg ∈ st.1.1.sent ∨ nodeIsByz msg.1 = true ∨
      (∃ r ∈ ((impl f).node st msg.1).activate.2, msg.2 = encodeActivated r ∧
        (impl f).node st' msg.1 = (((impl f).node st msg.1).activate.1.fastSend msg.1).1) ∨
      (∃ v, ((impl f).node st msg.1).advertisement = some v ∧ msg.2 = encodeInput v) ∨
      msg.2 = encodePing ∨
      (∃ o, ((impl f).node st' msg.1).fast.vote = some o ∧
        (msg.2 = encodeVote o ∨
          (∃ v, o = some v ∧ ((impl f).node st' msg.1).ownReference = some v ∧
            msg.2 = encodeVoteOwn) ∨
          (∃ v idx pos c, o = some v ∧ idx < 4 ∧ pos < 8 ∧
            ((impl f).node st' msg.1).fast.grp.sentChunks[idx]? = some c ∧ c[pos]? = some v ∧
            msg.2 = encodeChunkVote idx pos))) ∨
      (∃ v, ((impl f).node st' msg.1).fast.lock.cand = some v ∧ msg.2 = encodeCand v) ∨
      (∃ o, ((impl f).node st' msg.1).fast.lock.mark = some o ∧ msg.2 = encodeMark o) ∨
      (∃ b, ((impl f).node st' msg.1).fast.grp.row = some b ∧
        ((impl f).node st' msg.1).fast.vote = some none ∧ msg.2 = encodeCast b) ∨
      (∃ o, ((impl f).node st' msg.1).fast.grp.state = some o ∧
        ((impl f).node st' msg.1).fast.grp.stateSent = true ∧ msg.2 = encodeState o) ∨
      (∃ v, ((impl f).node st' msg.1).fast.grp.state = some (some v) ∧ msg.2 = encodeAck) ∨
      (∃ idx c, ((impl f).node st' msg.1).fast.grp.sentChunks[idx]? = some c ∧
        msg.2 = encodePreRow idx c) ∨
      ∃ S tail, ((impl f).node st' msg.1).fast.grp.row =
        some (S, ((impl f).node st' msg.1).fast.grp.sentChunks.flatten ++ tail) ∧
        ((impl f).node st' msg.1).fast.vote = some none ∧
        msg.2 = encodeStreamRow S ((impl f).node st' msg.1).fast.grp.sentChunks.length tail := by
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
            · rcases Node.mem_fastSend hp with (⟨v, hv, rfl⟩ | rfl | ⟨o, ho, hvp⟩) |
                (⟨v, hv, rfl⟩ | ⟨o, ho, rfl⟩) | ⟨b, hb, hv, rfl⟩ | ⟨o, ho, hos, rfl⟩ |
                ⟨b, hb, rfl⟩ | ⟨idx, c, hc, rfl⟩ | ⟨S, tail, hr, hv, rfl⟩
              · rw [(Node.activate_eq _).1] at hv
                exact .inr (.inr (.inr (.inl ⟨v, hv, rfl⟩)))
              · exact .inr (.inr (.inr (.inr (.inl rfl))))
              · refine .inr (.inr (.inr (.inr (.inr (.inl ⟨o, ?_, ?_⟩)))))
                · exact (congrArg (fun x : Node => x.fast.vote) hnode).trans ho
                · rcases hvp with rfl | ⟨v, rfl, hpv, rfl⟩ | ⟨v, idx, pos, c, rfl, hi, hpos, hc, hcv, rfl⟩
                  · exact .inl rfl
                  · refine .inr (.inl ⟨v, rfl, ?_, rfl⟩)
                    exact (congrArg (fun x : Node => x.ownReference) hnode).trans hpv
                  · refine .inr (.inr ⟨v, idx, pos, c, rfl, hi, hpos, ?_, hcv, rfl⟩)
                    exact (congrArg (fun x : Node => x.fast.grp.sentChunks[idx]?) hnode).trans hc
              · refine .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨v, ?_, rfl⟩))))))
                exact (congrArg (fun x : Node => x.fast.lock.cand) hnode).trans hv
              · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨o, ?_, rfl⟩)))))))
                exact (congrArg (fun x : Node => x.fast.lock.mark) hnode).trans ho
              · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨b, ?_, ?_, rfl⟩))))))))
                · exact (congrArg (fun x : Node => x.fast.grp.row) hnode).trans hb
                · exact (congrArg (fun x : Node => x.fast.vote) hnode).trans hv
              · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨o, ?_, ?_, rfl⟩)))))))))
                · exact (congrArg (fun x : Node => x.fast.grp.state) hnode).trans ho
                · exact (congrArg (fun x : Node => x.fast.grp.stateSent) hnode).trans hos
              · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨b, ?_, rfl⟩))))))))))
                exact (congrArg (fun x : Node => x.fast.grp.state) hnode).trans hb
              · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨idx, c, ?_, rfl⟩)))))))))))
                exact (congrArg (fun x : Node => x.fast.grp.sentChunks[idx]?) hnode).trans hc
              · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨S, tail, ?_, ?_, ?_⟩)))))))))))
                · exact (congrArg (fun x : Node => x.fast.grp.row) hnode).trans
                    (hr.trans (congrArg (fun cs : List (List ConsensusVal) => some (S, cs.flatten ++ tail))
                      (congrArg (fun x : Node => x.fast.grp.sentChunks) hnode).symm))
                · exact (congrArg (fun x : Node => x.fast.vote) hnode).trans hv
                · rw [congrArg (fun x : Node => x.fast.grp.sentChunks) hnode]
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

theorem step_sentChunks_mono {st st' : (impl f).State} (hstep : (impl f).sem.step st st')
    {n idx : ℕ} {c : List ConsensusVal}
    (h : ((impl f).node st n).fast.grp.sentChunks[idx]? = some c) :
    ((impl f).node st' n).fast.grp.sentChunks[idx]? = some c := by
  rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, -, e1⟩⟩
  · rw [e1]; exact h
  · rw [e1]
    rcases Node.fastSend_chunks n ((impl f).node st n) with he | ⟨c', -, -, he, -⟩
    · rw [he]; exact h
    · rw [he, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h
  · rw [e1]
    rcases Node.handleMsg_grp msg ((impl f).node st n) with e2 | ⟨b, -, e2⟩ |
        ⟨S, nc, tail, -, e2⟩ | ⟨idx', vals, -, e2⟩ | ⟨-, e2⟩ | ⟨q, v, -, -, e2⟩ | ⟨-, e2⟩ <;>
      rw [e2]
    · exact h
    · rw [((Group.recv_fields _ _).1 _).2.2.2.1]; exact h
    · rw [(Group.recvStreamRow_fields _ _ _ _ _).2.2.2.1]; exact h
    · rw [(Group.recvChunk_fields _ _ _ _).2.2.2.1]; exact h
    · rw [((Group.recv_fields _ _).2.1 _).2.2.2.1]; exact h
    · rw [((Group.recv_fields _ _).2.1 _).2.2.2.1]; exact h
    · rw [((Group.recv_fields _ _).2.2).2.2.2.1]; exact h

/-- Authenticated inputs from honest senders are locally validated advertisements. Votes from honest
senders match their local votes (or compact self-votes / chunk-referenced votes), one input is
recorded for each sender, and buffered self-votes and chunk-referenced votes materialize once their
input or chunk arrives. -/
structure FastInv (st : (impl f).State) : Prop where
  sent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ q, msg.2 = 231 :: q →
    ∃ v, ((impl f).node st msg.1).AdvertisementOrigin v ∧ q = ConsensusValSerial.encode v
  recv : ∀ n, ∀ e ∈ ((impl f).node st n).fast.inMsgs, nodeIsByz e.1 = false →
    ((impl f).node st e.1).AdvertisementOrigin e.2
  blankSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → msg.2 = [233] →
    ((impl f).node st msg.1).fast.vote = some none
  voteSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ v,
    decodeVoteSome msg.2 = some v → ((impl f).node st msg.1).fast.vote = some (some v)
  ownVoteSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → msg.2 = [235] →
    ∃ v, ((impl f).node st msg.1).ownReference = some v ∧
      ((impl f).node st msg.1).fast.vote = some (some v)
  ownVoteRecv : ∀ n, ∀ src ∈ ((impl f).node st n).fast.ownVoteMsgs, nodeIsByz src = false →
    ∃ v, ((impl f).node st src).ownReference = some v ∧
      ((impl f).node st src).fast.vote = some (some v)
  ownVoteResolved : ∀ n, ((impl f).node st n).fast.OwnVoteResolved
  chunkSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ idx c,
    decodePreRow msg.2 = some (idx, c) →
    ((impl f).node st msg.1).fast.grp.sentChunks[idx]? = some c
  chunkRecv : ∀ n, ∀ e ∈ ((impl f).node st n).fast.grp.chunkMsgs, nodeIsByz e.1.1 = false →
    ((impl f).node st e.1.1).fast.grp.sentChunks[e.1.2]? = some e.2
  chunkVoteSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ idx pos,
    decodeChunkVote msg.2 = some (idx, pos) →
    ∃ c v, ((impl f).node st msg.1).fast.grp.sentChunks[idx]? = some c ∧ c[pos]? = some v ∧
      ((impl f).node st msg.1).fast.vote = some (some v)
  chunkVoteRecv : ∀ n, ∀ e ∈ ((impl f).node st n).fast.chunkVoteMsgs, nodeIsByz e.1 = false →
    ∃ c v, ((impl f).node st e.1).fast.grp.sentChunks[e.2.1]? = some c ∧ c[e.2.2]? = some v ∧
      ((impl f).node st e.1).fast.vote = some (some v)
  chunkVoteResolved : ∀ n, ((impl f).node st n).fast.ChunkVoteResolved
  castSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ b,
    decodeRow participants.length msg.2 = some b →
    ((impl f).node st msg.1).fast.vote = some none
  streamCastSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ S nc tail,
    decodeStreamRow participants.length msg.2 = some (S, nc, tail) →
    ((impl f).node st msg.1).fast.vote = some none
  voteRecv : ∀ n, ∀ e ∈ ((impl f).node st n).fast.voteMsgs, nodeIsByz e.1 = false →
    ((impl f).node st e.1).fast.vote = some e.2
  vote : ∀ n v, ((impl f).node st n).fast.vote = some (some v) →
    n ∈ participants ∧ v ∈ ((impl f).node st n).validVotes ∧ FastProposed f st v
  nodup : ∀ n, (((impl f).node st n).fast.inMsgs.map Prod.fst).Nodup

theorem das_fastInv {st : (impl f).State} (hval : (impl f).sem.ValidState st) : FastInv st := by
  induction hval with
  | init =>
    refine ⟨fun msg hm => ?_, fun n e h => ?_, fun msg hm => ?_, fun msg hm => ?_,
      fun msg hm => ?_, fun n src h => ?_, fun n src h => ?_,
      fun msg hm => ?_, fun n e h => ?_, fun msg hm => ?_, fun n e h => ?_,
      fun n src idx pos c h => ?_,
      fun msg hm => ?_, fun msg hm => ?_, fun n e h => ?_, fun n v h => ?_, fun n => ?_⟩
    case refine_17 => simp [node_init, Node.init]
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
      fun msg hm hh v hv => ?_, fun msg hm hh hq => ?_, fun n src h hh => ?_, fun n => ?_,
      fun msg hm hh idx c hc => ?_, fun n e h hh => ?_,
      fun msg hm hh idx pos hcv => ?_, fun n e h hh => ?_, fun n => ?_,
      fun msg hm hh c hc => ?_, fun msg hm hh S nc tail hsr => ?_,
      fun n e h hh => ?_, fun n v h => ?_, fun n => ?_⟩
    -- 1. sent
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, hv, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ | ⟨o, -, -, he⟩ | ⟨b, -, he⟩ |
          ⟨idx, c, -, he⟩ | ⟨S, tail, -, -, he⟩
      · obtain ⟨v, h1, h2⟩ := ih.sent msg hm hh q hq
        exact ⟨v, had _ _ h1, h2⟩
      · rw [hh] at hb
        cases hb
      · rw [hq] at he
        simp [encodeActivated] at he
      · rw [hq] at he
        simp only [encodeInput, List.cons.injEq, true_and] at he
        exact ⟨v, had _ _ (Node.advertisement_origin hv), he⟩
      · rw [hq] at he
        simp [encodePing] at he
      · rw [hq] at he
        rcases he with he | ⟨w, -, -, he⟩ | ⟨w, idx, pos, c, -, hi, hp, -, -, he⟩
        · cases o with
          | none => simp [encodeVote] at he
          | some w => exact absurd he.symm (encodeVoteSome_ne_cons w (by decide) (by decide))
        · simp [encodeVoteOwn] at he
        · exact absurd he.symm (encodeChunkVote_ne_cons hi hp (by decide))
      · rw [hq] at he
        simp [encodeCand] at he
      · rw [hq] at he
        cases o <;> simp [encodeMark] at he
      · rw [hq] at he
        exact absurd he.symm (encodeRow_ne_cons b (by decide))
      · rw [hq] at he
        cases o <;> simp [encodeState] at he
      · rw [hq] at he
        simp [encodeAck] at he
      · rw [hq] at he
        simp only [encodePreRow] at he
        split_ifs at he <;> simp at he
      · rw [hq] at he
        exact absurd he.symm (encodeStreamRow_ne_cons S _ tail (by decide))
    -- 2. recv
    · have hold : e ∈ ((impl f).node st n).fast.inMsgs →
          ((impl f).node st' e.1).AdvertisementOrigin e.2 := fun h => had _ _ (ih.recv n e h hh)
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
          exact (Option.some.inj hd) ▸ had _ _ h1
    -- 3. blankSent
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, hv, he⟩ | he |
          ⟨o, ho, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ | ⟨o, -, -, he⟩ | ⟨b, -, he⟩ |
          ⟨idx, c, -, he⟩ | ⟨S, tail, -, -, he⟩
      · exact step_vote_mono hstep (ih.blankSent msg hm hh hq)
      · rw [hh] at hb
        cases hb
      · rw [hq] at he
        simp [encodeActivated] at he
      · rw [hq] at he
        simp [encodeInput] at he
      · rw [hq] at he
        simp [encodePing] at he
      · rw [hq] at he
        rcases he with he | ⟨w, -, -, he⟩ | ⟨w, idx, pos, c, -, hi, hp, -, -, he⟩
        · cases o with
          | none => exact ho
          | some w => exact absurd he.symm (encodeVoteSome_ne_cons w (by decide) (by decide))
        · simp [encodeVoteOwn] at he
        · exact absurd he.symm (encodeChunkVote_ne_cons hi hp (by decide))
      · rw [hq] at he
        simp [encodeCand] at he
      · rw [hq] at he
        cases o <;> simp [encodeMark] at he
      · rw [hq] at he
        exact absurd he.symm (encodeRow_ne_cons b (by decide))
      · rw [hq] at he
        cases o <;> simp [encodeState] at he
      · rw [hq] at he
        simp [encodeAck] at he
      · rw [hq] at he
        simp only [encodePreRow] at he
        split_ifs at he <;> simp at he
      · rw [hq] at he
        exact absurd he.symm (encodeStreamRow_ne_cons S _ tail (by decide))
    -- 4. voteSent
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨w, -, he⟩ | he |
          ⟨o, ho, he⟩ | ⟨w, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ | ⟨o, -, -, he⟩ | ⟨b, -, he⟩ |
          ⟨idx, c, -, he⟩ | ⟨S, tail, -, -, he⟩
      · exact step_vote_mono hstep (ih.voteSent msg hm hh v hv)
      · rw [hh] at hb
        cases hb
      · rw [he] at hv
        simp [encodeActivated, decodeVoteSome] at hv
      · rw [he] at hv
        simp [encodeInput, decodeVoteSome] at hv
      · rw [he] at hv
        simp [encodePing, decodeVoteSome] at hv
      · rcases he with he | ⟨w, -, -, he⟩ | ⟨w, idx, pos, c, -, hi, hp, -, -, he⟩
        · rw [he] at hv
          cases o with
          | none => simp [encodeVote, decodeVoteSome] at hv
          | some w =>
            rw [encodeVote, decodeVoteSome_encodeVoteSome] at hv
            cases hv
            exact ho
        · rw [he] at hv
          simp [encodeVoteOwn, decodeVoteSome] at hv
        · rw [he, decodeVoteSome_encodeChunkVote hi hp] at hv
          cases hv
      · rw [he] at hv
        simp [encodeCand, decodeVoteSome] at hv
      · rw [he] at hv
        cases o <;> simp [encodeMark, decodeVoteSome] at hv
      · rw [he, encodeCast, decodeVoteSome_encodeRow] at hv
        cases hv
      · rw [he] at hv
        cases o <;> simp [encodeState, decodeVoteSome] at hv
      · rw [he] at hv
        simp [encodeAck, decodeVoteSome] at hv
      · rw [he, decodeVoteSome_encodePreRow] at hv
        cases hv
      · rw [he, decodeVoteSome_encodeStreamRow] at hv
        cases hv
    -- 5. ownVoteSent
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, ho, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ | ⟨o, -, -, he⟩ | ⟨b, -, he⟩ |
          ⟨idx, c, -, he⟩ | ⟨S, tail, -, -, he⟩
      · obtain ⟨v, h1, h2⟩ := ih.ownVoteSent msg hm hh hq
        exact ⟨v, das_ownReference_mono (.single hstep) _ h1, step_vote_mono hstep h2⟩
      · rw [hh] at hb
        cases hb
      · rw [hq] at he
        simp [encodeActivated] at he
      · rw [hq] at he
        simp [encodeInput] at he
      · rw [hq] at he
        simp [encodePing] at he
      · rw [hq] at he
        rcases he with he | ⟨v, rfl, hp, -⟩ | ⟨w, idx, pos, c, -, hi, hp, -, -, he⟩
        · cases o with
          | none => simp [encodeVote] at he
          | some w => exact absurd he.symm (encodeVoteSome_ne_cons w (by decide) (by decide))
        · exact ⟨v, hp, ho⟩
        · exact absurd he.symm (encodeChunkVote_ne_cons hi hp (by decide))
      · rw [hq] at he
        simp [encodeCand] at he
      · rw [hq] at he
        cases o <;> simp [encodeMark] at he
      · rw [hq] at he
        exact absurd he.symm (encodeRow_ne_cons b (by decide))
      · rw [hq] at he
        cases o <;> simp [encodeState] at he
      · rw [hq] at he
        simp [encodeAck] at he
      · rw [hq] at he
        simp only [encodePreRow] at he
        split_ifs at he <;> simp at he
      · rw [hq] at he
        exact absurd he.symm (encodeStreamRow_ne_cons S _ tail (by decide))
    -- 6. ownVoteRecv
    · have hold : src ∈ ((impl f).node st n).fast.ownVoteMsgs →
          ∃ v, ((impl f).node st' src).ownReference = some v ∧
            ((impl f).node st' src).fast.vote = some (some v) := fun h => by
        obtain ⟨v, h1, h2⟩ := ih.ownVoteRecv n src h hh
        exact ⟨v, das_ownReference_mono (.single hstep) _ h1, step_vote_mono hstep h2⟩
      rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h
        exact hold h
      · rw [e1, Node.fastSend_ownVoteMsgs] at h
        exact hold h
      · rw [e1] at h
        rcases Node.handleMsg_ownVoteMsgs h with h | rfl
        · exact hold h
        · obtain ⟨v, h1, h2⟩ := ih.ownVoteSent _ hm hh rfl
          exact ⟨v, das_ownReference_mono (.single hstep) _ h1, step_vote_mono hstep h2⟩
    -- 7. ownVoteResolved
    · rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, -, e1⟩⟩
      · rw [e1]
        exact ih.ownVoteResolved n
      · rw [e1]
        intro j hj ⟨w, hw⟩
        rw [Node.fastSend_ownVoteMsgs] at hj
        rw [(Node.fastSend_fast _ _).1] at hw
        rw [(Node.fastSend_fast _ _).2.1]
        exact ih.ownVoteResolved n j hj ⟨w, hw⟩
      · rw [e1]
        exact Node.handleMsg_ownVoteResolved msg (ih.ownVoteResolved n)
    -- 7b. chunkSent
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ | ⟨o, -, -, he⟩ | ⟨b, -, he⟩ |
          ⟨idx', c', hc', he⟩ | ⟨S, tail, -, -, he⟩
      · exact step_sentChunks_mono hstep (ih.chunkSent msg hm hh idx c hc)
      · rw [hh] at hb; cases hb
      · rw [he] at hc; simp [encodeActivated, decodePreRow] at hc
      · rw [he] at hc; simp [encodeInput, decodePreRow] at hc
      · rw [he] at hc; simp [encodePing, decodePreRow] at hc
      · rcases he with he | ⟨w, -, -, he⟩ | ⟨w, idx', pos', c', -, hi, hp, -, -, he⟩
        · rw [he] at hc
          cases o with
          | none => simp [encodeVote, decodePreRow] at hc
          | some w => rw [encodeVote, decodePreRow_encodeVoteSome] at hc; cases hc
        · rw [he] at hc; simp [encodeVoteOwn, decodePreRow] at hc
        · rw [he, decodePreRow_encodeChunkVote hi hp] at hc; cases hc
      · rw [he] at hc; simp [encodeCand, decodePreRow] at hc
      · rw [he] at hc; cases o <;> simp [encodeMark, decodePreRow] at hc
      · rw [he, encodeCast, decodePreRow_encodeRow] at hc; cases hc
      · rw [he] at hc; cases o <;> simp [encodeState, decodePreRow] at hc
      · rw [he] at hc; simp [encodeAck, decodePreRow] at hc
      · rw [he, decodePreRow_encodePreRow] at hc; cases hc; exact hc'
      · rw [he, decodePreRow_encodeStreamRow] at hc; cases hc
    -- 7c. chunkRecv
    · have hold : e ∈ ((impl f).node st n).fast.grp.chunkMsgs →
          ((impl f).node st' e.1.1).fast.grp.sentChunks[e.1.2]? = some e.2 := fun h =>
        step_sentChunks_mono hstep (ih.chunkRecv n e h hh)
      rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · rw [e1, (Node.fastSend_fast _ _).2.2.2.2] at h; exact hold h
      · rw [e1] at h
        rcases Node.handleMsg_grp msg ((impl f).node st n) with e2 | ⟨b, -, e2⟩ |
            ⟨S, nc, tail, -, e2⟩ | ⟨idx, vals, hd, e2⟩ | ⟨-, e2⟩ | ⟨q, v, -, -, e2⟩ | ⟨-, e2⟩ <;>
          rw [e2] at h
        · exact hold h
        · rw [((Group.recv_fields _ _).1 _).2.2.2.2.2.2.1] at h; exact hold h
        · rw [(Group.recvStreamRow_fields _ _ _ _ _).2.2.2.2.2.2.1] at h; exact hold h
        · rcases (Group.recvChunk_fields _ _ _ _).2.2.2.2.2.2.2.2.2.1 _ h with h | rfl
          · exact hold h
          · exact step_sentChunks_mono hstep (ih.chunkSent msg hm hh idx vals hd)
        · rw [((Group.recv_fields _ _).2.1 _).2.2.2.2.2.2.1] at h; exact hold h
        · rw [((Group.recv_fields _ _).2.1 _).2.2.2.2.2.2.1] at h; exact hold h
        · rw [((Group.recv_fields _ _).2.2).2.2.2.2.2.2.1] at h; exact hold h
    -- 7d. chunkVoteSent
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, ho, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ | ⟨o, -, -, he⟩ | ⟨b, -, he⟩ |
          ⟨idx', c', -, he⟩ | ⟨S, tail, -, -, he⟩
      · obtain ⟨c, v, h1, h2, h3⟩ := ih.chunkVoteSent msg hm hh idx pos hcv
        exact ⟨c, v, step_sentChunks_mono hstep h1, h2, step_vote_mono hstep h3⟩
      · rw [hh] at hb; cases hb
      · rw [he] at hcv; unfold encodeActivated at hcv; rw [decodeChunkVote_of_ge (by decide)] at hcv; cases hcv
      · rw [he] at hcv; unfold encodeInput at hcv; rw [decodeChunkVote_of_ge (by decide)] at hcv; cases hcv
      · rw [he] at hcv; simp [encodePing, decodeChunkVote] at hcv
      · rcases he with he | ⟨w, -, -, he⟩ | ⟨w, idx', pos', c', rfl, hi, hp, hc', hcv', he⟩
        · rw [he] at hcv
          cases o with
          | none => simp [encodeVote, decodeChunkVote] at hcv
          | some w => rw [encodeVote, decodeChunkVote_encodeVoteSome] at hcv; cases hcv
        · rw [he] at hcv; simp [encodeVoteOwn, decodeChunkVote] at hcv
        · rw [he, decodeChunkVote_encodeChunkVote hi hp] at hcv
          cases hcv
          exact ⟨c', w, hc', hcv', ho⟩
      · rw [he] at hcv; unfold encodeCand at hcv; rw [decodeChunkVote_of_ge (by decide)] at hcv; cases hcv
      · rw [he] at hcv
        cases o with
        | none => simp [encodeMark, decodeChunkVote] at hcv
        | some w => unfold encodeMark at hcv; rw [decodeChunkVote_of_ge (by decide)] at hcv; cases hcv
      · rw [he, encodeCast, decodeChunkVote_encodeRow] at hcv; cases hcv
      · rw [he] at hcv
        cases o with
        | none => simp [encodeState, decodeChunkVote] at hcv
        | some w => unfold encodeState at hcv; rw [decodeChunkVote_of_ge (by decide)] at hcv; cases hcv
      · rw [he] at hcv; simp [encodeAck, decodeChunkVote] at hcv
      · rw [he, decodeChunkVote_encodePreRow] at hcv; cases hcv
      · rw [he, decodeChunkVote_encodeStreamRow] at hcv; cases hcv
    -- 7e. chunkVoteRecv
    · have hold : e ∈ ((impl f).node st n).fast.chunkVoteMsgs →
          ∃ c v, ((impl f).node st' e.1).fast.grp.sentChunks[e.2.1]? = some c ∧ c[e.2.2]? = some v ∧
            ((impl f).node st' e.1).fast.vote = some (some v) := fun h => by
        obtain ⟨c, v, h1, h2, h3⟩ := ih.chunkVoteRecv n e h hh
        exact ⟨c, v, step_sentChunks_mono hstep h1, h2, step_vote_mono hstep h3⟩
      rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · rw [e1, Node.fastSend_chunkVoteMsgs] at h; exact hold h
      · rw [e1] at h
        rcases Node.handleMsg_chunkVoteMsgs h with h | ⟨hsrc, hd⟩
        · exact hold h
        · obtain ⟨c, v, h1, h2, h3⟩ := ih.chunkVoteSent _ hm (hsrc ▸ hh) e.2.1 e.2.2 hd
          rw [hsrc] at h1 h3
          exact ⟨c, v, step_sentChunks_mono hstep h1, h2, step_vote_mono hstep h3⟩
    -- 7f. chunkVoteResolved
    · rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, -, e1⟩⟩
      · rw [e1]; exact ih.chunkVoteResolved n
      · rw [e1]
        intro j idx pos c hj hch hlt
        rw [Node.fastSend_chunkVoteMsgs] at hj
        rw [(Node.fastSend_fast _ _).2.1]
        have hch' : ((impl f).node st n).fast.grp.chunkOf j idx = some c := by
          unfold Group.chunkOf at hch ⊢
          rw [(Node.fastSend_fast _ _).2.2.2.2] at hch
          exact hch
        exact ih.chunkVoteResolved n j idx pos c hj hch' hlt
      · rw [e1]; exact Node.handleMsg_chunkVoteResolved msg (ih.chunkVoteResolved n)
    -- 8. castSent
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, hv, he⟩ | he |
          ⟨o, ho, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, hv, he⟩ | ⟨o, -, -, he⟩ | ⟨b, -, he⟩ |
          ⟨idx, c, -, he⟩ | ⟨S, tail, -, -, he⟩
      · exact step_vote_mono hstep (ih.castSent msg hm hh c hc)
      · rw [hh] at hb
        cases hb
      · rw [he] at hc
        simp [encodeActivated, decodeRow] at hc
      · rw [he] at hc
        simp [encodeInput, decodeRow] at hc
      · rw [he] at hc
        simp [encodePing, decodeRow] at hc
      · rcases he with he | ⟨w, -, -, he⟩ | ⟨w, idx, pos, c, -, hi, hp, -, -, he⟩
        · rw [he] at hc
          cases o with
          | none => simp [encodeVote, decodeRow] at hc
          | some w => rw [encodeVote, decodeRow_encodeVoteSome] at hc; cases hc
        · rw [he] at hc
          simp [encodeVoteOwn, decodeRow] at hc
        · rw [he, decodeRow_encodeChunkVote _ hi hp] at hc
          cases hc
      · rw [he] at hc
        simp [encodeCand, decodeRow] at hc
      · rw [he] at hc
        cases o <;> simp [encodeMark, decodeRow] at hc
      · exact hv
      · rw [he] at hc
        cases o <;> simp [encodeState, decodeRow] at hc
      · rw [he] at hc
        simp [encodeAck, decodeRow] at hc
      · rw [he, decodeRow_encodePreRow] at hc
        cases hc
      · rw [he, decodeRow_encodeStreamRow] at hc
        cases hc
    -- 9. streamCastSent
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, hv, he⟩ | he |
          ⟨o, ho, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ | ⟨o, -, -, he⟩ | ⟨b, -, he⟩ |
          ⟨idx, c, -, he⟩ | ⟨S', tail', -, hv, he⟩
      · exact step_vote_mono hstep (ih.streamCastSent msg hm hh S nc tail hsr)
      · rw [hh] at hb
        cases hb
      · rw [he] at hsr
        simp [encodeActivated, decodeStreamRow] at hsr
      · rw [he] at hsr
        simp [encodeInput, decodeStreamRow] at hsr
      · rw [he] at hsr
        simp [encodePing, decodeStreamRow] at hsr
      · rcases he with he | ⟨w, -, -, he⟩ | ⟨w, idx, pos, c, -, hi, hp, -, -, he⟩
        · rw [he] at hsr
          cases o with
          | none => simp [encodeVote, decodeStreamRow] at hsr
          | some w => rw [encodeVote, decodeStreamRow_encodeVoteSome] at hsr; cases hsr
        · rw [he] at hsr
          simp [encodeVoteOwn, decodeStreamRow] at hsr
        · rw [he, decodeStreamRow_encodeChunkVote _ hi hp] at hsr
          cases hsr
      · rw [he] at hsr
        simp [encodeCand, decodeStreamRow] at hsr
      · rw [he] at hsr
        cases o <;> simp [encodeMark, decodeStreamRow] at hsr
      · rw [he, encodeCast, decodeStreamRow_encodeRow] at hsr
        cases hsr
      · rw [he] at hsr
        cases o <;> simp [encodeState, decodeStreamRow] at hsr
      · rw [he] at hsr
        simp [encodeAck, decodeStreamRow] at hsr
      · rw [he, decodeStreamRow_encodePreRow] at hsr
        cases hsr
      · exact hv
    -- 10. voteRecv
    · have hold : e ∈ ((impl f).node st n).fast.voteMsgs →
          ((impl f).node st' e.1).fast.vote = some e.2 := fun h =>
        step_vote_mono hstep (ih.voteRecv n e h hh)
      rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h
        exact hold h
      · rw [e1, (Node.fastSend_fast _ _).2.1] at h
        exact hold h
      · rw [e1] at h
        rcases Node.handleMsg_voteMsgs h with h | ⟨rfl, hd⟩ | ⟨v, hsrc, hd, hv⟩ |
            ⟨b, hsrc, hdec, hd⟩ | ⟨S, nc, tail, hsrc, hdec, hd⟩ |
            ⟨q, v, rfl, hd, hown, hv⟩ | ⟨v, rfl, hinM, hv⟩ |
            ⟨idx, pos, c, v, hsrc, hdec, hch, hpos, hv⟩ |
            ⟨idx, vals, pos, c, v, hsrc, hdec, hcv, hch, hpos, hv⟩
        · exact hold h
        · rw [hd]
          exact step_vote_mono hstep (ih.blankSent _ hm hh rfl)
        · rw [hv, ← hsrc]
          exact step_vote_mono hstep (ih.voteSent msg hm (hsrc ▸ hh) v hd)
        · rw [hd, ← hsrc]
          exact step_vote_mono hstep (ih.castSent msg hm (hsrc ▸ hh) b hdec)
        · rw [hd, ← hsrc]
          exact step_vote_mono hstep (ih.streamCastSent msg hm (hsrc ▸ hh) S nc tail hdec)
        · obtain ⟨w, h1, rfl⟩ := ih.sent _ hm hh q rfl
          rw [ConsensusValSerial.decode_encode] at hd
          cases hd
          obtain ⟨u, h2, h3⟩ := ih.ownVoteRecv n _ hown hh
          cases Node.ownReference_agrees h2 h1
          rw [hv]
          exact step_vote_mono hstep h3
        · have h1 := ih.recv n _ hinM hh
          obtain ⟨u, h2, h3⟩ := ih.ownVoteSent _ hm hh rfl
          cases Node.ownReference_agrees h2 h1
          rw [hv]
          exact step_vote_mono hstep h3
        · obtain ⟨c0, w, h1, h2, h3⟩ := ih.chunkVoteSent msg hm (hsrc ▸ hh) idx pos hdec
          have h4 := ih.chunkRecv n _ (Group.chunkOf_mem hch) hh
          rw [hsrc] at h1 h3
          rw [h4] at h1
          cases h1
          rw [hpos] at h2
          cases h2
          rw [hv]
          exact step_vote_mono hstep h3
        · obtain ⟨c0, w, h1, h2, h3⟩ := ih.chunkVoteRecv n _ hcv hh
          have hmem := Group.chunkOf_mem hch
          have h4 : ((impl f).node st e.1).fast.grp.sentChunks[idx]? = some c := by
            rcases (Group.recvChunk_fields _ _ _ _).2.2.2.2.2.2.2.2.2.1 _ hmem with hm0 | heq
            · exact ih.chunkRecv n _ hm0 hh
            · cases heq
              exact hsrc ▸ ih.chunkSent msg hm (hsrc ▸ hh) idx vals hdec
          rw [h4] at h1
          cases h1
          rw [hpos] at h2
          cases h2
          rw [hv]
          exact step_vote_mono hstep h3
    -- 11. vote
    · rcases step_vote_new hstep h with h | ⟨h1, -, -, h2, h3⟩
      · obtain ⟨h1, h2, h3⟩ := ih.vote n v h
        exact ⟨h1, hvm n h2, hfp v h3⟩
      · exact ⟨h1, hvm n h2, hin n v h3⟩
    -- 12. nodup
    · rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1]
        exact ih.nodup n
      · rw [e1, (Node.fastSend_fast _ _).1]
        exact ih.nodup n
      · rw [e1]
        exact (Node.handleMsg_msgs msg _).2.2 (ih.nodup n)

/-! ### The group decision -/

/-- The state of the group decision of a node changes only by deliveries and sends. -/
theorem step_grp {st st' : (impl f).State} (hstep : (impl f).sem.step st st') (n : ℕ) :
    ((impl f).node st' n).fast.grp = ((impl f).node st n).fast.grp ∨ (n ∈ participants ∧
      (((impl f).node st' n).fast = (((impl f).node st n).fastSend n).1.fast ∨
        ∃ msg ∈ st.1.1.sent, (impl f).node st' n = ((impl f).node st n).handleMsg msg)) :=
  (step_fast hstep n).imp (fun h => by rw [h]) id

/-- The reports of the honest members of the group of `b` certify its value: each has voted for it or cast a
row for the group, each honest full reporter includes `b.2` in its list, and every honest pair of reporters
chooses the same full value `b.2`. -/
structure Certified (st : (impl f).State) (b : Ballot) : Prop where
  report : ∀ j ∈ b.1, nodeIsByz j = false → ((impl f).node st j).fast.vote = some (some b.2) ∨
    ∃ L, ((impl f).node st j).fast.grp.row = some (b.1, L)
  keep : ∀ j ∈ rowKeep b.1, nodeIsByz j = false → ((impl f).node st j).fast.vote = some (some b.2) ∨
    ∃ L, ((impl f).node st j).fast.grp.row = some (b.1, L) ∧ (compactReporter b.1 j = false → b.2 ∈ L)
  pair : ∀ j ∈ rowKeep b.1, ∀ k ∈ rowKeep b.1, j ≠ k → nodeIsByz j = false → nodeIsByz k = false →
    ∀ L K, ((impl f).node st j).fast.grp.row = some (b.1, L) →
      ((impl f).node st k).fast.grp.row = some (b.1, K) → pairChoice b.1 j L k K = some b.2

/-- Preserve the authenticated reports underlying a mixed certificate, even after
the observer has received additional rows. -/
structure HybridCertified (st : (impl f).State) (b : Ballot) (F : Fast) : Prop where
  checked : F.hybridCertifies b.1 b.2 = true
  voter : ∀ j ∈ F.voters (isVoteFor b.2), nodeIsByz j = false →
    ((impl f).node st j).fast.vote = some (some b.2)
  row : ∀ j L, (j, (b.1,L)) ∈ F.grp.rowMsgs → nodeIsByz j = false →
    ((impl f).node st j).fast.grp.row = some (b.1,L)

def CommitEvidence (st : (impl f).State) (b : Ballot) : Prop :=
  Certified st b ∨ ∃ F, HybridCertified st b F

/-- Invariants of the group decision. Honest nodes send their row and their state, and the recorded
rows and states of honest nodes are theirs. A row goes with a blank vote. A full reporter's values are valid votes and
have been proposed, since it is only cast if `1 ≤ f`. A node commits only to the value certified by the
members of a group, a quorum with the node. -/
structure GroupInv (st : (impl f).State) : Prop where
  rowSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ c,
    decodeRow participants.length msg.2 = some c →
    ∃ b, ((impl f).node st msg.1).fast.grp.row = some b ∧ msg.2 = encodeRow b
  rowRecv : ∀ n, ∀ e ∈ ((impl f).node st n).fast.grp.rowMsgs, nodeIsByz e.1 = false →
    ((impl f).node st e.1).fast.grp.row = some e.2
  noneSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → msg.2 = [242] →
    ((impl f).node st msg.1).fast.grp.state = some none
  stateSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ q, msg.2 = 243 :: q →
    ∃ v, ((impl f).node st msg.1).fast.grp.state = some (some v) ∧
      ((impl f).node st msg.1).fast.grp.stateSent = true ∧ q = ConsensusValSerial.encode v
  stateRecv : ∀ n, ∀ e ∈ ((impl f).node st n).fast.grp.stateMsgs, nodeIsByz e.1 = false →
    ((impl f).node st e.1).fast.grp.state = some e.2
  ackSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → msg.2 = [] →
    ∃ v, ((impl f).node st msg.1).fast.grp.state = some (some v)
  ackRecv : ∀ n, ∀ src ∈ ((impl f).node st n).fast.grp.ackMsgs, nodeIsByz src = false →
    ∃ v, ((impl f).node st src).fast.grp.state = some (some v)
  noneStateSent : ∀ n, ((impl f).node st n).fast.grp.state = some none →
    ((impl f).node st n).fast.grp.stateSent = true
  row : ∀ n b, ((impl f).node st n).fast.grp.row = some b →
    ((impl f).node st n).fast.vote = some none ∧ b.1.length ≤ participants.length ∧
      n ∈ participants ∧ b.1 ⊆ participants ∧ (compactReporter b.1 n = false → b.2 ⊆ ((impl f).node st n).validVotes) ∧ 1 ≤ f
  rowLen : ∀ n, ∀ e ∈ ((impl f).node st n).fast.grp.rowMsgs, e.2.1.length ≤ participants.length
  commit : ∀ n v, ((impl f).node st n).fast.grp.state = some (some v) →
    n ∈ participants ∧ ∃ S, IsQuorum S ∧ CommitEvidence st (S, v)
  chunksValid : ∀ n, ∀ c ∈ ((impl f).node st n).fast.grp.sentChunks,
    c ⊆ ((impl f).node st n).validVotes
  chunkSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ idx c,
    decodePreRow msg.2 = some (idx, c) →
    ((impl f).node st msg.1).fast.grp.sentChunks[idx]? = some c
  chunkRecv : ∀ n, ∀ e ∈ ((impl f).node st n).fast.grp.chunkMsgs, nodeIsByz e.1.1 = false →
    ((impl f).node st e.1.1).fast.grp.sentChunks[e.1.2]? = some e.2
  streamRowSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ S nc tail,
    decodeStreamRow participants.length msg.2 = some (S, nc, tail) →
    ((impl f).node st msg.1).fast.grp.row =
      some (S, ((impl f).node st msg.1).fast.grp.sentChunks.flatten ++ tail) ∧
      nc = ((impl f).node st msg.1).fast.grp.sentChunks.length
  streamRowRecv : ∀ n, ∀ e ∈ ((impl f).node st n).fast.grp.streamRows, nodeIsByz e.1 = false →
    ((impl f).node st e.1).fast.grp.row =
      some (e.2.1, ((impl f).node st e.1).fast.grp.sentChunks.flatten ++ e.2.2.2) ∧
      e.2.2.1 = ((impl f).node st e.1).fast.grp.sentChunks.length
  streamRowLen : ∀ n, ∀ e ∈ ((impl f).node st n).fast.grp.streamRows,
    e.2.1.length ≤ participants.length
  streamRowsNodup : ∀ n, (((impl f).node st n).fast.grp.streamRows.map Prod.fst).Nodup
  assembled : ∀ n, ((impl f).node st n).fast.grp.Assembled

/-- The row, the state, the pre-row chunks, and the recorded messages of a node are kept. -/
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
    (∀ (idx : ℕ) (c : List ConsensusVal), ((impl f).node st n).fast.grp.sentChunks[idx]? = some c →
      ((impl f).node st' n).fast.grp.sentChunks[idx]? = some c) ∧
    ((impl f).node st n).fast.grp.chunkMsgs ⊆ ((impl f).node st' n).fast.grp.chunkMsgs ∧
    ((impl f).node st n).fast.grp.streamRows ⊆ ((impl f).node st' n).fast.grp.streamRows ∧
    (((impl f).node st n).fast.vote ≠ none →
      ((impl f).node st' n).fast.grp.sentChunks = ((impl f).node st n).fast.grp.sentChunks) := by
  rcases step_grp hstep n with e1 | ⟨-, e1 | ⟨msg, -, e1⟩⟩
  · rw [e1]
    exact ⟨fun _ h => h, fun _ h => h, List.Subset.refl _, List.Subset.refl _, id,
      List.Subset.refl _, fun _ _ h => h, List.Subset.refl _, List.Subset.refl _, fun _ => rfl⟩
  · have hch := Node.fastSend_chunks n ((impl f).node st n)
    have hch_mono : ∀ (idx : ℕ) (c : List ConsensusVal), ((impl f).node st n).fast.grp.sentChunks[idx]? = some c →
        (((impl f).node st n).fastSend n).1.fast.grp.sentChunks[idx]? = some c := by
      intro idx c hc
      rcases hch with he | ⟨c', -, -, he, -⟩
      · rw [he]; exact hc
      · rw [he]
        have hlt : idx < ((impl f).node st n).fast.grp.sentChunks.length :=
          (List.getElem?_eq_some_iff.1 hc).1
        rw [List.getElem?_append_left hlt]
        exact hc
    have hch_v : ((impl f).node st n).fast.vote ≠ none →
        (((impl f).node st n).fastSend n).1.fast.grp.sentChunks =
          ((impl f).node st n).fast.grp.sentChunks := fun hvn =>
      Node.fastSend_chunks_voted (by
        obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 hvn
        rw [Node.fastSend_vote_mono ho]; simp)
    rw [e1]
    have hf := (Node.fastSend_fast n ((impl f).node st n)).2.2.2.2
    refine ⟨fun b h => ?_, fun o h => ?_, ?_, ?_, fun h => ?_, ?_, hch_mono, ?_, ?_, hch_v⟩
    · rw [hf]
      obtain ⟨h1, -, h2, -⟩ := Node.preCast_fields n ((impl f).node st n)
      refine Fast.castVote_row_mono (fun b hb => ?_) (h2.trans h)
      rw [h1]
      exact hv b (h2.symm.trans hb)
    · rw [hf]; exact Fast.fix_mono h
    · rw [hf]
    · rw [hf]
    · rw [hf]; exact Fast.fix_stateSent_mono h
    · rw [hf]
    · rw [hf]
    · rw [hf]
  · rw [e1]
    rcases Node.handleMsg_grp msg ((impl f).node st n) with e | ⟨b, -, e⟩ |
        ⟨S, nc, tail, -, e⟩ | ⟨idx, vals, -, e⟩ | ⟨-, e⟩ | ⟨q, v, -, -, e⟩ | ⟨-, e⟩ <;> rw [e]
    · exact ⟨fun _ h => h, fun _ h => h, List.Subset.refl _, List.Subset.refl _, id,
        List.Subset.refl _, fun _ _ h => h, List.Subset.refl _, List.Subset.refl _, fun _ => rfl⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, hsub, -⟩ :=
        (Group.recv_fields msg.1 ((impl f).node st n).fast.grp).1 b
      rw [h1, h2, h3, h4, h5, h6, h7, h8]
      exact ⟨fun _ h => h, fun _ h => h, hsub, List.Subset.refl _, id,
        List.Subset.refl _, fun _ _ h => h, List.Subset.refl _, List.Subset.refl _, fun _ => rfl⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, hsubR, hsubS, -⟩ :=
        Group.recvStreamRow_fields msg.1 S nc tail ((impl f).node st n).fast.grp
      rw [h1, h2, h3, h4, h5, h6, h7]
      exact ⟨fun _ h => h, fun _ h => h, hsubR, List.Subset.refl _, id,
        List.Subset.refl _, fun _ _ h => h, List.Subset.refl _, hsubS, fun _ => rfl⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, hsubR, hsubC, -⟩ :=
        Group.recvChunk_fields msg.1 idx vals ((impl f).node st n).fast.grp
      rw [h1, h2, h3, h4, h5, h6, h7]
      exact ⟨fun _ h => h, fun _ h => h, hsubR, List.Subset.refl _, id,
        List.Subset.refl _, fun _ _ h => h, hsubC, List.Subset.refl _, fun _ => rfl⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, hsub, -⟩ :=
        (Group.recv_fields msg.1 ((impl f).node st n).fast.grp).2.1 none
      rw [h1, h2, h3, h4, h5, h6, h7, h8]
      exact ⟨fun _ h => h, fun _ h => h, List.Subset.refl _, hsub, id,
        List.Subset.refl _, fun _ _ h => h, List.Subset.refl _, List.Subset.refl _, fun _ => rfl⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, hsub, -⟩ :=
        (Group.recv_fields msg.1 ((impl f).node st n).fast.grp).2.1 (some v)
      rw [h1, h2, h3, h4, h5, h6, h7, h8]
      exact ⟨fun _ h => h, fun _ h => h, List.Subset.refl _, hsub, id,
        List.Subset.refl _, fun _ _ h => h, List.Subset.refl _, List.Subset.refl _, fun _ => rfl⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, hsub, -⟩ :=
        (Group.recv_fields msg.1 ((impl f).node st n).fast.grp).2.2
      rw [h1, h2, h3, h4, h5, h6, h7, h8]
      exact ⟨fun _ h => h, fun _ h => h, List.Subset.refl _, List.Subset.refl _, id,
        hsub, fun _ _ h => h, List.Subset.refl _, List.Subset.refl _, fun _ => rfl⟩

omit [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
/-- Messages do not change the row, state, `stateSent` flag, or `sentChunks` of a node. -/
theorem handleMsg_grp_own (msg : Message) (s : Node) :
    (s.handleMsg msg).fast.grp.row = s.fast.grp.row ∧
      (s.handleMsg msg).fast.grp.state = s.fast.grp.state ∧
      (s.handleMsg msg).fast.grp.stateSent = s.fast.grp.stateSent ∧
      (s.handleMsg msg).fast.grp.sentChunks = s.fast.grp.sentChunks := by
  rcases Node.handleMsg_grp msg s with e | ⟨b, -, e⟩ | ⟨S, nc, tail, -, e⟩ |
      ⟨idx, vals, -, e⟩ | ⟨-, e⟩ | ⟨q, v, -, -, e⟩ | ⟨-, e⟩ <;> rw [e]
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨((Group.recv_fields _ _).1 _).1, ((Group.recv_fields _ _).1 _).2.1,
      ((Group.recv_fields _ _).1 _).2.2.1, ((Group.recv_fields _ _).1 _).2.2.2.1⟩
  · exact ⟨(Group.recvStreamRow_fields _ _ _ _ _).1, (Group.recvStreamRow_fields _ _ _ _ _).2.1,
      (Group.recvStreamRow_fields _ _ _ _ _).2.2.1, (Group.recvStreamRow_fields _ _ _ _ _).2.2.2.1⟩
  · exact ⟨(Group.recvChunk_fields _ _ _ _).1, (Group.recvChunk_fields _ _ _ _).2.1,
      (Group.recvChunk_fields _ _ _ _).2.2.1, (Group.recvChunk_fields _ _ _ _).2.2.2.1⟩
  · exact ⟨((Group.recv_fields _ _).2.1 _).1, ((Group.recv_fields _ _).2.1 _).2.1,
      ((Group.recv_fields _ _).2.1 _).2.2.1, ((Group.recv_fields _ _).2.1 _).2.2.2.1⟩
  · exact ⟨((Group.recv_fields _ _).2.1 _).1, ((Group.recv_fields _ _).2.1 _).2.1,
      ((Group.recv_fields _ _).2.1 _).2.2.1, ((Group.recv_fields _ _).2.1 _).2.2.2.1⟩
  · exact ⟨((Group.recv_fields _ _).2.2).1, ((Group.recv_fields _ _).2.2).2.1,
      ((Group.recv_fields _ _).2.2).2.2.1, ((Group.recv_fields _ _).2.2).2.2.2.1⟩

/-- The reports of honest nodes that certify a value are kept. -/
theorem Certified.mono {st st' : (impl f).State} {b : Ballot} (h : Certified st b)
    (hv : ∀ j o, ((impl f).node st j).fast.vote = some o → ((impl f).node st' j).fast.vote = some o)
    (hr : ∀ j r, ((impl f).node st j).fast.grp.row = some r →
      ((impl f).node st' j).fast.grp.row = some r)
    (hb : ∀ j r, ((impl f).node st' j).fast.grp.row = some r →
      ((impl f).node st' j).fast.vote = some none) : Certified st' b := by
  have key : ∀ j ∈ b.1, nodeIsByz j = false → ∀ L,
      ((impl f).node st' j).fast.grp.row = some (b.1, L) →
      ((impl f).node st j).fast.grp.row = some (b.1, L) := fun j hj hh L hL => by
    rcases h.report j hj hh with h1 | ⟨K, h1⟩
    · have h2 := hb j _ hL
      rw [hv j _ h1] at h2
      cases h2
    · rw [← hL, hr j _ h1]
      exact h1
  refine ⟨fun j hj hh => (h.report j hj hh).imp (hv j _) fun ⟨L, h1⟩ => ⟨L, hr j _ h1⟩,
    fun j hj hh => (h.keep j hj hh).imp (hv j _) fun ⟨L, h1, h2⟩ => ⟨L, hr j _ h1, h2⟩,
    fun j hj k hk hne hjh hkh L K hL hK => ?_⟩
  exact h.pair j hj k hk hne hjh hkh L K
    (key j (mem_rowKeep_mem hj).2 hjh L hL) (key k (mem_rowKeep_mem hk).2 hkh K hK)

theorem das_groupInv {st : (impl f).State} (hval : (impl f).sem.ValidState st) : GroupInv st := by
  induction hval with
  | init =>
    refine ⟨fun msg hm => ?_, fun n e h => ?_, fun msg hm => ?_, fun msg hm => ?_, fun n e h => ?_,
      fun msg hm => ?_, fun n e h => ?_, fun n h => ?_,
      fun n v h => ?_, fun n e h => ?_, fun n v h => ?_,
      fun n c h => ?_, fun msg hm => ?_, fun n e h => ?_, fun msg hm => ?_,
      fun n e h => ?_, fun n e h => ?_, fun n => ?_, fun n src S nc tail h => ?_⟩
    case refine_18 => simp [node_init, Node.init]
    all_goals first
      | simp [MvaImplWithRbcTro.sem, MvaImplWithRbcTro.init, MvaImplWithRBC.init,
          MvaImpl.init] at hm
      | simp [node_init, Node.init] at h
  | @step st st' hv0 hstep ih =>
    have F := das_fastInv hv0
    have M := fun n => step_grp_mono hstep n fun b hb => by rw [(ih.row n b hb).1]; simp
    have hvm := fun n => das_valid_vote_mono (.single hstep) n
    have hlenR : ∀ {q : ByteString} {b c : Row}, b.1.length ≤ participants.length →
        q = encodeRow b → decodeRow participants.length q = some c → b = c :=
      fun {q b c} h1 h2 h3 => by
        rw [h2, decodeRow_encodeRow h1] at h3
        exact Option.some.inj h3
    have hrow : ∀ n b, ((impl f).node st' n).fast.grp.row = some b →
        ((impl f).node st' n).fast.vote = some none ∧ b.1.length ≤ participants.length ∧
          n ∈ participants ∧ b.1 ⊆ participants ∧ (compactReporter b.1 n = false → b.2 ⊆ ((impl f).node st' n).validVotes) ∧ 1 ≤ f := by
      intro n b h
      have hold : ((impl f).node st n).fast.grp.row = some b →
          ((impl f).node st' n).fast.vote = some none ∧ b.1.length ≤ participants.length ∧
          n ∈ participants ∧ b.1 ⊆ participants ∧ (compactReporter b.1 n = false → b.2 ⊆ ((impl f).node st' n).validVotes) ∧ 1 ≤ f :=
        fun h => by
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih.row n b h
          exact ⟨step_vote_mono hstep h1, h2, h3, h4, fun hc => List.Subset.trans (h5 hc) (hvm n), h6⟩
      rcases step_grp hstep n with e1 | ⟨hn, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h
        exact hold h
      · rw [e1] at h
        rcases Node.fastSend_row h with h | ⟨h1, -, h2, h3, h4, h5⟩
        · exact hold h
        · have hflat : ((impl f).node st n).fast.grp.sentChunks.flatten ⊆
              ((impl f).node st n).validVotes := fun w hw => by
            obtain ⟨c, hc, hwc⟩ := List.mem_flatten.1 hw
            exact ih.chunksValid n c hc hwc
          have hsub : compactReporter b.1 n = false → b.2 ⊆ ((impl f).node st n).validVotes :=
            fun hc => List.Subset.trans (h3 hc) (List.append_subset.2 ⟨hflat, List.Subset.refl _⟩)
          refine ⟨by rw [e1]; exact h1, ?_, hn, ?_, fun hc => List.Subset.trans (hsub hc) (hvm n),
            Fast.pos_of_ready f (F.nodup n) h4 h5⟩
          · rw [h2, List.length_map]
            exact Fast.validInputs_length_le _ _
          · rw [h2]
            intro j hj
            obtain ⟨⟨j', v⟩, h6, rfl⟩ := List.mem_map.1 hj
            exact (Fast.mem_validInputs h6).1
      · rw [e1, (handleMsg_grp_own _ _).1] at h
        exact hold h
    refine ⟨fun msg hm hh c hc => ?_, fun n e h hh => ?_, fun msg hm hh hq => ?_,
      fun msg hm hh q hq => ?_, fun n e h hh => ?_,
      fun msg hm hh hq => ?_, fun n src h hh => ?_, fun n h => ?_,
      hrow, fun n e h => ?_, fun n v h => ?_,
      fun n c h => ?_, fun msg hm hh idx c hc => ?_, fun n e h hh => ?_,
      fun msg hm hh S nc tail hsr => ?_, fun n e h hh => ?_,
      fun n e h => ?_, fun n => ?_, fun n => ?_⟩
    -- 1. rowSent
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, hb, -, he⟩ | ⟨o, -, -, he⟩ | ⟨v, -, he⟩ |
          ⟨idx, c', -, he⟩ | ⟨S, tail, -, -, he⟩
      · obtain ⟨b, h1, h2⟩ := ih.rowSent msg hm hh c hc
        exact ⟨b, (M _).1 _ h1, h2⟩
      · rw [hh] at hb
        cases hb
      · rw [he] at hc
        simp [encodeActivated, decodeRow] at hc
      · rw [he] at hc
        simp [encodeInput, decodeRow] at hc
      · rw [he] at hc
        simp [encodePing, decodeRow] at hc
      · rcases he with he | ⟨w, -, -, he⟩ | ⟨w, idx, pos, c, -, hi, hp, -, -, he⟩
        · rw [he] at hc
          cases o with
          | none => simp [encodeVote, decodeRow] at hc
          | some w => rw [encodeVote, decodeRow_encodeVoteSome] at hc; cases hc
        · rw [he] at hc
          simp [encodeVoteOwn, decodeRow] at hc
        · rw [he, decodeRow_encodeChunkVote _ hi hp] at hc
          cases hc
      · rw [he] at hc
        simp [encodeCand, decodeRow] at hc
      · rw [he] at hc
        cases o <;> simp [encodeMark, decodeRow] at hc
      · exact ⟨b, hb, he⟩
      · rw [he] at hc
        cases o <;> simp [encodeState, decodeRow] at hc
      · rw [he] at hc
        simp [encodeAck, decodeRow] at hc
      · rw [he, decodeRow_encodePreRow] at hc
        cases hc
      · rw [he, decodeRow_encodeStreamRow] at hc
        cases hc
    -- 2. rowRecv
    · have hold : e ∈ ((impl f).node st n).fast.grp.rowMsgs →
          ((impl f).node st' e.1).fast.grp.row = some e.2 := fun h =>
        (M _).1 _ (ih.rowRecv n e h hh)
      rcases step_grp hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h
        exact hold h
      · rw [e1, (Node.fastSend_fast _ _).2.2.2.2] at h
        exact hold h
      · rw [e1] at h
        rcases Node.handleMsg_grp msg ((impl f).node st n) with e2 | ⟨b, hd, e2⟩ |
            ⟨S, nc, tail, hd, e2⟩ | ⟨idx, vals, hd, e2⟩ | ⟨-, e2⟩ | ⟨q, v, -, -, e2⟩ | ⟨-, e2⟩ <;>
          rw [e2] at h
        · exact hold h
        · rcases ((Group.recv_fields _ _).1 _).2.2.2.2.2.2.2.2.2 _ h with h | rfl
          · exact hold h
          · obtain ⟨c, h1, h2⟩ := ih.rowSent msg hm hh b hd
            rw [← hlenR (ih.row _ _ h1).2.1 h2 hd]
            exact (M _).1 _ h1
        · rcases (Group.recvStreamRow_fields _ _ _ _ _).2.2.2.2.2.2.2.2.2.2.1 _ h with
              h | ⟨S', nc', tail', pref, hsr, hgather, rfl⟩
          · exact hold h
          · have hsrc : ((impl f).node st msg.1).fast.grp.row =
                some (S', ((impl f).node st msg.1).fast.grp.sentChunks.flatten ++ tail') ∧
                nc' = ((impl f).node st msg.1).fast.grp.sentChunks.length := by
              rcases (Group.recvStreamRow_fields _ _ _ _ _).2.2.2.2.2.2.2.2.2.1 _ hsr with hsr | hEq
              · exact ih.streamRowRecv n _ hsr hh
              · cases hEq
                exact ih.streamRowSent msg hm hh S nc tail hd
            have hpref : pref = ((impl f).node st msg.1).fast.grp.sentChunks.flatten := by
              have hflat := Group.gatherChunks_eq_flatten (le_of_eq hsrc.2)
                (fun k _ c hk => ih.chunkRecv n _ (Group.chunkOf_mem hk) hh) hgather
              rw [hsrc.2, List.take_length] at hflat
              exact hflat
            rw [hpref]
            exact (M _).1 _ hsrc.1
        · rcases (Group.recvChunk_fields _ _ _ _).2.2.2.2.2.2.2.2.2.2.1 _ h with
              h | ⟨S', nc', tail', pref, hsr, hgather, rfl⟩
          · exact hold h
          · obtain ⟨hsrc, hnc⟩ := ih.streamRowRecv n _ hsr hh
            set G1 : Group :=
              if inPairs (msg.1, idx) (((impl f).node st n).fast.grp.chunkMsgs.map Prod.fst) then
                ((impl f).node st n).fast.grp
              else
                { ((impl f).node st n).fast.grp with
                  chunkMsgs := ((impl f).node st n).fast.grp.chunkMsgs ++ [((msg.1, idx), vals)] }
            have hpref : pref = ((impl f).node st msg.1).fast.grp.sentChunks.flatten := by
              have hflat := Group.gatherChunks_eq_flatten (G := G1) (le_of_eq hnc) (fun k _ c hk => by
                have hmem := Group.chunkOf_mem hk
                unfold G1 at hmem
                split_ifs at hmem
                · exact ih.chunkRecv n _ hmem hh
                · rcases List.mem_append.1 hmem with hmem | hmem
                  · exact ih.chunkRecv n _ hmem hh
                  · have hEq := List.mem_singleton.1 hmem
                    cases hEq
                    exact ih.chunkSent msg hm hh idx vals hd) hgather
              rw [hnc, List.take_length] at hflat
              exact hflat
            rw [hpref]
            exact (M _).1 _ hsrc
        · rw [((Group.recv_fields _ _).2.1 _).2.2.2.2.1] at h
          exact hold h
        · rw [((Group.recv_fields _ _).2.1 _).2.2.2.2.1] at h
          exact hold h
        · rw [((Group.recv_fields _ _).2.2).2.2.2.2.1] at h
          exact hold h
    -- 3. noneSent
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ | ⟨o, ho, -, he⟩ | ⟨v, -, he⟩ |
          ⟨idx, c', -, he⟩ | ⟨S, tail, -, -, he⟩
      · exact (M _).2.1 _ (ih.noneSent msg hm hh hq)
      · rw [hh] at hb
        cases hb
      · rw [hq] at he
        simp [encodeActivated] at he
      · rw [hq] at he
        simp [encodeInput] at he
      · rw [hq] at he
        simp [encodePing] at he
      · rw [hq] at he
        rcases he with he | ⟨w, -, -, he⟩ | ⟨w, idx, pos, c, -, hi, hp, -, -, he⟩
        · cases o with
          | none => simp [encodeVote] at he
          | some w => exact absurd he.symm (encodeVoteSome_ne_cons w (by decide) (by decide))
        · simp [encodeVoteOwn] at he
        · exact absurd he.symm (encodeChunkVote_ne_cons hi hp (by decide))
      · rw [hq] at he
        simp [encodeCand] at he
      · rw [hq] at he
        cases o <;> simp [encodeMark] at he
      · rw [hq] at he
        exact absurd he.symm (encodeRow_ne_cons b (by decide))
      · rw [hq] at he
        cases o with
        | none => exact ho
        | some v => simp [encodeState] at he
      · rw [hq] at he
        simp [encodeAck] at he
      · rw [hq] at he
        simp only [encodePreRow] at he
        split_ifs at he <;> simp at he
      · rw [hq] at he
        exact absurd he.symm (encodeStreamRow_ne_cons S _ tail (by decide))
    -- 4. stateSent
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ | ⟨o, ho, hos, he⟩ | ⟨v, -, he⟩ |
          ⟨idx, c', -, he⟩ | ⟨S, tail, -, -, he⟩
      · obtain ⟨v, h1, h1s, h2⟩ := ih.stateSent msg hm hh q hq
        exact ⟨v, (M _).2.1 _ h1, (M _).2.2.2.2.1 h1s, h2⟩
      · rw [hh] at hb
        cases hb
      · rw [hq] at he
        simp [encodeActivated] at he
      · rw [hq] at he
        simp [encodeInput] at he
      · rw [hq] at he
        simp [encodePing] at he
      · rw [hq] at he
        rcases he with he | ⟨w, -, -, he⟩ | ⟨w, idx, pos, c, -, hi, hp, -, -, he⟩
        · cases o with
          | none => simp [encodeVote] at he
          | some w => exact absurd he.symm (encodeVoteSome_ne_cons w (by decide) (by decide))
        · simp [encodeVoteOwn] at he
        · exact absurd he.symm (encodeChunkVote_ne_cons hi hp (by decide))
      · rw [hq] at he
        simp [encodeCand] at he
      · rw [hq] at he
        cases o <;> simp [encodeMark] at he
      · rw [hq] at he
        exact absurd he.symm (encodeRow_ne_cons b (by decide))
      · rw [hq] at he
        cases o with
        | none => simp [encodeState] at he
        | some v =>
          simp only [encodeState, List.cons.injEq, true_and] at he
          exact ⟨v, ho, hos, he⟩
      · rw [hq] at he
        simp [encodeAck] at he
      · rw [hq] at he
        simp only [encodePreRow] at he
        split_ifs at he <;> simp at he
      · rw [hq] at he
        exact absurd he.symm (encodeStreamRow_ne_cons S _ tail (by decide))
    -- 5. stateRecv
    · have hold : e ∈ ((impl f).node st n).fast.grp.stateMsgs →
          ((impl f).node st' e.1).fast.grp.state = some e.2 := fun h =>
        (M _).2.1 _ (ih.stateRecv n e h hh)
      rcases step_grp hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h
        exact hold h
      · rw [e1, (Node.fastSend_fast _ _).2.2.2.2] at h
        exact hold h
      · rw [e1] at h
        rcases Node.handleMsg_grp msg ((impl f).node st n) with e2 | ⟨b, -, e2⟩ |
            ⟨S, nc, tail, -, e2⟩ | ⟨idx, vals, -, e2⟩ | ⟨hq, e2⟩ | ⟨q, v, hq, hd, e2⟩ | ⟨-, e2⟩ <;>
          rw [e2] at h
        · exact hold h
        · rw [((Group.recv_fields _ _).1 _).2.2.2.2.1] at h
          exact hold h
        · rw [(Group.recvStreamRow_fields _ _ _ _ _).2.2.2.2.1] at h
          exact hold h
        · rw [(Group.recvChunk_fields _ _ _ _).2.2.2.2.1] at h
          exact hold h
        · rcases ((Group.recv_fields _ _).2.1 _).2.2.2.2.2.2.2.2.2 _ h with h | rfl
          · exact hold h
          · exact (M _).2.1 _ (ih.noneSent msg hm hh hq)
        · rcases ((Group.recv_fields _ _).2.1 _).2.2.2.2.2.2.2.2.2 _ h with h | rfl
          · exact hold h
          · obtain ⟨w, h1, -, h2⟩ := ih.stateSent msg hm hh q hq
            rw [h2, ConsensusValSerial.decode_encode] at hd
            cases hd
            exact (M _).2.1 _ h1
        · rw [((Group.recv_fields _ _).2.2).2.2.2.2.2.1] at h
          exact hold h
    -- 6. ackSent
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ | ⟨o, -, -, he⟩ | ⟨v, hv, he⟩ |
          ⟨idx, c', -, he⟩ | ⟨S', tail, -, -, he⟩
      · obtain ⟨v, h1⟩ := ih.ackSent msg hm hh hq
        exact ⟨v, (M _).2.1 _ h1⟩
      · rw [hh] at hb
        cases hb
      · rw [hq] at he
        simp [encodeActivated] at he
      · rw [hq] at he
        simp [encodeInput] at he
      · rw [hq] at he
        simp [encodePing] at he
      · rw [hq] at he
        rcases he with he | ⟨w, -, -, he⟩ | ⟨w, idx, pos, c, -, hi, hp, -, -, he⟩
        · cases o with
          | none => simp [encodeVote] at he
          | some w => exact absurd he.symm (encodeVoteSome_ne_nil w)
        · simp [encodeVoteOwn] at he
        · simp [encodeChunkVote] at he
      · rw [hq] at he
        simp [encodeCand] at he
      · rw [hq] at he
        cases o <;> simp [encodeMark] at he
      · rw [hq] at he
        exact absurd he.symm (encodeRow_ne_nil b)
      · rw [hq] at he
        cases o <;> simp [encodeState] at he
      · exact ⟨v, hv⟩
      · rw [hq] at he
        simp only [encodePreRow] at he
        split_ifs at he <;> simp at he
      · rw [hq] at he
        exact absurd he.symm (encodeStreamRow_ne_nil S' _ tail)
    -- 7. ackRecv
    · have hold : src ∈ ((impl f).node st n).fast.grp.ackMsgs →
          ∃ v, ((impl f).node st' src).fast.grp.state = some (some v) := fun h => by
        obtain ⟨v, h1⟩ := ih.ackRecv n src h hh
        exact ⟨v, (M _).2.1 _ h1⟩
      rcases step_grp hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h
        exact hold h
      · rw [e1, (Node.fastSend_fast _ _).2.2.2.2] at h
        exact hold h
      · rw [e1] at h
        rcases Node.handleMsg_grp msg ((impl f).node st n) with e2 | ⟨b, -, e2⟩ |
            ⟨S, nc, tail, -, e2⟩ | ⟨idx, vals, -, e2⟩ | ⟨-, e2⟩ | ⟨q, v, -, -, e2⟩ | ⟨hq, e2⟩ <;>
          rw [e2] at h
        · exact hold h
        · rw [((Group.recv_fields _ _).1 _).2.2.2.2.2.1] at h
          exact hold h
        · rw [(Group.recvStreamRow_fields _ _ _ _ _).2.2.2.2.2.1] at h
          exact hold h
        · rw [(Group.recvChunk_fields _ _ _ _).2.2.2.2.2.1] at h
          exact hold h
        · rw [((Group.recv_fields _ _).2.1 _).2.2.2.2.2.1] at h
          exact hold h
        · rw [((Group.recv_fields _ _).2.1 _).2.2.2.2.2.1] at h
          exact hold h
        · rcases ((Group.recv_fields _ _).2.2).2.2.2.2.2.2.2.2.2 _ h with h | rfl
          · exact hold h
          · obtain ⟨v, h1⟩ := ih.ackSent msg hm hh hq
            exact ⟨v, (M _).2.1 _ h1⟩
    -- 8. noneStateSent
    · rcases step_grp hstep n with e1 | ⟨-, e1 | ⟨msg, -, e1⟩⟩
      · rw [e1] at h ⊢
        exact ih.noneStateSent n h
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
          cases hc : ((impl f).node st n).fast.commit with
          | some b =>
            simp only [hc] at h ⊢
            split_ifs at h <;> cases h
          | none =>
            simp only [hc] at h ⊢
            split_ifs at h ⊢
            · rfl
            · simp [hg] at h
      · rw [e1, (handleMsg_grp_own _ _).2.1] at h
        rw [e1, (handleMsg_grp_own _ _).2.2.1]
        exact ih.noneStateSent n h
    -- 10. rowLen
    · rcases step_grp hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h
        exact ih.rowLen n e h
      · rw [e1, (Node.fastSend_fast _ _).2.2.2.2] at h
        exact ih.rowLen n e h
      · rw [e1] at h
        rcases Node.handleMsg_grp msg ((impl f).node st n) with e2 | ⟨b, hd, e2⟩ |
            ⟨S, nc, tail, hd, e2⟩ | ⟨idx, vals, -, e2⟩ | ⟨-, e2⟩ | ⟨q, v, -, -, e2⟩ | ⟨-, e2⟩ <;>
          rw [e2] at h
        · exact ih.rowLen n e h
        · rcases ((Group.recv_fields _ _).1 _).2.2.2.2.2.2.2.2.2 _ h with h | rfl
          · exact ih.rowLen n e h
          · exact decodeRow_length hd
        · rcases (Group.recvStreamRow_fields _ _ _ _ _).2.2.2.2.2.2.2.2.2.2.1 _ h with
              h | ⟨S', nc', tail', pref, hsr, -, rfl⟩
          · exact ih.rowLen n e h
          · rcases (Group.recvStreamRow_fields _ _ _ _ _).2.2.2.2.2.2.2.2.2.1 _ hsr with hsr | hEq
            · exact ih.streamRowLen n _ hsr
            · cases hEq
              exact decodeStreamRow_length hd
        · rcases (Group.recvChunk_fields _ _ _ _).2.2.2.2.2.2.2.2.2.2.1 _ h with
              h | ⟨S', nc', tail', pref, hsr, -, rfl⟩
          · exact ih.rowLen n e h
          · exact ih.streamRowLen n _ hsr
        · rw [((Group.recv_fields _ _).2.1 _).2.2.2.2.1] at h
          exact ih.rowLen n e h
        · rw [((Group.recv_fields _ _).2.1 _).2.2.2.2.1] at h
          exact ih.rowLen n e h
        · rw [((Group.recv_fields _ _).2.2).2.2.2.2.1] at h
          exact ih.rowLen n e h
    -- 11. commit
    · have hcert : ∀ {b : Ballot}, CommitEvidence st b → CommitEvidence st' b := by
        intro b h
        rcases h with h | ⟨F,h⟩
        · exact .inl (h.mono (fun _ _ => step_vote_mono hstep) (fun j => (M j).1) fun j r hr => (hrow j r hr).1)
        · exact .inr ⟨F, h.checked, fun j hj hh => step_vote_mono hstep (h.voter j hj hh),
            fun j L hj hh => (M j).1 _ (h.row j L hj hh)⟩
      have hold : ((impl f).node st n).fast.grp.state = some (some v) → n ∈ participants ∧
          ∃ S, IsQuorum S ∧ CommitEvidence st' (S, v) := fun h => by
        obtain ⟨h1, S, h2, h3⟩ := ih.commit n v h
        exact ⟨h1, S, h2, hcert h3⟩
      rcases step_grp hstep n with e1 | ⟨hn, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h
        exact hold h
      · rw [e1, (Node.fastSend_fast _ _).2.2.2.2] at h
        rcases Fast.fix_commit h with h | h
        · exact hold h
        · rcases Fast.commit_spec h with hq | ⟨S, h1, h4⟩ | ⟨S, h1, h4⟩
          · refine ⟨hn, ((impl f).node st n).fast.voters (isVoteFor v), hq, hcert (.inl ?_)⟩
            have hvot : ∀ j ∈ ((impl f).node st n).fast.voters (isVoteFor v),
                nodeIsByz j = false → ((impl f).node st j).fast.vote = some (some v) := fun j hj hh => by
              obtain ⟨-, o, hmem, ho⟩ := Fast.mem_voters.1 hj
              rw [isVoteFor_iff.1 ho] at hmem
              exact F.voteRecv n _ hmem hh
            refine ⟨fun j hj hh => .inl (hvot j hj hh),
              fun j hj hh => .inl (hvot j (mem_rowKeep_mem hj).2 hh),
              fun j hj _ _ _ hjh _ L _ hL _ => ?_⟩
            have h1 := hvot j (mem_rowKeep_mem hj).2 hjh
            rw [(ih.row j _ hL).1] at h1
            cases h1
          · obtain ⟨h5, h6⟩ := Fast.certifies_spec h4
            refine ⟨hn, S, h1, hcert (.inl ?_)⟩
            have key : ∀ j ∈ S, nodeIsByz j = false → ∀ L,
                ((impl f).node st j).fast.grp.row = some (S, L) →
                (j, (S, L)) ∈ ((impl f).node st n).fast.grp.rowMsgs := fun j hj hh L hL => by
              rcases h5 j hj with h7 | ⟨K, h7⟩
              · have h8 := F.voteRecv n _ h7 hh
                rw [(ih.row j _ hL).1] at h8
                cases h8
              · have h8 := ih.rowRecv n _ h7 hh
                rw [hL] at h8
                cases h8
                exact h7
            refine ⟨fun j hj hh => ?_, fun j hj hh => ?_, fun j hj k hk hne hjh hkh L K hL hK => ?_⟩
            · rcases h5 j hj with h7 | ⟨L, h7⟩
              · exact .inl (F.voteRecv n _ h7 hh)
              · exact .inr ⟨L, ih.rowRecv n _ h7 hh⟩
            · rcases h5 j (mem_rowKeep_mem hj).2 with h7 | ⟨L, h7⟩
              · exact .inl (F.voteRecv n _ h7 hh)
              · exact .inr ⟨L, ih.rowRecv n _ h7 hh, (h6 j hj L h7).1⟩
            · exact (h6 j hj L (key j (mem_rowKeep_mem hj).2 hjh L hL)).2 k hk hne K
                (key k (mem_rowKeep_mem hk).2 hkh K hK)
          · refine ⟨hn, S, h1, hcert (.inr ⟨_, h4, ?_, ?_⟩)⟩
            · intro j hj hh
              obtain ⟨_, o, hm, hv⟩ := Fast.mem_voters.1 hj
              rw [isVoteFor_iff.1 hv] at hm
              exact F.voteRecv n _ hm hh
            · intro j L hm hh
              exact ih.rowRecv n _ hm hh
      · rw [e1, (handleMsg_grp_own _ _).2.1] at h
        exact hold h
    -- 12. chunksValid
    · rcases step_grp hstep n with e1 | ⟨-, e1 | ⟨msg, -, e1⟩⟩
      · rw [e1] at h
        exact List.Subset.trans (ih.chunksValid n c h) (hvm n)
      · rw [e1] at h
        rcases Node.fastSend_chunks n ((impl f).node st n) with he | ⟨c', hc', -, he, -⟩
        · rw [he] at h
          exact List.Subset.trans (ih.chunksValid n c h) (hvm n)
        · rw [he] at h
          rcases List.mem_append.1 h with h | h
          · exact List.Subset.trans (ih.chunksValid n c h) (hvm n)
          · rw [List.mem_singleton.1 h]
            exact List.Subset.trans hc' (hvm n)
      · rw [e1, (handleMsg_grp_own _ _).2.2.2] at h
        exact List.Subset.trans (ih.chunksValid n c h) (hvm n)
    -- 13. chunkSent
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ | ⟨o, -, -, he⟩ | ⟨v, -, he⟩ |
          ⟨idx', c', hc', he⟩ | ⟨S, tail, -, -, he⟩
      · exact (M _).2.2.2.2.2.2.1 idx c (ih.chunkSent msg hm hh idx c hc)
      · rw [hh] at hb
        cases hb
      · rw [he] at hc
        simp [encodeActivated, decodePreRow] at hc
      · rw [he] at hc
        simp [encodeInput, decodePreRow] at hc
      · rw [he] at hc
        simp [encodePing, decodePreRow] at hc
      · rcases he with he | ⟨w, -, -, he⟩ | ⟨w, idx', pos', c', -, hi, hp, -, -, he⟩
        · rw [he] at hc
          cases o with
          | none => simp [encodeVote, decodePreRow] at hc
          | some w => rw [encodeVote, decodePreRow_encodeVoteSome] at hc; cases hc
        · rw [he] at hc
          simp [encodeVoteOwn, decodePreRow] at hc
        · rw [he, decodePreRow_encodeChunkVote hi hp] at hc
          cases hc
      · rw [he] at hc
        simp [encodeCand, decodePreRow] at hc
      · rw [he] at hc
        cases o <;> simp [encodeMark, decodePreRow] at hc
      · rw [he, encodeCast, decodePreRow_encodeRow] at hc
        cases hc
      · rw [he] at hc
        cases o <;> simp [encodeState, decodePreRow] at hc
      · rw [he] at hc
        simp [encodeAck, decodePreRow] at hc
      · rw [he, decodePreRow_encodePreRow] at hc
        cases hc
        exact hc'
      · rw [he, decodePreRow_encodeStreamRow] at hc
        cases hc
    -- 14. chunkRecv
    · have hold : e ∈ ((impl f).node st n).fast.grp.chunkMsgs →
          ((impl f).node st' e.1.1).fast.grp.sentChunks[e.1.2]? = some e.2 := fun h =>
        (M _).2.2.2.2.2.2.1 _ _ (ih.chunkRecv n e h hh)
      rcases step_grp hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h
        exact hold h
      · rw [e1, (Node.fastSend_fast _ _).2.2.2.2] at h
        exact hold h
      · rw [e1] at h
        rcases Node.handleMsg_grp msg ((impl f).node st n) with e2 | ⟨b, -, e2⟩ |
            ⟨S, nc, tail, -, e2⟩ | ⟨idx, vals, hd, e2⟩ | ⟨-, e2⟩ | ⟨q, v, -, -, e2⟩ | ⟨-, e2⟩ <;>
          rw [e2] at h
        · exact hold h
        · rw [((Group.recv_fields _ _).1 _).2.2.2.2.2.2.1] at h
          exact hold h
        · rw [(Group.recvStreamRow_fields _ _ _ _ _).2.2.2.2.2.2.1] at h
          exact hold h
        · rcases (Group.recvChunk_fields _ _ _ _).2.2.2.2.2.2.2.2.2.1 _ h with h | rfl
          · exact hold h
          · exact (M _).2.2.2.2.2.2.1 _ _ (ih.chunkSent msg hm hh idx vals hd)
        · rw [((Group.recv_fields _ _).2.1 _).2.2.2.2.2.2.1] at h
          exact hold h
        · rw [((Group.recv_fields _ _).2.1 _).2.2.2.2.2.2.1] at h
          exact hold h
        · rw [((Group.recv_fields _ _).2.2).2.2.2.2.2.2.1] at h
          exact hold h
    -- 15. streamRowSent
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ | ⟨o, -, -, he⟩ | ⟨v, -, he⟩ |
          ⟨idx', c', -, he⟩ | ⟨S', tail', hr', -, he⟩
      · obtain ⟨h1, h2⟩ := ih.streamRowSent msg hm hh S nc tail hsr
        have hsc := (M msg.1).2.2.2.2.2.2.2.2.2 (by rw [(ih.row _ _ h1).1]; simp)
        rw [hsc]
        exact ⟨(M _).1 _ h1, h2⟩
      · rw [hh] at hb
        cases hb
      · rw [he] at hsr
        simp [encodeActivated, decodeStreamRow] at hsr
      · rw [he] at hsr
        simp [encodeInput, decodeStreamRow] at hsr
      · rw [he] at hsr
        simp [encodePing, decodeStreamRow] at hsr
      · rcases he with he | ⟨w, -, -, he⟩ | ⟨w, idx, pos, c, -, hi, hp, -, -, he⟩
        · rw [he] at hsr
          cases o with
          | none => simp [encodeVote, decodeStreamRow] at hsr
          | some w => rw [encodeVote, decodeStreamRow_encodeVoteSome] at hsr; cases hsr
        · rw [he] at hsr
          simp [encodeVoteOwn, decodeStreamRow] at hsr
        · rw [he, decodeStreamRow_encodeChunkVote _ hi hp] at hsr
          cases hsr
      · rw [he] at hsr
        simp [encodeCand, decodeStreamRow] at hsr
      · rw [he] at hsr
        cases o <;> simp [encodeMark, decodeStreamRow] at hsr
      · rw [he, encodeCast, decodeStreamRow_encodeRow] at hsr
        cases hsr
      · rw [he] at hsr
        cases o <;> simp [encodeState, decodeStreamRow] at hsr
      · rw [he] at hsr
        simp [encodeAck, decodeStreamRow] at hsr
      · rw [he, decodeStreamRow_encodePreRow] at hsr
        cases hsr
      · rw [he, decodeStreamRow_encodeStreamRow (hrow msg.1 _ hr').2.1] at hsr
        cases hsr
        exact ⟨hr', rfl⟩
    -- 16. streamRowRecv
    · have hold : e ∈ ((impl f).node st n).fast.grp.streamRows →
          ((impl f).node st' e.1).fast.grp.row =
            some (e.2.1, ((impl f).node st' e.1).fast.grp.sentChunks.flatten ++ e.2.2.2) ∧
          e.2.2.1 = ((impl f).node st' e.1).fast.grp.sentChunks.length := fun h => by
        obtain ⟨h1, h2⟩ := ih.streamRowRecv n e h hh
        have hsc := (M e.1).2.2.2.2.2.2.2.2.2 (by rw [(ih.row _ _ h1).1]; simp)
        rw [hsc]
        exact ⟨(M _).1 _ h1, h2⟩
      rcases step_grp hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h
        exact hold h
      · rw [e1, (Node.fastSend_fast _ _).2.2.2.2] at h
        exact hold h
      · rw [e1] at h
        rcases Node.handleMsg_grp msg ((impl f).node st n) with e2 | ⟨b, -, e2⟩ |
            ⟨S, nc, tail, hd, e2⟩ | ⟨idx, vals, -, e2⟩ | ⟨-, e2⟩ | ⟨q, v, -, -, e2⟩ | ⟨-, e2⟩ <;>
          rw [e2] at h
        · exact hold h
        · rw [((Group.recv_fields _ _).1 _).2.2.2.2.2.2.2.1] at h
          exact hold h
        · rcases (Group.recvStreamRow_fields _ _ _ _ _).2.2.2.2.2.2.2.2.2.1 _ h with h | rfl
          · exact hold h
          · obtain ⟨h1, h2⟩ := ih.streamRowSent msg hm hh S nc tail hd
            have hsc := (M msg.1).2.2.2.2.2.2.2.2.2 (by rw [(ih.row _ _ h1).1]; simp)
            rw [hsc]
            exact ⟨(M _).1 _ h1, h2⟩
        · rw [(Group.recvChunk_fields _ _ _ _).2.2.2.2.2.2.1] at h
          exact hold h
        · rw [((Group.recv_fields _ _).2.1 _).2.2.2.2.2.2.2.1] at h
          exact hold h
        · rw [((Group.recv_fields _ _).2.1 _).2.2.2.2.2.2.2.1] at h
          exact hold h
        · rw [((Group.recv_fields _ _).2.2).2.2.2.2.2.2.2.1] at h
          exact hold h
    -- 17. streamRowLen
    · rcases step_grp hstep n with e1 | ⟨-, e1 | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h
        exact ih.streamRowLen n e h
      · rw [e1, (Node.fastSend_fast _ _).2.2.2.2] at h
        exact ih.streamRowLen n e h
      · rw [e1] at h
        rcases Node.handleMsg_grp msg ((impl f).node st n) with e2 | ⟨b, -, e2⟩ |
            ⟨S, nc, tail, hd, e2⟩ | ⟨idx, vals, -, e2⟩ | ⟨-, e2⟩ | ⟨q, v, -, -, e2⟩ | ⟨-, e2⟩ <;>
          rw [e2] at h
        · exact ih.streamRowLen n e h
        · rw [((Group.recv_fields _ _).1 _).2.2.2.2.2.2.2.1] at h
          exact ih.streamRowLen n e h
        · rcases (Group.recvStreamRow_fields _ _ _ _ _).2.2.2.2.2.2.2.2.2.1 _ h with h | rfl
          · exact ih.streamRowLen n e h
          · exact decodeStreamRow_length hd
        · rw [(Group.recvChunk_fields _ _ _ _).2.2.2.2.2.2.1] at h
          exact ih.streamRowLen n e h
        · rw [((Group.recv_fields _ _).2.1 _).2.2.2.2.2.2.2.1] at h
          exact ih.streamRowLen n e h
        · rw [((Group.recv_fields _ _).2.1 _).2.2.2.2.2.2.2.1] at h
          exact ih.streamRowLen n e h
        · rw [((Group.recv_fields _ _).2.2).2.2.2.2.2.2.2.1] at h
          exact ih.streamRowLen n e h
    -- 18. streamRowsNodup
    · rcases step_grp hstep n with e1 | ⟨-, e1 | ⟨msg, -, e1⟩⟩
      · rw [e1]; exact ih.streamRowsNodup n
      · rw [e1, (Node.fastSend_fast _ _).2.2.2.2]; exact ih.streamRowsNodup n
      · rw [e1]
        rcases Node.handleMsg_grp msg ((impl f).node st n) with e2 | ⟨b, -, e2⟩ |
            ⟨S, nc, tail, -, e2⟩ | ⟨idx, vals, -, e2⟩ | ⟨-, e2⟩ | ⟨q, v, -, -, e2⟩ | ⟨-, e2⟩ <;>
          rw [e2]
        · exact ih.streamRowsNodup n
        · rw [((Group.recv_fields _ _).1 _).2.2.2.2.2.2.2.1]; exact ih.streamRowsNodup n
        · exact (Group.recvStreamRow_fields _ _ _ _ _).2.2.2.2.2.2.2.2.2.2.2.1
            (ih.streamRowsNodup n)
        · rw [(Group.recvChunk_fields _ _ _ _).2.2.2.2.2.2.1]; exact ih.streamRowsNodup n
        · rw [((Group.recv_fields _ _).2.1 _).2.2.2.2.2.2.2.1]; exact ih.streamRowsNodup n
        · rw [((Group.recv_fields _ _).2.1 _).2.2.2.2.2.2.2.1]; exact ih.streamRowsNodup n
        · rw [((Group.recv_fields _ _).2.2).2.2.2.2.2.2.2.1]; exact ih.streamRowsNodup n
    -- 19. assembled
    · rcases step_grp hstep n with e1 | ⟨-, e1 | ⟨msg, -, e1⟩⟩
      · rw [e1]; exact ih.assembled n
      · rw [e1, (Node.fastSend_fast _ _).2.2.2.2]; exact ih.assembled n
      · rw [e1]
        rcases Node.handleMsg_grp msg ((impl f).node st n) with e2 | ⟨b, -, e2⟩ |
            ⟨S, nc, tail, -, e2⟩ | ⟨idx, vals, -, e2⟩ | ⟨-, e2⟩ | ⟨q, v, -, -, e2⟩ | ⟨-, e2⟩ <;>
          rw [e2]
        · exact ih.assembled n
        · intro src S nc tail hs hc
          rw [((Group.recv_fields _ _).1 _).2.2.2.2.2.2.2.1] at hs
          rw [((Group.recv_fields _ _).1 _).2.2.2.2.2.2.1] at hc
          obtain ⟨r, hr⟩ := ih.assembled n src S nc tail hs hc
          exact ⟨r, ((Group.recv_fields _ _).1 _).2.2.2.2.2.2.2.2.1 hr⟩
        · exact (Group.recvStreamRow_fields _ _ _ _ _).2.2.2.2.2.2.2.2.2.2.2.2
            (ih.streamRowsNodup n) (ih.assembled n)
        · exact (Group.recvChunk_fields _ _ _ _).2.2.2.2.2.2.2.2.2.2.2
            (ih.streamRowsNodup n) (ih.assembled n)
        · intro src S nc tail hs hc
          rw [((Group.recv_fields _ _).2.1 _).2.2.2.2.2.2.2.1] at hs
          rw [((Group.recv_fields _ _).2.1 _).2.2.2.2.2.2.1] at hc
          rw [((Group.recv_fields _ _).2.1 _).2.2.2.2.1]
          exact ih.assembled n src S nc tail hs hc
        · intro src S nc tail hs hc
          rw [((Group.recv_fields _ _).2.1 _).2.2.2.2.2.2.2.1] at hs
          rw [((Group.recv_fields _ _).2.1 _).2.2.2.2.2.2.1] at hc
          rw [((Group.recv_fields _ _).2.1 _).2.2.2.2.1]
          exact ih.assembled n src S nc tail hs hc
        · intro src S nc tail hs hc
          rw [((Group.recv_fields _ _).2.2).2.2.2.2.2.2.2.1] at hs
          rw [((Group.recv_fields _ _).2.2).2.2.2.2.2.2.1] at hc
          rw [((Group.recv_fields _ _).2.2).2.2.2.2.1]
          exact ih.assembled n src S nc tail hs hc

end FastInv

end Das
