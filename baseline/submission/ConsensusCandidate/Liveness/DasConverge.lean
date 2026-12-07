import ConsensusCandidate.Specs.DasRefinement

/-!
# Convergence of the decisions of Das

Port of the view-based part of `liveness/Das.v` (`das_view_allows`, `das_decision_allows`,
`das_allows_decision`, `das_decision_transfer`), adapted to the decision rules of `Das.impl`:
rounds are decided in order, and a node that has committed or maybe committed `x` in round `r`
only commits `x` in round `r + 1` (`Node.adopted`).

* `Node.OK` collects invariants of the decisions of an honest node: each decision satisfies its
  precondition in the current view (`Node.OK.commit`, `Node.OK.maybe`, `Node.OK.unc`), rounds are
  decided in order (`Node.OK.order`), a maybe-commit or an uncommitted decision follows an
  uncommitted round (`Node.OK.free`), and a commit follows the value adopted from the previous
  round (`Node.OK.adopt`). It holds at every node of every reachable state (`das_node_ok`).
* `Node.decision_transfer`: if a node `t` has received the RBC2 outputs of node `s` in the rounds
  `r ≤ R`, then after deciding (`decideAll`), the decisions of `t` in these rounds are compatible
  with those of `s` (`Node.Follows`): the same uncommitted or committed decision, and a decision
  compatible with `x` if `s` has maybe committed `x`. In Rocq, this is `das_decision_transfer`,
  which uses the assumption that honest nodes always decide as soon as they can
  (`das_always_prop`); here it is a property of `decideAll`.
-/

open Byzantine Semantics

namespace Das

namespace Node

section Views

variable [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee]

/-- The RBC2 outputs of round `r` of `s` are outputs of `t`. -/
def ViewIncl (r : ℕ) (s t : Node) : Prop :=
  ∀ n x, s.rbc2Outputs.lookup (r, n) = some x → t.rbc2Outputs.lookup (r, n) = some x

/-- The participants whose RBC2 output of round `r` is known. -/
def received (r : ℕ) (s : Node) : List ℕ :=
  participants.filter fun n => decide (s.rbc2Outputs.lookup (r, n) ≠ none)

/-- The participants whose RBC2 output of round `r` is `v`. -/
def supp (r : ℕ) (v : ConsensusVal) (s : Node) : List ℕ :=
  participants.filter fun n => decide (s.rbc2Outputs.lookup (r, n) = some v)

/-- The participants whose RBC2 output of round `r` is known and different from `v`. -/
def dissent (r : ℕ) (v : ConsensusVal) (s : Node) : List ℕ :=
  participants.filter fun n =>
    decide (s.rbc2Outputs.lookup (r, n) ≠ none ∧ s.rbc2Outputs.lookup (r, n) ≠ some v)

/-- Port of `das_view_allows`: the view of round `r` contains a quorum, and the outputs different
from any value other than `v` form a weak quorum. -/
def Allows (r : ℕ) (v : ConsensusVal) (s : Node) : Prop :=
  IsQuorum (s.received r) ∧ ∀ w, w ≠ v → IsWeakQuorum (s.dissent r w)

/-- A decision compatible with `v`. -/
def Compat (d : Decision) (v : ConsensusVal) : Prop :=
  d = .committed v ∨ d = .maybeCommitted v ∨ d = .uncommitted

/-- The decision `d'` follows the decision `d`: an uncommitted or committed decision is kept, and
a maybe-commit of `x` is followed by a decision compatible with `x`. -/
def Follows : Decision → Decision → Prop
  | .undecided, _ => True
  | .uncommitted, d' => d' = .uncommitted
  | .committed x, d' => d' = .committed x
  | .maybeCommitted x, d' => Compat d' x

omit [ConsensusCommittee] in
theorem ViewIncl.received {r : ℕ} {s t : Node} (h : ViewIncl r s t) :
    s.received r ⊆ t.received r := by
  intro n hn
  simp only [Node.received, List.mem_filter, decide_eq_true_eq] at hn ⊢
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hn.2
  exact ⟨hn.1, by rw [h n x hx]; simp⟩

omit [ConsensusCommittee] in
theorem ViewIncl.supp {r : ℕ} {s t : Node} (h : ViewIncl r s t) (v : ConsensusVal) :
    s.supp r v ⊆ t.supp r v := by
  intro n hn
  simp only [Node.supp, List.mem_filter, decide_eq_true_eq] at hn ⊢
  exact ⟨hn.1, h n v hn.2⟩

omit [ConsensusCommittee] in
theorem ViewIncl.dissent {r : ℕ} {s t : Node} (h : ViewIncl r s t) (v : ConsensusVal) :
    s.dissent r v ⊆ t.dissent r v := by
  intro n hn
  simp only [Node.dissent, List.mem_filter, decide_eq_true_eq] at hn ⊢
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hn.2.1
  rw [hx] at hn
  exact ⟨hn.1, by rw [h n x hx]; simp, by rw [h n x hx]; exact hn.2.2⟩

omit [ConsensusCommittee] [ConsensusParticipant] in
theorem ViewIncl.refl (r : ℕ) (s : Node) : ViewIncl r s s := fun _ _ h => h

omit [ConsensusCommittee] [ConsensusParticipant] in
theorem ViewIncl.trans {r : ℕ} {s t u : Node} (h1 : ViewIncl r s t) (h2 : ViewIncl r t u) :
    ViewIncl r s u := fun n x h => h2 n x (h1 n x h)

theorem commitPre_iff_supp {r : ℕ} {v : ConsensusVal} {s : Node} :
    s.CommitPre r v ↔ IsQuorum (s.supp r v) := commitPre_iff

theorem maybeCommitPre_iff' {r : ℕ} {v : ConsensusVal} {s : Node} :
    s.MaybeCommitPre r v ↔ IsQuorum (s.received r) ∧ ¬ IsWeakQuorum (s.dissent r v) :=
  maybeCommitPre_iff

theorem uncommittedPre_iff' {r : ℕ} {s : Node} :
    s.UncommittedPre r ↔ IsQuorum (s.received r) ∧
      ∀ n ∈ participants, ∀ x, s.rbc2Outputs.lookup (r, n) = some x →
        IsWeakQuorum (s.dissent r x) :=
  uncommittedPre_iff

omit [ConsensusCommittee] in
theorem mem_supp {r : ℕ} {v : ConsensusVal} {s : Node} {n : ℕ} :
    n ∈ s.supp r v ↔ n ∈ participants ∧ s.rbc2Outputs.lookup (r, n) = some v := by
  simp [Node.supp]

omit [ConsensusCommittee] in
theorem mem_dissent {r : ℕ} {v : ConsensusVal} {s : Node} {n : ℕ} :
    n ∈ s.dissent r v ↔ n ∈ participants ∧ ∃ x, s.rbc2Outputs.lookup (r, n) = some x ∧ x ≠ v := by
  simp only [Node.dissent, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 h2
    exact ⟨h1, x, hx, fun e => h3 (e ▸ hx)⟩
  · rintro ⟨h1, x, hx, hne⟩
    exact ⟨h1, by simp [hx], by rw [hx]; exact fun e => hne (Option.some.inj e)⟩

omit [ConsensusCommittee] in
/-- The supporters of `w` dissent from any other value. -/
theorem supp_subset_dissent {r : ℕ} {v w : ConsensusVal} (h : w ≠ v) (s : Node) :
    s.supp r w ⊆ s.dissent r v := fun n hn => by
  rw [mem_supp] at hn
  exact mem_dissent.2 ⟨hn.1, w, hn.2, h⟩

variable [ConsensusNodeAssump] [ConsensusAssump]

/-- Two values supported by a quorum and a weak quorum are equal. -/
theorem eq_of_supp {r : ℕ} {v w : ConsensusVal} {s : Node} (h1 : IsQuorum (s.supp r v))
    (h2 : IsWeakQuorum (s.supp r w)) : v = w := by
  obtain ⟨n, hn1, hn2⟩ := quorum_weak_quorum_overlap h1 h2
  rw [mem_supp] at hn1 hn2
  exact Option.some.inj (hn1.2.symm.trans hn2.2)

omit [ConsensusNodeAssump] [ConsensusAssump] in
/-- A value supported by a weak quorum is the only one that may be maybe committed. -/
theorem eq_of_maybe {r : ℕ} {v w : ConsensusVal} {s : Node} (h : IsWeakQuorum (s.supp r w))
    (hm : s.MaybeCommitPre r v) : v = w := by
  by_contra hne
  exact (maybeCommitPre_iff'.1 hm).2
    (is_weak_quorum_superset h (supp_subset_dissent (Ne.symm hne) s))

/-- `UncommittedPre` is preserved when the view grows. -/
theorem ViewIncl.uncommittedPre {r : ℕ} {s t : Node} (h : ViewIncl r s t)
    (hu : s.UncommittedPre r) : t.UncommittedPre r := by
  rw [uncommittedPre_iff'] at hu ⊢
  refine ⟨is_quorum_superset hu.1 h.received, fun n hn x hx => ?_⟩
  by_cases hex : ∃ m ∈ participants, s.rbc2Outputs.lookup (r, m) = some x
  · obtain ⟨m, hm, hmx⟩ := hex
    exact is_weak_quorum_superset (hu.2 m hm x hmx) (h.dissent x)
  · push Not at hex
    refine quorum_is_weak_quorum (is_quorum_superset hu.1 fun m hm => ?_)
    simp only [Node.received, List.mem_filter, decide_eq_true_eq] at hm
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hm.2
    exact mem_dissent.2 ⟨hm.1, y, h m y hy, fun e => hex m hm.1 (e ▸ hy)⟩

omit [ConsensusNodeAssump] [ConsensusAssump] [ConsensusCommittee] in
theorem mem_rbc2Values {r : ℕ} {s : Node} {x : ConsensusVal} :
    x ∈ s.rbc2Values r ↔ ∃ n ∈ participants, s.rbc2Outputs.lookup (r, n) = x := by
  simp [rbc2Values]

variable [ConsensusValSerial] in
/-- Port of `das_allows_decision`, for the free decision rule: after `decideRoundFree`, a view
that allows `v` has a decision compatible with `v`. -/
theorem decideRoundFree_compat {r : ℕ} {v : ConsensusVal} {u : Node} (ha : u.Allows r v) :
    Compat ((u.decideRoundFree r).decision r) v := by
  have hcv : ∀ w, u.CommitPre r w → w = v := fun w hw => by
    by_contra hne
    obtain ⟨n, hn1, hn2⟩ := quorum_weak_quorum_overlap (commitPre_iff_supp.1 hw) (ha.2 w hne)
    rw [mem_supp] at hn1
    obtain ⟨-, x, hx, hxw⟩ := mem_dissent.1 hn2
    exact hxw (Option.some.inj (hx.symm.trans hn1.2))
  have hmv : ∀ w, u.MaybeCommitPre r w → w = v := fun w hw => by
    by_contra hne
    exact (maybeCommitPre_iff'.1 hw).2 (ha.2 w hne)
  rcases h1 : (u.rbc2Values r).find? (fun v => decide (u.CommitPre r v)) with _ | w
  · rcases h2 : (u.rbc2Values r).find? (fun v => decide (u.MaybeCommitPre r v)) with _ | w
    · have hU : u.UncommittedPre r := by
        rw [uncommittedPre_iff']
        refine ⟨ha.1, fun n hn x hx => ?_⟩
        by_cases hxv : x = v
        · subst hxv
          by_contra hw
          have hm : u.MaybeCommitPre r x := maybeCommitPre_iff'.2 ⟨ha.1, hw⟩
          have hmem : x ∈ u.rbc2Values r := mem_rbc2Values.2 ⟨n, hn, hx⟩
          have := List.find?_eq_none.1 h2 x hmem
          simp [hm] at this
        · exact ha.2 x hxv
      have e : u.decideRoundFree r = u.setDecision r .uncommitted := by
        simp [decideRoundFree_eq, decideRoundFreeSpec, h1, h2, hU]
      rw [e, decision_setDecision]
      exact .inr (.inr rfl)
    · have hw : u.MaybeCommitPre r w := by simpa using List.find?_some h2
      obtain rfl := hmv w hw
      by_cases hc : u.decision r = .committed w
      · have e : u.decideRoundFree r = u := by
          simp [decideRoundFree_eq, decideRoundFreeSpec, h1, h2, hc]
        rw [e]
        exact .inl hc
      · have e : u.decideRoundFree r = u.setDecision r (.maybeCommitted w) := by
          simp [decideRoundFree_eq, decideRoundFreeSpec, h1, h2, hc]
        rw [e, decision_setDecision]
        exact .inr (.inl rfl)
  · have hw : u.CommitPre r w := by simpa using List.find?_some h1
    obtain rfl := hcv w hw
    have e : u.decideRoundFree r = u.setDecision r (.committed w) := by
      simp [decideRoundFree_eq, decideRoundFreeSpec, h1]
    rw [e, decision_setDecision]
    exact .inl rfl

variable [ConsensusValSerial] in
/-- After `decideRoundFree`, a view where `v` can be committed is committed to `v`. -/
theorem decideRoundFree_commit {r : ℕ} {v : ConsensusVal} {u : Node} (hc : u.CommitPre r v) :
    (u.decideRoundFree r).decision r = .committed v := by
  rcases h1 : (u.rbc2Values r).find? (fun v => decide (u.CommitPre r v)) with _ | w
  · have hmem : v ∈ u.rbc2Values r := by
      obtain ⟨n, hn, -⟩ := quorum_exists_honest (commitPre_iff_supp.1 hc)
      rw [mem_supp] at hn
      exact mem_rbc2Values.2 ⟨n, hn.1, hn.2⟩
    have := List.find?_eq_none.1 h1 v hmem
    simp [hc] at this
  · have hw : u.CommitPre r w := by simpa using List.find?_some h1
    have e : u.decideRoundFree r = u.setDecision r (.committed w) := by
      simp [decideRoundFree_eq, decideRoundFreeSpec, h1]
    rw [e, decision_setDecision, eq_of_supp (commitPre_iff_supp.1 hw)
      (quorum_is_weak_quorum (commitPre_iff_supp.1 hc))]

variable [ConsensusValSerial] in
/-- After `decideRoundFree`, an uncommitted view is uncommitted. -/
theorem decideRoundFree_unc (f : ℕ) [StandardConfig f] {r : ℕ} {u : Node}
    (hu : u.UncommittedPre r) : (u.decideRoundFree r).decision r = .uncommitted := by
  have h1 : (u.rbc2Values r).find? (fun v => decide (u.CommitPre r v)) = none :=
    List.find?_eq_none.2 fun x _ => by simp [das_uncommitted_no_commit hu]
  have h2 : (u.rbc2Values r).find? (fun v => decide (u.MaybeCommitPre r v)) = none :=
    List.find?_eq_none.2 fun x _ => by simp [das_uncommitted_no_maybecommit f hu]
  have e : u.decideRoundFree r = u.setDecision r .uncommitted := by
    simp [decideRoundFree_eq, decideRoundFreeSpec, h1, h2, hu]
  rw [e, decision_setDecision]

omit [ConsensusNodeAssump] [ConsensusAssump] [ConsensusParticipant] [ConsensusCommittee] in
theorem adopted_some {r : ℕ} {u : Node} {x : ConsensusVal} (h : u.adopted r = some x) :
    ∃ r', r = r' + 1 ∧ (u.decision r' = .committed x ∨ u.decision r' = .maybeCommitted x) := by
  cases r with
  | zero => cases h
  | succ r' =>
    refine ⟨r', rfl, ?_⟩
    simp only [adopted] at h
    split at h <;> simp_all

omit [ConsensusNodeAssump] [ConsensusAssump] [ConsensusParticipant] [ConsensusCommittee] in
theorem adopted_none {r : ℕ} {u : Node} (hp : u.prevDecided r = true) (h : u.adopted r = none) :
    ∀ r', r = r' + 1 → u.decision r' = .uncommitted := by
  rintro r' rfl
  simp only [prevDecided, decide_eq_true_eq] at hp
  cases hd : u.decision r' with
  | undecided => exact absurd hd hp
  | uncommitted => rfl
  | committed x => simp [adopted, hd] at h
  | maybeCommitted x => simp [adopted, hd] at h

omit [ConsensusNodeAssump] [ConsensusAssump] [ConsensusParticipant] [ConsensusCommittee] in
theorem adopted_of_decision {r' : ℕ} {u : Node} {w : ConsensusVal}
    (h : u.decision r' = .committed w ∨ u.decision r' = .maybeCommitted w) :
    u.adopted (r' + 1) = some w := by
  rcases h with h | h <;> simp [adopted, h]

omit [ConsensusNodeAssump] [ConsensusAssump] in
variable [ConsensusValSerial] in
/-- The cases of a decision step. -/
theorem decideRound_spec (r : ℕ) (u : Node) :
    u.decideRound r = u ∨ (u.prevDecided r = true ∧
      ((∃ x, u.adopted r = some x ∧ u.CommitPre r x ∧
          u.decideRound r = u.setDecision r (.committed x)) ∨
        (u.adopted r = none ∧ u.decideRound r = u.decideRoundFree r))) := by
  by_cases hp : u.prevDecided r = true
  · rcases ha : u.adopted r with _ | x
    · exact .inr ⟨hp, .inr ⟨rfl, by simp [decideRound, decideRoundAdopt, hp, ha]⟩⟩
    · by_cases hc : u.CommitPre r x
      · exact .inr ⟨hp, .inl ⟨x, rfl, hc, by simp [decideRound, decideRoundAdopt, hp, ha, hc]⟩⟩
      · exact .inl (by simp [decideRound, decideRoundAdopt, hp, ha, hc])
  · exact .inl (by simp [decideRound, hp])

/-- Invariants of the decisions of an honest node. -/
structure OK (s : Node) : Prop where
  commit : ∀ r v, s.decision r = .committed v → IsQuorum (s.supp r v)
  maybe : ∀ r v, s.decision r = .maybeCommitted v →
    IsQuorum (s.received r) ∧ IsWeakQuorum (s.supp r v)
  unc : ∀ r, s.decision r = .uncommitted → s.UncommittedPre r
  order : ∀ r, s.decision (r + 1) ≠ .undecided → s.decision r ≠ .undecided
  free : ∀ r, s.decision (r + 1) ≠ .undecided → (∀ v, s.decision (r + 1) ≠ .committed v) →
    s.decision r = .uncommitted
  adopt : ∀ r x w, s.decision (r + 1) = .committed x →
    (s.decision r = .committed w ∨ s.decision r = .maybeCommitted w) → x = w

omit [ConsensusNodeAssump] [ConsensusAssump] in
theorem OK.init : Node.init.OK := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all [Node.init, decision]

/-- The invariants are preserved when the RBC2 outputs grow. -/
theorem OK.grow {s s' : Node} (hd : ∀ r, s'.decision r = s.decision r)
    (hg : ∀ r, ViewIncl r s s') (h : s.OK) : s'.OK where
  commit r v e := is_quorum_superset (h.commit r v ((hd r) ▸ e)) ((hg r).supp v)
  maybe r v e := by
    obtain ⟨h1, h2⟩ := h.maybe r v ((hd r) ▸ e)
    exact ⟨is_quorum_superset h1 (hg r).received, is_weak_quorum_superset h2 ((hg r).supp v)⟩
  unc r e := (hg r).uncommittedPre (h.unc r ((hd r) ▸ e))
  order r e := by rw [hd] at e ⊢; exact h.order r e
  free r e1 e2 := by
    rw [hd] at e1 ⊢
    exact h.free r e1 fun v => by rw [← hd]; exact e2 v
  adopt r x w e1 e2 := by rw [hd] at e1 e2; exact h.adopt r x w e1 e2

omit [ConsensusNodeAssump] [ConsensusAssump] [ConsensusParticipant] [ConsensusCommittee] in
theorem decision_set (u : Node) (r r' : ℕ) (d : Decision) :
    (u.setDecision r d).decision r' = if r' = r then d else u.decision r' := by
  split_ifs with h
  · rw [h, decision_setDecision]
  · exact decision_setDecision_ne d (Ne.symm h)

/-- A decision step that sets the decision of round `r0` to `d` preserves the invariants, if `d`
satisfies its precondition and follows the value adopted in round `r0`. -/
theorem OK.setDecision (f : ℕ) [StandardConfig f] {u : Node} {r0 : ℕ} {d : Decision}
    (h : u.OK) (hp : u.prevDecided r0 = true) (hd : d ≠ .undecided)
    (hcommit : ∀ v, d = .committed v → u.CommitPre r0 v ∧ ∀ w, u.adopted r0 = some w → v = w)
    (hmaybe : ∀ v, d = .maybeCommitted v → u.MaybeCommitPre r0 v ∧ u.adopted r0 = none)
    (hunc : d = .uncommitted → u.UncommittedPre r0 ∧ u.adopted r0 = none) :
    (u.setDecision r0 d).OK := by
  -- the new decision of `r0`, if the old one was uncommitted
  have hstay : u.decision r0 = .uncommitted → d = .uncommitted := fun e => by
    have hU := h.unc r0 e
    cases d with
    | undecided => exact absurd rfl hd
    | uncommitted => rfl
    | committed v => exact absurd (hcommit v rfl).1 (das_uncommitted_no_commit hU)
    | maybeCommitted v => exact absurd (hmaybe v rfl).1 (das_uncommitted_no_maybecommit f hU)
  -- the new decision of `r0` is compatible with the old one
  have hkeep : ∀ w, (u.decision r0 = .committed w ∨ u.decision r0 = .maybeCommitted w) →
      ∀ w', (d = .committed w' ∨ d = .maybeCommitted w') → w' = w := by
    intro w hw w' hw'
    have hws : IsWeakQuorum (u.supp r0 w) := by
      rcases hw with hw | hw
      · exact quorum_is_weak_quorum (h.commit r0 w hw)
      · exact (h.maybe r0 w hw).2
    rcases hw' with rfl | rfl
    · exact eq_of_supp (commitPre_iff_supp.1 (hcommit w' rfl).1) hws
    · exact eq_of_maybe hws (hmaybe w' rfl).1
  have dec := decision_set u r0
  refine ⟨fun r v e => ?_, fun r v e => ?_, fun r e => ?_, fun r e => ?_, fun r e1 e2 => ?_,
    fun r x w e1 e2 => ?_⟩
  · rw [dec] at e
    split_ifs at e with hr
    · subst hr
      exact commitPre_iff_supp.1 (hcommit v e).1
    · exact h.commit r v e
  · rw [dec] at e
    split_ifs at e with hr
    · subst hr
      have hm := (hmaybe v e).1
      exact ⟨(maybeCommitPre_iff'.1 hm).1, das_maybecommit_weak_quorum f hm⟩
    · exact h.maybe r v e
  · rw [dec] at e
    split_ifs at e with hr
    · subst hr
      exact (hunc e).1
    · exact h.unc r e
  · rw [dec] at e ⊢
    by_cases h1 : r + 1 = r0
    · subst h1
      simp only [show r ≠ r + 1 by omega, ↓reduceIte]
      simpa [prevDecided] using hp
    · simp only [h1, ↓reduceIte] at e
      by_cases h2 : r = r0
      · simp only [h2, ↓reduceIte]
        exact hd
      · simp only [h2, ↓reduceIte]
        exact h.order r e
  · have e2' : ∀ v, (if r + 1 = r0 then d else u.decision (r + 1)) ≠ .committed v := fun v => by
      rw [← dec]; exact e2 v
    rw [dec] at e1 ⊢
    by_cases h1 : r + 1 = r0
    · subst h1
      simp only [↓reduceIte] at e1 e2'
      simp only [show r ≠ r + 1 by omega, ↓reduceIte]
      have hnone : u.adopted (r + 1) = none := by
        cases d with
        | undecided => exact absurd rfl hd
        | uncommitted => exact (hunc rfl).2
        | committed v => exact absurd rfl (e2' v)
        | maybeCommitted v => exact (hmaybe v rfl).2
      exact adopted_none hp hnone r rfl
    · simp only [h1, ↓reduceIte] at e1 e2'
      by_cases h2 : r = r0
      · subst h2
        simp only [↓reduceIte]
        exact hstay (h.free r e1 e2')
      · simp only [h2, ↓reduceIte]
        exact h.free r e1 e2'
  · rw [dec] at e1 e2
    split_ifs at e1 e2 with h1 h2 h2
    · omega
    · subst h1
      exact (hcommit x e1).2 w (adopted_of_decision e2)
    · subst h2
      have hold := h.order r (by rw [e1]; simp)
      cases hu : u.decision r with
      | undecided => exact absurd hu hold
      | uncommitted =>
        rw [hstay hu] at e2
        rcases e2 with e2 | e2 <;> cases e2
      | committed w' =>
        rw [h.adopt r x w' e1 (.inl hu)]
        exact (hkeep w' (.inl hu) w e2).symm
      | maybeCommitted w' =>
        rw [h.adopt r x w' e1 (.inr hu)]
        exact (hkeep w' (.inr hu) w e2).symm
    · exact h.adopt r x w e1 e2

variable [ConsensusValSerial] in
/-- A decision step preserves the invariants. -/
theorem OK.decideRound (f : ℕ) [StandardConfig f] {u : Node} (h : u.OK) (r0 : ℕ) :
    (u.decideRound r0).OK := by
  rcases decideRound_spec r0 u with e | ⟨hp, ⟨x, hx, hc, e⟩ | ⟨hn, e⟩⟩ <;> rw [e]
  · exact h
  · refine h.setDecision f hp (by simp) (fun v ev => ?_) (fun v ev => by cases ev)
      (fun ev => by cases ev)
    cases ev
    exact ⟨hc, fun w hw => Option.some.inj (hx.symm.trans hw)⟩
  · rcases decideRoundFree_cases r0 u with e' | ⟨v, hv, e'⟩ | ⟨v, hv, -, e'⟩ | ⟨hv, e'⟩ <;>
      rw [e']
    · exact h
    · exact h.setDecision f hp (by simp) (fun v' ev => by
        cases ev; exact ⟨hv, fun w hw => by rw [hn] at hw; cases hw⟩)
        (fun _ ev => by cases ev) (fun ev => by cases ev)
    · exact h.setDecision f hp (by simp) (fun _ ev => by cases ev)
        (fun v' ev => by cases ev; exact ⟨hv, hn⟩) (fun ev => by cases ev)
    · exact h.setDecision f hp (by simp) (fun _ ev => by cases ev) (fun _ ev => by cases ev)
        (fun _ => ⟨hv, hn⟩)

variable [ConsensusValSerial] in
/-- The decision steps preserve the invariants. -/
theorem OK.decideAll (f : ℕ) [StandardConfig f] {u : Node} (h : u.OK) : u.decideAll.OK := by
  unfold Node.decideAll
  generalize List.range (u.actRound + 1) = L
  induction L generalizing u with
  | nil => exact h
  | cons a L ih => exact ih (h.decideRound f a)

omit [ConsensusNodeAssump] [ConsensusAssump] in
variable [ConsensusValSerial] in
/-- Deciding the rounds of an increasing list `L`: the decision of a round `r ∈ L` is the result
of one decision step from a node with the same RBC2 outputs and decision of round `r`, and whose
decisions of the earlier rounds are the final ones. -/
theorem foldl_decideRound_prefix (r : ℕ) :
    ∀ (L : List ℕ), L.Pairwise (· < ·) → r ∈ L → ∀ s : Node, ∃ t : Node,
      t.rbc2Outputs = s.rbc2Outputs ∧ t.decision r = s.decision r ∧
      (∀ r' < r, t.decision r' = (L.foldl (fun s r => s.decideRound r) s).decision r') ∧
      (L.foldl (fun s r => s.decideRound r) s).decision r = (t.decideRound r).decision r := by
  intro L
  induction L with
  | nil => intro _ h; cases h
  | cons a L ih =>
    intro hL hr s
    obtain ⟨ha, hL⟩ := List.pairwise_cons.1 hL
    have hnd : L.Nodup := hL.imp (fun h => ne_of_lt h) |>.nodup
    rw [List.foldl_cons]
    by_cases hra : r = a
    · subst hra
      refine ⟨s, rfl, rfl, fun r' hr' => ?_, ?_⟩
      · obtain ⟨_, _, _, e⟩ := foldl_decideRound_decision r' L hnd (s.decideRound r)
        have hr'L : r' ∉ L := fun h => absurd (ha r' h) (by omega)
        rw [e, ite_eq_right hr'L, decision_decideRound_ne (by omega)]
      · obtain ⟨_, _, _, e⟩ := foldl_decideRound_decision r L hnd (s.decideRound r)
        have hrL : r ∉ L := fun h => absurd (ha r h) (lt_irrefl r)
        rw [e, ite_eq_right hrL]
    · obtain ⟨t, h1, h2, h3, h4⟩ :=
        ih hL ((List.mem_cons.1 hr).resolve_left hra) (s.decideRound a)
      rw [rbc2Outputs_decideRound] at h1
      rw [decision_decideRound_ne (Ne.symm hra)] at h2
      exact ⟨t, h1, h2, h3, h4⟩

omit [ConsensusNodeAssump] [ConsensusAssump] in
variable [ConsensusValSerial] in
theorem decideAll_prefix {r : ℕ} (s : Node) (hr : r ≤ s.actRound) : ∃ t : Node,
    t.rbc2Outputs = s.rbc2Outputs ∧ t.decision r = s.decision r ∧
    (∀ r' < r, t.decision r' = s.decideAll.decision r') ∧
    s.decideAll.decision r = (t.decideRound r).decision r :=
  foldl_decideRound_prefix r _ List.pairwise_lt_range (List.mem_range.2 (by omega)) s

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [ConsensusAssump] in
theorem Follows.ne_undecided {d d' : Decision} (h : Follows d d') (hd : d ≠ .undecided) :
    d' ≠ .undecided := by
  cases d with
  | undecided => exact absurd rfl hd
  | uncommitted => rw [h]; simp
  | committed x => rw [h]; simp
  | maybeCommitted x => rcases h with h | h | h <;> rw [h] <;> simp

variable [ConsensusValSerial] in
/-- Port of `das_decision_transfer`: if node `t` has received the RBC2 outputs of node `s` in the
rounds `r ≤ R`, then after deciding, its decisions in these rounds follow those of `s`. -/
theorem decision_transfer (f : ℕ) [StandardConfig f] {s t : Node} (hs : s.OK) {R : ℕ}
    (hR : R ≤ t.actRound) (hincl : ∀ r ≤ R, ViewIncl r s t) :
    ∀ r ≤ R, Follows (s.decision r) (t.decideAll.decision r) := by
  intro r
  induction r with
  | zero =>
    intro hr
    obtain ⟨u, hu1, -, -, hu4⟩ := decideAll_prefix t (r := 0) (by omega)
    have hv : ViewIncl 0 s u := fun n x h => by rw [hu1]; exact hincl 0 hr n x h
    have hfree : u.decideRound 0 = u.decideRoundFree 0 := by
      simp [decideRound, decideRoundAdopt, prevDecided, adopted]
    rw [hu4, hfree]
    cases hd : s.decision 0 with
    | undecided => trivial
    | uncommitted => exact decideRoundFree_unc f (hv.uncommittedPre (hs.unc 0 hd))
    | committed x =>
      exact decideRoundFree_commit (commitPre_iff_supp.2
        (is_quorum_superset (hs.commit 0 x hd) (hv.supp x)))
    | maybeCommitted x =>
      obtain ⟨h1, h2⟩ := hs.maybe 0 x hd
      exact decideRoundFree_compat ⟨is_quorum_superset h1 hv.received, fun w hw =>
        is_weak_quorum_superset h2 (List.Subset.trans (supp_subset_dissent (Ne.symm hw) s)
            (hv.dissent w))⟩
  | succ r ih =>
    intro hr
    obtain ⟨u, hu1, -, hu3, hu4⟩ := decideAll_prefix t (r := r + 1) (by omega)
    have hv : ViewIncl (r + 1) s u := fun n x h => by rw [hu1]; exact hincl (r + 1) hr n x h
    have ih' := ih (by omega)
    rw [← hu3 r (by omega)] at ih'
    -- the free decision rule applies if the previous round is uncommitted
    have hfree : s.decision r = .uncommitted →
        u.decideRound (r + 1) = u.decideRoundFree (r + 1) := fun e => by
      rw [e] at ih'
      change u.decision r = .uncommitted at ih'
      simp [decideRound, decideRoundAdopt, prevDecided, adopted, ih']
    rw [hu4]
    cases hd : s.decision (r + 1) with
    | undecided => trivial
    | uncommitted =>
      rw [hfree (hs.free r (by rw [hd]; simp) (fun v => by rw [hd]; simp))]
      exact decideRoundFree_unc f (hv.uncommittedPre (hs.unc _ hd))
    | maybeCommitted x =>
      rw [hfree (hs.free r (by rw [hd]; simp) (fun v => by rw [hd]; simp))]
      obtain ⟨h1, h2⟩ := hs.maybe _ x hd
      exact decideRoundFree_compat ⟨is_quorum_superset h1 hv.received, fun w hw =>
        is_weak_quorum_superset h2 (List.Subset.trans (supp_subset_dissent (Ne.symm hw) s)
            (hv.dissent w))⟩
    | committed x =>
      have hc : u.CommitPre (r + 1) x :=
        commitPre_iff_supp.2 (is_quorum_superset (hs.commit _ x hd) (hv.supp x))
      have hprev := hs.order r (by rw [hd]; simp)
      have hp : u.prevDecided (r + 1) = true := by
        simpa [prevDecided] using ih'.ne_undecided hprev
      cases hu : u.adopted (r + 1) with
      | none =>
        have e : u.decideRound (r + 1) = u.decideRoundFree (r + 1) := by
          simp [decideRound, decideRoundAdopt, hp, hu]
        rw [e]
        exact decideRoundFree_commit hc
      | some w =>
        obtain ⟨r', hr', hw⟩ := adopted_some hu
        rw [show r' = r by omega] at hw
        have hxw : x = w := by
          cases hsr : s.decision r with
          | undecided => exact absurd hsr hprev
          | uncommitted =>
            rw [hsr] at ih'
            change u.decision r = .uncommitted at ih'
            rcases hw with hw | hw <;> rw [ih'] at hw <;> cases hw
          | committed y =>
            rw [hsr] at ih'
            change u.decision r = .committed y at ih'
            rw [hs.adopt r x y hd (.inl hsr)]
            rcases hw with hw | hw <;> rw [ih'] at hw <;> cases hw
            rfl
          | maybeCommitted y =>
            rw [hsr] at ih'
            rw [hs.adopt r x y hd (.inr hsr)]
            rcases ih' with e | e | e <;> rcases hw with hw | hw <;> rw [e] at hw <;>
              cases hw <;> rfl
        subst hxw
        have e : u.decideRound (r + 1) = u.setDecision (r + 1) (.committed x) := by
          simp [decideRound, decideRoundAdopt, hp, hu, hc]
        rw [e, decision_setDecision]
        rfl

omit [ConsensusNodeAssump] [ConsensusAssump] in
variable [ConsensusValSerial] in
/-- A view with a quorum of outputs is decided by the free decision rule. -/
theorem decideRoundFree_decided {r : ℕ} {u : Node} (hq : IsQuorum (u.received r)) :
    (u.decideRoundFree r).decision r ≠ .undecided := by
  rcases h1 : (u.rbc2Values r).find? (fun v => decide (u.CommitPre r v)) with _ | w
  · rcases h2 : (u.rbc2Values r).find? (fun v => decide (u.MaybeCommitPre r v)) with _ | w
    · have hU : u.UncommittedPre r := by
        rw [uncommittedPre_iff']
        refine ⟨hq, fun n hn x hx => ?_⟩
        by_contra hw
        have hm : u.MaybeCommitPre r x := maybeCommitPre_iff'.2 ⟨hq, hw⟩
        have := List.find?_eq_none.1 h2 x (mem_rbc2Values.2 ⟨n, hn, hx⟩)
        simp [hm] at this
      have e : u.decideRoundFree r = u.setDecision r .uncommitted := by
        simp [decideRoundFree_eq, decideRoundFreeSpec, h1, h2, hU]
      rw [e, decision_setDecision]
      simp
    · by_cases hc : u.decision r = .committed w
      · have e : u.decideRoundFree r = u := by
          simp [decideRoundFree_eq, decideRoundFreeSpec, h1, h2, hc]
        rw [e, hc]
        simp
      · have e : u.decideRoundFree r = u.setDecision r (.maybeCommitted w) := by
          simp [decideRoundFree_eq, decideRoundFreeSpec, h1, h2, hc]
        rw [e, decision_setDecision]
        simp
  · have e : u.decideRoundFree r = u.setDecision r (.committed w) := by
      simp [decideRoundFree_eq, decideRoundFreeSpec, h1]
    rw [e, decision_setDecision]
    simp

omit [ConsensusNodeAssump] [ConsensusAssump] [ConsensusParticipant] [ConsensusCommittee] in
/-- The RBC1 input of a decided round. -/
theorem rbc1Input_some {s : Node} {r : ℕ} (hp : s.proposal ≠ none)
    (hd : ∀ ρ, r = ρ + 1 → s.decision ρ ≠ .undecided) : s.rbc1Input r ≠ none := by
  cases r with
  | zero => exact hp
  | succ ρ =>
    have := hd ρ rfl
    unfold rbc1Input
    cases h : s.decision ρ with
    | undecided => exact absurd h this
    | uncommitted => simpa [h] using hp
    | committed v => simp [h]
    | maybeCommitted v => simp [h]

omit [ConsensusNodeAssump] [ConsensusAssump] in
/-- Rounds are decided in order. -/
theorem OK.decided_le {s : Node} (h : s.OK) {a b : ℕ} (ha : s.decision a ≠ .undecided)
    (hb : b ≤ a) : s.decision b ≠ .undecided := by
  induction a with
  | zero => obtain rfl : b = 0 := by omega
            exact ha
  | succ a ih =>
    rcases Nat.lt_or_ge b (a + 1) with hlt | hge
    · exact ih (h.order a ha) (by omega)
    · obtain rfl : b = a + 1 := by omega
      exact ha

end Views

end Node

section Reachable

attribute [local instance_reducible] impl

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig] [TroConfig] {f : ℕ} [StandardConfig f]

/-- The invariants of the decisions hold at every node of every reachable state. -/
theorem das_node_ok {st : (impl f).State} (hval : (impl f).sem.ValidState st) (n : ℕ) :
    ((impl f).node st n).OK :=
  das_node_decision_induction (P := Node.OK) Node.OK.init
    (fun _ _ hd hg h => h.grow hd (fun r k x hx => hg (r, k) x hx))
    (fun _ h => h.decideAll f) hval n

omit [ConsensusAssump] [StandardConfig f] [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
theorem Node.actMsgs_decideAll (b : Node) : b.decideAll.actMsgs = b.actMsgs := by
  obtain ⟨ds, e⟩ := Node.decideAll_eq b
  rw [e]

omit [ConsensusAssump] [StandardConfig f] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
theorem Node.troMaxRound_recvRbcOutput (s : Node) (i : RbcId) (p : ByteString) :
    (s.recvRbcOutput i p).troMaxRound = s.troMaxRound ∧
      (s.recvRbcOutput i p).actRound = s.actRound ∧ (s.recvRbcOutput i p).actMsgs = s.actMsgs := by
  unfold Node.recvRbcOutput
  split
  · split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

omit [ConsensusAssump] in
/-- The received `Activated` messages only grow. -/
theorem step_actMsgs_mono {st st' : (impl f).State} (hstep : (impl f).sem.step st st') (n : ℕ) :
    ((impl f).node st n).actMsgs ⊆ ((impl f).node st' n).actMsgs := by
  cases step_cases hstep with
  | stutter hn | rbcActivate _ _ hn | rbcBroadcast _ _ hn | rbcByz _ _ _ hn
  | troActivate _ _ hn | troVote _ _ hn | troPropose _ _ hn | troAdversary _ hn =>
    rw [hn]
  | @act m _ _ _ _ _ hn hn' _ _ hsub =>
    by_cases e : n = m
    · subst e
      rw [hn]
      exact hsub
    · rw [hn' _ e]
  | @addValidVote m _ _ _ hn hn' _ _ | @propose m _ _ _ hn hn' _ _ | @decide m _ _ hn hn' _ _
  | @«return» m _ _ _ _ hn hn' _ _ | @rbcDeliver m _ _ _ _ _ _ hn hn' _ _
  | @troDeliver m _ _ _ _ _ _ _ _ _ hn hn' _ _ =>
    by_cases e : n = m
    · subst e
      rw [hn]
      first
      | exact List.Subset.refl _
      | rw [Node.propose_ite]
      | rw [Node.actMsgs_decideAll]
      | rw [(Node.troMaxRound_recvRbcOutput _ _ _).2.2]
    · rw [hn' _ e]

omit [ConsensusAssump] in
theorem das_actMsgs_mono {st st' : (impl f).State} (hr : (impl f).sem.Reachable st st') (n : ℕ) :
    ((impl f).node st n).actMsgs ⊆ ((impl f).node st' n).actMsgs := by
  induction hr with
  | refl => exact List.Subset.refl _
  | tail _ hstep ih => exact List.Subset.trans ih (step_actMsgs_mono hstep n)

omit [ConsensusAssump] in
theorem das_actRound_mono {st st' : (impl f).State} (hr : (impl f).sem.Reachable st st') (n : ℕ) :
    ((impl f).node st n).actRound ≤ ((impl f).node st' n).actRound := by
  induction hr with
  | refl => exact le_rfl
  | tail _ hstep ih => exact le_trans ih (step_actRound_mono hstep n)

omit [ConsensusAssump] in
/-- A node has received TRO outputs only in rounds below `troMaxRound`. -/
theorem das_troOutputs_lt {st : (impl f).State} (hval : (impl f).sem.ValidState st) (n r : ℕ)
    (h : ((impl f).node st n).troOutputs.lookup r ≠ none) :
    r < ((impl f).node st n).troMaxRound := by
  induction hval generalizing r with
  | init => simp [node_init, Node.init] at h
  | @step st st' _ hstep ih =>
    cases step_cases hstep with
    | stutter hn | rbcActivate _ _ hn | rbcBroadcast _ _ hn | rbcByz _ _ _ hn
    | troActivate _ _ hn | troVote _ _ hn | troPropose _ _ hn | troAdversary _ hn =>
      rw [hn] at h ⊢
      exact ih r h
    | @act m _ _ _ _ _ hn hn' _ _ =>
      by_cases e : n = m
      · subst e
        rw [hn] at h ⊢
        exact ih r h
      · rw [hn' _ e] at h ⊢
        exact ih r h
    | @addValidVote m _ _ _ hn hn' _ _ | @propose m _ _ _ hn hn' _ _
    | @«return» m _ _ _ _ hn hn' _ _ =>
      by_cases e : n = m
      · subst e
        rw [hn] at h ⊢
        first
        | exact ih r h
        | (rw [Node.propose_ite] at h ⊢; exact ih r h)
      · rw [hn' _ e] at h ⊢
        exact ih r h
    | @decide m _ _ hn hn' _ _ =>
      by_cases e : n = m
      · subst e
        obtain ⟨ds, e'⟩ := Node.decideAll_eq ((impl f).node st n)
        rw [hn, e'] at h ⊢
        exact ih r h
      · rw [hn' _ e] at h ⊢
        exact ih r h
    | @rbcDeliver m _ _ _ _ _ _ hn hn' _ _ =>
      by_cases e : n = m
      · subst e
        rw [hn, Node.recvRbcOutput_troOutputs] at h
        rw [hn, (Node.troMaxRound_recvRbcOutput _ _ _).1]
        exact ih r h
      · rw [hn' _ e] at h ⊢
        exact ih r h
    | @troDeliver m r' _ _ out _ _ _ _ _ hn hn' _ _ =>
      by_cases e : n = m
      · subst e
        rw [hn] at h ⊢
        simp only [Node.recvTroOutput] at h ⊢
        by_cases hr : r = r'
        · subst hr
          split_ifs <;> omega
        · rw [Finmap.lookup_insert_of_ne _ hr] at h
          have := ih r h
          split_ifs <;> omega
      · rw [hn' _ e] at h ⊢
        exact ih r h

omit [ConsensusAssump] in
/-- The values broadcast by honest nodes are encoded consensus values. -/
theorem das_rbc_value_encoded {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    (i : RbcId) (hi : nodeIsByz i.1 = false) {p : ByteString} (h : st.1.2.valueOf i = some p) :
    ∃ w, p = ConsensusValSerial.encode w := by
  induction hval with
  | init => simp [RbcState.valueOf, MvaImplWithRbcTro.sem, MvaImplWithRbcTro.init,
      MvaImplWithRBC.init, RbcState.init] at h
  | @step s0 s1 _ hstep ih =>
    rcases step_rbc_new_value hstep h with h | ⟨hm, -⟩ | hb
    · exact ih h
    · obtain ⟨r, w, -, hw⟩ := mem_rbcBroadcast hm
      exact ⟨w, hw⟩
    · rw [hi] at hb
      cases hb

omit [ConsensusAssump] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
theorem TroState.activations_voteAll (st : TroState) (nid : ℕ) (reqs :
    List (TroId × ConsensusVal)) :
    (st.voteAll nid reqs).activations = st.activations := by
  induction reqs generalizing st with
  | nil => rfl
  | cons q reqs ih =>
    simp only [TroState.voteAll, List.foldl_cons] at ih ⊢
    rw [ih]
    split_ifs <;> rfl

omit [ConsensusAssump] [ConsensusValSerial] [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig]
  in
theorem TroState.activations_proposeAll (st : TroState) (nid : ℕ)
    (reqs : List (TroId × ConsensusVal)) : (st.proposeAll nid reqs).activations = st.activations :=
        by
  induction reqs generalizing st with
  | nil => rfl
  | cons q reqs ih =>
    simp only [TroState.proposeAll, List.foldl_cons] at ih ⊢
    rw [ih]
    split_ifs <;> rfl

omit [ConsensusAssump] in
/-- A node activates TRO only in its activated rounds. -/
theorem das_tro_act_round {st : (impl f).State} (hval : (impl f).sem.ValidState st) {n r : ℕ}
    (h : (n, r) ∈ st.2.activations) : r ≤ ((impl f).node st n).actRound := by
  induction hval with
  | init => simp [MvaImplWithRbcTro.sem, MvaImplWithRbcTro.init, TroState.init] at h
  | @step st st' _ hstep ih =>
    have hmono := step_actRound_mono hstep n
    have key : (n, r) ∈ st.2.activations ∨ r ≤ ((impl f).node st' n).actRound := by
      cases step_cases hstep with
      | stutter _ _ ht | addValidVote _ _ _ _ _ _ ht | propose _ _ _ _ _ _ ht
      | decide _ _ _ _ _ ht | act _ _ _ _ _ _ _ _ ht | @«return» _ _ _ _ _ _ _ _ ht
      | rbcActivate _ _ _ _ ht | rbcBroadcast _ _ _ _ ht | rbcDeliver _ _ _ _ _ _ _ ht
      | rbcByz _ _ _ _ _ ht =>
        rw [ht] at h
        exact .inl h
      | @troActivate m _ _ hn _ _ ht =>
        rw [ht, TroState.mem_activateAll] at h
        rcases h with ⟨rfl, hr⟩ | h
        · refine .inr ?_
          rw [hn]
          change r ∈ List.range _ at hr
          exact Nat.lt_succ_iff.1 (List.mem_range.1 hr)
        · exact .inl h
      | troVote _ _ _ _ ht =>
        rw [ht, TroState.activations_voteAll] at h
        exact .inl h
      | troPropose _ _ _ _ ht =>
        rw [ht, TroState.activations_proposeAll] at h
        exact .inl h
      | troDeliver _ _ _ _ _ _ _ _ ht =>
        rw [ht, TroState.activations_update] at h
        exact .inl h
      | troAdversary _ _ _ ht =>
        rw [ht, TroState.activations_update] at h
        exact .inl h
    rcases key with h | h
    · exact le_trans (ih h) hmono
    · exact h

/-- A decision compatible with `v` stays compatible with `v`. -/
theorem das_compat_mono {st st' : (impl f).State} (hval : (impl f).sem.ValidState st)
    (hr : (impl f).sem.Reachable st st') (n r : ℕ) (v : ConsensusVal)
    (h : Node.Compat (((impl f).node st n).decision r) v) :
    Node.Compat (((impl f).node st' n).decision r) v := by
  induction hr with
  | refl => exact h
  | @tail mid st' hmid hstep ih =>
    have hok := das_node_ok (valid_reach_valid hval hmid) n
    set s := (impl f).node mid n with hs
    rcases step_decision hstep n with e | e
    · rw [e]
      exact ih
    · rw [e]
      have hold := ih
      rcases s.decideAll_decision_cases r with e' | ⟨w, hw, e'⟩ | ⟨w, hw, -, e'⟩ | ⟨-, e'⟩ <;>
        rw [e']
      · exact hold
      · have : w = v := by
          rcases hold with hd | hd | hd
          · exact Node.eq_of_supp (Node.commitPre_iff_supp.1 hw)
              (quorum_is_weak_quorum (hok.commit r v hd))
          · exact Node.eq_of_supp (Node.commitPre_iff_supp.1 hw) (hok.maybe r v hd).2
          · exact absurd hw (das_uncommitted_no_commit (hok.unc r hd))
        rw [this]
        exact .inl rfl
      · have : w = v := by
          rcases hold with hd | hd | hd
          · exact Node.eq_of_maybe (quorum_is_weak_quorum (hok.commit r v hd)) hw
          · exact Node.eq_of_maybe (hok.maybe r v hd).2 hw
          · exact absurd hw (das_uncommitted_no_maybecommit f (hok.unc r hd))
        rw [this]
        exact .inr (.inl rfl)
      · exact .inr (.inr rfl)

omit [ConsensusAssump] in
/-- An honest TRO vote is backed by an RBC1 output. -/
theorem das_tro_vote_rbc1 {st : (impl f).State} (hval : (impl f).sem.ValidState st) {h r : ℕ}
    {v : ConsensusVal} (hv : (h, v) ∈ (st.2.inst r).validVotes) :
    ∃ k ∈ participants, ((impl f).node st h).rbc1Outputs.lookup (r, k) = some v := by
  induction hval with
  | init => simp [MvaImplWithRbcTro.sem, MvaImplWithRbcTro.init, TroState.init, TroState.inst,
      TroInst.init] at hv
  | @step st st' hv0 hstep ih =>
    rcases step_tro_vote_new hstep hv with hv | ⟨hpre, hsame⟩
    · obtain ⟨k, hk, hl⟩ := ih hv
      refine ⟨k, hk, ?_⟩
      rw [← das_node_rbc1_mono hv0 (.single hstep) r h k (by rw [hl]; simp)]
      exact hl
    · rw [hsame]
      cases r with
      | zero => exact hpre.2
      | succ r => exact hpre.2.1

omit [ConsensusAssump] in
/-- The messages of `J`: a send by an honest node broadcasts `<Activated, r>` for the newly
activated rounds, and byzantine nodes send anything. -/
theorem step_sent {st st' : (impl f).State} (h : (impl f).sem.step st st') :
    ∀ msg ∈ st'.1.1.sent, msg ∈ st.1.1.sent ∨ nodeIsByz msg.1 = true ∨
      ∃ r ∈ ((impl f).node st msg.1).activate.2, msg.2 = encodeActivated r ∧
        (impl f).node st' msg.1 = ((impl f).node st msg.1).activate.1 := by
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
            obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
            refine .inr (.inr ⟨r, hr, rfl, ?_⟩)
            rw [List.mem_singleton.1 he1]
            change (impl f).base.node ((impl f).base.doSend nid st.1.1) nid = _
            rw [MvaImpl.node_doSend, ite_eq_left rfl]
            rfl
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

omit [ConsensusAssump] in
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

omit [ConsensusAssump] in
theorem step_troMaxRound_mono {st st' : (impl f).State} (hstep : (impl f).sem.step st st')
    (n : ℕ) : ((impl f).node st n).troMaxRound ≤ ((impl f).node st' n).troMaxRound := by
  cases step_cases hstep with
  | stutter hn | rbcActivate _ _ hn | rbcBroadcast _ _ hn | rbcByz _ _ _ hn
  | troActivate _ _ hn | troVote _ _ hn | troPropose _ _ hn | troAdversary _ hn =>
    rw [hn]
  | @act m _ _ _ _ _ hn hn' _ _ =>
    by_cases e : n = m
    · subst e
      rw [hn]
    · rw [hn' _ e]
  | @addValidVote m _ _ _ hn hn' _ _ | @propose m _ _ _ hn hn' _ _
  | @«return» m _ _ _ _ hn hn' _ _ =>
    by_cases e : n = m
    · subst e
      rw [hn]
      try (first | exact le_rfl | (rw [Node.propose_ite]))
    · rw [hn' _ e]
  | @decide m _ _ hn hn' _ _ =>
    by_cases e : n = m
    · subst e
      obtain ⟨ds, e'⟩ := Node.decideAll_eq ((impl f).node st n)
      rw [hn, e']
    · rw [hn' _ e]
  | @rbcDeliver m _ _ _ _ _ _ hn hn' _ _ =>
    by_cases e : n = m
    · subst e
      rw [hn, (Node.troMaxRound_recvRbcOutput _ _ _).1]
    · rw [hn' _ e]
  | @troDeliver m r' _ _ out _ _ _ _ _ hn hn' _ _ =>
    by_cases e : n = m
    · subst e
      rw [hn]
      simp only [Node.recvTroOutput]
      split_ifs <;> omega
    · rw [hn' _ e]

omit [ConsensusAssump] in
/-- The activated rounds of a node change only when it activates its target round. -/
theorem step_actRound_cases {st st' : (impl f).State} (hstep : (impl f).sem.step st st') (n : ℕ) :
    ((impl f).node st' n).actRound = ((impl f).node st n).actRound ∨
      (n ∈ participants ∧
        ((impl f).node st' n).actRound = ((impl f).node st n).targetRound) := by
  cases step_cases hstep with
  | stutter hn | rbcActivate _ _ hn | rbcBroadcast _ _ hn | rbcByz _ _ _ hn
  | troActivate _ _ hn | troVote _ _ hn | troPropose _ _ hn | troAdversary _ hn =>
    rw [hn]
    exact .inl rfl
  | @act m a _ h1 _ _ hn hn' _ _ _ _ ha =>
    by_cases e : n = m
    · subst e
      rw [hn]
      dsimp only
      rcases ha with rfl | rfl
      · exact .inl rfl
      · exact .inr ⟨h1, rfl⟩
    · rw [hn' _ e]
      exact .inl rfl
  | @addValidVote m _ _ _ hn hn' _ _ | @propose m _ _ _ hn hn' _ _ | @decide m _ _ hn hn' _ _
  | @«return» m _ _ _ _ hn hn' _ _ | @rbcDeliver m _ _ _ _ _ _ hn hn' _ _
  | @troDeliver m _ _ _ _ _ _ _ _ _ hn hn' _ _ =>
    refine .inl ?_
    by_cases e : n = m
    · subst e
      rw [hn]
      try (first
        | rfl
        | (rw [Node.propose_ite])
        | exact Node.decideAll_actRound _
        | exact (Node.troMaxRound_recvRbcOutput _ _ _).2.1)
    · rw [hn' _ e]

omit [ConsensusAssump] in
/-- The TRO outputs of a node change only by receiving TRO outputs. -/
theorem step_tro_cases {st st' : (impl f).State} (hstep : (impl f).sem.step st st') (n : ℕ) :
    (((impl f).node st' n).troMaxRound = ((impl f).node st n).troMaxRound ∧
      ((impl f).node st' n).troOutputs = ((impl f).node st n).troOutputs) ∨
      ∃ r out, (impl f).node st' n = ((impl f).node st n).recvTroOutput r out := by
  cases step_cases hstep with
  | stutter hn | rbcActivate _ _ hn | rbcBroadcast _ _ hn | rbcByz _ _ _ hn
  | troActivate _ _ hn | troVote _ _ hn | troPropose _ _ hn | troAdversary _ hn =>
    rw [hn]
    exact .inl ⟨rfl, rfl⟩
  | @act m _ _ _ _ _ hn hn' _ _ =>
    by_cases e : n = m
    · subst e
      rw [hn]
      exact .inl ⟨rfl, rfl⟩
    · rw [hn' _ e]
      exact .inl ⟨rfl, rfl⟩
  | @troDeliver m r _ _ out _ _ _ _ _ hn hn' _ _ =>
    by_cases e : n = m
    · subst e
      exact .inr ⟨r, out, hn⟩
    · rw [hn' _ e]
      exact .inl ⟨rfl, rfl⟩
  | @addValidVote m _ _ _ hn hn' _ _ | @propose m _ _ _ hn hn' _ _ | @decide m _ _ hn hn' _ _
  | @«return» m _ _ _ _ hn hn' _ _ | @rbcDeliver m _ _ _ _ _ _ hn hn' _ _ =>
    refine .inl ?_
    by_cases e : n = m
    · subst e
      rw [hn]
      first
      | exact ⟨rfl, rfl⟩
      | (rw [Node.propose_ite]; exact ⟨rfl, rfl⟩)
      | (obtain ⟨ds, e'⟩ := Node.decideAll_eq ((impl f).node st n)
         rw [e']
         exact ⟨rfl, rfl⟩)
      | exact ⟨(Node.troMaxRound_recvRbcOutput _ _ _).1, Node.recvRbcOutput_troOutputs _ _ _⟩
    · rw [hn' _ e]
      exact ⟨rfl, rfl⟩

omit [ConsensusAssump] in
/-- The received `Activated` messages of a node grow only by deliveries. -/
theorem step_actMsgs_cases {st st' : (impl f).State} (hstep : (impl f).sem.step st st') (n : ℕ) :
    ((impl f).node st' n).actMsgs ⊆ ((impl f).node st n).actMsgs ∨
      ∃ msg ∈ st.1.1.sent, (impl f).node st' n = ((impl f).node st n).handleMsg msg := by
  cases step_cases hstep with
  | stutter hn | rbcActivate _ _ hn | rbcBroadcast _ _ hn | rbcByz _ _ _ hn
  | troActivate _ _ hn | troVote _ _ hn | troPropose _ _ hn | troAdversary _ hn =>
    rw [hn]
    exact .inl (List.Subset.refl _)
  | @act m _ _ _ _ _ hn hn' _ _ _ hms =>
    by_cases e : n = m
    · subst e
      rcases hms with hms | ⟨msg, hm, hmsg⟩
      · rw [hn, hms]
        exact .inl (List.Subset.refl _)
      · exact .inr ⟨msg, hm, hmsg⟩
    · rw [hn' _ e]
      exact .inl (List.Subset.refl _)
  | @addValidVote m _ _ _ hn hn' _ _ | @propose m _ _ _ hn hn' _ _ | @decide m _ _ hn hn' _ _
  | @«return» m _ _ _ _ hn hn' _ _ | @rbcDeliver m _ _ _ _ _ _ hn hn' _ _
  | @troDeliver m _ _ _ _ _ _ _ _ _ hn hn' _ _ =>
    refine .inl ?_
    by_cases e : n = m
    · subst e
      rw [hn]
      try (first
        | exact List.Subset.refl _
        | rw [Node.propose_ite]
        | rw [Node.actMsgs_decideAll]
        | rw [(Node.troMaxRound_recvRbcOutput _ _ _).2.2])
    · rw [hn' _ e]

omit [ConsensusAssump] [StandardConfig f] [ConsensusValSerial] [ConsensusNodeAssump] [AsksConfig]
  [TroConfig] in
theorem Node.targetRound_cases (s : Node) :
    s.targetRound = s.troMaxRound ∨ s.targetRound ∈ s.quorumRounds := by
  unfold Node.targetRound
  induction s.quorumRounds with
  | nil => exact .inl rfl
  | cons a l ih =>
    simp only [List.foldr_cons, List.mem_cons]
    rcases Nat.le_total a (l.foldr max s.troMaxRound) with h | h
    · rw [max_eq_right h]
      rcases ih with ih | ih
      · exact .inl ih
      · exact .inr (.inr ih)
    · rw [max_eq_left h]
      exact .inr (.inl rfl)

omit [ConsensusAssump] [StandardConfig f] [ConsensusValSerial] [ConsensusNodeAssump] [AsksConfig]
  [TroConfig] in
theorem Node.activate_mem_le {s : Node} {r : ℕ} (h : r ∈ s.activate.2) :
    r ≤ s.activate.1.actRound := by
  unfold Node.activate at h ⊢
  split_ifs at h ⊢ with hlt
  · obtain ⟨-, h2⟩ := List.mem_range'_1.1 h
    simp only
    omega
  · cases h

omit [ConsensusAssump] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [AsksConfig] [TroConfig] in
theorem Node.handleMsg_actMsgs_mem {s : Node} {msg : Message} {ρ src : ℕ}
    (h : (ρ, src) ∈ (s.handleMsg msg).actMsgs) :
    (ρ, src) ∈ s.actMsgs ∨ (src = msg.1 ∧ decodeActivated msg.2 = some ρ) := by
  unfold Node.handleMsg at h
  split at h
  · next r hr =>
    rcases List.mem_cons.1 h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact .inr ⟨rfl, hr⟩
    · exact .inl h
  · exact .inl h

/-- Invariants of the activation of rounds: honest nodes send `<Activated, r>` only for activated
rounds, recorded messages have been sent, and the activated rounds of honest nodes are justified by
the TRO outputs of honest nodes. -/
structure NetInv (st : (impl f).State) : Prop where
  sent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ ρ, decodeActivated msg.2 = some ρ →
    ρ ≤ ((impl f).node st msg.1).actRound
  recv : ∀ n ρ src, (ρ, src) ∈ ((impl f).node st n).actMsgs →
    ∃ p, (src, p) ∈ st.1.1.sent ∧ decodeActivated p = some ρ
  just : ∀ n, nodeIsByz n = false → ((impl f).node st n).actRound = 0 ∨
    ∃ k, k ∈ participants ∧ nodeIsByz k = false ∧
      ((impl f).node st n).actRound ≤ ((impl f).node st k).troMaxRound
  tro : ∀ n, ((impl f).node st n).troMaxRound = 0 ∨
    ((impl f).node st n).troOutputs.lookup (((impl f).node st n).troMaxRound - 1) ≠ none

theorem das_netInv {st : (impl f).State} (hval : (impl f).sem.ValidState st) : NetInv st := by
  induction hval with
  | init =>
    refine ⟨fun msg hm => ?_, fun n ρ src h => ?_, fun n _ => .inl rfl, fun n => .inl rfl⟩
    · simp [MvaImplWithRbcTro.sem, MvaImplWithRbcTro.init, MvaImplWithRBC.init,
        MvaImpl.init] at hm
    · simp [node_init, Node.init] at h
  | @step st st' hv0 hstep ih =>
    have hsm := step_sent_mono hstep
    have hact := fun n => step_actRound_mono hstep n
    have htm := fun n => step_troMaxRound_mono hstep n
    refine ⟨fun msg hm hh ρ hρ => ?_, fun n ρ src h => ?_, fun n hn => ?_, fun n => ?_⟩
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, hr, he, hn'⟩
      · exact le_trans (ih.sent msg hm hh ρ hρ) (hact _)
      · rw [hh] at hb
        cases hb
      · rw [he, decodeActivated_encodeActivated, Option.some.injEq] at hρ
        subst hρ
        rw [hn']
        exact Node.activate_mem_le hr
    · rcases step_actMsgs_cases hstep n with hs | ⟨msg, hm, hn'⟩
      · obtain ⟨p, hp, hd⟩ := ih.recv n ρ src (hs h)
        exact ⟨p, hsm hp, hd⟩
      · rw [hn'] at h
        rcases Node.handleMsg_actMsgs_mem h with h | ⟨rfl, hd⟩
        · obtain ⟨p, hp, hd⟩ := ih.recv n ρ src h
          exact ⟨p, hsm hp, hd⟩
        · exact ⟨msg.2, hsm hm, hd⟩
    · -- the activated rounds are justified
      have hold : ∀ a, a ≤ ((impl f).node st n).actRound →
          a = 0 ∨ ∃ k, k ∈ participants ∧ nodeIsByz k = false ∧
            a ≤ ((impl f).node st' k).troMaxRound := fun a ha => by
        rcases ih.just n hn with h0 | ⟨k, hk1, hk2, hk⟩
        · exact .inl (by omega)
        · exact .inr ⟨k, hk1, hk2, le_trans ha (le_trans hk (htm k))⟩
      rcases step_actRound_cases hstep n with e | ⟨hp, e⟩
      · rw [e]
        exact hold _ le_rfl
      · rw [e]
        rcases Node.targetRound_cases ((impl f).node st n) with ht | ht
        · refine .inr ⟨n, hp, hn, ?_⟩
          rw [ht]
          exact htm n
        · -- a round activated by a weak quorum, hence by an honest node
          simp only [Node.quorumRounds, List.mem_filter, decide_eq_true_eq] at ht
          obtain ⟨src, hsrc, hhon⟩ := weak_quorum_exists_honest ht.2
          simp only [Node.actSenders, List.mem_filter, decide_eq_true_eq] at hsrc
          obtain ⟨p, hp, hd⟩ := ih.recv n _ src hsrc.2
          have hle := ih.sent (src, p) hp ((node_is_byz_false src).2 hhon) _ hd
          rcases ih.just src ((node_is_byz_false src).2 hhon) with h0 | ⟨k, hk1, hk2, hk⟩
          · exact .inl (by simp only at hle; omega)
          · exact .inr ⟨k, hk1, hk2, le_trans hle (le_trans hk (htm k))⟩
    · rcases step_tro_cases hstep n with ⟨e1, e2⟩ | ⟨r, out, e⟩
      · rw [e1, e2]
        exact ih.tro n
      · rw [e]
        simp only [Node.recvTroOutput]
        refine .inr ?_
        by_cases hr : ((impl f).node st n).troMaxRound ≤ r
        · rw [ite_eq_left hr]
          simp
        · rw [ite_eq_right hr]
          rcases ih.tro n with h0 | h0
          · omega
          · by_cases hr' : ((impl f).node st n).troMaxRound - 1 = r
            · rw [hr']
              simp
            · rw [Finmap.lookup_insert_of_ne _ hr']
              exact h0

omit [ConsensusAssump] in
/-- The reliable broadcast instances of Das belong to participants. -/
theorem das_rbc_act_participant {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {n : ℕ} {i : RbcId} (h : (n, i) ∈ st.1.2.activations) :
    ∃ k r, k ∈ participants ∧ (i = rbc1Id k r ∨ i = rbc2Id k r) := by
  induction hval with
  | init => simp [MvaImplWithRbcTro.sem, MvaImplWithRbcTro.init, MvaImplWithRBC.init,
      RbcState.init] at h
  | step _ hstep ih =>
    cases step_cases hstep with
    | stutter _ hr | addValidVote _ _ _ _ _ hr | propose _ _ _ _ _ hr | decide _ _ _ _ hr
    | act _ _ _ _ _ _ _ hr | troActivate _ _ _ hr
    | troVote _ _ _ hr | troPropose _ _ _ hr | troDeliver _ _ _ _ _ _ _ hr | troAdversary _ _ hr =>
      rw [hr] at h
      exact ih h
    | «return» _ _ _ _ _ hr =>
      rw [hr] at h
      exact ih h
    | rbcActivate _ _ _ hr =>
      rw [hr, RbcState.mem_activateAll] at h
      rcases h with ⟨-, h⟩ | h
      · simp only [impl, Node.rounds, List.mem_flatMap, List.mem_range, List.mem_cons,
          List.not_mem_nil, or_false] at h
        obtain ⟨r, -, k, hk, h⟩ := h
        exact ⟨k, r, hk, h⟩
      · exact ih h
    | rbcBroadcast _ _ _ hr =>
      rw [hr, (RbcState.activations_delivs_broadcastAll _ _ _).1] at h
      exact ih h
    | rbcDeliver _ _ _ _ _ _ hr | rbcByz _ _ _ _ hr =>
      rw [hr] at h
      exact ih h

omit [ConsensusAssump] in
/-- The senders of the RBC outputs of a node are participants. -/
theorem das_rbc_out_participant {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {n r k : ℕ} :
    (((impl f).node st n).rbc1Outputs.lookup (r, k) ≠ none → k ∈ participants) ∧
    (((impl f).node st n).rbc2Outputs.lookup (r, k) ≠ none → k ∈ participants) := by
  have hrv := (impl f).rbc_valid_of_valid hval
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨hd, -⟩ := (das_node_rbc1_received hval r n k).1 h
    obtain ⟨-, -, ha, -⟩ := rbc_deliv_valid hrv n _ hd
    obtain ⟨k', r', hk', e | e⟩ := das_rbc_act_participant hval ha
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (rbc1Id_injective e)
      exact hk'
    · exact absurd e (rbc1Id_ne_rbc2Id _ _ _ _)
  · obtain ⟨hd, -⟩ := (das_node_rbc2_received hval r n k).1 h
    obtain ⟨-, -, ha, -⟩ := rbc_deliv_valid hrv n _ hd
    obtain ⟨k', r', hk', e | e⟩ := das_rbc_act_participant hval ha
    · exact absurd e.symm (rbc1Id_ne_rbc2Id _ _ _ _)
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (rbc2Id_injective e)
      exact hk'

/-- An uncommitted decision stays uncommitted. -/
theorem das_unc_mono {st st' : (impl f).State} (hval : (impl f).sem.ValidState st)
    (hr : (impl f).sem.Reachable st st') (n r : ℕ)
    (h : ((impl f).node st n).decision r = .uncommitted) :
    ((impl f).node st' n).decision r = .uncommitted := by
  induction hr with
  | refl => exact h
  | @tail mid st' hmid hstep ih =>
    have hok := das_node_ok (valid_reach_valid hval hmid) n
    rcases step_decision hstep n with e | e
    · rw [e]
      exact ih
    · rw [e]
      have hU := hok.unc r ih
      rcases ((impl f).node mid n).decideAll_decision_cases r with
        e' | ⟨w, hw, e'⟩ | ⟨w, hw, -, e'⟩ | ⟨-, e'⟩ <;> rw [e']
      · exact ih
      · exact absurd hw (das_uncommitted_no_commit hU)
      · exact absurd hw (das_uncommitted_no_maybecommit f hU)

/-- `Follows` is preserved along an execution. -/
theorem das_follows_mono {st st' : (impl f).State} (hval : (impl f).sem.ValidState st)
    (hr : (impl f).sem.Reachable st st') (n r : ℕ) {d : Decision}
    (h : Node.Follows d (((impl f).node st n).decision r)) :
    Node.Follows d (((impl f).node st' n).decision r) := by
  cases d with
  | undecided => trivial
  | uncommitted => exact das_unc_mono hval hr n r h
  | committed x => exact das_committed_mono hval hr r n x h
  | maybeCommitted x => exact das_compat_mono hval hr n r x h

omit [ConsensusAssump] in
/-- A node that has returned stays returned. -/
theorem das_returned_mono {st st' : (impl f).State} (hr : (impl f).sem.Reachable st st') (n : ℕ)
    (h : ((impl f).node st n).returned = true) : ((impl f).node st' n).returned = true := by
  induction hr with
  | refl => exact h
  | @tail mid st' _ hstep ih =>
    cases step_cases hstep with
    | stutter hn | rbcActivate _ _ hn | rbcBroadcast _ _ hn | rbcByz _ _ _ hn
    | troActivate _ _ hn | troVote _ _ hn | troPropose _ _ hn | troAdversary _ hn =>
      rw [hn]
      exact ih
    | @act m _ _ _ _ _ hn hn' _ _ =>
      by_cases e : n = m
      · subst e
        rw [hn]
        exact ih
      · rw [hn' _ e]
        exact ih
    | @«return» m _ _ _ _ hn hn' _ _ =>
      by_cases e : n = m
      · subst e
        rw [hn]
        rfl
      · rw [hn' _ e]
        exact ih
    | @addValidVote m _ _ _ hn hn' _ _ | @propose m _ _ _ hn hn' _ _ | @decide m _ _ hn hn' _ _
    | @rbcDeliver m _ _ _ _ _ _ hn hn' _ _ | @troDeliver m _ _ _ _ _ _ _ _ _ hn hn' _ _ =>
      by_cases e : n = m
      · subst e
        rw [hn]
        first
        | exact ih
        | (rw [Node.propose_ite]; exact ih)
        | (obtain ⟨ds, e'⟩ := Node.decideAll_eq ((impl f).node mid n)
           rw [e']
           exact ih)
        | (unfold Node.recvRbcOutput
           split
           · split_ifs <;> exact ih
           · exact ih)
      · rw [hn' _ e]
        exact ih

omit [ConsensusAssump] in
theorem das_troOutputs_mono {st st' : (impl f).State} (hval : (impl f).sem.ValidState st)
    (hr : (impl f).sem.Reachable st st') {n r : ℕ} {out : TroOutput}
    (h : ((impl f).node st n).troOutputs.lookup r = some out) :
    ((impl f).node st' n).troOutputs.lookup r = some out := by
  induction hr with
  | refl => exact h
  | @tail mid st' hmid hstep ih => exact step_troOutputs_mono (valid_reach_valid hval hmid) hstep ih

omit [ConsensusAssump] in
theorem das_troMaxRound_mono {st st' : (impl f).State} (hr : (impl f).sem.Reachable st st')
    (n : ℕ) : ((impl f).node st n).troMaxRound ≤ ((impl f).node st' n).troMaxRound := by
  induction hr with
  | refl => exact le_rfl
  | tail _ hstep ih => exact le_trans ih (step_troMaxRound_mono hstep n)

end Reachable

end Das
