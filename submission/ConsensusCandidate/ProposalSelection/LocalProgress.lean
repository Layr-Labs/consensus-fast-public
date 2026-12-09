import ConsensusCandidate.ProposalSelection.RecoveryEvidence
import ConsensusCandidate.ProposalSelection.StickySelection

namespace ConsensusCandidate.ProposalSelection

variable [ConsensusInputConfig] [ConsensusValSerial]

/-- Rounds never move backwards, including when recovery skips some rounds. -/
def RoundsGrow (s t : Node) : Prop :=
  ∀ owner i, s.instances.lookup owner = some i →
    ∃ j, t.instances.lookup owner = some j ∧ i.round ≤ j.round

private theorem put_keeps_other {s : Node} {owner other : ℕ} {i : BinaryInstance}
    (h : other ≠ owner) :
    (s.putInstance owner i).instances.lookup other = s.instances.lookup other := by
  have hb := beq_eq_false_iff_ne.2 h
  have filt : ∀ l : List (ℕ × BinaryInstance),
      (l.filter (·.1 != owner)).lookup other = l.lookup other := by
    intro l
    induction l with
    | nil => rfl
    | cons p l ih =>
      obtain ⟨key, value⟩ := p
      by_cases he : key = owner
      · subst key
        simp [List.lookup_cons, hb, ih]
      · simp [List.lookup_cons, he, ih]
  simp [Node.putInstance, List.lookup_cons, hb, filt]

private theorem rounds_put {s : Node} {owner : ℕ} {i : BinaryInstance}
    (h : ∀ j, s.instances.lookup owner = some j → j.round ≤ i.round) :
    RoundsGrow s (s.putInstance owner i) := by
  intro other j hj
  by_cases he : other = owner
  · subst other
    exact ⟨i, by simp [Node.putInstance], h j hj⟩
  · exact ⟨j, (put_keeps_other he).trans hj, Nat.le_refl _⟩

private theorem rounds_close {s : Node} {owner round : ℕ} {i : BinaryInstance}
    {bit decided : Bool} (hi : s.instances.lookup owner = some i) (hr : i.round ≤ round) :
    RoundsGrow s (s.closeRound owner { i with round } bit decided) := by
  let result := if decided then i.decision.or (some (round, bit)) else i.decision
  change RoundsGrow s
    (if result.any (fun verdict => decide (verdict.1 < round)) then
      s.putInstance owner { i with round, stage := .finished }
    else (s.putInstance owner ⟨round + 1, .collectEstimates, result⟩).emit
      owner (round + 1) .estimate (some bit))
  split
  · apply rounds_put
    intro j hj
    rw [hi] at hj
    cases hj
    exact hr
  · apply rounds_put (i := ⟨round + 1, .collectEstimates, result⟩)
    intro j hj
    rw [hi] at hj
    cases hj
    exact hr.trans (Nat.le_succ _)

private theorem rounds_advanceOwner {committee : List ℕ} {f owner : ℕ} {s : Node}
    {e : Node × ℚ} (h : e ∈ (s.advanceOwner committee f owner).outcomes) :
    RoundsGrow s e.1 := by
  unfold Node.advanceOwner at h
  split at h
  · rename_i hnone
    split at h
    · cases List.mem_singleton.1 h
      apply rounds_put (i := {})
      intro j hj
      rw [hnone] at hj
      cases hj
    · cases List.mem_singleton.1 h
      exact fun _ i hi => ⟨i, hi, Nat.le_refl _⟩
  · rename_i i hi
    dsimp only at h
    split at h
    · cases List.mem_singleton.1 h
      exact fun _ j hj => ⟨j, hj, Nat.le_refl _⟩
    · cases List.mem_singleton.1 h
      apply rounds_put
      intro j hj
      rw [hi] at hj
      cases hj
      exact Nat.le_refl _
    · cases List.mem_singleton.1 h
      exact rounds_close hi (Nat.le_refl _)
    · cases List.mem_singleton.1 h
      exact rounds_close hi (Nat.le_refl _)
    · rcases List.mem_cons.1 h with he | he
      · cases he
        exact rounds_close hi (Nat.le_refl _)
      · cases List.mem_singleton.1 he
        exact rounds_close hi (Nat.le_refl _)

private theorem rounds_recover {committee : List ℕ} {f owner : ℕ} {s : Node}
    {e : Node × ℚ} (h : e ∈ (s.recoverOrAdvance committee f owner).outcomes) :
    RoundsGrow s e.1 := by
  unfold Node.recoverOrAdvance at h
  dsimp only at h
  split at h
  · exact rounds_advanceOwner h
  · rename_i i hi
    split at h
    · exact rounds_advanceOwner h
    · split at h
      · rename_i round bit hr
        cases List.mem_singleton.1 h
        exact rounds_close hi (recovery_evidence hr).1
      · rename_i round bit hr
        cases List.mem_singleton.1 h
        exact rounds_close hi (recovery_evidence hr).1
      · rename_i round hr
        rcases List.mem_cons.1 h with he | he
        · cases he
          exact rounds_close hi (recovery_evidence hr).1
        · cases List.mem_singleton.1 he
          exact rounds_close hi (recovery_evidence hr).1
      · exact rounds_advanceOwner h

theorem Node.advance_rounds {committee : List ℕ} {f : ℕ} {s : Node} {e : Node × ℚ}
    (h : e ∈ (s.advance committee f).outcomes) : RoundsGrow s e.1 := by
  unfold Node.advance at h
  dsimp only at h
  split at h
  · exact rounds_recover (s := { s with cursor := s.cursor + 1 }) h
  · cases List.mem_singleton.1 h
    exact fun _ j hj => ⟨j, hj, Nat.le_refl _⟩

theorem Node.advance_cursor {committee : List ℕ} {f : ℕ} {s : Node} {e : Node × ℚ}
    (h : e ∈ (s.advance committee f).outcomes) : e.1.cursor = s.cursor + 1 := by
  have close (s : Node) (owner : ℕ) (i : BinaryInstance) (bit decided : Bool) :
      (s.closeRound owner i bit decided).cursor = s.cursor := by
    unfold Node.closeRound
    split <;> dsimp only <;> split <;> rfl
  have ordinary (s : Node) (owner : ℕ) (e : Node × ℚ)
      (hm : e ∈ (s.advanceOwner committee f owner).outcomes) : e.1.cursor = s.cursor := by
    unfold Node.advanceOwner at hm
    split at hm
    · split at hm <;> cases List.mem_singleton.1 hm <;> rfl
    · dsimp only at hm
      split at hm
      · cases List.mem_singleton.1 hm
        rfl
      · cases List.mem_singleton.1 hm
        rfl
      · cases List.mem_singleton.1 hm
        exact close _ _ _ _ _
      · cases List.mem_singleton.1 hm
        exact close _ _ _ _ _
      · rcases List.mem_cons.1 hm with he | he
        · cases he
          exact close _ _ _ _ _
        · cases List.mem_singleton.1 he
          exact close _ _ _ _ _
  unfold Node.advance at h
  dsimp only at h
  split at h
  · unfold Node.recoverOrAdvance at h
    dsimp only at h
    split at h
    · exact ordinary _ _ _ h
    · split at h
      · exact ordinary _ _ _ h
      · split at h
        · cases List.mem_singleton.1 h
          exact close _ _ _ _ _
        · cases List.mem_singleton.1 h
          exact close _ _ _ _ _
        · rcases List.mem_cons.1 h with he | he
          · cases he
            exact close _ _ _ _ _
          · cases List.mem_singleton.1 he
            exact close _ _ _ _ _
        · exact ordinary _ _ _ h
  · cases List.mem_singleton.1 h
    rfl

/-- A recoverable later quorum advances the instance past that round on its
next visit. Existing decisions are already sufficient for the caller. -/
theorem Node.recovery_advances {committee : List ℕ} {f owner round : ℕ} {s : Node}
    {i : BinaryInstance} (hi : s.instances.lookup owner = some i) (hn : i.decision = none)
    (hr : i.round ≤ round) {votes : RoundVotes} (hm : ((owner, round), votes) ∈ s.inbox)
    (hq : hasQuorum f (voters committee (votes.eligibleFinalVotes committee f) fun _ => true) = true)
    {e : Node × ℚ} (he : e ∈ (s.recoverOrAdvance committee f owner).outcomes) :
    ∃ j, e.1.instances.lookup owner = some j ∧ round < j.round := by
  obtain ⟨r, action, hselected, hle⟩ := recovery_covers hm hr hq
  have hclosed (bit decided : Bool) :
      ∃ j, (s.closeRound owner { i with round := r, decision := none } bit decided).instances.lookup owner = some j ∧
        round < j.round := by
    have hr' : round < r + 1 := by omega
    cases decided
    · exact ⟨⟨r + 1, .collectEstimates, none⟩, by simp [Node.closeRound, Node.emit, Node.putInstance], hr'⟩
    · exact ⟨⟨r + 1, .collectEstimates, some (r, bit)⟩,
        by simp [Node.closeRound, Node.emit, Node.putInstance], hr'⟩
  unfold Node.recoverOrAdvance at he
  simp only [hi, hn, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hselected] at he
  have actionable : (∃ bit, action = .decide bit ∨ action = .adopt bit) ∨ action = .sample := by
    have invariant :
        ∀ (l : List ((ℕ × ℕ) × RoundVotes)) (best : Option (ℕ × Action)),
        (∀ r a, best = some (r, a) →
          (∃ bit, a = .decide bit ∨ a = .adopt bit) ∨ a = .sample) →
        ∀ r a, l.foldl (fun previous entry =>
          if entry.1.1 != owner || entry.1.2 < (previous.map Prod.fst).getD i.round then previous
          else match finishAction committee f (entry.2.eligibleFinalVotes committee f) with
            | .decide b => some (entry.1.2, .decide b)
            | .adopt b => some (entry.1.2, .adopt b)
            | .sample => some (entry.1.2, .sample)
            | _ => previous) best = some (r, a) →
          (∃ bit, a = .decide bit ∨ a = .adopt bit) ∨ a = .sample := by
      intro l
      induction l with
      | nil => intro _ hb; exact hb
      | cons entry l ih =>
        intro best hb r a ha
        apply ih _ ?_ r a ha
        intro rr aa h
        dsimp only at h
        split at h
        · exact hb _ _ h
        · split at h
          · rename_i bit _
            cases h
            exact .inl ⟨bit, .inl rfl⟩
          · rename_i bit _
            cases h
            exact .inl ⟨bit, .inr rfl⟩
          · cases h
            exact .inr rfl
          · exact hb _ _ h
    exact invariant _ none (by intro _ _ h; cases h) r action hselected
  rcases actionable with ⟨bit, rfl | rfl⟩ | rfl
  · cases List.mem_singleton.1 he
    exact hclosed bit true
  · cases List.mem_singleton.1 he
    exact hclosed bit false
  · rcases List.mem_cons.1 he with he | he
    · cases he
      exact hclosed false false
    · cases List.mem_singleton.1 he
      exact hclosed true false

end ConsensusCandidate.ProposalSelection
