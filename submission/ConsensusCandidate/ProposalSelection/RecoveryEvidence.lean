import ConsensusCandidate.ProposalSelection.Protocol

namespace ConsensusCandidate.ProposalSelection

variable [ConsensusInputConfig]

/-- Recovering a round is backed by that round's local snapshot and by an exact
result of the ordinary final-phase decision rule. -/
theorem recovery_evidence {committee : List ℕ} {f owner currentRound : ℕ} {s : Node}
    {round : ℕ} {action : Action}
    (h : s.recovery committee f owner currentRound = some (round, action)) :
    currentRound ≤ round ∧ ∃ votes, ((owner, round), votes) ∈ s.inbox ∧
      finishAction committee f (votes.eligibleFinalVotes committee f) = action := by
  unfold Node.recovery at h
  let update := fun (best : Option (ℕ × Action)) (entry : (ℕ × ℕ) × RoundVotes) =>
    if entry.1.1 != owner || entry.1.2 < (best.map Prod.fst).getD currentRound then best else
      match finishAction committee f (entry.2.eligibleFinalVotes committee f) with
      | .decide bit => some (entry.1.2, .decide bit)
      | .adopt bit => some (entry.1.2, .adopt bit)
      | .sample => some (entry.1.2, .sample)
      | _ => best
  let Good := fun (best : Option (ℕ × Action)) =>
    ∀ r a, best = some (r, a) → currentRound ≤ r ∧ ∃ votes, ((owner, r), votes) ∈ s.inbox ∧
      finishAction committee f (votes.eligibleFinalVotes committee f) = a
  have initial : Good none := by intro r a hn; cases hn
  have preserve : ∀ best entry, entry ∈ s.inbox → Good best → Good (update best entry) := by
    intro best entry he old
    have bound : currentRound ≤ (best.map Prod.fst).getD currentRound := by
      cases hb : best with
      | none => simp [hb]
      | some p => exact (old _ _ hb).1
    intro r a hstep
    unfold update at hstep
    split at hstep
    · exact old r a hstep
    · rename_i hnew
      have howner : entry.1.1 = owner := by
        by_contra hn
        simp [bne_iff_ne, hn] at hnew
      have hround : (best.map Prod.fst).getD currentRound ≤ entry.1.2 := by
        by_contra hn
        have hlt := Nat.lt_of_not_ge hn
        simp [hlt] at hnew
      have hinbox : ((owner, entry.1.2), entry.2) ∈ s.inbox := by
        rw [← howner]
        exact he
      split at hstep
      · rename_i bit eq
        cases hstep
        exact ⟨bound.trans hround, _, hinbox, eq⟩
      · rename_i bit eq
        cases hstep
        exact ⟨bound.trans hround, _, hinbox, eq⟩
      · rename_i eq
        cases hstep
        exact ⟨bound.trans hround, _, hinbox, eq⟩
      · exact old r a hstep
  have foldPreserves : ∀ (l : List ((ℕ × ℕ) × RoundVotes)) best,
      l ⊆ s.inbox → Good best → Good (l.foldl update best) := by
    intro l
    induction l with
    | nil => intro best _ hg; exact hg
    | cons head tail ih =>
      intro best hsub hg
      exact ih _ (fun e he => hsub (List.mem_cons_of_mem _ he))
        (preserve best head (hsub List.mem_cons_self) hg)
  exact foldPreserves s.inbox none (List.Subset.refl _) initial round action h

/-- Every recoverable snapshot is considered. The chosen round is at least
as high as any ready round at or above the node's current round. -/
theorem recovery_covers {committee : List ℕ} {f owner current round : ℕ} {s : Node}
    {votes : RoundVotes} (member : ((owner, round), votes) ∈ s.inbox) (later : current ≤ round)
    (ready : hasQuorum f (voters committee (votes.eligibleFinalVotes committee f) fun _ => true) = true) :
    ∃ r a, s.recovery committee f owner current = some (r, a) ∧ round ≤ r := by
  unfold Node.recovery
  let update := fun (best : Option (ℕ × Action)) (entry : (ℕ × ℕ) × RoundVotes) =>
    if entry.1.1 != owner || entry.1.2 < (best.map Prod.fst).getD current then best else
      match finishAction committee f (entry.2.eligibleFinalVotes committee f) with
      | .decide bit => some (entry.1.2, .decide bit)
      | .adopt bit => some (entry.1.2, .adopt bit)
      | .sample => some (entry.1.2, .sample)
      | _ => best
  let height := fun (best : Option (ℕ × Action)) => (best.map (fun v => v.1 + 1)).getD current
  have nondecreasing : ∀ best entry, height best ≤ height (update best entry) := by
    intro best entry
    unfold update
    split
    · exact Nat.le_refl _
    · rename_i hguard
      have hn : (best.map Prod.fst).getD current ≤ entry.1.2 := by
        apply Nat.le_of_not_gt
        intro h
        simp [h] at hguard
      have hl : height best ≤ entry.1.2 + 1 := by
        cases best with
        | none => exact hn.trans (Nat.le_succ _)
        | some b => exact Nat.succ_le_succ hn
      split <;> first | exact hl | exact Nat.le_refl _
  have fold_monotone : ∀ (l : List ((ℕ × ℕ) × RoundVotes)) best,
      height best ≤ height (l.foldl update best) := by
    intro l
    induction l with
    | nil => intro best; exact Nat.le_refl _
    | cons e l ih =>
      intro best
      exact (nondecreasing best e).trans (ih _)
  have updates : ∀ best, round + 1 ≤ height (update best ((owner, round), votes)) := by
    intro best
    by_cases h : round + 1 ≤ height best
    · exact h.trans (nondecreasing _ _)
    · have hmin : (best.map Prod.fst).getD current ≤ round := by
        cases best with
        | none => exact later
        | some b =>
          change ¬round + 1 ≤ b.1 + 1 at h
          change b.1 ≤ round
          omega
      have hc : ¬ (((owner, round), votes).1.1 != owner ||
          decide (((owner, round), votes).1.2 < (best.map Prod.fst).getD current)) = true := by
        simpa using Nat.not_lt_of_ge hmin
      unfold update
      rw [if_neg hc]
      have hb : ∃ a, (finishAction committee f (votes.eligibleFinalVotes committee f) = a) ∧
          (∃ b, a = .decide b ∨ a = .adopt b) ∨
          finishAction committee f (votes.eligibleFinalVotes committee f) = .sample := by
        refine ⟨finishAction committee f (votes.eligibleFinalVotes committee f), ?_⟩
        unfold finishAction
        rw [if_pos ready]
        dsimp only
        split_ifs <;> first
        | exact .inl ⟨rfl, _, .inl rfl⟩
        | exact .inl ⟨rfl, _, .inr rfl⟩
        | exact .inr rfl
      obtain ⟨a, ha⟩ := hb
      rcases ha with ⟨he, b, hd | hd⟩ | hh
      · rw [he, hd]
        exact Nat.le_refl _
      · rw [he, hd]
        exact Nat.le_refl _
      · rw [hh]
        exact Nat.le_refl _
  have chosen : ∀ (l : List ((ℕ × ℕ) × RoundVotes)) best,
      ((owner, round), votes) ∈ l → round + 1 ≤ height (l.foldl update best) := by
    intro l
    induction l with
    | nil => intro best hm; cases hm
    | cons e l ih =>
      intro best hm
      rcases List.mem_cons.1 hm with rfl | hm
      · exact (updates best).trans (fold_monotone _ _)
      · exact ih _ hm
  have hchosen := chosen s.inbox none member
  cases h : s.inbox.foldl update none with
  | none =>
    rw [h] at hchosen
    exact (Nat.not_le_of_lt (Nat.lt_succ_of_le later) hchosen).elim
  | some pair =>
    obtain ⟨r, a⟩ := pair
    rw [h] at hchosen
    exact ⟨r, a, rfl, Nat.le_of_succ_le_succ hchosen⟩

end ConsensusCandidate.ProposalSelection
