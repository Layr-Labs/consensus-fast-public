import ConsensusCandidate.ProposalSelection.PhaseAuthors
import ConsensusCandidate.ProposalSelection.PhaseDelivery

namespace ConsensusCandidate.ProposalSelection

private theorem available_preference {f : ℕ} {committee : List ℕ} {votes : RoundVotes}
    (ready : hasQuorum f (voters committee votes.estimates fun _ => true) = true) :
    ∃ b, roundAction committee f .collectEstimates votes = .broadcast .preference (some b) :=
  estimate_quorum_emits_preference ready

private theorem available_final {f : ℕ} {committee : List ℕ} {votes : RoundVotes}
    (ready : hasQuorum f (voters committee (votes.eligiblePreferences committee f) fun _ => true) = true) :
    ∃ vote, roundAction committee f .collectPreferences votes = .broadcast .finalVote vote := by
  simp only [roundAction, ready]
  split_ifs <;> exact ⟨_, rfl⟩

variable [ConsensusInputConfig] [ConsensusValSerial]

private theorem self_lookup (s : Node) (owner : ℕ) (i : BinaryInstance) :
    (s.putInstance owner i).instances.lookup owner = some i := by
  simp [Node.putInstance]

private theorem close_late_stage {s : Node} {owner : ℕ} {i j : BinaryInstance} {bit decided : Bool}
    (hl : (s.closeRound owner i bit decided).instances.lookup owner = some j)
    (hs : j.round ≤ i.round) : j.stage = .finished := by
  let result := if decided then i.decision.or (some (i.round, bit)) else i.decision
  change (if result.any (fun v => decide (v.1 < i.round)) then
    s.putInstance owner { i with stage := .finished }
    else (s.putInstance owner ⟨i.round + 1, .collectEstimates, result⟩).emit
      owner (i.round + 1) .estimate (some bit)).instances.lookup owner = some j at hl
  split at hl
  · rw [self_lookup] at hl
    cases hl
    rfl
  · change (s.putInstance owner ⟨i.round + 1, .collectEstimates, result⟩).instances.lookup owner = _ at hl
    rw [self_lookup] at hl
    cases hl
    simp at hs

private theorem close_moves_without_decision {s : Node} {owner : ℕ} {i j : BinaryInstance}
    {bit decided : Bool} (hno : i.decision = none)
    (hl : (s.closeRound owner i bit decided).instances.lookup owner = some j) :
    i.round < j.round := by
  cases decided <;> simp [Node.closeRound, hno, Node.emit, Node.putInstance] at hl
  all_goals cases hl; exact Nat.lt_succ_self _

private theorem ordinary_ready_stage {s : Node} {committee : List ℕ} {f owner : ℕ}
    {i j : BinaryInstance} {e : Node × ℚ} (hi : s.instances.lookup owner = some i)
    (he : e ∈ (s.advanceOwner committee f owner).outcomes)
    (hj : e.1.instances.lookup owner = some j) (hround : j.round = i.round)
    (property : Stage → Prop) (finished : property .finished)
    (waiting : property i.stage)
    (emitted : ∀ phase vote, roundAction committee f i.stage (s.roundInbox owner i.round) = .broadcast phase vote →
      property (if phase == .preference then .collectPreferences else .collectFinalVotes)) :
    property j.stage := by
  unfold Node.advanceOwner at he
  rw [hi] at he
  dsimp only at he
  split at he
  · cases List.mem_singleton.1 he
    rw [hi] at hj
    cases hj
    exact waiting
  · rename_i p v h
    cases List.mem_singleton.1 he
    change (s.putInstance owner { i with stage := _ }).instances.lookup owner = _ at hj
    rw [self_lookup] at hj
    cases hj
    exact emitted p v h
  · cases List.mem_singleton.1 he
    rw [close_late_stage hj hround.le]
    exact finished
  · cases List.mem_singleton.1 he
    rw [close_late_stage hj hround.le]
    exact finished
  · rcases List.mem_cons.1 he with a | a
    · cases a
      rw [close_late_stage hj hround.le]
      exact finished
    · cases List.mem_singleton.1 a
      rw [close_late_stage hj hround.le]
      exact finished

private theorem recovery_same_round_ordinary {s : Node} {committee : List ℕ} {f owner : ℕ}
    {i j : BinaryInstance} {e : Node × ℚ} (hi : s.instances.lookup owner = some i)
    (he : e ∈ (s.recoverOrAdvance committee f owner).outcomes)
    (hj : e.1.instances.lookup owner = some j) (hround : j.round = i.round) :
    e ∈ (s.advanceOwner committee f owner).outcomes := by
  unfold Node.recoverOrAdvance at he
  rw [hi] at he
  dsimp only at he
  by_cases empty : i.decision = none
  · simp only [empty, Option.isSome_none, Bool.false_eq_true, if_false] at he
    split at he
    · rename_i r bit hrec
      cases List.mem_singleton.1 he
      have hmove := close_moves_without_decision rfl hj
      change r < j.round at hmove
      have hbound := (recovery_evidence hrec).1
      omega
    · rename_i r bit hrec
      cases List.mem_singleton.1 he
      have hmove := close_moves_without_decision rfl hj
      change r < j.round at hmove
      have hbound := (recovery_evidence hrec).1
      omega
    · rename_i r hrec
      have hbound := (recovery_evidence hrec).1
      rcases List.mem_cons.1 he with ha | ha
      · cases ha
        have hm := close_moves_without_decision rfl hj
        change r < j.round at hm
        omega
      · cases List.mem_singleton.1 ha
        have hm := close_moves_without_decision rfl hj
        change r < j.round at hm
        omega
    · exact he
  · have present : i.decision.isSome = true := by cases h : i.decision <;> simp_all
    simpa only [present, if_true] using he

theorem Node.preference_visit {s : Node} {committee : List ℕ} {f owner : ℕ} {i j : BinaryInstance}
    {e : Node × ℚ} (hi : s.instances.lookup owner = some i)
    (he : e ∈ (s.recoverOrAdvance committee f owner).outcomes)
    (hj : e.1.instances.lookup owner = some j) (hround : j.round = i.round)
    (ready : hasQuorum f (voters committee (s.roundInbox owner i.round).estimates fun _ => true) = true) :
    j.stage ≠ .collectEstimates := by
  have ordinary := recovery_same_round_ordinary hi he hj hround
  by_cases already : i.stage ≠ .collectEstimates
  · exact ordinary_ready_stage hi ordinary hj hround (· ≠ .collectEstimates)
      (by intro h; cases h) already (by intro p v _; split <;> intro h <;> cases h)
  · have hs : i.stage = .collectEstimates := Classical.not_not.1 already
    obtain ⟨b, action⟩ := available_preference ready
    unfold Node.advanceOwner at ordinary
    rw [hi] at ordinary
    dsimp only at ordinary
    unfold Node.roundInbox at action
    rw [hs, action] at ordinary
    cases List.mem_singleton.1 ordinary
    change (s.putInstance owner { i with stage := .collectPreferences }).instances.lookup owner = _ at hj
    rw [self_lookup] at hj
    cases hj
    intro h
    cases h

theorem Node.final_visit {s : Node} {committee : List ℕ} {f owner : ℕ} {i j : BinaryInstance}
    {e : Node × ℚ} (hi : s.instances.lookup owner = some i) (pastEstimate : i.stage ≠ .collectEstimates)
    (he : e ∈ (s.recoverOrAdvance committee f owner).outcomes)
    (hj : e.1.instances.lookup owner = some j) (hround : j.round = i.round)
    (ready : hasQuorum f (voters committee ((s.roundInbox owner i.round).eligiblePreferences committee f)
      fun _ => true) = true) :
    j.stage = .collectFinalVotes ∨ j.stage = .finished := by
  have ordinary := recovery_same_round_ordinary hi he hj hround
  by_cases hs : i.stage = .collectPreferences
  · obtain ⟨vote, action⟩ := available_final ready
    unfold Node.advanceOwner at ordinary
    rw [hi] at ordinary
    dsimp only at ordinary
    unfold Node.roundInbox at action
    rw [hs, action] at ordinary
    cases List.mem_singleton.1 ordinary
    change (s.putInstance owner { i with stage := .collectFinalVotes }).instances.lookup owner = _ at hj
    rw [self_lookup] at hj
    cases hj
    exact .inl rfl
  · apply ordinary_ready_stage hi ordinary hj hround (fun k => k = .collectFinalVotes ∨ k = .finished)
      (.inr rfl)
    · cases hstage : i.stage <;> simp_all
    · intro p v h
      cases hstage : i.stage with
      | collectEstimates => exact (pastEstimate hstage).elim
      | collectPreferences => exact (hs hstage).elim
      | collectFinalVotes =>
        rw [hstage] at h
        simp only [roundAction, finishAction] at h
        split_ifs at h <;> contradiction
      | finished =>
        rw [hstage] at h
        cases h

private theorem close_keeps_other {s : Node} {owner other : ℕ} {i : BinaryInstance}
    {bit decided : Bool} (hne : other ≠ owner) :
    (s.closeRound owner i bit decided).instances.lookup other = s.instances.lookup other := by
  unfold Node.closeRound
  split <;> dsimp only <;> split
  all_goals
    first
    | rw [lookup_instance_parts, if_neg hne]
    | change (s.putInstance owner _).instances.lookup other = _
      rw [lookup_instance_parts, if_neg hne]

private theorem ordinary_keeps_other {s : Node} {committee : List ℕ} {f owner other : ℕ}
    {e : Node × ℚ} (hne : other ≠ owner) (he : e ∈ (s.advanceOwner committee f owner).outcomes) :
    e.1.instances.lookup other = s.instances.lookup other := by
  unfold Node.advanceOwner at he
  split at he
  · split at he
    · cases List.mem_singleton.1 he
      change (s.putInstance owner _).instances.lookup other = _
      rw [lookup_instance_parts, if_neg hne]
    · cases List.mem_singleton.1 he
      rfl
  · dsimp only at he
    split at he
    · cases List.mem_singleton.1 he
      rfl
    · cases List.mem_singleton.1 he
      change (s.putInstance owner _).instances.lookup other = _
      rw [lookup_instance_parts, if_neg hne]
    · cases List.mem_singleton.1 he
      exact close_keeps_other hne
    · cases List.mem_singleton.1 he
      exact close_keeps_other hne
    · rcases List.mem_cons.1 he with h | h
      · cases h
        exact close_keeps_other hne
      · cases List.mem_singleton.1 h
        exact close_keeps_other hne

private theorem recovery_keeps_other {s : Node} {committee : List ℕ} {f owner other : ℕ}
    {e : Node × ℚ} (hne : other ≠ owner) (he : e ∈ (s.recoverOrAdvance committee f owner).outcomes) :
    e.1.instances.lookup other = s.instances.lookup other := by
  unfold Node.recoverOrAdvance at he
  dsimp only at he
  split at he
  · exact ordinary_keeps_other hne he
  · split at he
    · exact ordinary_keeps_other hne he
    · split at he
      · cases List.mem_singleton.1 he
        exact close_keeps_other hne
      · cases List.mem_singleton.1 he
        exact close_keeps_other hne
      · rcases List.mem_cons.1 he with h | h
        · cases h
          exact close_keeps_other hne
        · cases List.mem_singleton.1 h
          exact close_keeps_other hne
      · exact ordinary_keeps_other hne he

theorem Node.past_estimates_persists_visit {s : Node} {committee : List ℕ} {f owner : ℕ}
    {i j : BinaryInstance} {e : Node × ℚ} (hi : s.instances.lookup owner = some i)
    (past : i.stage ≠ .collectEstimates) (he : e ∈ (s.advance committee f).outcomes)
    (hj : e.1.instances.lookup owner = some j) (hround : j.round = i.round) :
    j.stage ≠ .collectEstimates := by
  unfold Node.advance at he
  dsimp only at he
  split at he
  · rename_i who _
    let next := { s with cursor := s.cursor + 1 }
    change e ∈ (next.recoverOrAdvance committee f who).outcomes at he
    by_cases hwho : owner = who
    · subst who
      exact ordinary_ready_stage (s := next) hi (recovery_same_round_ordinary hi he hj hround) hj hround
        (· ≠ .collectEstimates) (by intro h; cases h) past (by intro p v _; split <;> intro h <;> cases h)
    · have heq := recovery_keeps_other hwho he
      change e.1.instances.lookup owner = s.instances.lookup owner at heq
      rw [heq, hi] at hj
      cases hj
      exact past
  · cases List.mem_singleton.1 he
    change s.instances.lookup owner = _ at hj
    rw [hi] at hj
    cases hj
    exact past

end ConsensusCandidate.ProposalSelection
