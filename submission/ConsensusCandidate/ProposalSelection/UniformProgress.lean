import ConsensusCandidate.ProposalSelection.QuorumReplication

namespace ConsensusCandidate.ProposalSelection

open Byzantine

variable [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [ConsensusAssump]

private def honestMembers : List ℕ := participants.filter (nodeAssump · = .honest)

private theorem memo_quorum {α : Type} {f : ℕ} [StandardConfig f] {l : List (ℕ × α)}
    {accept : α → Bool} (hsize : honestMembers.length = 2 * f + 1)
    (h : ∀ n ∈ participants, nodeAssump n = .honest → ∃ v, l.lookup n = some v ∧ accept v = true) :
    hasQuorum f (voters participants l accept) = true := by
  have hsub : honestMembers ⊆ voters participants l accept := by
    intro n hn
    have hp := (List.mem_filter.1 hn).1
    have hh := of_decide_eq_true (List.mem_filter.1 hn).2
    exact mem_voters_iff.2 ⟨hp, h n hp hh⟩
  have hnd := (byzantine_participant_nodup f).sublist
    (List.filter_sublist (p := fun n => decide (nodeAssump n = .honest)) (l := participants))
  apply decide_eq_true
  rw [← hsize]
  exact hnd.length_le_of_subset hsub

/-- When the honest estimates are present and uniform, the first phase emits
that bit even if Byzantine estimates are already present. -/
theorem RoundObservation.uniform_preference {f owner round : ℕ} [StandardConfig f]
    {broadcast : RbcId → Option ByteString} {votes : RoundVotes} {bit : Bool}
    (obs : RoundObservation broadcast owner round votes)
    (honest_count : (participants.filter (nodeAssump · = .honest)).length = 2 * f + 1)
    (hno : ∀ sender, nodeAssump sender = .honest →
      broadcast (sender, ballotTag owner round .estimate) ≠ some (ballotPayload (some (!bit))))
    (hest : ∀ n ∈ participants, nodeAssump n = .honest → votes.estimates.lookup n = some bit) :
    roundAction participants f .collectEstimates votes = .broadcast .preference (some bit) := by
  have hq := memo_quorum (f := f) (l := votes.estimates) (accept := fun _ => true) honest_count
    (fun n hp hh => ⟨bit, hest n hp hh, rfl⟩)
  obtain ⟨chosen, hc⟩ := estimate_quorum_emits_preference hq
  have no := obs.no_opposite_support (f := f) hno
  have same : chosen = bit := by
    cases bit <;> cases chosen <;> simp_all [roundAction, hq]
    all_goals split at hc <;> cases hc
  subst chosen
  exact hc

private theorem preference_lookup {f : ℕ} {votes : RoundVotes} {n : ℕ} {bit : Bool}
    (h : votes.preferences.lookup n = some bit) (support : votes.supports participants f bit = true) :
    (votes.eligiblePreferences participants f).lookup n = some bit := by
  unfold RoundVotes.eligiblePreferences
  generalize votes.preferences = l at h ⊢
  induction l with
  | nil => cases h
  | cons entry tail ih =>
    obtain ⟨sender, b⟩ := entry
    by_cases hn : n = sender
    · subst sender
      simp only [List.lookup_cons, beq_self_eq_true] at h
      cases h
      simp [support]
    · have hn' : (n == sender) = false := beq_eq_false_iff_ne.2 hn
      simp only [List.lookup_cons, hn'] at h
      by_cases hb : votes.supports participants f b = true <;> simpa [hb, List.lookup_cons, hn'] using ih h

/-- In a uniform round, a full honest preference quorum produces a final
ballot carrying the uniform bit. -/
theorem RoundObservation.uniform_final {f owner round : ℕ} [StandardConfig f]
    {broadcast : RbcId → Option ByteString} {votes : RoundVotes} {bit : Bool}
    (obs : RoundObservation broadcast owner round votes)
    (honest_count : (participants.filter (nodeAssump · = .honest)).length = 2 * f + 1)
    (hno : ∀ sender, nodeAssump sender = .honest →
      broadcast (sender, ballotTag owner round .estimate) ≠ some (ballotPayload (some (!bit))))
    (hest : ∀ n ∈ participants, nodeAssump n = .honest → votes.estimates.lookup n = some bit)
    (hpref : ∀ n ∈ participants, nodeAssump n = .honest → votes.preferences.lookup n = some bit) :
    roundAction participants f .collectPreferences votes = .broadcast .finalVote (some bit) := by
  have hvotes := memo_quorum (f := f) (l := votes.estimates) (accept := (· == bit)) honest_count
    (fun n hp hh => ⟨bit, hest n hp hh, by simp⟩)
  have hsupport : votes.supports participants f bit = true := by
    have hlen : 2 * f + 1 ≤ (voters participants votes.estimates (· == bit)).length :=
      of_decide_eq_true hvotes
    exact decide_eq_true (show f + 1 ≤ (voters participants votes.estimates (· == bit)).length by omega)
  have hq := memo_quorum (f := f) (l := votes.eligiblePreferences participants f)
    (accept := (· == bit)) honest_count (fun n hp hh =>
      ⟨bit, preference_lookup (hpref n hp hh) hsupport, by simp⟩)
  have no := obs.no_opposite_support (f := f) hno
  have hnone : voters participants (votes.eligiblePreferences participants f) (· == !bit) = [] := by
    apply List.eq_nil_iff_forall_not_mem.2
    intro n hn
    obtain ⟨_, v, hv, hb⟩ := mem_voters_iff.1 hn
    obtain ⟨a, b, he, _⟩ := List.lookup_eq_some_iff.1 hv
    have hmem : (n, v) ∈ votes.eligiblePreferences participants f := by simp [he]
    have ht := (List.mem_filter.1 hmem).2
    have hbit : v = !bit := beq_iff_eq.1 hb
    change votes.supports participants f v = true at ht
    rw [hbit, no] at ht
    cases ht
  cases bit with
  | false => simpa only [roundAction, if_pos hq]
  | true =>
    have hz : hasQuorum f (voters participants (votes.eligiblePreferences participants f) (· == false)) = false := by
      change voters participants (votes.eligiblePreferences participants f) (· == false) = [] at hnone
      unfold hasQuorum
      rw [hnone]
      simp
    simp only [roundAction, hz, Bool.false_eq_true, ↓reduceIte, hq]

end ConsensusCandidate.ProposalSelection
