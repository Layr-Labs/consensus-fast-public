import ConsensusCandidate.ProposalSelection.PhaseDelivery

namespace ConsensusCandidate.ProposalSelection

open Byzantine

variable [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [ConsensusAssump]

private theorem quorum_honest {f : ℕ} [StandardConfig f] {votes : List ℕ}
    (includes : ∀ n ∈ participants, nodeIsByz n = false → n ∈ votes) : hasQuorum f votes = true := by
  have subset : honestSet ⊆ votes := fun n hn =>
    includes n (List.mem_filter.1 hn).1
      ((node_is_byz_false n).2 (of_decide_eq_true (List.mem_filter.1 hn).2))
  have nd : honestSet.Nodup := (byzantine_participant_nodup f).sublist List.filter_sublist
  obtain ⟨quorum, hq, hsub⟩ := honest_set_quorum
  exact decide_eq_true ((quorum_len f hq).symm.le.trans
    (((quorum_nodup f hq).length_le_of_subset hsub).trans (nd.length_le_of_subset subset)))

private theorem filtered_lookup {α : Type} {entries : List (ℕ × α)} {sender : ℕ} {v : α}
    {keep : (ℕ × α) → Bool} (h : entries.lookup sender = some v) (hv : keep (sender, v) = true) :
    (entries.filter keep).lookup sender = some v := by
  induction entries with
  | nil => cases h
  | cons entry rest ih =>
    obtain ⟨n, b⟩ := entry
    by_cases hn : sender = n
    · subst n
      simp only [List.lookup_cons, beq_self_eq_true] at h
      cases h
      simp [hv]
    · have hbeq := beq_eq_false_iff_ne.2 hn
      simp only [List.lookup_cons, hbeq] at h
      by_cases hk : keep (n, b) = true <;> simpa [List.lookup_cons, hbeq, hk] using ih h

theorem honest_estimates_quorum {f : ℕ} [StandardConfig f] {votes : RoundVotes}
    (ready : ∀ n ∈ participants, nodeIsByz n = false →
      BallotReady (List.range (3 * f + 1)) f votes n .estimate) :
    hasQuorum f (voters (List.range (3 * f + 1)) votes.estimates fun _ => true) = true := by
  apply quorum_honest
  intro n hn hh
  obtain ⟨payload, estimate, hp⟩ := ready n hn hh
  cases payload with
  | none => cases hp
  | some bit =>
    have hv : votes.estimates.lookup n = some bit := by simpa [RoundVotes.ballot] using estimate
    exact mem_voters_iff.2 ⟨StandardConfig.participants_eq (f := f) ▸ hn, bit, hv, rfl⟩

theorem honest_preferences_quorum {f : ℕ} [StandardConfig f] {votes : RoundVotes}
    (ready : ∀ n ∈ participants, nodeIsByz n = false →
      BallotReady (List.range (3 * f + 1)) f votes n .preference) :
    hasQuorum f (voters (List.range (3 * f + 1))
      (votes.eligiblePreferences (List.range (3 * f + 1)) f) fun _ => true) = true := by
  apply quorum_honest
  intro n hn hh
  obtain ⟨payload, preference, b, rfl, config⟩ := ready n hn hh
  have hv : votes.preferences.lookup n = some b := by simpa [RoundVotes.ballot] using preference
  have hf := filtered_lookup (keep := fun entry => votes.supports (List.range (3 * f + 1)) f entry.2)
    hv config
  exact mem_voters_iff.2 ⟨StandardConfig.participants_eq (f := f) ▸ hn, b, hf, rfl⟩

theorem honest_finals_quorum {f : ℕ} [StandardConfig f] {votes : RoundVotes}
    (ready : ∀ n ∈ participants, nodeIsByz n = false →
      BallotReady (List.range (3 * f + 1)) f votes n .finalVote) :
    RoundFinishingQuorum f votes := by
  apply quorum_honest
  intro n hn hh
  obtain ⟨v, record, eligibility⟩ := ready n hn hh
  let committee := List.range (3 * f + 1)
  let prefs := votes.eligiblePreferences committee f
  let keep : ℕ × Option Bool → Bool := fun entry =>
    match entry.2 with
    | some bit => hasQuorum f (voters committee prefs (· == bit))
    | none => hasQuorum f (voters committee prefs fun _ => true) &&
        !(voters committee prefs (· == false)).isEmpty && !(voters committee prefs (· == true)).isEmpty
  have hchecked : keep (n, v) = true := by
    cases v with
    | none =>
      obtain ⟨hq, h0, h1⟩ := eligibility
      dsimp only [keep, prefs, committee]
      rw [hq, h0, h1]
      rfl
    | some b => exact eligibility
  exact mem_voters_iff.2 ⟨StandardConfig.participants_eq (f := f) ▸ hn, v,
    filtered_lookup (keep := keep) record hchecked, rfl⟩

end ConsensusCandidate.ProposalSelection
