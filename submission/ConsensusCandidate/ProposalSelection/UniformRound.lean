import ConsensusCandidate.ProposalSelection.BroadcastEvidence

namespace ConsensusCandidate.ProposalSelection

open Byzantine

private theorem lookup_entry {α : Type} {entries : List (ℕ × α)} {n : ℕ} {v : α}
    (h : entries.lookup n = some v) : (n, v) ∈ entries := by
  obtain ⟨before, after, heq, _⟩ := List.lookup_eq_some_iff.1 h
  simp [heq]

private theorem voters_empty_of_no_match {α : Type} {committee : List ℕ}
    {entries : List (ℕ × α)} {accept : α → Bool}
    (h : ∀ n value, (n, value) ∈ entries → accept value = false) :
    voters committee entries accept = [] := by
  apply List.eq_nil_iff_forall_not_mem.2
  intro n hn
  obtain ⟨_, value, hlookup, ha⟩ := mem_voters_iff.1 hn
  rw [h n value (lookup_entry hlookup)] at ha
  contradiction

private theorem voters_all_of_all_match {α : Type} {committee : List ℕ}
    {entries : List (ℕ × α)} {accept : α → Bool}
    (h : ∀ n value, (n, value) ∈ entries → accept value = true) :
    voters committee entries accept = voters committee entries (fun _ => true) := by
  unfold voters
  apply List.filter_congr
  intro n _
  cases hlookup : entries.lookup n with
  | none => simp [hlookup]
  | some value => simp [hlookup, h n value (lookup_entry hlookup)]

private theorem no_other_bit {b v : Bool} (h : v ≠ !b) : v = b := by
  cases b <;> cases v <;> simp_all

variable [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump]
  [ConsensusAssump]

/-- If honest estimates exclude the opposite bit, Byzantine estimates alone
cannot make that bit eligible. The statement allows honest nodes that have not
started the round yet. -/
theorem RoundObservation.no_opposite_support {f owner round : ℕ} [StandardConfig f]
    {broadcast : RbcId → Option ByteString} {votes : RoundVotes} {bit : Bool}
    (obs : RoundObservation broadcast owner round votes)
    (honest : ∀ sender, nodeAssump sender = .honest →
      broadcast (sender, ballotTag owner round .estimate) ≠ some (ballotPayload (some (!bit)))) :
    votes.supports participants f (!bit) = false := by
  cases hs : votes.supports participants f (!bit) with
  | false => rfl
  | true =>
    let supporters := voters participants votes.estimates (· == !bit)
    have hsize : f + 1 ≤ supporters.length := of_decide_eq_true hs
    have hsub : supporters ⊆ participants := fun _ h => (mem_voters_iff.1 h).1
    have hnd : supporters.Nodup := voters_nodup _ _ _ (byzantine_participant_nodup f)
    have hweak := (byzantine_weak_quorum_iff f supporters hsub hnd).2 hsize
    obtain ⟨sender, hsender, hh⟩ := weak_quorum_exists_honest hweak
    obtain ⟨_, v, hv, hvbit⟩ := mem_voters_iff.1 hsender
    have heq : v = !bit := beq_iff_eq.1 hvbit
    exact (honest sender hh (heq ▸ obs.estimates sender v (lookup_entry hv))).elim

/-- A finishing node decides the uniform bit when honest estimates exclude the
other bit. In particular, it cannot carry a different bit or sample a coin in
such a round, even if some Byzantine ballots are present. -/
theorem RoundObservation.uniform_round_decision {f owner round : ℕ} [StandardConfig f]
    {broadcast : RbcId → Option ByteString} {votes : RoundVotes} {bit : Bool}
    (obs : RoundObservation broadcast owner round votes)
    (honest : ∀ sender, nodeAssump sender = .honest →
      broadcast (sender, ballotTag owner round .estimate) ≠ some (ballotPayload (some (!bit))))
    (ready : hasQuorum f (voters participants (votes.eligibleFinalVotes participants f) fun _ => true) = true) :
    roundAction participants f .collectFinalVotes votes = .decide bit := by
  let prefs := votes.eligiblePreferences participants f
  let finals := votes.eligibleFinalVotes participants f
  have hnoPreference : ∀ n v, (n, v) ∈ prefs → v = bit := by
    intro n v hv
    apply no_other_bit
    intro heq
    have support := (List.mem_filter.1 hv).2
    change votes.supports participants f v = true at support
    rw [heq, obs.no_opposite_support honest] at support
    contradiction
  have hnoVotes : voters participants prefs (· == !bit) = [] := by
    apply voters_empty_of_no_match
    intro n v hv
    rw [hnoPreference n v hv]
    cases bit <;> rfl
  have hfinal : ∀ n v, (n, v) ∈ finals → v = some bit := by
    intro n v hv
    have valid := (List.mem_filter.1 hv).2
    cases v with
    | none =>
      change (hasQuorum f (voters participants prefs fun _ => true) &&
        !(voters participants prefs (· == false)).isEmpty &&
        !(voters participants prefs (· == true)).isEmpty) = true at valid
      cases bit <;> simp_all
    | some v =>
      congr
      apply no_other_bit
      intro heq
      change hasQuorum f (voters participants prefs (· == v)) = true at valid
      rw [heq, hnoVotes] at valid
      simp [hasQuorum] at valid
  have hsame : voters participants finals (· == some bit) = voters participants finals (fun _ => true) :=
    voters_all_of_all_match (fun n v hv => beq_iff_eq.2 (hfinal n v hv))
  have hnone : voters participants finals (· == some (!bit)) = [] := by
    apply voters_empty_of_no_match
    intro n v hv
    rw [hfinal n v hv]
    cases bit <;> rfl
  have hq : hasQuorum f (voters participants finals (· == some bit)) = true := by
    rw [hsame]
    exact ready
  change finishAction participants f finals = .decide bit
  change hasQuorum f (voters participants finals fun _ => true) = true at ready
  have hsize : 2 * f + 1 ≤ (voters participants finals fun _ => true).length :=
    of_decide_eq_true ready
  have hbit : 2 * f + 1 ≤ (voters participants finals (· == some bit)).length :=
    of_decide_eq_true hq
  cases bit <;> simp at hnone <;> simp [finishAction, hsize, hbit, hnone, hasQuorum]

end ConsensusCandidate.ProposalSelection
