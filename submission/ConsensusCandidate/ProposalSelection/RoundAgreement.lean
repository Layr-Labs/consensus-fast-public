import ConsensusCandidate.ProposalSelection.DecisionEvidence
import ConsensusCandidate.ProposalSelection.EstimateEvidence
import ConsensusCandidate.ProposalSelection.UniformRound

namespace ConsensusCandidate.ProposalSelection

open Byzantine

/-- Honest broadcasts in a later round must be derived from a finishing view
of the preceding round. -/
def HonestEstimateHistory [ConsensusNodeAssump] (broadcast : RbcId → Option ByteString)
    (f : ℕ) : Prop :=
  ∀ sender owner round bit, nodeAssump sender = .honest →
    broadcast (sender, ballotTag owner (round + 1) .estimate) = some (ballotPayload (some bit)) →
    EstimateWitness broadcast f owner round bit

theorem finishing_has_quorum {committee : List ℕ} {f : ℕ}
    {finals : List (ℕ × Option Bool)} {bit : Bool}
    (h : Carries (finishAction committee f finals) bit) :
    hasQuorum f (voters committee finals fun _ => true) = true := by
  by_contra hn
  rw [finishAction, if_neg hn] at h
  cases h

private theorem decision_carries {bit other : Bool} (h : Carries (.decide bit) other) : other = bit := by
  cases h
  rfl

private theorem adoption_carries {bit other : Bool} (h : Carries (.adopt bit) other) : other = bit := by
  cases h
  rfl

variable [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [ConsensusAssump]

private theorem standard_participant_list (f : ℕ) [StandardConfig f] :
    participants = List.range (3 * f + 1) := StandardConfig.participants_eq

private theorem DecisionWitness.pins_finish {f owner round : ℕ} [StandardConfig f]
    {broadcast : RbcId → Option ByteString} {bit : Bool}
    (h : DecisionWitness broadcast f owner round bit)
    {right : RoundVotes} (hr : RoundObservation broadcast owner round right)
    (hfinish : hasQuorum f (voters participants (right.eligibleFinalVotes participants f)
      fun _ => true) = true) :
    finishAction participants f (right.eligibleFinalVotes participants f) = .decide bit ∨
      finishAction participants f (right.eligibleFinalVotes participants f) = .adopt bit := by
  obtain ⟨left, hl, hd⟩ := h
  have hcount : participants.length = 3 * f + 1 := by rw [standard_participant_list f, List.length_range]
  rw [← standard_participant_list f] at hd
  exact hl.carries_decision hr hcount (byzantine_participant_nodup f) hd hfinish

private theorem DecisionWitness.finish_decides {f owner round : ℕ} [StandardConfig f]
    {broadcast : RbcId → Option ByteString} {bit : Bool}
    (w : DecisionWitness broadcast f owner round bit) :
    ∃ votes, RoundObservation broadcast owner round votes ∧
      finishAction participants f (votes.eligibleFinalVotes participants f) = .decide bit := by
  obtain ⟨votes, obs, quorum⟩ := w
  rw [← standard_participant_list f] at quorum
  let finals := votes.eligibleFinalVotes participants f
  have hlength : ∀ committee : List ℕ, (voters committee finals (· == some bit)).length ≤
      (voters committee finals fun _ => true).length := by
    intro committee
    induction committee with
    | nil => exact Nat.le_refl _
    | cons sender rest ih =>
      cases hl : finals.lookup sender with
      | none => simpa [voters, hl] using ih
      | some v =>
        by_cases hv : v = some bit
        · simpa [voters, hl, hv] using Nat.succ_le_succ ih
        · simpa [voters, hl, hv] using le_trans ih (Nat.le_succ _)
  have hready : hasQuorum f (voters participants finals fun _ => true) = true :=
    decide_eq_true (Nat.le_trans (of_decide_eq_true quorum) (hlength participants))
  have witness : DecisionWitness broadcast f owner round bit :=
    ⟨votes, obs, by rwa [← standard_participant_list f]⟩
  have hpin := witness.pins_finish obs hready
  refine ⟨votes, obs, ?_⟩
  rcases hpin with hd | ha
  · exact hd
  · exfalso
    change finishAction participants f finals = .adopt bit at ha
    change hasQuorum f (voters participants finals (· == some bit)) = true at quorum
    cases bit with
    | false => simp [finishAction, hready, quorum] at ha
    | true =>
      by_cases hz : hasQuorum f (voters participants finals (· == some false)) = true
      · simp [finishAction, hready, hz] at ha
      · simp [finishAction, hready, hz, quorum] at ha

theorem DecisionWitness.later_honest_estimate {f owner round : ℕ} [StandardConfig f]
    {broadcast : RbcId → Option ByteString} {bit : Bool}
    (history : HonestEstimateHistory broadcast f) (decision : DecisionWitness broadcast f owner round bit) :
    ∀ later, round < later → ∀ sender, nodeAssump sender = .honest →
      broadcast (sender, ballotTag owner later .estimate) ≠ some (ballotPayload (some (!bit))) := by
  intro later
  induction later using Nat.strong_induction_on with
  | h later ih =>
    intro hlt sender hh hw
    cases later with
    | zero => omega
    | succ previous =>
      obtain ⟨votes, obs, carries⟩ := history sender owner previous (!bit) hh hw
      rw [← standard_participant_list f] at carries
      have hready := finishing_has_quorum carries
      by_cases heq : previous = round
      · subst previous
        rcases decision.pins_finish obs hready with hd | ha
        · rw [hd] at carries
          have hg := decision_carries carries
          cases bit <;> cases hg
        · rw [ha] at carries
          have hg := adoption_carries carries
          cases bit <;> cases hg
      · have hl : round < previous := by omega
        have hu := obs.uniform_round_decision (ih previous (by omega) hl) hready
        change finishAction participants f (votes.eligibleFinalVotes participants f) = .decide bit at hu
        rw [hu] at carries
        have hg := decision_carries carries
        cases bit <;> cases hg

/-- Decision witnesses can belong to different rounds and different nodes. -/
theorem DecisionWitness.agree {f owner leftRound rightRound : ℕ} [StandardConfig f]
    {broadcast : RbcId → Option ByteString} {leftBit rightBit : Bool}
    (history : HonestEstimateHistory broadcast f)
    (left : DecisionWitness broadcast f owner leftRound leftBit)
    (right : DecisionWitness broadcast f owner rightRound rightBit) : leftBit = rightBit := by
  have ordered : ∀ {r t b c}, r ≤ t → DecisionWitness broadcast f owner r b →
      DecisionWitness broadcast f owner t c → b = c := by
    intro r t b c hrt earlier later
    obtain ⟨votes, observed, decided⟩ := later.finish_decides
    have hready := finishing_has_quorum (decided.symm ▸ Carries.decided c)
    by_cases heq : r = t
    · subst r
      rcases earlier.pins_finish observed hready with hd | ha
      · rw [decided] at hd
        cases hd
        rfl
      · rw [decided] at ha
        cases ha
    · have hlt : r < t := lt_of_le_of_ne hrt heq
      have uniform := observed.uniform_round_decision (earlier.later_honest_estimate history t hlt) hready
      change finishAction participants f (votes.eligibleFinalVotes participants f) = .decide b at uniform
      rw [decided] at uniform
      cases uniform
      rfl
  rcases Nat.le_total leftRound rightRound with h | h
  · exact ordered h left right
  · exact (ordered h right left).symm

/-- When the opposite estimate never appears among honest initial ballots,
all later rounds continue to exclude it. This is binary validity. -/
theorem HonestEstimateHistory.propagate_initial {f owner : ℕ} [StandardConfig f]
    {broadcast : RbcId → Option ByteString} {bit : Bool}
    (history : HonestEstimateHistory broadcast f)
    (initial : ∀ sender, nodeAssump sender = .honest →
      broadcast (sender, ballotTag owner 0 .estimate) ≠ some (ballotPayload (some (!bit)))) :
    ∀ round sender, nodeAssump sender = .honest →
      broadcast (sender, ballotTag owner round .estimate) ≠ some (ballotPayload (some (!bit))) := by
  intro round
  induction round with
  | zero => exact initial
  | succ round ih =>
    intro sender hh hw
    obtain ⟨votes, obs, carry⟩ := history sender owner round (!bit) hh hw
    rw [← standard_participant_list f] at carry
    have h := obs.uniform_round_decision ih (finishing_has_quorum carry)
    change finishAction participants f (votes.eligibleFinalVotes participants f) = .decide bit at h
    rw [h] at carry
    have he := decision_carries carry
    cases bit <;> cases he

theorem DecisionWitness.valid_initial {f owner round : ℕ} [StandardConfig f]
    {broadcast : RbcId → Option ByteString} {bit : Bool}
    (w : DecisionWitness broadcast f owner round bit)
    (history : HonestEstimateHistory broadcast f) :
    ∃ sender, nodeAssump sender = .honest ∧
      broadcast (sender, ballotTag owner 0 .estimate) = some (ballotPayload (some bit)) := by
  classical
  by_contra hn
  push_neg at hn
  obtain ⟨votes, observed, decided⟩ := w.finish_decides
  have hup : ∀ sender, nodeAssump sender = .honest →
      broadcast (sender, ballotTag owner 0 .estimate) ≠ some (ballotPayload (some (!(!bit)))) := by
    simpa using hn
  have hall := history.propagate_initial hup round
  have huniform := observed.uniform_round_decision hall
    (finishing_has_quorum (decided.symm ▸ Carries.decided bit))
  change finishAction participants f (votes.eligibleFinalVotes participants f) = .decide (!bit) at huniform
  rw [decided] at huniform
  cases bit <;> cases huniform

end ConsensusCandidate.ProposalSelection
