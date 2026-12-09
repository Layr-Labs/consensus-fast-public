import ConsensusCandidate.ProposalSelection.TrialProbability
import ConsensusCandidate.ProposalSelection.RoundProgress

namespace ConsensusCandidate.ProposalSelection

open Semantics Byzantine MvaImplWithRBC

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig]

private abbrev J (f : ℕ) := withReliableBroadcast f
private abbrev Net (f : ℕ) := (J f).withBracha

attribute [local instance_reducible] withReliableBroadcast

def UniformEstimates (broadcast : RbcId → Option ByteString) (owner round : ℕ) (bit : Bool) : Prop :=
  ∀ n, nodeAssump n = .honest →
    broadcast (n, ballotTag owner round .estimate) ≠ some (ballotPayload (some (!bit)))

theorem UniformEstimates.later {f owner round : ℕ} [StandardConfig f]
    {broadcast : RbcId → Option ByteString} {bit : Bool}
    (history : HonestEstimateHistory broadcast f) (uniform : UniformEstimates broadcast owner round bit)
    (later : ℕ) (hlater : round ≤ later) : UniformEstimates broadcast owner later bit := by
  induction later using Nat.strong_induction_on with
  | h later ih =>
    rcases lt_or_eq_of_le hlater with hlt | rfl
    · cases later with
      | zero => omega
      | succ previous =>
        intro n hh wire
        obtain ⟨votes, obs, carries⟩ := history n owner previous (!bit) hh wire
        rw [← StandardConfig.participants_eq (f := f)] at carries
        have decided := obs.uniform_round_decision (ih previous (by omega) (by omega))
          (finishing_has_quorum carries)
        change finishAction participants f (votes.eligibleFinalVotes participants f) = .decide bit at decided
        rw [decided] at carries
        cases bit <;> cases carries
    · exact uniform

theorem TrialGood.uniform {f owner round : ℕ} {s : (J f).State}
    (valid : (J f).sem.ValidState s) (h : TrialGood f owner round s) :
    ∃ bit, UniformEstimates s.2.valueOf owner (round + 1) bit := by
  rcases h with quiet | ⟨bit, _, aligned⟩
  · refine ⟨false, ?_⟩
    intro n honest wire
    have hn := (rbc_input_valid (reachable_rbc_valid valid) (n, ballotTag owner (round + 1) .estimate)
      (by simp [wire])).1
    have hh := (node_is_byz_false n).2 honest
    exact quiet n hn hh true (reachable_honest_estimate_authored valid n owner (round + 1) true hh wire)
  · refine ⟨bit, ?_⟩
    intro n honest wire
    have hn := (rbc_input_valid (reachable_rbc_valid valid) (n, ballotTag owner (round + 1) .estimate)
      (by simp [wire])).1
    have hh := (node_is_byz_false n).2 honest
    have impossible := aligned n hn hh (!bit)
      (reachable_honest_estimate_authored valid n owner (round + 1) (!bit) hh wire)
    cases bit <;> cases impossible

theorem record_after_uniform {f owner round n : ℕ} [StandardConfig f]
    {s : (J f).State} (valid : (J f).sem.ValidState s) {bit : Bool}
    (uniform : UniformEstimates s.2.valueOf owner round bit)
    {i : BinaryInstance} (hi : ((J f).node s n).instances.lookup owner = some i)
    (beyond : round < i.round) :
    ∃ v, ((J f).node s n).recordedVerdict owner = some v := by
  cases hr : i.round with
  | zero => omega
  | succ previous =>
    obtain ⟨next, authored⟩ := reachable_round_authors f valid n owner i hi
    rw [hr] at authored
    obtain ⟨votes, obs, carries, decision⟩ := reachable_delivered_estimate_steps f valid n owner previous next authored
    have propagated := uniform.later (reachable_honest_estimate_history f valid) previous (by omega)
    have excluded : UniformEstimates (deliveredValue s.2) owner previous bit :=
      fun sender hh hb => propagated sender hh (deliveredValue_source hb).2
    rw [← StandardConfig.participants_eq (f := f)] at carries decision
    have decided := obs.uniform_round_decision excluded (finishing_has_quorum carries)
    change finishAction participants f (votes.eligibleFinalVotes participants f) = .decide bit at decided
    rw [decided] at carries decision
    cases carries
    exact decision rfl

theorem verdict_after_uniform {f owner round n : ℕ} [StandardConfig f] {s : (J f).State}
    (valid : (J f).sem.ValidState s) {bit : Bool}
    (uniform : UniformEstimates s.2.valueOf owner round bit)
    (past : PastRound ((J f).node s n) owner round) :
    ∃ verdict, ((J f).node s n).decisionFor owner = some verdict := by
  rcases past with done | ⟨i, hi, beyond⟩
  · exact done
  · obtain ⟨⟨r, b⟩, record⟩ := record_after_uniform valid uniform hi beyond
    exact ⟨(owner, b), Node.decisionFor_of_record record⟩

end ConsensusCandidate.ProposalSelection
