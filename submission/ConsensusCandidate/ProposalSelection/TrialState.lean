import ConsensusCandidate.ProposalSelection.OutboxGrowth
import ConsensusCandidate.ProposalSelection.PreferenceSnapshot
import ConsensusCandidate.ProposalSelection.CoinBudget
import ConsensusCandidate.ProposalSelection.DeliveryTracking

namespace ConsensusCandidate.ProposalSelection

open Semantics Byzantine

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig]

private abbrev J (f : ℕ) := withReliableBroadcast f

attribute [local instance_reducible] withReliableBroadcast

def EstimateAuthored (f : ℕ) (s : (J f).State) (sender owner round : ℕ) (bit : Bool) : Prop :=
  (ballotTag owner round .estimate, ballotPayload (some bit)) ∈ ((J f).node s sender).outgoing

theorem EstimateAuthored.reach {f : ℕ} {s t : (J f).State} {sender owner round : ℕ} {bit : Bool}
    (h : EstimateAuthored f s sender owner round bit) (reach : (J f).sem.Reachable s t) :
    EstimateAuthored f t sender owner round bit :=
  outbox_reach reach sender h

/-- A trial is good until somebody authors a next-round estimate. From then
on, all already authored estimates must match a persistent preference snapshot
from the preceding round. -/
def TrialGood (f owner round : ℕ) (s : (J f).State) : Prop :=
  (∀ sender ∈ participants, nodeIsByz sender = false →
    ∀ bit, ¬ EstimateAuthored f s sender owner (round + 1) bit) ∨
  ∃ target, PreferenceSnapshot s.2.valueOf (List.range (3 * f + 1)) f owner round target ∧
    ∀ sender ∈ participants, nodeIsByz sender = false → ∀ bit,
      EstimateAuthored f s sender owner (round + 1) bit → bit = target

open Classical in
/-- The budget counts honest nodes that have yet to author the designated
round's estimate. Irrelevant local coins do not spend this budget. -/
noncomputable def trialRemaining (f owner round : ℕ) (s : (J f).State) : ℕ :=
  (participants.filter fun n => decide (nodeAssump n = .honest ∧
    ∀ bit, ¬ EstimateAuthored f s n owner (round + 1) bit)).length

theorem trialRemaining_mono {f owner round : ℕ} [StandardConfig f] {s t : (J f).State}
    (h : (J f).sem.Reachable s t) :
    trialRemaining f owner round t ≤ trialRemaining f owner round s := by
  classical
  unfold trialRemaining
  refine ((byzantine_participant_nodup f).sublist List.filter_sublist).length_le_of_subset ?_
  intro n hn
  obtain ⟨hp, hf⟩ := List.mem_filter.1 hn
  obtain ⟨hh, ht⟩ := of_decide_eq_true hf
  exact List.mem_filter.2 ⟨hp, decide_eq_true ⟨hh, fun b hs => ht b (hs.reach h)⟩⟩

theorem trialRemaining_spent {f owner round sender : ℕ} [StandardConfig f] {s t : (J f).State}
    (h : (J f).sem.Reachable s t)
    (hp : sender ∈ participants) (hh : nodeAssump sender = .honest)
    (before : ∀ bit, ¬ EstimateAuthored f s sender owner (round + 1) bit)
    {bit : Bool} (after : EstimateAuthored f t sender owner (round + 1) bit) :
    trialRemaining f owner round t < trialRemaining f owner round s := by
  classical
  let S := participants.filter fun n => decide (nodeAssump n = .honest ∧
    ∀ b, ¬ EstimateAuthored f s n owner (round + 1) b)
  let T := participants.filter fun n => decide (nodeAssump n = .honest ∧
    ∀ b, ¬ EstimateAuthored f t n owner (round + 1) b)
  have hs : sender ∈ S := List.mem_filter.2 ⟨hp, decide_eq_true ⟨hh, before⟩⟩
  have ht : sender ∉ T := by
    intro ht
    exact (of_decide_eq_true (List.mem_filter.1 ht).2).2 bit after
  have subset : sender :: T ⊆ S := by
    intro n hn
    rcases List.mem_cons.1 hn with rfl | hm
    · exact hs
    · obtain ⟨hp, hquiet⟩ := List.mem_filter.1 hm
      obtain ⟨ha, hb⟩ := of_decide_eq_true hquiet
      exact List.mem_filter.2 ⟨hp, decide_eq_true ⟨ha, fun b hs => hb b (hs.reach h)⟩⟩
  have nodup : (sender :: T).Nodup :=
    List.nodup_cons.2 ⟨ht, (byzantine_participant_nodup f).sublist List.filter_sublist⟩
  exact nodup.length_le_of_subset subset

/-- The first authored estimate provides a usable pre-coin snapshot using
only already broadcast preferences from its source round. -/
theorem authored_has_snapshot {f owner round n : ℕ} {s : (J f).State}
    (hv : (J f).sem.ValidState s) {b : Bool}
    (ha : EstimateAuthored f s n owner (round + 1) b) :
    ∃ target, PreferenceSnapshot s.2.valueOf (List.range (3 * f + 1)) f owner round target := by
  obtain ⟨votes, obs, carry⟩ := reachable_estimates_justified f hv n owner round b ha
  exact PreferenceSnapshot.of_finish List.nodup_range obs (finishing_has_quorum carry)

/-- A nonempty good trial cannot publish the opposite bit in its next round. -/
theorem TrialGood.excludes_opposite {f owner round sender : ℕ} {s : (J f).State}
    (hv : (J f).sem.ValidState s) (hgood : TrialGood f owner round s)
    (hp : sender ∈ participants) (hh : nodeIsByz sender = false)
    (hasEstimate : ∃ b, EstimateAuthored f s sender owner (round + 1) b) :
    ∃ target, ∀ n, nodeIsByz n = false →
      s.2.valueOf (n, ballotTag owner (round + 1) .estimate) ≠ some (ballotPayload (some (!target))) := by
  obtain ⟨b, hb⟩ := hasEstimate
  rcases hgood with quiet | ⟨target, _, aligned⟩
  · exact (quiet sender hp hh b hb).elim
  · refine ⟨target, ?_⟩
    intro n honest wire
    have hn := (rbc_input_valid (reachable_rbc_valid hv) (n, ballotTag owner (round + 1) .estimate)
      (by simp [wire])).1
    have authored := reachable_honest_estimate_authored hv n owner (round + 1) (!target) honest wire
    have impossible := aligned n hn honest (!target) authored
    cases target <;> cases impossible

theorem TrialGood.preserved_without_author {f owner round : ℕ} {s t : (J f).State}
    (h : TrialGood f owner round s) (reach : (J f).sem.Reachable s t)
    (noNew : ∀ n ∈ participants, nodeIsByz n = false → ∀ b,
      EstimateAuthored f t n owner (round + 1) b → EstimateAuthored f s n owner (round + 1) b) :
    TrialGood f owner round t := by
  rcases h with ht | ⟨target, snapshot, aligned⟩
  · exact .inl fun n hn hh b hnew => ht n hn hh b (noNew n hn hh b hnew)
  · exact .inr ⟨target, snapshot.extend (rbc_input_mono (rbc_projection_reach reach)),
      fun n hn hh b hb => aligned n hn hh b (noNew n hn hh b hb)⟩

/-- Adding a single authored estimate with the captured target keeps the trial
good, whether or not another honest sender has finished this round yet. -/
theorem trialGood_add_matching {f owner round sender : ℕ} {s t : (J f).State}
    {target : Bool} (snapshot : PreferenceSnapshot s.2.valueOf (List.range (3 * f + 1)) f owner round target)
    (aligned : ∀ n ∈ participants, nodeIsByz n = false → ∀ b,
      EstimateAuthored f s n owner (round + 1) b → b = target)
    (reach : (J f).sem.Reachable s t)
    (onlyNew : ∀ n ∈ participants, nodeIsByz n = false → ∀ b,
      EstimateAuthored f t n owner (round + 1) b →
        EstimateAuthored f s n owner (round + 1) b ∨ (n = sender ∧ b = target)) :
    TrialGood f owner round t := by
  refine .inr ⟨target, snapshot.extend (rbc_input_mono (rbc_projection_reach reach)), ?_⟩
  intro n hn hh b hb
  rcases onlyNew n hn hh b hb with old | ⟨_, heq⟩
  · exact aligned n hn hh b old
  · exact heq

end ConsensusCandidate.ProposalSelection
