import ConsensusCandidate.ProposalSelection.BootstrapActivation
import ConsensusCandidate.ProposalSelection.QuorumStability
import ConsensusCandidate.ProposalSelection.ReturnProgress
import ConsensusCandidate.ProposalSelection.AnnouncementHistory
import ConsensusCandidate.ProposalSelection.RoundAuthoring
import ConsensusCandidate.ProposalSelection.EstimateLevels

namespace ConsensusCandidate.ProposalSelection

open Semantics Byzantine MvaImplWithRBC

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig]

private abbrev J (f : ℕ) := withReliableBroadcast f
private abbrev Net (f : ℕ) := (J f).withBracha

attribute [local instance_reducible] withReliableBroadcast

def PastRound (s : Node) (owner round : ℕ) : Prop :=
  (∃ verdict, s.decisionFor owner = some verdict) ∨
  ∃ i, s.instances.lookup owner = some i ∧ round < i.round

theorem past_round_monotone {s t : Node} {owner round : ℕ}
    (hr : RoundsGrow s t) (hc : ChoicesGrow s t) (h : PastRound s owner round) : PastRound t owner round := by
  rcases h with ⟨v, hv⟩ | ⟨i, hi, hround⟩
  · exact .inl ⟨v, hc.verdict owner v hv⟩
  · obtain ⟨j, hj, he⟩ := hr owner i hi
    exact .inr ⟨j, hj, hround.trans_le he⟩

private theorem advance_past_quorum {f owner round : ℕ} {s : Node} {e : Node × ℚ}
    (visit : (List.range (3 * f + 1))[s.cursor % (List.range (3 * f + 1)).length]? = some owner)
    (hasInstance : ∃ i, s.instances.lookup owner = some i)
    (ready : hasQuorum f (voters (List.range (3 * f + 1))
      ((s.roundInbox owner round).eligibleFinalVotes (List.range (3 * f + 1)) f) fun _ => true) = true)
    (he : e ∈ (s.advance (List.range (3 * f + 1)) f).outcomes) :
    PastRound e.1 owner round := by
  obtain ⟨i, hi⟩ := hasInstance
  have later := Node.advance_rounds he
  have decision := ChoicesGrow.advance _ _ _ he
  by_cases hhigh : round < i.round
  · exact past_round_monotone later decision (.inr ⟨i, hi, hhigh⟩)
  · cases hd : i.decision with
    | some verdict =>
      have hb : s.decisionFor owner = some (owner, verdict.2) := by simp [Node.decisionFor, hi, hd]
      exact past_round_monotone later decision (.inl ⟨_, hb⟩)
    | none =>
      let previous := { s with cursor := s.cursor + 1 }
      change e ∈ (match (List.range (3 * f + 1))[s.cursor % (List.range (3 * f + 1)).length]? with
        | some chosen => previous.recoverOrAdvance (List.range (3 * f + 1)) f chosen
        | none => .deterministic previous).outcomes at he
      rw [visit] at he
      have hready := ready
      unfold Node.roundInbox at hready
      cases hlookup : s.inbox.lookup (owner, round) with
      | none =>
        simp [hlookup, RoundVotes.eligibleFinalVotes, voters, hasQuorum] at hready
      | some votes =>
        have hused : ((owner, round), votes) ∈ s.inbox := by
          obtain ⟨before, after, h, _⟩ := List.lookup_eq_some_iff.1 hlookup
          simp [h]
        simp only [hlookup, Option.getD_some] at hready
        exact .inr (Node.recovery_advances (s := previous) hi hd (Nat.le_of_not_gt hhigh) hused hready he)

def RoundFinishingQuorum (f : ℕ) (votes : RoundVotes) : Prop :=
  hasQuorum f (voters (List.range (3 * f + 1))
    (votes.eligibleFinalVotes (List.range (3 * f + 1)) f) fun _ => true) = true

/-- Once every honest node with an active instance has a finishing quorum, its
next owner visit either keeps a decision or moves beyond that round. -/
theorem fair_finish_available_round {f : ℕ} [StandardConfig f]
    {m : ℕ → List (Dist (Net f).State)} {bigStep smallStep : ℕ}
    (fair : FairNetworkTrace (Net f) m bigStep smallStep) :
    BoundedEventual m (fun s t => ∀ owner ∈ participants, ∀ round,
      (∀ n ∈ participants, nodeIsByz n = false →
        (∃ i, ((Net f).node s n).1.instances.lookup owner = some i) ∧
        RoundFinishingQuorum f (((Net f).node s n).1.roundInbox owner round)) →
      ∀ n ∈ participants, nodeIsByz n = false → PastRound ((Net f).node t n).1 owner round)
      ((3 * f + 1) * smallStep) := by
  refine bounded_eventual_imp fair.sgt ?_ (fair_owner_visit fair)
  intro s t hsv _ visited owner ho round enforce n hn hh
  obtain ⟨u, e, he, hu, hcursor, ht⟩ := visited n hn hh owner ho
  obtain ⟨item, hm, rfl⟩ := List.mem_map.1 he
  let nd := ((Net f).node u n).1
  have hsize : (List.range (3 * f + 1)).length = 3 * f + 1 := List.length_range
  have howner : owner < 3 * f + 1 := List.mem_range.1 (StandardConfig.participants_eq (f := f) ▸ ho)
  have visit : (List.range (3 * f + 1))[nd.cursor % (List.range (3 * f + 1)).length]? = some owner := by
    rw [hsize, hcursor, List.getElem?_eq_getElem (by rwa [hsize])]
    simp
  obtain ⟨⟨i, hi⟩, hq⟩ := enforce n hn hh
  obtain ⟨j, hj, hlevel⟩ := network_rounds_stable hsv hu n owner i hi
  have accessible := final_quorum_persists hsv hu n owner round hq
  have current := advance_past_quorum visit ⟨j, hj⟩ accessible hm
  let z : (Net f).NodeState × ℚ := ((item.1, ((Net f).node u n).2), item.2)
  have hz : z ∈ (Net f).localStep n ((Net f).node u n) := List.mem_map_of_mem hm
  have lstep : (Net f).LocalProbStep u ((Net f).localStepDist n u) := .localStep hn hh
  have hex : ((Net f).doLocalStep n z.1 u, z.2) ∈ (Net f).localStepDist n u := List.mem_map_of_mem hz
  have midValid : (Net f).sem.ValidState ((Net f).doLocalStep n z.1 u) :=
    .step (valid_reach_valid hsv hu) (.ofLocal lstep hex)
  apply past_round_monotone (network_rounds_stable midValid ht n) (choice_after_reach midValid ht n).1
  rw [MvaImpl.node_doLocalStep]
  split
  · exact current
  · contradiction

private theorem honest_final_sources {f owner round : ℕ} [StandardConfig f]
    {s : (Net f).State} {votes : RoundVotes}
    (observed : NetworkObservation f s owner round votes) (quorum : RoundFinishingQuorum f votes) :
    ∃ senders : List ℕ, senders.Nodup ∧ f + 1 ≤ senders.length ∧
      ∀ sender ∈ senders, sender ∈ participants ∧ nodeIsByz sender = false ∧
        ∃ r bit, round ≤ r ∧
          (ballotTag owner r .estimate, ballotPayload (some bit)) ∈ ((Net f).node s sender).1.outgoing := by
  obtain ⟨abstract, hvalid, sim, obs⟩ := observed
  let committee := List.range (3 * f + 1)
  let finalizers := voters committee (votes.eligibleFinalVotes committee f) fun _ => true
  have hq : IsQuorum finalizers := (byzantine_quorum_iff f _ (fun n h => by
    rw [StandardConfig.participants_eq (f := f)]
    exact (mem_voters_iff.1 h).1) (voters_nodup _ _ _ List.nodup_range)).2 (of_decide_eq_true quorum)
  obtain ⟨q, hq, hsubset⟩ := hq
  obtain ⟨senders, hs, hsub, honest⟩ := ConsensusAssump.committee_safe q hq
  refine ⟨senders, weak_quorum_nodup f hs, (weak_quorum_len f hs).ge, ?_⟩
  intro sender hm
  have hh := (node_is_byz_false sender).2 (honest sender hm)
  refine ⟨weak_quorum_valid f hs hm, hh, ?_⟩
  obtain ⟨_, value, hv, _⟩ := mem_voters_iff.1 (hsubset (hsub hm))
  obtain ⟨before, after, he, _⟩ := List.lookup_eq_some_iff.1 hv
  have ballot : (sender, value) ∈ votes.finalVotes :=
    (List.mem_filter.1 (show (sender, value) ∈ votes.eligibleFinalVotes committee f by simp [he])).1
  have sent := (deliveredValue_source (obs.finalVotes sender value ballot)).2
  have authored := reachable_honest_ballot_authored hvalid sender owner round .finalVote value hh sent
  obtain ⟨i, hi, hhigh⟩ := reachable_ballot_levels f hvalid sender owner round .finalVote value authored
  obtain ⟨bit, hout⟩ := reachable_round_authors f hvalid sender owner i hi
  exact ⟨i.round, bit, hhigh, (congrArg Node.outgoing (sim.node sender)).symm ▸ hout⟩

/-- A round with a finishing quorum activates for every honest node in bounded
time. Honest final-vote authors each announce their current round. -/
theorem fair_activate_finished_round {f : ℕ} [StandardConfig f]
    {m : ℕ → List (Dist (Net f).State)} {bigStep smallStep : ℕ}
    (fair : FairNetworkTrace (Net f) m bigStep smallStep) :
    BoundedEventual m (fun s t => ∀ owner ∈ participants, ∀ round votes,
      NetworkObservation f s owner round votes → RoundFinishingQuorum f votes →
      ∀ sender ∈ participants, ∀ phase, Activated t (sender, ballotTag owner round phase))
      (smallStep + (bigStep + smallStep)) := by
  refine bounded_eventual_bounded_eventual fair.sgt ?_
    (fair_announce_authored fair) (fair_reported_round fair)
  intro s mid t _ _ _ announce activate owner ho round votes observed quorum sender hs phase
  have ⟨senders, hnd, hcount, sources⟩ := honest_final_sources observed quorum
  apply activate owner ho round _ sender hs phase
  refine ⟨senders, hnd, hcount, ?_⟩
  intro n hn
  obtain ⟨hp, hh, r, bit, hround, authored⟩ := sources n hn
  exact ⟨hp, hh, r, hround, announce n hp hh owner r bit authored⟩

/-- The full finishing view follows its honest authors to every inbox in
bounded time, whether or not some nodes were already far behind. -/
theorem fair_replicate_finished_round {f : ℕ} [StandardConfig f]
    {m : ℕ → List (Dist (Net f).State)} {bigStep smallStep : ℕ}
    (fair : FairNetworkTrace (Net f) m bigStep smallStep) :
    BoundedEventual m (fun s t => ∀ owner ∈ participants, ∀ round votes,
      NetworkObservation f s owner round votes → RoundFinishingQuorum f votes →
      ∀ n ∈ participants, nodeIsByz n = false →
        BallotsReplicated votes (((Net f).node t n).1.roundInbox owner round) (List.range (3 * f + 1)))
      ((smallStep + (bigStep + smallStep)) + 3 * (bigStep + smallStep)) := by
  refine bounded_eventual_bounded_eventual fair.sgt ?_
    (fair_activate_finished_round fair) (fair_round_replication_net fair)
  intro s mid t _ hreach _ activated replication owner ho round votes observed quorum n hn hh
  rw [← StandardConfig.participants_eq (f := f)]
  exact replication owner ho round (activated owner ho round votes observed quorum)
    votes (observed.reach hreach) n hn hh

/-- Every active instance moves beyond a shared finishing quorum after its
replication and one fair owner visit. -/
theorem fair_catch_up {f : ℕ} [StandardConfig f]
    {m : ℕ → List (Dist (Net f).State)} {bigStep smallStep : ℕ}
    (fair : FairNetworkTrace (Net f) m bigStep smallStep) :
    BoundedEventual m (fun s t => ∀ owner ∈ participants, ∀ round votes,
      NetworkObservation f s owner round votes → RoundFinishingQuorum f votes →
      (∀ n ∈ participants, nodeIsByz n = false → ∃ i, ((Net f).node s n).1.instances.lookup owner = some i) →
      ∀ n ∈ participants, nodeIsByz n = false → PastRound ((Net f).node t n).1 owner round)
      (((smallStep + (bigStep + smallStep)) + 3 * (bigStep + smallStep)) + (3 * f + 1) * smallStep) := by
  refine bounded_eventual_bounded_eventual fair.sgt ?_
    (fair_replicate_finished_round fair) (fair_finish_available_round fair)
  intro s mid t hsv hr _ replication advance owner ho round votes observed quorum active
  apply advance owner ho round
  intro n hn hh
  obtain ⟨i, hi⟩ := active n hn hh
  obtain ⟨j, hj, _⟩ := network_rounds_stable hsv hr n owner i hi
  exact ⟨⟨j, hj⟩, (replication owner ho round votes observed quorum n hn hh).final_quorum
    List.nodup_range quorum⟩

end ConsensusCandidate.ProposalSelection
