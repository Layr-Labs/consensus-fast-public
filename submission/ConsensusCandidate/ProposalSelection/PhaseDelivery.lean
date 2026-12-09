import ConsensusCandidate.ProposalSelection.PhaseEvidence
import ConsensusCandidate.ProposalSelection.FairPublish
import ConsensusCandidate.ProposalSelection.FairCatchUp

namespace ConsensusCandidate.ProposalSelection

open Semantics Byzantine MvaImplWithRBC

private theorem quorum_subset {f : ℕ} {l t : List ℕ}
    (nd : l.Nodup) (sub : l ⊆ t) (h : hasQuorum f l = true) : hasQuorum f t = true :=
  decide_eq_true ((of_decide_eq_true h).trans (nd.length_le_of_subset sub))

private theorem nonempty_subset {l t : List ℕ} (sub : l ⊆ t) (h : l.isEmpty = false) :
    t.isEmpty = false := by
  cases t with
  | nil =>
    cases l with
    | nil => cases h
    | cons n l => exact (List.not_mem_nil (sub List.mem_cons_self)).elim
  | cons n l => rfl

theorem FinalEligible.replicated {f : ℕ} {committee : List ℕ} {a b : RoundVotes} {vote : Option Bool}
    (h : FinalEligible committee f a vote) (rep : BallotsReplicated a b committee)
    (nd : committee.Nodup) : FinalEligible committee f b vote := by
  cases vote with
  | some bit => exact quorum_subset (voters_nodup _ _ _ nd) (rep.preference_voters nd _) h
  | none =>
    exact ⟨quorum_subset (voters_nodup _ _ _ nd) (rep.preference_voters nd _) h.1,
      nonempty_subset (rep.preference_voters nd _) h.2.1,
      nonempty_subset (rep.preference_voters nd _) h.2.2⟩

def BallotReady (committee : List ℕ) (f : ℕ) (votes : RoundVotes) (sender : ℕ) (phase : Phase) : Prop :=
  ∃ vote, votes.ballot phase sender = some vote ∧
    match phase with
    | .estimate => vote.isSome = true
    | .preference => ∃ b, vote = some b ∧ PreferenceEligible committee f votes b
    | .finalVote => FinalEligible committee f votes vote

private theorem witness_replication {broadcast : RbcId → Option ByteString} {f owner round : ℕ}
    {phase : Phase} {vote : Option Bool} (w : PhaseWitness broadcast f owner round phase vote)
    {b : RoundVotes}
    (rep : ∀ a, RoundObservation broadcast owner round a →
      BallotsReplicated a b (List.range (3 * f + 1))) :
    match phase with
    | .estimate => vote.isSome = true
    | .preference => ∃ bit, vote = some bit ∧ PreferenceEligible (List.range (3 * f + 1)) f b bit
    | .finalVote => FinalEligible (List.range (3 * f + 1)) f b vote := by
  obtain ⟨a, observed, eligible⟩ := w
  cases phase with
  | estimate => exact eligible
  | preference =>
    obtain ⟨bit, heq, h⟩ := eligible
    exact ⟨bit, heq, (rep a observed).supports List.nodup_range h⟩
  | finalVote => exact FinalEligible.replicated eligible (rep a observed) List.nodup_range

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig]

private abbrev J (f : ℕ) := withReliableBroadcast f
private abbrev Net (f : ℕ) := (J f).withBracha

attribute [local instance_reducible] withReliableBroadcast

private theorem authentic_phase_witness {f owner round : ℕ} {s : (J f).State}
    (hv : (J f).sem.ValidState s) (sender : ℕ) (hh : nodeIsByz sender = false)
    (phase : Phase) (payload : ByteString)
    (wire : s.2.valueOf (sender, ballotTag owner round phase) = some payload) :
    ∃ vote, payload = ballotPayload vote ∧ PhaseWitness (deliveredValue s.2) f owner round phase vote := by
  have authored := reachable_honest_wire_authored hv sender _ payload hh
    (ballotTag_ne_proposal _ _ _) wire
  obtain ⟨other, r, p, vote, heq, hpay, license⟩ :=
    reachable_delivered_phase_evidence f hv sender (ballotTag owner round phase) payload authored
  have parsed := congrArg decodeBallotTag heq
  simp only [decodeBallotTag_ballotTag, Option.some.injEq, Prod.mk.injEq] at parsed
  obtain ⟨rfl, rfl, rfl⟩ := parsed
  exact ⟨vote, hpay, license⟩

private theorem declared_ballot_arrives {f : ℕ} [StandardConfig f]
    {m : ℕ → List (Dist (Net f).State)} {bigStep smallStep : ℕ}
    (fair : FairNetworkTrace (Net f) m bigStep smallStep) :
    BoundedEventual m (fun s t => ∀ owner ∈ participants, ∀ round,
      (∀ sender ∈ participants, ∀ phase, Activated s (sender, ballotTag owner round phase)) →
      ∀ sender ∈ participants, nodeIsByz sender = false → ∀ phase payload,
        BrachaMsg.init (sender, ballotTag owner round phase) payload ∈ (bnode s sender).sentMsgs →
      ∀ n ∈ participants, nodeIsByz n = false →
        BallotReady (List.range (3 * f + 1)) f (((Net f).node t n).1.roundInbox owner round) sender phase)
      (3 * (bigStep + smallStep)) := by
  obtain ⟨mJ, _, aligned⟩ := abstract_broadcast_trace fair.sgt
  have rbc := bracha_liveness fair (always_of_sgt_refinement aligned)
  refine bounded_eventual_imp fair.sgt ?_ (bounded_eventual_conjunction rbc (fair_round_replication_net fair))
  intro s t hsv hr ⟨hRbc, hRep⟩ owner ho round active sender hs hh phase payload hinit n hn nh
  obtain ⟨u, hu, simS⟩ := sim_reach (J := J f) sim_init (valid_init_reachable.1 hsv)
  obtain ⟨v, hr', simT⟩ := sim_reach simS hr
  have uv := valid_init_reachable.2 hu
  have vv := valid_reach_valid uv hr'
  let id : RbcId := (sender, ballotTag owner round phase)
  have hwire : u.2.valueOf id = some payload :=
    (simS.bracha.valHonest id hh).trans (simS.bracha.inv.sent sender (.init id payload) hh hinit).2
  obtain ⟨vote, hpay, hw⟩ := authentic_phase_witness uv sender hh phase payload hwire
  subst payload
  have atDestination := hRbc id (active sender hs phase) (.inl ⟨hs, hh, _, hinit⟩) n hn nh
  have hdeliv := (simT.deliv n id nh).2 atDestination
  rw [simT.node]
  refine ⟨vote, ?_, ?_⟩
  · have useful : phase = .finalVote ∨ vote.isSome = true := by
      obtain ⟨view, _, valid⟩ := hw
      cases phase with
      | estimate => exact .inr valid
      | preference =>
        obtain ⟨bit, rfl, _⟩ := valid
        exact .inr rfl
      | finalVote => exact .inl rfl
    exact delivered_ballot_recorded f vv n sender owner round phase vote
      (StandardConfig.participants_eq (f := f) ▸ hs) (StandardConfig.participants_eq (f := f) ▸ ho)
      useful hdeliv (rbc_input_mono (rbc_projection_reach hr') _ _ hwire)
  · apply witness_replication hw
    intro view obs
    rw [← simT.node, ← StandardConfig.participants_eq (f := f)]
    exact hRep owner ho round (active) view ⟨u, uv, simS, obs⟩ n hn nh

/-- If every honest node has authored a ballot and reached its round, all
honest inboxes receive eligible ballots for that phase within one fixed bound. -/
theorem fair_deliver_honest_phase {f : ℕ} [StandardConfig f]
    {m : ℕ → List (Dist (Net f).State)} {bigStep smallStep : ℕ}
    (fair : FairNetworkTrace (Net f) m bigStep smallStep) :
    BoundedEventual m (fun s t => ∀ owner ∈ participants, ∀ round phase,
      (∀ n ∈ participants, nodeIsByz n = false → ∃ i,
        ((Net f).node s n).1.instances.lookup owner = some i ∧ round ≤ i.round) →
      (∀ sender ∈ participants, nodeIsByz sender = false → ∃ vote,
        (ballotTag owner round phase, ballotPayload vote) ∈ ((Net f).node s sender).1.outgoing) →
      ∀ n ∈ participants, nodeIsByz n = false → ∀ sender ∈ participants, nodeIsByz sender = false →
        BallotReady (List.range (3 * f + 1)) f (((Net f).node t n).1.roundInbox owner round) sender phase)
      (smallStep + 3 * (bigStep + smallStep)) := by
  refine bounded_eventual_bounded_eventual fair.sgt ?_
    (bounded_eventual_conjunction (fair_current_round_activation fair) (fair_honest_publish fair))
    (declared_ballot_arrives fair)
  intro s mid t hsv hr _ ⟨activate, publish⟩ deliver owner ho round phase levels authored n hn nh sender hs hh
  have requested : ∀ u, (Net f).sem.Reachable s u →
      (sender, ballotTag owner round phase) ∈
        (((Net f).node u sender).1 : Node).activations (List.range (3 * f + 1)) f ∧
      ∃ v, (ballotTag owner round phase, v) ∈ (((Net f).node u sender).1 : Node).broadcasts := by
    intro u hu
    have hpart := StandardConfig.participants_eq (f := f)
    let nd := ((Net f).node u sender).1
    obtain ⟨i, hi, hge⟩ := levels sender hs hh
    obtain ⟨j, hj, hjge⟩ := network_rounds_stable hsv hu sender owner i hi
    have activate_here := Node.activationRound_atLeast_local nd (List.range (3 * f + 1)) f owner
    rw [hj] at activate_here
    refine ⟨Node.activation_ballot nd _ _ _ _ _ _ (hpart ▸ hs) (hpart ▸ ho)
      (hge.trans (hjge.trans activate_here)), ?_⟩
    obtain ⟨vote, hvote⟩ := authored sender hs hh
    have pending := network_outbox_grows hsv hu sender hvote
    exact ⟨ballotPayload vote, List.mem_append_right _ (List.mem_filter.2
      ⟨pending, by simp [ballotTag_ne_proposal]⟩)⟩
  obtain ⟨value, hpub⟩ := publish sender hs hh (ballotTag owner round phase) requested
  exact deliver owner ho round (activate owner ho round levels) sender hs hh phase value hpub n hn nh

end ConsensusCandidate.ProposalSelection
