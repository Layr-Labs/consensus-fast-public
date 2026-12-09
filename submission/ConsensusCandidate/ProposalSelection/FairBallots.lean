import ConsensusCandidate.ProposalSelection.DeliveryTracking
import ConsensusCandidate.ProposalSelection.FairBroadcasts

namespace ConsensusCandidate.ProposalSelection

open Semantics Byzantine MvaImplWithRBC

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig]

private abbrev J (f : ℕ) := withReliableBroadcast f
private abbrev Net (f : ℕ) := (J f).withBracha

def Active (st : RbcState) (id : RbcId) : Prop :=
  ∀ n, n ∈ participants → nodeIsByz n = false → (n, id) ∈ st.activations

def Available (st : RbcState) (id : RbcId) (payload : ByteString) : Prop :=
  st.valueOf id = some payload ∧
    (nodeIsByz id.1 = false ∨ ∃ n, nodeIsByz n = false ∧ (n, id) ∈ st.delivs)

theorem delivered_available {f : ℕ} {s : (J f).State} (hv : (J f).sem.ValidState s)
    {id : RbcId} {value : ByteString} (h : deliveredValue s.2 id = some value) :
    Available s.2 id value := by
  obtain ⟨⟨n, hd⟩, hp⟩ := deliveredValue_source h
  exact ⟨hp, .inr ⟨n, (rbc_deliv_valid (reachable_rbc_valid hv) n id hd).2.1, hd⟩⟩

/-- An active broadcast with an honest source or an honest recipient makes its
usable ballot available in every honest inbox within the Bracha bound. -/
theorem fair_ballot_delivery {f : ℕ} [StandardConfig f]
    {m : ℕ → List (Dist (Net f).State)} {bigStep smallStep : ℕ}
    (fair : FairNetworkTrace (Net f) m bigStep smallStep)
    {mJ : ℕ → List (Dist (J f).State)} (sgt : SegmentTrace (J f).probSem mJ)
    (sim : SgtRefinement m mJ (Sim (J := J f))) :
    BoundedEventual mJ (fun s t => ∀ sender ∈ participants, ∀ owner ∈ participants,
      ∀ round (phase : Phase) (vote : Option Bool), (phase = .finalVote ∨ vote.isSome = true) →
      Active s.2 (sender, ballotTag owner round phase) →
      Available s.2 (sender, ballotTag owner round phase) (ballotPayload vote) →
      ∀ n ∈ participants, nodeIsByz n = false →
        (((J f).node t n).roundInbox owner round).ballot phase sender = some vote)
      (3 * (bigStep + smallStep)) := by
  refine bounded_eventual_imp sgt ?_ (rbc_liveness fair sgt sim)
  intro s t hsv hr hdelivery sender hs owner ho round phase vote hu hact hav n hn hh
  have hid : (n, (sender, ballotTag owner round phase)) ∈ t.2.delivs :=
    hdelivery _ hact (hav.2.imp (fun h => ⟨h, by simp [hav.1]⟩) id) n hn hh
  have hwire := rbc_input_mono (rbc_projection_reach hr) _ _ hav.1
  exact delivered_ballot_recorded f (valid_reach_valid hsv hr) n sender owner round phase vote
    (StandardConfig.participants_eq (f := f) ▸ hs)
    (StandardConfig.participants_eq (f := f) ▸ ho) hu hid hwire

end ConsensusCandidate.ProposalSelection
