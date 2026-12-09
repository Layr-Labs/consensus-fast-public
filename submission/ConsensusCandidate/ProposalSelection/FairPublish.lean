import ConsensusCandidate.ProposalSelection.FairBroadcasts

namespace ConsensusCandidate.ProposalSelection

open Semantics Byzantine MvaImplWithRBC

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig]

private abbrev J (f : ℕ) := withReliableBroadcast f
private abbrev Net (f : ℕ) := (J f).withBracha

attribute [local instance_reducible] withReliableBroadcast

private theorem requested_broadcast_has_value (s : RbcState) (n : ℕ) (tag : ByteString)
    (bs : List (ByteString × ByteString)) (hp : n ∈ participants) (hh : nodeIsByz n = false)
    (active : (n, (n, tag)) ∈ s.activations) (requested : ∃ v, (tag, v) ∈ bs) :
    ∃ v, (s.broadcastAll n bs).valueOf (n, tag) = some v := by
  obtain ⟨v, hv⟩ := requested
  induction bs generalizing s with
  | nil => cases hv
  | cons head bs ih =>
    rw [List.mem_cons] at hv
    simp only [RbcState.broadcastAll, List.foldl_cons]
    rcases hv with rfl | hm
    · by_cases he : s.valueOf (n, tag) = none
      · have hcheck : (n, (n, tag)) ∈ s.activations ∧ s.valueOf (n, tag) = none := ⟨active, he⟩
        rw [if_pos hcheck]
        have hval : (s.broadcast (n, tag) v).valueOf (n, tag) = some v := by
          rw [RbcState.valueOf_broadcast, if_pos rfl]
        exact ⟨v, rbc_input_mono (RbcState.broadcastAll_reachable hp hh bs _) _ _ hval⟩
      · obtain ⟨old, hold⟩ := Option.ne_none_iff_exists'.1 he
        rw [if_neg (fun h => he h.2)]
        exact ⟨old, rbc_input_mono (RbcState.broadcastAll_reachable hp hh bs s) _ _ hold⟩
    · split
      · exact ih _ active hm
      · exact ih _ active hm

private theorem send_publishes {f : ℕ} {s : (Net f).State} (hvalid : (Net f).sem.ValidState s)
    (n : ℕ) (tag : ByteString) (hp : n ∈ participants) (hh : nodeIsByz n = false)
    (activate : (n, tag) ∈ (((Net f).node s n).1 : Node).activations (List.range (3 * f + 1)) f)
    (broadcast : ∃ v, (tag, v) ∈ (((Net f).node s n).1 : Node).broadcasts) :
    ∃ v, .init (n, tag) v ∈ (bnode ((Net f).doSend n s) n).sentMsgs := by
  obtain ⟨sJ, _, hsim⟩ := sim_reach (J := J f) sim_init (valid_init_reachable.1 hvalid)
  let nd := ((Net f).node s n).1
  let acts := nd.activations (List.range (3 * f + 1)) f
  let bs := nd.broadcasts
  let p := (bnode s n).prepare n acts bs
  have hprep := (hsim.bracha.prepare hh (hsim.pend n) acts bs).1
  have active : (n, (n, tag)) ∈ (sJ.2.activateAll n acts).activations :=
    (RbcState.mem_activateAll _ _ _ _).2 (.inl ⟨rfl, activate⟩)
  obtain ⟨v, hv⟩ := requested_broadcast_has_value _ n tag bs hp hh active broadcast
  rw [hprep.valHonest (n, tag) hh, Function.update_self] at hv
  have inv := (BrachaNode.stepOK_prepare (bnode s n) n acts bs).inv ((wInv_of_valid hvalid).node n)
  have hinit : .init (n, tag) v ∈ p.1.sentMsgs := inv.init _ _ hv
  rw [bnode_doSend_self]
  exact ⟨v, (BrachaNode.collectOutputs_grows _).sentMsgs hinit⟩

/-- A ballot or proposal that remains requested is published by the next fair
send of its honest source. -/
theorem fair_honest_publish {f : ℕ} {m : ℕ → List (Dist (Net f).State)}
    {bigStep smallStep : ℕ} (fair : FairNetworkTrace (Net f) m bigStep smallStep) :
    BoundedEventual m (fun s t => ∀ n ∈ participants, nodeIsByz n = false → ∀ tag,
      (∀ u, (Net f).sem.Reachable s u →
        (n, tag) ∈ (((Net f).node u n).1 : Node).activations (List.range (3 * f + 1)) f ∧
        ∃ v, (tag, v) ∈ (((Net f).node u n).1 : Node).broadcasts) →
      ∃ v, .init (n, tag) v ∈ (bnode t n).sentMsgs) smallStep := by
  refine bounded_eventual_imp fair.sgt ?_ (eventually_send fair)
  intro s t hs _ send n hn hh tag hrequest
  obtain ⟨u, hu, ht⟩ := send n hn hh
  obtain ⟨active, outgoing⟩ := hrequest u hu
  obtain ⟨v, hi⟩ := send_publishes (valid_reach_valid hs hu) n tag hn hh active outgoing
  exact ⟨v, ((reach_grows ht).1 n).sentMsgs hi⟩

end ConsensusCandidate.ProposalSelection
