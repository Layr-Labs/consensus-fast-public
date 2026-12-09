import ConsensusCandidate.ProposalSelection.Activation
import ConsensusCandidate.Liveness.DasLivenessLink

namespace ConsensusCandidate.ProposalSelection

open Semantics Byzantine MvaImplWithRBC

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig]

private abbrev J (f : ℕ) := withReliableBroadcast f
private abbrev Net (f : ℕ) := (J f).withBracha

/-- Lift a fair network trace to the logical reliable-broadcast system. Its
ideal broadcast service is subsequently used with the concrete fairness bound. -/
theorem abstract_broadcast_trace {f : ℕ} {m : ℕ → List (Dist (Net f).State)}
    (sgt : SegmentTrace (Net f).probSem m) :
    ∃ mJ, SegmentTrace (J f).probSem mJ ∧ SgtRefinement m mJ (Sim (J := J f)) := by
  obtain ⟨mJ, sgtJ, hsim⟩ := sgt_lift (PB := (J f).probSem) sgt (Sim (J := J f))
    (fun st hv => by
      obtain ⟨t, ht, h⟩ := sim_reach sim_init (valid_init_reachable.1 hv)
      exact ⟨t, valid_init_reachable.2 ht, h⟩)
    (fun _ _ _ _ _ h hs => probSim h hs)
  exact ⟨mJ, sgtJ, sgt_refinement_imp hsim (fun _ _ h => h.1)⟩

omit [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig] in
private theorem BrachaNode.prepare_requested (b : BrachaNode) (nid : ℕ) (acts : List RbcId)
    (bs : List (ByteString × ByteString)) : acts ⊆ (b.prepare nid acts bs).1.activated := by
  let init : BrachaNode × List BrachaMsg := ({ b with activated := acts ++ b.activated }, [])
  have hb := BrachaNode.StepOK.foldl (BrachaNode.stepOK_broadcastStep nid) bs init
  have he := BrachaNode.StepOK.foldl (BrachaNode.stepOK_echoStepIn b.received) b.pendE
    (bs.foldl (BrachaNode.broadcastStep nid) init)
  have hr := BrachaNode.stepOK_readyScanP b.pendR [] [] []
    (b.pendE.foldl (BrachaNode.echoStepIn b.received) (bs.foldl (BrachaNode.broadcastStep nid) init)) b.pendR
  intro i hi
  simp only [BrachaNode.prepare, BrachaNode.echoScanP_fst]
  exact hr.grows.activated (he.grows.activated (hb.grows.activated (by
    change i ∈ acts ++ b.activated
    exact List.mem_append_left _ hi)))

omit [ConsensusAssump] in
private theorem activated_doSend {f : ℕ} (s : (Net f).State) (n : ℕ) (id : RbcId)
    (hi : id ∈ ((J f).rbcActivate n ((Net f).node s n).1).2) :
    id ∈ (bnode ((Net f).doSend n s) n).activated := by
  rw [bnode_doSend_self]
  exact (BrachaNode.collectOutputs_grows _).activated
    (BrachaNode.prepare_requested _ _ _ _ hi)

omit [ConsensusAssump] in
theorem fair_requested_activation {f : ℕ} {m : ℕ → List (Dist (Net f).State)}
    {bigStep smallStep : ℕ} (fair : FairNetworkTrace (Net f) m bigStep smallStep) :
    BoundedEventual m (fun s s' => ∀ i,
      (∀ t, (Net f).sem.Reachable s t → ∀ n, n ∈ participants → nodeIsByz n = false →
        i ∈ ((J f).rbcActivate n ((Net f).node t n).1).2) →
      Activated s' i) smallStep := by
  have sends : BoundedEventual m (fun s s' => ∀ n, n ∈ participants ∧ nodeIsByz n = false →
      s.sendCountOf n < s'.sendCountOf n) smallStep :=
    bounded_eventual_forall_with_cond.1 (fun n hn => fair.progress .send n hn.1 hn.2)
  refine bounded_eventual_imp fair.sgt ?_ sends
  intro s s' _ hreach hsend i hrequest n hn hh
  obtain ⟨t, ht, _, _, ht'⟩ := (Net f).exists_send_of_sendCountOf_lt hreach (hsend n ⟨hn, hh⟩)
  exact ((reach_grows ht').1 n).activated (activated_doSend t n i (hrequest t ht n hn hh))

omit [ConsensusAssump] in
theorem fair_proposal_activation {f : ℕ} [StandardConfig f] {m : ℕ → List (Dist (Net f).State)}
    {bigStep smallStep : ℕ} (fair : FairNetworkTrace (Net f) m bigStep smallStep) :
    BoundedEventual m (fun _ s => ∀ sender ∈ participants, Activated s (sender, [0])) smallStep := by
  refine bounded_eventual_imp fair.sgt ?_ (fair_requested_activation fair)
  intro s s' _ _ hg sender hs
  apply hg
  intro t _ n _ _
  exact Node.activation_proposal _ _ _ _ (StandardConfig.participants_eq (f := f) ▸ hs)

end ConsensusCandidate.ProposalSelection
