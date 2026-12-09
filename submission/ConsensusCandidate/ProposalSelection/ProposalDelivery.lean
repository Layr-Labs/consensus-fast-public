import ConsensusCandidate.ProposalSelection.ApplicationState
import ConsensusCandidate.ProposalSelection.FairBallots

namespace ConsensusCandidate.ProposalSelection

open Semantics Byzantine MvaImplWithRBC

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig]

private abbrev J (f : ℕ) := withReliableBroadcast f
private abbrev Net (f : ℕ) := (J f).withBracha

attribute [local instance_reducible] withReliableBroadcast

private theorem proposal_receive {committee : List ℕ} {s : Node} {broadcast : RbcId → Option ByteString}
    {sender : ℕ} {payload : ByteString} {v : ConsensusVal}
    (hs : sender ∈ committee) (obs : NodeObservation broadcast s)
    (hw : broadcast (sender, [0]) = some payload) (hd : ConsensusValSerial.decode payload = some v) :
    (s.deliver committee (sender, [0]) payload).proposals.lookup sender = some v := by
  simp [Node.deliver, hs, hd]
  cases hold : s.proposals.lookup sender with
  | none => exact lookup_remember_same _ _ _ hold
  | some w =>
    obtain ⟨l, r, he, _⟩ := List.lookup_eq_some_iff.1 hold
    obtain ⟨b, hb, hd'⟩ := obs.proposals sender w (by simp [he])
    have eq := Option.some.inj (hw.symm.trans hb)
    subst b
    have same := Option.some.inj (hd.symm.trans hd')
    subst w
    exact remember_preserves_lookup _ _ _ _ _ hold

/-- An abstract delivery of the proposal places its value in the recipient's
proposal map and later steps retain that value. -/
theorem delivered_proposal_recorded (f : ℕ) {s : (J f).State} (hv : (J f).sem.ValidState s)
    (n sender : ℕ) (hp : sender ∈ List.range (3 * f + 1))
    {payload : ByteString} {v : ConsensusVal} (hdeliv : (n, (sender, [0])) ∈ s.2.delivs)
    (hw : s.2.valueOf (sender, [0]) = some payload) (hd : ConsensusValSerial.decode payload = some v) :
    ((J f).node s n).proposals.lookup sender = some v := by
  induction hv with
  | init => cases hdeliv
  | @step prior next hprior h ih =>
    have growth := (step_preserves_choices h n).1
    have hr := rbc_projection_step h
    have before : (n, (sender, [0])) ∈ prior.2.delivs → ((J f).node next n).proposals.lookup sender = some v := by
      intro hpast
      have existsPayload := (rbc_deliv_valid (reachable_rbc_valid hprior) n (sender, [0]) hpast).2.2.2
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 existsPayload
      have eq := Option.some.inj ((rbc_input_mono hr _ _ hb).symm.trans hw)
      subst b
      exact growth.proposal sender v (ih hpast hb)
    cases h with
    | addValidVote | propose | «return» => exact before hdeliv
    | ofLocal hlocal he =>
      cases hlocal with
      | base _ =>
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
        exact before hdeliv
      | rbcActivate _ _ =>
        rw [List.mem_singleton.1 he] at hdeliv
        exact before (by simpa [MvaImplWithRBC.doRbcActivate, RbcState.delivs_activateAll] using hdeliv)
      | rbcBroadcast _ _ =>
        rw [List.mem_singleton.1 he] at hdeliv
        exact before (by simpa [MvaImplWithRBC.doRbcBroadcast, RbcState.delivs_broadcastAll] using hdeliv)
      | @rbcDeliver actor id b _ _ _ _ hb =>
        rw [List.mem_singleton.1 he] at hdeliv hw before ⊢
        rcases List.mem_cons.1 hdeliv with heq | hold
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          have eq := Option.some.inj (hw.symm.trans hb)
          subst b
          rw [MvaImplWithRBC.node_doRbcDeliver, if_pos rfl]
          exact proposal_receive hp (reachable_node_observation f hprior n) hb hd
        · exact before hold
      | rbcAdversary hb =>
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
        cases hb with
        | broadcastByz =>
          cases List.mem_singleton.1 hu
          exact before hdeliv

theorem fair_proposal_delivery {f : ℕ} [StandardConfig f]
    {m : ℕ → List (Dist (Net f).State)} {bigStep smallStep : ℕ}
    (fair : FairNetworkTrace (Net f) m bigStep smallStep)
    {mJ : ℕ → List (Dist (J f).State)} (sgt : SegmentTrace (J f).probSem mJ)
    (sim : SgtRefinement m mJ (Sim (J := J f))) :
    BoundedEventual mJ (fun s t => ∀ sender ∈ participants, ∀ payload v,
      Active s.2 (sender, [0]) → Available s.2 (sender, [0]) payload →
      ConsensusValSerial.decode payload = some v →
      ∀ n ∈ participants, nodeIsByz n = false →
        ((J f).node t n).proposals.lookup sender = some v)
      (3 * (bigStep + smallStep)) := by
  refine bounded_eventual_imp sgt ?_ (rbc_liveness fair sgt sim)
  intro s t hsv hr hdelivery sender hs payload v hact hav decoded n hn hh
  have hid : (n, (sender, [0])) ∈ t.2.delivs :=
    hdelivery _ hact (hav.2.imp (fun h => ⟨h, by simp [hav.1]⟩) id) n hn hh
  have hwire := rbc_input_mono (rbc_projection_reach hr) _ _ hav.1
  exact delivered_proposal_recorded f (valid_reach_valid hsv hr) n sender
    (StandardConfig.participants_eq (f := f) ▸ hs) hid hwire decoded

end ConsensusCandidate.ProposalSelection
