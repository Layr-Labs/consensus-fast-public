import ConsensusCandidate.ProposalSelection.ProposalDelivery
import ConsensusCandidate.ProposalSelection.VerdictSpread

namespace ConsensusCandidate.ProposalSelection

open Semantics Byzantine MvaImplWithRBC

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig]

private abbrev J (f : ℕ) := withReliableBroadcast f
private abbrev Net (f : ℕ) := (J f).withBracha

attribute [local instance_reducible] withReliableBroadcast

private theorem own_wire {f : ℕ} {s : (J f).State} (valid : (J f).sem.ValidState s)
    (n : ℕ) (hh : nodeIsByz n = false) {payload : ByteString}
    (h : s.2.valueOf (n, [0]) = some payload) :
    ∃ v, ((J f).node s n).ownProposal = some v ∧ payload = ConsensusValSerial.encode v := by
  induction valid with
  | init => simp [MvaImplWithRBC.sem, MvaImplWithRBC.init, RbcState.valueOf, RbcState.init] at h
  | @step prior next hprior step ih =>
    cases step with
    | addValidVote =>
      obtain ⟨v, hv, rfl⟩ := ih h
      refine ⟨v, ?_, rfl⟩
      rw [MvaImplWithRBC.doAddValidVote]
      change ((J f).base.node ((J f).base.doAddValidVote _ _ prior.1) n).ownProposal = _
      rw [MvaImpl.node_doAddValidVote]
      split <;> (first | subst n | skip) <;> exact hv
    | propose =>
      obtain ⟨v, hv, rfl⟩ := ih h
      refine ⟨v, ?_, rfl⟩
      rw [MvaImplWithRBC.doPropose]
      change ((J f).base.node ((J f).base.doPropose _ _ prior.1) n).ownProposal = _
      rw [MvaImpl.node_doPropose]
      split
      · subst n
        change (((J f).node prior _).ownProposal.or (some _)) = _
        simp [hv]
      · exact hv
    | «return» =>
      obtain ⟨v, hv, rfl⟩ := ih h
      refine ⟨v, ?_, rfl⟩
      rw [MvaImplWithRBC.doReturn]
      change ((J f).base.node ((J f).base.doReturn _ prior.1) n).ownProposal = _
      rw [MvaImpl.node_doReturn]
      split <;> (first | subst n | skip) <;> exact hv
    | @ofLocal _ _ e hlocal he =>
      have nodes := congrArg ApplicationState.ownProposal (local_preserves_app hlocal he n).1
      change ((J f).node e.1 n).ownProposal = ((J f).node prior n).ownProposal at nodes
      rw [nodes]
      cases hlocal with
      | base hb =>
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
        exact ih h
      | rbcActivate _ _ =>
        rw [List.mem_singleton.1 he] at h
        exact ih (by simpa [MvaImplWithRBC.doRbcActivate, RbcState.valueOf,
          RbcState.inputs_activateAll] using h)
      | @rbcBroadcast actor _ _ _ =>
        rw [List.mem_singleton.1 he] at h
        change (prior.2.broadcastAll actor ((J f).node prior actor).broadcasts).valueOf (n, [0]) = _ at h
        rcases broadcastAll_value_origin h with hold | ⟨same, book⟩
        · exact ih hold
        · change n = actor at same
          subst actor
          rcases List.mem_append.1 book with proposal | ballot
          · cases own : ((J f).node prior n).ownProposal with
            | none => simp [own] at proposal
            | some value => exact ⟨value, rfl, by simpa [own] using proposal⟩
          · have bad := (List.mem_filter.1 ballot).2
            simp at bad
      | rbcDeliver _ _ _ _ =>
        rw [List.mem_singleton.1 he] at h
        exact ih h
      | rbcAdversary hb =>
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
        cases hb with
        | @broadcastByz actor tag bytes _ _ hbyz _ =>
          cases List.mem_singleton.1 hu
          change (prior.2.broadcast (actor, tag) bytes).valueOf (n, [0]) = _ at h
          rw [RbcState.valueOf_broadcast] at h
          split at h
          · rename_i same
            have eq : n = actor := congrArg Prod.fst same
            subst actor
            rw [hh] at hbyz
            contradiction
          · exact ih h

def WireAvailable (f : ℕ) (s : (Net f).State) (owner : ℕ) (v : ConsensusVal) : Prop :=
  ∃ t : (J f).State, (J f).sem.ValidState t ∧ Sim s t ∧ ∃ bytes,
    Available t.2 (owner, [0]) bytes ∧ ConsensusValSerial.decode bytes = some v

private theorem fair_replicate_proposal {f : ℕ} [StandardConfig f]
    {m : ℕ → List (Dist (Net f).State)} {bigStep smallStep : ℕ}
    (fair : FairNetworkTrace (Net f) m bigStep smallStep) :
    BoundedEventual m (fun s t => ∀ owner ∈ participants, ∀ v,
      Activated s (owner, [0]) → WireAvailable f s owner v →
      ∀ n ∈ participants, nodeIsByz n = false → ((Net f).node t n).1.proposals.lookup owner = some v)
      (3 * (bigStep + smallStep)) := by
  obtain ⟨mJ, _, linked⟩ := abstract_broadcast_trace fair.sgt
  refine bounded_eventual_imp fair.sgt ?_ (bracha_liveness fair (always_of_sgt_refinement linked))
  intro s t concreteValid reach deliver owner ho v active available n hn hh
  obtain ⟨sJ, valid, sim, bytes, ⟨wire, source⟩, decode⟩ := available
  have availableNet : (owner ∈ participants ∧ nodeIsByz owner = false ∧
        ∃ bytes, BrachaMsg.init (owner, [0]) bytes ∈ (bnode s owner).sentMsgs) ∨
      (∃ k, nodeIsByz k = false ∧ (owner, [0]) ∈ (bnode s k).outputs) := by
    rcases source with honest | ⟨k, hk, seen⟩
    · have bw := (sim.bracha.valHonest (owner, [0]) honest).symm.trans wire
      exact .inl ⟨ho, honest, bytes, ((wInv_of_valid concreteValid).node owner).init _ _ bw⟩
    · exact .inr ⟨k, hk, (sim.deliv k (owner, [0]) hk).1 seen⟩
  obtain ⟨tJ, reached, endSim⟩ := sim_reach sim reach
  have output := deliver (owner, [0]) active availableNet n hn hh
  have seen := (endSim.deliv n (owner, [0]) hh).2 output
  rw [endSim.node]
  exact delivered_proposal_recorded f (valid_reach_valid valid reached) n owner
    (StandardConfig.participants_eq (f := f) ▸ ho) seen (rbc_input_mono (rbc_projection_reach reached) _ _ wire) decode

theorem fair_honest_proposal {f : ℕ} [StandardConfig f]
    {m : ℕ → List (Dist (Net f).State)} {bigStep smallStep : ℕ}
    (fair : FairNetworkTrace (Net f) m bigStep smallStep) :
    BoundedEventual m (fun s t => ∀ owner ∈ participants, nodeIsByz owner = false → ∀ v,
      ((Net f).node s owner).1.ownProposal = some v →
      ∀ n ∈ participants, nodeIsByz n = false → ((Net f).node t n).1.proposals.lookup owner = some v)
      (smallStep + 3 * (bigStep + smallStep)) := by
  refine bounded_eventual_bounded_eventual fair.sgt ?_
    (bounded_eventual_conjunction (fair_honest_publish fair) (fair_proposal_activation fair))
    (fair_replicate_proposal fair)
  intro s mid t valid reach _ ⟨publish, activate⟩ deliver owner ho hh v proposal
  have requested (u : (Net f).State) (hu : (Net f).sem.Reachable s u) :
      (owner, [0]) ∈ (((Net f).node u owner).1 : Node).activations (List.range (3 * f + 1)) f ∧
      ∃ b, ([0], b) ∈ (((Net f).node u owner).1 : Node).broadcasts := by
    refine ⟨Node.activation_proposal _ _ _ _ (StandardConfig.participants_eq (f := f) ▸ ho),
      ConsensusValSerial.encode v, ?_⟩
    have haveInput := own_proposal_persists valid hu ho hh proposal
    simp [Node.broadcasts, haveInput]
  obtain ⟨payload, hinit⟩ := publish owner ho hh [0] requested
  obtain ⟨u, hr, sim⟩ := sim_reach (J := J f) sim_init (valid_init_reachable.1 (valid_reach_valid valid reach))
  have uv := valid_init_reachable.2 hr
  have wire := (sim.bracha.valHonest (owner, [0]) hh).trans
    (sim.bracha.inv.sent owner (.init (owner, [0]) payload) hh hinit).2
  obtain ⟨value, haveValue, hp⟩ := own_wire uv owner hh wire
  have own := own_proposal_persists valid reach ho hh proposal
  rw [sim.node, haveValue] at own
  cases own
  exact deliver owner ho v (activate owner ho) ⟨u, uv, sim, payload, ⟨wire, .inl hh⟩,
    by rw [hp, ConsensusValSerial.decode_encode]⟩

theorem accepted_inputs {f : ℕ} [StandardConfig f] {s : (Net f).State} {n owner : ℕ}
    (valid : (Net f).sem.ValidState s) (accept : ((Net f).node s n).1.decisionFor owner = some (owner, true)) :
    ∃ sender v, sender ∈ participants ∧ nodeIsByz sender = false ∧
      v ∈ ((Net f).node s sender).1.validVotes ∧ WireAvailable f s owner v := by
  obtain ⟨u, hr, sim⟩ := sim_reach (J := J f) sim_init (valid_init_reachable.1 valid)
  have uv := valid_init_reachable.2 hr
  rw [sim.node] at accept
  obtain ⟨sender, v, hs, hh, known, vote⟩ := accepted_proposal_available uv accept
  obtain ⟨before, after, hl, _⟩ := List.lookup_eq_some_iff.1 known
  have obs := reachable_delivered_observation f uv sender
  obtain ⟨bytes, wire, decode⟩ := obs.proposals owner v (by simp [hl])
  refine ⟨sender, v, hs, hh, ?_, u, uv, sim, bytes, delivered_available uv wire, decode⟩
  rwa [sim.node]

theorem WireAvailable.reach {f owner : ℕ} {s t : (Net f).State} {v : ConsensusVal}
    (h : WireAvailable f s owner v) (hr : (Net f).sem.Reachable s t) : WireAvailable f t owner v := by
  obtain ⟨a, ha, sa, bytes, ⟨wire, source⟩, decode⟩ := h
  obtain ⟨b, hab, sb⟩ := sim_reach sa hr
  refine ⟨b, valid_reach_valid ha hab, sb, bytes, ⟨rbc_input_mono (rbc_projection_reach hab) _ _ wire, ?_⟩, decode⟩
  exact source.imp id (fun ⟨k, hk, delivered⟩ => ⟨k, hk, rbc_deliv_mono (rbc_projection_reach hab) delivered⟩)

theorem fair_known_proposal {f : ℕ} [StandardConfig f]
    {m : ℕ → List (Dist (Net f).State)} {bigStep smallStep : ℕ}
    (fair : FairNetworkTrace (Net f) m bigStep smallStep) :
    BoundedEventual m (fun s t => ∀ owner ∈ participants, ∀ n,
      ((Net f).node s n).1.decisionFor owner = some (owner, true) →
      ∃ v, (∀ k ∈ participants, nodeIsByz k = false → ((Net f).node t k).1.proposals.lookup owner = some v) ∧
        ∃ sender ∈ participants, nodeIsByz sender = false ∧ v ∈ ((Net f).node s sender).1.validVotes)
      (smallStep + 3 * (bigStep + smallStep)) := by
  refine bounded_eventual_bounded_eventual fair.sgt ?_ (fair_proposal_activation fair) (fair_replicate_proposal fair)
  intro s mid t valid reach _ activate deliver owner ho n accept
  obtain ⟨sender, v, hs, hh, hv, ready⟩ := accepted_inputs valid accept
  exact ⟨v, deliver owner ho v (activate owner ho) (ready.reach reach), sender, hs, hh, hv⟩

end ConsensusCandidate.ProposalSelection
