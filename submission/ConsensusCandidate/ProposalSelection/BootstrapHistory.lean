import ConsensusCandidate.ProposalSelection.Bootstrap

namespace ConsensusCandidate.ProposalSelection

open Semantics Byzantine

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusNodeAssump] [AsksConfig]

attribute [local instance_reducible] withReliableBroadcast

private abbrev J (f : ℕ) := withReliableBroadcast f

private def initialEntry (owner : ℕ) (bit : Bool) : ByteString × ByteString :=
  (ballotTag owner 0 .estimate, ballotPayload (some bit))

private def OutgoingJustified (s : Node) : Prop :=
  ∀ owner bit, initialEntry owner bit ∈ s.outgoing → InitialEvidence s owner bit

private theorem base_outgoing {f : ℕ} {s : (J f).base.State} {D : Dist (J f).base.State}
    {e : (J f).base.State × ℚ} (h : (J f).base.LocalProbStep s D) (he : e ∈ D)
    (old : ∀ n, OutgoingJustified ((J f).base.node s n)) (n : ℕ) :
    OutgoingJustified ((J f).base.node e.1 n) := by
  cases h with
  | @deliver actor msg _ _ _ _ =>
    rw [List.mem_singleton.1 he, MvaImpl.node_doDeliver]
    split
    · intro owner bit hm
      change initialEntry owner bit ∈ (((J f).base.node s actor).receiveProgress _ msg).outgoing at hm
      rw [receiveProgress_outgoing] at hm
      exact (old actor owner bit hm).grow (ChoicesGrow.receiveProgress _ _ _) (fun v hv => by
        have h := congrArg ApplicationState.validVotes (application_receiveProgress
          (List.range (3 * f + 1)) msg ((J f).base.node s actor))
        change (((J f).base.node s actor).receiveProgress _ msg).validVotes = _ at h
        change v ∈ (((J f).base.node s actor).receiveProgress _ msg).validVotes
        rwa [h])
    · exact old n
  | @localStep actor _ _ _ =>
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
    rw [MvaImpl.node_doLocalStep]
    split
    · subst n
      intro owner bit hm
      have stable := congrArg ApplicationState.validVotes (application_advance hu)
      have grow := ChoicesGrow.advance _ _ _ hu
      have hmono : ∀ v, v ∈ ((J f).base.node s actor).validVotes → v ∈ u.1.validVotes := by
        intro v hv
        change u.1.validVotes = _ at stable
        rwa [stable]
      rcases Node.advance_initial_origin hu hm with hm | ha
      · exact (old _ owner bit hm).grow grow hmono
      · exact ha.grow grow hmono
    · exact old n
  | asksAdversary =>
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 he
    exact old n
  | _ =>
    rw [List.mem_singleton.1 he]
    first
    | exact old n
    | simp only [MvaImpl.node_doSend, MvaImpl.node_doAsksActivate, MvaImpl.node_doAsksDeal,
        MvaImpl.node_doAsksReconstruct, MvaImpl.node_doAsksCallEval, MvaImpl.node_doCrhCallEval,
        MvaImpl.node_doAsksDelivDeal, MvaImpl.node_doAsksDelivEval, MvaImpl.node_doCrhDelivEval]
      split <;> exact old _

private theorem reachable_outgoing_initial (f : ℕ) {s : (J f).State}
    (hs : (J f).sem.ValidState s) (n : ℕ) : OutgoingJustified ((J f).node s n) := by
  induction hs generalizing n with
  | init =>
    intro owner bit h
    cases h
  | @step st next _ h ih =>
    cases h with
    | addValidVote =>
      rw [MvaImplWithRBC.doAddValidVote]
      change OutgoingJustified ((J f).base.node ((J f).base.doAddValidVote _ _ st.1) n)
      rw [MvaImpl.node_doAddValidVote]
      split
      · intro owner bit hm
        exact (ih _ owner bit hm).grow ⟨fun _ _ h => h, fun _ _ h => h⟩
          (fun _ h => List.mem_cons_of_mem _ h)
      · exact ih n
    | propose =>
      rw [MvaImplWithRBC.doPropose]
      change OutgoingJustified ((J f).base.node ((J f).base.doPropose _ _ st.1) n)
      rw [MvaImpl.node_doPropose]
      split <;> exact ih _
    | «return» =>
      rw [MvaImplWithRBC.doReturn]
      change OutgoingJustified ((J f).base.node ((J f).base.doReturn _ st.1) n)
      rw [MvaImpl.node_doReturn]
      split <;> exact ih _
    | ofLocal hl he =>
      cases hl with
      | base hb =>
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
        exact base_outgoing hb hu ih n
      | rbcActivate _ _ =>
        rw [List.mem_singleton.1 he, MvaImplWithRBC.node_doRbcActivate]
        split <;> exact ih _
      | rbcBroadcast _ _ =>
        rw [List.mem_singleton.1 he, MvaImplWithRBC.node_doRbcBroadcast]
        split <;> exact ih _
      | @rbcDeliver actor id payload _ _ _ _ _ =>
        rw [List.mem_singleton.1 he, MvaImplWithRBC.node_doRbcDeliver]
        split
        · intro owner bit hm
          change initialEntry owner bit ∈ (((J f).node st actor).deliver _ id payload).outgoing at hm
          rw [deliver_outgoing] at hm
          refine (ih actor owner bit hm).grow (ChoicesGrow.deliver _ _ _ _) ?_
          intro v hv
          have hg := congrArg ApplicationState.validVotes
            (application_deliver (List.range (3 * f + 1)) id payload ((J f).node st actor))
          change (((J f).node st actor).deliver _ id payload).validVotes = _ at hg
          change v ∈ (((J f).node st actor).deliver _ id payload).validVotes
          rwa [hg]
        · exact ih n
      | rbcAdversary _ =>
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 he
        exact ih n

/-- Initial broadcasts from honest nodes retain their input justification. -/
theorem reachable_broadcast_initial (f : ℕ) {s : (J f).State}
    (hs : (J f).sem.ValidState s) :
    ∀ sender owner bit, nodeIsByz sender = false →
      s.2.valueOf (sender, ballotTag owner 0 .estimate) = some (ballotPayload (some bit)) →
      InitialEvidence ((J f).node s sender) owner bit := by
  induction hs with
  | init =>
    intro sender owner bit hh hw
    simp [MvaImplWithRBC.sem, MvaImplWithRBC.init, RbcState.init, RbcState.valueOf] at hw
  | @step st next hv h ih =>
    intro sender owner bit hh hw
    cases h with
    | addValidVote =>
      rw [MvaImplWithRBC.doAddValidVote]
      change InitialEvidence ((J f).base.node ((J f).base.doAddValidVote _ _ st.1) sender) owner bit
      rw [MvaImpl.node_doAddValidVote]
      split
      · subst sender
        exact (ih _ owner bit hh hw).grow ⟨fun _ _ h => h, fun _ _ h => h⟩
          (fun _ h => List.mem_cons_of_mem _ h)
      · exact ih sender owner bit hh hw
    | propose =>
      rw [MvaImplWithRBC.doPropose]
      change InitialEvidence ((J f).base.node ((J f).base.doPropose _ _ st.1) sender) owner bit
      rw [MvaImpl.node_doPropose]
      split
      · subst sender
        exact ih _ owner bit hh hw
      · exact ih sender owner bit hh hw
    | «return» =>
      rw [MvaImplWithRBC.doReturn]
      change InitialEvidence ((J f).base.node ((J f).base.doReturn _ st.1) sender) owner bit
      rw [MvaImpl.node_doReturn]
      split
      · subst sender
        exact ih _ owner bit hh hw
      · exact ih sender owner bit hh hw
    | @ofLocal _ _ e hl he =>
      have hfields := local_preserves_app hl he sender
      have growth : InitialEvidence ((J f).node st sender) owner bit →
          InitialEvidence ((J f).node e.1 sender) owner bit := by
        intro h
        apply h.grow hfields.2
        intro v hv
        have hvote := congrArg ApplicationState.validVotes hfields.1
        change ((J f).node _ sender).validVotes = ((J f).node st sender).validVotes at hvote
        rwa [hvote]
      cases hl with
      | base hb =>
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
        exact growth (ih sender owner bit hh hw)
      | @rbcActivate actor _ hp hh' =>
        rw [List.mem_singleton.1 he] at hw
        have old : st.2.valueOf (sender, ballotTag owner 0 .estimate) = some (ballotPayload (some bit)) := by
          simpa [MvaImplWithRBC.doRbcActivate, RbcState.valueOf, RbcState.inputs_activateAll] using hw
        exact growth (ih sender owner bit hh old)
      | @rbcBroadcast actor _ hp hh' =>
        rw [List.mem_singleton.1 he] at hw
        change (st.2.broadcastAll actor ((J f).node st actor).broadcasts).valueOf
          (sender, ballotTag owner 0 .estimate) = some (ballotPayload (some bit)) at hw
        rcases broadcastAll_value_origin hw with hold | ⟨heq, hnew⟩
        · exact growth (ih sender owner bit hh hold)
        · change sender = actor at heq
          subst sender
          exact growth (reachable_outgoing_initial f hv actor owner bit (outgoing_of_estimate_broadcast hnew))
      | rbcDeliver _ _ _ _ =>
        rw [List.mem_singleton.1 he] at hw
        exact growth (ih sender owner bit hh hw)
      | rbcAdversary hb =>
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
        cases hb with
        | @broadcastByz actor tag payload _ hp hh' _ =>
          cases List.mem_singleton.1 hu
          change (st.2.broadcast (actor, tag) payload).valueOf
            (sender, ballotTag owner 0 .estimate) = some (ballotPayload (some bit)) at hw
          rw [RbcState.valueOf_broadcast] at hw
          split at hw
          · rename_i heq
            have equality : sender = actor := congrArg Prod.fst heq
            subst sender
            rw [hh] at hh'
            cases hh'
          · exact ih sender owner bit hh hw

end ConsensusCandidate.ProposalSelection
