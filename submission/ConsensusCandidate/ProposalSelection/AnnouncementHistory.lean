import ConsensusCandidate.ProposalSelection.EmissionTrace
import ConsensusCandidate.ProposalSelection.FairProgressReports
import ConsensusCandidate.ProposalSelection.EstimateEvidence
import ConsensusCandidate.ProposalSelection.OutboxGrowth

namespace ConsensusCandidate.ProposalSelection

open Semantics Byzantine MvaImplWithRBC

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig]

private abbrev J (f : ℕ) := withReliableBroadcast f
private abbrev Net (f : ℕ) := (J f).withBracha

attribute [local instance_reducible] withReliableBroadcast

private def report (sender owner round : ℕ) : Message := (sender, protoFrame (progressPayload owner round))

private def Announced (f : ℕ) (st : (Net f).State) (sender owner round : ℕ) : Prop :=
  (owner, round) ∈ (((Net f).node st sender).1 : Node).pendingProgress ∨ report sender owner round ∈ st.sent

private def ReportHistory (f : ℕ) (st : (Net f).State) : Prop :=
  ∀ sender owner round bit,
    (ballotTag owner round .estimate, ballotPayload (some bit)) ∈ (((Net f).node st sender).1 : Node).outgoing →
    Announced f st sender owner round

private def ActFrames (old new : Node) : Prop :=
  old.outgoing = new.outgoing ∧ old.pendingProgress = new.pendingProgress

private theorem handle_frames (f n : ℕ) (msg : Message) (s : Node × BrachaNode) :
    ActFrames s.1 (((J f).brachaHandleMsg n msg s).1 : Node) := by
  unfold MvaImplWithRBC.brachaHandleMsg
  split
  · exact ⟨rfl, rfl⟩
  · exact ⟨(receiveProgress_outgoing _ _ _).symm, (Node.receive_preserves_pending _ _ _).symm⟩
  · exact ⟨rfl, rfl⟩

private theorem fold_frames (f : ℕ) (messages : List (RbcId × ByteString)) (s : Node) :
    ActFrames s (messages.foldl (fun node msg => node.deliver (List.range (3 * f + 1)) msg.1 msg.2) s) := by
  induction messages generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons msg messages ih =>
    obtain ⟨ho, hp⟩ := ih (s.deliver (List.range (3 * f + 1)) msg.1 msg.2)
    exact ⟨(deliver_outgoing _ _ _ _).symm.trans ho, (Node.deliver_preserves_pending _ _ _ _).symm.trans hp⟩

private theorem send_outgoing (f n : ℕ) (s : Node × BrachaNode) :
    (((J f).brachaSend n s).1.1 : Node).outgoing = s.1.outgoing :=
  (fold_frames f _ s.1).1.symm

private theorem send_progress {f : ℕ} (s : (Net f).State) (n owner round : ℕ)
    (hp : (owner, round) ∈ (((Net f).node s n).1 : Node).pendingProgress) :
    report n owner round ∈ ((Net f).doSend n s).sent := by
  apply List.mem_append_left
  apply List.mem_map.2
  refine ⟨protoFrame (progressPayload owner round), ?_, rfl⟩
  let st := (Net f).node s n
  let ND := st.1
  let outputs := (st.2.prepare n (ND.activations (List.range (3 * f + 1)) f) ND.broadcasts).1.collectOutputs.2
  let next := outputs.foldl (fun node msg => node.deliver (List.range (3 * f + 1)) msg.1 msg.2) ND
  change protoFrame (progressPayload owner round) ∈
    (next.pendingProgress.map (fun e => progressPayload e.1 e.2)).map protoFrame ++ _
  apply List.mem_append_left
  exact List.mem_map_of_mem (List.mem_map_of_mem ((fold_frames f outputs ND).2 ▸ hp))

private theorem emission_step {f : ℕ} {s t : (Net f).State}
    (step : (Net f).sem.step s t) (old : ReportHistory f s) : ReportHistory f t := by
  let knownSent := (MvaImplWithRBC.step_grows step).2
  have stable (frames : ∀ n, ActFrames ((Net f).node s n).1 ((Net f).node t n).1) :
      ReportHistory f t := by
    intro n owner round bit h
    have witness := old n owner round bit ((frames n).1.symm ▸ h)
    rcases witness with hp | hs
    · exact .inl ((frames n).2 ▸ hp)
    · exact .inr (knownSent hs)
  cases step with
  | addValidVote =>
    apply stable
    intro n
    rw [MvaImpl.node_doAddValidVote]
    split <;> (first | subst n | skip) <;> exact ⟨rfl, rfl⟩
  | propose =>
    apply stable
    intro n
    rw [MvaImpl.node_doPropose]
    split <;> (first | subst n | skip) <;> exact ⟨rfl, rfl⟩
  | «return» =>
    apply stable
    intro n
    rw [MvaImpl.node_doReturn]
    split <;> (first | subst n | skip) <;> exact ⟨rfl, rfl⟩
  | ofLocal hl he =>
    cases hl with
    | @deliver actor msg _ _ _ _ =>
      apply stable
      intro n
      rw [List.mem_singleton.1 he, MvaImpl.node_doDeliver]
      split
      · subst n
        exact handle_frames f actor msg _
      · exact ⟨rfl, rfl⟩
    | @localStep actor _ _ _ =>
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hu
      intro n owner round bit h
      have auth := Node.advance_tracks_emission ha
      rw [MvaImpl.node_doLocalStep] at h
      unfold Announced
      rw [MvaImpl.node_doLocalStep]
      split at h
      · subst n
        simp only [if_pos rfl, Prod.fst]
        rcases auth.estimate owner round bit h with h0 | hp
        · rcases old actor owner round bit h0 with hp | hs
          · exact .inl (auth.pending hp)
          · exact .inr (knownSent hs)
        · exact .inl hp
      · rename_i hn
        rw [if_neg hn]
        exact (old n owner round bit h).imp id (fun hs => knownSent hs)
    | @send actor _ _ _ =>
      cases List.mem_singleton.1 he
      intro n owner round bit h
      rw [MvaImpl.node_doSend] at h
      split at h
      · subst n
        change (ballotTag owner round .estimate, ballotPayload (some bit)) ∈
          (((J f).brachaSend actor ((Net f).node s actor)).1.1 : Node).outgoing at h
        rw [send_outgoing] at h
        rcases old actor owner round bit h with hp | hs
        · exact .inr (send_progress s actor owner round hp)
        · exact .inr (knownSent hs)
      · rename_i hn
        unfold Announced
        rw [MvaImpl.node_doSend, if_neg hn]
        exact (old n owner round bit h).imp id (fun hs => knownSent hs)
    | asksAdversary =>
      apply stable
      intro n
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 he
      exact ⟨rfl, rfl⟩
    | _ =>
      apply stable
      intro n
      rw [List.mem_singleton.1 he]
      first
      | exact ⟨rfl, rfl⟩
      | simp only [MvaImpl.node_doAsksActivate, MvaImpl.node_doAsksDeal, MvaImpl.node_doAsksReconstruct,
          MvaImpl.node_doAsksCallEval, MvaImpl.node_doCrhCallEval, MvaImpl.node_doAsksDelivDeal,
          MvaImpl.node_doAsksDelivEval, MvaImpl.node_doCrhDelivEval]
        split <;> (first | subst n | skip) <;> exact ⟨rfl, rfl⟩

private theorem reachable_reports {f : ℕ} {s : (Net f).State} (h : (Net f).sem.ValidState s) :
    ReportHistory f s := by
  induction h with
  | init =>
    intro n owner round bit h
    cases h
  | step _ step ih => exact emission_step step ih

/-- Every honest estimate that already exists can be advertised within one
fair send interval, even if its author has advanced beyond that round. -/
theorem fair_announce_authored {f : ℕ} {m : ℕ → List (Dist (Net f).State)}
    {bigStep smallStep : ℕ} (fair : FairNetworkTrace (Net f) m bigStep smallStep) :
    BoundedEventual m (fun s t => ∀ n ∈ participants, nodeIsByz n = false → ∀ owner round bit,
      (ballotTag owner round .estimate, ballotPayload (some bit)) ∈ (((Net f).node s n).1 : Node).outgoing →
      report n owner round ∈ t.sent) smallStep := by
  refine bounded_eventual_imp fair.sgt ?_ (eventually_send fair)
  intro s t hsv _ sends n hn hh owner round bit ha
  obtain ⟨u, hu, hafter⟩ := sends n hn hh
  have hua := network_outbox_grows hsv hu n ha
  rcases reachable_reports (valid_reach_valid hsv hu) n owner round bit hua with hp | hsent
  · exact (reach_grows hafter).2 (send_progress u n owner round hp)
  · have hu' : (Net f).sem.Reachable u ((Net f).doSend n u) :=
      .single (.ofLocal (.send hn hh) List.mem_cons_self)
    exact (reach_grows (hu'.trans hafter)).2 hsent

end ConsensusCandidate.ProposalSelection
