import ConsensusCandidate.ProposalSelection.HonestBroadcasts
import ConsensusCandidate.ProposalSelection.FairBroadcasts

namespace ConsensusCandidate.ProposalSelection

open Semantics Byzantine MvaImplWithRBC

variable [ConsensusInputConfig] [ConsensusValSerial]

private theorem close_grows (s : Node) (owner : ℕ) (i : BinaryInstance) (bit decided : Bool) :
    s.outgoing ⊆ (s.closeRound owner i bit decided).outgoing := by
  unfold Node.closeRound
  split <;> dsimp only <;> split
  all_goals first | exact List.Subset.refl _ | exact List.subset_cons_self _ _

private theorem ordinary_grows {s : Node} {committee : List ℕ} {f owner : ℕ} {e : Node × ℚ}
    (he : e ∈ (s.advanceOwner committee f owner).outcomes) : s.outgoing ⊆ e.1.outgoing := by
  unfold Node.advanceOwner at he
  split at he
  · split at he
    · cases List.mem_singleton.1 he
      exact List.subset_cons_self _ _
    · cases List.mem_singleton.1 he
      exact List.Subset.refl _
  · dsimp only at he
    split at he
    · cases List.mem_singleton.1 he
      exact List.Subset.refl _
    · cases List.mem_singleton.1 he
      exact List.subset_cons_self _ _
    · cases List.mem_singleton.1 he
      exact close_grows _ _ _ _ _
    · cases List.mem_singleton.1 he
      exact close_grows _ _ _ _ _
    · rcases List.mem_cons.1 he with he | he
      · cases he
        exact close_grows _ _ _ _ _
      · cases List.mem_singleton.1 he
        exact close_grows _ _ _ _ _

private theorem recovery_grows {s : Node} {committee : List ℕ} {f owner : ℕ} {e : Node × ℚ}
    (he : e ∈ (s.recoverOrAdvance committee f owner).outcomes) : s.outgoing ⊆ e.1.outgoing := by
  unfold Node.recoverOrAdvance at he
  dsimp only at he
  split at he
  · exact ordinary_grows he
  · split at he
    · exact ordinary_grows he
    · split at he
      · cases List.mem_singleton.1 he
        exact close_grows _ _ _ _ _
      · cases List.mem_singleton.1 he
        exact close_grows _ _ _ _ _
      · rcases List.mem_cons.1 he with he | he
        · cases he
          exact close_grows _ _ _ _ _
        · cases List.mem_singleton.1 he
          exact close_grows _ _ _ _ _
      · exact ordinary_grows he

theorem Node.advance_grows_outbox {s : Node} {committee : List ℕ} {f : ℕ} {e : Node × ℚ}
    (he : e ∈ (s.advance committee f).outcomes) : s.outgoing ⊆ e.1.outgoing := by
  unfold Node.advance at he
  dsimp only at he
  split at he
  · exact recovery_grows (s := { s with cursor := s.cursor + 1 }) he
  · cases List.mem_singleton.1 he
    exact List.Subset.refl _

variable [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig]

private abbrev J (f : ℕ) := withReliableBroadcast f
private abbrev Net (f : ℕ) := (J f).withBracha

attribute [local instance_reducible] withReliableBroadcast

private theorem base_outbox {f : ℕ} {s : (J f).base.State} {D : Dist (J f).base.State}
    {e : (J f).base.State × ℚ} (h : (J f).base.LocalProbStep s D) (he : e ∈ D) (n : ℕ) :
    ((J f).base.node s n).outgoing ⊆ ((J f).base.node e.1 n).outgoing := by
  cases h with
  | @deliver actor msg _ _ _ _ =>
    rw [List.mem_singleton.1 he, MvaImpl.node_doDeliver]
    split
    · subst n
      change _ ⊆ (((J f).base.node s actor).receiveProgress _ msg).outgoing
      rw [receiveProgress_outgoing]
    · exact List.Subset.refl _
  | localStep =>
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
    rw [MvaImpl.node_doLocalStep]
    split
    · subst n
      exact Node.advance_grows_outbox hu
    · exact List.Subset.refl _
  | asksAdversary =>
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 he
    exact List.Subset.refl _
  | _ =>
    rw [List.mem_singleton.1 he]
    first
    | exact List.Subset.refl _
    | simp only [MvaImpl.node_doSend, MvaImpl.node_doAsksActivate, MvaImpl.node_doAsksDeal,
        MvaImpl.node_doAsksReconstruct, MvaImpl.node_doAsksCallEval, MvaImpl.node_doCrhCallEval,
        MvaImpl.node_doAsksDelivDeal, MvaImpl.node_doAsksDelivEval, MvaImpl.node_doCrhDelivEval]
      split <;> (first | subst n | skip) <;> exact List.Subset.refl _

theorem outbox_step {f : ℕ} {s t : (J f).State} (h : (J f).sem.step s t) (n : ℕ) :
    ((J f).node s n).outgoing ⊆ ((J f).node t n).outgoing := by
  cases h with
  | addValidVote =>
    rw [MvaImplWithRBC.doAddValidVote]
    change _ ⊆ ((J f).base.node ((J f).base.doAddValidVote _ _ s.1) n).outgoing
    rw [MvaImpl.node_doAddValidVote]
    split <;> (first | subst n | skip) <;> exact List.Subset.refl _
  | propose =>
    rw [MvaImplWithRBC.doPropose]
    change _ ⊆ ((J f).base.node ((J f).base.doPropose _ _ s.1) n).outgoing
    rw [MvaImpl.node_doPropose]
    split <;> (first | subst n | skip) <;> exact List.Subset.refl _
  | «return» =>
    rw [MvaImplWithRBC.doReturn]
    change _ ⊆ ((J f).base.node ((J f).base.doReturn _ s.1) n).outgoing
    rw [MvaImpl.node_doReturn]
    split <;> (first | subst n | skip) <;> exact List.Subset.refl _
  | ofLocal hl he =>
    cases hl with
    | base hb =>
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
      exact base_outbox hb hu n
    | @rbcDeliver actor id payload _ _ _ _ _ =>
      rw [List.mem_singleton.1 he, MvaImplWithRBC.node_doRbcDeliver]
      split
      · subst n
        change _ ⊆ (((J f).node s actor).deliver _ id payload).outgoing
        rw [deliver_outgoing]
      · exact List.Subset.refl _
    | rbcActivate _ _ =>
      rw [List.mem_singleton.1 he, MvaImplWithRBC.node_doRbcActivate]
      split <;> (first | subst n | skip) <;> exact List.Subset.refl _
    | rbcBroadcast _ _ =>
      rw [List.mem_singleton.1 he, MvaImplWithRBC.node_doRbcBroadcast]
      split <;> (first | subst n | skip) <;> exact List.Subset.refl _
    | rbcAdversary _ =>
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
      exact List.Subset.refl _

theorem outbox_reach {f : ℕ} {s t : (J f).State} (h : (J f).sem.Reachable s t) (n : ℕ) :
    ((J f).node s n).outgoing ⊆ ((J f).node t n).outgoing := by
  induction h with
  | refl => exact List.Subset.refl _
  | tail _ step ih => exact List.Subset.trans ih (outbox_step step n)

theorem network_outbox_grows {f : ℕ} {s t : (Net f).State}
    (hs : (Net f).sem.ValidState s) (hr : (Net f).sem.Reachable s t) (n : ℕ) :
    (((Net f).node s n).1 : Node).outgoing ⊆ (((Net f).node t n).1 : Node).outgoing := by
  obtain ⟨u, _, hu⟩ := sim_reach (J := J f) sim_init (valid_init_reachable.1 hs)
  obtain ⟨v, hv, hsim⟩ := sim_reach hu hr
  rw [hu.node, hsim.node]
  exact outbox_reach hv n

/-- Any honest ballot already on the wire remains in its author's outbox. -/
theorem reachable_honest_wire_authored {f : ℕ} {s : (J f).State}
    (hv : (J f).sem.ValidState s) (sender : ℕ) (tag payload : ByteString) (hh : nodeIsByz sender = false)
    (notProposal : tag ≠ [0])
    (hw : s.2.valueOf (sender, tag) = some payload) :
    (tag, payload) ∈ ((J f).node s sender).outgoing := by
  induction hv with
  | init =>
    simp [MvaImplWithRBC.sem, MvaImplWithRBC.init, RbcState.init, RbcState.valueOf] at hw
  | @step prior next hprior h ih =>
    have keep := outbox_step h sender
    cases h with
    | addValidVote | propose | «return» => exact keep (ih hw)
    | ofLocal hl he =>
      cases hl with
      | base hb =>
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
        exact keep (ih hw)
      | rbcActivate _ _ =>
        rw [List.mem_singleton.1 he] at hw
        exact keep (ih (by simpa [MvaImplWithRBC.doRbcActivate, RbcState.valueOf,
          RbcState.inputs_activateAll] using hw))
      | @rbcBroadcast actor _ hp hh' =>
        rw [List.mem_singleton.1 he] at hw
        change (prior.2.broadcastAll actor ((J f).node prior actor).broadcasts).valueOf
          (sender, tag) = some payload at hw
        rcases broadcastAll_value_origin hw with hold | ⟨heq, hnew⟩
        · exact keep (ih hold)
        · change sender = actor at heq
          subst sender
          exact keep (outgoing_of_wire_broadcast notProposal hnew)
      | rbcDeliver _ _ _ _ =>
        rw [List.mem_singleton.1 he] at hw
        exact keep (ih hw)
      | rbcAdversary hb =>
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
        cases hb with
        | @broadcastByz actor byzTag byzPayload _ hp hh' _ =>
          cases List.mem_singleton.1 hu
          change (prior.2.broadcast (actor, byzTag) byzPayload).valueOf
            (sender, tag) = some payload at hw
          rw [RbcState.valueOf_broadcast] at hw
          split at hw
          · rename_i heq
            have hsame : sender = actor := congrArg Prod.fst heq
            subst sender
            rw [hh] at hh'
            cases hh'
          · exact keep (ih hw)


theorem reachable_honest_ballot_authored {f : ℕ} {s : (J f).State}
    (hv : (J f).sem.ValidState s) (sender owner round : ℕ) (phase : Phase) (vote : Option Bool)
    (hh : nodeIsByz sender = false)
    (hw : s.2.valueOf (sender, ballotTag owner round phase) = some (ballotPayload vote)) :
    (ballotTag owner round phase, ballotPayload vote) ∈ ((J f).node s sender).outgoing :=
  reachable_honest_wire_authored hv sender _ _ hh (ballotTag_ne_proposal _ _ _) hw

theorem reachable_honest_estimate_authored {f : ℕ} {s : (J f).State}
    (hv : (J f).sem.ValidState s) (sender owner round : ℕ) (bit : Bool) (hh : nodeIsByz sender = false)
    (hw : s.2.valueOf (sender, ballotTag owner round .estimate) = some (ballotPayload (some bit))) :
    (ballotTag owner round .estimate, ballotPayload (some bit)) ∈ ((J f).node s sender).outgoing :=
  reachable_honest_ballot_authored hv sender owner round .estimate (some bit) hh hw

end ConsensusCandidate.ProposalSelection
