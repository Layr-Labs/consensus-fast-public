import ConsensusCandidate.ProposalSelection.StickySelection

namespace ConsensusCandidate.ProposalSelection

variable [ConsensusInputConfig] [ConsensusValSerial]

/-- The application fields are updated only by the corresponding application
events, and are unchanged by local protocol steps. -/
structure ApplicationState where
  ownProposal : Option ConsensusVal
  validVotes : List ConsensusVal
  returned : Bool

def Node.application (s : Node) : ApplicationState :=
  ⟨s.ownProposal, s.validVotes, s.hasReturned⟩

private theorem application_close (s : Node) (owner : ℕ) (i : BinaryInstance) (bit decided : Bool) :
    (s.closeRound owner i bit decided).application = s.application := by
  unfold Node.closeRound
  split <;> dsimp only <;> split <;> rfl

private theorem application_advanceOwner {s : Node} {committee : List ℕ} {f owner : ℕ}
    {e : Node × ℚ} (h : e ∈ (s.advanceOwner committee f owner).outcomes) :
    e.1.application = s.application := by
  unfold Node.advanceOwner at h
  split at h
  · split at h <;> cases List.mem_singleton.1 h <;> rfl
  · dsimp only at h
    split at h
    · cases List.mem_singleton.1 h
      rfl
    · cases List.mem_singleton.1 h
      rfl
    · cases List.mem_singleton.1 h
      exact application_close _ _ _ _ _
    · cases List.mem_singleton.1 h
      exact application_close _ _ _ _ _
    · rcases List.mem_cons.1 h with he | he
      · cases he
        exact application_close _ _ _ _ _
      · cases List.mem_singleton.1 he
        exact application_close _ _ _ _ _

private theorem application_recovery {s : Node} {committee : List ℕ} {f owner : ℕ}
    {e : Node × ℚ} (h : e ∈ (s.recoverOrAdvance committee f owner).outcomes) :
    e.1.application = s.application := by
  unfold Node.recoverOrAdvance at h
  dsimp only at h
  split at h
  · exact application_advanceOwner h
  · split at h
    · exact application_advanceOwner h
    · split at h
      · cases List.mem_singleton.1 h
        exact application_close _ _ _ _ _
      · cases List.mem_singleton.1 h
        exact application_close _ _ _ _ _
      · rcases List.mem_cons.1 h with he | he
        · cases he
          exact application_close _ _ _ _ _
        · cases List.mem_singleton.1 he
          exact application_close _ _ _ _ _
      · exact application_advanceOwner h

theorem application_advance {s : Node} {committee : List ℕ} {f : ℕ} {e : Node × ℚ}
    (h : e ∈ (s.advance committee f).outcomes) : e.1.application = s.application := by
  unfold Node.advance at h
  dsimp only at h
  split at h
  · exact application_recovery (s := { s with cursor := s.cursor + 1 }) h
  · cases List.mem_singleton.1 h
    rfl

theorem application_receiveProgress (committee : List ℕ) (msg : Message) (s : Node) :
    (s.receiveProgress committee msg).application = s.application := by
  unfold Node.receiveProgress
  split
  · rfl
  · split <;> rfl

theorem application_deliver (committee : List ℕ) (id : RbcId) (payload : ByteString) (s : Node) :
    (s.deliver committee id payload).application = s.application := by
  unfold Node.deliver
  split
  · rfl
  · split
    · split <;> rfl
    · split
      · split <;> rfl
      · rfl

section Local

variable [ConsensusParticipant] [ConsensusParticipantIsByz] [AsksConfig]

attribute [local instance_reducible] withReliableBroadcast

private theorem base_step_preserves {f : ℕ} {st : (withReliableBroadcast f).base.State}
    {d : Dist (withReliableBroadcast f).base.State} {e : (withReliableBroadcast f).base.State × ℚ}
    (h : (withReliableBroadcast f).base.LocalProbStep st d) (he : e ∈ d) (n : ℕ) :
    let old : Node := (withReliableBroadcast f).base.node st n
    let new : Node := (withReliableBroadcast f).base.node e.1 n
    new.application = old.application ∧ ChoicesGrow old new := by
  dsimp only
  cases h with
  | @deliver nid msg _ _ _ _ =>
    rw [List.mem_singleton.1 he, MvaImpl.node_doDeliver]
    split
    · subst n
      exact ⟨application_receiveProgress _ _ _, ChoicesGrow.receiveProgress _ _ _⟩
    · exact ⟨rfl, .refl _⟩
  | localStep =>
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
    rw [MvaImpl.node_doLocalStep]
    split
    · subst n
      exact ⟨application_advance hu, ChoicesGrow.advance _ _ _ hu⟩
    · exact ⟨rfl, .refl _⟩
  | asksAdversary =>
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 he
    exact ⟨rfl, .refl _⟩
  | _ =>
    rw [List.mem_singleton.1 he]
    first
    | exact ⟨rfl, .refl _⟩
    | simp only [MvaImpl.node_doSend, MvaImpl.node_doAsksActivate, MvaImpl.node_doAsksDeal,
        MvaImpl.node_doAsksReconstruct, MvaImpl.node_doAsksCallEval, MvaImpl.node_doCrhCallEval,
        MvaImpl.node_doAsksDelivDeal, MvaImpl.node_doAsksDelivEval, MvaImpl.node_doCrhDelivEval]
      split <;> (first | subst n | skip) <;> first
      | exact ⟨rfl, .refl _⟩
      | exact ⟨rfl, ⟨fun _ _ h => h, fun _ _ h => h⟩⟩

theorem local_preserves_app {f : ℕ} {st : (withReliableBroadcast f).State}
    {d : Dist (withReliableBroadcast f).State} {e : (withReliableBroadcast f).State × ℚ}
    (h : (withReliableBroadcast f).LocalProbStep st d) (he : e ∈ d) (n : ℕ) :
    let old : Node := (withReliableBroadcast f).node st n
    let new : Node := (withReliableBroadcast f).node e.1 n
    new.application = old.application ∧ ChoicesGrow old new := by
  dsimp only
  cases h with
  | base hb =>
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
    exact base_step_preserves hb hu n
  | rbcActivate _ _ =>
    rw [List.mem_singleton.1 he, MvaImplWithRBC.node_doRbcActivate]
    split <;> (first | subst n | skip) <;> exact ⟨rfl, .refl _⟩
  | rbcBroadcast _ _ =>
    rw [List.mem_singleton.1 he, MvaImplWithRBC.node_doRbcBroadcast]
    split <;> (first | subst n | skip) <;> exact ⟨rfl, .refl _⟩
  | rbcDeliver _ _ _ _ =>
    rw [List.mem_singleton.1 he, MvaImplWithRBC.node_doRbcDeliver]
    split
    · subst n
      exact ⟨application_deliver _ _ _ _, ChoicesGrow.deliver _ _ _ _⟩
    · exact ⟨rfl, .refl _⟩
  | rbcAdversary _ =>
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 he
    exact ⟨rfl, .refl _⟩

theorem step_preserves_choices {f : ℕ} {s t : (withReliableBroadcast f).State}
    (h : (withReliableBroadcast f).sem.step s t) (n : ℕ) :
    ChoicesGrow ((withReliableBroadcast f).node s n) ((withReliableBroadcast f).node t n) ∧
      ((withReliableBroadcast f).node s n).validVotes ⊆
        ((withReliableBroadcast f).node t n).validVotes := by
  cases h with
  | addValidVote =>
    rw [MvaImplWithRBC.doAddValidVote]
    change ChoicesGrow ((withReliableBroadcast f).node s n)
      ((withReliableBroadcast f).base.node ((withReliableBroadcast f).base.doAddValidVote _ _ s.1) n) ∧
      ((withReliableBroadcast f).node s n).validVotes ⊆
        ((withReliableBroadcast f).base.node ((withReliableBroadcast f).base.doAddValidVote _ _ s.1) n).validVotes
    rw [MvaImpl.node_doAddValidVote]
    split
    · subst n
      exact ⟨⟨fun _ _ h => h, fun _ _ h => h⟩, List.subset_cons_self _ _⟩
    · exact ⟨.refl _, List.Subset.refl _⟩
  | propose =>
    rw [MvaImplWithRBC.doPropose]
    change ChoicesGrow ((withReliableBroadcast f).node s n)
      ((withReliableBroadcast f).base.node ((withReliableBroadcast f).base.doPropose _ _ s.1) n) ∧
      ((withReliableBroadcast f).node s n).validVotes ⊆
        ((withReliableBroadcast f).base.node ((withReliableBroadcast f).base.doPropose _ _ s.1) n).validVotes
    rw [MvaImpl.node_doPropose]
    split <;> (first | subst n | skip)
    all_goals exact ⟨⟨fun _ _ h => h, fun _ _ h => h⟩, List.Subset.refl _⟩
  | «return» =>
    rw [MvaImplWithRBC.doReturn]
    change ChoicesGrow ((withReliableBroadcast f).node s n)
      ((withReliableBroadcast f).base.node ((withReliableBroadcast f).base.doReturn _ s.1) n) ∧
      ((withReliableBroadcast f).node s n).validVotes ⊆
        ((withReliableBroadcast f).base.node ((withReliableBroadcast f).base.doReturn _ s.1) n).validVotes
    rw [MvaImpl.node_doReturn]
    split <;> (first | subst n | skip)
    all_goals exact ⟨⟨fun _ _ h => h, fun _ _ h => h⟩, List.Subset.refl _⟩
  | ofLocal h he =>
    obtain ⟨hp, hc⟩ := local_preserves_app h he n
    refine ⟨hc, ?_⟩
    have eq := congrArg ApplicationState.validVotes hp
    intro v hv
    dsimp only [Node.application] at eq
    rwa [eq]

theorem reach_preserves_choices {f : ℕ} {s t : (withReliableBroadcast f).State}
    (h : (withReliableBroadcast f).sem.Reachable s t) (n : ℕ) :
    ChoicesGrow ((withReliableBroadcast f).node s n) ((withReliableBroadcast f).node t n) ∧
      ((withReliableBroadcast f).node s n).validVotes ⊆
        ((withReliableBroadcast f).node t n).validVotes := by
  induction h with
  | refl => exact ⟨.refl _, List.Subset.refl _⟩
  | tail _ step ih =>
    obtain ⟨choices, votes⟩ := step_preserves_choices step n
    exact ⟨⟨fun _ _ h => choices.proposal _ _ (ih.1.proposal _ _ h),
      fun _ _ h => choices.record _ _ (ih.1.record _ _ h)⟩, List.Subset.trans ih.2 votes⟩

end Local

end ConsensusCandidate.ProposalSelection
