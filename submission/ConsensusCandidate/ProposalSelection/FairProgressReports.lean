import ConsensusCandidate.ProposalSelection.ProgressReports
import ConsensusCandidate.ProposalSelection.FairBroadcasts

namespace ConsensusCandidate.ProposalSelection

open Semantics Byzantine MvaImplWithRBC

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [AsksConfig]

private abbrev J (f : ℕ) := withReliableBroadcast f
private abbrev Net (f : ℕ) := (J f).withBracha

attribute [local instance_reducible] withReliableBroadcast

private theorem unchanged_after_close (s : Node) (owner : ℕ) (i : BinaryInstance)
    (bit decided : Bool) : (s.closeRound owner i bit decided).reportedRounds = s.reportedRounds := by
  unfold Node.closeRound
  split <;> dsimp only <;> split <;> rfl

private theorem unchanged_after_ordinary {s : Node} {committee : List ℕ} {f owner : ℕ}
    {e : Node × ℚ} (h : e ∈ (s.advanceOwner committee f owner).outcomes) :
    e.1.reportedRounds = s.reportedRounds := by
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
      exact unchanged_after_close _ _ _ _ _
    · cases List.mem_singleton.1 h
      exact unchanged_after_close _ _ _ _ _
    · rcases List.mem_cons.1 h with he | he
      · cases he
        exact unchanged_after_close _ _ _ _ _
      · cases List.mem_singleton.1 he
        exact unchanged_after_close _ _ _ _ _

private theorem unchanged_after_recover {s : Node} {committee : List ℕ} {f owner : ℕ}
    {e : Node × ℚ} (h : e ∈ (s.recoverOrAdvance committee f owner).outcomes) :
    e.1.reportedRounds = s.reportedRounds := by
  unfold Node.recoverOrAdvance at h
  dsimp only at h
  split at h
  · exact unchanged_after_ordinary h
  · split at h
    · exact unchanged_after_ordinary h
    · split at h
      · cases List.mem_singleton.1 h
        exact unchanged_after_close _ _ _ _ _
      · cases List.mem_singleton.1 h
        exact unchanged_after_close _ _ _ _ _
      · rcases List.mem_cons.1 h with he | he
        · cases he
          exact unchanged_after_close _ _ _ _ _
        · cases List.mem_singleton.1 he
          exact unchanged_after_close _ _ _ _ _
      · exact unchanged_after_ordinary h

private theorem unchanged_after_advance {s : Node} {committee : List ℕ} {f : ℕ}
    {e : Node × ℚ} (h : e ∈ (s.advance committee f).outcomes) :
    e.1.reportedRounds = s.reportedRounds := by
  unfold Node.advance at h
  dsimp only at h
  split at h
  · exact unchanged_after_recover (s := { s with cursor := s.cursor + 1 }) h
  · cases List.mem_singleton.1 h
    rfl

private theorem unchanged_after_rbc (s : Node) (committee : List ℕ) (id : RbcId) (b : ByteString) :
    (s.deliver committee id b).reportedRounds = s.reportedRounds := by
  unfold Node.deliver
  split
  · rfl
  · split
    · split <;> rfl
    · split
      · split <;> rfl
      · rfl

private theorem unchanged_after_send (f n : ℕ) (s : Node × BrachaNode) :
    (((J f).brachaSend n s).1.1 : Node).reportedRounds = s.1.reportedRounds := by
  have fold (l : List (RbcId × ByteString)) (u : Node) :
      (l.foldl (fun t q => t.deliver (List.range (3 * f + 1)) q.1 q.2) u).reportedRounds =
        u.reportedRounds := by
    induction l generalizing u with
    | nil => rfl
    | cons head tail ih => exact (ih _).trans (unchanged_after_rbc _ _ _ _)
  exact fold _ _

private theorem monotone_handle (f n : ℕ) (msg : Message) (s : Node × BrachaNode) (owner sender : ℕ) :
    s.1.reportedHeight owner sender ≤
      (((J f).brachaHandleMsg n msg s).1 : Node).reportedHeight owner sender := by
  unfold MvaImplWithRBC.brachaHandleMsg
  split
  · exact Nat.le_refl _
  · exact Node.progress_kept _ _ _ _ _
  · exact Nat.le_refl _

private def reportAt (f : ℕ) (s : (Net f).State) (n owner sender : ℕ) : ℕ :=
  ((Net f).node s n).1.reportedHeight owner sender

private theorem reports_step {f : ℕ} {s t : (Net f).State} (h : (Net f).sem.step s t)
    (n owner sender : ℕ) : reportAt f s n owner sender ≤ reportAt f t n owner sender := by
  unfold reportAt
  cases h with
  | addValidVote =>
    rw [MvaImpl.node_doAddValidVote]
    split <;> (first | subst n | skip) <;> exact Nat.le_refl _
  | propose =>
    rw [MvaImpl.node_doPropose]
    split <;> (first | subst n | skip) <;> exact Nat.le_refl _
  | «return» =>
    rw [MvaImpl.node_doReturn]
    split <;> (first | subst n | skip) <;> exact Nat.le_refl _
  | ofLocal step he =>
    cases step with
    | localStep =>
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hu
      rw [MvaImpl.node_doLocalStep]
      split
      · subst n
        change _ ≤ a.1.reportedHeight owner sender
        unfold Node.reportedHeight
        rw [unchanged_after_advance ha]
      · exact Nat.le_refl _
    | @send actor _ _ _ =>
      rw [List.mem_singleton.1 he, MvaImpl.node_doSend]
      split
      · subst n
        unfold Node.reportedHeight
        rw [unchanged_after_send]
      · exact Nat.le_refl _
    | @deliver actor msg _ _ _ _ =>
      rw [List.mem_singleton.1 he, MvaImpl.node_doDeliver]
      split
      · subst n
        exact monotone_handle f actor msg _ _ _
      · exact Nat.le_refl _
    | asksAdversary =>
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 he
      exact Nat.le_refl _
    | _ =>
      rw [List.mem_singleton.1 he]
      first
      | exact Nat.le_refl _
      | simp only [MvaImpl.node_doAsksActivate, MvaImpl.node_doAsksDeal, MvaImpl.node_doAsksReconstruct,
          MvaImpl.node_doAsksCallEval, MvaImpl.node_doCrhCallEval, MvaImpl.node_doAsksDelivDeal,
          MvaImpl.node_doAsksDelivEval, MvaImpl.node_doCrhDelivEval]
        split <;> (first | subst n | skip) <;> exact Nat.le_refl _

theorem reports_reach {f : ℕ} {s t : (Net f).State} (h : (Net f).sem.Reachable s t)
    (n owner sender : ℕ) : reportAt f s n owner sender ≤ reportAt f t n owner sender := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ step ih => exact ih.trans (reports_step step n owner sender)

private theorem report_at_delivery {f : ℕ} [StandardConfig f]
    (s : (Net f).State) (n sender owner height : ℕ) (hs : sender ∈ participants)
    (ho : owner ∈ participants) :
    height ≤ reportAt f ((Net f).doDeliver n (sender, protoFrame (progressPayload owner height)) s)
      n owner sender := by
  unfold reportAt
  rw [MvaImpl.node_doDeliver, if_pos rfl]
  change height ≤ (((J f).brachaHandleMsg n (sender, protoFrame (progressPayload owner height))
      ((Net f).node s n)).1 : Node).reportedHeight owner sender
  simp only [MvaImplWithRBC.brachaHandleMsg, rbcPayload_protoFrame, protoPayload_protoFrame]
  exact Node.progress_recorded _ _
    (StandardConfig.participants_eq (f := f) ▸ hs)
    (StandardConfig.participants_eq (f := f) ▸ ho)

/-- The delivered-message log certifies the recipient's current progress report. -/
theorem reported_delivery {f : ℕ} [StandardConfig f] {s : (Net f).State}
    (hv : (Net f).sem.ValidState s) (n sender owner height : ℕ)
    (hs : sender ∈ participants) (ho : owner ∈ participants)
    (h : (n, (sender, protoFrame (progressPayload owner height))) ∈ s.delivered) :
    height ≤ reportAt f s n owner sender := by
  induction hv with
  | init => cases h
  | @step old s hvalid step ih =>
    have hold := reports_step step n owner sender
    cases step with
    | addValidVote | propose | «return» => exact (ih h).trans hold
    | ofLocal step he =>
      cases step with
      | @deliver actor msg _ _ _ _ =>
        rw [List.mem_singleton.1 he] at h hold ⊢
        rcases List.mem_cons.1 h with heq | hm
        · obtain ⟨ha, hm⟩ := Prod.mk.inj heq
          subst actor
          subst msg
          exact report_at_delivery old n sender owner height hs ho
        · exact (ih hm).trans hold
      | localStep | asksAdversary =>
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
        exact (ih h).trans hold
      | _ =>
        rw [List.mem_singleton.1 he] at h
        exact (ih h).trans hold

/-- Once enough distinct honest senders have announced a height, fair delivery
and activation make the round available to every honest node. -/
theorem fair_reported_round {f : ℕ} [StandardConfig f] {m : ℕ → List (Dist (Net f).State)}
    {bigStep smallStep : ℕ} (fair : FairNetworkTrace (Net f) m bigStep smallStep) :
    BoundedEventual m (fun s t => ∀ owner ∈ participants, ∀ height,
      (∃ senders : List ℕ, senders.Nodup ∧ f + 1 ≤ senders.length ∧
        ∀ sender ∈ senders, sender ∈ participants ∧ nodeIsByz sender = false ∧
          ∃ r, height ≤ r ∧ (sender, protoFrame (progressPayload owner r)) ∈ s.sent) →
      ∀ sender ∈ participants, ∀ phase, Activated t (sender, ballotTag owner height phase))
      (bigStep + smallStep) := by
  refine bounded_eventual_bounded_eventual fair.sgt ?_ fair.delivery (fair_requested_activation fair)
  intro s mid t hsv hr _ delivered activation owner ho height ⟨senders, nd, count, reports⟩ sender hs phase
  apply activation
  intro u hu n hn hh
  have hmid := valid_reach_valid hsv hr
  have hrange (x : ℕ) (hx : x ∈ participants) : x ∈ List.range (3 * f + 1) :=
    StandardConfig.participants_eq (f := f) ▸ hx
  apply Node.activation_ballot _ _ _ _ _ _ _ (hrange sender hs) (hrange owner ho)
  apply Node.activation_of_reports _ _ _ _ _ nd (fun x hx => hrange x (reports x hx).1) count
  intro reporter hreporter
  obtain ⟨hp, hhh, r, hheight, hsent⟩ := reports reporter hreporter
  have hd := delivered _ hsent hp hhh n hn hh
  exact hheight.trans ((reported_delivery hmid n reporter owner r hp ho hd).trans
    (reports_reach hu n owner reporter))

end ConsensusCandidate.ProposalSelection
