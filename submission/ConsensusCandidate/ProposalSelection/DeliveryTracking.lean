import ConsensusCandidate.ProposalSelection.Inbox

namespace ConsensusCandidate.ProposalSelection

open Semantics

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusParticipantIsByz]
  [AsksConfig]

attribute [local instance_reducible] withReliableBroadcast

private abbrev J (f : ℕ) := withReliableBroadcast f

theorem rbc_projection_step {f : ℕ} {st st' : (J f).State} (h : (J f).sem.step st st') :
    rbcSem.Reachable st.2 st'.2 := by
  cases h with
  | addValidVote | propose | «return» => exact .refl
  | ofLocal hl he =>
    cases hl with
    | base hb =>
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 he
      exact .refl
    | rbcActivate hp hh =>
      rw [List.mem_singleton.1 he]
      exact RbcState.activateAll_reachable hp hh _ _
    | rbcBroadcast hp hh =>
      rw [List.mem_singleton.1 he]
      exact RbcState.broadcastAll_reachable hp hh _ _
    | rbcDeliver hp hh ha hw =>
      rw [List.mem_singleton.1 he]
      exact .single (.deliver hp hh ha (by simp [hw]))
    | rbcAdversary hb =>
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
      exact rbcProbLSem.transition_reachable _ _ hb _ hu

theorem rbc_projection_reach {f : ℕ} {st st' : (J f).State}
    (h : (J f).sem.Reachable st st') : rbcSem.Reachable st.2 st'.2 := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.trans (rbc_projection_step step)

theorem reachable_rbc_valid {f : ℕ} {st : (J f).State} (hv : (J f).sem.ValidState st) :
    rbcSem.ValidState st.2 :=
  valid_reach_valid .init (rbc_projection_reach (valid_init_reachable.1 hv))

private theorem deliver_grows (s : Node) (committee : List ℕ) (id : RbcId) (payload : ByteString)
    (owner round : ℕ) : BallotsGrow (s.roundInbox owner round)
      ((s.deliver committee id payload).roundInbox owner round) := by
  unfold Node.deliver
  split
  · exact .refl _
  · split
    · split <;> exact .refl _
    · split
      · split
        · exact s.record_grows _ _ _ _ _ _ _
        · exact .refl _
      · exact .refl _

private theorem receiveProgress_inbox (s : Node) (committee : List ℕ) (msg : Message) :
    (s.receiveProgress committee msg).inbox = s.inbox := by
  unfold Node.receiveProgress
  split
  · rfl
  · split <;> rfl

private theorem base_inbox {f : ℕ} {st : (J f).base.State}
    {D : Dist (J f).base.State} {e : (J f).base.State × ℚ}
    (h : (J f).base.LocalProbStep st D) (he : e ∈ D) (n : ℕ) :
    ((J f).base.node e.1 n).inbox = ((J f).base.node st n).inbox := by
  cases h with
  | @deliver actor msg _ _ _ _ =>
    rw [List.mem_singleton.1 he, MvaImpl.node_doDeliver]
    split
    · subst n
      exact receiveProgress_inbox _ _ _
    · rfl
  | localStep =>
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
    rw [MvaImpl.node_doLocalStep]
    split
    · subst n
      exact (advance_preserves_observations hu).2
    · rfl
  | asksAdversary =>
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 he
    rfl
  | _ =>
    rw [List.mem_singleton.1 he]
    first
    | rfl
    | simp only [MvaImpl.node_doSend, MvaImpl.node_doAsksActivate, MvaImpl.node_doAsksDeal,
        MvaImpl.node_doAsksReconstruct, MvaImpl.node_doAsksCallEval, MvaImpl.node_doCrhCallEval,
        MvaImpl.node_doAsksDelivDeal, MvaImpl.node_doAsksDelivEval, MvaImpl.node_doCrhDelivEval]
      split <;> (first | subst n | skip) <;> rfl

theorem step_inbox {f : ℕ} {st st' : (J f).State} (h : (J f).sem.step st st')
    (n owner round : ℕ) : BallotsGrow (((J f).node st n).roundInbox owner round)
      (((J f).node st' n).roundInbox owner round) := by
  cases h with
  | addValidVote =>
    rw [MvaImplWithRBC.doAddValidVote]
    change BallotsGrow (((J f).node st n).roundInbox _ _)
      (((J f).base.node ((J f).base.doAddValidVote _ _ st.1) n).roundInbox _ _)
    rw [MvaImpl.node_doAddValidVote]
    split <;> (first | subst n | skip) <;> exact .refl _
  | propose =>
    rw [MvaImplWithRBC.doPropose]
    change BallotsGrow (((J f).node st n).roundInbox _ _)
      (((J f).base.node ((J f).base.doPropose _ _ st.1) n).roundInbox _ _)
    rw [MvaImpl.node_doPropose]
    split <;> (first | subst n | skip) <;> exact .refl _
  | «return» =>
    rw [MvaImplWithRBC.doReturn]
    change BallotsGrow (((J f).node st n).roundInbox _ _)
      (((J f).base.node ((J f).base.doReturn _ st.1) n).roundInbox _ _)
    rw [MvaImpl.node_doReturn]
    split <;> (first | subst n | skip) <;> exact .refl _
  | ofLocal hb he =>
    cases hb with
    | base hl =>
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
      change BallotsGrow
        ((((J f).base.node st.1 n).inbox.lookup (owner, round)).getD {})
        ((((J f).base.node u.1 n).inbox.lookup (owner, round)).getD {})
      rw [base_inbox hl hu n]
      exact .refl _
    | rbcActivate _ _ =>
      rw [List.mem_singleton.1 he, MvaImplWithRBC.node_doRbcActivate]
      split <;> (first | subst n | skip) <;> exact .refl _
    | rbcBroadcast _ _ =>
      rw [List.mem_singleton.1 he, MvaImplWithRBC.node_doRbcBroadcast]
      split <;> (first | subst n | skip) <;> exact .refl _
    | rbcDeliver _ _ _ _ =>
      rw [List.mem_singleton.1 he, MvaImplWithRBC.node_doRbcDeliver]
      split
      · subst n
        exact deliver_grows _ _ _ _ _ _
      · exact .refl _
    | rbcAdversary _ =>
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 he
      exact .refl _

theorem reach_inbox {f : ℕ} {s t : (J f).State} (h : (J f).sem.Reachable s t) (n owner round : ℕ) :
    BallotsGrow (((J f).node s n).roundInbox owner round) (((J f).node t n).roundInbox owner round) := by
  induction h with
  | refl => exact .refl _
  | tail _ step ih =>
    have next := step_inbox step n owner round
    exact ⟨fun n b h => next.estimate n b (ih.estimate n b h),
      fun n b h => next.preference n b (ih.preference n b h),
      fun n b h => next.finalVote n b (ih.finalVote n b h)⟩

/-- Every delivered usable ballot is present in its recipient's local inbox. -/
theorem delivered_ballot_recorded (f : ℕ) {st : (J f).State} (hv : (J f).sem.ValidState st)
    (n sender owner round : ℕ) (phase : Phase) (vote : Option Bool)
    (hs : sender ∈ List.range (3 * f + 1)) (ho : owner ∈ List.range (3 * f + 1))
    (usable : phase = .finalVote ∨ vote.isSome = true)
    (hdeliv : (n, (sender, ballotTag owner round phase)) ∈ st.2.delivs)
    (hw : st.2.valueOf (sender, ballotTag owner round phase) = some (ballotPayload vote)) :
    (((J f).node st n).roundInbox owner round).ballot phase sender = some vote := by
  let id : RbcId := (sender, ballotTag owner round phase)
  change (n, id) ∈ st.2.delivs at hdeliv
  change st.2.valueOf id = some (ballotPayload vote) at hw
  induction hv with
  | init => cases hdeliv
  | @step prior next hprior h ih =>
    have grow := step_inbox h n owner round
    have old : (n, id) ∈ prior.2.delivs → rbcSem.Reachable prior.2 next.2 →
        (((J f).node next n).roundInbox owner round).ballot phase sender = some vote := by
      intro hd hr
      have existsPayload := (rbc_deliv_valid (reachable_rbc_valid hprior) n id hd).2.2.2
      obtain ⟨value, hv⟩ := Option.ne_none_iff_exists'.1 existsPayload
      have same := Option.some.inj ((rbc_input_mono hr id value hv).symm.trans hw)
      subst value
      exact grow.ballot phase (ih hd hv)
    cases h with
    | addValidVote | propose | «return» => exact old hdeliv .refl
    | ofLocal hl he =>
      cases hl with
      | base _ =>
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
        exact old hdeliv .refl
      | rbcActivate hp hh =>
        rw [List.mem_singleton.1 he] at hdeliv old ⊢
        exact old (by simpa [MvaImplWithRBC.doRbcActivate, RbcState.delivs_activateAll] using hdeliv)
          (RbcState.activateAll_reachable hp hh _ _)
      | rbcBroadcast hp hh =>
        rw [List.mem_singleton.1 he] at hdeliv old ⊢
        exact old (by simpa [MvaImplWithRBC.doRbcBroadcast, RbcState.delivs_broadcastAll]
          using hdeliv) (RbcState.broadcastAll_reachable hp hh _ _)
      | @rbcDeliver actor rid payload _ hp hh ha hpin =>
        rw [List.mem_singleton.1 he] at hdeliv hw old ⊢
        rcases List.mem_cons.1 hdeliv with same | hd
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
          have heq := Option.some.inj (hpin.symm.trans hw)
          subst payload
          rw [MvaImplWithRBC.node_doRbcDeliver, if_pos rfl]
          exact Node.deliver_ballot (reachable_node_observation f hprior n) hs ho usable hpin
        · exact old hd (Relation.ReflTransGen.single (.deliver hp hh ha (by simp [hpin])))
      | rbcAdversary hb =>
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
        have hr := rbcProbLSem.transition_reachable _ _ hb _ hu
        cases hb with
        | broadcastByz =>
          cases List.mem_singleton.1 hu
          exact old hdeliv hr

end ConsensusCandidate.ProposalSelection
