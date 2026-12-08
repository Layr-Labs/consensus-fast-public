import ConsensusCandidate.Liveness.DasConverge

/-!
# Vote prerequisites of the fallback instances

The round-service gate ensures that activating an RBC or TRO instance requires the
node's round-zero vote. The vote persists, so receiving either functionality's output
also witnesses that the node has already voted.
-/

open Byzantine Semantics

namespace Das

attribute [local instance_reducible] impl

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig] [TroConfig] {f : ℕ} [StandardConfig f]

/-- The round-service gate: the node has cast its round-zero vote, received a quorum of votes,
and waited `fallbackTicks` sends. -/
def Node.RoundsGate (s : Node) : Prop :=
  s.fast.vote ≠ none ∧ IsQuorum (s.fast.voters fun _ => true) ∧ fallbackTicks ≤ s.fast.wait

omit [ConsensusValSerial] [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig] [TroConfig]
  [StandardConfig f] in
theorem Node.roundsReady_iff {s : Node} : s.roundsReady = true ↔ s.RoundsGate := by
  simp [Node.roundsReady, Node.RoundsGate, Option.isSome_iff_ne_none, isQuorumB_eq, and_assoc]

omit [ConsensusValSerial] [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig] [TroConfig]
  [StandardConfig f] in
/-- A serviced round requires passing `RoundsGate`. -/
theorem Node.vote_of_mem_rounds {s : Node} {r : ℕ} (h : r ∈ s.rounds) :
    s.RoundsGate := by
  unfold Node.rounds at h
  split at h
  · exact Node.roundsReady_iff.1 ‹_›
  · simp at h

/-- A cast vote remains present after an implementation step. -/
theorem step_vote_ne_none {st st' : (impl f).State} (hstep : (impl f).sem.step st st')
    {n : ℕ} (h : ((impl f).node st n).fast.vote ≠ none) :
    ((impl f).node st' n).fast.vote ≠ none := by
  obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 h
  rw [step_vote_mono hstep ho]
  simp

omit [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig] [TroConfig] [StandardConfig f] in
theorem Node.handleMsg_wait (msg : Message) (s : Node) :
    (s.handleMsg msg).fast.wait = s.fast.wait := by
  have hV : ∀ (src : ℕ) (o : Option ConsensusVal) (F : Fast), (F.recvVote src o).wait = F.wait := by
    intro src o F; unfold Fast.recvVote; split_ifs <;> rfl
  have hRC : ∀ (src : ℕ) (F : Fast), (F.resolveConfirm src).wait = F.wait := by
    intro src F; unfold Fast.resolveConfirm; split <;> rfl
  have hRVE : ∀ (src : ℕ) (F : Fast), (F.resolveVoteEarly src).wait = F.wait := by
    intro src F; unfold Fast.resolveVoteEarly
    cases F.earlyMsgs.find? (fun m => decide (m.1 = src)) with
    | none => rfl
    | some p =>
      dsimp only
      have h1 : (if inNats src F.voteEarlyMsgs then F.recvVote src (some p.2) else F).wait = F.wait := by
        split_ifs
        · exact hV _ _ _
        · rfl
      split
      · exact (hRC _ _).trans h1
      · exact h1
  have hRE : ∀ (src : ℕ) (v : ConsensusVal) (F : Fast), (F.recvEarly src v).wait = F.wait := by
    intro src v F; unfold Fast.recvEarly; dsimp only
    rw [hRVE]; split_ifs <;> (unfold Fast.recvFlush; split_ifs <;> rfl)
  have hRI : ∀ (src : ℕ) (F : Fast), (F.resolveInput src).wait = F.wait := by
    intro src F; unfold Fast.resolveInput
    cases F.inMsgs.find? (fun m => decide (m.1 = src)) with
    | none => rfl
    | some p =>
      dsimp only
      have h1 : (if inNats src F.earlySelfMsgs then F.recvEarly src p.2 else F).wait = F.wait := by
        split_ifs
        · exact hRE _ _ _
        · rfl
      split
      · exact (hRC _ _).trans h1
      · exact h1
  unfold Node.handleMsg
  split
  · rfl
  · simp only [Fast.recv]
    split
    · split
      · rw [hRI]; unfold Fast.recvInput; split_ifs <;> rfl
      · rfl
    · unfold Fast.recvFlush; split_ifs <;> rfl
    · exact hV _ _ _
    · split
      · exact hV _ _ _
      · rfl
    · split
      · exact (hRC _ _).trans (hV _ _ _)
      · rfl
    · rfl
    · split <;> rfl
    · exact hRC _ _
    · split
      · exact hRE _ _ _
      · rfl
    · unfold Fast.recvVoteEarly; dsimp only
      rw [hRVE]; split_ifs <;> rfl
    · exact hRVE _ _
    · exact hRC _ _
    · rw [hRI]; unfold Fast.recvEarlySelf; split_ifs <;> (unfold Fast.recvFlush; split_ifs <;> rfl)
    · exact hRI _ _
    · rw [hRVE]; unfold Fast.recvDecEarly; split_ifs <;> rfl
    · split_ifs
      · exact (hRVE _ _).trans (hV _ _ _)
      · rfl
    · split_ifs
      · exact (hRI _ _).trans (hV _ _ _)
      · rfl
      · exact (hRVE _ _).trans (hV _ _ _)
      · rfl
      · rfl
    · split_ifs
      · split
        · exact (hRC _ _).trans (hV _ _ _)
        · rfl
      · rfl
      · rfl

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump]
  [ConsensusAssump] [AsksConfig] [TroConfig] [StandardConfig f] in
theorem Fast.sendInput_wait (p : Option ConsensusVal) (F : Fast) :
    (F.sendInput p).1.wait = F.wait := by
  unfold Fast.sendInput; split <;> rfl

omit [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig] [TroConfig] [StandardConfig f] in
theorem Fast.choose_wait (nid : ℕ) (votes : List ConsensusVal) (F : Fast) :
    (F.choose nid votes).wait = F.wait := by
  unfold Fast.choose; split
  · dsimp only; split_ifs <;> rfl
  · rfl

omit [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig] [TroConfig] [StandardConfig f] in
theorem Fast.castVote_wait (nid : ℕ) (votes : List ConsensusVal) (tro : Bool) (F : Fast) :
    (F.castVote nid votes tro).1.wait = F.wait := by
  unfold Fast.castVote
  cases F.vote with
  | some _ => rfl
  | none =>
    dsimp only
    by_cases h1 : tro = true
    · rw [if_pos h1]
    · rw [if_neg h1]
      by_cases h2 : (decide ((F.validInputs votes).length = participants.length) ||
          (decide (6 ≤ participants.length) && decide ((F.validInputs votes).length + 1 = participants.length))) = true
      · rw [if_pos h2]
      · rw [if_neg h2]
        by_cases h3 : (F.ready votes &&
            (decide (F.inMsgs.length = participants.length) ||
              (F.flushSent && (F.flushed nid || F.headless)))) = true
        · rw [if_pos h3]
          cases (F.validInputs votes).head? <;> rfl
        · rw [if_neg h3]

omit [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig] [TroConfig] [StandardConfig f] in
theorem Fast.sendEarly_wait (nid : ℕ) (proposal : Option ConsensusVal) (votes : List ConsensusVal) (F : Fast) :
    (F.sendEarly nid proposal votes).1.wait = F.wait := by
  unfold Fast.sendEarly; split_ifs
  · split
    · split <;> rfl
    · rfl
  · rfl

omit [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig] [TroConfig] [StandardConfig f] in
theorem Fast.sendFlush_wait (votes : List ConsensusVal) (F : Fast) :
    (F.sendFlush votes).1.wait = F.wait := by
  unfold Fast.sendFlush; split_ifs <;> rfl

omit [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig] [TroConfig] [StandardConfig f] in
theorem Node.fastSend_preWait (nid : ℕ) (s : Node) :
    (((s.preCast nid).castVote nid s.validVotes
      (s.troOutputs.lookup 0).isSome).1.sendFlush s.validVotes).1.wait = s.fast.wait := by
  unfold Node.preCast
  rw [Fast.sendFlush_wait, Fast.castVote_wait, Fast.sendEarly_wait, Fast.sendInput_wait, Fast.choose_wait]
  rfl

omit [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig] [TroConfig] [StandardConfig f] in
theorem Node.fastSend_wait_ge (nid : ℕ) (s : Node) :
    s.fast.wait ≤ (s.fastSend nid).1.fast.wait := by
  have hfix : { s.fast with
      grp := (s.fast.grp.fix s.fast.pick.isNone (s.troOutputs.lookup 0).isSome).1 } = s.fixed := rfl
  have hpre : (((s.fixed.choose nid s.validVotes).sendInput s.proposal).1.sendEarly nid s.proposal s.validVotes).1 =
      s.preCast nid := rfl
  unfold Node.fastSend
  dsimp only
  rw [hfix, hpre, Node.fastSend_preWait]
  split_ifs <;> omega

/-- The fallback wait counter grows monotonically across implementation steps. -/
theorem step_wait_mono {st st' : (impl f).State} (hstep : (impl f).sem.step st st') (n : ℕ) :
    ((impl f).node st n).fast.wait ≤ ((impl f).node st' n).fast.wait := by
  rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, -, e1⟩⟩
  · rw [e1]
  · rw [e1]; exact Node.fastSend_wait_ge _ _
  · rw [e1, Node.handleMsg_wait]

/-- Passing `RoundsGate` persists across implementation steps. -/
theorem step_roundsGate {st st' : (impl f).State} (hstep : (impl f).sem.step st st')
    {n : ℕ} (h : ((impl f).node st n).RoundsGate) :
    ((impl f).node st' n).RoundsGate := by
  refine ⟨step_vote_ne_none hstep h.1, is_quorum_superset h.2.1 ?_, le_trans h.2.2 (step_wait_mono hstep n)⟩
  intro k hk
  obtain ⟨hk1, o, hko, -⟩ := Fast.mem_voters.1 hk
  exact Fast.mem_voters.2 ⟨hk1, o, step_voteMsgs_mono hstep n hko, rfl⟩

/-- Every activated TRO instance belongs to a node that has passed `RoundsGate`. -/
theorem das_tro_activation_vote {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {n r : ℕ} (h : (n, r) ∈ st.2.activations) :
    ((impl f).node st n).RoundsGate := by
  induction hval with
  | init => simp [MvaImplWithRbcTro.sem, MvaImplWithRbcTro.init, TroState.init] at h
  | @step st st' _ hstep ih =>
    apply step_roundsGate hstep
    cases step_cases hstep with
    | stutter _ _ ht | addValidVote _ _ _ _ _ _ ht | propose _ _ _ _ _ _ ht
    | decide _ _ _ _ _ ht | act _ _ _ _ _ _ _ _ _ ht | @«return» _ _ _ _ _ _ _ _ ht
    | rbcActivate _ _ _ _ ht | rbcBroadcast _ _ _ _ ht | rbcDeliver _ _ _ _ _ _ _ ht
    | rbcByz _ _ _ _ _ ht =>
      rw [ht] at h
      exact ih h
    | @troActivate m _ _ hn _ _ ht =>
      rw [ht, TroState.mem_activateAll] at h
      rcases h with ⟨rfl, hr⟩ | h
      · exact Node.vote_of_mem_rounds hr
      · exact ih h
    | troVote _ _ _ _ ht =>
      rw [ht, TroState.activations_voteAll] at h
      exact ih h
    | troPropose _ _ _ _ ht =>
      rw [ht, TroState.activations_proposeAll] at h
      exact ih h
    | troDeliver _ _ _ _ _ _ _ _ ht =>
      rw [ht, TroState.activations_update] at h
      exact ih h
    | troAdversary _ _ _ ht =>
      rw [ht, TroState.activations_update] at h
      exact ih h

/-- Every activated RBC instance belongs to a node that has passed `RoundsGate`. -/
theorem das_rbc_activation_vote {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {n : ℕ} {i : RbcId} (h : (n, i) ∈ st.1.2.activations) :
    ((impl f).node st n).RoundsGate := by
  induction hval with
  | init => simp [MvaImplWithRbcTro.sem, MvaImplWithRbcTro.init, MvaImplWithRBC.init,
      RbcState.init] at h
  | @step st st' _ hstep ih =>
    apply step_roundsGate hstep
    cases step_cases hstep with
    | rbcActivate _ _ _ hr _ =>
      rw [hr, RbcState.mem_activateAll] at h
      rcases h with ⟨rfl, h⟩ | h
      · simp only [impl, List.mem_flatMap] at h
        obtain ⟨r, hr, -⟩ := h
        exact Node.vote_of_mem_rounds hr
      · exact ih h
    | rbcBroadcast _ _ _ hr _ =>
      rw [hr, (RbcState.activations_delivs_broadcastAll _ _ _).1] at h
      exact ih h
    | stutter _ hr _ | rbcByz _ _ _ _ hr _ | troActivate _ _ _ hr _ | troVote _ _ _ hr _
    | troPropose _ _ _ hr _ | troAdversary _ _ hr _ | addValidVote _ _ _ _ _ hr _
    | propose _ _ _ _ _ hr _ | «return» _ _ _ _ _ hr _ | decide _ _ _ _ hr _
    | rbcDeliver _ _ _ _ _ _ hr _ | troDeliver _ _ _ _ _ _ _ hr _ | act _ _ _ _ _ _ _ _ hr _ =>
      rw [hr] at h
      exact ih h

/-- Receiving an RBC1 output implies that the receiver has passed `RoundsGate`. -/
theorem das_rbc1_output_vote {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {n r k : ℕ} (h : ((impl f).node st n).rbc1Outputs.lookup (r, k) ≠ none) :
    ((impl f).node st n).RoundsGate := by
  obtain ⟨hd, -⟩ := (das_node_rbc1_received hval r n k).1 h
  obtain ⟨-, -, ha, -⟩ := rbc_deliv_valid ((impl f).rbc_valid_of_valid hval) n _ hd
  exact das_rbc_activation_vote hval ha

/-- Receiving an RBC2 output implies that the receiver has passed `RoundsGate`. -/
theorem das_rbc2_output_vote {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {n r k : ℕ} (h : ((impl f).node st n).rbc2Outputs.lookup (r, k) ≠ none) :
    ((impl f).node st n).RoundsGate := by
  obtain ⟨hd, -⟩ := (das_node_rbc2_received hval r n k).1 h
  obtain ⟨-, -, ha, -⟩ := rbc_deliv_valid ((impl f).rbc_valid_of_valid hval) n _ hd
  exact das_rbc_activation_vote hval ha

/-- Receiving a TRO output implies that the receiver has passed `RoundsGate`. -/
theorem das_tro_output_vote {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {n r : ℕ} (h : ((impl f).node st n).troOutputs.lookup r ≠ none) :
    ((impl f).node st n).RoundsGate := by
  rw [das_node_tro_outputs_correct hval r n] at h
  exact das_tro_activation_vote hval
    (tro_output_activated ((impl f).tro_valid_of_valid hval) r n h)

end Das
