import ConsensusCandidate.Specs.DasSafety

/-! Structural facts for the fast-path bootstrap, independently of RBC and TRO progress. -/

open Byzantine Semantics

namespace Das

variable [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee]

/-- The node has reported and has received the reports of a quorum. -/
def Fast.ReportGate (F : Fast) : Prop := F.vote ≠ none ∧ IsQuorum (F.voters fun _ => true)

/-- Senders of either a readiness notice or an authenticated group state. -/
def Fast.bootReadies (F : Fast) : List ℕ :=
  participants.filter fun n => inNats n F.bootReadyMsgs || F.grp.stateMsgs.any fun m => decide (m.1 = n)

theorem Fast.mem_bootReadies {F : Fast} {n : ℕ} :
    n ∈ F.bootReadies ↔ n ∈ participants ∧
      (n ∈ F.bootReadyMsgs ∨ ∃ o, (n, o) ∈ F.grp.stateMsgs) := by
  simp only [Fast.bootReadies, List.mem_filter, Bool.or_eq_true, inNats_iff, List.any_eq_true,
    decide_eq_true_eq]
  refine and_congr_right fun _ => or_congr_right ?_
  exact ⟨fun ⟨⟨j, o⟩, hm, h⟩ => by dsimp only at h; subst j; exact ⟨o, hm⟩, fun ⟨o, hm⟩ => ⟨(n, o), hm, rfl⟩⟩

/-- The node services RBC and TRO after the report gate and quorum readiness. -/
def Fast.Gate (F : Fast) : Prop := F.ReportGate ∧ IsQuorum F.bootReadies

theorem Fast.ReportGate.mono {F F' : Fast} (h : F.ReportGate) (h1 : F.vote ≠ none → F'.vote ≠ none)
    (h2 : F.voteMsgs ⊆ F'.voteMsgs) : F'.ReportGate := by
  refine ⟨h1 h.1, is_quorum_superset h.2 fun k hk => ?_⟩
  obtain ⟨hk, o, ho, -⟩ := Fast.mem_voters.1 hk
  exact Fast.mem_voters.2 ⟨hk, o, h2 ho, rfl⟩

theorem Fast.Gate.mono {F F' : Fast} (h : F.Gate) (h1 : F.vote ≠ none → F'.vote ≠ none)
    (h2 : F.voteMsgs ⊆ F'.voteMsgs) (h3 : F.bootReadies ⊆ F'.bootReadies) : F'.Gate :=
  ⟨h.1.mono h1 h2, is_quorum_superset h.2 h3⟩

/-- The rounds that a node services. -/
theorem Node.mem_rounds {s : Node} {r : ℕ} : r ∈ s.rounds ↔ s.fast.Gate ∧ r ≤ s.actRound := by
  change r ∈ (if s.fast.vote.isSome && isQuorumB (s.fast.voters fun _ => true) &&
    isQuorumB s.fast.bootReadies then List.range (s.actRound + 1) else []) ↔ _
  simp only [Fast.Gate, Fast.ReportGate, isQuorumB_eq, Bool.and_eq_true, decide_eq_true_eq,
    Option.isSome_iff_ne_none]
  split_ifs with h
  · simp [List.mem_range, Nat.lt_succ_iff, h.1.1, h.1.2, h.2]
  · simp only [List.not_mem_nil, false_iff]
    exact fun h' => h h'.1

variable [ConsensusValSerial]

/-- The payloads that report the vote of a node: a vote, or a row of at most all participants. -/
def VotePayload (p : ByteString) : Prop :=
  (∃ o, p = encodeVote o) ∨ ∃ b : Row, b.1.length ≤ participants.length ∧ p = encodeCast b

/-- A new vote is reported by an outgoing message. -/
theorem Fast.castVote_report {F : Fast} {nid : ℕ} {votes : List ConsensusVal} {tro : Bool}
    (hold : F.vote = none) (hnew : (F.castVote nid votes tro).1.vote ≠ none) :
    ∃ p ∈ (F.castVote nid votes tro).2, VotePayload p := by
  unfold castVote at hnew ⊢
  rw [hold] at hnew ⊢
  dsimp only at hnew ⊢
  split_ifs at hnew ⊢ with h1 h2 h3
  · exact ⟨_, List.mem_singleton_self _, .inl ⟨_, rfl⟩⟩
  · exact ⟨_, List.mem_singleton_self _, .inl ⟨_, rfl⟩⟩
  · cases minVal ((F.validInputs votes).map Prod.snd) with
    | none => exact ⟨_, List.mem_singleton_self _, .inl ⟨_, rfl⟩⟩
    | some v =>
      refine ⟨_, List.mem_singleton_self _, .inr ⟨_, ?_, rfl⟩⟩
      rw [List.length_map]
      exact List.length_filterMap_le _ _
  · exact absurd hold hnew

namespace Node

omit [ConsensusCommittee] in
/-- Handling an input ensures an input from its sender has been recorded. -/
theorem handleMsg_input (s : Node) (src : ℕ) (v : ConsensusVal) :
    ∃ w, (src, w) ∈ (s.handleMsg (src, encodeInput v)).fast.inMsgs := by
  have h : decodeActivated (encodeInput v) = none := decodeActivated_input _
  simp only [handleMsg, h, Fast.recv, encodeInput, ConsensusValSerial.decode_encode]
  unfold Fast.recvInput
  split_ifs with h
  · obtain ⟨⟨j, w⟩, he, hes⟩ := List.mem_map.1 ((inNats_iff _ _).1 h)
    dsimp only at hes
    subst j
    exact ⟨w, he⟩
  · exact ⟨v, List.mem_append_right _ (List.mem_singleton_self _)⟩

omit [ConsensusCommittee] in
/-- Handling the report of a vote ensures a vote from its sender has been recorded. -/
theorem handleMsg_votePayload (s : Node) (src : ℕ) {p : ByteString} (hp : VotePayload p) :
    ∃ o, (src, o) ∈ (s.handleMsg (src, p)).fast.voteMsgs := by
  rcases hp with ⟨o, rfl⟩ | ⟨b, hb, rfl⟩
  · exact (handleMsg_vote_rec src s).1 o
  · exact (handleMsg_vote_rec src s).2 b hb

/-- A node with a proposal sends its input on its next fast send. -/
theorem fastSend_inSent (nid : ℕ) (s : Node) (hp : s.proposal ≠ none) :
    (s.fastSend nid).1.fast.inSent = true := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hp
  rw [(fastSend_sent nid s).1]
  cases h : (s.fixed nid).inSent <;> simp [Fast.sendInput, preCast, h, hv]

/-- An input flag that becomes true is justified by an emitted proposal input. -/
theorem fastSend_input_new (nid : ℕ) (s : Node)
    (hnew : (s.fastSend nid).1.fast.inSent = true) (hold : s.fast.inSent = false) :
    ∃ v, s.proposal = some v ∧ encodeInput v ∈ (s.fastSend nid).2 := by
  have h' : (s.fixed nid).inSent = false := by
    unfold fixed
    rw [Fast.fix_fields]
    exact hold
  cases hp : s.proposal with
  | none =>
    rw [(fastSend_sent nid s).1] at hnew
    simp [Fast.sendInput, preCast, h', hp] at hnew
  | some v =>
    refine ⟨v, rfl, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ ?_))))⟩
    change _ ∈ ((s.fixed nid).sendInput s.proposal).2
    simp [Fast.sendInput, h', hp]

/-- A cast vote remains present after a fast send. -/
theorem fastSend_voted (nid : ℕ) (s : Node) (h : s.fast.vote ≠ none) :
    (s.fastSend nid).1.fast.vote ≠ none := by
  obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 h
  rw [fastSend_vote_mono ho]
  simp

/-- A new vote is reported by a message of the fast send. -/
theorem fastSend_vote_report (nid : ℕ) (s : Node)
    (hnew : (s.fastSend nid).1.fast.vote ≠ none) (hold : s.fast.vote = none) :
    ∃ p ∈ (s.fastSend nid).2, VotePayload p := by
  rw [(fastSend_fast nid s).2.2.2.1] at hnew
  obtain ⟨p, hp, h⟩ := Fast.castVote_report ((preCast_fields nid s).1.trans hold) hnew
  exact ⟨p, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hp))), h⟩

/-- A node that has voted keeps its row, or the absence of one, at a fast send. -/
theorem fastSend_row_voted (nid : ℕ) (s : Node) (hv : s.fast.vote ≠ none) :
    (s.fastSend nid).1.fast.grp.row = s.fast.grp.row := by
  obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 hv
  rw [(fastSend_fast nid s).2.2.2.2, ← (preCast_fields nid s).2.2.1]
  simp only [Fast.castVote, (preCast_fields nid s).1.trans ho]

omit [ConsensusCommittee] in
/-- Message reception keeps the row of the node. -/
theorem handleMsg_row (msg : Message) (s : Node) :
    (s.handleMsg msg).fast.grp.row = s.fast.grp.row := by
  rcases handleMsg_grp msg s with e | ⟨_, b, -, -, e⟩ | ⟨-, e⟩ | ⟨_, b, -, -, e⟩ <;> rw [e]
  · exact ((Group.recv_fields _ _).1 _).1
  · exact ((Group.recv_fields _ _).2 _).1
  · exact ((Group.recv_fields _ _).2 _).1

omit [ConsensusCommittee] in
theorem handleMsg_bootReady_fields (msg : Message) (s : Node) :
    (s.handleMsg msg).fast.bootReadySent = s.fast.bootReadySent ∧
      s.fast.bootReadyMsgs ⊆ (s.handleMsg msg).fast.bootReadyMsgs := by
  have hold : s.fast.bootReadySent = s.fast.bootReadySent ∧
      s.fast.bootReadyMsgs ⊆ s.fast.bootReadyMsgs := ⟨rfl, List.Subset.refl _⟩
  have hv (src : ℕ) (o : Option ConsensusVal) :
      (s.fast.recvVote src o).bootReadySent = s.fast.bootReadySent ∧
      s.fast.bootReadyMsgs ⊆ (s.fast.recvVote src o).bootReadyMsgs := by
    unfold Fast.recvVote
    split_ifs <;> exact hold
  unfold Node.handleMsg
  split
  · exact hold
  · simp only [Fast.recv]
    split
    · split
      · unfold Fast.recvInput
        split_ifs <;> exact hold
      · exact hold
    · exact hold
    · split_ifs
      · exact hold
      · exact ⟨rfl, List.subset_cons_self _ _⟩
    · exact hv _ _
    · split
      · exact hv _ _
      · exact hold
    · split
      · exact hv _ _
      · exact hold
    · exact hold
    · split <;> exact hold
    · exact hold

omit [ConsensusCommittee] in
theorem handleMsg_bootReady (src : ℕ) (s : Node) :
    src ∈ (s.handleMsg (src, [0, 11])).fast.bootReadyMsgs := by
  have h : decodeActivated ([0, 11] : ByteString) = none := by
    simp [decodeActivated, Serialize.decodeNat]
  simp only [Node.handleMsg, h, Fast.recv]
  split_ifs with hmem
  · exact (inNats_iff _ _).1 hmem
  · exact List.mem_cons_self

private abbrev beforeLock (nid : ℕ) (s : Node) : Fast :=
  (Fast.sendPing s.validVotes ((s.preCast nid).castVote nid s.validVotes
    (s.troOutputs.lookup 0).isSome).1).1

private theorem beforeLock_bootReady (nid : ℕ) (s : Node) :
    (beforeLock nid s).bootReadySent = s.fast.bootReadySent ∧
      (beforeLock nid s).bootReadyMsgs = s.fast.bootReadyMsgs := by
  unfold beforeLock
  rw [Fast.sendPing_fields]
  dsimp only
  rw [Fast.castVote_fields]
  dsimp only
  unfold Node.preCast
  rw [Fast.sendInput_fields]
  dsimp only
  rw [Node.fixed, Fast.fix_fields]
  exact ⟨rfl, rfl⟩

theorem fastSend_bootReadyMsgs (nid : ℕ) (s : Node) :
    (s.fastSend nid).1.fast.bootReadyMsgs = s.fast.bootReadyMsgs :=
  (beforeLock_bootReady nid s).2

theorem fastSend_bootReadySent (nid : ℕ) (s : Node) :
    (s.fastSend nid).1.fast.bootReadySent =
      (s.fast.bootReadySent || ((s.fastSend nid).1.fast.vote.isSome &&
        isQuorumB ((s.fastSend nid).1.fast.voters fun _ => true))) := by
  change ((beforeLock nid s).bootReadySent || _) = _
  rw [(beforeLock_bootReady nid s).1]
  rfl

/-- A fresh readiness flag is advertised by a standalone notice or an available group state. -/
theorem fastSend_bootReady_new (nid : ℕ) (s : Node)
    (hnew : (s.fastSend nid).1.fast.bootReadySent = true) (hold : s.fast.bootReadySent = false) :
    [0, 11] ∈ (s.fastSend nid).2 ∨ ∃ o, (s.fastSend nid).1.fast.grp.state = some o := by
  rw [fastSend_bootReadySent, hold, Bool.false_or] at hnew
  cases hg : (s.fastSend nid).1.fast.grp.state with
  | some o => exact .inr ⟨o, rfl⟩
  | none =>
    left
    have hg' : (s.fixed nid).grp.state = none := by
      rw [(fastSend_fast nid s).2.2.2.2] at hg
      exact hg
    apply List.mem_append_right
    change [0, 11] ∈
      (if (beforeLock nid s).vote.isSome && isQuorumB ((beforeLock nid s).voters fun _ => true) &&
        !(beforeLock nid s).bootReadySent && !(s.fixed nid).grp.state.isSome then
        [[0, 11]] else [])
    change ((beforeLock nid s).vote.isSome &&
      isQuorumB ((beforeLock nid s).voters fun _ => true)) = true at hnew
    rw [Bool.and_eq_true] at hnew
    simp [hnew.1, hnew.2, (beforeLock_bootReady nid s).1, hold, hg']

theorem fastSend_reportGate (nid : ℕ) (s : Node) (h : s.fast.ReportGate) :
    (s.fastSend nid).1.fast.ReportGate :=
  h.mono (fastSend_voted nid s) (by rw [(fastSend_fast nid s).2.1])

theorem fastSend_ready_of_reportGate (nid : ℕ) (s : Node) (h : s.fast.ReportGate) :
    (s.fastSend nid).1.fast.bootReadySent = true := by
  have hG := fastSend_reportGate nid s h
  rw [fastSend_bootReadySent]
  simp [Option.isSome_iff_ne_none, isQuorumB_eq, hG.1, hG.2]

end Node
end Das
