import ConsensusCandidate.Specs.DasSafety

/-! Structural facts for the fast-path bootstrap, independently of RBC and TRO progress. -/

open Byzantine Semantics

namespace Das

variable [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee]

/-- The node has reported and has received the reports of a quorum. -/
def Fast.ReportGate (F : Fast) : Prop := F.vote ≠ none ∧ IsQuorum (F.voters fun _ => true)

/-- The node services RBC and TRO after the report gate and `bootDelay` send steps. -/
def Fast.Gate (F : Fast) : Prop := F.ReportGate ∧ bootDelay ≤ F.bootTicks

theorem Fast.ReportGate.mono {F F' : Fast} (h : F.ReportGate) (h1 : F.vote ≠ none → F'.vote ≠ none)
    (h2 : F.voteMsgs ⊆ F'.voteMsgs) : F'.ReportGate := by
  refine ⟨h1 h.1, is_quorum_superset h.2 fun k hk => ?_⟩
  obtain ⟨hk, o, ho, -⟩ := Fast.mem_voters.1 hk
  exact Fast.mem_voters.2 ⟨hk, o, h2 ho, rfl⟩

theorem Fast.Gate.mono {F F' : Fast} (h : F.Gate) (h1 : F.vote ≠ none → F'.vote ≠ none)
    (h2 : F.voteMsgs ⊆ F'.voteMsgs) (h3 : F.bootTicks ≤ F'.bootTicks) : F'.Gate :=
  ⟨h.1.mono h1 h2, le_trans h.2 h3⟩

/-- The rounds that a node services. -/
theorem Node.mem_rounds {s : Node} {r : ℕ} : r ∈ s.rounds ↔ s.fast.Gate ∧ r ≤ s.actRound := by
  change r ∈ (if s.fast.vote.isSome && isQuorumB (s.fast.voters fun _ => true) &&
    decide (bootDelay ≤ s.fast.bootTicks) then List.range (s.actRound + 1) else []) ↔ _
  simp only [Fast.Gate, Fast.ReportGate, isQuorumB_eq, Bool.and_eq_true, decide_eq_true_eq,
    Option.isSome_iff_ne_none]
  split_ifs with h
  · simp [List.mem_range, Nat.lt_succ_iff, h.1.1, h.1.2, h.2]
  · simp only [List.not_mem_nil, false_iff]
    exact fun h' => h h'.1

variable [ConsensusValSerial]

/-- The payloads that report the vote of a node: a vote, a row, or a streamed row of at most all
participants. -/
def VotePayload (p : ByteString) : Prop :=
  (∃ o, p = encodeVote o) ∨
    (∃ b : Row, b.1.length ≤ participants.length ∧ p = encodeCast b) ∨
    ∃ S nc tail, S.length ≤ participants.length ∧ p = encodeStreamRow S nc tail

/-- A new vote is reported by an outgoing message (either a standalone `VotePayload` or a compact
self-vote once the sender's input has been sent). -/
theorem Fast.castVote_report {F : Fast} {nid : ℕ} {proposal : Option ConsensusVal}
    {votes : List ConsensusVal} {tro : Bool}
    (hold : F.vote = none) (hnew : (F.castVote nid proposal votes tro).1.vote ≠ none) :
    (∃ p ∈ (F.castVote nid proposal votes tro).2, VotePayload p) ∨
      (F.inSent = true ∧ proposal ≠ none ∧ encodeVoteOwn ∈ (F.castVote nid proposal votes tro).2) ∨
      (∃ idx pos c, idx < 4 ∧ pos < 8 ∧ F.grp.sentChunks[idx]? = some c ∧
        encodeChunkVote idx pos ∈ (F.castVote nid proposal votes tro).2) := by
  unfold castVote at hnew ⊢
  rw [hold] at hnew ⊢
  dsimp only at hnew ⊢
  by_cases h1 : tro = true
  · simp only [if_pos h1]
    exact .inl ⟨_, List.mem_singleton_self _, .inl ⟨_, rfl⟩⟩
  · simp only [if_neg h1] at hnew ⊢
    by_cases h2 : (decide ((F.validInputs votes).length = participants.length) ||
          validatedMinimumAdvertised nid (F.validInputs votes) votes) = true
    · simp only [if_pos h2]
      cases hm : minVal ((F.validInputs votes).map Prod.snd) with
      | none =>
        simp only [hm]
        exact .inl ⟨_, List.mem_singleton_self _, .inl ⟨_, rfl⟩⟩
      | some v =>
        simp only [hm]
        cases proposal with
        | none =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hfc : findChunkVal v F.grp.sentChunks with
          | none =>
            dsimp only
            exact .inl ⟨_, List.mem_singleton_self _, .inl ⟨_, rfl⟩⟩
          | some ip =>
            dsimp only
            obtain ⟨hi, hp, c, hc, -⟩ := findChunkVal_spec hfc
            exact .inr (.inr ⟨ip.1, ip.2, c, hi, hp, hc, List.mem_singleton_self _⟩)
        | some pv =>
          split_ifs with hown
          · rw [Bool.and_eq_true] at hown
            exact .inr (.inl ⟨hown.1, by simp, List.mem_singleton_self _⟩)
          · cases hfc : findChunkVal v F.grp.sentChunks with
            | none =>
              dsimp only
              exact .inl ⟨_, List.mem_singleton_self _, .inl ⟨_, rfl⟩⟩
            | some ip =>
              dsimp only
              obtain ⟨hi, hp, c, hc, -⟩ := findChunkVal_spec hfc
              exact .inr (.inr ⟨ip.1, ip.2, c, hi, hp, hc, List.mem_singleton_self _⟩)
    · simp only [if_neg h2] at hnew ⊢
      cases hm : minVal ((F.validInputs votes).map Prod.snd) <;> simp only [hm] at hnew ⊢
      · split_ifs at hnew ⊢
        · exact .inl ⟨_, List.mem_singleton_self _, .inl ⟨_, rfl⟩⟩
        · exact absurd hold hnew
      · split_ifs at hnew ⊢
        · refine .inl ⟨_, List.mem_singleton_self _, .inr (.inl ⟨_, ?_, rfl⟩)⟩
          rw [List.length_map]
          exact List.length_filterMap_le _ _
        · refine .inl ⟨_, List.mem_singleton_self _, .inr (.inr ⟨_, _, _, ?_, rfl⟩)⟩
          rw [List.length_map]
          exact List.length_filterMap_le _ _
        · refine .inl ⟨_, List.mem_singleton_self _, .inr (.inl ⟨_, ?_, rfl⟩)⟩
          rw [List.length_map]
          exact List.length_filterMap_le _ _
        · exact absurd hold hnew

namespace Node

omit [ConsensusCommittee] in
/-- Handling an input ensures an input from its sender has been recorded. -/
theorem handleMsg_input (s : Node) (src : ℕ) (v : ConsensusVal) :
    ∃ w, (src, w) ∈ (s.handleMsg (src, encodeInput v)).fast.inMsgs := by
  have h : decodeActivated (encodeInput v) = none := decodeActivated_input _
  rw [handleMsg, h]
  simp only [Fast.recv, encodeInput, ConsensusValSerial.decode_encode]
  rw [Fast.recvInput_inMsgs]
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
  rcases hp with ⟨o, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨S, nc, tail, hS, rfl⟩
  · exact (handleMsg_vote_rec src s).1 o
  · exact (handleMsg_vote_rec src s).2.1 b hb
  · exact (handleMsg_vote_rec src s).2.2 S nc tail hS

/-- A node with a validated advertisement sends it on its next fast send. -/
theorem fastSend_inSent (nid : ℕ) (s : Node) (hp : s.pacedAdvertisement ≠ none) :
    (s.fastSend nid).1.fast.inSent = true := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hp
  rw [(fastSend_sent nid s).1]
  cases h : (s.fixed nid).inSent <;> simp [Fast.sendInput, preCast, h, hv]

/-- An input flag that becomes true is justified by an emitted advertisement. -/
theorem fastSend_input_new (nid : ℕ) (s : Node)
    (hnew : (s.fastSend nid).1.fast.inSent = true) (hold : s.fast.inSent = false) :
    ∃ v, encodeInput v ∈ (s.fastSend nid).2 := by
  have h' : (s.fixed nid).inSent = false := by
    unfold fixed
    rw [Fast.fix_fields]
    exact hold
  cases hp : s.pacedAdvertisement with
  | none =>
    rw [(fastSend_sent nid s).1] at hnew
    simp [Fast.sendInput, preCast, h', hp] at hnew
  | some v =>
    refine ⟨v, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ ?_)))⟩
    change _ ∈ ((s.fixed nid).sendInput s.pacedAdvertisement).2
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
    (∃ p ∈ (s.fastSend nid).2, VotePayload p) ∨
      ((s.fastSend nid).1.fast.inSent = true ∧ encodeVoteOwn ∈ (s.fastSend nid).2) ∨
      (∃ idx pos c, idx < 4 ∧ pos < 8 ∧ s.fast.grp.sentChunks[idx]? = some c ∧
        encodeChunkVote idx pos ∈ (s.fastSend nid).2) := by
  rw [(fastSend_fast nid s).2.2.2.1] at hnew
  rcases Fast.castVote_report ((preCast_fields nid s).1.trans hold) hnew with
      ⟨p, hp, h⟩ | ⟨hins, -, hp⟩ | ⟨idx, pos, c, hi, hp, hc, hm⟩
  · exact .inl ⟨p, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hp)), h⟩
  · exact .inr (.inl ⟨(fastSend_sent nid s).1.trans hins,
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hp))⟩)
  · rw [(preCast_fields nid s).2.2.2.2.2.2.1] at hc
    exact .inr (.inr ⟨idx, pos, c, hi, hp, hc,
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hm))⟩)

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
  rcases handleMsg_grp msg s with e | ⟨b, -, e⟩ | ⟨S, nc, tail, -, e⟩ | ⟨idx, vals, -, e⟩ |
      ⟨-, e⟩ | ⟨q, v, -, -, e⟩ | ⟨-, e⟩ <;> rw [e]
  · exact ((Group.recv_fields _ _).1 _).1
  · exact (Group.recvStreamRow_fields _ _ _ _ _).1
  · exact (Group.recvChunk_fields _ _ _ _).1
  · exact ((Group.recv_fields _ _).2.1 _).1
  · exact ((Group.recv_fields _ _).2.1 _).1
  · exact ((Group.recv_fields _ _).2.2).1

omit [ConsensusCommittee] in
theorem handleMsg_bootTicks (msg : Message) (s : Node) :
    (s.handleMsg msg).fast.bootTicks = s.fast.bootTicks := by
  have hv (src : ℕ) (o : Option ConsensusVal) (F : Fast) :
      (F.recvVote src o).bootTicks = F.bootTicks := by
    unfold Fast.recvVote
    split_ifs <;> rfl
  unfold Node.handleMsg
  split
  · rfl
  · simp only [Fast.recv]
    split
    · split
      · unfold Fast.recvInput
        split_ifs <;> first | rfl | exact hv _ _ _
      · rfl
    · rfl
    · exact hv _ _ _
    · unfold Fast.recvVoteOwn
      dsimp only
      split
      · rw [hv]; split_ifs <;> rfl
      · split_ifs <;> rfl
    · rfl
    · split <;> rfl
    · rfl
    · split
      · exact (Fast.recvChunkVote_fields _ _ _ _).2.2.2.2.2.2.2.2.1
      · split
        · exact hv _ _ _
        · split
          · exact hv _ _ _
          · split
            · exact hv _ _ _
            · split
              · exact (Fast.recvPreRowChunk_fields _ _ _ _).2.2.2.2.2.2.2.2.2.2.1
              · rfl

private abbrev beforeLock (nid : ℕ) (s : Node) : Fast :=
  (Fast.sendPreRow nid s.advertisement s.validVotes ((s.preCast nid).castVote nid s.ownReference s.validVotes
    (s.troOutputs.lookup 0).isSome).1).1

private theorem beforeLock_bootTicks (nid : ℕ) (s : Node) :
    (beforeLock nid s).bootTicks = s.fast.bootTicks := by
  unfold beforeLock
  rw [Fast.sendPreRow_fields]
  dsimp only
  rw [Fast.castVote_fields]
  dsimp only
  unfold Node.preCast
  rw [Fast.sendInput_fields]
  dsimp only
  rw [Node.fixed, Fast.fix_fields]

theorem fastSend_bootTicks (nid : ℕ) (s : Node) :
    (s.fastSend nid).1.fast.bootTicks =
      if (s.proposal.isSome && decide (s.fast.bootTicks < 8)) || (((s.fastSend nid).1.fast.vote.isSome &&
          isQuorumB ((s.fastSend nid).1.fast.voters fun _ => true)) &&
          decide (s.fast.bootTicks < bootDelay)) then
        s.fast.bootTicks + 1
      else s.fast.bootTicks := by
  change (if _ then _ else _) = _
  rw [beforeLock_bootTicks nid s]
  rfl

theorem fastSend_bootTicks_mono (nid : ℕ) (s : Node) :
    s.fast.bootTicks ≤ (s.fastSend nid).1.fast.bootTicks := by
  rw [fastSend_bootTicks]
  split_ifs <;> omega

theorem fastSend_reportGate (nid : ℕ) (s : Node) (h : s.fast.ReportGate) :
    (s.fastSend nid).1.fast.ReportGate :=
  h.mono (fastSend_voted nid s) (by rw [(fastSend_fast nid s).2.1])

theorem fastSend_bootTicks_step (nid : ℕ) (s : Node) (h : s.fast.ReportGate) :
    min (s.fast.bootTicks + 1) bootDelay ≤ (s.fastSend nid).1.fast.bootTicks := by
  have hG := fastSend_reportGate nid s h
  rw [fastSend_bootTicks]
  have hboot : ((s.fastSend nid).1.fast.vote.isSome &&
      isQuorumB ((s.fastSend nid).1.fast.voters fun _ => true)) = true := by
    simp [Option.isSome_iff_ne_none, isQuorumB_eq, hG.1, hG.2]
  rw [hboot, Bool.true_and]
  by_cases hlt : s.fast.bootTicks < bootDelay
  · simp [hlt]
  · have h8 : ¬ s.fast.bootTicks < 8 := by unfold bootDelay at hlt; omega
    simp [hlt, h8]
    omega

theorem fastSend_pace_step (nid : ℕ) (s : Node) (hp : s.proposal.isSome = true) :
    min (s.fast.bootTicks + 1) 8 ≤ (s.fastSend nid).1.fast.bootTicks := by
  by_cases h : s.fast.bootTicks < 8
  · rw [fastSend_bootTicks]
    simp [hp, h]
  · have hm := fastSend_bootTicks_mono nid s
    omega

end Node
end Das
