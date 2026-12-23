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

/-- The payloads that report the vote of `src`: a vote, a row, an own-input-omitted row, a
hint-backed row, or a canonical empty row from an `isZeroStubRow` participant. -/
def VotePayload (src : ℕ) (p : ByteString) : Prop :=
  (∃ o, p = encodeVote o) ∨ (∃ b : Row, b.1.length ≤ participants.length ∧ p = encodeCast b) ∨
    (∃ (S : List ℕ) (v : ConsensusVal) (L : List ConsensusVal),
      S.length ≤ participants.length ∧ p = encodeCastOwn S v L) ∨
    (∃ (S : List ℕ) (c : ℕ) (isFinal : Bool) (body : RowBody),
      S.length ≤ participants.length ∧ nodesOfMask (maskOfNodes S) = S ∧
      p = encodeHintRow src S c isFinal body) ∨
    (isZeroStubRow src = true ∧ 5 ≤ participants.length ∧ p = []) ∨
    (∃ v, p = markedPacket (encodeVote (some v)))

/-- A row is reported by a payload: the given one, a canonical empty row, or a reference to the
early candidate values. -/
theorem Fast.castRow_votePayload (nid : ℕ) (votes : List ConsensusVal) (r : Row) (dflt : ByteString) (F : Fast)
    (hlen : r.1.length ≤ participants.length) (hd : VotePayload nid dflt) :
    ∃ p ∈ (F.castRow nid votes r dflt).2, VotePayload nid p := by
  rcases (Fast.castRow_spec nid votes r dflt F).2 with
    ⟨-, hm⟩ | ⟨-, hzs, h5, -, -, hm⟩ | ⟨L, -, -, -, hmk, -, -, -, hm⟩ | ⟨P, -, -, -, -, hmk, -, -, hm⟩
  · exact ⟨dflt, by rw [hm]; exact List.mem_singleton_self _, hd⟩
  · exact ⟨[], by rw [hm]; exact List.mem_singleton_self _,
      .inr (.inr (.inr (.inr (.inl ⟨hzs, h5, rfl⟩))))⟩
  · exact ⟨_, by rw [hm]; exact List.mem_singleton_self _,
      .inr (.inr (.inr (.inl ⟨_, _, _, _, hlen, hmk, rfl⟩)))⟩
  · exact ⟨_, by rw [hm]; exact List.mem_singleton_self _,
      .inr (.inr (.inr (.inl ⟨_, _, _, _, hlen, hmk, rfl⟩)))⟩

/-- A new vote is reported by an outgoing message, either as a direct vote/row payload or as an
own-proposal vote (`encodeVoteOwnFor nid`) when `proposal = some v`. -/
theorem Fast.castVote_report {F : Fast} {nid : ℕ} {proposal : Option ConsensusVal}
    {votes : List ConsensusVal} {tro : Bool}
    (hold : F.vote = none) (hnew : (F.castVote nid proposal votes tro).1.vote ≠ none) :
    (∃ p ∈ (F.castVote nid proposal votes tro).2, VotePayload nid p) ∨
      (∃ v, proposal = some v ∧ F.inSent = true ∧ encodeVoteOwnFor nid ∈ (F.castVote nid proposal votes tro).2) ∨
      ∃ v, (F.castVote nid proposal votes tro).1.vote = some (some v) ∧ F.rowResent = false ∧
        F.voteTicks = 0 ∧ tro = false := by
  unfold castVote at hnew ⊢
  rw [hold] at hnew ⊢
  dsimp only at hnew ⊢
  split_ifs at hnew ⊢ with h1 h2
  · exact .inl ⟨_, List.mem_singleton_self _, .inl ⟨_, rfl⟩⟩
  · cases minVal ((F.slotChoices nid (F.validInputs votes)).map Prod.snd) with
    | none => exact .inl ⟨_, List.mem_singleton_self _, .inl ⟨_, rfl⟩⟩
    | some v =>
      dsimp only at hnew ⊢
      split_ifs at hnew ⊢ with hpn hown
      · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hpn
        exact .inr (.inr ⟨v, rfl, hpn.1.1.2, hpn.1.2, by simpa using h1⟩)
      · cases hp : proposal with
        | none => simp [hp] at hown
        | some pv =>
          simp only [hp, Bool.and_eq_true] at hown
          exact .inr (.inl ⟨pv, rfl, hown.1, List.mem_singleton_self _⟩)
      · rcases Fast.voteMsg_spec v F with hm | ⟨k, hrs, ht, -, -⟩
        · exact .inl ⟨_, List.mem_singleton_self _, .inl ⟨_, hm⟩⟩
        · exact .inr (.inr ⟨v, rfl, hrs, ht, by simpa using h1⟩)
  · cases hrt : F.rowTarget nid (F.validInputs votes) votes with
    | none => rw [hrt] at hnew; exact absurd hold hnew
    | some S =>
      rw [hrt] at hnew
      dsimp only at hnew ⊢
      have hSlen : S.length ≤ participants.length := (Fast.rowTarget_spec hrt).1
      cases minVal ((F.validInputs votes).map Prod.snd) with
      | none => exact .inl ⟨_, List.mem_singleton_self _, .inl ⟨_, rfl⟩⟩
      | some v =>
        dsimp only at hnew ⊢
        split_ifs at hnew ⊢
        · exact .inl (Fast.castRow_votePayload _ _ _ _ _ hSlen (.inr (.inr (.inl ⟨_, v, _, hSlen, rfl⟩))))
        · exact .inl (Fast.castRow_votePayload _ _ _ _ _ hSlen (.inr (.inl ⟨_, hSlen, rfl⟩)))

namespace Node

omit [ConsensusCommittee] in
/-- Handling an input ensures an input from its sender has been recorded. -/
theorem handleMsg_input (s : Node) (src : ℕ) (kv : ℕ × ConsensusVal) :
    ∃ w, (src, w) ∈ (s.handleMsg (src, encodeInput kv.1 kv.2)).fast.inMsgs := by
  obtain ⟨isFb, hmsg⟩ := handleMsg_decodeInputMsg s (decodeInputMsg_encodeInput kv.1 kv.2)
  rw [hmsg, (Fast.recvInputTag_eq_fields _ _ _ _).1, Fast.recvInput_inMsgs]
  split_ifs with h
  · obtain ⟨⟨j, w⟩, he, hes⟩ := List.mem_map.1 ((inNats_iff _ _).1 h)
    dsimp only at hes
    subst j
    exact ⟨w, he⟩
  · exact ⟨kv.2, List.mem_append_right _ (List.mem_singleton_self _)⟩

omit [ConsensusCommittee] in
/-- Handling the report of a vote ensures a vote from its sender has been recorded. -/
theorem handleMsg_votePayload (s : Node) (src : ℕ) {p : ByteString} (hp : VotePayload src p) :
    ∃ o, (src, o) ∈ (s.handleMsg (src, p)).fast.voteMsgs := by
  rcases hp with ⟨o, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨S, v, L, hS, rfl⟩ | ⟨S, c, isFinal, body, hS, hmk, rfl⟩ | ⟨hzs, h5, rfl⟩ | ⟨v, rfl⟩
  · exact (handleMsg_vote_rec src s).1 o
  · exact (handleMsg_vote_rec src s).2.1 b hb
  · exact (handleMsg_vote_rec src s).2.2 S v L hS
  · exact handleMsg_hintRow_rec src s S c isFinal body hmk hS
  · have hzv : isZeroVoteOwn src = false := by
      have he : src = 6 := by
        simpa only [isZeroStubRow, beq_iff_eq] using hzs
      subst he
      rfl
    have hpn : isZeroPreNom src = false := rfl
    simp only [Node.handleMsg, Node.ordinaryMsg, Fast.additional, Fast.readPositive, readMarked, symbolPacket, decodeActivated, Fast.recv, hpn, hzv, hzs, h5,
      decide_true, Bool.false_eq_true, ite_false, ite_true]
    have hsym : ([] : ByteString) ≠ [253, 23, 0] := by decide
    have hmark : ([] : ByteString) ≠ [253, 23, 1] := by decide
    simp only [hsym, hmark, List.take_nil, and_false, false_and, ite_false]
    change ∃ o, (src, o) ∈ (s.fast.recvVote src none).voteMsgs
    unfold Fast.recvVote
    split_ifs with h
    · obtain ⟨⟨j, o⟩, hm, hj⟩ := List.mem_map.1 ((inNats_iff _ _).1 h)
      dsimp only at hj; subst j; exact ⟨o, hm⟩
    · exact ⟨none, List.mem_append_right _ (List.mem_singleton_self _)⟩
  · have hread : s.fast.readPositive (src, markedPacket (encodeVote (some v))) = some v := by
      unfold Fast.readPositive
      rw [if_neg (by intro ⟨_, h, _⟩; cases h)]
      change (match readMarked (markedPacket (encodeVote (some v))) with | none => none | some q => _) = some v
      rw [readMarked_iff.2 rfl]; dsimp only
      simp only [markedPacket, List.drop_succ_cons, List.drop_zero]
      rw [decodeVoteSome_encodeVote_some]
    by_cases hin : inNats src (s.fast.voteMsgs.map Prod.fst) = true
    · obtain ⟨⟨j, o⟩, hm, hj⟩ := List.mem_map.1 ((inNats_iff _ _).1 hin)
      dsimp only at hj; subst j
      exact ⟨o, (Node.handleMsg_fast (src, markedPacket (encodeVote (some v))) s).2.2 hm⟩
    · refine ⟨some v, ?_⟩
      unfold Node.handleMsg Fast.additional
      rw [hread]
      simp [hin]

/-- The CRH pacing phase after a fast send is that set by `Fast.sendInput`. -/
theorem fastSend_crhPhase (nid : ℕ) (s : Node) :
    (s.fastSend nid).1.fast.crhPhase = (s.preCast nid).crhPhase := by
  unfold Node.fastSend
  dsimp only
  rw [Fast.sendPing_fields]
  dsimp only
  rw [Fast.castVote_fields]

/-- Once a node has started its input-pacing schedule (`inSent = true ∨ 1 ≤ crhPhase`), a fast send
preserves that invariant. -/
theorem fastSend_inStarted_mono {nid : ℕ} {s : Node}
    (h : s.fast.inSent = true ∨ 1 ≤ s.fast.crhPhase) :
    (s.fastSend nid).1.fast.inSent = true ∨ 1 ≤ (s.fastSend nid).1.fast.crhPhase := by
  rcases h with hins | hcp
  · exact .inl (fastSend_inSent_mono hins)
  · have hfix : (s.fixed nid).crhPhase = s.fast.crhPhase := by
      unfold fixed; rw [Fast.fix_fields]
    rw [(fastSend_sent nid s).1, fastSend_crhPhase]
    unfold preCast Fast.sendInput
    cases h1 : (s.fixed nid).inSent
    · simp only [Bool.false_eq_true, ite_false]
      cases s.advertisement with
      | none => exact .inr (by rw [hfix]; exact hcp)
      | some v =>
        dsimp only
        by_cases h73 : (participants.length == 7 && fullStateSize == 3) = true
        · simp only [h73, ite_true]
          cases s.proposal with
          | none =>
            right
            dsimp only
            rw [hfix]
            split_ifs <;> omega
          | some p =>
            dsimp only
            split_ifs
            · exact .inr le_rfl
            all_goals exact .inl rfl
        · simp only [h73]
          exact .inl rfl
    · simp only [ite_true]
      split_ifs
      · exact .inl rfl
      · exact .inl h1

/-- A node with a validated proposal starts its input-pacing schedule on its next fast send. -/
theorem fastSend_inStarted (nid : ℕ) (s : Node) {v : ConsensusVal}
    (hp : s.proposal = some v) (hv : v ∈ s.validVotes) :
    (s.fastSend nid).1.fast.inSent = true ∨ 1 ≤ (s.fastSend nid).1.fast.crhPhase := by
  have hadv : s.advertisement = some v := by simp [Node.advertisement, hp, hv]
  rw [(fastSend_sent nid s).1, fastSend_crhPhase]
  unfold preCast Fast.sendInput
  cases h1 : (s.fixed nid).inSent
  · simp only [Bool.false_eq_true, ite_false, hadv]
    by_cases h73 : (participants.length == 7 && fullStateSize == 3) = true
    · simp only [h73, ite_true, hp]
      split_ifs
      · exact .inr le_rfl
      all_goals exact .inl rfl
    · simp only [h73, ite_false]
      exact .inl rfl
  · simp only [ite_true]
    split_ifs
    · exact .inl rfl
    · exact .inl h1

/-- A node with a validated proposal that has already started its input-pacing schedule sends its
input on its next fast send. -/
theorem fastSend_inSent_of_inStarted (nid : ℕ) (s : Node) {v : ConsensusVal}
    (hp : s.proposal = some v) (hv : v ∈ s.validVotes)
    (hstart : s.fast.inSent = true ∨ 1 ≤ s.fast.crhPhase) :
    (s.fastSend nid).1.fast.inSent = true := by
  rcases hstart with hins | hcp
  · exact fastSend_inSent_mono hins
  · have hadv : s.advertisement = some v := by simp [Node.advertisement, hp, hv]
    have hfix : (s.fixed nid).crhPhase = s.fast.crhPhase := by
      unfold fixed; rw [Fast.fix_fields]
    rw [(fastSend_sent nid s).1]
    unfold preCast Fast.sendInput
    cases h1 : (s.fixed nid).inSent
    · simp only [Bool.false_eq_true, ite_false, hadv]
      by_cases h73 : (participants.length == 7 && fullStateSize == 3) = true
      · simp only [h73, ite_true, hp]
        split_ifs with h5
        · have h0 : (s.fixed nid).crhPhase = 0 := beq_iff_eq.1 (Bool.and_eq_true_iff.mp h5).1
          omega
        all_goals rfl
      · simp only [h73, ite_false]; rfl
    · simp only [ite_true]
      split_ifs
      · rfl
      · exact h1

/-- An input flag that becomes true is justified by an emitted advertisement. -/
theorem fastSend_input_new (nid : ℕ) (s : Node)
    (hnew : (s.fastSend nid).1.fast.inSent = true) (hold : s.fast.inSent = false) :
    ∃ kv : ℕ × ConsensusVal, encodeInput kv.1 kv.2 ∈ (s.fastSend nid).2 := by
  have h' : (s.fixed nid).inSent = false := by
    unfold fixed
    rw [Fast.fix_fields]
    exact hold
  rw [(fastSend_sent nid s).1] at hnew
  have hmem : ∀ p, p ∈ ((s.fixed nid).sendInput nid s.proposal s.validVotes s.advertisement).2 →
      p ∈ (s.fastSend nid).2 := fun p hp =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ hp)))
  unfold preCast Fast.sendInput at hnew
  simp only [h', Bool.false_eq_true, ite_false] at hnew
  cases hadv : s.advertisement with
  | none =>
    rw [hadv] at hnew
    exact absurd hnew (by simp [h'])
  | some v =>
    rw [hadv] at hnew
    dsimp only at hnew
    by_cases h73 : (participants.length == 7 && fullStateSize == 3) = true
    · simp only [h73, ite_true] at hnew
      cases hp : s.proposal with
      | none =>
        rw [hp] at hnew
        exact absurd hnew (by simp [h'])
      | some p =>
        rw [hp] at hnew
        dsimp only at hnew
        split_ifs at hnew with hcp
        all_goals
          refine ⟨(slotCode nid s.validVotes p, v), hmem _ ?_⟩
          simp only [Fast.sendInput, h', Bool.false_eq_true, ite_false, hadv, h73,
            ite_true, hp, hcp]
          exact List.mem_singleton_self _
    · simp only [h73] at hnew
      refine ⟨(2 * nid + 1, v), hmem _ ?_⟩
      simp [Fast.sendInput, h', hadv, h73]

/-- A cast vote remains present after a fast send. -/
theorem fastSend_voted (nid : ℕ) (s : Node) (h : s.fast.vote ≠ none) :
    (s.fastSend nid).1.fast.vote ≠ none := by
  obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 h
  rw [fastSend_vote_mono ho]
  simp

/-- A new vote is reported by a message of the fast send (either a direct `VotePayload` or an
own-proposal vote `encodeVoteOwnFor nid` with `inSent = true`). -/
theorem fastSend_vote_report (nid : ℕ) (s : Node)
    (hnew : (s.fastSend nid).1.fast.vote ≠ none) (hold : s.fast.vote = none) :
    (∃ p ∈ (s.fastSend nid).2, VotePayload nid p) ∨
      (∃ v, s.proposal = some v ∧ (s.fastSend nid).1.fast.inSent = true ∧
        encodeVoteOwnFor nid ∈ (s.fastSend nid).2) ∨
      ∃ v, (s.fastSend nid).1.fast.vote = some (some v) ∧ s.fast.rowResent = false ∧
        s.fast.voteTicks = 0 ∧ (s.troOutputs.lookup 0).isSome = false := by
  by_cases hr : s.replacing (s.fastSend nid).1.fast = true
  · obtain ⟨v, hv, -, h⟩ := replacing_spec hr
    exact .inr (.inr ⟨v, hv, h⟩)
  by_cases hm : ∃ v, (s.fastSend nid).1.fast.vote = some (some v) ∧
      isVoteFor v (s.fastSend nid).1.fast.endorsements.mark = true
  · obtain ⟨v, hv, hmv⟩ := hm
    refine .inl ⟨markedPacket (encodeVote (some v)), ?_, .inr (.inr (.inr (.inr (.inr ⟨v, rfl⟩))))⟩
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_append_left _ ?_))))
    change markedPacket (encodeVote (some v)) ∈ s.firstPackets nid (s.fastSend nid).1.fast _
    rw [firstPackets, if_neg hr, if_pos (by simp [hold]), hv]; dsimp only; rw [if_pos hmv]
    exact List.mem_singleton_self _
  have hnm : ∀ v, (s.fastSend nid).1.fast.vote = some (some v) →
      isVoteFor v (s.fastSend nid).1.fast.endorsements.mark ≠ true :=
    fun v hv hmv => hm ⟨v, hv, hmv⟩
  have hfv := (fastSend_fast nid s).2.2.2.1
  rw [hfv] at hnew
  rcases Fast.castVote_report ((preCast_fields nid s).1.trans hold) hnew with ⟨p, hp, h⟩ | ⟨v, hp, hins, hvo⟩ |
    ⟨v, hv, hrs, ht, htro⟩
  rotate_right
  · exact .inr (.inr ⟨v, hfv.trans hv, (preCast_resent nid s).symm.trans hrs,
      (preCast_voteTicks nid s).symm.trans ht, htro⟩)
  · exact .inl ⟨p, original_mem hr hnm hp, h⟩
  · refine .inr (.inl ⟨v, (Node.ownReference_spec.1 hp).1, ?_,
      original_mem hr hnm hvo⟩)
    rw [(fastSend_sent nid s).1]
    exact hins

/-- A node that has voted keeps its row, or the absence of one, at a fast send. -/
theorem fastSend_row_voted (nid : ℕ) (s : Node) (hv : s.fast.vote ≠ none) :
    (s.fastSend nid).1.fast.grp.row = s.fast.grp.row := by
  obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 hv
  rw [(fastSend_fast nid s).2.2.2.2, ← (preCast_fields nid s).2.2.1]
  simp only [Fast.castVote, (preCast_fields nid s).1.trans ho]

/-- Message reception keeps the row of the node. -/
theorem handleMsg_row (msg : Message) (s : Node) :
    (s.handleMsg msg).fast.grp.row = s.fast.grp.row :=
  (handleMsg_grp_own msg s).1

omit [ConsensusCommittee] in
theorem handleMsg_bootTicks (msg : Message) (s : Node) :
    (s.handleMsg msg).fast.bootTicks = s.fast.bootTicks := by
  have hv (src : ℕ) (o : Option ConsensusVal) (F : Fast) :
      (F.recvVote src o).bootTicks = F.bootTicks := by
    unfold Fast.recvVote
    split_ifs <;> rfl
  have ho (src : ℕ) (b : FullRow) :
      (s.fast.recvOwnRow src b).bootTicks = s.fast.bootTicks := by
    unfold Fast.recvOwnRow
    exact hv src none s.fast
  have hvo (src : ℕ) :
      (s.fast.recvVoteOwn src).bootTicks = s.fast.bootTicks := by
    unfold Fast.recvVoteOwn
    dsimp only
    have h1 : (if inNats src s.fast.voteOwnMsgs then s.fast
        else { s.fast with voteOwnMsgs := s.fast.voteOwnMsgs ++ [src] }).bootTicks = s.fast.bootTicks := by
      split_ifs <;> rfl
    cases (if inNats src s.fast.voteOwnMsgs then s.fast
        else { s.fast with voteOwnMsgs := s.fast.voteOwnMsgs ++ [src] }).inMsgs.find?
        fun m => decide (m.1 = src) with
    | none => exact h1
    | some p => exact (hv src (some p.2) _).trans h1
  have hi (src : ℕ) (v : ConsensusVal) :
      (s.fast.recvInput src v).bootTicks = s.fast.bootTicks := by
    unfold Fast.recvInput
    dsimp only
    split_ifs
    · rfl
    · rfl
    · exact hv src (some v) _
    · rfl
  have hvpn (src : ℕ) : (s.fast.recvVotePreNom src).bootTicks = s.fast.bootTicks := by
    unfold Fast.recvVotePreNom
    cases s.fast.preNomMsgs.find? fun e => decide (e.1 = src) with
    | none => rfl
    | some p => exact hv src (some p.2) s.fast
  unfold Node.handleMsg Node.ordinaryMsg
  split
  · rfl
  · simp only [Fast.recv]
    split
    · split_ifs
      · exact hvpn _
      · exact hvo _
      · exact hv _ _ _
      · rfl
      · rfl
    · split
      · split
        · split
          · exact hi _ _
          · rfl
        · rfl
        · exact hv _ _ _
        · split
          · exact hv _ _ _
          · rfl
        · rfl
        · split
          · exact hv _ _ _
          · split
            · rfl
            · split
              · rfl
              · exact (Fast.recvHints_spec _ _ _ _).1.bootTicks
      · split
        · exact hv _ _ _
        · split
          · exact hvo _
          · split
            · exact hv _ _ _
            · split
              · exact ho _ _
              · split
                · rfl
                · split
                  · rfl
                  · split_ifs
                    · rfl
                    · split
                      · unfold Fast.recvInputTag; dsimp only; split_ifs <;> exact hi _ _
                      · rfl
                    · exact (Fast.recvHints_spec _ _ _ _).1.bootTicks

omit [ConsensusCommittee] in
theorem handleMsg_rowResent (msg : Message) (s : Node) :
    (s.handleMsg msg).fast.rowResent = s.fast.rowResent := by
  have hv (src : ℕ) (o : Option ConsensusVal) (F : Fast) :
      (F.recvVote src o).rowResent = F.rowResent := by
    unfold Fast.recvVote
    split_ifs <;> rfl
  have ho (src : ℕ) (b : FullRow) :
      (s.fast.recvOwnRow src b).rowResent = s.fast.rowResent := by
    unfold Fast.recvOwnRow
    exact hv src none s.fast
  have hvo (src : ℕ) :
      (s.fast.recvVoteOwn src).rowResent = s.fast.rowResent := by
    unfold Fast.recvVoteOwn
    dsimp only
    have h1 : (if inNats src s.fast.voteOwnMsgs then s.fast
        else { s.fast with voteOwnMsgs := s.fast.voteOwnMsgs ++ [src] }).rowResent = s.fast.rowResent := by
      split_ifs <;> rfl
    cases (if inNats src s.fast.voteOwnMsgs then s.fast
        else { s.fast with voteOwnMsgs := s.fast.voteOwnMsgs ++ [src] }).inMsgs.find?
        fun m => decide (m.1 = src) with
    | none => exact h1
    | some p => exact (hv src (some p.2) _).trans h1
  have hi (src : ℕ) (v : ConsensusVal) :
      (s.fast.recvInput src v).rowResent = s.fast.rowResent := by
    unfold Fast.recvInput
    dsimp only
    split_ifs
    · rfl
    · rfl
    · exact hv src (some v) _
    · rfl
  have hvpn (src : ℕ) : (s.fast.recvVotePreNom src).rowResent = s.fast.rowResent := by
    unfold Fast.recvVotePreNom
    cases s.fast.preNomMsgs.find? fun e => decide (e.1 = src) with
    | none => rfl
    | some p => exact hv src (some p.2) s.fast
  unfold Node.handleMsg Node.ordinaryMsg
  split
  · rfl
  · simp only [Fast.recv]
    split
    · split_ifs
      · exact hvpn _
      · exact hvo _
      · exact hv _ _ _
      · rfl
      · rfl
    · split
      · split
        · split
          · exact hi _ _
          · rfl
        · rfl
        · exact hv _ _ _
        · split
          · exact hv _ _ _
          · rfl
        · rfl
        · split
          · exact hv _ _ _
          · split
            · rfl
            · split
              · rfl
              · exact (Fast.recvHints_spec _ _ _ _).1.rowResent
      · split
        · exact hv _ _ _
        · split
          · exact hvo _
          · split
            · exact hv _ _ _
            · split
              · exact ho _ _
              · split
                · rfl
                · split
                  · rfl
                  · split_ifs
                    · rfl
                    · split
                      · unfold Fast.recvInputTag; dsimp only; split_ifs <;> exact hi _ _
                      · rfl
                    · exact (Fast.recvHints_spec _ _ _ _).1.rowResent

omit [ConsensusCommittee] in
theorem handleMsg_voteTicks (msg : Message) (s : Node) :
    (s.handleMsg msg).fast.voteTicks = s.fast.voteTicks := by
  have hv (src : ℕ) (o : Option ConsensusVal) (F : Fast) :
      (F.recvVote src o).voteTicks = F.voteTicks := by
    unfold Fast.recvVote
    split_ifs <;> rfl
  have ho (src : ℕ) (b : FullRow) :
      (s.fast.recvOwnRow src b).voteTicks = s.fast.voteTicks := by
    unfold Fast.recvOwnRow
    exact hv src none s.fast
  have hvo (src : ℕ) :
      (s.fast.recvVoteOwn src).voteTicks = s.fast.voteTicks := by
    unfold Fast.recvVoteOwn
    dsimp only
    have h1 : (if inNats src s.fast.voteOwnMsgs then s.fast
        else { s.fast with voteOwnMsgs := s.fast.voteOwnMsgs ++ [src] }).voteTicks = s.fast.voteTicks := by
      split_ifs <;> rfl
    cases (if inNats src s.fast.voteOwnMsgs then s.fast
        else { s.fast with voteOwnMsgs := s.fast.voteOwnMsgs ++ [src] }).inMsgs.find?
        fun m => decide (m.1 = src) with
    | none => exact h1
    | some p => exact (hv src (some p.2) _).trans h1
  have hi (src : ℕ) (v : ConsensusVal) :
      (s.fast.recvInput src v).voteTicks = s.fast.voteTicks := by
    unfold Fast.recvInput
    dsimp only
    split_ifs
    · rfl
    · rfl
    · exact hv src (some v) _
    · rfl
  have hvpn (src : ℕ) : (s.fast.recvVotePreNom src).voteTicks = s.fast.voteTicks := by
    unfold Fast.recvVotePreNom
    cases s.fast.preNomMsgs.find? fun e => decide (e.1 = src) with
    | none => rfl
    | some p => exact hv src (some p.2) s.fast
  unfold Node.handleMsg Node.ordinaryMsg
  split
  · rfl
  · simp only [Fast.recv]
    split
    · split_ifs
      · exact hvpn _
      · exact hvo _
      · exact hv _ _ _
      · rfl
      · rfl
    · split
      · split
        · split
          · exact hi _ _
          · rfl
        · rfl
        · exact hv _ _ _
        · split
          · exact hv _ _ _
          · rfl
        · rfl
        · split
          · exact hv _ _ _
          · split
            · rfl
            · split
              · rfl
              · exact (Fast.recvHints_spec _ _ _ _).1.voteTicks
      · split
        · exact hv _ _ _
        · split
          · exact hvo _
          · split
            · exact hv _ _ _
            · split
              · exact ho _ _
              · split
                · rfl
                · split
                  · rfl
                  · split_ifs
                    · rfl
                    · split
                      · unfold Fast.recvInputTag; dsimp only; split_ifs <;> exact hi _ _
                      · rfl
                    · exact (Fast.recvHints_spec _ _ _ _).1.voteTicks

omit [ConsensusCommittee] in
theorem handleMsg_crhPhase (msg : Message) (s : Node) :
    (s.handleMsg msg).fast.crhPhase = s.fast.crhPhase := by
  have hv (src : ℕ) (o : Option ConsensusVal) (F : Fast) :
      (F.recvVote src o).crhPhase = F.crhPhase := by
    unfold Fast.recvVote
    split_ifs <;> rfl
  have hres (src : ℕ) (F : Fast) : (F.resolveHintRow src).crhPhase = F.crhPhase := by
    unfold Fast.resolveHintRow
    cases F.hintRowMsgs.find? _ with
    | none => rfl
    | some m =>
      dsimp only
      cases m.2.2.1 with
      | none =>
        dsimp only
        cases F.hintFinalMsgs.find? _ <;> rfl
      | some c =>
        dsimp only
        cases F.hintMsgs.find? _ <;> rfl
  have hhints (n src : ℕ) (p : ByteString) (F : Fast) :
      (F.recvHints n src p).crhPhase = F.crhPhase := by
    unfold Fast.recvHints
    cases decodeHint p with
    | some h =>
      dsimp only
      unfold Fast.recvHint
      dsimp only
      have h0 : (if h.2.1 = 0 then (if inNats src F.hint0Recv then F else { F with hint0Recv := F.hint0Recv ++ [src] })
          else (if inNats src F.hint1Recv then F else { F with hint1Recv := F.hint1Recv ++ [src] })).crhPhase = F.crhPhase := by
        split_ifs <;> rfl
      generalize hF0 : (if h.2.1 = 0 then (if inNats src F.hint0Recv then F else { F with hint0Recv := F.hint0Recv ++ [src] })
          else (if inNats src F.hint1Recv then F else { F with hint1Recv := F.hint1Recv ++ [src] })) = F0 at h0 ⊢
      cases F0.hintBase src h.2.1 with
      | none => exact h0
      | some L =>
        dsimp only
        rw [hres]
        split_ifs
        · unfold Fast.addHintFinal; split_ifs <;> exact h0
        · exact h0
    | none =>
      dsimp only
      split
      · unfold Fast.recvHintRow
        rw [hres]
        unfold Fast.noteHintRow
        split_ifs <;> exact hv _ _ _
      · split
        · unfold Fast.recvHintVote
          cases F.hintMsgs.findSome? _ with
          | none => rfl
          | some v => exact hv _ _ _
        · split
          · unfold Fast.recvPreNom; split_ifs <;> rfl
          · split
            · unfold Fast.recvPreNomHint
              cases F.hintMsgs.findSome? _ with
              | none => rfl
              | some v => unfold Fast.recvPreNom; split_ifs <;> rfl
            · rfl
  have ho (src : ℕ) (b : FullRow) :
      (s.fast.recvOwnRow src b).crhPhase = s.fast.crhPhase := by
    unfold Fast.recvOwnRow
    exact hv src none s.fast
  have hvo (src : ℕ) :
      (s.fast.recvVoteOwn src).crhPhase = s.fast.crhPhase := by
    unfold Fast.recvVoteOwn
    dsimp only
    have h1 : (if inNats src s.fast.voteOwnMsgs then s.fast
        else { s.fast with voteOwnMsgs := s.fast.voteOwnMsgs ++ [src] }).crhPhase = s.fast.crhPhase := by
      split_ifs <;> rfl
    cases (if inNats src s.fast.voteOwnMsgs then s.fast
        else { s.fast with voteOwnMsgs := s.fast.voteOwnMsgs ++ [src] }).inMsgs.find?
        fun m => decide (m.1 = src) with
    | none => exact h1
    | some p => exact (hv src (some p.2) _).trans h1
  have hi (src : ℕ) (v : ConsensusVal) :
      (s.fast.recvInput src v).crhPhase = s.fast.crhPhase := by
    unfold Fast.recvInput
    dsimp only
    split_ifs
    · rfl
    · rfl
    · exact hv src (some v) _
    · rfl
  have hvpn (src : ℕ) : (s.fast.recvVotePreNom src).crhPhase = s.fast.crhPhase := by
    unfold Fast.recvVotePreNom
    cases s.fast.preNomMsgs.find? fun e => decide (e.1 = src) with
    | none => rfl
    | some p => exact hv src (some p.2) s.fast
  unfold Node.handleMsg Node.ordinaryMsg
  split
  · rfl
  · simp only [Fast.recv]
    split
    · split_ifs
      · exact hvpn _
      · exact hvo _
      · exact hv _ _ _
      · rfl
      · rfl
    · split
      · split
        · split
          · exact hi _ _
          · rfl
        · rfl
        · exact hv _ _ _
        · split
          · exact hv _ _ _
          · rfl
        · rfl
        · split
          · exact hv _ _ _
          · split
            · rfl
            · split
              · rfl
              · exact hhints _ _ _ _
      · split
        · exact hv _ _ _
        · split
          · exact hvo _
          · split
            · exact hv _ _ _
            · split
              · exact ho _ _
              · split
                · rfl
                · split
                  · rfl
                  · split_ifs
                    · rfl
                    · split
                      · unfold Fast.recvInputTag; dsimp only; split_ifs <;> exact hi _ _
                      · rfl
                    · exact hhints _ _ _ _

private abbrev beforeLock (nid : ℕ) (s : Node) : Fast :=
  (Fast.sendPing s.validVotes ((s.preCast nid).castVote nid s.ownReference s.validVotes
    (s.troOutputs.lookup 0).isSome).1).1

private theorem beforeLock_bootTicks (nid : ℕ) (s : Node) :
    (beforeLock nid s).bootTicks = s.fast.bootTicks := by
  unfold beforeLock
  rw [Fast.sendPing_fields]
  dsimp only
  rw [Fast.castVote_fields]
  dsimp only
  unfold Node.preCast
  rw [Fast.sendInput_fields]
  dsimp only
  rw [Node.fixed, Fast.fix_fields]

theorem fastSend_bootTicks (nid : ℕ) (s : Node) :
    (s.fastSend nid).1.fast.bootTicks =
      if ((s.fastSend nid).1.fast.vote.isSome &&
          isQuorumB ((s.fastSend nid).1.fast.voters fun _ => true)) &&
          decide (s.fast.bootTicks < bootDelay) then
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
  split_ifs with hlt
  · have := of_decide_eq_true hlt
    omega
  · have : ¬ s.fast.bootTicks < bootDelay := fun hc => hlt (decide_eq_true hc)
    omega

theorem fastSend_voteTicks (nid : ℕ) (s : Node) :
    (s.fastSend nid).1.fast.voteTicks =
      if s.fast.vote.isSome && decide (s.fast.voteTicks < voteResendDelay) then s.fast.voteTicks + 1
      else s.fast.voteTicks := rfl

theorem fastSend_voteTicks_mono (nid : ℕ) (s : Node) :
    s.fast.voteTicks ≤ (s.fastSend nid).1.fast.voteTicks := by
  rw [fastSend_voteTicks]
  split_ifs <;> omega

/-- A node that has voted for a value sends its vote again in full at its first send on the fallback
path, and at the send that completes `voteResendDelay` sends since the vote. -/
theorem fastSend_revote (nid : ℕ) (s : Node) {v : ConsensusVal} (hv : s.fast.vote = some (some v))
    (hc : ((s.troOutputs.lookup 0).isSome = true ∧ s.fast.rowResent = false) ∨
      s.fast.voteTicks + 1 = voteResendDelay) :
    ∃ p ∈ (s.fastSend nid).2, VotePayload nid p := by
  let ready : Fast := { s.preHint nid with endorsements := s.nextEndorsements nid (s.preHint nid).vote }
  have hrv : ready.vote = some (some v) := fastSend_vote_mono hv
  have hmem : ready.revotePacket v ∈ (s.fastSend nid).2 := by
    refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _ ?_))))
    change ready.revotePacket v ∈ (if (((s.troOutputs.lookup 0).isSome && !s.fast.rowResent) ||
      (s.fast.vote.isSome && decide (s.fast.voteTicks + 1 = voteResendDelay))) = true then
      ready.revote else [])
    rw [if_pos (by
      rcases hc with ⟨h1, h2⟩ | h
      · simp [h1, h2]
      · simp [hv, h])]
    exact Fast.revote_mem hrv
  refine ⟨ready.revotePacket v, hmem, ?_⟩
  unfold Fast.revotePacket
  split_ifs
  · exact .inr (.inr (.inr (.inr (.inr ⟨v, rfl⟩))))
  · exact .inl ⟨some v, rfl⟩

end Node
end Das
