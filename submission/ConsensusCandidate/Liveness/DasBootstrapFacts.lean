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
hint-backed row, or an EKR 0-byte stub row from a `isZeroStubRow` participant. -/
def VotePayload (src : ℕ) (p : ByteString) : Prop :=
  (∃ o, p = encodeVote o) ∨ (∃ b : Row, b.1.length ≤ participants.length ∧ p = encodeCast b) ∨
    (∃ (S : List ℕ) (v : ConsensusVal) (L : List ConsensusVal),
      S.length ≤ participants.length ∧ p = encodeCastOwn S v L) ∨
    (∃ (S : List ℕ) (c : ℕ) (isFinal : Bool) (body : RowBody),
      S.length ≤ participants.length ∧ nodesOfMask (maskOfNodes S) = S ∧
      p = encodeHintRow S c isFinal body) ∨
    (isZeroStubRow src = true ∧ p = [])

/-- A row is reported by a payload: the given one, an EKR 0-byte stub row, or a reference to the
early candidate values. -/
theorem Fast.castRow_votePayload (nid : ℕ) (r : Row) (dflt : ByteString) (F : Fast)
    (hlen : r.1.length ≤ participants.length) (hd : VotePayload nid dflt) :
    ∃ p ∈ (F.castRow nid r dflt).2, VotePayload nid p := by
  rcases (Fast.castRow_spec nid r dflt F).2 with
    ⟨-, hm⟩ | ⟨-, hekr, -, hm⟩ | ⟨L, -, -, -, hmk, -, -, hm⟩ | ⟨P, -, -, -, -, hmk, -, -, hm⟩
  · exact ⟨dflt, by rw [hm]; exact List.mem_singleton_self _, hd⟩
  · exact ⟨[], by rw [hm]; exact List.mem_singleton_self _,
      .inr (.inr (.inr (.inr ⟨isZeroStubRow_of_isEkrStub hekr, rfl⟩)))⟩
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
      (∃ v, participants.length < 4 ∧ proposal = some v ∧
        encodeVoteOwnFor nid ∈ (F.castVote nid proposal votes tro).2) ∨
      ∃ v, (F.castVote nid proposal votes tro).1.vote = some (some v) ∧ F.rowResent = false ∧
        F.voteTicks = 0 ∧ tro = false := by
  unfold castVote at hnew ⊢
  rw [hold] at hnew ⊢
  dsimp only at hnew ⊢
  split_ifs at hnew ⊢ with h1 h2 h3
  · exact .inl ⟨_, List.mem_singleton_self _, .inl ⟨_, rfl⟩⟩
  · cases minVal ((F.validInputs votes).map Prod.snd) with
    | none => exact .inl ⟨_, List.mem_singleton_self _, .inl ⟨_, rfl⟩⟩
    | some v =>
      dsimp only at hnew ⊢
      split_ifs at hnew ⊢ with hpn hown
      · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hpn
        exact .inr (.inr ⟨v, rfl, hpn.1.1.2, hpn.1.2, by simpa using h1⟩)
      · cases hp : proposal with
        | none => simp [hp] at hown
        | some pv =>
          simp only [hp, Bool.and_eq_true, decide_eq_true_eq] at hown
          exact .inr (.inl ⟨pv, hown.1, rfl, List.mem_singleton_self _⟩)
      · rcases Fast.voteMsg_spec v F with hm | ⟨k, hrs, ht, -, -⟩
        · exact .inl ⟨_, List.mem_singleton_self _, .inl ⟨_, hm⟩⟩
        · exact .inr (.inr ⟨v, rfl, hrs, ht, by simpa using h1⟩)
  · cases minVal ((F.validInputs votes).map Prod.snd) with
    | none => exact .inl ⟨_, List.mem_singleton_self _, .inl ⟨_, rfl⟩⟩
    | some v =>
      dsimp only at hnew ⊢
      split_ifs at hnew ⊢
      · refine .inl (Fast.castRow_votePayload _ _ _ _ ?_ (.inr (.inr (.inl ⟨_, v, _, ?_, rfl⟩)))) <;>
        · simp only [List.length_map]
          exact List.length_filterMap_le _ _
      · refine .inl (Fast.castRow_votePayload _ _ _ _ ?_ (.inr (.inl ⟨_, ?_, rfl⟩))) <;>
        · simp only [List.length_map]
          exact List.length_filterMap_le _ _
  · exact absurd hold hnew

namespace Node

omit [ConsensusCommittee] in
/-- Handling an input advertisement ensures either a full input or (when `4 ≤ participants.length`)
a 4-byte input prefix from its sender has been recorded. -/
theorem handleMsg_input (s : Node) (src : ℕ) (v : ConsensusVal) :
    (∃ w, (src, w) ∈ (s.handleMsg (src, encodeInputMsg participants.length src v)).fast.inMsgs) ∨
    (4 ≤ participants.length ∧
      ∃ pref, (src, pref) ∈ (s.handleMsg (src, encodeInputMsg participants.length src v)).fast.inPrefMsgs) := by
  have hfull : ∀ p, decodeInputMsg p = some v →
      ∃ w, (src, w) ∈ (s.handleMsg (src, p)).fast.inMsgs := fun p hp => by
    rw [handleMsg_decodeInputMsg s hp, Fast.recvInput_inMsgs]
    split_ifs with h
    · obtain ⟨⟨j, w⟩, he, hes⟩ := List.mem_map.1 ((inNats_iff _ _).1 h)
      dsimp only at hes
      subst j
      exact ⟨w, he⟩
    · exact ⟨v, List.mem_append_right _ (List.mem_singleton_self _)⟩
  unfold encodeInputMsg
  split_ifs with h4
  · unfold encodeInputPref
    dsimp only
    split_ifs
    · cases ConsensusValSerial.encode v with
      | nil => exact .inl (hfull _ (decodeInputMsg_encodeInput src v))
      | cons b0 r1 =>
        cases r1 with
        | nil => exact .inl (hfull _ (decodeInputMsg_encodeInput src v))
        | cons b1 r2 =>
          cases r2 with
          | nil => exact .inl (hfull _ (decodeInputMsg_encodeInput src v))
          | cons b2 r3 =>
            cases r3 with
            | nil => exact .inl (hfull _ (decodeInputMsg_encodeInput src v))
            | cons b3 r4 =>
              right
              refine ⟨of_decide_eq_true h4, ?_⟩
              rw [handleMsg_decodeInputPref s (by simp)]
              unfold Fast.recvInPref
              split_ifs with h
              · obtain ⟨⟨j, pf⟩, he, hes⟩ := List.mem_map.1 ((inNats_iff _ _).1 h)
                dsimp only at hes
                subst j
                exact ⟨pf, he⟩
              · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _)⟩
    · exact .inl (hfull _ (decodeInputMsg_encodeInput src v))
  · exact .inl (hfull _ (decodeInputMsg_encodeInput src v))

omit [ConsensusCommittee] in
/-- Handling the report of a vote ensures a vote from its sender has been recorded. -/
theorem handleMsg_votePayload (s : Node) (src : ℕ) {p : ByteString} (hp : VotePayload src p) :
    ∃ o, (src, o) ∈ (s.handleMsg (src, p)).fast.voteMsgs := by
  rcases hp with ⟨o, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨S, v, L, hS, rfl⟩ | ⟨S, c, isFinal, body, hS, hmk, rfl⟩ | ⟨hzs, rfl⟩
  · exact (handleMsg_vote_rec src s).1 o
  · exact (handleMsg_vote_rec src s).2.1 b hb
  · exact (handleMsg_vote_rec src s).2.2 S v L hS
  · exact handleMsg_hintRow_rec src s S c isFinal body hmk hS
  · have hzv : isZeroVoteOwn src = false ∧ src ≠ 1 := by
      unfold isZeroStubRow at hzs
      rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hzs
      rcases hzs with rfl | rfl <;> exact ⟨rfl, by decide⟩
    have hfm : (s.handleMsg (src, [])).fast.voteMsgs = (s.fast.recvVote src none).voteMsgs := by
      simp [Node.handleMsg, decodeActivated, Fast.recv, hzv.2, hzv.1, hzs]
    rw [hfm]
    unfold Fast.recvVote
    split_ifs with hm
    · obtain ⟨⟨a, o⟩, h1, h2⟩ := List.mem_map.1 ((inNats_iff _ _).1 hm)
      dsimp only at h2; subst h2; exact ⟨o, h1⟩
    · exact ⟨none, List.mem_append_right _ (List.mem_singleton_self _)⟩

/-- A node with a validated advertisement sends it on its next fast send. -/
theorem fastSend_inSent (nid : ℕ) (s : Node) (hp : s.advertisement ≠ none) :
    (s.fastSend nid).1.fast.inSent = true := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hp
  rw [(fastSend_sent nid s).1]
  cases h : (s.fixed nid).inSent <;> simp [Fast.sendInput, preCast, h, hv]

/-- An input flag that becomes true is justified by an emitted advertisement. -/
theorem fastSend_input_new (nid : ℕ) (s : Node)
    (hnew : (s.fastSend nid).1.fast.inSent = true) (hold : s.fast.inSent = false) :
    ∃ v, encodeInputMsg participants.length nid v ∈ (s.fastSend nid).2 := by
  have h' : (s.fixed nid).inSent = false := by
    unfold fixed
    rw [Fast.fix_fields]
    exact hold
  cases hp : s.advertisement with
  | none =>
    rw [(fastSend_sent nid s).1] at hnew
    simp [Fast.sendInput, preCast, h', hp] at hnew
  | some v =>
    refine ⟨v, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ ?_)))⟩
    change _ ∈ ((s.fixed nid).sendInput nid s.advertisement).2
    simp [Fast.sendInput, h', hp]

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
      (∃ v, participants.length < 4 ∧ s.proposal = some v ∧ (s.fastSend nid).1.fast.inSent = true ∧
        encodeVoteOwnFor nid ∈ (s.fastSend nid).2) ∨
      ∃ v, (s.fastSend nid).1.fast.vote = some (some v) ∧ s.fast.rowResent = false ∧
        s.fast.voteTicks = 0 ∧ (s.troOutputs.lookup 0).isSome = false := by
  have hfv := (fastSend_fast nid s).2.2.2.1
  rw [hfv] at hnew
  rcases Fast.castVote_report ((preCast_fields nid s).1.trans hold) hnew with ⟨p, hp, h⟩ | ⟨v, hlt4, hp, hvo⟩ |
    ⟨v, hv, hrs, ht, htro⟩
  rotate_right
  · exact .inr (.inr ⟨v, hfv.trans hv, (preCast_resent nid s).symm.trans hrs,
      (preCast_voteTicks nid s).symm.trans ht, htro⟩)
  · exact .inl ⟨p, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hp)), h⟩
  · refine .inr (.inl ⟨v, hlt4, (Node.ownReference_spec.1 hp).1, ?_,
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hvo))⟩)
    rw [(fastSend_sent nid s).1]
    unfold preCast Fast.sendInput
    cases hfi : (s.fixed nid).inSent <;> simp [hfi, Node.advertisement_of_ownReference hp]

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
    · exact hv src (some v) _
    · rfl
  have hvpn (src : ℕ) : (s.fast.recvVotePreNom src).bootTicks = s.fast.bootTicks := by
    unfold Fast.recvVotePreNom
    cases s.fast.preNomMsgs.find? fun e => decide (e.1 = src) with
    | none => rfl
    | some p => exact hv src (some p.2) s.fast
  unfold Node.handleMsg
  split
  · rfl
  · simp only [Fast.recv]
    split
    · split_ifs
      · exact hvpn _
      · exact hvo _
      · exact hv _ _ _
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
                    · exact (Fast.recvInPref_fields _ _ _).2.2.2.2.2.2.2.2.2.1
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
    · exact hv src (some v) _
    · rfl
  have hvpn (src : ℕ) : (s.fast.recvVotePreNom src).rowResent = s.fast.rowResent := by
    unfold Fast.recvVotePreNom
    cases s.fast.preNomMsgs.find? fun e => decide (e.1 = src) with
    | none => rfl
    | some p => exact hv src (some p.2) s.fast
  unfold Node.handleMsg
  split
  · rfl
  · simp only [Fast.recv]
    split
    · split_ifs
      · exact hvpn _
      · exact hvo _
      · exact hv _ _ _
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
                    · exact (Fast.recvInPref_fields _ _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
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
    · exact hv src (some v) _
    · rfl
  have hvpn (src : ℕ) : (s.fast.recvVotePreNom src).voteTicks = s.fast.voteTicks := by
    unfold Fast.recvVotePreNom
    cases s.fast.preNomMsgs.find? fun e => decide (e.1 = src) with
    | none => rfl
    | some p => exact hv src (some p.2) s.fast
  unfold Node.handleMsg
  split
  · rfl
  · simp only [Fast.recv]
    split
    · split_ifs
      · exact hvpn _
      · exact hvo _
      · exact hv _ _ _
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
                    · exact (Fast.recvInPref_fields _ _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                    · exact (Fast.recvHints_spec _ _ _ _).1.voteTicks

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
    encodeVote (some v) ∈ (s.fastSend nid).2 := by
  refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_right _ ?_))))
  change encodeVote (some v) ∈ (if (((s.troOutputs.lookup 0).isSome && !s.fast.rowResent) ||
    (s.fast.vote.isSome && decide (s.fast.voteTicks + 1 = voteResendDelay))) = true then
    (s.preHint nid).revote else [])
  rw [if_pos (by
    rcases hc with ⟨h1, h2⟩ | h
    · simp [h1, h2]
    · simp [hv, h])]
  exact Fast.revote_mem (fastSend_vote_mono hv)

end Node
end Das
