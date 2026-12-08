import ConsensusCandidate.Liveness.DasConverge

/-! Structural facts for the fast-path bootstrap, independently of RBC and TRO progress. -/

open Byzantine Semantics

namespace Das

variable [ConsensusInputConfig] [ConsensusValSerial]

namespace Fast

/-- Receiving a first input keeps old inputs and supplies an input from its sender. -/
theorem recvInput_bootstrap (src : ℕ) (v : ConsensusVal) (F : Fast) :
    F.inMsgs ⊆ (F.recvInput src v).inMsgs ∧
      ∃ w, (src, w) ∈ (F.recvInput src v).inMsgs := by
  unfold recvInput
  split_ifs with h
  · refine ⟨List.Subset.refl _, ?_⟩
    obtain ⟨⟨j, w⟩, he, hes⟩ := List.mem_map.1 ((inNats_iff _ _).1 h)
    dsimp only at hes
    subst j
    exact ⟨w, he⟩
  · exact ⟨List.subset_append_left _ _, v, List.mem_append_right _ (by simp)⟩

/-- Keeping only the first input preserves uniqueness of senders. -/
theorem recvInput_nodup (src : ℕ) (v : ConsensusVal) (F : Fast)
    (h : (F.inMsgs.map Prod.fst).Nodup) :
    ((F.recvInput src v).inMsgs.map Prod.fst).Nodup := by
  unfold recvInput
  split_ifs with hs
  · exact h
  · simp only [List.map_append, List.map_cons, List.map_nil, Prod.fst]
    exact List.nodup_append.2 ⟨h, List.nodup_singleton _,
      by simpa using fun a ha (he : a = src) => hs ((inNats_iff _ _).2 (he ▸ ha))⟩

/-- A send with a proposal records that its input has been sent. -/
theorem sendInput_inSent (F : Fast) {o : Option ConsensusVal} (ho : o ≠ none) :
    (F.sendInput o).1.inSent = true := by
  obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists'.1 ho
  cases h : F.inSent <;> simp [sendInput, h]

/-- A newly sent input is included in the outgoing messages. -/
theorem sendInput_emits (F : Fast) {v : ConsensusVal} (hs : F.inSent = false) :
    encodeInput v ∈ (F.sendInput (some v)).2 := by simp [sendInput, hs]

variable [ConsensusParticipant] [ConsensusCommittee]

/-- Valid inputs of a quorum and a flushed 1-byte FIFO barrier suffice to cast a vote. -/
theorem castVote_ready {F : Fast} {nid : ℕ} {votes : List ConsensusVal} {tro : Bool}
    (hr : F.ready votes = true) (hs : F.flushSent = true) (hf : F.flushed nid = true) :
    (F.castVote nid votes tro).1.vote ≠ none := by
  unfold castVote
  cases hv : F.vote with
  | some o => simp [hv]
  | none =>
    dsimp only
    by_cases h1 : tro = true
    · rw [if_pos h1]; simp
    · rw [if_neg h1]
      by_cases h2 : (decide ((F.validInputs votes).length = participants.length) ||
          (decide (6 ≤ participants.length) && decide ((F.validInputs votes).length + 1 = participants.length))) = true
      · rw [if_pos h2]; simp
      · rw [if_neg h2]
        have h3 : (F.ready votes &&
            (decide (F.inMsgs.length = participants.length) ||
              (F.flushSent && (F.flushed nid || F.headless)))) = true := by
          simp [hr, hs, hf]
        rw [if_pos h3]
        cases (F.validInputs votes).head? <;> simp

/-- Sending an early vote preserves a previously set `flushSent` flag. -/
theorem sendEarly_flush_mono (nid : ℕ) (proposal : Option ConsensusVal) (F : Fast) (votes : List ConsensusVal) (h : F.flushSent = true) :
    (F.sendEarly nid proposal votes).1.flushSent = true := by
  unfold sendEarly
  split_ifs
  · split
    · split
      · rfl
      · exact h
    · exact h
  · exact h

/-- A flush flag newly set by `sendEarly` is backed by an emitted `encodeEarly` or `encodeEarlySelf` message. -/
theorem sendEarly_flush_new (nid : ℕ) (proposal : Option ConsensusVal) (F : Fast) (votes : List ConsensusVal)
    (hnew : (F.sendEarly nid proposal votes).1.flushSent = true) (hold : F.flushSent = false) :
    (∃ v, encodeEarly v ∈ (F.sendEarly nid proposal votes).2) ∨
      (F.inSent = true ∧ encodeEarlySelf ∈ (F.sendEarly nid proposal votes).2) := by
  unfold sendEarly at hnew ⊢
  split_ifs at hnew ⊢
  · cases hph : participants.head? with
    | none => rw [hph] at hnew; rw [hold] at hnew; cases hnew
    | some leader =>
      rw [hph] at hnew
      dsimp only at hnew ⊢
      cases hf : F.inMsgs.find? (fun m => decide (m.1 = leader) && isValid votes m.2) with
      | none => rw [hf] at hnew; rw [hold] at hnew; cases hnew
      | some m =>
        rw [hf] at hnew
        dsimp only
        by_cases hs : (F.inSent && decide (leader = nid) &&
            proposal.any (fun p => bytesEqual (ConsensusValSerial.encode p) (ConsensusValSerial.encode m.2))) = true
        · rw [if_pos hs]
          exact .inr ⟨(Bool.and_eq_true _ _ ▸ (Bool.and_eq_true _ _ ▸ hs).1).1, List.mem_singleton_self _⟩
        · rw [if_neg hs]
          exact .inl ⟨m.2, List.mem_singleton_self _⟩
  · rw [hold] at hnew; cases hnew

/-- An early vote newly set by `sendEarly` is backed by an emitted `encodeEarly` or `encodeEarlySelf` message. -/
theorem sendEarly_new (nid : ℕ) (proposal : Option ConsensusVal) (F : Fast) (votes : List ConsensusVal) {v : ConsensusVal}
    (hnew : (F.sendEarly nid proposal votes).1.early = some v) (hold : F.early = none) :
    encodeEarly v ∈ (F.sendEarly nid proposal votes).2 ∨
      (F.inSent = true ∧ encodeEarlySelf ∈ (F.sendEarly nid proposal votes).2) := by
  unfold sendEarly at hnew ⊢
  split_ifs at hnew ⊢
  · cases hph : participants.head? with
    | none => rw [hph] at hnew; rw [hold] at hnew; cases hnew
    | some leader =>
      rw [hph] at hnew
      dsimp only at hnew ⊢
      cases hf : F.inMsgs.find? (fun m => decide (m.1 = leader) && isValid votes m.2) with
      | none => rw [hf] at hnew; rw [hold] at hnew; cases hnew
      | some m =>
        rw [hf] at hnew
        dsimp only at hnew ⊢
        cases Option.some.inj hnew
        by_cases hs : (F.inSent && decide (leader = nid) &&
            proposal.any (fun p => bytesEqual (ConsensusValSerial.encode p) (ConsensusValSerial.encode m.2))) = true
        · rw [if_pos hs]
          exact .inr ⟨(Bool.and_eq_true _ _ ▸ (Bool.and_eq_true _ _ ▸ hs).1).1, List.mem_singleton_self _⟩
        · rw [if_neg hs]
          exact .inl (List.mem_singleton_self _)
  · rw [hold] at hnew; cases hnew

/-- Sending the flush preserves a previously set `flushSent` flag. -/
theorem sendFlush_mono (F : Fast) (votes : List ConsensusVal) (h : F.flushSent = true) :
    (F.sendFlush votes).1.flushSent = true := by
  simp [sendFlush, h]

/-- With the valid inputs of a quorum, a node has either already voted or sent its 1-byte flush after a send. -/
theorem sendFlush_ready (F : Fast) (votes : List ConsensusVal)
    (hnil : ¬ IsQuorum []) (hr : F.ready votes = true) :
    F.vote ≠ none ∨ (F.sendFlush votes).1.flushSent = true := by
  cases hv : F.vote with
  | some o => exact .inl (by simp)
  | none =>
    right
    cases hs : F.flushSent
    · unfold sendFlush
      simp [hs, hr, hv]
    · exact sendFlush_mono F votes hs

/-- A newly set `flushSent` flag is backed by an emitted `encodeFlush` message. -/
theorem sendFlush_new (F : Fast) (votes : List ConsensusVal)
    (hnew : (F.sendFlush votes).1.flushSent = true) (hold : F.flushSent = false) :
    encodeFlush ∈ (F.sendFlush votes).2 := by
  unfold sendFlush at hnew ⊢
  split_ifs at hnew ⊢ with h
  · exact List.mem_singleton_self _
  · rw [hold] at hnew
    cases hnew

end Fast

variable [ConsensusParticipant] [ConsensusCommittee]

namespace Node

/-- Message reception preserves sent flags and expands the received input and flush lists. -/
theorem handleMsg_bootstrap (msg : Message) (s : Node) :
    (s.handleMsg msg).fast.inSent = s.fast.inSent ∧
    (s.handleMsg msg).fast.flushSent = s.fast.flushSent ∧
    s.fast.inMsgs ⊆ (s.handleMsg msg).fast.inMsgs ∧
    s.fast.flushMsgs ⊆ (s.handleMsg msg).fast.flushMsgs := by
  have hRC : ∀ (src : ℕ) (F : Fast),
      (F.resolveConfirm src).inSent = F.inSent ∧
      (F.resolveConfirm src).flushSent = F.flushSent ∧
      (F.resolveConfirm src).inMsgs = F.inMsgs ∧
      (F.resolveConfirm src).flushMsgs = F.flushMsgs := fun src F => by
    unfold Fast.resolveConfirm
    split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have hV : ∀ (src : ℕ) (o : Option ConsensusVal) (F : Fast),
      (F.recvVote src o).inSent = F.inSent ∧
      (F.recvVote src o).flushSent = F.flushSent ∧
      (F.recvVote src o).inMsgs = F.inMsgs ∧
      (F.recvVote src o).flushMsgs = F.flushMsgs := fun src o F => by
    unfold Fast.recvVote; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have hRVE : ∀ (src : ℕ) (F : Fast),
      (F.resolveVoteEarly src).inSent = F.inSent ∧
      (F.resolveVoteEarly src).flushSent = F.flushSent ∧
      (F.resolveVoteEarly src).inMsgs = F.inMsgs ∧
      (F.resolveVoteEarly src).flushMsgs = F.flushMsgs := fun src F => by
    unfold Fast.resolveVoteEarly
    cases F.earlyMsgs.find? (fun m => decide (m.1 = src)) with
    | none => exact ⟨rfl, rfl, rfl, rfl⟩
    | some p =>
      dsimp only
      set F1 : Fast := if inNats src F.voteEarlyMsgs then F.recvVote src (some p.2) else F
      have hF1 : F1.inSent = F.inSent ∧ F1.flushSent = F.flushSent ∧
          F1.inMsgs = F.inMsgs ∧ F1.flushMsgs = F.flushMsgs := by
        dsimp only [F1]
        split_ifs
        · exact hV src (some p.2) F
        · exact ⟨rfl, rfl, rfl, rfl⟩
      split
      · obtain ⟨r1, r2, r3, r4⟩ := hRC src _
        exact ⟨r1.trans hF1.1, r2.trans hF1.2.1, r3.trans hF1.2.2.1, r4.trans hF1.2.2.2⟩
      · exact hF1
  have hFl : ∀ (src : ℕ) (F : Fast),
      (F.recvFlush src).inSent = F.inSent ∧
      (F.recvFlush src).flushSent = F.flushSent ∧
      (F.recvFlush src).inMsgs = F.inMsgs ∧
      F.flushMsgs ⊆ (F.recvFlush src).flushMsgs := fun src F => by
    unfold Fast.recvFlush
    split_ifs
    · exact ⟨rfl, rfl, rfl, List.Subset.refl _⟩
    · exact ⟨rfl, rfl, rfl, List.subset_cons_self _ _⟩
  have hRE : ∀ (src : ℕ) (v : ConsensusVal) (F : Fast),
      (F.recvEarly src v).inSent = F.inSent ∧
      (F.recvEarly src v).flushSent = F.flushSent ∧
      (F.recvEarly src v).inMsgs = F.inMsgs ∧
      F.flushMsgs ⊆ (F.recvEarly src v).flushMsgs := fun src v F => by
    unfold Fast.recvEarly; dsimp only
    obtain ⟨f1, f2, f3, f4⟩ := hFl src F
    rw [(hRVE src _).1, (hRVE src _).2.1, (hRVE src _).2.2.1, (hRVE src _).2.2.2]
    split_ifs <;> exact ⟨f1, f2, f3, f4⟩
  have hRI : ∀ (src : ℕ) (F : Fast),
      (F.resolveInput src).inSent = F.inSent ∧
      (F.resolveInput src).flushSent = F.flushSent ∧
      (F.resolveInput src).inMsgs = F.inMsgs ∧
      F.flushMsgs ⊆ (F.resolveInput src).flushMsgs := fun src F => by
    unfold Fast.resolveInput
    cases F.inMsgs.find? (fun m => decide (m.1 = src)) with
    | none => exact ⟨rfl, rfl, rfl, List.Subset.refl _⟩
    | some p =>
      dsimp only
      set F1 : Fast := if inNats src F.earlySelfMsgs then F.recvEarly src p.2 else F
      have hF1 : F1.inSent = F.inSent ∧ F1.flushSent = F.flushSent ∧
          F1.inMsgs = F.inMsgs ∧ F.flushMsgs ⊆ F1.flushMsgs := by
        dsimp only [F1]
        split_ifs
        · exact hRE src p.2 F
        · exact ⟨rfl, rfl, rfl, List.Subset.refl _⟩
      split
      · obtain ⟨r1, r2, r3, r4⟩ := hRC src _
        exact ⟨r1.trans hF1.1, r2.trans hF1.2.1, r3.trans hF1.2.2.1, by rw [r4]; exact hF1.2.2.2⟩
      · exact hF1
  unfold handleMsg
  split
  · exact ⟨rfl, rfl, List.Subset.refl _, List.Subset.refl _⟩
  · simp only [Fast.recv]
    split
    · split
      · obtain ⟨r1, r2, r3, r4⟩ := hRI msg.1 (s.fast.recvInput msg.1 _)
        rw [r1, r2, r3]
        exact ⟨by unfold Fast.recvInput; split_ifs <;> rfl,
          by unfold Fast.recvInput; split_ifs <;> rfl,
          (Fast.recvInput_bootstrap _ _ _).1,
          List.Subset.trans (by unfold Fast.recvInput; split_ifs <;> exact List.Subset.refl _) r4⟩
      · exact ⟨rfl, rfl, List.Subset.refl _, List.Subset.refl _⟩
    · obtain ⟨f1, f2, f3, f4⟩ := hFl msg.1 s.fast
      exact ⟨f1, f2, f3 ▸ List.Subset.refl _, f4⟩
    · obtain ⟨v1, v2, v3, v4⟩ := hV msg.1 none s.fast
      exact ⟨v1, v2, v3 ▸ List.Subset.refl _, v4 ▸ List.Subset.refl _⟩
    · split
      · obtain ⟨v1, v2, v3, v4⟩ := hV msg.1 (some _) s.fast
        exact ⟨v1, v2, v3 ▸ List.Subset.refl _, v4 ▸ List.Subset.refl _⟩
      · exact ⟨rfl, rfl, List.Subset.refl _, List.Subset.refl _⟩
    · split
      · obtain ⟨r1, r2, r3, r4⟩ := hRC msg.1 { s.fast.recvVote msg.1 none with grp := s.fast.grp.recvBallot msg.1 _ }
        obtain ⟨v1, v2, v3, v4⟩ := hV msg.1 none s.fast
        exact ⟨r1.trans v1, r2.trans v2, (r3.trans v3) ▸ List.Subset.refl _,
          (r4.trans v4) ▸ List.Subset.refl _⟩
      · exact ⟨rfl, rfl, List.Subset.refl _, List.Subset.refl _⟩
    · exact ⟨rfl, rfl, List.Subset.refl _, List.Subset.refl _⟩
    · split <;> exact ⟨rfl, rfl, List.Subset.refl _, List.Subset.refl _⟩
    · obtain ⟨r1, r2, r3, r4⟩ := hRC msg.1 { s.fast with grp := s.fast.grp.recvConfirm msg.1 }
      exact ⟨r1, r2, by rw [r3], by rw [r4]⟩
    · split
      · obtain ⟨e1, e2, e3, e4⟩ := hRE msg.1 _ s.fast
        exact ⟨e1, e2, e3 ▸ List.Subset.refl _, e4⟩
      · exact ⟨rfl, rfl, List.Subset.refl _, List.Subset.refl _⟩
    · unfold Fast.recvVoteEarly; dsimp only
      rw [(hRVE msg.1 _).1, (hRVE msg.1 _).2.1, (hRVE msg.1 _).2.2.1, (hRVE msg.1 _).2.2.2]
      split_ifs <;> exact ⟨rfl, rfl, List.Subset.refl _, List.Subset.refl _⟩
    · obtain ⟨r1, r2, r3, r4⟩ := hRVE msg.1 { s.fast with lock := s.fast.lock.recvCandEarly msg.1 }
      exact ⟨r1, r2, by rw [r3], by rw [r4]⟩
    · obtain ⟨r1, r2, r3, r4⟩ := hRC msg.1 { s.fast with lock := s.fast.lock.recvCandBallot msg.1 }
      exact ⟨r1, r2, by rw [r3], by rw [r4]⟩
    · obtain ⟨r1, r2, r3, r4⟩ := hRI msg.1 ((s.fast.recvFlush msg.1).recvEarlySelf msg.1)
      obtain ⟨f1, f2, f3, f4⟩ := hFl msg.1 s.fast
      have hes : ((s.fast.recvFlush msg.1).recvEarlySelf msg.1).inSent = (s.fast.recvFlush msg.1).inSent ∧
          ((s.fast.recvFlush msg.1).recvEarlySelf msg.1).flushSent = (s.fast.recvFlush msg.1).flushSent ∧
          ((s.fast.recvFlush msg.1).recvEarlySelf msg.1).inMsgs = (s.fast.recvFlush msg.1).inMsgs ∧
          ((s.fast.recvFlush msg.1).recvEarlySelf msg.1).flushMsgs = (s.fast.recvFlush msg.1).flushMsgs := by
        unfold Fast.recvEarlySelf; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨r1.trans (hes.1.trans f1), r2.trans (hes.2.1.trans f2),
        (r3.trans (hes.2.2.1.trans f3)) ▸ List.Subset.refl _,
        List.Subset.trans f4 (hes.2.2.2 ▸ r4)⟩
    · obtain ⟨r1, r2, r3, r4⟩ := hRI msg.1 { s.fast with lock := s.fast.lock.recvCandSelf msg.1 }
      exact ⟨r1, r2, by rw [r3], r4⟩
    · obtain ⟨r1, r2, r3, r4⟩ := hRVE msg.1 { s.fast.recvDecEarly msg.1 with lock := s.fast.lock.recvCandEarly msg.1 }
      have hde : (s.fast.recvDecEarly msg.1).inSent = s.fast.inSent ∧
          (s.fast.recvDecEarly msg.1).flushSent = s.fast.flushSent ∧
          (s.fast.recvDecEarly msg.1).inMsgs = s.fast.inMsgs ∧
          (s.fast.recvDecEarly msg.1).flushMsgs = s.fast.flushMsgs := by
        unfold Fast.recvDecEarly; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨r1.trans hde.1, r2.trans hde.2.1, (r3.trans hde.2.2.1) ▸ List.Subset.refl _,
        (r4.trans hde.2.2.2) ▸ List.Subset.refl _⟩
    · split_ifs
      · obtain ⟨r1, r2, r3, r4⟩ := hRVE msg.1 _
        obtain ⟨v1, v2, v3, v4⟩ := hV msg.1 none s.fast
        exact ⟨r1.trans v1, r2.trans v2, (r3.trans v3) ▸ List.Subset.refl _,
          (r4.trans v4) ▸ List.Subset.refl _⟩
      · exact ⟨rfl, rfl, List.Subset.refl _, List.Subset.refl _⟩
    · split_ifs
      · obtain ⟨r1, r2, r3, r4⟩ := hRI msg.1 _
        obtain ⟨v1, v2, v3, v4⟩ := hV msg.1 none s.fast
        exact ⟨r1.trans v1, r2.trans v2, (r3.trans v3) ▸ List.Subset.refl _,
          v4 ▸ r4⟩
      · exact ⟨rfl, rfl, List.Subset.refl _, List.Subset.refl _⟩
      · obtain ⟨r1, r2, r3, r4⟩ := hRVE msg.1 _
        obtain ⟨v1, v2, v3, v4⟩ := hV msg.1 none s.fast
        exact ⟨r1.trans v1, r2.trans v2, (r3.trans v3) ▸ List.Subset.refl _,
          (r4.trans v4) ▸ List.Subset.refl _⟩
      · exact ⟨rfl, rfl, List.Subset.refl _, List.Subset.refl _⟩
      · exact ⟨rfl, rfl, List.Subset.refl _, List.Subset.refl _⟩
    · split_ifs
      · split
        · obtain ⟨r1, r2, r3, r4⟩ := hRC msg.1 _
          obtain ⟨v1, v2, v3, v4⟩ := hV msg.1 none s.fast
          exact ⟨r1.trans v1, r2.trans v2, (r3.trans v3) ▸ List.Subset.refl _,
            (r4.trans v4) ▸ List.Subset.refl _⟩
        · exact ⟨rfl, rfl, List.Subset.refl _, List.Subset.refl _⟩
      · exact ⟨rfl, rfl, List.Subset.refl _, List.Subset.refl _⟩
      · exact ⟨rfl, rfl, List.Subset.refl _, List.Subset.refl _⟩

/-- Reception preserves the unique-sender invariant of the input list. -/
theorem handleMsg_nodup (msg : Message) (s : Node)
    (h : (s.fast.inMsgs.map Prod.fst).Nodup) :
    ((s.handleMsg msg).fast.inMsgs.map Prod.fst).Nodup := by
  unfold handleMsg
  split
  · exact h
  · simp only [Fast.recv]
    split
    · split
      · rw [(Fast.resolveInput_fast _ _).1]
        exact Fast.recvInput_nodup _ _ _ h
      · exact h
    · rw [(Fast.recvFlush_fields _ _).1]
      exact h
    · rw [Fast.recvVote_inMsgs]
      exact h
    · split
      · rw [Fast.recvVote_inMsgs]
        exact h
      · exact h
    · split
      · rw [(Fast.resolveConfirm_fields _ _).1]
        change ((Fast.recvVote msg.1 none s.fast).inMsgs.map Prod.fst).Nodup
        rw [Fast.recvVote_inMsgs]
        exact h
      · exact h
    · exact h
    · split <;> exact h
    · rw [(Fast.resolveConfirm_fields _ _).1]
      exact h
    · split
      · rw [(Fast.recvEarly_fast _ _ _).1]
        exact h
      · exact h
    · rw [(Fast.recvVoteEarly_fast _ _).1]
      exact h
    · rw [(Fast.resolveVoteEarly_fast _ _).1]
      exact h
    · rw [(Fast.resolveConfirm_fields _ _).1]
      exact h
    · rw [(Fast.resolveInput_fast _ _).1]
      change (((s.fast.recvFlush msg.1).recvEarlySelf msg.1).inMsgs.map Prod.fst).Nodup
      rw [show ((s.fast.recvFlush msg.1).recvEarlySelf msg.1).inMsgs = (s.fast.recvFlush msg.1).inMsgs by
        unfold Fast.recvEarlySelf; split_ifs <;> rfl]
      rw [(Fast.recvFlush_fields _ _).1]
      exact h
    · rw [(Fast.resolveInput_fast _ _).1]
      exact h
    · rw [(Fast.resolveVoteEarly_fast _ _).1]
      change ((s.fast.recvDecEarly msg.1).inMsgs.map Prod.fst).Nodup
      rw [show (s.fast.recvDecEarly msg.1).inMsgs = s.fast.inMsgs by
        unfold Fast.recvDecEarly; split_ifs <;> rfl]
      exact h
    · split_ifs
      · rw [(Fast.resolveVoteEarly_fast _ _).1]
        change ((Fast.recvVote msg.1 none s.fast).inMsgs.map Prod.fst).Nodup
        rw [Fast.recvVote_inMsgs]
        exact h
      · exact h
    · split_ifs
      · rw [(Fast.resolveInput_fast _ _).1]
        change ((Fast.recvVote msg.1 none s.fast).inMsgs.map Prod.fst).Nodup
        rw [Fast.recvVote_inMsgs]
        exact h
      · exact h
      · rw [(Fast.resolveVoteEarly_fast _ _).1]
        change ((Fast.recvVote msg.1 none s.fast).inMsgs.map Prod.fst).Nodup
        rw [Fast.recvVote_inMsgs]
        exact h
      · exact h
      · exact h
    · split_ifs
      · split
        · rw [(Fast.resolveConfirm_fields _ _).1]
          change ((Fast.recvVote msg.1 none s.fast).inMsgs.map Prod.fst).Nodup
          rw [Fast.recvVote_inMsgs]
          exact h
        · exact h
      · exact h
      · exact h

/-- Reception records only participant senders if the delivered sender is a participant. -/
theorem handleMsg_input_part (msg : Message) (s : Node)
    (h : ∀ e ∈ s.fast.inMsgs, e.1 ∈ participants) (hs : msg.1 ∈ participants) :
    ∀ e ∈ (s.handleMsg msg).fast.inMsgs, e.1 ∈ participants := by
  intro e he
  rcases handleMsg_inMsgs he with he | ⟨q, hmsg, -⟩
  · exact h e he
  · have hfst := congrArg Prod.fst hmsg
    exact hfst ▸ hs

/-- Handling an input ensures an input from its sender has been recorded. -/
theorem handleMsg_input (s : Node) (src : ℕ) (v : ConsensusVal) :
    ∃ w, (src, w) ∈ (s.handleMsg (src, encodeInput v)).fast.inMsgs := by
  rw [handleMsg, decodeActivated_encodeInput]
  simp only [Fast.recv, encodeInput, ConsensusValSerial.decode_encode]
  rw [(Fast.resolveInput_fast _ _).1]
  exact (Fast.recvInput_bootstrap src v s.fast).2

/-- Handling a 1-byte flush message records its sender. -/
theorem handleMsg_flush (s : Node) (src : ℕ) :
    src ∈ (s.handleMsg (src, encodeFlush)).fast.flushMsgs := by
  simp only [handleMsg, decodeActivated_encodeFlush, Fast.recv, encodeFlush, Fast.recvFlush]
  split_ifs with h
  · exact (inNats_iff _ _).1 h
  · exact List.mem_cons_self

/-- Handling an early-vote message records its sender in `flushMsgs` and `earlyMsgs`. -/
theorem handleMsg_early (s : Node) (src : ℕ) (v : ConsensusVal) :
    src ∈ (s.handleMsg (src, encodeEarly v)).fast.flushMsgs ∧
    ∃ w, (src, w) ∈ (s.handleMsg (src, encodeEarly v)).fast.earlyMsgs := by
  have hRC_fl : ∀ (F : Fast), (F.resolveConfirm src).flushMsgs = F.flushMsgs := fun F => by
    unfold Fast.resolveConfirm
    split <;> rfl
  have hRVE_fl : ∀ (F : Fast), (F.resolveVoteEarly src).flushMsgs = F.flushMsgs := fun F => by
    unfold Fast.resolveVoteEarly
    cases F.earlyMsgs.find? (fun m => decide (m.1 = src)) with
    | none => rfl
    | some p =>
      dsimp only
      have hF1 : (if inNats src F.voteEarlyMsgs then F.recvVote src (some p.2) else F).flushMsgs = F.flushMsgs := by
        split_ifs
        · unfold Fast.recvVote; split_ifs <;> rfl
        · rfl
      split
      · exact (hRC_fl _).trans hF1
      · exact hF1
  rw [handleMsg, decodeActivated_encodeEarly]
  simp only [Fast.recv, encodeEarly, ConsensusValSerial.decode_encode]
  unfold Fast.recvEarly
  dsimp only
  rw [hRVE_fl, (Fast.resolveVoteEarly_fast src _).2.2.2.2.1]
  have hfl : src ∈ (s.fast.recvFlush src).flushMsgs := by
    unfold Fast.recvFlush
    split_ifs with h
    · exact (inNats_iff _ _).1 h
    · exact List.mem_cons_self
  split_ifs with h
  · refine ⟨hfl, ?_⟩
    obtain ⟨⟨a, w⟩, hm, he⟩ := List.mem_map.1 ((inNats_iff _ _).1 h)
    dsimp only at he
    subst a
    exact ⟨w, hm⟩
  · exact ⟨hfl, v, List.mem_append_right _ (List.mem_singleton_self _)⟩

/-- Handling a 1-byte `EarlySelf` message records its sender in `flushMsgs` and `earlySelfMsgs`. -/
theorem handleMsg_earlySelf (s : Node) (src : ℕ) :
    src ∈ (s.handleMsg (src, encodeEarlySelf)).fast.flushMsgs ∧
    src ∈ (s.handleMsg (src, encodeEarlySelf)).fast.earlySelfMsgs := by
  refine ⟨?_, handleMsg_earlySelf_rec src s⟩
  have hRC_fl : ∀ (F : Fast), (F.resolveConfirm src).flushMsgs = F.flushMsgs := fun F => by
    unfold Fast.resolveConfirm; split <;> rfl
  have hRVE_fl : ∀ (F : Fast), (F.resolveVoteEarly src).flushMsgs = F.flushMsgs := fun F => by
    unfold Fast.resolveVoteEarly
    cases F.earlyMsgs.find? (fun m => decide (m.1 = src)) with
    | none => rfl
    | some p =>
      dsimp only
      have hF1 : (if inNats src F.voteEarlyMsgs then F.recvVote src (some p.2) else F).flushMsgs = F.flushMsgs := by
        split_ifs
        · unfold Fast.recvVote; split_ifs <;> rfl
        · rfl
      split
      · exact (hRC_fl _).trans hF1
      · exact hF1
  have hFl_sub : ∀ (F : Fast), F.flushMsgs ⊆ (F.recvFlush src).flushMsgs := fun F => by
    unfold Fast.recvFlush; split_ifs
    · exact List.Subset.refl _
    · exact List.subset_cons_self _ _
  have hRI_sub : ∀ (F : Fast), F.flushMsgs ⊆ (F.resolveInput src).flushMsgs := fun F => by
    unfold Fast.resolveInput
    cases F.inMsgs.find? (fun m => decide (m.1 = src)) with
    | none => exact List.Subset.refl _
    | some p =>
      dsimp only
      have hF1 : F.flushMsgs ⊆ (if inNats src F.earlySelfMsgs then F.recvEarly src p.2 else F).flushMsgs := by
        split_ifs
        · unfold Fast.recvEarly; dsimp only
          rw [hRVE_fl]; split_ifs <;> exact hFl_sub F
        · exact List.Subset.refl _
      split
      · exact (hRC_fl _).symm ▸ hF1
      · exact hF1
  have hheq : (s.handleMsg (src, encodeEarlySelf)).fast =
      ((s.fast.recvFlush src).recvEarlySelf src).resolveInput src := by
    simp [handleMsg, decodeActivated, encodeEarlySelf, Fast.recv]
  rw [hheq]
  apply hRI_sub
  rw [show ((s.fast.recvFlush src).recvEarlySelf src).flushMsgs = (s.fast.recvFlush src).flushMsgs by
    unfold Fast.recvEarlySelf; split_ifs <;> rfl]
  unfold Fast.recvFlush
  split_ifs with h
  · exact (inNats_iff _ _).1 h
  · exact List.mem_cons_self

/-- Handling a 1-byte vote-early message records its sender in `voteEarlyMsgs`. -/
theorem handleMsg_voteEarly (s : Node) (src : ℕ) :
    src ∈ (s.handleMsg (src, encodeVoteEarly)).fast.voteEarlyMsgs := by
  rw [handleMsg, decodeActivated_encodeVoteEarly]
  simp only [Fast.recv, encodeVoteEarly]
  unfold Fast.recvVoteEarly
  dsimp only
  rw [(Fast.resolveVoteEarly_fast src _).2.2.2.2.2.1]
  split_ifs with h
  · exact (inNats_iff _ _).1 h
  · exact List.mem_cons_self

/-- The extra bootstrap fields of a fast send. -/
theorem fastSend_bootstrap_fields (nid : ℕ) (s : Node) :
    (s.fastSend nid).1.fast.inSent = ((s.fixed.choose nid s.validVotes).sendInput s.proposal).1.inSent ∧
    (s.fastSend nid).1.fast.flushMsgs = s.fast.flushMsgs ∧
    (s.fastSend nid).1.fast.flushSent =
      (((s.preCast nid).castVote nid s.validVotes
        (s.troOutputs.lookup 0).isSome).1.sendFlush s.validVotes).1.flushSent := by
  have hfix : { s.fast with
      grp := (s.fast.grp.fix s.fast.pick.isNone (s.troOutputs.lookup 0).isSome).1 } = s.fixed := rfl
  unfold fastSend
  dsimp only
  rw [hfix, Fast.sendFlush_fields]
  refine ⟨?_, ?_, rfl⟩
  · dsimp only
    rw [Fast.castVote_fields]
    dsimp only
    rw [Fast.sendEarly_fields]
  · dsimp only
    rw [Fast.castVote_fields]
    dsimp only
    rw [Fast.sendEarly_fields]
    dsimp only
    rw [Fast.sendInput_fields]
    dsimp only
    rw [Fast.choose_fields]
    rfl

/-- A node with a proposal sends its input on its next fast send. -/
theorem fastSend_inSent (nid : ℕ) (s : Node) (hp : s.proposal ≠ none) :
    (s.fastSend nid).1.fast.inSent = true :=
  (fastSend_bootstrap_fields nid s).1.trans (Fast.sendInput_inSent _ hp)

/-- A newly sent input occurs among the messages of the full fast send. -/
theorem fastSend_input (nid : ℕ) (s : Node) {v : ConsensusVal}
    (hp : s.proposal = some v) (hs : s.fast.inSent = false) :
    encodeInput v ∈ (s.fastSend nid).2 := by
  have hc : (s.fixed.choose nid s.validVotes).inSent = false := by
    rw [Fast.choose_fields]
    exact hs
  have hm := Fast.sendInput_emits (s.fixed.choose nid s.validVotes) (v := v) hc
  rw [← hp] at hm
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hm)))

/-- Choosing, sending an input, and sending an early vote preserve `flushSent = true` and `flushMsgs`. -/
theorem fastSend_preCast_fields (nid : ℕ) (s : Node) :
    (s.fast.flushSent = true → (s.preCast nid).flushSent = true) ∧
    (s.preCast nid).flushMsgs = s.fast.flushMsgs := by
  unfold Node.preCast
  refine ⟨fun h => Fast.sendEarly_flush_mono nid s.proposal _ _ ?_, ?_⟩
  · rw [Fast.sendInput_fields]; dsimp only; rw [Fast.choose_fields]; exact h
  · rw [Fast.sendEarly_fields]; dsimp only; rw [Fast.sendInput_fields]; dsimp only; rw [Fast.choose_fields]; rfl

/-- Sending preserves a previously sent input flag. -/
theorem fastSend_inSent_mono (nid : ℕ) (s : Node) (hs : s.fast.inSent = true) :
    (s.fastSend nid).1.fast.inSent = true := by
  rw [(fastSend_bootstrap_fields nid s).1]
  have hc : (s.fixed.choose nid s.validVotes).inSent = true := by
    rw [Fast.choose_fields]
    exact hs
  simp [Fast.sendInput, hc]

/-- Sending preserves a previously sent flush flag. -/
theorem fastSend_flushSent_mono (nid : ℕ) (s : Node) (hs : s.fast.flushSent = true) :
    (s.fastSend nid).1.fast.flushSent = true := by
  rw [(fastSend_bootstrap_fields nid s).2.2]
  have hp : ((s.preCast nid).castVote nid s.validVotes
      (s.troOutputs.lookup 0).isSome).1.flushSent = true := by
    rw [Fast.castVote_fields]
    exact (fastSend_preCast_fields nid s).1 hs
  exact Fast.sendFlush_mono _ s.validVotes hp

/-- A newly set flush flag is justified by an emitted `encodeFlush`, `encodeEarly`, or `encodeEarlySelf` message. -/
theorem fastSend_flush_new (nid : ℕ) (s : Node)
    (hnew : (s.fastSend nid).1.fast.flushSent = true) (hold : s.fast.flushSent = false) :
    encodeFlush ∈ (s.fastSend nid).2 ∨
      (∃ v, encodeEarly v ∈ (s.fastSend nid).2) ∨
      ((s.fastSend nid).1.fast.inSent = true ∧ encodeEarlySelf ∈ (s.fastSend nid).2) := by
  have hfix : { s.fast with
      grp := (s.fast.grp.fix s.fast.pick.isNone (s.troOutputs.lookup 0).isSome).1 } = s.fixed := rfl
  let F0 := ((s.fixed.choose nid s.validVotes).sendInput s.proposal).1
  have hF0s : F0.flushSent = false := by
    change ((s.fixed.choose nid s.validVotes).sendInput s.proposal).1.flushSent = false
    rw [Fast.sendInput_fields]; dsimp only; rw [Fast.choose_fields]; exact hold
  cases h1 : (s.preCast nid).flushSent with
  | true =>
    rcases Fast.sendEarly_flush_new nid s.proposal F0 s.validVotes h1 hF0s with ⟨v, hv⟩ | ⟨hin, hes⟩
    · refine .inr (.inl ⟨v, ?_⟩)
      unfold fastSend; dsimp only; rw [hfix]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hv)))
    · refine .inr (.inr ⟨(fastSend_bootstrap_fields nid s).1.trans hin, ?_⟩)
      unfold fastSend; dsimp only; rw [hfix]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hes)))
  | false =>
    let G := ((s.preCast nid).castVote nid s.validVotes (s.troOutputs.lookup 0).isSome).1
    have hgs : G.flushSent = false := by
      change ((s.preCast nid).castVote nid s.validVotes (s.troOutputs.lookup 0).isSome).1.flushSent = false
      rw [Fast.castVote_fields]
      exact h1
    rw [(fastSend_bootstrap_fields nid s).2.2] at hnew
    have hm := Fast.sendFlush_new G s.validVotes hnew hgs
    refine .inl ?_
    unfold fastSend
    dsimp only
    rw [hfix]
    exact List.mem_append_left _ (List.mem_append_right _ hm)

/-- A newly set early vote is justified by an emitted `encodeEarly` or `encodeEarlySelf` message. -/
theorem fastSend_early_new (nid : ℕ) (s : Node) {v : ConsensusVal}
    (hnew : (s.fastSend nid).1.fast.early = some v) (hold : s.fast.early = none) :
    encodeEarly v ∈ (s.fastSend nid).2 ∨
      ((s.fastSend nid).1.fast.inSent = true ∧ encodeEarlySelf ∈ (s.fastSend nid).2) := by
  have hfix : { s.fast with
      grp := (s.fast.grp.fix s.fast.pick.isNone (s.troOutputs.lookup 0).isSome).1 } = s.fixed := rfl
  let F0 := ((s.fixed.choose nid s.validVotes).sendInput s.proposal).1
  have hF0e : F0.early = none := by
    change ((s.fixed.choose nid s.validVotes).sendInput s.proposal).1.early = none
    rw [Fast.sendInput_fields]; dsimp only; rw [Fast.choose_fields]; exact hold
  rw [(fastSend_fast nid s).2.2.2.2.2.1] at hnew
  rcases Fast.sendEarly_new nid s.proposal F0 s.validVotes hnew hF0e with hm | ⟨hin, hes⟩
  · refine .inl ?_
    unfold fastSend; dsimp only; rw [hfix]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hm)))
  · refine .inr ⟨(fastSend_bootstrap_fields nid s).1.trans hin, ?_⟩
    unfold fastSend; dsimp only; rw [hfix]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hes)))

/-- An input flag that becomes true is justified by an emitted proposal input. -/
theorem fastSend_input_new (nid : ℕ) (s : Node)
    (hnew : (s.fastSend nid).1.fast.inSent = true) (hold : s.fast.inSent = false) :
    ∃ v, s.proposal = some v ∧ encodeInput v ∈ (s.fastSend nid).2 := by
  cases hp : s.proposal with
  | none =>
    have hc : (s.fixed.choose nid s.validVotes).inSent = false := by
      rw [Fast.choose_fields]
      exact hold
    rw [(fastSend_bootstrap_fields nid s).1] at hnew
    simp [Fast.sendInput, hc, hp] at hnew
  | some v => exact ⟨v, rfl, fastSend_input nid s hp hold⟩

/-- With the valid inputs of a quorum, a node has either voted or sent its 1-byte flush after a fast send. -/
theorem fastSend_flush_ready (nid : ℕ) (s : Node) (hnil : ¬ IsQuorum [])
    (hr : s.fast.ready s.validVotes = true) :
    (s.fastSend nid).1.fast.vote ≠ none ∨ (s.fastSend nid).1.fast.flushSent = true := by
  let G := ((s.preCast nid).castVote nid s.validVotes (s.troOutputs.lookup 0).isSome).1
  have hgm : G.inMsgs = s.fast.inMsgs := by
    change ((s.preCast nid).castVote nid s.validVotes (s.troOutputs.lookup 0).isSome).1.inMsgs = _
    rw [Fast.castVote_fields]
    exact (sendInput_choose_vote nid s).2.1
  rw [(fastSend_fast nid s).2.2.2.1, (fastSend_bootstrap_fields nid s).2.2]
  exact Fast.sendFlush_ready G s.validVotes hnil (by simpa only [Fast.ready, hgm] using hr)

/-- A fast send votes once the 1-byte flush is delivered and the valid inputs of a quorum are there. -/
theorem fastSend_vote_ready (nid : ℕ) (s : Node) (hr : s.fast.ready s.validVotes = true)
    (hs : s.fast.flushSent = true) (hf : s.fast.flushed nid = true) :
    (s.fastSend nid).1.fast.vote ≠ none := by
  rw [(fastSend_fast nid s).2.2.2.1]
  apply Fast.castVote_ready
  · have h := (sendInput_choose_vote nid s).2.1
    simp only [Fast.ready] at hr ⊢
    exact (congrArg (fun l : List (ℕ × ConsensusVal) =>
      isQuorumB ((l.filter fun m => isValid s.validVotes m.2).map Prod.fst)) h).trans hr
  · exact (fastSend_preCast_fields nid s).1 hs
  · simpa only [Fast.flushed, (fastSend_preCast_fields nid s).2] using hf

/-- Handling a vote message records a vote from its sender. -/
theorem handleMsg_vote (s : Node) (src : ℕ) (o : Option ConsensusVal) :
    ∃ w, (src, w) ∈ (s.handleMsg (src, encodeVote o)).fast.voteMsgs := by
  have hV : ∀ (o' : Option ConsensusVal) (F : Fast),
      ∃ w, (src, w) ∈ (F.recvVote src o').voteMsgs := fun o' F => by
    unfold Fast.recvVote
    split_ifs with h
    · obtain ⟨⟨a, w⟩, hm, he⟩ := List.mem_map.1 ((inNats_iff _ _).1 h)
      dsimp only at he
      subst a
      exact ⟨w, hm⟩
    · exact ⟨o', List.mem_append_right _ (List.mem_singleton_self _)⟩
  simp only [handleMsg, decodeActivated_encodeVote]
  cases o with
  | none => simpa [Fast.recv, encodeVote] using hV none s.fast
  | some v => simpa [Fast.recv, encodeVote, ConsensusValSerial.decode_encode] using hV (some v) s.fast

/-- Handling a cast message records a vote from its sender. -/
theorem handleMsg_cast_vote (s : Node) (src : ℕ) (b : Ballot)
    (hb : b.1.length ≤ participants.length) :
    ∃ w, (src, w) ∈ (s.handleMsg (src, encodeCast b)).fast.voteMsgs := by
  have hV : ∃ w, (src, w) ∈ (s.fast.recvVote src none).voteMsgs := by
    unfold Fast.recvVote
    split_ifs with h
    · obtain ⟨⟨a, w⟩, hm, he⟩ := List.mem_map.1 ((inNats_iff _ _).1 h)
      dsimp only at he; subst a; exact ⟨w, hm⟩
    · exact ⟨none, List.mem_append_right _ (List.mem_singleton_self _)⟩
  unfold encodeCast
  dsimp only
  split_ifs with hc
  · have hbm : b.1 = maskToList (listToMask b.1) := of_decide_eq_true (Bool.and_eq_true _ _ ▸ hc).1
    have hne : (ConsensusValSerial.encode b.2).isEmpty = false := by
      have h2 := (Bool.and_eq_true _ _ ▸ hc).2
      simpa using h2
    cases hev : ConsensusValSerial.encode b.2 with
    | nil => rw [hev] at hne; cases hne
    | cons c cs =>
      have hltm := listToMask_lt b.1
      set b0 : UInt8 := (26 + listToMask b.1).toUInt8
      have hb0 : b0.toNat = 26 + listToMask b.1 := by
        simp [b0, UInt8.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 26 + listToMask b.1 < 256)]
      have hdecA : decodeActivated (b0 :: c :: cs) = none := decodeActivated_cons_ge26 b0 _ (by omega)
      have hdecV : ConsensusValSerial.decode (c :: cs) = some b.2 := by
        rw [← hev, ConsensusValSerial.decode_encode]
      have hlen : (maskToList (b0.toNat - 26)).length ≤ participants.length := by
        rw [show b0.toNat - 26 = listToMask b.1 by omega, ← hbm]; exact hb
      have hfast : (s.handleMsg (src, b0 :: c :: cs)).fast =
          ({ s.fast.recvVote src none with
            grp := s.fast.grp.recvBallot src (maskToList (b0.toNat - 26), b.2) }).resolveConfirm src := by
        rw [handleMsg, hdecA]; dsimp only
        rw [Fast.recv_cons2_cast _ _ _ _ _ _ (by omega) (by omega), if_pos hlen, hdecV]
      rw [hfast, (Fast.resolveConfirm_fields _ _).2.1]
      exact hV
  · have h1 : decodeActivated (8 :: encodeBallot b) = none := by simp [decodeActivated]
    rw [handleMsg, h1]
    simp only [Fast.recv, decodeBallot_encodeBallot hb, (Fast.resolveConfirm_fields _ _).2.1]
    exact hV

/-- Handling a `CastEarly` message records a vote from its sender. -/
theorem handleMsg_castEarly_vote (s : Node) (src : ℕ) (m : UInt8)
    (hlt : m.toNat < 128) (hlen : (maskToList m.toNat).length ≤ participants.length) :
    ∃ w, (src, w) ∈ (s.handleMsg (src, encodeCastEarly m)).fast.voteMsgs := by
  have hV : ∃ w, (src, w) ∈ (s.fast.recvVote src none).voteMsgs := by
    unfold Fast.recvVote
    split_ifs with h
    · obtain ⟨⟨a, w⟩, hm, he⟩ := List.mem_map.1 ((inNats_iff _ _).1 h)
      dsimp only at he; subst a; exact ⟨w, hm⟩
    · exact ⟨none, List.mem_append_right _ (List.mem_singleton_self _)⟩
  unfold encodeCastEarly
  split_ifs with hodd
  · have hm_odd : m.toNat % 2 = 1 := of_decide_eq_true (Bool.and_eq_true _ _ ▸ hodd).1
    set b0 : UInt8 := (154 + m.toNat / 2).toUInt8
    have hb0 : b0.toNat = 154 + m.toNat / 2 := by
      simp [b0, UInt8.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 154 + m.toNat / 2 < 256)]
    have hmeq : 2 * (b0.toNat - 154) + 1 = m.toNat := by omega
    have hdecA : decodeActivated [b0] = none := decodeActivated_cons_ge26 b0 [] (by omega)
    have h2 : (s.handleMsg (src, [b0])).fast =
        ({ s.fast.recvVote src none with
          grp := s.fast.grp.recvCastEarly src (maskToList m.toNat) }).resolveVoteEarly src := by
      rw [handleMsg, hdecA]; dsimp only
      rw [Fast.recv_singleton_castEarly _ _ _ _ (by omega) (by omega), hmeq, if_pos hlen]
    rw [h2]
    obtain ⟨w, hw⟩ := hV
    exact ⟨w, (Fast.resolveVoteEarly_fast src _).2.2.2.2.2.2.1 hw⟩
  · have h2 : (s.handleMsg (src, [18, m])).fast =
        ({ s.fast.recvVote src none with
          grp := s.fast.grp.recvCastEarly src (maskToList m.toNat) }).resolveVoteEarly src := by
      simp [handleMsg, decodeActivated, Fast.recv, hlt, hlen]
    rw [h2]
    obtain ⟨w, hw⟩ := hV
    exact ⟨w, (Fast.resolveVoteEarly_fast src _).2.2.2.2.2.2.1 hw⟩

/-- Handling a `CastSelf` message records a vote from its sender. -/
theorem handleMsg_castSelf_vote (s : Node) (src : ℕ) (m : UInt8)
    (hlt : m.toNat < 128) (hlen : (maskToList m.toNat).length ≤ participants.length) :
    ∃ w, (src, w) ∈ (s.handleMsg (src, encodeCastSelf m)).fast.voteMsgs := by
  have hV : ∃ w, (src, w) ∈ (s.fast.recvVote src none).voteMsgs := by
    unfold Fast.recvVote
    split_ifs with h
    · obtain ⟨⟨a, w⟩, hm, he⟩ := List.mem_map.1 ((inNats_iff _ _).1 h)
      dsimp only at he; subst a; exact ⟨w, hm⟩
    · exact ⟨none, List.mem_append_right _ (List.mem_singleton_self _)⟩
  unfold encodeCastSelf
  set b0 : UInt8 := (26 + m.toNat % 128).toUInt8
  have hb0 : b0.toNat = 26 + m.toNat := by
    simp only [b0, Nat.mod_eq_of_lt hlt]
    simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 26 + m.toNat < 256)]
  have hmeq : b0.toNat - 26 = m.toNat := by omega
  have hdecA : decodeActivated [b0] = none := decodeActivated_cons_ge26 b0 [] (by omega)
  have h2 : (s.handleMsg (src, [b0])).fast =
      ({ s.fast.recvVote src none with
        grp := s.fast.grp.recvCastSelf src (maskToList m.toNat) }).resolveInput src := by
    rw [handleMsg, hdecA]; dsimp only
    rw [Fast.recv_singleton_castSelf _ _ _ _ (by omega) (by omega), hmeq, if_pos hlen]
  rw [h2]
  obtain ⟨w, hw⟩ := hV
  exact ⟨w, (Fast.resolveInput_fast src _).2.1 hw⟩

/-- A newly cast vote is backed by an outgoing `encodeVote`, `encodeCast`, `encodeCastEarly`,
`encodeCastSelf`, or `encodeVoteEarly` message. -/
theorem fastSend_vote_new (nid : ℕ) (s : Node)
    (hnew : (s.fastSend nid).1.fast.vote ≠ none) (hold : s.fast.vote = none) :
    (∃ o, encodeVote o ∈ (s.fastSend nid).2) ∨
      (∃ b, b.1.length ≤ participants.length ∧ encodeCast b ∈ (s.fastSend nid).2) ∨
      (∃ m : UInt8, m.toNat < 128 ∧ (maskToList m.toNat).length ≤ participants.length ∧
        encodeCastEarly m ∈ (s.fastSend nid).2) ∨
      (∃ m : UInt8, m.toNat < 128 ∧ (maskToList m.toNat).length ≤ participants.length ∧
        encodeCastSelf m ∈ (s.fastSend nid).2) ∨
      ((∃ v, (s.fastSend nid).1.fast.early = some v) ∧ encodeVoteEarly ∈ (s.fastSend nid).2) := by
  have hfix : { s.fast with
      grp := (s.fast.grp.fix s.fast.pick.isNone (s.troOutputs.lookup 0).isSome).1 } = s.fixed := rfl
  let F := s.preCast nid
  have hFv : F.vote = none := (sendInput_choose_vote nid s).1.trans hold
  have hpost : (s.fastSend nid).1.fast.vote = (F.castVote nid s.validVotes (s.troOutputs.lookup 0).isSome).1.vote :=
    (fastSend_fast nid s).2.2.2.1
  rw [hpost] at hnew
  unfold Fast.castVote at hnew
  rw [hFv] at hnew
  dsimp only at hnew
  have hmem : ∀ q, q ∈ (F.castVote nid s.validVotes (s.troOutputs.lookup 0).isSome).2 →
      q ∈ (s.fastSend nid).2 := fun q hq => by
    unfold fastSend
    dsimp only
    rw [hfix]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hq))
  by_cases h1 : (s.troOutputs.lookup 0).isSome = true
  · left
    refine ⟨none, hmem _ ?_⟩
    simp [Fast.castVote, hFv, h1]
  · rw [if_neg h1] at hnew
    by_cases h2 : (decide ((F.validInputs s.validVotes).length = participants.length) ||
        (decide (6 ≤ participants.length) && decide ((F.validInputs s.validVotes).length + 1 = participants.length))) = true
    · cases he : F.early with
      | none =>
        left
        refine ⟨((F.validInputs s.validVotes).head?.map Prod.snd), hmem _ ?_⟩
        simp [Fast.castVote, hFv, h1, h2, he]
      | some e =>
        cases ho : (F.validInputs s.validVotes).head?.map Prod.snd with
        | none =>
          left
          refine ⟨none, hmem _ ?_⟩
          simp [Fast.castVote, hFv, h1, h2, he, ho]
        | some v =>
          by_cases hbe : bytesEqual (ConsensusValSerial.encode e) (ConsensusValSerial.encode v) = true
          · right; right; right; right
            refine ⟨⟨e, (fastSend_fast nid s).2.2.2.2.2.1.trans he⟩, hmem _ ?_⟩
            simp [Fast.castVote, hFv, h1, h2, he, ho, hbe]
          · left
            refine ⟨some v, hmem _ ?_⟩
            simp [Fast.castVote, hFv, h1, h2, he, ho, hbe]
    · rw [if_neg h2] at hnew
      by_cases h3 : (F.ready s.validVotes &&
          (decide (F.inMsgs.length = participants.length) ||
            (F.flushSent && (F.flushed nid || F.headless)))) = true
      · cases hc : (F.validInputs s.validVotes).head? with
        | none =>
          left
          refine ⟨none, hmem _ ?_⟩
          simp [Fast.castVote, hFv, h1, h2, h3, hc]
        | some m =>
          set S := (F.validInputs s.validVotes).map Prod.fst
          set mask := listToMask S
          have hSlen : S.length ≤ participants.length := by
            dsimp only [S]
            rw [List.length_map]
            exact List.length_filterMap_le _ _
          have hcast_eq : (F.castVote nid s.validVotes (s.troOutputs.lookup 0).isSome).2 =
              [if decide (S = maskToList mask) then
                if F.early.any (fun e => bytesEqual (ConsensusValSerial.encode e) (ConsensusValSerial.encode m.2)) then
                  encodeCastEarly mask.toUInt8
                else if F.inSent && decide (m.1 = nid) then
                  encodeCastSelf mask.toUInt8
                else encodeCast (S, m.2)
              else encodeCast (S, m.2)] := by
            simp [Fast.castVote, hFv, h1, h2, h3, hc, S, mask]
          by_cases hsm : decide (S = maskToList mask) = true
          · have hlt : mask.toUInt8.toNat < 128 := by rw [listToMask_toUInt8_toNat]; exact listToMask_lt S
            have hml : S = maskToList mask.toUInt8.toNat := by
              rw [listToMask_toUInt8_toNat]; exact of_decide_eq_true hsm
            have hmlen : (maskToList mask.toUInt8.toNat).length ≤ participants.length := hml ▸ hSlen
            by_cases hear : F.early.any (fun e => bytesEqual (ConsensusValSerial.encode e) (ConsensusValSerial.encode m.2)) = true
            · right; right; left
              refine ⟨mask.toUInt8, hlt, hmlen, hmem _ ?_⟩
              rw [hcast_eq, if_pos hsm, if_pos hear]
              exact List.mem_singleton_self _
            · by_cases hself : (F.inSent && decide (m.1 = nid)) = true
              · right; right; right; left
                refine ⟨mask.toUInt8, hlt, hmlen, hmem _ ?_⟩
                rw [hcast_eq, if_pos hsm, if_neg hear, if_pos hself]
                exact List.mem_singleton_self _
              · right; left
                refine ⟨(S, m.2), hSlen, hmem _ ?_⟩
                rw [hcast_eq, if_pos hsm, if_neg hear, if_neg hself]
                exact List.mem_singleton_self _
          · right; left
            refine ⟨(S, m.2), hSlen, hmem _ ?_⟩
            rw [hcast_eq, if_neg hsm]
            exact List.mem_singleton_self _
      · rw [if_neg h3] at hnew
        exact absurd hFv hnew

end Node
end Das
