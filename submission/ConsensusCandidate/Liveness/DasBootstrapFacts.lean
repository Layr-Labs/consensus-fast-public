import ConsensusCandidate.Liveness.DasConverge

/-! Structural facts for the fast-path bootstrap, independently of RBC and TRO progress. -/

open Byzantine Semantics

namespace Das

variable [ConsensusInputConfig] [ConsensusValSerial]

/-- Decoding at most `limit` encoded proposer identifiers recovers the list when its length fits. -/
theorem decodeSupportIds_encode (ids : List ℕ) (limit : ℕ) (h : ids.length ≤ limit) :
    decodeSupportIds limit (ids.flatMap Serialize.encodeNat) = ids := by
  induction ids generalizing limit with
  | nil => cases limit <;> rfl
  | cons j ids ih =>
    cases limit with
    | zero => simp at h
    | succ k =>
      rw [List.flatMap_cons, decodeSupportIds, Serialize.decodeNat_encodeNat]
      exact congrArg (List.cons j) (ih k (by simpa using h))

/-- Any wire format of a support list. -/
def SupportPayload (l : List (ℕ × ConsensusVal)) (p : ByteString) : Prop :=
  p = encodeSupport l ∨ (∃ o, p = encodeEarly o l) ∨ p = encodeEarlySelf l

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

/-- Valid inputs of a quorum and flushed support suffice to cast a vote. -/
theorem castVote_ready {F : Fast} {nid : ℕ} {votes : List ConsensusVal} {tro : Bool}
    (hr : F.ready votes = true) (hs : F.supSent ≠ []) (hf : F.flushed nid = true) :
    (F.castVote nid votes tro).1.vote ≠ none := by
  have hs' : F.supSent.isEmpty = false := by simpa using hs
  unfold castVote
  split
  · next o hv => simp [hv]
  · dsimp only
    split_ifs with h1 h2 h3
    · simp
    · simp
    · split <;> simp
    · exact absurd (by rw [hr, hs', hf]; rfl) h3

/-- Sending support keeps the existing support set. -/
theorem sendSupport_subset (F : Fast) (nid : ℕ) (votes : List ConsensusVal) :
    F.supSent ⊆ (F.sendSupport nid votes).1.supSent := by
  unfold sendSupport
  dsimp only
  by_cases h : !((F.inMsgs.filter fun m => isValid votes m.2)).isEmpty && F.supSent.isEmpty &&
      (decide (2 ≤ (F.inMsgs.filter fun m => isValid votes m.2).length) || F.ready votes)
  · simp only [h, ite_true]
    cases hs : F.supSent with
    | nil => exact List.nil_subset _
    | cons _ _ => simp [hs] at h
  · simp [h]

/-- Once a node has sent support, its support set never changes. -/
theorem sendSupport_nonempty (F : Fast) (nid : ℕ) (votes : List ConsensusVal)
    (hs : F.supSent ≠ []) : (F.sendSupport nid votes).1 = F := by
  have hs' : F.supSent.isEmpty = false := by simpa using hs
  simp [sendSupport, hs']

/-- With the valid inputs of a quorum, a node has supported an input after a send. -/
theorem sendSupport_ready (F : Fast) (nid : ℕ) (votes : List ConsensusVal)
    (hnil : ¬ IsQuorum []) (hr : F.ready votes = true) :
    (F.sendSupport nid votes).1.supSent ≠ [] := by
  by_cases hs : F.supSent = []
  · have hne : (F.inMsgs.filter fun m => isValid votes m.2) ≠ [] := by
      intro he
      have hq : IsQuorum (((F.inMsgs.filter fun m => isValid votes m.2)).map Prod.fst) := by
        simpa [ready, isQuorumB_eq] using hr
      rw [he] at hq
      exact hnil hq
    have he : (F.inMsgs.filter fun m => isValid votes m.2).isEmpty = false := by simpa using hne
    unfold sendSupport
    dsimp only
    simp only [hs, List.isEmpty_nil, he, Bool.not_false, hr, Bool.or_true, Bool.and_true, ite_true]
    exact fun h => hne (List.map_eq_nil_iff.1 h)
  · exact fun h => hs (List.subset_nil.1 (h ▸ sendSupport_subset F nid votes))

/-- Once support has been sent, it stays fixed across a send. -/
theorem castVote_sendSupport_stable (F : Fast) (nid : ℕ) (votes : List ConsensusVal)
    (tro : Bool) (_hr : F.ready votes = true) (hs : F.supSent ≠ [])
    (_hv : (F.castVote nid votes tro).1.vote = none) :
    ((F.castVote nid votes tro).1.sendSupport nid votes).1.supSent = F.supSent := by
  have hs' : (F.castVote nid votes tro).1.supSent ≠ [] := by
    rw [castVote_fields]
    exact hs
  rw [sendSupport_nonempty _ _ _ hs', castVote_fields]

/-- A support message emitted from an empty support set lists exactly the new supported senders. -/
theorem sendSupport_first (F : Fast) (nid : ℕ) (votes : List ConsensusVal)
    (hs : F.supSent = []) (hn : (F.sendSupport nid votes).1.supSent ≠ []) :
    ∃ l p, SupportPayload l p ∧ p ∈ (F.sendSupport nid votes).2 ∧
      (F.sendSupport nid votes).1.supSent = l.map Prod.fst ∧ l ⊆ F.inMsgs := by
  let l := F.inMsgs.filter fun m => isValid votes m.2
  unfold sendSupport at hn ⊢
  dsimp only at hn ⊢
  by_cases h : !l.isEmpty && F.supSent.isEmpty && (decide (2 ≤ l.length) || F.ready votes)
  · simp only [l, h, ite_true] at hn ⊢
    cases ho : (if F.vote.isNone && F.lock.cand.isNone then
      ((F.inMsgs.filter fun m => isValid votes m.2).find? fun m =>
        decide (participants.head? = some m.1)).map Prod.snd else none) with
    | none =>
      exact ⟨l, encodeEarly none l, .inr (.inl ⟨none, rfl⟩),
        List.mem_singleton_self _, rfl, fun e he => (List.mem_filter.1 he).1⟩
    | some v =>
      by_cases hnid : participants.head? = some nid
      · exact ⟨l, encodeEarlySelf l, .inr (.inr rfl),
          by simp [hnid, l], rfl, fun e he => (List.mem_filter.1 he).1⟩
      · exact ⟨l, encodeEarly (some v) l, .inr (.inl ⟨some v, rfl⟩),
          by simp [hnid, l], rfl, fun e he => (List.mem_filter.1 he).1⟩
  · simp only [l, h] at hn ⊢
    exact False.elim (hn hs)

/-- Each newly supported sender occurs in the emitted support message, a filter of the inputs. -/
theorem sendSupport_new (F : Fast) (nid : ℕ) (votes : List ConsensusVal) (j : ℕ)
    (hj : j ∈ (F.sendSupport nid votes).1.supSent) (hnot : j ∉ F.supSent) :
    ∃ l p, SupportPayload l p ∧ p ∈ (F.sendSupport nid votes).2 ∧
      (∃ v, (j, v) ∈ l) ∧ l ⊆ F.inMsgs ∧ l.length ≤ F.inMsgs.length := by
  let l := F.inMsgs.filter fun m => isValid votes m.2
  unfold sendSupport at hj ⊢
  dsimp only at hj ⊢
  by_cases h : !l.isEmpty && F.supSent.isEmpty && (decide (2 ≤ l.length) || F.ready votes)
  · simp only [l, h, ite_true] at hj ⊢
    obtain ⟨⟨k, v⟩, hm, he⟩ := List.mem_map.1 hj
    dsimp only at he
    subst k
    cases ho : (if F.vote.isNone && F.lock.cand.isNone then
      ((F.inMsgs.filter fun m => isValid votes m.2).find? fun m =>
        decide (participants.head? = some m.1)).map Prod.snd else none) with
    | none =>
      exact ⟨l, encodeEarly none l, .inr (.inl ⟨none, rfl⟩),
        List.mem_singleton_self _, ⟨v, hm⟩, fun e he => (List.mem_filter.1 he).1, List.length_filter_le _ _⟩
    | some w =>
      by_cases hnid : participants.head? = some nid
      · exact ⟨l, encodeEarlySelf l, .inr (.inr rfl),
          by simp [hnid, l], ⟨v, hm⟩, fun e he => (List.mem_filter.1 he).1, List.length_filter_le _ _⟩
      · exact ⟨l, encodeEarly (some w) l, .inr (.inl ⟨some w, rfl⟩),
          by simp [hnid, l], ⟨v, hm⟩, fun e he => (List.mem_filter.1 he).1, List.length_filter_le _ _⟩
  · simp only [l, h] at hj ⊢
    exact False.elim (hnot hj)

end Fast

variable [ConsensusParticipant] [ConsensusCommittee]

namespace Node

/-- Message reception preserves sent flags and expands the received input and support lists. -/
theorem handleMsg_bootstrap (msg : Message) (s : Node) :
    (s.handleMsg msg).fast.inSent = s.fast.inSent ∧
    (s.handleMsg msg).fast.supSent = s.fast.supSent ∧
    s.fast.inMsgs ⊆ (s.handleMsg msg).fast.inMsgs ∧
    s.fast.supMsgs ⊆ (s.handleMsg msg).fast.supMsgs := by
  have hV : ∀ (src : ℕ) (o : Option ConsensusVal) (F : Fast),
      (F.recvVote src o).inSent = F.inSent ∧ (F.recvVote src o).supSent = F.supSent ∧
      (F.recvVote src o).inMsgs = F.inMsgs ∧ (F.recvVote src o).supMsgs = F.supMsgs := fun src o F => by
    unfold Fast.recvVote; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have h0 : s.fast.inSent = s.fast.inSent ∧ s.fast.supSent = s.fast.supSent ∧
      s.fast.inMsgs ⊆ s.fast.inMsgs ∧ s.fast.supMsgs ⊆ s.fast.supMsgs :=
    ⟨rfl, rfl, List.Subset.refl _, List.Subset.refl _⟩
  unfold handleMsg
  split
  · exact h0
  · simp only [Fast.recv]
    split
    · split
      · obtain ⟨f1, f2, f3, f4, -⟩ := Fast.resolveEarly_fields msg.1 (s.fast.recvInput msg.1 _)
        rw [f1, f2, f3, f4]
        exact ⟨by unfold Fast.recvInput; split_ifs <;> rfl,
          by unfold Fast.recvInput; split_ifs <;> rfl,
          (Fast.recvInput_bootstrap _ _ _).1,
          by unfold Fast.recvInput; split_ifs <;> exact List.Subset.refl _⟩
      · exact h0
    · exact ⟨rfl, rfl, List.Subset.refl _, List.subset_append_right _ _⟩
    · obtain ⟨a1, a2, a3, a4⟩ := hV msg.1 none s.fast
      exact ⟨a1, a2, by rw [a3], by rw [a4]⟩
    · split
      · obtain ⟨f1, f2, f3, f4, -⟩ := Fast.resolveVote_fields msg.1 (s.fast.recvVote msg.1 (some _))
        obtain ⟨a1, a2, a3, a4⟩ := hV msg.1 (some _) s.fast
        rw [f1, f2, f3, f4, a1, a2, a3, a4]; exact h0
      · exact h0
    · split <;> exact h0
    · exact h0
    · split <;> exact h0
    · split
      · obtain ⟨f1, f2, f3, f4, -⟩ := Fast.resolveBallot_fields msg.1
          { s.fast.recvVote msg.1 none with grp := s.fast.grp.recvBallot msg.1 _ }
        obtain ⟨a1, a2, a3, a4⟩ := hV msg.1 none s.fast
        rw [f1, f2, f3, f4]; dsimp only; rw [a1, a2, a3, a4]; exact h0
      · exact h0
    · exact h0
    · obtain ⟨f1, f2, f3, f4, -⟩ := Fast.resolveBallot_fields msg.1
        { s.fast with grp := s.fast.grp.addCommitPending msg.1 }
      rw [f1, f2, f3, f4]; exact h0
    · exact ⟨rfl, rfl, List.Subset.refl _, List.subset_append_right _ _⟩
    · split
      · split
        · exact ⟨rfl, rfl, List.Subset.refl _, List.subset_append_right _ _⟩
        · exact h0
      · exact h0
    · obtain ⟨f1, f2, f3, f4, -⟩ := Fast.resolveEarly_fields msg.1
        { s.fast.recvSupport msg.1 (decodeSupportIds participants.length _) with
          early := s.fast.early.addSelfPending msg.1 }
      rw [f1, f2, f3, f4]
      exact ⟨rfl, rfl, List.Subset.refl _, List.subset_append_right _ _⟩
    · exact h0
    · obtain ⟨f1, f2, f3, f4, -⟩ := Fast.resolveBallot_fields msg.1
        { s.fast with lock := s.fast.lock.addCandBallotPending msg.1 }
      rw [f1, f2, f3, f4]; exact h0
    · obtain ⟨f1, f2, f3, f4, -⟩ := Fast.resolveVote_fields msg.1
        { s.fast with lock := s.fast.lock.addCandVotePending msg.1 }
      rw [f1, f2, f3, f4]; exact h0
    · exact h0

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
      · rw [(Fast.resolveEarly_fields _ _).1]; exact Fast.recvInput_nodup _ _ _ h
      · exact h
    · exact h
    · rw [Fast.recvVote_inMsgs]; exact h
    · split
      · rw [(Fast.resolveVote_fields _ _).1, Fast.recvVote_inMsgs]; exact h
      · exact h
    · split <;> exact h
    · exact h
    · split <;> exact h
    · split
      · rw [(Fast.resolveBallot_fields _ _).1]
        change ((Fast.recvVote msg.1 none s.fast).inMsgs.map Prod.fst).Nodup
        rw [Fast.recvVote_inMsgs]; exact h
      · exact h
    · exact h
    · rw [(Fast.resolveBallot_fields _ _).1]; exact h
    · exact h
    · split
      · split <;> exact h
      · exact h
    · rw [(Fast.resolveEarly_fields _ _).1]; exact h
    · exact h
    · rw [(Fast.resolveBallot_fields _ _).1]; exact h
    · rw [(Fast.resolveVote_fields _ _).1]; exact h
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
  simp only [Fast.recv, encodeInput, ConsensusValSerial.decode_encode, (Fast.resolveEarly_fields _ _).1]
  exact (Fast.recvInput_bootstrap src v s.fast).2

/-- A support message whose length is within the public decoder bound is recorded in full. -/
theorem handleMsg_support (s : Node) (src : ℕ) (l : List (ℕ × ConsensusVal))
    (hl : l.length ≤ participants.length) :
    ∀ e ∈ l, (src, e.1) ∈ (s.handleMsg (src, encodeSupport l)).fast.supMsgs := by
  intro e he
  have hl' : (l.map Prod.fst).length ≤ participants.length := by simpa using hl
  simp only [handleMsg, decodeActivated_encodeSupport]
  simp only [Fast.recv, encodeSupport, decodeSupportIds_encode _ _ hl', Fast.recvSupport]
  exact List.mem_append_left _ (List.mem_map.2 ⟨e.1, List.mem_map.2 ⟨e, he, rfl⟩, rfl⟩)

/-- An early support records the same support entries as a regular support. -/
theorem handleMsg_early_support (s : Node) (src : ℕ) (o : Option ConsensusVal)
    (l : List (ℕ × ConsensusVal)) (hl : l.length ≤ participants.length) :
    ∀ e ∈ l, (src, e.1) ∈ (s.handleMsg (src, encodeEarly o l)).fast.supMsgs := by
  intro e he
  have hl' : (l.map Prod.fst).length ≤ participants.length := by simpa using hl
  simp only [handleMsg, decodeActivated_encodeEarly]
  cases o with
  | none =>
    simp only [encodeEarly, Fast.recv,
      decodeSupportIds_encode _ _ hl', Fast.recvSupport]
    exact List.mem_append_left _ (List.mem_map.2 ⟨e.1, List.mem_map.2 ⟨e, he, rfl⟩, rfl⟩)
  | some v =>
    simp only [encodeEarly, Fast.recv,
      Serialize.decodeNat_encodeNat, List.take_left, List.drop_left,
      ConsensusValSerial.decode_encode, decodeSupportIds_encode _ _ hl', Fast.recvSupport]
    exact List.mem_append_left _ (List.mem_map.2 ⟨e.1, List.mem_map.2 ⟨e, he, rfl⟩, rfl⟩)

/-- A compact self-early support records the same support entries as a regular support. -/
theorem handleMsg_earlySelf_support (s : Node) (src : ℕ) (l : List (ℕ × ConsensusVal))
    (hl : l.length ≤ participants.length) :
    ∀ e ∈ l, (src, e.1) ∈ (s.handleMsg (src, encodeEarlySelf l)).fast.supMsgs := by
  intro e he
  have hl' : (l.map Prod.fst).length ≤ participants.length := by simpa using hl
  have h1 : decodeActivated (encodeEarlySelf l) = none := by
    simp [encodeEarlySelf, decodeActivated, Serialize.decodeNat]
  rw [handleMsg, h1]
  simp only [encodeEarlySelf, Fast.recv,
    (Fast.resolveEarly_fields _ _).2.1, decodeSupportIds_encode _ _ hl', Fast.recvSupport]
  exact List.mem_append_left _ (List.mem_map.2 ⟨e.1, List.mem_map.2 ⟨e, he, rfl⟩, rfl⟩)

/-- All support wire formats record their support list. -/
theorem handleMsg_supportPayload (s : Node) (src : ℕ) (l : List (ℕ × ConsensusVal))
    (p : ByteString) (hp : SupportPayload l p) (hl : l.length ≤ participants.length) :
    ∀ e ∈ l, (src, e.1) ∈ (s.handleMsg (src, p)).fast.supMsgs := by
  rcases hp with rfl | ⟨o, rfl⟩ | rfl
  · exact handleMsg_support s src l hl
  · exact handleMsg_early_support s src o l hl
  · exact handleMsg_earlySelf_support s src l hl

/-- The extra bootstrap fields of a fast send. -/
theorem fastSend_bootstrap_fields (nid : ℕ) (s : Node) :
    (s.fastSend nid).1.fast.inSent = (((s.fast.fix (s.troOutputs.lookup 0).isSome).choose nid s.validVotes).sendInput s.proposal).1.inSent ∧
    (s.fastSend nid).1.fast.supMsgs = s.fast.supMsgs ∧
    (s.fastSend nid).1.fast.supSent =
      (((((s.fast.fix (s.troOutputs.lookup 0).isSome).choose nid s.validVotes).sendInput s.proposal).1.castVote nid s.validVotes
        (s.troOutputs.lookup 0).isSome).1.sendSupport nid s.validVotes).1.supSent := by
  unfold fastSend
  dsimp only
  rw [Fast.sendSupport_fields]
  refine ⟨?_, ?_, rfl⟩
  · dsimp only
    rw [Fast.castVote_fields]
  · dsimp only
    rw [Fast.castVote_fields]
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
  have hc : ((s.fast.fix (s.troOutputs.lookup 0).isSome).choose nid s.validVotes).inSent = false := by
    rw [Fast.choose_fields]
    exact hs
  have hm := Fast.sendInput_emits ((s.fast.fix (s.troOutputs.lookup 0).isSome).choose nid s.validVotes) (v := v) hc
  rw [← hp] at hm
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ hm)))

/-- Choosing and sending an input preserve the received support and the supported senders. -/
theorem fastSend_preCast_fields (nid : ℕ) (s : Node) :
    (((s.fast.fix (s.troOutputs.lookup 0).isSome).choose nid s.validVotes).sendInput s.proposal).1.supSent = s.fast.supSent ∧
    (((s.fast.fix (s.troOutputs.lookup 0).isSome).choose nid s.validVotes).sendInput s.proposal).1.supMsgs = s.fast.supMsgs := by
  rw [Fast.sendInput_fields]
  dsimp only
  rw [Fast.choose_fields]
  exact ⟨rfl, rfl⟩

/-- The first support sent by a node covers exactly its resulting support set. -/
theorem fastSend_support_first (nid : ℕ) (s : Node) (hs : s.fast.supSent = [])
    (hn : (s.fastSend nid).1.fast.supSent ≠ []) :
    ∃ l p, SupportPayload l p ∧ p ∈ (s.fastSend nid).2 ∧
      (s.fastSend nid).1.fast.supSent = l.map Prod.fst ∧ l ⊆ s.fast.inMsgs := by
  let F := (((s.fast.fix (s.troOutputs.lookup 0).isSome).choose nid s.validVotes).sendInput s.proposal).1
  let G := (F.castVote nid s.validVotes (s.troOutputs.lookup 0).isSome).1
  have hgs : G.supSent = s.fast.supSent := by
    change (F.castVote nid s.validVotes (s.troOutputs.lookup 0).isSome).1.supSent = _
    rw [Fast.castVote_fields]
    exact (fastSend_preCast_fields nid s).1
  have hgm : G.inMsgs = s.fast.inMsgs := by
    change (F.castVote nid s.validVotes (s.troOutputs.lookup 0).isSome).1.inMsgs = _
    rw [Fast.castVote_fields]
    exact (sendInput_choose_vote nid s).2.1
  have hpost : (s.fastSend nid).1.fast.supSent =
      (G.sendSupport nid s.validVotes).1.supSent :=
    (fastSend_bootstrap_fields nid s).2.2
  obtain ⟨l, p, hp, hl, hsup, hsub⟩ := Fast.sendSupport_first G nid s.validVotes
    (hgs.trans hs) (by rwa [← hpost])
  refine ⟨l, p, hp, ?_, hpost.trans hsup, ?_⟩
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hl))
  · rw [← hgm]
    exact hsub

/-- Sending preserves a previously sent input flag. -/
theorem fastSend_inSent_mono (nid : ℕ) (s : Node) (hs : s.fast.inSent = true) :
    (s.fastSend nid).1.fast.inSent = true := by
  rw [(fastSend_bootstrap_fields nid s).1]
  have hc : ((s.fast.fix (s.troOutputs.lookup 0).isSome).choose nid s.validVotes).inSent = true := by
    rw [Fast.choose_fields]
    exact hs
  simp [Fast.sendInput, hc]

/-- The support set of a fast send contains its previous support set. -/
theorem fastSend_supSent_mono (nid : ℕ) (s : Node) :
    s.fast.supSent ⊆ (s.fastSend nid).1.fast.supSent := by
  rw [(fastSend_bootstrap_fields nid s).2.2]
  let G := ((((s.fast.fix (s.troOutputs.lookup 0).isSome).choose nid s.validVotes).sendInput s.proposal).1.castVote nid s.validVotes
    (s.troOutputs.lookup 0).isSome).1
  have hp : G.supSent = s.fast.supSent := by
    change ((((s.fast.fix (s.troOutputs.lookup 0).isSome).choose nid s.validVotes).sendInput s.proposal).1.castVote nid s.validVotes
      (s.troOutputs.lookup 0).isSome).1.supSent = _
    rw [Fast.castVote_fields]
    exact (fastSend_preCast_fields nid s).1
  change s.fast.supSent ⊆ (G.sendSupport nid s.validVotes).1.supSent
  rw [← hp]
  exact Fast.sendSupport_subset G nid s.validVotes

/-- Each newly supported sender is in an outgoing support message bounded by the input list. -/
theorem fastSend_support_new (nid : ℕ) (s : Node) (j : ℕ)
    (hj : j ∈ (s.fastSend nid).1.fast.supSent) (hnot : j ∉ s.fast.supSent) :
    ∃ l p, SupportPayload l p ∧ p ∈ (s.fastSend nid).2 ∧
      (∃ v, (j, v) ∈ l) ∧ l ⊆ s.fast.inMsgs ∧ l.length ≤ s.fast.inMsgs.length := by
  let F := (((s.fast.fix (s.troOutputs.lookup 0).isSome).choose nid s.validVotes).sendInput s.proposal).1
  let G := (F.castVote nid s.validVotes (s.troOutputs.lookup 0).isSome).1
  have hgs : G.supSent = s.fast.supSent := by
    change (F.castVote nid s.validVotes (s.troOutputs.lookup 0).isSome).1.supSent = _
    rw [Fast.castVote_fields]
    exact (fastSend_preCast_fields nid s).1
  have hgm : G.inMsgs = s.fast.inMsgs := by
    change (F.castVote nid s.validVotes (s.troOutputs.lookup 0).isSome).1.inMsgs = _
    rw [Fast.castVote_fields]
    exact (sendInput_choose_vote nid s).2.1
  rw [(fastSend_bootstrap_fields nid s).2.2] at hj
  obtain ⟨l, p, hp, hl, hv, hsub, hlen⟩ := Fast.sendSupport_new G nid s.validVotes j hj
    (by simpa only [hgs] using hnot)
  exact ⟨l, p, hp, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hl)), hv,
    by simpa only [hgm] using hsub, by simpa only [hgm] using hlen⟩

/-- An input flag that becomes true is justified by an emitted proposal input. -/
theorem fastSend_input_new (nid : ℕ) (s : Node)
    (hnew : (s.fastSend nid).1.fast.inSent = true) (hold : s.fast.inSent = false) :
    ∃ v, s.proposal = some v ∧ encodeInput v ∈ (s.fastSend nid).2 := by
  cases hp : s.proposal with
  | none =>
    have hc : ((s.fast.fix (s.troOutputs.lookup 0).isSome).choose nid s.validVotes).inSent = false := by
      rw [Fast.choose_fields]
      exact hold
    rw [(fastSend_bootstrap_fields nid s).1] at hnew
    simp [Fast.sendInput, hc, hp] at hnew
  | some v => exact ⟨v, rfl, fastSend_input nid s hp hold⟩

/-- With the valid inputs of a quorum, a node has supported an input after a fast send. -/
theorem fastSend_support_ready (nid : ℕ) (s : Node) (hnil : ¬ IsQuorum [])
    (hr : s.fast.ready s.validVotes = true) : (s.fastSend nid).1.fast.supSent ≠ [] := by
  let F := (((s.fast.fix (s.troOutputs.lookup 0).isSome).choose nid s.validVotes).sendInput s.proposal).1
  let G := (F.castVote nid s.validVotes (s.troOutputs.lookup 0).isSome).1
  have hgm : G.inMsgs = s.fast.inMsgs := by
    change (F.castVote nid s.validVotes (s.troOutputs.lookup 0).isSome).1.inMsgs = _
    rw [Fast.castVote_fields]
    exact (sendInput_choose_vote nid s).2.1
  rw [(fastSend_bootstrap_fields nid s).2.2]
  exact Fast.sendSupport_ready G nid s.validVotes hnil (by simpa only [Fast.ready, hgm] using hr)

/-- A fast send votes once the support is flushed and the valid inputs of a quorum are there. -/
theorem fastSend_vote_ready (nid : ℕ) (s : Node) (hr : s.fast.ready s.validVotes = true)
    (hs : s.fast.supSent ≠ []) (hf : s.fast.flushed nid = true) :
    (s.fastSend nid).1.fast.vote ≠ none := by
  rw [(fastSend_fast nid s).2.2.2.1]
  apply Fast.castVote_ready
  · have h := (sendInput_choose_vote nid s).2.1
    simp only [Fast.ready] at hr ⊢
    exact (congrArg (fun l : List (ℕ × ConsensusVal) =>
      isQuorumB ((l.filter fun m => isValid s.validVotes m.2).map Prod.fst)) h).trans hr
  · simpa only [(fastSend_preCast_fields nid s).1] using hs
  · simpa only [Fast.flushed, (fastSend_preCast_fields nid s).1,
      (fastSend_preCast_fields nid s).2] using hf

/-- With the valid inputs of a quorum, the support stays fixed at every fast send after which the vote
is still absent. -/
theorem fastSend_supSent_stable (nid : ℕ) (s : Node) (hr : s.fast.ready s.validVotes = true)
    (hs : s.fast.supSent ≠ []) (hv : (s.fastSend nid).1.fast.vote = none) :
    (s.fastSend nid).1.fast.supSent = s.fast.supSent := by
  have h := (sendInput_choose_vote nid s).2.1
  rw [(fastSend_bootstrap_fields nid s).2.2]
  rw [(fastSend_fast nid s).2.2.2.1] at hv
  refine (Fast.castVote_sendSupport_stable _ _ _ _ ?_
    (by simpa only [(fastSend_preCast_fields nid s).1] using hs) hv).trans
      (fastSend_preCast_fields nid s).1
  simp only [Fast.ready] at hr ⊢
  exact (congrArg (fun l : List (ℕ × ConsensusVal) =>
    isQuorumB ((l.filter fun m => isValid s.validVotes m.2).map Prod.fst)) h).trans hr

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
  | some v =>
    simp only [Fast.recv, encodeVote, ConsensusValSerial.decode_encode,
      (Fast.resolveVote_fields _ _).2.2.2.2.2.2.1]
    exact hV (some v) s.fast

/-- Handling a cast message records a vote from its sender. -/
theorem handleMsg_cast_vote (s : Node) (src : ℕ) (b : Ballot)
    (hb : b.1.length ≤ participants.length) :
    ∃ w, (src, w) ∈ (s.handleMsg (src, encodeCast b)).fast.voteMsgs := by
  have h1 : decodeActivated (encodeCast b) = none := by
    simp [encodeCast, decodeActivated, Serialize.decodeNat]
  have hV : ∀ (o' : Option ConsensusVal) (F : Fast),
      ∃ w, (src, w) ∈ (F.recvVote src o').voteMsgs := fun o' F => by
    unfold Fast.recvVote
    split_ifs with h
    · obtain ⟨⟨a, w⟩, hm, he⟩ := List.mem_map.1 ((inNats_iff _ _).1 h)
      dsimp only at he
      subst a
      exact ⟨w, hm⟩
    · exact ⟨o', List.mem_append_right _ (List.mem_singleton_self _)⟩
  rw [handleMsg, h1]
  simp only [Fast.recv, encodeCast, decodeBallot_encodeBallot hb,
    (Fast.resolveBallot_fields _ _).2.2.2.2.2.2.1]
  exact hV none s.fast

/-- A newly cast vote is backed by an outgoing `encodeVote` or `encodeCast` message. -/
theorem fastSend_vote_new (nid : ℕ) (s : Node)
    (hnew : (s.fastSend nid).1.fast.vote ≠ none) (hold : s.fast.vote = none) :
    (∃ o, encodeVote o ∈ (s.fastSend nid).2) ∨
      (∃ b, b.1.length ≤ participants.length ∧ encodeCast b ∈ (s.fastSend nid).2) := by
  let F := (((s.fast.fix (s.troOutputs.lookup 0).isSome).choose nid s.validVotes).sendInput s.proposal).1
  have hFv : F.vote = none := by
    change (((s.fast.fix (s.troOutputs.lookup 0).isSome).choose nid s.validVotes).sendInput s.proposal).1.vote = none
    rw [Fast.sendInput_fields]
    dsimp only
    rw [Fast.choose_fields]
    exact hold
  have hpost : (s.fastSend nid).1.fast.vote = (F.castVote nid s.validVotes (s.troOutputs.lookup 0).isSome).1.vote := by
    unfold fastSend
    dsimp only
    rw [Fast.sendSupport_fields]
  rw [hpost] at hnew
  unfold Fast.castVote at hnew
  rw [hFv] at hnew
  dsimp only at hnew
  split_ifs at hnew with h1 h2 h3
  · left
    refine ⟨none, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ ?_)))⟩
    change encodeVote none ∈ (F.castVote nid s.validVotes (s.troOutputs.lookup 0).isSome).2
    simp [Fast.castVote, hFv, h1]
  · left
    refine ⟨((F.validInputs s.validVotes).head?.map Prod.snd),
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ ?_)))⟩
    change encodeVote _ ∈ (F.castVote nid s.validVotes (s.troOutputs.lookup 0).isSome).2
    simp [Fast.castVote, hFv, h1, h2]
  · cases hc : (F.validInputs s.validVotes).head? with
    | none =>
      left
      refine ⟨none, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ ?_)))⟩
      change encodeVote none ∈ (F.castVote nid s.validVotes (s.troOutputs.lookup 0).isSome).2
      simp [Fast.castVote, hFv, h1, h2, h3, hc]
    | some m =>
      right
      refine ⟨((F.validInputs s.validVotes).map Prod.fst, m.2), ?_,
        List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ ?_)))⟩
      · rw [List.length_map]
        exact List.length_filterMap_le _ _
      · change encodeCast _ ∈ (F.castVote nid s.validVotes (s.troOutputs.lookup 0).isSome).2
        unfold Fast.castVote
        rw [hFv]; dsimp only
        rw [if_neg h1, if_neg h2, if_pos h3, hc]
        exact List.mem_singleton_self _
  · exact absurd hFv hnew

end Node
end Das
