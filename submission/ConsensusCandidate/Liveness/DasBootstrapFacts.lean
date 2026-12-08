import ConsensusCandidate.Liveness.DasConverge

/-! Structural facts for the fast-path bootstrap, independently of RBC and TRO progress. -/

open Byzantine Semantics

namespace Das

variable [ConsensusInputConfig] [ConsensusValSerial]

/-- Encoding a bounded list of inputs is decoded without truncation, as their support entries. -/
theorem decodeInputs_encodeInputs (k : ℕ) (l : List (ℕ × ConsensusVal))
    (hl : l.length ≤ k) : decodeInputs k (encodeInputs l) = l.map supEntry := by
  induction l generalizing k with
  | nil => cases k <;> simp [encodeInputs, decodeInputs, Serialize.decodeNat]
  | cons m l ih =>
    cases k with
    | zero => simp at hl
    | succ k =>
      have hlen : l.length ≤ k := by simpa using hl
      have e : encodeInputs (m :: l) = Serialize.encodeNat m.1 ++
          ((hashTag (ConsensusValSerial.encode m.2)).1 ::
            (hashTag (ConsensusValSerial.encode m.2)).2 :: encodeInputs l) := by
        simp [encodeInputs]
      rw [e]
      simp only [decodeInputs, Serialize.decodeNat_encodeNat]
      rw [ih k hlen]
      rfl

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

/-- A flushed quorum of support suffices to cast a vote. -/
theorem castVote_quorum {F : Fast} {nid : ℕ} {votes : List ConsensusVal} {tro : Bool}
    (hq : IsQuorum F.supSent) (hf : F.flushed nid = true) :
    (F.castVote nid votes tro).1.vote ≠ none := by
  have hqb : isQuorumB F.supSent = true := by simpa [isQuorumB_eq] using hq
  unfold castVote
  split
  · next o hv => simp [hv]
  · dsimp only
    split_ifs with h1 h2 h3
    · simp
    · simp
    · split <;> simp
    · exact absurd (by rw [hqb, hf]; rfl) h3

/-- Sending support keeps the existing support set and makes a quorum whenever it changes. -/
theorem sendSupport_bootstrap (F : Fast) (nid : ℕ) (votes : List ConsensusVal) :
    F.supSent ⊆ (F.sendSupport nid votes).1.supSent ∧
      ((F.sendSupport nid votes).1.supSent = F.supSent ∨
        IsQuorum (F.sendSupport nid votes).1.supSent) := by
  unfold sendSupport
  dsimp only
  split_ifs with h
  · simp only [Bool.and_eq_true, isQuorumB_eq, decide_eq_true_eq] at h
    exact ⟨List.subset_append_right _ _, .inr h.2⟩
  · exact ⟨List.Subset.refl _, .inl rfl⟩

/-- An unflushed support message prevents the support set from changing. -/
theorem sendSupport_unflushed (F : Fast) (nid : ℕ) (votes : List ConsensusVal)
    (hf : F.flushed nid = false) : (F.sendSupport nid votes).1 = F := by
  simp [sendSupport, hf]

/-- A flushed node supporting a quorum of valid received inputs has supported a quorum afterwards. -/
theorem sendSupport_quorum (F : Fast) (nid : ℕ) (votes : List ConsensusVal)
    (hf : F.flushed nid = true)
    (hq : IsQuorum ((F.inMsgs.filter fun m => isValid votes m.2).map Prod.fst)) :
    IsQuorum (F.sendSupport nid votes).1.supSent := by
  let new := F.inMsgs.filter fun m => !inNats m.1 F.supSent && isValid votes m.2
  have htarget : IsQuorum (new.map Prod.fst ++ F.supSent) := by
    apply is_quorum_superset hq
    intro j hj
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hj
    obtain ⟨hm, hv⟩ := List.mem_filter.1 hm
    by_cases hs : m.1 ∈ F.supSent
    · exact List.mem_append_right _ hs
    · apply List.mem_append_left
      apply List.mem_map.2
      refine ⟨m, List.mem_filter.2 ⟨hm, ?_⟩, rfl⟩
      have hb : inNats m.1 F.supSent = false :=
        Bool.eq_false_iff.2 fun h => hs ((inNats_iff _ _).1 h)
      simp only [hb, Bool.not_false, Bool.true_and, hv]
  have hqb : isQuorumB (new.map Prod.fst ++ F.supSent) = true := by
    simpa only [isQuorumB_eq, decide_eq_true_eq] using htarget
  unfold sendSupport
  change IsQuorum ((if !new.isEmpty && F.flushed nid &&
    isQuorumB (new.map Prod.fst ++ F.supSent) then
      ({ F with supSent := new.map Prod.fst ++ F.supSent }, [encodeSupport new])
    else (F, [])).1.supSent)
  simp only [hf, hqb, Bool.and_true]
  split_ifs with hn
  · exact htarget
  · have hn' : new = [] := by
      cases he : new with
      | nil => rfl
      | cons a l => simp [he] at hn
    simpa only [hn', List.map_nil, List.nil_append] using htarget

/-- Once a quorum has been supported, a send that does not vote cannot extend that support. -/
theorem castVote_sendSupport_stable (F : Fast) (nid : ℕ) (votes : List ConsensusVal)
    (tro : Bool) (hq : IsQuorum F.supSent)
    (hv : (F.castVote nid votes tro).1.vote = none) :
    ((F.castVote nid votes tro).1.sendSupport nid votes).1.supSent = F.supSent := by
  have hf : F.flushed nid = false := by
    apply Bool.eq_false_iff.2
    intro hf
    exact castVote_quorum hq hf hv
  have hf' : (F.castVote nid votes tro).1.flushed nid = false := by
    rw [castVote_fields]
    exact hf
  rw [sendSupport_unflushed _ _ _ hf', castVote_fields]

/-- A support message emitted from an empty support set lists exactly the new supported senders. -/
theorem sendSupport_first (F : Fast) (nid : ℕ) (votes : List ConsensusVal)
    (hs : F.supSent = []) (hn : (F.sendSupport nid votes).1.supSent ≠ []) :
    ∃ l, encodeSupport l ∈ (F.sendSupport nid votes).2 ∧
      (F.sendSupport nid votes).1.supSent = l.map Prod.fst ∧ l ⊆ F.inMsgs := by
  unfold sendSupport at hn ⊢
  dsimp only at hn ⊢
  split_ifs at hn ⊢ with h
  · refine ⟨F.inMsgs.filter (fun m => !inNats m.1 F.supSent && isValid votes m.2),
      by simp, by simp [hs], ?_⟩
    intro e he
    exact (List.mem_filter.1 he).1
  · exact False.elim (hn hs)

/-- Each newly supported sender occurs in the emitted support message, a filter of the inputs. -/
theorem sendSupport_new (F : Fast) (nid : ℕ) (votes : List ConsensusVal) (j : ℕ)
    (hj : j ∈ (F.sendSupport nid votes).1.supSent) (hnot : j ∉ F.supSent) :
    ∃ l, encodeSupport l ∈ (F.sendSupport nid votes).2 ∧
      (∃ v, (j, v) ∈ l) ∧ l ⊆ F.inMsgs ∧ l.length ≤ F.inMsgs.length := by
  unfold sendSupport at hj ⊢
  dsimp only at hj ⊢
  split_ifs at hj ⊢ with h
  · obtain hj | hj := List.mem_append.1 hj
    · obtain ⟨⟨k, v⟩, hm, he⟩ := List.mem_map.1 hj
      dsimp only at he
      subst k
      refine ⟨F.inMsgs.filter (fun m => !inNats m.1 F.supSent && isValid votes m.2),
        by simp, ⟨v, hm⟩, ?_, List.length_filter_le _ _⟩
      intro e he
      exact (List.mem_filter.1 he).1
    · exact False.elim (hnot hj)
  · exact False.elim (hnot hj)

end Fast

variable [ConsensusParticipant] [ConsensusCommittee]

namespace Node

/-- Message reception preserves sent flags and expands the received input and support lists. -/
theorem handleMsg_bootstrap (msg : Message) (s : Node) :
    (s.handleMsg msg).fast.inSent = s.fast.inSent ∧
    (s.handleMsg msg).fast.supSent = s.fast.supSent ∧
    s.fast.inMsgs ⊆ (s.handleMsg msg).fast.inMsgs ∧
    s.fast.supMsgs ⊆ (s.handleMsg msg).fast.supMsgs := by
  unfold handleMsg
  split
  · exact ⟨rfl, rfl, List.Subset.refl _, List.Subset.refl _⟩
  · simp only [Fast.recv]
    split
    · split
      · exact ⟨by unfold Fast.recvInput; split_ifs <;> rfl,
          by unfold Fast.recvInput; split_ifs <;> rfl,
          (Fast.recvInput_bootstrap _ _ _).1,
          by unfold Fast.recvInput; split_ifs <;> exact List.Subset.refl _⟩
      · exact ⟨rfl, rfl, List.Subset.refl _, List.Subset.refl _⟩
    · exact ⟨rfl, rfl, List.Subset.refl _, List.subset_append_right _ _⟩
    · unfold Fast.recvVote
      split_ifs <;> exact ⟨rfl, rfl, List.Subset.refl _, List.Subset.refl _⟩
    · split
      · unfold Fast.recvVote
        split_ifs <;> exact ⟨rfl, rfl, List.Subset.refl _, List.Subset.refl _⟩
      · exact ⟨rfl, rfl, List.Subset.refl _, List.Subset.refl _⟩
    · split
      · unfold Fast.recvVote
        split_ifs <;> exact ⟨rfl, rfl, List.Subset.refl _, List.Subset.refl _⟩
      · exact ⟨rfl, rfl, List.Subset.refl _, List.Subset.refl _⟩
    · exact ⟨rfl, rfl, List.Subset.refl _, List.Subset.refl _⟩
    · split <;> exact ⟨rfl, rfl, List.Subset.refl _, List.Subset.refl _⟩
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
      · exact Fast.recvInput_nodup _ _ _ h
      · exact h
    · exact h
    · rw [Fast.recvVote_inMsgs]
      exact h
    · split
      · rw [Fast.recvVote_inMsgs]
        exact h
      · exact h
    · split
      · change ((Fast.recvVote msg.1 none s.fast).inMsgs.map Prod.fst).Nodup
        rw [Fast.recvVote_inMsgs]
        exact h
      · exact h
    · exact h
    · split <;> exact h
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
  simp only [handleMsg, decodeActivated_encodeInput]
  simpa only [Fast.recv, encodeInput, ConsensusValSerial.decode_encode] using
    (Fast.recvInput_bootstrap src v s.fast).2

/-- A support message whose length is within the public decoder bound is recorded in full. -/
theorem handleMsg_support (s : Node) (src : ℕ) (l : List (ℕ × ConsensusVal))
    (hl : l.length ≤ participants.length) :
    ∀ e ∈ l, (src, supEntry e) ∈ (s.handleMsg (src, encodeSupport l)).fast.supMsgs := by
  intro e he
  simp only [handleMsg, decodeActivated_encodeSupport]
  simp only [Fast.recv, encodeSupport, decodeInputs_encodeInputs _ _ hl, Fast.recvSupport]
  exact List.mem_append_left _ (List.mem_map.2 ⟨supEntry e, List.mem_map.2 ⟨e, he, rfl⟩, rfl⟩)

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
    ∃ l, encodeSupport l ∈ (s.fastSend nid).2 ∧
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
  obtain ⟨l, hl, hsup, hsub⟩ := Fast.sendSupport_first G nid s.validVotes
    (hgs.trans hs) (by rwa [← hpost])
  refine ⟨l, ?_, hpost.trans hsup, ?_⟩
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
  exact (Fast.sendSupport_bootstrap G nid s.validVotes).1

/-- Each newly supported sender is in an outgoing support message bounded by the input list. -/
theorem fastSend_support_new (nid : ℕ) (s : Node) (j : ℕ)
    (hj : j ∈ (s.fastSend nid).1.fast.supSent) (hnot : j ∉ s.fast.supSent) :
    ∃ l, encodeSupport l ∈ (s.fastSend nid).2 ∧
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
  obtain ⟨l, hl, hv, hsub, hlen⟩ := Fast.sendSupport_new G nid s.validVotes j hj
    (by simpa only [hgs] using hnot)
  exact ⟨l, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hl)), hv,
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

/-- A quorum of valid received inputs causes either a vote or a supported quorum. -/
theorem fastSend_support_ready (nid : ℕ) (s : Node)
    (hqInputs : IsQuorum ((s.fast.inMsgs.filter fun m => isValid s.validVotes m.2).map Prod.fst))
    (hs : s.fast.supSent = [] ∨ IsQuorum s.fast.supSent) :
    (s.fastSend nid).1.fast.vote ≠ none ∨ IsQuorum (s.fastSend nid).1.fast.supSent := by
  right
  rcases hs with hs | hs
  · let F := (((s.fast.fix (s.troOutputs.lookup 0).isSome).choose nid s.validVotes).sendInput s.proposal).1
    let G := (F.castVote nid s.validVotes (s.troOutputs.lookup 0).isSome).1
    have hgs : G.supSent = [] := by
      change (F.castVote nid s.validVotes (s.troOutputs.lookup 0).isSome).1.supSent = _
      rw [Fast.castVote_fields]
      exact (fastSend_preCast_fields nid s).1.trans hs
    have hgm : G.inMsgs = s.fast.inMsgs := by
      change (F.castVote nid s.validVotes (s.troOutputs.lookup 0).isSome).1.inMsgs = _
      rw [Fast.castVote_fields]
      exact (sendInput_choose_vote nid s).2.1
    rw [(fastSend_bootstrap_fields nid s).2.2]
    exact Fast.sendSupport_quorum G nid s.validVotes (by simp [Fast.flushed, hgs])
      (by simpa only [hgm] using hqInputs)
  · exact is_quorum_superset hs (fastSend_supSent_mono nid s)

/-- A fast send votes once its previously supported quorum is flushed. -/
theorem fastSend_vote_quorum (nid : ℕ) (s : Node) (hq : IsQuorum s.fast.supSent)
    (hf : s.fast.flushed nid = true) : (s.fastSend nid).1.fast.vote ≠ none := by
  rw [(fastSend_fast nid s).2.2.2.1]
  apply Fast.castVote_quorum
  · simpa only [(fastSend_preCast_fields nid s).1] using hq
  · simpa only [Fast.flushed, (fastSend_preCast_fields nid s).1,
      (fastSend_preCast_fields nid s).2] using hf

/-- A supported quorum stays fixed at every fast send whose resulting vote remains absent. -/
theorem fastSend_supSent_stable (nid : ℕ) (s : Node) (hq : IsQuorum s.fast.supSent)
    (hv : (s.fastSend nid).1.fast.vote = none) :
    (s.fastSend nid).1.fast.supSent = s.fast.supSent := by
  rw [(fastSend_bootstrap_fields nid s).2.2]
  rw [(fastSend_fast nid s).2.2.2.1] at hv
  exact (Fast.castVote_sendSupport_stable _ _ _ _
    (by simpa only [(fastSend_preCast_fields nid s).1] using hq) hv).trans
      (fastSend_preCast_fields nid s).1

end Node
end Das
