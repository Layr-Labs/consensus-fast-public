import ConsensusCandidate.Specs.Das

/-!
# Early candidate values

A node that will cast a row broadcasts early the candidate values of its row (`Fast.hintStep`), and its
row then refers to them (`Fast.castRow`). This file has the effect of the handlers of these messages on
the state of the fast choice.
-/

open Byzantine

namespace Das
variable [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee]

/-- The fields that handling early candidate values keeps, and the lists that it extends. -/
structure Fast.HintKeep (F F' : Fast) : Prop where
  voteTicks : F'.voteTicks = F.voteTicks
  rowResent : F'.rowResent = F.rowResent
  inMsgs : F'.inMsgs = F.inMsgs
  inSent : F'.inSent = F.inSent
  pingSent : F'.pingSent = F.pingSent
  pingMsgs : F'.pingMsgs = F.pingMsgs
  vote : F'.vote = F.vote
  voteOwnMsgs : F'.voteOwnMsgs = F.voteOwnMsgs
  lock : F'.lock = F.lock
  bootTicks : F'.bootTicks = F.bootTicks
  hintOut : F'.hintOut = F.hintOut
  hintSeen : F'.hintSeen = F.hintSeen
  row : F'.grp.row = F.grp.row
  state : F'.grp.state = F.grp.state
  stateSent : F'.grp.stateSent = F.grp.stateSent
  ownRowMsgs : F'.grp.ownRowMsgs = F.grp.ownRowMsgs
  stateMsgs : F'.grp.stateMsgs = F.grp.stateMsgs
  rowAckMsgs : F'.grp.rowAckMsgs = F.grp.rowAckMsgs
  ackSub : F.grp.ackMsgs ⊆ F'.grp.ackMsgs
  ackNew : ∀ e ∈ F'.grp.ackMsgs, e ∈ F.grp.ackMsgs ∨
    (e.1 ∈ F.grp.rowAckMsgs ∧ ∃ b, (e.1, b) ∈ F'.grp.rowMsgs ∧ e = (e.1, b.1))
  voteSub : F.voteMsgs ⊆ F'.voteMsgs
  rowSub : F.grp.rowMsgs ⊆ F'.grp.rowMsgs
  hintSub : F.hintMsgs ⊆ F'.hintMsgs
  hintRowSub : F.hintRowMsgs ⊆ F'.hintRowMsgs

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem Fast.HintKeep.refl (F : Fast) : Fast.HintKeep F F :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    List.Subset.refl _, fun _ h => .inl h, List.Subset.refl _, List.Subset.refl _,
    List.Subset.refl _, List.Subset.refl _⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem Fast.HintKeep.trans {F G H : Fast} (a : Fast.HintKeep F G) (b : Fast.HintKeep G H) :
    Fast.HintKeep F H :=
  ⟨b.voteTicks.trans a.voteTicks, b.rowResent.trans a.rowResent, b.inMsgs.trans a.inMsgs, b.inSent.trans a.inSent, b.pingSent.trans a.pingSent,
    b.pingMsgs.trans a.pingMsgs, b.vote.trans a.vote, b.voteOwnMsgs.trans a.voteOwnMsgs,
    b.lock.trans a.lock, b.bootTicks.trans a.bootTicks, b.hintOut.trans a.hintOut,
    b.hintSeen.trans a.hintSeen, b.row.trans a.row, b.state.trans a.state,
    b.stateSent.trans a.stateSent, b.ownRowMsgs.trans a.ownRowMsgs, b.stateMsgs.trans a.stateMsgs,
    b.rowAckMsgs.trans a.rowAckMsgs, fun _ h => b.ackSub (a.ackSub h), fun e he => by
      rcases b.ackNew e he with he | ⟨h1, b', hb', heq⟩
      · rcases a.ackNew e he with he | ⟨h1, b', hb', heq⟩
        · exact .inl he
        · exact .inr ⟨h1, b', b.rowSub hb', heq⟩
      · exact .inr ⟨a.rowAckMsgs ▸ h1, b', hb', heq⟩,
    fun _ h => b.voteSub (a.voteSub h), fun _ h => b.rowSub (a.rowSub h),
    fun _ h => b.hintSub (a.hintSub h), fun _ h => b.hintRowSub (a.hintRowSub h)⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem Group.recvRow_spec (src : ℕ) (b : Row) (G : Group) :
    (G.recvRow src b).row = G.row ∧ (G.recvRow src b).state = G.state ∧
      (G.recvRow src b).stateSent = G.stateSent ∧
      (G.recvRow src b).ownRowMsgs = G.ownRowMsgs ∧
      (G.recvRow src b).stateMsgs = G.stateMsgs ∧ (G.recvRow src b).rowAckMsgs = G.rowAckMsgs ∧
      G.ackMsgs ⊆ (G.recvRow src b).ackMsgs ∧
      (∀ e ∈ (G.recvRow src b).ackMsgs, e ∈ G.ackMsgs ∨
        (e.1 ∈ G.rowAckMsgs ∧ ∃ b', (e.1, b') ∈ (G.recvRow src b).rowMsgs ∧ e = (e.1, b'.1))) ∧
      G.rowMsgs ⊆ (G.recvRow src b).rowMsgs ∧
      ∀ e ∈ (G.recvRow src b).rowMsgs, e ∈ G.rowMsgs ∨ e = (src, b) := by
  unfold Group.recvRow
  dsimp only
  split_ifs with h1 h2
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h,
      List.Subset.refl _, fun _ h => .inl h⟩
  · unfold Group.recvAck
    split_ifs
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h,
        List.subset_append_left _ _, fun _ h => (List.mem_append.1 h).imp id List.mem_singleton.1⟩
    · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, List.subset_append_left _ _, fun e he => ?_,
        List.subset_append_left _ _, fun _ h => (List.mem_append.1 h).imp id List.mem_singleton.1⟩
      rcases List.mem_append.1 he with he | he
      · exact .inl he
      · rw [List.mem_singleton.1 he]
        exact .inr ⟨(inNats_iff _ _).1 h2, b,
          List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h,
      List.subset_append_left _ _, fun _ h => (List.mem_append.1 h).imp id List.mem_singleton.1⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem Fast.recvVote_keep (src : ℕ) (o : Option ConsensusVal) (F : Fast) :
    Fast.HintKeep F (F.recvVote src o) ∧ (F.recvVote src o).hintMsgs = F.hintMsgs ∧
      (F.recvVote src o).hintRowMsgs = F.hintRowMsgs ∧ (F.recvVote src o).grp = F.grp ∧
      ∀ e ∈ (F.recvVote src o).voteMsgs, e ∈ F.voteMsgs ∨ e = (src, o) := by
  unfold Fast.recvVote
  split_ifs
  · exact ⟨.refl _, rfl, rfl, rfl, fun _ h => .inl h⟩
  · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      List.Subset.refl _, fun _ h => .inl h, List.subset_append_left _ _, List.Subset.refl _,
      List.Subset.refl _, List.Subset.refl _⟩,
      rfl, rfl, rfl, fun _ h => (List.mem_append.1 h).imp id List.mem_singleton.1⟩

/-- A row recorded from early candidate values: the values recorded for `src`, then the late ones. -/
def Fast.HintRowOf (src : ℕ) (F : Fast) (e : ℕ × Row) : Prop :=
  ∃ m ∈ F.hintRowMsgs, ∃ h ∈ F.hintMsgs, m.1 = src ∧ h.1 = src ∧ h.2.length = m.2.2.1 ∧
    e = (src, (m.2.1, RowBody.full (h.2 ++ m.2.2.2)))

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem Fast.resolveHintRow_spec (src : ℕ) (F : Fast) :
    Fast.HintKeep F (F.resolveHintRow src) ∧ (F.resolveHintRow src).voteMsgs = F.voteMsgs ∧
      (F.resolveHintRow src).hintMsgs = F.hintMsgs ∧
      (F.resolveHintRow src).hintRowMsgs = F.hintRowMsgs ∧
      ∀ e ∈ (F.resolveHintRow src).grp.rowMsgs, e ∈ F.grp.rowMsgs ∨ Fast.HintRowOf src F e := by
  unfold Fast.resolveHintRow
  cases hf : F.hintRowMsgs.find? (fun m => decide (m.1 = src)) with
  | none => exact ⟨.refl _, rfl, rfl, rfl, fun e h => .inl h⟩
  | some m =>
    dsimp only
    cases hg : F.hintMsgs.find? (fun e => decide (e.1 = src) && decide (e.2.length = m.2.2.1)) with
    | none => exact ⟨.refl _, rfl, rfl, rfl, fun e h => .inl h⟩
    | some h =>
      have hR := Group.recvRow_spec src (m.2.1, RowBody.full (h.2 ++ m.2.2.2)) F.grp
      have hm := List.mem_of_find?_eq_some hf
      have hm1 : m.1 = src := by
        have := List.find?_some hf
        simpa using this
      have hh := List.mem_of_find?_eq_some hg
      have hh1 : h.1 = src ∧ h.2.length = m.2.2.1 := by
        have := List.find?_some hg
        simpa using this
      refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1,
        hR.2.2.2.2.1, hR.2.2.2.2.2.1, hR.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2.1, List.Subset.refl _,
        hR.2.2.2.2.2.2.2.2.1, List.Subset.refl _, List.Subset.refl _⟩, rfl, rfl, rfl, fun e he => ?_⟩
      rcases hR.2.2.2.2.2.2.2.2.2 e he with he | rfl
      · exact .inl he
      · exact .inr ⟨m, hm, h, hh, hm1, hh1.1, hh1.2, rfl⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem Fast.hintBase_spec {src off : ℕ} {F : Fast} {L : List ConsensusVal}
    (h : F.hintBase src off = some L) :
    (off = 0 ∧ L = []) ∨ ((src, L) ∈ F.hintMsgs ∧ L.length = off) := by
  unfold Fast.hintBase at h
  split_ifs at h with h0
  · exact .inl ⟨h0, (Option.some.inj h).symm⟩
  · cases hf : F.hintMsgs.find? (fun e => decide (e.1 = src) && decide (e.2.length = off)) with
    | none => rw [hf] at h; cases h
    | some e =>
      rw [hf] at h
      have he := List.mem_of_find?_eq_some hf
      have he1 : e.1 = src ∧ e.2.length = off := by
        have := List.find?_some hf
        simpa using this
      have hL : e.2 = L := Option.some.inj h
      refine .inr ⟨?_, hL ▸ he1.2⟩
      rw [← hL, ← he1.1]
      exact he

/-- Early candidate values recorded for `src`: the values `vals`, after those recorded up to `off`. -/
def Fast.HintOf (src off : ℕ) (vals : List ConsensusVal) (F : Fast) (e : ℕ × List ConsensusVal) :
    Prop :=
  e.1 = src ∧ ((off = 0 ∧ e.2 = vals) ∨ ∃ L, (src, L) ∈ F.hintMsgs ∧ L.length = off ∧ e.2 = L ++ vals)

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem Fast.recvHint_spec (src off : ℕ) (vals : List ConsensusVal) (F : Fast) :
    Fast.HintKeep F (F.recvHint src off vals) ∧ (F.recvHint src off vals).voteMsgs = F.voteMsgs ∧
      (F.recvHint src off vals).hintRowMsgs = F.hintRowMsgs ∧
      (∀ e ∈ (F.recvHint src off vals).hintMsgs, e ∈ F.hintMsgs ∨ Fast.HintOf src off vals F e) ∧
      ∀ e ∈ (F.recvHint src off vals).grp.rowMsgs, e ∈ F.grp.rowMsgs ∨
        Fast.HintRowOf src (F.recvHint src off vals) e := by
  unfold Fast.recvHint
  cases hb : F.hintBase src off with
  | none => exact ⟨.refl _, rfl, rfl, fun e h => .inl h, fun e h => .inl h⟩
  | some L =>
    dsimp only
    have hS := Fast.resolveHintRow_spec src (F.addHint src (L ++ vals))
    have hA : Fast.HintKeep F (F.addHint src (L ++ vals)) :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        List.Subset.refl _, fun _ h => .inl h, List.Subset.refl _, List.Subset.refl _,
        List.subset_append_left _ _, List.Subset.refl _⟩
    refine ⟨hA.trans hS.1, hS.2.1, hS.2.2.2.1, fun e he => ?_, fun e he => ?_⟩
    · rw [hS.2.2.1] at he
      rcases List.mem_append.1 he with he | he
      · exact .inl he
      · rw [List.mem_singleton.1 he]
        refine .inr ⟨rfl, ?_⟩
        rcases Fast.hintBase_spec hb with ⟨h0, rfl⟩ | ⟨hm, hl⟩
        · exact .inl ⟨h0, rfl⟩
        · exact .inr ⟨L, hm, hl, rfl⟩
    · rcases hS.2.2.2.2 e he with he | ⟨m, hm, h, hh, h1, h2, h3, h4⟩
      · exact .inl he
      · exact .inr ⟨m, hS.2.2.2.1 ▸ hm, h, hS.2.2.1 ▸ hh, h1, h2, h3, h4⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem Fast.noteHintRow_spec (src : ℕ) (b : List ℕ × ℕ × List ConsensusVal) (F : Fast) :
    Fast.HintKeep F (F.noteHintRow src b) ∧ (F.noteHintRow src b).voteMsgs = F.voteMsgs ∧
      (F.noteHintRow src b).hintMsgs = F.hintMsgs ∧ (F.noteHintRow src b).grp = F.grp ∧
      ∀ e ∈ (F.noteHintRow src b).hintRowMsgs, e ∈ F.hintRowMsgs ∨ e = (src, b) := by
  unfold Fast.noteHintRow
  split_ifs
  · exact ⟨.refl _, rfl, rfl, rfl, fun _ h => .inl h⟩
  · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      List.Subset.refl _, fun _ h => .inl h, List.Subset.refl _, List.Subset.refl _,
      List.Subset.refl _, List.subset_append_left _ _⟩,
      rfl, rfl, rfl, fun _ h => (List.mem_append.1 h).imp id List.mem_singleton.1⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem Fast.recvHintRow_spec (src : ℕ) (b : List ℕ × ℕ × List ConsensusVal) (F : Fast) :
    Fast.HintKeep F (F.recvHintRow src b) ∧ (F.recvHintRow src b).hintMsgs = F.hintMsgs ∧
      (∀ e ∈ (F.recvHintRow src b).voteMsgs, e ∈ F.voteMsgs ∨ e = (src, none)) ∧
      (∀ e ∈ (F.recvHintRow src b).hintRowMsgs, e ∈ F.hintRowMsgs ∨ e = (src, b)) ∧
      ∀ e ∈ (F.recvHintRow src b).grp.rowMsgs, e ∈ F.grp.rowMsgs ∨
        Fast.HintRowOf src (F.recvHintRow src b) e := by
  unfold Fast.recvHintRow
  have hV := Fast.recvVote_keep src none F
  have hN := Fast.noteHintRow_spec src b (F.recvVote src none)
  have hS := Fast.resolveHintRow_spec src ((F.recvVote src none).noteHintRow src b)
  refine ⟨(hV.1.trans hN.1).trans hS.1, ?_, fun e he => ?_, fun e he => ?_, fun e he => ?_⟩
  · rw [hS.2.2.1, hN.2.2.1, hV.2.1]
  · rw [hS.2.1, hN.2.1] at he
    exact hV.2.2.2.2 e he
  · rw [hS.2.2.2.1] at he
    rcases hN.2.2.2.2 e he with he | he
    · exact .inl (hV.2.2.1 ▸ he)
    · exact .inr he
  · rcases hS.2.2.2.2 e he with he | ⟨m, hm, h, hh, h1, h2, h3, h4⟩
    · rw [hN.2.2.2.1, hV.2.2.2.1] at he
      exact .inl he
    · exact .inr ⟨m, hS.2.2.2.1 ▸ hm, h, hS.2.2.1 ▸ hh, h1, h2, h3, h4⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
/-- A vote that refers to an early candidate value records the value recorded for its sender. -/
theorem Fast.recvHintVote_spec (src k : ℕ) (F : Fast) :
    Fast.HintKeep F (F.recvHintVote src k) ∧ (F.recvHintVote src k).hintMsgs = F.hintMsgs ∧
      (F.recvHintVote src k).hintRowMsgs = F.hintRowMsgs ∧ (F.recvHintVote src k).grp = F.grp ∧
      ∀ e ∈ (F.recvHintVote src k).voteMsgs, e ∈ F.voteMsgs ∨
        ∃ h ∈ F.hintMsgs, ∃ w, h.1 = src ∧ h.2[k]? = some w ∧ e = (src, some w) := by
  unfold Fast.recvHintVote
  cases hf : F.hintMsgs.findSome? fun e => if e.1 = src then e.2[k]? else none with
  | none => exact ⟨.refl _, rfl, rfl, rfl, fun _ h => .inl h⟩
  | some v =>
    dsimp only
    obtain ⟨h, hh, hv⟩ := List.exists_of_findSome?_eq_some hf
    have hsrc : h.1 = src := by
      by_contra hne
      rw [if_neg hne] at hv
      cases hv
    rw [if_pos hsrc] at hv
    have hS := Fast.recvVote_keep src (some v) F
    exact ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, fun e he =>
      (hS.2.2.2.2 e he).imp id fun x => ⟨h, hh, v, hsrc, hv, x⟩⟩

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
/-- The effect of handling early candidate values and the rows and votes that refer to them. -/
theorem Fast.recvHints_spec (n src : ℕ) (p : ByteString) (F : Fast) :
    Fast.HintKeep F (F.recvHints n src p) ∧
      (∀ e ∈ (F.recvHints n src p).voteMsgs, e ∈ F.voteMsgs ∨
        (e = (src, none) ∧ ∃ h, decodeHintRow n p = some h) ∨
        ∃ k, decodeHintVote p = some k ∧ ∃ h ∈ F.hintMsgs, ∃ w, h.1 = src ∧ h.2[k]? = some w ∧
          e = (src, some w)) ∧
      (∀ e ∈ (F.recvHints n src p).hintRowMsgs, e ∈ F.hintRowMsgs ∨
        ∃ h, decodeHintRow n p = some h ∧ e = (src, h)) ∧
      (∀ e ∈ (F.recvHints n src p).hintMsgs, e ∈ F.hintMsgs ∨
        ∃ h, decodeHint p = some h ∧ Fast.HintOf src h.1 h.2 F e) ∧
      ∀ e ∈ (F.recvHints n src p).grp.rowMsgs, e ∈ F.grp.rowMsgs ∨
        Fast.HintRowOf src (F.recvHints n src p) e := by
  unfold Fast.recvHints
  cases hd : decodeHint p with
  | some h =>
    dsimp only
    have hS := Fast.recvHint_spec src h.1 h.2 F
    refine ⟨hS.1, fun e he => .inl (hS.2.1 ▸ he), fun e he => .inl (hS.2.2.1 ▸ he), fun e he => ?_,
      hS.2.2.2.2⟩
    exact (hS.2.2.2.1 e he).imp id fun x => ⟨h, rfl, x⟩
  | none =>
    dsimp only
    cases hr : decodeHintRow n p with
    | some h =>
      dsimp only
      have hS := Fast.recvHintRow_spec src h F
      refine ⟨hS.1, fun e he => ?_, fun e he => ?_, fun e he => .inl (hS.2.1 ▸ he), hS.2.2.2.2⟩
      · exact (hS.2.2.1 e he).imp id fun x => .inl ⟨x, h, rfl⟩
      · exact (hS.2.2.2.1 e he).imp id fun x => ⟨h, rfl, x⟩
    | none =>
      dsimp only
      cases hk : decodeHintVote p with
      | some k =>
        dsimp only
        have hS := Fast.recvHintVote_spec src k F
        refine ⟨hS.1, fun e he => ?_, fun e he => .inl (hS.2.2.1 ▸ he), fun e he => .inl (hS.2.1 ▸ he),
          fun e he => .inl (hS.2.2.2.1 ▸ he)⟩
        exact (hS.2.2.2.2 e he).imp id fun x => .inr ⟨k, rfl, x⟩
      | none =>
        exact ⟨.refl _, fun e he => .inl he, fun e he => .inl he, fun e he => .inl he,
          fun e he => .inl he⟩

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem Fast.recvHints_none {n src : ℕ} {p : ByteString} (F : Fast) (h1 : decodeHint p = none)
    (h2 : decodeHintRow n p = none) (h3 : decodeHintVote p = none) : F.recvHints n src p = F := by
  unfold Fast.recvHints
  rw [h1]
  dsimp only
  rw [h2]
  dsimp only
  rw [h3]

variable [ConsensusValSerial] in
/-- Casting a row: the vote is blank, and the row is the given one sent as given, or the row of the
early candidate values followed by the other values, sent as a reference to them. -/
theorem Fast.castRow_spec (nid : ℕ) (r : Row) (dflt : ByteString) (F : Fast) :
    (F.castRow nid r dflt).1 =
        { F with vote := some none,
                 grp := { F.grp with row := (F.castRow nid r dflt).1.grp.row } } ∧
      (((F.castRow nid r dflt).1.grp.row = some r ∧ (F.castRow nid r dflt).2 = [dflt]) ∨
        ∃ L, F.rowResent = false ∧ r.2 = RowBody.full L ∧ nid ∈ rowFull r.1 ∧
          nodesOfMask (maskOfNodes r.1) = r.1 ∧ F.hintOut ≠ [] ∧
          (F.castRow nid r dflt).1.grp.row =
            some (r.1, RowBody.full (F.hintOut ++ L.filter fun w => !isValid F.hintOut w)) ∧
          (F.castRow nid r dflt).2 =
            [encodeHintRow r.1 F.hintOut.length (L.filter fun w => !isValid F.hintOut w)]) := by
  unfold Fast.castRow
  cases hb : r.2 with
  | pref P => exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  | full L =>
    dsimp only
    split_ifs with hc
    · refine ⟨rfl, .inr ⟨L, ?_, rfl, ?_, ?_, ?_, rfl, rfl⟩⟩
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        exact hc.2
      · simp only [Bool.and_eq_true] at hc
        exact (inNats_iff _ _).1 hc.1.1.1
      · simp only [Bool.and_eq_true, beq_iff_eq] at hc
        exact hc.1.2
      · simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hc
        exact hc.1.1.2
    · exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩

variable [ConsensusValSerial] in
theorem Fast.castRow_vote (nid : ℕ) (r : Row) (dflt : ByteString) (F : Fast) :
    (F.castRow nid r dflt).1.vote = some none := by
  rw [(Fast.castRow_spec nid r dflt F).1]

variable [ConsensusValSerial] in
theorem Fast.castRow_fields (nid : ℕ) (r : Row) (dflt : ByteString) (F : Fast) :
    (F.castRow nid r dflt).1 =
      { F with vote := (F.castRow nid r dflt).1.vote,
               grp := { F.grp with row := (F.castRow nid r dflt).1.grp.row } } := by
  rw [Fast.castRow_vote]
  exact (Fast.castRow_spec nid r dflt F).1

variable [ConsensusValSerial] in
/-- A payload sent when casting a row. -/
theorem Fast.mem_castRow {nid : ℕ} {r : Row} {dflt : ByteString} {F : Fast} {p : ByteString}
    (h : p ∈ (F.castRow nid r dflt).2) :
    ((F.castRow nid r dflt).1.grp.row = some r ∧ p = dflt) ∨
      ∃ L, r.2 = RowBody.full L ∧ nodesOfMask (maskOfNodes r.1) = r.1 ∧ F.hintOut ≠ [] ∧
        nid ∈ rowFull r.1 ∧
        (F.castRow nid r dflt).1.grp.row =
          some (r.1, RowBody.full (F.hintOut ++ L.filter fun w => !isValid F.hintOut w)) ∧
        p = encodeHintRow r.1 F.hintOut.length (L.filter fun w => !isValid F.hintOut w) := by
  rcases (Fast.castRow_spec nid r dflt F).2 with ⟨hr, hm⟩ | ⟨L, hrs, hL, hrf, hmk, hne, hr, hm⟩
  · rw [hm] at h
    exact .inl ⟨hr, List.mem_singleton.1 h⟩
  · rw [hm] at h
    exact .inr ⟨L, hL, hmk, hne, hrf, hr, List.mem_singleton.1 h⟩

variable [ConsensusValSerial] in
/-- The row cast. -/
theorem Fast.castRow_new {nid : ℕ} {r : Row} {dflt : ByteString} {F : Fast} {b : Row}
    (h : (F.castRow nid r dflt).1.grp.row = some b) :
    (b = r ∧ (F.castRow nid r dflt).2 = [dflt]) ∨
      ∃ L, F.rowResent = false ∧ r.2 = RowBody.full L ∧ nodesOfMask (maskOfNodes r.1) = r.1 ∧
        b = (r.1, RowBody.full (F.hintOut ++ L.filter fun w => !isValid F.hintOut w)) ∧
        (F.castRow nid r dflt).2 =
          [encodeHintRow r.1 F.hintOut.length (L.filter fun w => !isValid F.hintOut w)] := by
  rcases (Fast.castRow_spec nid r dflt F).2 with ⟨hr, hm⟩ | ⟨L, hrs, hL, hrf, hmk, hne, hr, hm⟩
  · rw [hr] at h
    exact .inl ⟨(Option.some.inj h).symm, hm⟩
  · rw [hr] at h
    exact .inr ⟨L, hrs, hL, hmk, (Option.some.inj h).symm, hm⟩

variable [ConsensusValSerial] in
/-- The row cast has the nodes of the given one, valid votes, and its kind of body. -/
theorem Fast.castRow_row {nid : ℕ} {r : Row} {dflt : ByteString} {F : Fast}
    {votes : List ConsensusVal} (hH : F.hintOut ⊆ votes)
    (hL : ∀ L, r.2 = RowBody.full L → L ⊆ votes) {b : Row}
    (h : (F.castRow nid r dflt).1.grp.row = some b) :
    b.1 = r.1 ∧ (∀ L, b.2 = RowBody.full L → L ⊆ votes) ∧
      ((∃ L, r.2 = RowBody.full L) → ∃ L, b.2 = RowBody.full L) ∧
      ((∃ P, r.2 = RowBody.pref P) → ∃ P, b.2 = RowBody.pref P) := by
  rcases Fast.castRow_new h with ⟨rfl, -⟩ | ⟨L, -, hL', -, rfl, -⟩
  · exact ⟨rfl, hL, id, id⟩
  · refine ⟨rfl, fun K hK => ?_, fun _ => ⟨_, rfl⟩, fun ⟨P, hP⟩ => ?_⟩
    · obtain rfl : _ = K := RowBody.full.inj hK
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hH hx
      · exact hL L hL' (List.mem_filter.1 hx).1
    · rw [hL'] at hP
      cases hP

variable [ConsensusValSerial] in
/-- The row cast is sent: as given, or as a reference to the early candidate values. -/
theorem Fast.castRow_sent_plain (nid : ℕ) (r : Row) (F : Fast) (proposal : Option ConsensusVal) :
    ∃ b, (F.castRow nid r (encodeCast r)).1.grp.row = some b ∧
      (encodeCast b ∈ (F.castRow nid r (encodeCast r)).2 ∨
        (∃ v L, proposal = some v ∧ b = (b.1, RowBody.full (v :: L)) ∧
          encodeCastOwn b.1 v L ∈ (F.castRow nid r (encodeCast r)).2) ∨
        ∃ late, b = (b.1, RowBody.full (F.hintOut ++ late)) ∧ nodesOfMask (maskOfNodes b.1) = b.1 ∧
          encodeHintRow b.1 F.hintOut.length late ∈ (F.castRow nid r (encodeCast r)).2) := by
  rcases (Fast.castRow_spec nid r (encodeCast r) F).2 with ⟨hr, hm⟩ | ⟨K, hrs, hK, hrf, hmk, hne, hr, hm⟩
  · exact ⟨_, hr, .inl (by rw [hm]; exact List.mem_singleton_self _)⟩
  · exact ⟨_, hr, .inr (.inr ⟨_, rfl, hmk, by rw [hm]; exact List.mem_singleton_self _⟩)⟩

variable [ConsensusValSerial] in
/-- The own-input-omitted row cast is sent: as given, or as a reference to the early candidate values. -/
theorem Fast.castRow_sent_own (nid : ℕ) (S : List ℕ) (v : ConsensusVal) (L : List ConsensusVal)
    (F : Fast) (proposal : Option ConsensusVal) (hp : proposal = some v) :
    ∃ b, (F.castRow nid (S, RowBody.full (v :: L)) (encodeCastOwn S v L)).1.grp.row = some b ∧
      (encodeCast b ∈ (F.castRow nid (S, RowBody.full (v :: L)) (encodeCastOwn S v L)).2 ∨
        (∃ v' L', proposal = some v' ∧ b = (b.1, RowBody.full (v' :: L')) ∧
          encodeCastOwn b.1 v' L' ∈
            (F.castRow nid (S, RowBody.full (v :: L)) (encodeCastOwn S v L)).2) ∨
        ∃ late, b = (b.1, RowBody.full (F.hintOut ++ late)) ∧ nodesOfMask (maskOfNodes b.1) = b.1 ∧
          encodeHintRow b.1 F.hintOut.length late ∈
            (F.castRow nid (S, RowBody.full (v :: L)) (encodeCastOwn S v L)).2) := by
  rcases (Fast.castRow_spec nid (S, RowBody.full (v :: L)) (encodeCastOwn S v L) F).2 with
    ⟨hr, hm⟩ | ⟨K, hrs, hK, hrf, hmk, hne, hr, hm⟩
  · exact ⟨_, hr, .inr (.inl ⟨v, L, hp, rfl, by rw [hm]; exact List.mem_singleton_self _⟩)⟩
  · exact ⟨_, hr, .inr (.inr ⟨_, rfl, hmk, by rw [hm]; exact List.mem_singleton_self _⟩)⟩

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem hintCands_subset (proposal : Option ConsensusVal) (l : List ConsensusVal) :
    hintCands proposal l ⊆ l := by
  unfold hintCands
  cases proposal with
  | none => exact List.nil_subset _
  | some pv =>
    intro x hx
    exact (List.mem_filter.1 hx).1

variable [ConsensusValSerial] in
/-- A step of the early broadcast: nothing, or new candidate values among the valid votes, sent by a node
that has not voted. -/
theorem Fast.hintStep_spec (proposal : Option ConsensusVal) (votes : List ConsensusVal) (F : Fast) :
    ((F.hintStep proposal votes).1 = (F.hintOut, F.hintSeen) ∧ (F.hintStep proposal votes).2 = []) ∨
      ∃ fresh, F.vote = none ∧ fresh ⊆ votes ∧
        (F.hintStep proposal votes).1.1 = F.hintOut ++ fresh ∧
        (F.hintStep proposal votes).2 = [encodeHint F.hintOut.length fresh] := by
  unfold Fast.hintStep
  dsimp only
  split_ifs with h1 h2
  · refine .inr ⟨_, ?_, ?_, rfl, rfl⟩
    · simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h1
      exact h1.1.2
    · exact fun x hx => List.take_subset _ _ (hintCands_subset _ _ hx)
  · exact .inl ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩

variable [ConsensusValSerial] in
/-- A payload of the early broadcast carries new candidate values, of a node that has not voted. -/
theorem Fast.mem_hintStep {proposal : Option ConsensusVal} {votes : List ConsensusVal} {F : Fast}
    {p : ByteString} (h : p ∈ (F.hintStep proposal votes).2) :
    ∃ fresh, F.vote = none ∧ fresh ⊆ votes ∧
      (F.hintStep proposal votes).1.1 = F.hintOut ++ fresh ∧ p = encodeHint F.hintOut.length fresh := by
  rcases Fast.hintStep_spec proposal votes F with ⟨-, hm⟩ | ⟨fresh, hv, hsub, ho, hm⟩
  · rw [hm] at h
    cases h
  · rw [hm] at h
    exact ⟨fresh, hv, hsub, ho, List.mem_singleton.1 h⟩

/-- The early candidate values, recorded and sent, are the same. -/
def Fast.SameHints (F F' : Fast) : Prop :=
  F'.hintOut = F.hintOut ∧ F'.hintMsgs = F.hintMsgs ∧ F'.hintRowMsgs = F.hintRowMsgs

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem Fast.recvVote_same (src : ℕ) (o : Option ConsensusVal) (F : Fast) :
    Fast.SameHints F (F.recvVote src o) := by
  unfold Fast.recvVote
  split_ifs <;> exact ⟨rfl, rfl, rfl⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem Fast.recvInput_same (src : ℕ) (v : ConsensusVal) (F : Fast) :
    Fast.SameHints F (F.recvInput src v) := by
  unfold Fast.recvInput
  dsimp only
  split_ifs
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨(Fast.recvVote_same _ _ _).1, (Fast.recvVote_same _ _ _).2.1, (Fast.recvVote_same _ _ _).2.2⟩
  · exact ⟨rfl, rfl, rfl⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem Fast.recvVoteOwn_same (src : ℕ) (F : Fast) : Fast.SameHints F (F.recvVoteOwn src) := by
  unfold Fast.recvVoteOwn
  dsimp only
  split <;> split_ifs <;> first | exact ⟨rfl, rfl, rfl⟩ | exact ⟨(Fast.recvVote_same _ _ _).1, (Fast.recvVote_same _ _ _).2.1, (Fast.recvVote_same _ _ _).2.2⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem Fast.recvOwnRow_same (src : ℕ) (b : FullRow) (F : Fast) :
    Fast.SameHints F (F.recvOwnRow src b) := by
  unfold Fast.recvOwnRow
  exact ⟨(Fast.recvVote_same _ _ _).1, (Fast.recvVote_same _ _ _).2.1, (Fast.recvVote_same _ _ _).2.2⟩

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeHint_some {p : ByteString} {h : ℕ × List ConsensusVal} (hd : decodeHint p = some h) :
    ∃ q, p = 253 :: 17 :: q := by
  unfold decodeHint at hd
  split at hd
  · exact ⟨_, rfl⟩
  · cases hd

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeHintRow_some {n : ℕ} {p : ByteString} {h : List ℕ × ℕ × List ConsensusVal}
    (hd : decodeHintRow n p = some h) : ∃ q, p = 253 :: 18 :: q := by
  unfold decodeHintRow at hd
  split at hd
  · exact ⟨_, rfl⟩
  · cases hd

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeHintRow_length {n : ℕ} {p : ByteString} {h : List ℕ × ℕ × List ConsensusVal}
    (hd : decodeHintRow n p = some h) : h.1.length ≤ n := by
  unfold decodeHintRow at hd
  split at hd
  · obtain ⟨m, -, hd⟩ := Option.bind_eq_some_iff.1 hd
    split_ifs at hd with hm
    obtain ⟨k, -, hd⟩ := Option.bind_eq_some_iff.1 hd
    obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 hd
    exact hm
  · cases hd

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeHint_encodeHintRow (S : List ℕ) (c : ℕ) (late : List ConsensusVal) :
    decodeHint (encodeHintRow S c late) = none := by
  first | rfl | simp [encodeHintRow, decodeHint]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeHintRow_encodeHint (n off : ℕ) (vals : List ConsensusVal) :
    decodeHintRow n (encodeHint off vals) = none := by
  first | rfl | simp [encodeHint, decodeHintRow]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeActivated_encodeHint (off : ℕ) (vals : List ConsensusVal) :
    decodeActivated (encodeHint off vals) = none := by
  first | rfl | simp [encodeHint, decodeActivated]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeActivated_encodeHintRow (S : List ℕ) (c : ℕ) (late : List ConsensusVal) :
    decodeActivated (encodeHintRow S c late) = none := by
  first | rfl | simp [encodeHintRow, decodeActivated]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeVoteSome_encodeHint (off : ℕ) (vals : List ConsensusVal) :
    decodeVoteSome (encodeHint off vals) = none := by
  first | rfl | simp [encodeHint, decodeVoteSome]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeVoteSome_encodeHintRow (S : List ℕ) (c : ℕ) (late : List ConsensusVal) :
    decodeVoteSome (encodeHintRow S c late) = none := by
  first | rfl | simp [encodeHintRow, decodeVoteSome]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeRow_encodeHint (n : ℕ) (off : ℕ) (vals : List ConsensusVal) :
    decodeRow n (encodeHint off vals) = none := by
  first | rfl | simp [encodeHint, decodeRow]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeRow_encodeHintRow (n : ℕ) (S : List ℕ) (c : ℕ) (late : List ConsensusVal) :
    decodeRow n (encodeHintRow S c late) = none := by
  first | rfl | simp [encodeHintRow, decodeRow]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeOwnRow_encodeHint (n : ℕ) (off : ℕ) (vals : List ConsensusVal) :
    decodeOwnRow n (encodeHint off vals) = none := by
  first | rfl | simp [encodeHint, decodeOwnRow]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeOwnRow_encodeHintRow (n : ℕ) (S : List ℕ) (c : ℕ) (late : List ConsensusVal) :
    decodeOwnRow n (encodeHintRow S c late) = none := by
  first | rfl | simp [encodeHintRow, decodeOwnRow]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeBallot_encodeHint (n : ℕ) (off : ℕ) (vals : List ConsensusVal) :
    decodeBallot n (encodeHint off vals) = none := by
  first | rfl | simp [encodeHint, decodeBallot]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeBallot_encodeHintRow (n : ℕ) (S : List ℕ) (c : ℕ) (late : List ConsensusVal) :
    decodeBallot n (encodeHintRow S c late) = none := by
  first | rfl | simp [encodeHintRow, decodeBallot]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeAck_encodeHint (n : ℕ) (off : ℕ) (vals : List ConsensusVal) :
    decodeAck n (encodeHint off vals) = none := by
  first | rfl | simp [encodeHint, decodeAck]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeAck_encodeHintRow (n : ℕ) (S : List ℕ) (c : ℕ) (late : List ConsensusVal) :
    decodeAck n (encodeHintRow S c late) = none := by
  first | rfl | simp [encodeHintRow, decodeAck]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
/-- A row that refers to early candidate values leaves a vote of its sender recorded. -/
theorem Fast.recvHints_vote {n src : ℕ} {p : ByteString} {F : Fast}
    {h : List ℕ × ℕ × List ConsensusVal} (hd : decodeHint p = none)
    (hr : decodeHintRow n p = some h) : ∃ w, (src, w) ∈ (F.recvHints n src p).voteMsgs := by
  have hC : ∃ w, (src, w) ∈ (F.recvVote src none).voteMsgs := by
    unfold Fast.recvVote
    split_ifs with h'
    · rw [inNats_iff] at h'
      obtain ⟨⟨a, w⟩, h1, rfl⟩ := List.mem_map.1 h'
      exact ⟨w, h1⟩
    · exact ⟨none, List.mem_append_right _ (List.mem_singleton_self _)⟩
  obtain ⟨w, hw⟩ := hC
  unfold Fast.recvHints
  rw [hd]
  dsimp only
  rw [hr]
  dsimp only
  unfold Fast.recvHintRow
  exact ⟨w, (Fast.resolveHintRow_spec _ _).1.voteSub ((Fast.noteHintRow_spec _ _ _).1.voteSub hw)⟩

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
/-- The row sent again is the row of the node, which has voted blank. -/
theorem Fast.mem_resend {F : Fast} {p : ByteString} (h : p ∈ F.resend) :
    ∃ b, F.grp.row = some b ∧ F.vote = some none ∧ p = encodeCast b := by
  unfold Fast.resend at h
  split at h
  · next b hb hv => exact ⟨b, hb, hv, List.mem_singleton.1 h⟩
  · simp at h

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem Fast.resend_mem {F : Fast} {b : Row} (hb : F.grp.row = some b) (hv : F.vote = some none) :
    encodeCast b ∈ F.resend := by
  unfold Fast.resend
  rw [hb, hv]
  exact List.mem_singleton_self _

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeHintVote_some {p : ByteString} {k : ℕ} (hd : decodeHintVote p = some k) :
    ∃ q, p = 253 :: 19 :: q := by
  unfold decodeHintVote at hd
  split at hd
  · exact ⟨_, rfl⟩
  · cases hd

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeHintVote_encodeHintVote (k : ℕ) : decodeHintVote (encodeHintVote k) = some k := by
  have h := Serialize.decodeNat_encodeNat k []
  rw [List.append_nil] at h
  simp only [encodeHintVote, decodeHintVote, h, Option.map_some]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeHintVote_encodeHint (off : ℕ) (vals : List ConsensusVal) :
    decodeHintVote (encodeHint off vals) = none := by
  first | rfl | simp [encodeHint, decodeHintVote]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeHintVote_encodeHintRow (S : List ℕ) (c : ℕ) (late : List ConsensusVal) :
    decodeHintVote (encodeHintRow S c late) = none := by
  first | rfl | simp [encodeHintRow, decodeHintVote]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeHint_encodeHintVote (k : ℕ) : decodeHint (encodeHintVote k) = none := by
  first | rfl | simp [encodeHintVote, decodeHint]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeHintRow_encodeHintVote (n k : ℕ) : decodeHintRow n (encodeHintVote k) = none := by
  first | rfl | simp [encodeHintVote, decodeHintRow]

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeActivated_encodeHintVote (k : ℕ) : decodeActivated (encodeHintVote k) = none := by
  first | rfl | simp [encodeHintVote, decodeActivated]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeVoteSome_encodeHintVote (k : ℕ) : decodeVoteSome (encodeHintVote k) = none := by
  first | rfl | simp [encodeHintVote, decodeVoteSome]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeRow_encodeHintVote (n k : ℕ) : decodeRow n (encodeHintVote k) = none := by
  first | rfl | simp [encodeHintVote, decodeRow]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeOwnRow_encodeHintVote (n k : ℕ) : decodeOwnRow n (encodeHintVote k) = none := by
  first | rfl | simp [encodeHintVote, decodeOwnRow]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeBallot_encodeHintVote (n k : ℕ) : decodeBallot n (encodeHintVote k) = none := by
  first | rfl | simp [encodeHintVote, decodeBallot]

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeAck_encodeHintVote (n k : ℕ) : decodeAck n (encodeHintVote k) = none := by
  first | rfl | simp [encodeHintVote, decodeAck]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
/-- The index found for `v` holds `v`. -/
theorem hintIndex_spec {v : ConsensusVal} {l : List ConsensusVal} {k : ℕ}
    (h : hintIndex v l = some k) : l[k]? = some v := by
  induction l generalizing k with
  | nil => cases h
  | cons w l ih =>
    unfold hintIndex at h
    split_ifs at h with hw
    · cases h
      rw [bytesEqual_eq, decide_eq_true_eq, encode_inj_iff] at hw
      rw [hw]
      rfl
    · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ih hj

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
/-- The payload of a vote: the value, or the index of an early candidate value that is it; the latter
only by a node that has not had the chance to send its vote again. -/
theorem Fast.voteMsg_spec (v : ConsensusVal) (F : Fast) :
    F.voteMsg v = encodeVote (some v) ∨
      ∃ k, F.rowResent = false ∧ F.voteTicks = 0 ∧ F.hintOut[k]? = some v ∧
        F.voteMsg v = encodeHintVote k := by
  unfold Fast.voteMsg
  split_ifs with hc
  · cases hi : hintIndex v F.hintOut with
    | none => exact .inl rfl
    | some k =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
      exact .inr ⟨k, hc.1, hc.2, hintIndex_spec hi, rfl⟩
  · exact .inl rfl

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
/-- The vote sent again is the vote of the node. -/
theorem Fast.mem_revote {F : Fast} {p : ByteString} (h : p ∈ F.revote) :
    ∃ o, F.vote = some o ∧ p = encodeVote o := by
  unfold Fast.revote at h
  split at h
  · next v hv => exact ⟨some v, hv, List.mem_singleton.1 h⟩
  · simp at h

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem Fast.revote_mem {F : Fast} {v : ConsensusVal} (hv : F.vote = some (some v)) :
    encodeVote (some v) ∈ F.revote := by
  unfold Fast.revote
  rw [hv]
  exact List.mem_singleton_self _

end Das
