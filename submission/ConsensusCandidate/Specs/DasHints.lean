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
  hintCount : F'.hintCount = F.hintCount
  hintFinalSent : F'.hintFinalSent = F.hintFinalSent
  row : F'.grp.row = F.grp.row
  state : F'.grp.state = F.grp.state
  stateSent : F'.grp.stateSent = F.grp.stateSent
  ownRowMsgs : F'.grp.ownRowMsgs = F.grp.ownRowMsgs
  stateMsgs : F'.grp.stateMsgs = F.grp.stateMsgs
  rowAckMsgs : F'.grp.rowAckMsgs = F.grp.rowAckMsgs
  ekrStubMsgs : F'.grp.ekrStubMsgs = F.grp.ekrStubMsgs
  ackSub : F.grp.ackMsgs ⊆ F'.grp.ackMsgs
  ackNew : ∀ e ∈ F'.grp.ackMsgs, e ∈ F.grp.ackMsgs ∨
    (e.1 ∈ F.grp.rowAckMsgs ∧ ∃ b, (e.1, b) ∈ F'.grp.rowMsgs ∧ e = (e.1, b.1))
  voteSub : F.voteMsgs ⊆ F'.voteMsgs
  rowSub : F.grp.rowMsgs ⊆ F'.grp.rowMsgs
  hintSub : F.hintMsgs ⊆ F'.hintMsgs
  hintFinalSub : F.hintFinalMsgs ⊆ F'.hintFinalMsgs
  hint0Sub : F.hint0Recv ⊆ F'.hint0Recv
  hint1Sub : F.hint1Recv ⊆ F'.hint1Recv
  hintRowSub : F.hintRowMsgs ⊆ F'.hintRowMsgs
  preNomOut : F'.preNomOut = F.preNomOut
  preNomSub : F.preNomMsgs ⊆ F'.preNomMsgs
  hintChunkSub : F.hintChunkMsgs ⊆ F'.hintChunkMsgs

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem Fast.HintKeep.refl (F : Fast) : Fast.HintKeep F F :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, List.Subset.refl _, fun _ h => .inl h, List.Subset.refl _, List.Subset.refl _,
    List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _,
    List.Subset.refl _, rfl, List.Subset.refl _, List.Subset.refl _⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem Fast.HintKeep.trans {F G H : Fast} (a : Fast.HintKeep F G) (b : Fast.HintKeep G H) :
    Fast.HintKeep F H :=
  ⟨b.voteTicks.trans a.voteTicks, b.rowResent.trans a.rowResent, b.inMsgs.trans a.inMsgs,
    b.inSent.trans a.inSent, b.pingSent.trans a.pingSent, b.pingMsgs.trans a.pingMsgs,
    b.vote.trans a.vote, b.voteOwnMsgs.trans a.voteOwnMsgs, b.lock.trans a.lock,
    b.bootTicks.trans a.bootTicks, b.hintOut.trans a.hintOut, b.hintSeen.trans a.hintSeen,
    b.hintCount.trans a.hintCount, b.hintFinalSent.trans a.hintFinalSent, b.row.trans a.row,
    b.state.trans a.state, b.stateSent.trans a.stateSent, b.ownRowMsgs.trans a.ownRowMsgs,
    b.stateMsgs.trans a.stateMsgs, b.rowAckMsgs.trans a.rowAckMsgs, b.ekrStubMsgs.trans a.ekrStubMsgs,
    fun _ h => b.ackSub (a.ackSub h), fun e he => by
      rcases b.ackNew e he with he | ⟨h1, b', hb', heq⟩
      · rcases a.ackNew e he with he | ⟨h1, b', hb', heq⟩
        · exact .inl he
        · exact .inr ⟨h1, b', b.rowSub hb', heq⟩
      · exact .inr ⟨a.rowAckMsgs ▸ h1, b', hb', heq⟩,
    fun _ h => b.voteSub (a.voteSub h), fun _ h => b.rowSub (a.rowSub h),
    fun _ h => b.hintSub (a.hintSub h), fun _ h => b.hintFinalSub (a.hintFinalSub h),
    fun _ h => b.hint0Sub (a.hint0Sub h), fun _ h => b.hint1Sub (a.hint1Sub h),
    fun _ h => b.hintRowSub (a.hintRowSub h), b.preNomOut.trans a.preNomOut,
    fun _ h => b.preNomSub (a.preNomSub h), fun _ h => b.hintChunkSub (a.hintChunkSub h)⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem Group.recvRow_spec (src : ℕ) (b : Row) (G : Group) :
    (G.recvRow src b).row = G.row ∧ (G.recvRow src b).state = G.state ∧
      (G.recvRow src b).stateSent = G.stateSent ∧
      (G.recvRow src b).ownRowMsgs = G.ownRowMsgs ∧
      (G.recvRow src b).stateMsgs = G.stateMsgs ∧ (G.recvRow src b).rowAckMsgs = G.rowAckMsgs ∧
      (G.recvRow src b).ekrStubMsgs = G.ekrStubMsgs ∧
      G.ackMsgs ⊆ (G.recvRow src b).ackMsgs ∧
      (∀ e ∈ (G.recvRow src b).ackMsgs, e ∈ G.ackMsgs ∨
        (e.1 ∈ G.rowAckMsgs ∧ ∃ b', (e.1, b') ∈ (G.recvRow src b).rowMsgs ∧ e = (e.1, b'.1))) ∧
      G.rowMsgs ⊆ (G.recvRow src b).rowMsgs ∧
      ∀ e ∈ (G.recvRow src b).rowMsgs, e ∈ G.rowMsgs ∨ e = (src, b) := by
  unfold Group.recvRow
  dsimp only
  split_ifs with h1 h2
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h,
      List.Subset.refl _, fun _ h => .inl h⟩
  · unfold Group.recvAck
    split_ifs
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h,
        List.subset_append_left _ _, fun _ h => (List.mem_append.1 h).imp id List.mem_singleton.1⟩
    · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.subset_append_left _ _, fun e he => ?_,
        List.subset_append_left _ _, fun _ h => (List.mem_append.1 h).imp id List.mem_singleton.1⟩
      rcases List.mem_append.1 he with he | he
      · exact .inl he
      · rw [List.mem_singleton.1 he]
        exact .inr ⟨(inNats_iff _ _).1 h2, b,
          List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h,
      List.subset_append_left _ _, fun _ h => (List.mem_append.1 h).imp id List.mem_singleton.1⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem Fast.recvVote_keep (src : ℕ) (o : Option ConsensusVal) (F : Fast) :
    Fast.HintKeep F (F.recvVote src o) ∧ (F.recvVote src o).hintMsgs = F.hintMsgs ∧
      (F.recvVote src o).hintFinalMsgs = F.hintFinalMsgs ∧
      (F.recvVote src o).hintRowMsgs = F.hintRowMsgs ∧ (F.recvVote src o).grp = F.grp ∧
      (∀ e ∈ (F.recvVote src o).voteMsgs, e ∈ F.voteMsgs ∨ e = (src, o)) ∧
      (F.recvVote src o).hintChunkMsgs = F.hintChunkMsgs := by
  unfold Fast.recvVote
  split_ifs
  · exact ⟨.refl _, rfl, rfl, rfl, rfl, fun _ h => .inl h, rfl⟩
  · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h, List.subset_append_left _ _,
      List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _,
      List.Subset.refl _, List.Subset.refl _, rfl, List.Subset.refl _, List.Subset.refl _⟩,
      rfl, rfl, rfl, rfl, fun _ h => (List.mem_append.1 h).imp id List.mem_singleton.1, rfl⟩

/-- Body resolved from early candidate values `H` and late body `b`. -/
def resolveHintBody [ConsensusValSerial] (H : List ConsensusVal) : RowBody → RowBody
  | .full late => .full (H ++ late)
  | .pref lateP => .pref (H.map ConsensusValSerial.encode ++ lateP)

/-- A row recorded from early candidate values: the values recorded for `src`, then the late body. -/
def Fast.HintRowOf [ConsensusValSerial] (src : ℕ) (F : Fast) (e : ℕ × Row) : Prop :=
  ∃ m ∈ F.hintRowMsgs, m.1 = src ∧
    ((∃ c h, m.2.2.1 = some c ∧ h ∈ F.hintMsgs ∧ h.1 = src ∧ h.2.length = c ∧
        e = (src, (m.2.1, resolveHintBody h.2 m.2.2.2))) ∨
      (∃ h, m.2.2.1 = none ∧ h ∈ F.hintFinalMsgs ∧ h.1 = src ∧
        e = (src, (m.2.1, resolveHintBody h.2 m.2.2.2))))

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem Fast.resolveHintRow_spec (src : ℕ) (F : Fast) :
    Fast.HintKeep F (F.resolveHintRow src) ∧ (F.resolveHintRow src).voteMsgs = F.voteMsgs ∧
      (F.resolveHintRow src).hintMsgs = F.hintMsgs ∧
      (F.resolveHintRow src).hintFinalMsgs = F.hintFinalMsgs ∧
      (F.resolveHintRow src).hintRowMsgs = F.hintRowMsgs ∧
      (∀ e ∈ (F.resolveHintRow src).grp.rowMsgs, e ∈ F.grp.rowMsgs ∨ Fast.HintRowOf src F e) ∧
      (F.resolveHintRow src).hintChunkMsgs = F.hintChunkMsgs := by
  unfold Fast.resolveHintRow
  cases hf : F.hintRowMsgs.find? (fun m => decide (m.1 = src)) with
  | none => exact ⟨.refl _, rfl, rfl, rfl, rfl, fun e h => .inl h, rfl⟩
  | some m =>
    dsimp only
    have hm := List.mem_of_find?_eq_some hf
    have hm1 : m.1 = src := by
      have := List.find?_some hf
      simpa using this
    cases hc : m.2.2.1 with
    | some c =>
      dsimp only
      cases hg : F.hintMsgs.find? (fun e => decide (e.1 = src) && decide (e.2.length = c)) with
      | none => exact ⟨.refl _, rfl, rfl, rfl, rfl, fun e h => .inl h, rfl⟩
      | some h =>
        dsimp only
        have hh := List.mem_of_find?_eq_some hg
        have hh1 : h.1 = src ∧ h.2.length = c := by
          have := List.find?_some hg
          simpa using this
        have hgo : ∀ (b : RowBody), b = resolveHintBody h.2 m.2.2.2 →
            Fast.HintKeep F { F with grp := F.grp.recvRow src (m.2.1, b) } ∧
              F.voteMsgs = F.voteMsgs ∧ F.hintMsgs = F.hintMsgs ∧
              F.hintFinalMsgs = F.hintFinalMsgs ∧ F.hintRowMsgs = F.hintRowMsgs ∧
              (∀ e ∈ (F.grp.recvRow src (m.2.1, b)).rowMsgs,
                e ∈ F.grp.rowMsgs ∨ Fast.HintRowOf src F e) ∧
              F.hintChunkMsgs = F.hintChunkMsgs := by
          intro b hb
          have hR := Group.recvRow_spec src (m.2.1, b) F.grp
          refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1, hR.2.2.2.2.2.1, hR.2.2.2.2.2.2.1,
            hR.2.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2.2.1, List.Subset.refl _, hR.2.2.2.2.2.2.2.2.2.1, List.Subset.refl _,
            List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _,
            rfl, List.Subset.refl _, List.Subset.refl _⟩,
            rfl, rfl, rfl, rfl, fun e he => ?_, rfl⟩
          rcases hR.2.2.2.2.2.2.2.2.2.2 e he with he | rfl
          · exact .inl he
          · exact .inr ⟨m, hm, hm1, .inl ⟨c, h, hc, hh, hh1.1, hh1.2, by rw [hb]⟩⟩
        exact hgo _ (by cases m.2.2.2 <;> rfl)
    | none =>
      dsimp only
      cases hg : F.hintFinalMsgs.find? (fun e => decide (e.1 = src)) with
      | none => exact ⟨.refl _, rfl, rfl, rfl, rfl, fun e h => .inl h, rfl⟩
      | some h =>
        dsimp only
        have hh := List.mem_of_find?_eq_some hg
        have hh1 : h.1 = src := by
          have := List.find?_some hg
          simpa using this
        have hgo : ∀ (b : RowBody), b = resolveHintBody h.2 m.2.2.2 →
            Fast.HintKeep F { F with grp := F.grp.recvRow src (m.2.1, b) } ∧
              F.voteMsgs = F.voteMsgs ∧ F.hintMsgs = F.hintMsgs ∧
              F.hintFinalMsgs = F.hintFinalMsgs ∧ F.hintRowMsgs = F.hintRowMsgs ∧
              (∀ e ∈ (F.grp.recvRow src (m.2.1, b)).rowMsgs,
                e ∈ F.grp.rowMsgs ∨ Fast.HintRowOf src F e) ∧
              F.hintChunkMsgs = F.hintChunkMsgs := by
          intro b hb
          have hR := Group.recvRow_spec src (m.2.1, b) F.grp
          refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1, hR.2.2.2.2.2.1, hR.2.2.2.2.2.2.1,
            hR.2.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2.2.1, List.Subset.refl _, hR.2.2.2.2.2.2.2.2.2.1, List.Subset.refl _,
            List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _,
            rfl, List.Subset.refl _, List.Subset.refl _⟩,
            rfl, rfl, rfl, rfl, fun e he => ?_, rfl⟩
          rcases hR.2.2.2.2.2.2.2.2.2.2 e he with he | rfl
          · exact .inl he
          · exact .inr ⟨m, hm, hm1, .inr ⟨h, hc, hh, hh1, by rw [hb]⟩⟩
        exact hgo _ (by cases m.2.2.2 <;> rfl)

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem Fast.hintBase_spec {src idx : ℕ} {F : Fast} {L : List ConsensusVal}
    (h : F.hintBase src idx = some L) :
    (idx = 0 ∧ L = []) ∨ (0 < idx ∧ (src, idx - 1, L) ∈ F.hintChunkMsgs) := by
  unfold Fast.hintBase at h
  split_ifs at h with h0
  · exact .inl ⟨h0, (Option.some.inj h).symm⟩
  · cases hf : F.hintChunkMsgs.find? (fun e => decide (e.1 = src) && decide (e.2.1 = idx - 1)) with
    | none => rw [hf] at h; cases h
    | some e =>
      rw [hf] at h
      have he := List.mem_of_find?_eq_some hf
      have he1 : e.1 = src ∧ e.2.1 = idx - 1 := by
        have := List.find?_some hf
        simpa using this
      have hL : e.2.2 = L := Option.some.inj h
      refine .inr ⟨Nat.pos_of_ne_zero h0, ?_⟩
      rcases e with ⟨s, k, v⟩
      dsimp only at he1 hL
      rw [← hL, ← he1.1, ← he1.2]
      exact he

/-- Early candidate values recorded for `src`: the values `vals`, after chunk `idx - 1` (or empty if `idx = 0`). -/
def Fast.HintOf (src idx : ℕ) (vals : List ConsensusVal) (F : Fast) (e : ℕ × List ConsensusVal) :
    Prop :=
  e.1 = src ∧ ((idx = 0 ∧ e.2 = vals) ∨ (0 < idx ∧ ∃ L, (src, idx - 1, L) ∈ F.hintChunkMsgs ∧ e.2 = L ++ vals))

omit [ConsensusParticipant] [ConsensusCommittee] in
private theorem Fast.addHintFinal_keep (src : ℕ) (L : List ConsensusVal) (F : Fast) :
    Fast.HintKeep F (F.addHintFinal src L) ∧ (F.addHintFinal src L).voteMsgs = F.voteMsgs ∧
      (F.addHintFinal src L).hintMsgs = F.hintMsgs ∧
      (F.addHintFinal src L).hintRowMsgs = F.hintRowMsgs ∧
      (∀ e ∈ (F.addHintFinal src L).hintFinalMsgs, e ∈ F.hintFinalMsgs ∨ e = (src, L)) ∧
      (F.addHintFinal src L).hintChunkMsgs = F.hintChunkMsgs := by
  unfold Fast.addHintFinal
  split_ifs
  · exact ⟨.refl _, rfl, rfl, rfl, fun _ h => .inl h, rfl⟩
  · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h, List.Subset.refl _, List.Subset.refl _,
      List.Subset.refl _, List.subset_append_left _ _, List.Subset.refl _, List.Subset.refl _,
      List.Subset.refl _, rfl, List.Subset.refl _, List.Subset.refl _⟩,
      rfl, rfl, rfl, fun _ h => (List.mem_append.1 h).imp id List.mem_singleton.1, rfl⟩

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem Fast.recvHint_spec (src : ℕ) (isFinal : Bool) (idx : ℕ) (vals : List ConsensusVal) (F : Fast) :
    Fast.HintKeep F (F.recvHint src isFinal idx vals) ∧
      (F.recvHint src isFinal idx vals).voteMsgs = F.voteMsgs ∧
      (F.recvHint src isFinal idx vals).hintRowMsgs = F.hintRowMsgs ∧
      (∀ e ∈ (F.recvHint src isFinal idx vals).hintMsgs, e ∈ F.hintMsgs ∨ Fast.HintOf src idx vals F e) ∧
      (∀ e ∈ (F.recvHint src isFinal idx vals).hintFinalMsgs, e ∈ F.hintFinalMsgs ∨
        (isFinal = true ∧ Fast.HintOf src idx vals F e)) ∧
      (idx = 0 → src ∈ (F.recvHint src isFinal idx vals).hint0Recv) ∧
      (0 < idx → src ∈ (F.recvHint src isFinal idx vals).hint1Recv) ∧
      (∀ e ∈ (F.recvHint src isFinal idx vals).grp.rowMsgs, e ∈ F.grp.rowMsgs ∨
        Fast.HintRowOf src (F.recvHint src isFinal idx vals) e) ∧
      (∀ e ∈ (F.recvHint src isFinal idx vals).hintChunkMsgs, e ∈ F.hintChunkMsgs ∨
        (e.1 = src ∧ e.2.1 = idx ∧ Fast.HintOf src idx vals F (e.1, e.2.2))) := by
  unfold Fast.recvHint
  dsimp only
  set F0 : Fast :=
    if idx = 0 then
      if inNats src F.hint0Recv then F else { F with hint0Recv := F.hint0Recv ++ [src] }
    else
      if inNats src F.hint1Recv then F else { F with hint1Recv := F.hint1Recv ++ [src] }
  have hF0 : Fast.HintKeep F F0 ∧ F0.voteMsgs = F.voteMsgs ∧ F0.hintMsgs = F.hintMsgs ∧
      F0.hintFinalMsgs = F.hintFinalMsgs ∧ F0.hintRowMsgs = F.hintRowMsgs ∧ F0.grp = F.grp ∧
      (idx = 0 → src ∈ F0.hint0Recv) ∧ (0 < idx → src ∈ F0.hint1Recv) ∧
      F0.hintChunkMsgs = F.hintChunkMsgs := by
    dsimp only [F0]
    split_ifs with h0 h1 h2
    · exact ⟨.refl _, rfl, rfl, rfl, rfl, rfl, fun _ => (inNats_iff _ _).1 h1, fun h => by omega, rfl⟩
    · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h, List.Subset.refl _, List.Subset.refl _,
        List.Subset.refl _, List.Subset.refl _, List.subset_append_left _ _, List.Subset.refl _,
        List.Subset.refl _, rfl, List.Subset.refl _, List.Subset.refl _⟩, rfl, rfl, rfl, rfl, rfl,
        fun _ => List.mem_append_right _ (List.mem_singleton_self _), fun h => by omega, rfl⟩
    · exact ⟨.refl _, rfl, rfl, rfl, rfl, rfl, fun h => absurd h h0, fun _ => (inNats_iff _ _).1 h2, rfl⟩
    · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h, List.Subset.refl _, List.Subset.refl _,
        List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, List.subset_append_left _ _,
        List.Subset.refl _, rfl, List.Subset.refl _, List.Subset.refl _⟩, rfl, rfl, rfl, rfl, rfl,
        fun h => absurd h h0, fun _ => List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
  cases hb : F0.hintBase src idx with
  | none =>
    dsimp only
    exact ⟨hF0.1, hF0.2.1, hF0.2.2.2.2.1, fun _ h => .inl (hF0.2.2.1 ▸ h),
      fun _ h => .inl (hF0.2.2.2.1 ▸ h), hF0.2.2.2.2.2.2.1, hF0.2.2.2.2.2.2.2.1,
      fun _ h => .inl (hF0.2.2.2.2.2.1 ▸ h), fun _ h => .inl (hF0.2.2.2.2.2.2.2.2 ▸ h)⟩
  | some L =>
    dsimp only
    have hA : Fast.HintKeep F0 (F0.addHint src idx (L ++ vals)) :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h, List.Subset.refl _, List.Subset.refl _,
        List.subset_append_left _ _, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _,
        List.Subset.refl _, rfl, List.Subset.refl _, List.subset_append_left _ _⟩
    set F1 := F0.addHint src idx (L ++ vals)
    set F2 := if isFinal then F1.addHintFinal src (L ++ vals) else F1
    have hF2 : Fast.HintKeep F1 F2 ∧ F2.voteMsgs = F1.voteMsgs ∧ F2.hintMsgs = F1.hintMsgs ∧
        F2.hintRowMsgs = F1.hintRowMsgs ∧ F2.grp = F1.grp ∧
        (∀ e ∈ F2.hintFinalMsgs, e ∈ F1.hintFinalMsgs ∨ (isFinal = true ∧ e = (src, L ++ vals))) ∧
        F2.hintChunkMsgs = F1.hintChunkMsgs := by
      dsimp only [F2]
      cases isFinal with
      | false => exact ⟨.refl _, rfl, rfl, rfl, rfl, fun _ h => .inl h, rfl⟩
      | true =>
        have hAF := Fast.addHintFinal_keep src (L ++ vals) F1
        have hgrp : (F1.addHintFinal src (L ++ vals)).grp = F1.grp := by
          unfold Fast.addHintFinal; split_ifs <;> rfl
        exact ⟨hAF.1, hAF.2.1, hAF.2.2.1, hAF.2.2.2.1, hgrp,
          fun e he => (hAF.2.2.2.2.1 e he).imp id fun heq => ⟨rfl, heq⟩, hAF.2.2.2.2.2⟩
    have hS := Fast.resolveHintRow_spec src F2
    have hK : Fast.HintKeep F (F2.resolveHintRow src) :=
      ((hF0.1.trans hA).trans hF2.1).trans hS.1
    have hHO : Fast.HintOf src idx vals F (src, L ++ vals) := by
      refine ⟨rfl, ?_⟩
      rcases Fast.hintBase_spec hb with ⟨h0, rfl⟩ | ⟨hpos, hm⟩
      · exact .inl ⟨h0, rfl⟩
      · exact .inr ⟨hpos, L, hF0.2.2.2.2.2.2.2.2 ▸ hm, rfl⟩
    refine ⟨hK, ?_, ?_, fun e he => ?_, fun e he => ?_, fun h0 => ?_, fun hp => ?_, fun e he => ?_, fun e he => ?_⟩
    · rw [hS.2.1, hF2.2.1]; exact hF0.2.1
    · rw [hS.2.2.2.2.1, hF2.2.2.2.1]; exact hF0.2.2.2.2.1
    · rw [hS.2.2.1, hF2.2.2.1] at he
      rcases List.mem_append.1 he with he | he
      · exact .inl (hF0.2.2.1 ▸ he)
      · rw [List.mem_singleton.1 he]; exact .inr hHO
    · rw [hS.2.2.2.1] at he
      rcases hF2.2.2.2.2.2.1 e he with he | ⟨hf, rfl⟩
      · exact .inl (hF0.2.2.2.1 ▸ he)
      · exact .inr ⟨hf, hHO⟩
    · exact hS.1.hint0Sub (hF2.1.hint0Sub (hA.hint0Sub (hF0.2.2.2.2.2.2.1 h0)))
    · exact hS.1.hint1Sub (hF2.1.hint1Sub (hA.hint1Sub (hF0.2.2.2.2.2.2.2.1 hp)))
    · rcases hS.2.2.2.2.2.1 e he with he | ⟨m, hm, hm1, hbody⟩
      · rw [hF2.2.2.2.2.1] at he; exact .inl (hF0.2.2.2.2.2.1 ▸ he)
      · rcases hbody with ⟨c, h, hc, hh, h1, h2, h3⟩ | ⟨h, hc, hh, h1, h2⟩
        · exact .inr ⟨m, hS.2.2.2.2.1.symm ▸ hm, hm1, .inl ⟨c, h, hc, hS.2.2.1.symm ▸ hh, h1, h2, h3⟩⟩
        · exact .inr ⟨m, hS.2.2.2.2.1.symm ▸ hm, hm1, .inr ⟨h, hc, hS.2.2.2.1.symm ▸ hh, h1, h2⟩⟩
    · rw [hS.2.2.2.2.2.2, hF2.2.2.2.2.2.2] at he
      rcases List.mem_append.1 he with he | he
      · exact .inl (hF0.2.2.2.2.2.2.2.2 ▸ he)
      · rw [List.mem_singleton.1 he]; exact .inr ⟨rfl, rfl, hHO⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem Fast.noteHintRow_spec (src : ℕ) (b : List ℕ × Option ℕ × RowBody) (F : Fast) :
    Fast.HintKeep F (F.noteHintRow src b) ∧ (F.noteHintRow src b).voteMsgs = F.voteMsgs ∧
      (F.noteHintRow src b).hintMsgs = F.hintMsgs ∧
      (F.noteHintRow src b).hintFinalMsgs = F.hintFinalMsgs ∧ (F.noteHintRow src b).grp = F.grp ∧
      (∀ e ∈ (F.noteHintRow src b).hintRowMsgs, e ∈ F.hintRowMsgs ∨ e = (src, b)) ∧
      (F.noteHintRow src b).hintChunkMsgs = F.hintChunkMsgs := by
  unfold Fast.noteHintRow
  split_ifs
  · exact ⟨.refl _, rfl, rfl, rfl, rfl, fun _ h => .inl h, rfl⟩
  · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h, List.Subset.refl _, List.Subset.refl _,
      List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _,
      List.subset_append_left _ _, rfl, List.Subset.refl _, List.Subset.refl _⟩,
      rfl, rfl, rfl, rfl, fun _ h => (List.mem_append.1 h).imp id List.mem_singleton.1, rfl⟩

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem Fast.recvHintRow_spec (src : ℕ) (b : List ℕ × Option ℕ × RowBody) (F : Fast) :
    Fast.HintKeep F (F.recvHintRow src b) ∧ (F.recvHintRow src b).hintMsgs = F.hintMsgs ∧
      (F.recvHintRow src b).hintFinalMsgs = F.hintFinalMsgs ∧
      (∀ e ∈ (F.recvHintRow src b).voteMsgs, e ∈ F.voteMsgs ∨ e = (src, none)) ∧
      (∀ e ∈ (F.recvHintRow src b).hintRowMsgs, e ∈ F.hintRowMsgs ∨ e = (src, b)) ∧
      (∀ e ∈ (F.recvHintRow src b).grp.rowMsgs, e ∈ F.grp.rowMsgs ∨
        Fast.HintRowOf src (F.recvHintRow src b) e) ∧
      (F.recvHintRow src b).hintChunkMsgs = F.hintChunkMsgs := by
  unfold Fast.recvHintRow
  have hV := Fast.recvVote_keep src none F
  have hN := Fast.noteHintRow_spec src b (F.recvVote src none)
  have hS := Fast.resolveHintRow_spec src ((F.recvVote src none).noteHintRow src b)
  refine ⟨(hV.1.trans hN.1).trans hS.1, ?_, ?_, fun e he => ?_, fun e he => ?_, fun e he => ?_, ?_⟩
  · rw [hS.2.2.1, hN.2.2.1, hV.2.1]
  · rw [hS.2.2.2.1, hN.2.2.2.1, hV.2.2.1]
  · rw [hS.2.1, hN.2.1] at he
    exact hV.2.2.2.2.2.1 e he
  · rw [hS.2.2.2.2.1] at he
    rcases hN.2.2.2.2.2.1 e he with he | he
    · exact .inl (hV.2.2.2.1 ▸ he)
    · exact .inr he
  · rcases hS.2.2.2.2.2.1 e he with he | ⟨m, hm, hm1, hbody⟩
    · rw [hN.2.2.2.2.1, hV.2.2.2.2.1] at he
      exact .inl he
    · rcases hbody with ⟨c, h, hc, hh, h1, h2, h3⟩ | ⟨h, hc, hh, h1, h2⟩
      · exact .inr ⟨m, hS.2.2.2.2.1 ▸ hm, hm1, .inl ⟨c, h, hc, hS.2.2.1 ▸ hh, h1, h2, h3⟩⟩
      · exact .inr ⟨m, hS.2.2.2.2.1 ▸ hm, hm1, .inr ⟨h, hc, hS.2.2.2.1 ▸ hh, h1, h2⟩⟩
  · rw [hS.2.2.2.2.2.2, hN.2.2.2.2.2.2, hV.2.2.2.2.2.2]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
/-- A successful resolution uses a hint list from the same sender. -/
theorem Fast.recvHintVote_spec (src k : ℕ) (F : Fast) :
    Fast.HintKeep F (F.recvHintVote src k) ∧ (F.recvHintVote src k).hintMsgs = F.hintMsgs ∧
      (F.recvHintVote src k).hintFinalMsgs = F.hintFinalMsgs ∧
      (F.recvHintVote src k).hintRowMsgs = F.hintRowMsgs ∧ (F.recvHintVote src k).grp = F.grp ∧
      (∀ e ∈ (F.recvHintVote src k).voteMsgs, e ∈ F.voteMsgs ∨
        ∃ h ∈ F.hintMsgs, ∃ w, h.1 = src ∧ hintVoteAt h.2 k = some w ∧ e = (src, some w)) ∧
      (F.recvHintVote src k).hintChunkMsgs = F.hintChunkMsgs := by
  unfold Fast.recvHintVote
  cases hf : F.hintMsgs.findSome? fun e => if e.1 = src then hintVoteAt e.2 k else none with
  | none => exact ⟨.refl _, rfl, rfl, rfl, rfl, fun _ h => .inl h, rfl⟩
  | some v =>
    dsimp only
    obtain ⟨h, hh, hv⟩ := List.exists_of_findSome?_eq_some hf
    have hsrc : h.1 = src := by
      by_contra hne
      rw [if_neg hne] at hv
      cases hv
    rw [if_pos hsrc] at hv
    have hS := Fast.recvVote_keep src (some v) F
    exact ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1, fun e he =>
      (hS.2.2.2.2.2.1 e he).imp id fun x => ⟨h, hh, v, hsrc, hv, x⟩, hS.2.2.2.2.2.2⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
/-- Recording a pre-nominated value keeps all other fields and adds at most `(src, v)`. -/
theorem Fast.recvPreNom_spec (src : ℕ) (v : ConsensusVal) (F : Fast) :
    Fast.HintKeep F (F.recvPreNom src v) ∧ (F.recvPreNom src v).voteMsgs = F.voteMsgs ∧
      (F.recvPreNom src v).hintMsgs = F.hintMsgs ∧
      (F.recvPreNom src v).hintFinalMsgs = F.hintFinalMsgs ∧
      (F.recvPreNom src v).hintRowMsgs = F.hintRowMsgs ∧ (F.recvPreNom src v).grp = F.grp ∧
      (∀ e ∈ (F.recvPreNom src v).preNomMsgs, e ∈ F.preNomMsgs ∨ e = (src, v)) ∧
      (F.recvPreNom src v).hintChunkMsgs = F.hintChunkMsgs := by
  unfold Fast.recvPreNom
  split_ifs
  · exact ⟨.refl _, rfl, rfl, rfl, rfl, rfl, fun _ h => .inl h, rfl⟩
  · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h, List.Subset.refl _, List.Subset.refl _,
      List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _,
      List.Subset.refl _, rfl, List.subset_append_left _ _, List.Subset.refl _⟩,
      rfl, rfl, rfl, rfl, rfl, fun _ h => (List.mem_append.1 h).imp id List.mem_singleton.1, rfl⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
/-- Recording a hint-indexed pre-nomination records the value found at index `k` for `src`. -/
theorem Fast.recvPreNomHint_spec (src k : ℕ) (F : Fast) :
    Fast.HintKeep F (F.recvPreNomHint src k) ∧ (F.recvPreNomHint src k).voteMsgs = F.voteMsgs ∧
      (F.recvPreNomHint src k).hintMsgs = F.hintMsgs ∧
      (F.recvPreNomHint src k).hintFinalMsgs = F.hintFinalMsgs ∧
      (F.recvPreNomHint src k).hintRowMsgs = F.hintRowMsgs ∧ (F.recvPreNomHint src k).grp = F.grp ∧
      (∀ e ∈ (F.recvPreNomHint src k).preNomMsgs, e ∈ F.preNomMsgs ∨
        ∃ h ∈ F.hintMsgs, ∃ w, h.1 = src ∧ h.2[k]? = some w ∧ e = (src, w)) ∧
      (F.recvPreNomHint src k).hintChunkMsgs = F.hintChunkMsgs := by
  unfold Fast.recvPreNomHint
  cases hf : F.hintMsgs.findSome? fun e => if e.1 = src then e.2[k]? else none with
  | none => exact ⟨.refl _, rfl, rfl, rfl, rfl, rfl, fun _ h => .inl h, rfl⟩
  | some v =>
    dsimp only
    obtain ⟨h, hh, hv⟩ := List.exists_of_findSome?_eq_some hf
    have hsrc : h.1 = src := by
      by_contra hne
      rw [if_neg hne] at hv
      cases hv
    rw [if_pos hsrc] at hv
    have hS := Fast.recvPreNom_spec src v F
    exact ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1, fun e he =>
      (hS.2.2.2.2.2.2.1 e he).imp id fun x => ⟨h, hh, v, hsrc, hv, x⟩, hS.2.2.2.2.2.2.2⟩

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
/-- The effect of handling early candidate values, pre-nominations, and the rows and votes that
refer to them. -/
theorem Fast.recvHints_spec (n src : ℕ) (p : ByteString) (F : Fast) :
    Fast.HintKeep F (F.recvHints n src p) ∧
      (∀ e ∈ (F.recvHints n src p).voteMsgs, e ∈ F.voteMsgs ∨
        (e = (src, none) ∧ ∃ h, decodeHintRow n src p = some h) ∨
        ∃ k, decodeHintVote p = some k ∧ ∃ h ∈ F.hintMsgs, ∃ w, h.1 = src ∧ hintVoteAt h.2 k = some w ∧
          e = (src, some w)) ∧
      (∀ e ∈ (F.recvHints n src p).hintRowMsgs, e ∈ F.hintRowMsgs ∨
        ∃ h, decodeHintRow n src p = some h ∧ e = (src, h)) ∧
      (∀ e ∈ (F.recvHints n src p).hintMsgs, e ∈ F.hintMsgs ∨
        ∃ h, decodeHint p = some h ∧ Fast.HintOf src h.2.1 h.2.2 F e) ∧
      (∀ e ∈ (F.recvHints n src p).hintFinalMsgs, e ∈ F.hintFinalMsgs ∨
        ∃ h, decodeHint p = some h ∧ h.1 = true ∧ Fast.HintOf src h.2.1 h.2.2 F e) ∧
      (∀ e ∈ (F.recvHints n src p).grp.rowMsgs, e ∈ F.grp.rowMsgs ∨
        Fast.HintRowOf src (F.recvHints n src p) e) ∧
      (∀ e ∈ (F.recvHints n src p).hintChunkMsgs, e ∈ F.hintChunkMsgs ∨
        ∃ h, decodeHint p = some h ∧ e.1 = src ∧ e.2.1 = h.2.1 ∧
          Fast.HintOf src h.2.1 h.2.2 F (e.1, e.2.2)) := by
  unfold Fast.recvHints
  cases hd : decodeHint p with
  | some h =>
    dsimp only
    have hS := Fast.recvHint_spec src h.1 h.2.1 h.2.2 F
    refine ⟨hS.1, fun e he => .inl (hS.2.1 ▸ he), fun e he => .inl (hS.2.2.1 ▸ he),
      fun e he => (hS.2.2.2.1 e he).imp id fun x => ⟨h, rfl, x⟩,
      fun e he => (hS.2.2.2.2.1 e he).imp id fun ⟨hf, x⟩ => ⟨h, rfl, hf, x⟩,
      hS.2.2.2.2.2.2.2.1,
      fun e he => (hS.2.2.2.2.2.2.2.2 e he).imp id fun x => ⟨h, rfl, x⟩⟩
  | none =>
    dsimp only
    cases hr : decodeHintRow n src p with
    | some h =>
      dsimp only
      have hS := Fast.recvHintRow_spec src h F
      refine ⟨hS.1, fun e he => ?_, fun e he => ?_, fun e he => .inl (hS.2.1 ▸ he),
        fun e he => .inl (hS.2.2.1 ▸ he), hS.2.2.2.2.2.1,
        fun e he => .inl (hS.2.2.2.2.2.2 ▸ he)⟩
      · exact (hS.2.2.2.1 e he).imp id fun x => .inl ⟨x, h, rfl⟩
      · exact (hS.2.2.2.2.1 e he).imp id fun x => ⟨h, rfl, x⟩
    | none =>
      dsimp only
      cases hk : decodeHintVote p with
      | some k =>
        dsimp only
        have hS := Fast.recvHintVote_spec src k F
        refine ⟨hS.1, fun e he => ?_, fun e he => .inl (hS.2.2.2.1 ▸ he),
          fun e he => .inl (hS.2.1 ▸ he), fun e he => .inl (hS.2.2.1 ▸ he),
          fun e he => .inl (hS.2.2.2.2.1 ▸ he), fun e he => .inl (hS.2.2.2.2.2.2 ▸ he)⟩
        exact (hS.2.2.2.2.2.1 e he).imp id fun x => .inr ⟨k, rfl, x⟩
      | none =>
        dsimp only
        cases hpv : decodePreNomVal p with
        | some v =>
          dsimp only
          have hS := Fast.recvPreNom_spec src v F
          exact ⟨hS.1, fun e he => .inl (hS.2.1 ▸ he), fun e he => .inl (hS.2.2.2.2.1 ▸ he),
            fun e he => .inl (hS.2.2.1 ▸ he), fun e he => .inl (hS.2.2.2.1 ▸ he),
            fun e he => .inl (hS.2.2.2.2.2.1 ▸ he), fun e he => .inl (hS.2.2.2.2.2.2.2 ▸ he)⟩
        | none =>
          dsimp only
          cases hpk : decodePreNomHint p with
          | some k =>
            dsimp only
            have hS := Fast.recvPreNomHint_spec src k F
            exact ⟨hS.1, fun e he => .inl (hS.2.1 ▸ he), fun e he => .inl (hS.2.2.2.2.1 ▸ he),
              fun e he => .inl (hS.2.2.1 ▸ he), fun e he => .inl (hS.2.2.2.1 ▸ he),
              fun e he => .inl (hS.2.2.2.2.2.1 ▸ he), fun e he => .inl (hS.2.2.2.2.2.2.2 ▸ he)⟩
          | none =>
            exact ⟨.refl _, fun e he => .inl he, fun e he => .inl he, fun e he => .inl he,
              fun e he => .inl he, fun e he => .inl he, fun e he => .inl he⟩

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
/-- Pre-nominations added by `Fast.recvHints` come only from `decodePreNomVal` or `decodePreNomHint`. -/
theorem Fast.recvHints_preNomMsgs (n src : ℕ) (p : ByteString) (F : Fast) :
    ∀ e ∈ (F.recvHints n src p).preNomMsgs, e ∈ F.preNomMsgs ∨
      (∃ v, decodePreNomVal p = some v ∧ e = (src, v)) ∨
      ∃ k, decodePreNomHint p = some k ∧ ∃ h ∈ F.hintMsgs, ∃ w, h.1 = src ∧ h.2[k]? = some w ∧
        e = (src, w) := by
  have hPnVote : ∀ (s : ℕ) (o : Option ConsensusVal) (G : Fast), (G.recvVote s o).preNomMsgs = G.preNomMsgs := by
    intro s o G; unfold Fast.recvVote; split_ifs <;> rfl
  have hPnRes : ∀ (s : ℕ) (G : Fast), (G.resolveHintRow s).preNomMsgs = G.preNomMsgs := by
    intro s G; unfold Fast.resolveHintRow
    cases G.hintRowMsgs.find? _ with
    | none => rfl
    | some m =>
      dsimp only
      cases m.2.2.1 with
      | some c => dsimp only; cases G.hintMsgs.find? _ <;> rfl
      | none => dsimp only; cases G.hintFinalMsgs.find? _ <;> rfl
  have hPnHint : ∀ (s : ℕ) (isF : Bool) (off : ℕ) (vals : List ConsensusVal) (G : Fast),
      (G.recvHint s isF off vals).preNomMsgs = G.preNomMsgs := by
    intro s isF off vals G; unfold Fast.recvHint; dsimp only
    have h0 : (if off = 0 then if inNats s G.hint0Recv then G else { G with hint0Recv := G.hint0Recv ++ [s] }
        else if inNats s G.hint1Recv then G else { G with hint1Recv := G.hint1Recv ++ [s] }).preNomMsgs =
        G.preNomMsgs := by split_ifs <;> rfl
    cases Fast.hintBase _ _ _ with
    | none => exact h0
    | some L =>
      rw [hPnRes]
      have h2 : ∀ (F1 : Fast), (if isF then F1.addHintFinal s (L ++ vals) else F1).preNomMsgs = F1.preNomMsgs := by
        intro F1; cases isF <;> [rfl; (unfold Fast.addHintFinal; split_ifs <;> rfl)]
      rw [h2]; exact h0
  have hPnRow : ∀ (s : ℕ) (b : List ℕ × Option ℕ × RowBody) (G : Fast),
      (G.recvHintRow s b).preNomMsgs = G.preNomMsgs := by
    intro s b G; unfold Fast.recvHintRow; rw [hPnRes]
    have hn : ∀ (H : Fast), (H.noteHintRow s b).preNomMsgs = H.preNomMsgs := by
      intro H; unfold Fast.noteHintRow; split_ifs <;> rfl
    rw [hn, hPnVote]
  have hPnHV : ∀ (s k : ℕ) (G : Fast), (G.recvHintVote s k).preNomMsgs = G.preNomMsgs := by
    intro s k G; unfold Fast.recvHintVote
    cases G.hintMsgs.findSome? _ with
    | none => rfl
    | some v => exact hPnVote s (some v) G
  unfold Fast.recvHints
  cases hd : decodeHint p with
  | some h => intro e he; rw [hPnHint] at he; exact .inl he
  | none =>
    cases hr : decodeHintRow n src p with
    | some h => intro e he; rw [hPnRow] at he; exact .inl he
    | none =>
      cases hk : decodeHintVote p with
      | some k => intro e he; rw [hPnHV] at he; exact .inl he
      | none =>
        cases hpv : decodePreNomVal p with
        | some v =>
          intro e he
          exact (Fast.recvPreNom_spec src v F).2.2.2.2.2.2.1 e he |>.imp id fun h => .inl ⟨v, rfl, h⟩
        | none =>
          cases hpk : decodePreNomHint p with
          | some k =>
            intro e he
            exact (Fast.recvPreNomHint_spec src k F).2.2.2.2.2.2.1 e he |>.imp id fun h => .inr ⟨k, rfl, h⟩
          | none => intro e he; exact .inl he

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem Fast.recvHints_none {n src : ℕ} {p : ByteString} (F : Fast) (h1 : decodeHint p = none)
    (h2 : decodeHintRow n src p = none) (h3 : decodeHintVote p = none)
    (h4 : decodePreNomVal p = none) (h5 : decodePreNomHint p = none) : F.recvHints n src p = F := by
  unfold Fast.recvHints
  rw [h1]
  dsimp only
  rw [h2]
  dsimp only
  rw [h3]
  dsimp only
  rw [h4]
  dsimp only
  rw [h5]

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem isZeroRow_eq {nid : ℕ} {r : Row} (h : isZeroRow nid r = true) : r = zeroRow nid := by
  obtain ⟨S, b⟩ := r
  cases b with
  | full vs =>
    simp only [isZeroRow, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
    rw [zeroRow, if_neg h.1.1, h.1.2, h.2]
  | pref ps =>
    simp only [isZeroRow, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
    rw [zeroRow, if_pos h.1.1, h.1.2, h.2]

variable [ConsensusValSerial] in
/-- A blank vote accompanies a row sent directly, by its sender-specific empty
tag, or with a reference to earlier candidate values. -/
theorem Fast.castRow_spec (nid : ℕ) (votes : List ConsensusVal) (r : Row) (dflt : ByteString) (F : Fast) :
    (F.castRow nid votes r dflt).1 =
        { F with vote := some none,
                 grp := { F.grp with row := (F.castRow nid votes r dflt).1.grp.row } } ∧
      (((F.castRow nid votes r dflt).1.grp.row = some r ∧ (F.castRow nid votes r dflt).2 = [dflt]) ∨
        (F.rowResent = false ∧ isZeroStubRow nid = true ∧ 5 ≤ participants.length ∧
          r = zeroRow nid ∧
          (F.castRow nid votes r dflt).1.grp.row = some r ∧ (F.castRow nid votes r dflt).2 = [[]]) ∨
        (∃ L, F.rowResent = false ∧ r.2 = RowBody.full L ∧ nid ∈ rowFull r.1 ∧
          nodesOfMask (maskOfNodes r.1) = r.1 ∧ F.hintOut ≠ [] ∧
          (hint48Sender nid = true → F.hintOut ⊆ votes) ∧
          let late := L.filter fun w => !isValid F.hintOut w
          let isFinal := F.hintFinalSent
          (F.castRow nid votes r dflt).1.grp.row = some (r.1, RowBody.full (F.hintOut ++ late)) ∧
          (F.castRow nid votes r dflt).2 = [encodeHintRow nid r.1 F.hintOut.length isFinal (.full late)]) ∨
        (∃ P, F.rowResent = false ∧ r.2 = RowBody.pref P ∧ nid ∈ rowKeep r.1 ∧ nid ∉ rowFull r.1 ∧
          nodesOfMask (maskOfNodes r.1) = r.1 ∧ F.hintOut ≠ [] ∧
          let lateP :=
            (P.filter fun ev => !F.hintOut.any fun w => bytesEqual (ConsensusValSerial.encode w) ev).map
              valPrefixOf
          let isFinal := F.hintFinalSent
          (F.castRow nid votes r dflt).1.grp.row =
            some (r.1, RowBody.pref (F.hintOut.map ConsensusValSerial.encode ++ lateP)) ∧
          (F.castRow nid votes r dflt).2 = [encodeHintRow nid r.1 F.hintOut.length isFinal (.pref lateP)])) := by
  unfold Fast.castRow
  by_cases hz : (isZeroStubRow nid && decide (5 ≤ participants.length) && isZeroRow nid r &&
      !F.rowResent) = true
  · simp only [if_pos hz]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hz
    exact ⟨True.intro, .inr (.inl ⟨hz.2, hz.1.1.1, hz.1.1.2, isZeroRow_eq hz.1.2, True.intro, True.intro⟩)⟩
  simp only [if_neg hz]
  cases hb : r.2 with
  | full L =>
    dsimp only
    split_ifs with hc
    · obtain ⟨hc, checked⟩ := (Bool.and_eq_true _ _).mp hc
      refine ⟨rfl, .inr (.inr (.inl ⟨L, ?_, rfl, ?_, ?_, ?_, ?_, rfl, rfl⟩))⟩
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        exact hc.2
      · simp only [Bool.and_eq_true] at hc
        exact (inNats_iff _ _).1 hc.1.1.1
      · simp only [Bool.and_eq_true, beq_iff_eq] at hc
        exact hc.1.2
      · simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hc
        exact hc.1.1.2
      · intro hn v hv
        rw [hn] at checked
        have hAll : F.hintOut.all (isValid votes) = true := by simpa using checked
        have hval := List.all_eq_true.mp hAll v hv
        simp only [isValid, List.any_eq_true, bytesEqual_eq, decide_eq_true_eq] at hval
        obtain ⟨w, hw, hwe⟩ := hval
        exact encode_inj_iff.1 hwe ▸ hw
    · exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  | pref P =>
    dsimp only
    split_ifs with hc
    · refine ⟨rfl, .inr (.inr (.inr ⟨P, ?_, rfl, ?_, ?_, ?_, ?_, rfl, rfl⟩))⟩
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        exact hc.2
      · simp only [Bool.and_eq_true] at hc
        exact (inNats_iff _ _).1 hc.1.1.1.1
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        intro hm
        have := (inNats_iff _ _).2 hm
        rw [hc.1.1.1.2] at this
        cases this
      · simp only [Bool.and_eq_true, beq_iff_eq] at hc
        exact hc.1.2
      · simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hc
        exact hc.1.1.2
    · exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩

variable [ConsensusValSerial] in
theorem Fast.castRow_vote (nid : ℕ) (votes : List ConsensusVal) (r : Row) (dflt : ByteString) (F : Fast) :
    (F.castRow nid votes r dflt).1.vote = some none := by
  rw [(Fast.castRow_spec nid votes r dflt F).1]

variable [ConsensusValSerial] in
theorem Fast.castRow_fields (nid : ℕ) (votes : List ConsensusVal) (r : Row) (dflt : ByteString) (F : Fast) :
    (F.castRow nid votes r dflt).1 =
      { F with vote := (F.castRow nid votes r dflt).1.vote,
               grp := { F.grp with row := (F.castRow nid votes r dflt).1.grp.row } } := by
  rw [Fast.castRow_vote]
  exact (Fast.castRow_spec nid votes r dflt F).1

variable [ConsensusValSerial] in
/-- A payload sent when casting a row. -/
theorem Fast.mem_castRow {nid : ℕ} {votes : List ConsensusVal} {r : Row} {dflt : ByteString} {F : Fast} {p : ByteString}
    (h : p ∈ (F.castRow nid votes r dflt).2) :
    ((F.castRow nid votes r dflt).1.grp.row = some r ∧ p = dflt) ∨
      ((F.castRow nid votes r dflt).1.grp.row = some r ∧ isZeroStubRow nid = true ∧
        5 ≤ participants.length ∧ r = zeroRow nid ∧ p = []) ∨
      ∃ body isFinal,
        nodesOfMask (maskOfNodes r.1) = r.1 ∧ F.hintOut ≠ [] ∧
        (isFinal = true → F.hintFinalSent = true) ∧
        (F.castRow nid votes r dflt).1.grp.row = some (r.1, resolveHintBody F.hintOut body) ∧
        p = encodeHintRow nid r.1 F.hintOut.length isFinal body := by
  rcases (Fast.castRow_spec nid votes r dflt F).2 with
    ⟨hr, hm⟩ | ⟨-, hzs, h5, hr0, hr, hm⟩ | ⟨L, -, -, -, hmk, hne, -, hr, hm⟩ | ⟨P, -, -, -, -, hmk, hne, hr, hm⟩
  · rw [hm] at h
    exact .inl ⟨hr, List.mem_singleton.1 h⟩
  · rw [hm] at h
    exact .inr (.inl ⟨hr, hzs, h5, hr0, List.mem_singleton.1 h⟩)
  · rw [hm] at h
    refine .inr (.inr ⟨.full (L.filter fun w => !isValid F.hintOut w),
      F.hintFinalSent,
      hmk, hne, id, hr, List.mem_singleton.1 h⟩)
  · rw [hm] at h
    refine .inr (.inr ⟨.pref ((P.filter fun ev =>
        !F.hintOut.any fun w => bytesEqual (ConsensusValSerial.encode w) ev).map valPrefixOf),
      F.hintFinalSent, hmk, hne, id, hr, List.mem_singleton.1 h⟩)

variable [ConsensusValSerial] in
/-- The row cast. -/
theorem Fast.castRow_new {nid : ℕ} {votes : List ConsensusVal} {r : Row} {dflt : ByteString} {F : Fast} {b : Row}
    (h : (F.castRow nid votes r dflt).1.grp.row = some b) :
    (b = r ∧ (F.castRow nid votes r dflt).2 = [dflt]) ∨
      (b = r ∧ F.rowResent = false ∧ isZeroStubRow nid = true ∧ 5 ≤ participants.length ∧
        r = zeroRow nid ∧ (F.castRow nid votes r dflt).2 = [[]]) ∨
      (∃ L, F.rowResent = false ∧ r.2 = RowBody.full L ∧ nodesOfMask (maskOfNodes r.1) = r.1 ∧
        (hint48Sender nid = true → F.hintOut ⊆ votes) ∧
        let late := L.filter fun w => !isValid F.hintOut w
        let isFinal := F.hintFinalSent
        b = (r.1, RowBody.full (F.hintOut ++ late)) ∧
        (F.castRow nid votes r dflt).2 = [encodeHintRow nid r.1 F.hintOut.length isFinal (.full late)]) ∨
      (∃ P, F.rowResent = false ∧ r.2 = RowBody.pref P ∧ nodesOfMask (maskOfNodes r.1) = r.1 ∧
        let lateP :=
          (P.filter fun ev => !F.hintOut.any fun w => bytesEqual (ConsensusValSerial.encode w) ev).map
            valPrefixOf
        let isFinal := F.hintFinalSent
        b = (r.1, RowBody.pref (F.hintOut.map ConsensusValSerial.encode ++ lateP)) ∧
        (F.castRow nid votes r dflt).2 = [encodeHintRow nid r.1 F.hintOut.length isFinal (.pref lateP)]) := by
  rcases (Fast.castRow_spec nid votes r dflt F).2 with
    ⟨hr, hm⟩ | ⟨hrs, hzs, h5, hr0, hr, hm⟩ | ⟨L, hrs, hL, -, hmk, -, checked, hr, hm⟩ | ⟨P, hrs, hP, -, -, hmk, -, hr, hm⟩
  · rw [hr] at h
    exact .inl ⟨(Option.some.inj h).symm, hm⟩
  · rw [hr] at h
    exact .inr (.inl ⟨(Option.some.inj h).symm, hrs, hzs, h5, hr0, hm⟩)
  · rw [hr] at h
    exact .inr (.inr (.inl ⟨L, hrs, hL, hmk, checked, (Option.some.inj h).symm, hm⟩))
  · rw [hr] at h
    exact .inr (.inr (.inr ⟨P, hrs, hP, hmk, (Option.some.inj h).symm, hm⟩))

variable [ConsensusValSerial] in
/-- The row cast has the nodes of the given one, valid votes, and its kind of body. -/
theorem Fast.castRow_row {nid : ℕ} {r : Row} {dflt : ByteString} {F : Fast}
    {votes : List ConsensusVal} (hH : hint48Sender nid ≠ true → F.hintOut ⊆ votes)
    (hL : ∀ L, r.2 = RowBody.full L → L ⊆ votes) {b : Row}
    (h : (F.castRow nid votes r dflt).1.grp.row = some b) :
    b.1 = r.1 ∧ (∀ L, b.2 = RowBody.full L → L ⊆ votes) ∧
      ((∃ L, r.2 = RowBody.full L) → ∃ L, b.2 = RowBody.full L) ∧
      ((∃ P, r.2 = RowBody.pref P) → ∃ P, b.2 = RowBody.pref P) := by
  rcases Fast.castRow_new h with ⟨rfl, -⟩ | ⟨rfl, -, -, -, -, -⟩ | ⟨L, -, hL', -, checked, rfl, -⟩ | ⟨P, -, hP', -, rfl, -⟩
  · exact ⟨rfl, hL, id, id⟩
  · exact ⟨rfl, hL, id, id⟩
  · refine ⟨rfl, fun K hK => ?_, fun _ => ⟨_, rfl⟩, fun ⟨P, hP⟩ => by rw [hL'] at hP; cases hP⟩
    obtain rfl : _ = K := RowBody.full.inj hK
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · by_cases hn : hint48Sender nid = true
      · exact checked hn hx
      · exact hH hn hx
    · exact hL L hL' (List.mem_filter.1 hx).1
  · refine ⟨rfl, ?_, ?_, fun _ => ⟨_, rfl⟩⟩
    · intro K hK; cases hK
    · rintro ⟨L, hL'⟩; rw [hP'] at hL'; cases hL'

variable [ConsensusValSerial] in
/-- The row cast is sent: as given, as a canonical empty row, or as a reference to the early candidate values. -/
theorem Fast.castRow_sent_plain (nid : ℕ) (votes : List ConsensusVal) (r : Row) (F : Fast) (proposal : Option ConsensusVal) :
    ∃ b, (F.castRow nid votes r (encodeCast r)).1.grp.row = some b ∧
      (encodeCast b ∈ (F.castRow nid votes r (encodeCast r)).2 ∨
        (isZeroStubRow nid = true ∧ 5 ≤ participants.length ∧ b = zeroRow nid ∧
          [] ∈ (F.castRow nid votes r (encodeCast r)).2) ∨
        (∃ v L, proposal = some v ∧ b = (b.1, RowBody.full (v :: L)) ∧
          encodeCastOwn b.1 v L ∈ (F.castRow nid votes r (encodeCast r)).2) ∨
        ∃ body isFinal, b = (b.1, resolveHintBody F.hintOut body) ∧
          nodesOfMask (maskOfNodes b.1) = b.1 ∧
          encodeHintRow nid b.1 F.hintOut.length isFinal body ∈ (F.castRow nid votes r (encodeCast r)).2) := by
  rcases (Fast.castRow_spec nid votes r (encodeCast r) F).2 with
    ⟨hr, hm⟩ | ⟨-, hzs, h5, hr0, hr, hm⟩ | ⟨L, -, -, -, hmk, -, -, hr, hm⟩ | ⟨P, -, -, -, -, hmk, -, hr, hm⟩
  · exact ⟨_, hr, .inl (by rw [hm]; exact List.mem_singleton_self _)⟩
  · exact ⟨_, hr, .inr (.inl ⟨hzs, h5, hr0, by rw [hm]; exact List.mem_singleton_self _⟩)⟩
  · exact ⟨_, hr, .inr (.inr (.inr ⟨.full _, _, rfl, hmk, by rw [hm]; exact List.mem_singleton_self _⟩))⟩
  · exact ⟨_, hr, .inr (.inr (.inr ⟨.pref _, _, rfl, hmk, by rw [hm]; exact List.mem_singleton_self _⟩))⟩

variable [ConsensusValSerial] in
/-- The own-input-omitted row cast is sent: as given, as a canonical empty row, or as a reference to the early candidate values. -/
theorem Fast.castRow_sent_own (nid : ℕ) (votes : List ConsensusVal) (S : List ℕ) (v : ConsensusVal) (L : List ConsensusVal)
    (F : Fast) (proposal : Option ConsensusVal) (hp : proposal = some v) :
    ∃ b, (F.castRow nid votes (S, RowBody.full (v :: L)) (encodeCastOwn S v L)).1.grp.row = some b ∧
      (encodeCast b ∈ (F.castRow nid votes (S, RowBody.full (v :: L)) (encodeCastOwn S v L)).2 ∨
        (isZeroStubRow nid = true ∧ 5 ≤ participants.length ∧ b = zeroRow nid ∧
          [] ∈ (F.castRow nid votes (S, RowBody.full (v :: L)) (encodeCastOwn S v L)).2) ∨
        (∃ v' L', proposal = some v' ∧ b = (b.1, RowBody.full (v' :: L')) ∧
          encodeCastOwn b.1 v' L' ∈
            (F.castRow nid votes (S, RowBody.full (v :: L)) (encodeCastOwn S v L)).2) ∨
        ∃ body isFinal, b = (b.1, resolveHintBody F.hintOut body) ∧
          nodesOfMask (maskOfNodes b.1) = b.1 ∧
          encodeHintRow nid b.1 F.hintOut.length isFinal body ∈
            (F.castRow nid votes (S, RowBody.full (v :: L)) (encodeCastOwn S v L)).2) := by
  rcases (Fast.castRow_spec nid votes (S, RowBody.full (v :: L)) (encodeCastOwn S v L) F).2 with
    ⟨hr, hm⟩ | ⟨-, hzs, h5, hr0, hr, hm⟩ | ⟨K, -, -, -, hmk, -, -, hr, hm⟩ | ⟨P, -, hP, -, -, -, -, -, -⟩
  · exact ⟨_, hr, .inr (.inr (.inl ⟨v, L, hp, rfl, by rw [hm]; exact List.mem_singleton_self _⟩))⟩
  · exact ⟨_, hr, .inr (.inl ⟨hzs, h5, hr0, by rw [hm]; exact List.mem_singleton_self _⟩)⟩
  · exact ⟨_, hr, .inr (.inr (.inr ⟨.full _, _, rfl, hmk, by rw [hm]; exact List.mem_singleton_self _⟩))⟩
  · cases hP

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
omit [ConsensusParticipant] [ConsensusCommittee] in
private theorem mem_sortByHead16_hints {l : List ConsensusVal} {z : ConsensusVal}
    (hz : z ∈ sortByHead16 l) : z ∈ l := by
  have hmem : ∀ x (xs : List ConsensusVal) y, y ∈ insertByHead16 x xs → y = x ∨ y ∈ xs := by
    intro x xs
    induction xs with
    | nil =>
      intro y hy
      simp [insertByHead16] at hy
      exact .inl hy
    | cons a as ih =>
      intro y hy
      unfold insertByHead16 at hy
      split_ifs at hy
      · simp only [List.mem_cons] at hy
        exact hy.imp id List.mem_cons.2
      · simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact .inr List.mem_cons_self
        · rcases ih y hy with rfl | hy'
          · exact .inl rfl
          · exact .inr (List.mem_cons_of_mem a hy')
  induction l with
  | nil => simp [sortByHead16] at hz
  | cons a l ih =>
    simp only [sortByHead16] at hz
    rcases hmem a (sortByHead16 l) z hz with rfl | hz
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem a (ih hz)

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem hintFinalTake_subset (nid n : ℕ) (fresh : List ConsensusVal) :
    hintFinalTake nid n fresh ⊆ fresh := by
  unfold hintFinalTake
  exact List.take_subset _ _

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem hintCandsFilteredRk_subset (nid rk : ℕ) (proposal : Option ConsensusVal)
    (votes l : List ConsensusVal) : hintCandsFilteredRk nid rk proposal votes l ⊆ l :=
  List.take_subset _ _

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem hintCandsFiltered_subset (nid : ℕ) (proposal : Option ConsensusVal)
    (votes l : List ConsensusVal) : hintCandsFiltered nid proposal votes l ⊆ l :=
  hintCandsFilteredRk_subset nid (hintRankCap nid) proposal votes l

variable [ConsensusValSerial] in
/-- An early broadcast can add hints only for a sender
that has not voted and has not yet emitted its final chunk. -/
theorem Fast.hintStep_spec (nid : ℕ) (proposal : Option ConsensusVal) (votes : List ConsensusVal)
    (isFb : Bool) (F : Fast) :
    ((F.hintStep nid proposal votes isFb).1 = (F.hintOut, F.hintSeen, F.hintCount, F.hintFinalSent) ∧
      (F.hintStep nid proposal votes isFb).2 = []) ∨
      ∃ isFinal emit, F.vote = none ∧ F.hintFinalSent = false ∧ (hint48Sender nid ≠ true → emit ⊆ votes) ∧
        (F.hintOut = [] → emit ≠ []) ∧
        (F.hintStep nid proposal votes isFb).1.1 = F.hintOut ++ emit ∧
        (F.hintStep nid proposal votes isFb).1.2.2.1 = F.hintCount + 1 ∧
        (F.hintStep nid proposal votes isFb).1.2.2.2 = isFinal ∧
        (F.hintStep nid proposal votes isFb).2 = [encodeHint isFinal F.hintCount emit] := by
  unfold Fast.hintStep
  dsimp only
  split_ifs with h1 h2 h3 h4 h5
  · have hv : F.vote = none := by
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h1
      exact h1.1.2
    have hnf : F.hintFinalSent = false := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
      exact h1.2
    refine .inr ⟨true, _, hv, hnf, ?_, ?_, rfl, rfl, rfl, rfl⟩
    · intro hn
      simp only [hint48Entries, if_neg hn]
      exact fun x hx =>
        List.take_subset _ _ (hintCandsFilteredRk_subset _ _ _ _ _ (mem_sortByHead16_hints (List.take_subset _ _ hx)))
    · intro hne
      simp only [hne, List.isEmpty_nil, Bool.not_true, Bool.false_or, Bool.not_eq_true',
        List.isEmpty_eq_false_iff] at h3
      exact h3
  · exact .inl ⟨rfl, rfl⟩
  · have hv : F.vote = none := by
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h1
      exact h1.1.2
    have hnf : F.hintFinalSent = false := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
      exact h1.2
    refine .inr ⟨false, _, hv, hnf, ?_, ?_, rfl, rfl, rfl, rfl⟩
    · intro hn
      simp only [hint48Entries, if_neg hn]
      exact fun x hx =>
        List.take_subset _ _ (hintCandsFilteredRk_subset _ _ _ _ _ (mem_sortByHead16_hints (List.take_subset _ _ hx)))
    · intro hne
      simp only [hne, List.isEmpty_nil, Bool.not_true, Bool.and_false] at h4
      cases h4
  · have hv : F.vote = none := by
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h1
      exact h1.1.2
    have hnf : F.hintFinalSent = false := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
      exact h1.2
    refine .inr ⟨false, _, hv, hnf, ?_, ?_, rfl, rfl, rfl, rfl⟩
    · intro hn
      simp only [hint48Entries, if_neg hn]
      exact fun x hx =>
        List.take_subset _ _ (hintCandsFilteredRk_subset _ _ _ _ _ (mem_sortByHead16_hints (List.take_subset _ _ hx)))
    · intro _
      simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff] at h5
      exact h5
  · exact .inl ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩

variable [ConsensusValSerial] in
/-- A payload of the early broadcast carries new hints from a node that has not voted. -/
theorem Fast.mem_hintStep {nid : ℕ} {proposal : Option ConsensusVal} {votes : List ConsensusVal}
    {isFb : Bool} {F : Fast} {p : ByteString} (h : p ∈ (F.hintStep nid proposal votes isFb).2) :
    ∃ isFinal emit, F.vote = none ∧ F.hintFinalSent = false ∧ (hint48Sender nid ≠ true → emit ⊆ votes) ∧
      (F.hintOut = [] → emit ≠ []) ∧
      (F.hintStep nid proposal votes isFb).1.1 = F.hintOut ++ emit ∧
      (F.hintStep nid proposal votes isFb).1.2.2.1 = F.hintCount + 1 ∧
      (F.hintStep nid proposal votes isFb).1.2.2.2 = isFinal ∧
      p = encodeHint isFinal F.hintCount emit := by
  rcases Fast.hintStep_spec nid proposal votes isFb F with ⟨-, hm⟩ |
    ⟨isFinal, emit, hv, hnf, hsub, hne, ho, hc, hf, hm⟩
  · rw [hm] at h
    cases h
  · rw [hm] at h
    exact ⟨isFinal, emit, hv, hnf, hsub, hne, ho, hc, hf, List.mem_singleton.1 h⟩

/-- The early candidate values, recorded and sent, are the same. -/
def Fast.SameHints (F F' : Fast) : Prop :=
  F'.hintOut = F.hintOut ∧ F'.hintCount = F.hintCount ∧ F'.hintFinalSent = F.hintFinalSent ∧
    F'.hintMsgs = F.hintMsgs ∧ F'.hintFinalMsgs = F.hintFinalMsgs ∧
    F'.hint0Recv = F.hint0Recv ∧ F'.hint1Recv = F.hint1Recv ∧ F'.hintRowMsgs = F.hintRowMsgs ∧
    F'.hintChunkMsgs = F.hintChunkMsgs

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem Fast.recvVote_same (src : ℕ) (o : Option ConsensusVal) (F : Fast) :
    Fast.SameHints F (F.recvVote src o) := by
  unfold Fast.recvVote
  split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem Fast.recvInput_same (src : ℕ) (v : ConsensusVal) (F : Fast) :
    Fast.SameHints F (F.recvInput src v) := by
  unfold Fast.recvInput
  dsimp only
  split_ifs
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact Fast.recvVote_same _ _ _
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem Fast.recvInputTag_same (src : ℕ) (isFb : Bool) (v : ConsensusVal) (F : Fast) :
    Fast.SameHints F (F.recvInputTag src isFb v) := by
  unfold Fast.recvInputTag
  dsimp only
  split_ifs <;> exact Fast.recvInput_same src v F

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem Fast.recvVoteOwn_same (src : ℕ) (F : Fast) : Fast.SameHints F (F.recvVoteOwn src) := by
  unfold Fast.recvVoteOwn
  dsimp only
  split <;> split_ifs <;> first | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | exact Fast.recvVote_same _ _ _

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem Fast.recvOwnRow_same (src : ℕ) (b : FullRow) (F : Fast) :
    Fast.SameHints F (F.recvOwnRow src b) := by
  unfold Fast.recvOwnRow
  exact Fast.recvVote_same _ _ _

omit [ConsensusParticipant] [ConsensusCommittee] in
private theorem toUInt8_toNat_lt {k : ℕ} (h : k < 256) : k.toUInt8.toNat = k := by
  simp [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt h]

omit [ConsensusParticipant] [ConsensusCommittee] in
private theorem packQuorum5_lt {S : List ℕ} {idx : ℕ} (h : packQuorum5 S = some idx) :
    idx < 21 ∧ unpackQuorum5 idx = S := by
  have h1 := List.mem_of_find?_eq_some h
  have h2 := List.find?_some h
  rw [List.mem_range] at h1
  exact ⟨h1, beq_iff_eq.mp h2⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
private theorem unpackQuorum5_len_lt {idx : ℕ} (h : idx < 21) : (unpackQuorum5 idx).length = 5 := by
  match idx with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 => rfl
  | n + 21 => omega

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem unpackQuorumFull7_len {src k : ℕ} {S : List ℕ}
    (h : unpackQuorumFull7 src k = some S) : S.length = 5 := by
  unfold unpackQuorumFull7 at h
  obtain ⟨idx, hget, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hget
  have hmem : (rowFull7Quorums src)[k] ∈ rowFull7Quorums src := List.getElem_mem hlt
  have hidx : (rowFull7Quorums src)[k] < 21 := List.mem_range.1 (List.mem_filter.1 hmem).1
  exact unpackQuorum5_len_lt hidx

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem packQuorumFull7_spec {src : ℕ} {S : List ℕ} {k : ℕ}
    (h : packQuorumFull7 src S = some k) :
    unpackQuorumFull7 src k = some S ∧ S.length = 5 := by
  unfold packQuorumFull7 at h
  split_ifs at h with hm
  have h2 := List.find?_some h
  have hu : unpackQuorumFull7 src k = some S := by
    unfold unpackQuorumFull7
    cases hq : (rowFull7Quorums src)[k]? with
    | none => rw [hq] at h2; cases h2
    | some idx =>
      rw [hq] at h2
      exact congrArg some (beq_iff_eq.mp h2)
  exact ⟨hu, unpackQuorumFull7_len hu⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem packHintRow1Tag_spec {code : ℕ} (h : code < 105) :
    unpackHintRow1Tag (packHintRow1Tag code) = some code ∧
      ((127 ≤ (packHintRow1Tag code).toNat ∧ (packHintRow1Tag code).toNat < 190) ∨
        (190 ≤ (packHintRow1Tag code).toNat ∧ (packHintRow1Tag code).toNat < 232)) := by
  unfold packHintRow1Tag
  have hto := toUInt8_toNat_lt (show 127 + code < 256 by omega)
  have hc1 : 127 ≤ (127 + code).toUInt8.toNat := by omega
  have hc2 : (127 + code).toUInt8.toNat < 232 := by omega
  have hsub : (127 + code).toUInt8.toNat - 127 = code := by omega
  refine ⟨?_, ?_⟩
  · simp only [unpackHintRow1Tag, hc1, hc2, decide_true, Bool.and_self, ite_true, hsub]
  · by_cases h190 : (127 + code).toUInt8.toNat < 190
    · exact .inl ⟨hc1, h190⟩
    · exact .inr ⟨by omega, hc2⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem unpackHintRow1Tag_some {b : UInt8} {code : ℕ} (h : unpackHintRow1Tag b = some code) :
    (127 ≤ b.toNat ∧ b.toNat < 190) ∨ (190 ≤ b.toNat ∧ b.toNat < 232) := by
  unfold unpackHintRow1Tag at h
  dsimp only at h
  split_ifs at h with h1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  by_cases h190 : b.toNat < 190
  · exact .inl ⟨h1.1, h190⟩
  · exact .inr ⟨by omega, h1.2⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem packHintRow2Tag_spec {code : ℕ} (h : code < 84) :
    unpackHintRow2Tag (packHintRow2Tag code) = some code ∧
      ((42 ≤ (packHintRow2Tag code).toNat ∧ (packHintRow2Tag code).toNat < 84) ∨
        (190 ≤ (packHintRow2Tag code).toNat ∧ (packHintRow2Tag code).toNat < 232)) := by
  unfold packHintRow2Tag
  split_ifs with h1
  · have hto := toUInt8_toNat_lt (show 42 + code < 256 by omega)
    have hc1 : 42 ≤ (42 + code).toUInt8.toNat := by omega
    have hc2 : (42 + code).toUInt8.toNat < 84 := by omega
    have hsub : (42 + code).toUInt8.toNat - 42 = code := by omega
    refine ⟨?_, .inl ⟨hc1, hc2⟩⟩
    simp only [unpackHintRow2Tag, hc1, hc2, decide_true, Bool.and_self, ite_true, hsub]
  · have hto := toUInt8_toNat_lt (show 148 + code < 256 by omega)
    have hn1 : ¬ (148 + code).toUInt8.toNat < 84 := by omega
    have hc1 : 190 ≤ (148 + code).toUInt8.toNat := by omega
    have hc2 : (148 + code).toUInt8.toNat < 232 := by omega
    have hsub : (148 + code).toUInt8.toNat - 148 = code := by omega
    refine ⟨?_, .inr ⟨hc1, hc2⟩⟩
    simp only [unpackHintRow2Tag, hn1, hc1, hc2, decide_false, decide_true,
      Bool.and_false, Bool.and_self, Bool.false_eq_true, ite_false, ite_true, hsub]

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem unpackHintRow2Tag_some {b : UInt8} {code : ℕ} (h : unpackHintRow2Tag b = some code) :
    (42 ≤ b.toNat ∧ b.toNat < 84) ∨ (190 ≤ b.toNat ∧ b.toNat < 232) := by
  unfold unpackHintRow2Tag at h
  dsimp only at h
  split_ifs at h with h1 h2
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact .inl h1
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; exact .inr h2

omit [ConsensusParticipant] [ConsensusCommittee] in
private theorem flatMap_id_prefWidth {ps : List ByteString}
    (h : ∀ p ∈ ps, p.length = prefWidth) : (ps.flatMap id).length = ps.length * prefWidth := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.flatMap_cons, id_eq, List.length_append, List.length_cons,
      h p List.mem_cons_self, ih fun q hq => h q (List.mem_cons_of_mem p hq), prefWidth]
    omega

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem encodeHintRow_cases (src : ℕ) (S : List ℕ) (c : ℕ) (isFinal : Bool) (body : RowBody) :
    (∃ idx, packQuorum5 S = some idx ∧ idx < 21 ∧ isFinal = true ∧ body = .full [] ∧
      encodeHintRow src S c isFinal body = [(83 + idx).toUInt8]) ∨
    (∃ idx ps, packQuorum5 S = some idx ∧ idx < 21 ∧ isFinal = true ∧ body = .pref ps ∧
      ps.length ≤ 20 ∧ (∀ p ∈ ps, p.length = prefWidth) ∧
      encodeHintRow src S c isFinal body = (104 + idx).toUInt8 :: ps.flatMap id) ∨
    (∃ idx, packQuorum5 S = some idx ∧ idx < 21 ∧ c < 256 ∧ body = .full [] ∧
      encodeHintRow src S c isFinal body = [idx.toUInt8, c.toUInt8]) ∨
    (∃ idx v, packQuorum5 S = some idx ∧ idx < 21 ∧ c < 256 ∧ body = .full [v] ∧
      (ConsensusValSerial.encode v).length = 64 ∧
      encodeHintRow src S c isFinal body = idx.toUInt8 :: c.toUInt8 :: ConsensusValSerial.encode v) ∨
    (∃ idx late payload, packQuorum5 S = some idx ∧ idx < 21 ∧ c < 256 ∧ body = .full late ∧
      encodeComb16Vals late = some payload ∧ 65 ≤ payload.length ∧
      encodeHintRow src S c isFinal body = idx.toUInt8 :: c.toUInt8 :: payload) ∨
    (∃ idx rem v payload, packQuorum5 S = some idx ∧ idx < 21 ∧ isFinal = true ∧ body = .full [v] ∧
      encodeComb16Vals3 [v] = some (rem, payload) ∧ rem < 3 ∧ payload.length = 64 ∧
      encodeHintRow src S c isFinal body = (42 + idx * 3 + rem).toUInt8 :: payload) ∨
    (∃ k rem v payload, packQuorumFull7 src S = some k ∧ 0 < hintRow1Mod src ∧ rem < hintRow1Mod src ∧
      k * hintRow1Mod src + rem < 105 ∧ isFinal = true ∧ body = .full [v] ∧
      encodeComb16ValsM (hintRow1Mod src) [v] = some (rem, payload) ∧
      62 ≤ payload.length ∧ payload.length ≤ 63 ∧
      encodeHintRow src S c isFinal body = packHintRow1Tag (k * hintRow1Mod src + rem) :: payload) ∨
    (∃ k rem late payload, packQuorumFull7 src S = some k ∧ 0 < hintRow2Mod src ∧ rem < hintRow2Mod src ∧
      k * hintRow2Mod src + rem < 84 ∧ isFinal = true ∧ body = .full late ∧
      encodeComb16ValsM (hintRow2Mod src) late = some (rem, payload) ∧ 124 ≤ payload.length ∧
      encodeHintRow src S c isFinal body = packHintRow2Tag (k * hintRow2Mod src + rem) :: payload) ∨
    (∃ idx ps, packQuorum5 S = some idx ∧ idx < 21 ∧ c < 256 ∧ body = .pref ps ∧
      ((∀ p ∈ ps, p.length = prefWidth) ∧ (ps.flatMap id).length ≠ 62) ∧
      encodeHintRow src S c isFinal body = (21 + idx).toUInt8 :: c.toUInt8 :: ps.flatMap id) ∨
    (∃ late, body = .full late ∧
      encodeHintRow src S c isFinal body =
        253 :: 18 :: (Serialize.encodeNat (maskOfNodes S) ++ (Serialize.encodeNat c ++ encodeRowValues late))) ∨
    (∃ ps, body = .pref ps ∧
      encodeHintRow src S c isFinal body =
        253 :: 21 :: (Serialize.encodeNat (maskOfNodes S) ++ (Serialize.encodeNat c ++ encodePrefixes ps))) := by
  unfold encodeHintRow
  cases body with
  | full late =>
    dsimp only
    cases hp : packQuorum5 S with
    | none => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨late, rfl, rfl⟩)))))))))
    | some idx =>
      have hlt := (packQuorum5_lt hp).1
      cases isFinal with
      | true =>
        cases late with
        | nil => exact .inl ⟨idx, rfl, hlt, rfl, rfl, rfl⟩
        | cons v rest =>
          cases rest with
          | nil =>
            dsimp only
            have hfb1 : ∀ out, out = (match encodeComb16Vals3 [v] with
                | some (rem3, p3) =>
                  if rem3 < 3 && p3.length == 64 then (42 + idx * 3 + rem3).toUInt8 :: p3
                  else
                    let e := ConsensusValSerial.encode v
                    if c < 256 && e.length == 64 then idx.toUInt8 :: c.toUInt8 :: e
                    else 253 :: 18 :: (Serialize.encodeNat (maskOfNodes S) ++ (Serialize.encodeNat c ++ encodeRowValues [v]))
                | none =>
                  let e := ConsensusValSerial.encode v
                  if c < 256 && e.length == 64 then idx.toUInt8 :: c.toUInt8 :: e
                  else 253 :: 18 :: (Serialize.encodeNat (maskOfNodes S) ++ (Serialize.encodeNat c ++ encodeRowValues [v]))) →
                (∃ idx' v', (some idx : Option ℕ) = some idx' ∧ idx' < 21 ∧ c < 256 ∧
                  (RowBody.full [v] : RowBody) = .full [v'] ∧ (ConsensusValSerial.encode v').length = 64 ∧
                  out = idx'.toUInt8 :: c.toUInt8 :: ConsensusValSerial.encode v') ∨
                (∃ idx' rem' v' payload', (some idx : Option ℕ) = some idx' ∧ idx' < 21 ∧ true = true ∧
                  (RowBody.full [v] : RowBody) = .full [v'] ∧
                  encodeComb16Vals3 [v'] = some (rem', payload') ∧ rem' < 3 ∧ payload'.length = 64 ∧
                  out = (42 + idx' * 3 + rem').toUInt8 :: payload') ∨
                (∃ late', (RowBody.full [v] : RowBody) = .full late' ∧
                  out = 253 :: 18 :: (Serialize.encodeNat (maskOfNodes S) ++ (Serialize.encodeNat c ++ encodeRowValues late'))) := by
              intro out hout; subst hout
              cases hcb3 : encodeComb16Vals3 [v] with
              | none =>
                dsimp only
                split_ifs with hc
                · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
                  exact .inl ⟨idx, v, rfl, hlt, hc.1, rfl, hc.2, rfl⟩
                · exact .inr (.inr ⟨[v], rfl, rfl⟩)
              | some rp3 =>
                rcases rp3 with ⟨rem3, p3⟩
                dsimp only
                split_ifs with hr3 hc
                · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr3
                  exact .inr (.inl ⟨idx, rem3, v, p3, rfl, hlt, rfl, rfl, hcb3, hr3.1, hr3.2, rfl⟩)
                · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
                  exact .inl ⟨idx, v, rfl, hlt, hc.1, rfl, hc.2, rfl⟩
                · exact .inr (.inr ⟨[v], rfl, rfl⟩)
            cases hpf : packQuorumFull7 src S with
            | none =>
              rcases hfb1 _ rfl with h | h | h
              · exact .inr (.inr (.inr (.inl h)))
              · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
              · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))
            | some k =>
              cases hcm : encodeComb16ValsM (hintRow1Mod src) [v] with
              | none =>
                rcases hfb1 _ rfl with h | h | h
                · exact .inr (.inr (.inr (.inl h)))
                · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
                · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))
              | some rp =>
                rcases rp with ⟨rem, payload⟩
                dsimp only
                by_cases hg : (decide (0 < hintRow1Mod src) && decide (rem < hintRow1Mod src) &&
                    decide (k * hintRow1Mod src + rem < 105) && decide (62 ≤ payload.length) &&
                    decide (payload.length ≤ 63)) = true
                · rw [ite_cond_eq_true _ _ (eq_true hg)]
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
                  exact .inr (.inr (.inr (.inr (.inr (.inr (.inl
                    ⟨k, rem, v, payload, rfl, hg.1.1.1.1, hg.1.1.1.2, hg.1.1.2, rfl, rfl, hcm, hg.1.2, hg.2, rfl⟩))))))
                · rw [ite_cond_eq_false _ _ (eq_false hg)]
                  rcases hfb1 _ rfl with h | h | h
                  · exact .inr (.inr (.inr (.inl h)))
                  · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
                  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))
          | cons w rest2 =>
            dsimp only
            have hfb2 : ∀ out, out = (match encodeComb16Vals (v :: w :: rest2) with
                | some p0 =>
                  if c < 256 && 65 ≤ p0.length then idx.toUInt8 :: c.toUInt8 :: p0
                  else 253 :: 18 :: (Serialize.encodeNat (maskOfNodes S) ++ (Serialize.encodeNat c ++ encodeRowValues (v :: w :: rest2)))
                | none => 253 :: 18 :: (Serialize.encodeNat (maskOfNodes S) ++ (Serialize.encodeNat c ++ encodeRowValues (v :: w :: rest2)))) →
                (∃ idx' late' payload', (some idx : Option ℕ) = some idx' ∧ idx' < 21 ∧ c < 256 ∧
                  (RowBody.full (v :: w :: rest2) : RowBody) = .full late' ∧
                  encodeComb16Vals late' = some payload' ∧ 65 ≤ payload'.length ∧
                  out = idx'.toUInt8 :: c.toUInt8 :: payload') ∨
                (∃ late', (RowBody.full (v :: w :: rest2) : RowBody) = .full late' ∧
                  out = 253 :: 18 :: (Serialize.encodeNat (maskOfNodes S) ++ (Serialize.encodeNat c ++ encodeRowValues late'))) := by
              intro out hout; subst hout
              cases hcb0 : encodeComb16Vals (v :: w :: rest2) with
              | none => exact .inr ⟨_, rfl, rfl⟩
              | some p0 =>
                dsimp only
                split_ifs with hc
                · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                  exact .inl ⟨idx, v :: w :: rest2, p0, rfl, hlt, hc.1, rfl, hcb0, hc.2, rfl⟩
                · exact .inr ⟨_, rfl, rfl⟩
            cases hpf : packQuorumFull7 src S with
            | none =>
              rcases hfb2 _ rfl with h | h
              · exact .inr (.inr (.inr (.inr (.inl h))))
              · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))
            | some k =>
              cases hcm : encodeComb16ValsM (hintRow2Mod src) (v :: w :: rest2) with
              | none =>
                rcases hfb2 _ rfl with h | h
                · exact .inr (.inr (.inr (.inr (.inl h))))
                · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))
              | some rp =>
                rcases rp with ⟨rem, payload⟩
                dsimp only
                by_cases hg : (decide (0 < hintRow2Mod src) && decide (rem < hintRow2Mod src) &&
                    decide (k * hintRow2Mod src + rem < 84) && decide (124 ≤ payload.length)) = true
                · rw [ite_cond_eq_true _ _ (eq_true hg)]
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
                  exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
                    ⟨k, rem, v :: w :: rest2, payload, rfl, hg.1.1.1, hg.1.1.2, hg.1.2, rfl, rfl, hcm, hg.2, rfl⟩)))))))
                · rw [ite_cond_eq_false _ _ (eq_false hg)]
                  rcases hfb2 _ rfl with h | h
                  · exact .inr (.inr (.inr (.inr (.inl h))))
                  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))
      | false =>
        cases late with
        | nil =>
          dsimp only
          split_ifs with hc
          · exact .inr (.inr (.inl ⟨idx, rfl, hlt, hc, rfl, rfl⟩))
          · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨[], rfl, rfl⟩)))))))))
        | cons v rest =>
          cases rest with
          | nil =>
            dsimp only
            split_ifs with hc
            · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
              exact .inr (.inr (.inr (.inl ⟨idx, v, rfl, hlt, hc.1, rfl, hc.2, rfl⟩)))
            · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨[v], rfl, rfl⟩)))))))))
          | cons w rest2 =>
            dsimp only
            cases hcb : encodeComb16Vals (v :: w :: rest2) with
            | none => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl, rfl⟩)))))))))
            | some payload =>
              dsimp only
              split_ifs with hc
              · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                exact .inr (.inr (.inr (.inr (.inl ⟨idx, v :: w :: rest2, payload, rfl, hlt, hc.1, rfl, hcb, hc.2, rfl⟩))))
              · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl, rfl⟩)))))))))
  | pref ps =>
    dsimp only
    cases hp : packQuorum5 S with
    | none => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨ps, rfl, rfl⟩)))))))))
    | some idx =>
      have hlt := (packQuorum5_lt hp).1
      cases isFinal with
      | true =>
        dsimp only
        split_ifs with h1 h2
        · simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
          exact .inr (.inl ⟨idx, ps, rfl, hlt, rfl, rfl, h1.2, h1.1, rfl⟩)
        · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h2
          exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨idx, ps, rfl, hlt, h2.1, rfl, h2.2, rfl⟩))))))))
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨ps, rfl, rfl⟩)))))))))
      | false =>
        dsimp only
        split_ifs with hc
        · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hc
          exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨idx, ps, rfl, hlt, hc.1, rfl, hc.2, rfl⟩))))))))
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨ps, rfl, rfl⟩)))))))))

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem encodeHintVote_cases (k : ℕ) :
    (k < 80 ∧ encodeHintVote k = [k.toUInt8]) ∨
    (80 ≤ k ∧ encodeHintVote k = 253 :: 19 :: hintKeyBytes k) := by
  unfold encodeHintVote
  split_ifs with h
  · exact .inl ⟨h, rfl⟩
  · exact .inr ⟨Nat.le_of_not_lt h, rfl⟩

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem encodeHintBody_ne_nil (off : ℕ) (vals : List ConsensusVal) :
    encodeHintBody off vals ≠ [] := by
  have hnat : ∀ n : ℕ, Serialize.encodeNat n ≠ [] := fun n => by
    unfold Serialize.encodeNat; split_ifs <;> simp
  unfold encodeHintBody
  split_ifs
  · exact hnat _
  · split
    · exact List.append_ne_nil_of_left_ne_nil (hnat _) _
    · exact List.append_ne_nil_of_left_ne_nil (hnat _) _

/-- Shape invariant of all encoded and decodable early-candidate hint payloads. -/
def HintShape (p : ByteString) : Prop :=
  (∃ b a as, ((232 ≤ b.toNat ∧ b.toNat < 247) ∨ b = 249 ∨ b = 250 ∨ b = 254 ∨ b = 255) ∧
    p = b :: a :: as) ∨
  (∃ q, 62 ≤ q.length ∧ p = 126 :: q) ∨
  (∃ b q, 84 ≤ b.toNat ∧ b.toNat < 126 ∧ 124 ≤ q.length ∧ p = b :: q)

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
theorem HintShape.cons_cons {p : ByteString} (h : HintShape p) :
    ∃ b a as, p = b :: a :: as ∧ 84 ≤ b.toNat ∧ (b.toNat < 126 → 124 ≤ (a :: as).length) ∧
      (b.toNat < 127 ∨ 232 ≤ b.toNat) ∧
      b ≠ 253 ∧ b ≠ 252 ∧ b ≠ 251 ∧ b ≠ 248 ∧ b ≠ 247 := by
  rcases h with ⟨b, a, as, hb, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨b, q, hb1, hb2, hq, rfl⟩
  · have hge : 232 ≤ b.toNat := by
      rcases hb with ⟨hge, _⟩ | rfl | rfl | rfl | rfl <;>
        [exact hge; decide; decide; decide; decide]
    have hne253 : b ≠ 253 := by
      rcases hb with ⟨_, hlt⟩ | rfl | rfl | rfl | rfl
      · intro h0; rw [h0] at hlt; simp at hlt
      all_goals decide
    have hne252 : b ≠ 252 := by
      rcases hb with ⟨_, hlt⟩ | rfl | rfl | rfl | rfl
      · intro h0; rw [h0] at hlt; simp at hlt
      all_goals decide
    have hne251 : b ≠ 251 := by
      rcases hb with ⟨_, hlt⟩ | rfl | rfl | rfl | rfl
      · intro h0; rw [h0] at hlt; simp at hlt
      all_goals decide
    have hne248 : b ≠ 248 := by
      rcases hb with ⟨_, hlt⟩ | rfl | rfl | rfl | rfl
      · intro h0; rw [h0] at hlt; simp at hlt
      all_goals decide
    have hne247 : b ≠ 247 := by
      rcases hb with ⟨_, hlt⟩ | rfl | rfl | rfl | rfl
      · intro h0; rw [h0] at hlt; simp at hlt
      all_goals decide
    exact ⟨b, a, as, rfl, by omega, fun hlt => absurd hlt (by omega), .inr hge,
      hne253, hne252, hne251, hne248, hne247⟩
  · cases q with
    | nil => simp at hq
    | cons a as =>
      exact ⟨126, a, as, rfl, by decide, fun hlt => absurd hlt (by decide), .inl (by decide),
        by decide, by decide, by decide, by decide, by decide⟩
  · cases q with
    | nil => simp at hq
    | cons a as =>
      have hlt127 : b.toNat < 127 := by omega
      have hne : ∀ c : UInt8, 127 ≤ c.toNat → b ≠ c := fun c hc he => by
        rw [he] at hlt127; omega
      exact ⟨b, a, as, rfl, hb1, fun _ => hq, .inl hlt127, hne 253 (by decide),
        hne 252 (by decide), hne 251 (by decide), hne 248 (by decide), hne 247 (by decide)⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
private theorem packHint2Tag_shape6 {rem : ℕ} {payload : ByteString}
    (h62 : 62 ≤ payload.length) (hrem : rem < 6) :
    HintShape (packHint2Tag rem :: payload) := by
  unfold packHint2Tag
  split_ifs with h1 h2 h3
  · cases payload with
    | nil => simp at h62
    | cons a as =>
      have hto := toUInt8_toNat_lt (show 244 + rem < 256 by omega)
      exact .inl ⟨_, a, as, .inl ⟨by omega, by omega⟩, rfl⟩
  · cases payload with
    | nil => simp at h62
    | cons a as =>
      have h34 : rem = 3 ∨ rem = 4 := by omega
      rcases h34 with rfl | rfl
      · exact .inl ⟨_, a, as, .inr (.inr (.inr (.inl rfl))), rfl⟩
      · exact .inl ⟨_, a, as, .inr (.inr (.inr (.inr rfl))), rfl⟩
  · exact .inr (.inl ⟨payload, h62, rfl⟩)
  · omega

omit [ConsensusParticipant] [ConsensusCommittee] in
private theorem packHint1FinTag_shape4 {rem : ℕ} {payload : ByteString}
    (h124 : 124 ≤ payload.length) (hrem : rem < 4) :
    HintShape (packHint1FinTag rem :: payload) := by
  unfold packHint1FinTag
  split_ifs with h1
  · cases payload with
    | nil => simp at h124
    | cons a as =>
      have hto := toUInt8_toNat_lt (show 245 + rem < 256 by omega)
      exact .inl ⟨_, a, as, .inl ⟨by omega, by omega⟩, rfl⟩
  · cases payload with
    | nil => simp at h124
    | cons a as =>
      have h23 : rem = 2 ∨ rem = 3 := by omega
      rcases h23 with rfl | rfl
      · exact .inl ⟨_, a, as, .inr (.inr (.inr (.inl rfl))), rfl⟩
      · exact .inl ⟨_, a, as, .inr (.inr (.inr (.inr rfl))), rfl⟩

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem encodeHint_cases (isFinal : Bool) (idx : ℕ) (vals : List ConsensusVal) :
    HintShape (encodeHint isFinal idx vals) := by
  have hfb : ∀ b : UInt8, (b = 249 ∨ b = 250) →
      HintShape (b :: encodeHintBody idx vals) := fun b hb => by
    cases he : encodeHintBody idx vals with
    | nil => exact absurd he (encodeHintBody_ne_nil idx vals)
    | cons a as =>
      rcases hb with rfl | rfl
      · exact .inl ⟨249, a, as, .inr (.inl rfl), rfl⟩
      · exact .inl ⟨250, a, as, .inr (.inr (.inl rfl)), rfl⟩
  unfold encodeHint
  cases vals with
  | nil =>
    dsimp only
    cases isFinal
    · exact hfb 249 (.inl rfl)
    · exact hfb 250 (.inr rfl)
  | cons v rest =>
    cases rest with
    | nil =>
      dsimp only
      by_cases h2 : (decide (idx = 2) && isFinal) = true
      · rw [ite_cond_eq_true _ _ (eq_true h2)]
        cases hc : encodeComb16ValsM 6 [v] with
        | none => exact hfb 250 (.inr rfl)
        | some rp =>
          rcases rp with ⟨rem, payload⟩
          dsimp only
          by_cases hg : (decide (rem < 6) && decide (62 ≤ payload.length) && decide (payload.length < 124)) = true
          · rw [ite_cond_eq_true _ _ (eq_true hg)]
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
            exact packHint2Tag_shape6 hg.1.2 hg.1.1
          · rw [ite_cond_eq_false _ _ (eq_false hg)]
            exact hfb 250 (.inr rfl)
      · rw [ite_cond_eq_false _ _ (eq_false h2)]
        by_cases h0 : (decide (idx = 0) && !isFinal) = true
        · rw [ite_cond_eq_true _ _ (eq_true h0)]
          cases hc : encodeComb16ValsM 6 [v] with
          | none => exact hfb 249 (.inl rfl)
          | some rp =>
            rcases rp with ⟨rem, payload⟩
            dsimp only
            by_cases hg : (decide (rem < 6) && decide (62 ≤ payload.length) && decide (payload.length < 124)) = true
            · rw [ite_cond_eq_true _ _ (eq_true hg)]
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
              cases payload with
              | nil => simp at hg
              | cons a as =>
                have hto := toUInt8_toNat_lt (show 232 + rem < 256 by omega)
                exact .inl ⟨_, a, as, .inl ⟨by omega, by omega⟩, rfl⟩
            · rw [ite_cond_eq_false _ _ (eq_false hg)]
              exact hfb 249 (.inl rfl)
        · rw [ite_cond_eq_false _ _ (eq_false h0)]
          by_cases h1 : idx = 1
          · rw [if_pos h1]
            cases hc : encodeComb16ValsM (if isFinal then 2 else 4) [v] with
            | none => cases isFinal <;> [exact hfb 249 (.inl rfl); exact hfb 250 (.inr rfl)]
            | some rp =>
              rcases rp with ⟨rem, payload⟩
              dsimp only
              by_cases hg : (decide (rem < (if isFinal then 2 else 4)) && decide (62 ≤ payload.length) &&
                  decide (payload.length < 124)) = true
              · rw [ite_cond_eq_true _ _ (eq_true hg)]
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
                cases payload with
                | nil => simp at hg
                | cons a as =>
                  have hto := toUInt8_toNat_lt (show (if isFinal then 242 else 238) + rem < 256 by
                    cases isFinal <;> simp at hg ⊢ <;> omega)
                  exact .inl ⟨_, a, as, .inl ⟨by cases isFinal <;> simp at hg hto ⊢ <;> omega,
                    by cases isFinal <;> simp at hg hto ⊢ <;> omega⟩, rfl⟩
              · rw [ite_cond_eq_false _ _ (eq_false hg)]
                cases isFinal <;> [exact hfb 249 (.inl rfl); exact hfb 250 (.inr rfl)]
          · rw [if_neg h1]
            cases isFinal <;> [exact hfb 249 (.inl rfl); exact hfb 250 (.inr rfl)]
    | cons w rest2 =>
      dsimp only
      by_cases h2 : (decide (idx = 2) && isFinal) = true
      · rw [ite_cond_eq_true _ _ (eq_true h2)]
        cases hc : encodeComb16ValsM 13 (v :: w :: rest2) with
        | none => exact hfb 250 (.inr rfl)
        | some rp =>
          rcases rp with ⟨rem, payload⟩
          dsimp only
          by_cases hg : (decide (rem < 13) && decide (124 ≤ payload.length)) = true
          · rw [ite_cond_eq_true _ _ (eq_true hg)]
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
            have hto := toUInt8_toNat_lt (show 84 + rem < 256 by omega)
            exact .inr (.inr ⟨_, payload, by omega, by omega, hg.2, rfl⟩)
          · rw [ite_cond_eq_false _ _ (eq_false hg)]
            exact hfb 250 (.inr rfl)
      · rw [ite_cond_eq_false _ _ (eq_false h2)]
        by_cases h3 : (decide (idx = 3) && isFinal) = true
        · rw [ite_cond_eq_true _ _ (eq_true h3)]
          cases hc : encodeComb16ValsM 11 (v :: w :: rest2) with
          | none => exact hfb 250 (.inr rfl)
          | some rp =>
            rcases rp with ⟨rem, payload⟩
            dsimp only
            by_cases hg : (decide (rem < 11) && decide (124 ≤ payload.length)) = true
            · rw [ite_cond_eq_true _ _ (eq_true hg)]
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
              have hto := toUInt8_toNat_lt (show 97 + rem < 256 by omega)
              exact .inr (.inr ⟨_, payload, by omega, by omega, hg.2, rfl⟩)
            · rw [ite_cond_eq_false _ _ (eq_false hg)]
              exact hfb 250 (.inr rfl)
        · rw [ite_cond_eq_false _ _ (eq_false h3)]
          by_cases h2n : (decide (idx = 2) && !isFinal) = true
          · rw [ite_cond_eq_true _ _ (eq_true h2n)]
            cases hc : encodeComb16ValsM 3 (v :: w :: rest2) with
            | none => exact hfb 249 (.inl rfl)
            | some rp =>
              rcases rp with ⟨rem, payload⟩
              dsimp only
              by_cases hg : (decide (rem < 3) && decide (124 ≤ payload.length)) = true
              · rw [ite_cond_eq_true _ _ (eq_true hg)]
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
                have hto := toUInt8_toNat_lt (show 108 + rem < 256 by omega)
                exact .inr (.inr ⟨_, payload, by omega, by omega, hg.2, rfl⟩)
              · rw [ite_cond_eq_false _ _ (eq_false hg)]
                exact hfb 249 (.inl rfl)
          · rw [ite_cond_eq_false _ _ (eq_false h2n)]
            by_cases h0 : (decide (idx = 0) && !isFinal) = true
            · rw [ite_cond_eq_true _ _ (eq_true h0)]
              cases hc : encodeComb16ValsM 15 (v :: w :: rest2) with
              | none => exact hfb 249 (.inl rfl)
              | some rp =>
                rcases rp with ⟨rem, payload⟩
                dsimp only
                by_cases hg : (decide (rem < 15) && decide (124 ≤ payload.length)) = true
                · rw [ite_cond_eq_true _ _ (eq_true hg)]
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
                  unfold packHint0Tag
                  split_ifs with hlt6
                  · cases payload with
                    | nil => simp at hg
                    | cons a as =>
                      have hto := toUInt8_toNat_lt (show 232 + rem < 256 by omega)
                      exact .inl ⟨_, a, as, .inl ⟨by omega, by omega⟩, rfl⟩
                  · have hto := toUInt8_toNat_lt (show 105 + rem < 256 by omega)
                    exact .inr (.inr ⟨_, payload, by omega, by omega, hg.2, rfl⟩)
                · rw [ite_cond_eq_false _ _ (eq_false hg)]
                  exact hfb 249 (.inl rfl)
            · rw [ite_cond_eq_false _ _ (eq_false h0)]
              by_cases h1 : idx = 1
              · rw [if_pos h1]
                cases hc : encodeComb16ValsM (if isFinal then 4 else 14) (v :: w :: rest2) with
                | none => cases isFinal <;> [exact hfb 249 (.inl rfl); exact hfb 250 (.inr rfl)]
                | some rp =>
                  rcases rp with ⟨rem, payload⟩
                  dsimp only
                  by_cases hg : (decide (rem < (if isFinal then 4 else 14)) && decide (124 ≤ payload.length)) = true
                  · rw [ite_cond_eq_true _ _ (eq_true hg)]
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
                    cases isFinal with
                    | true =>
                      simp only [ite_true] at hg ⊢
                      exact packHint1FinTag_shape4 hg.2 hg.1
                    | false =>
                      simp only [Bool.false_eq_true, ite_false] at hg ⊢
                      unfold packHint1Tag
                      split_ifs with hlt7
                      · cases payload with
                        | nil => simp at hg
                        | cons a as =>
                          have hto := toUInt8_toNat_lt (show 238 + rem < 256 by omega)
                          exact .inl ⟨_, a, as, .inl ⟨by omega, by omega⟩, rfl⟩
                      · by_cases h13 : rem = 13
                        · subst h13; exact .inr (.inl ⟨payload, by omega, rfl⟩)
                        · have hto := toUInt8_toNat_lt (show 113 + rem < 256 by omega)
                          exact .inr (.inr ⟨_, payload, by omega, by omega, hg.2, rfl⟩)
                  · rw [ite_cond_eq_false _ _ (eq_false hg)]
                    cases isFinal <;> [exact hfb 249 (.inl rfl); exact hfb 250 (.inr rfl)]
              · rw [if_neg h1]
                cases isFinal <;> [exact hfb 249 (.inl rfl); exact hfb 250 (.inr rfl)]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeHint_some {p : ByteString} {h : Bool × ℕ × List ConsensusVal}
    (hd : decodeHint p = some h) :
    HintShape p := by
  unfold decodeHint at hd
  split at hd
  · next q =>
    cases q with
    | nil => simp [decodeHintBody, Serialize.decodeNat] at hd
    | cons a as => exact .inl ⟨249, a, as, .inr (.inl rfl), rfl⟩
  · next q =>
    cases q with
    | nil => simp [decodeHintBody, Serialize.decodeNat] at hd
    | cons a as => exact .inl ⟨250, a, as, .inr (.inr (.inl rfl)), rfl⟩
  · next b q _ _ =>
    by_cases hlen1 : (decide (62 ≤ q.length) && decide (q.length < 124)) = true
    · simp only [hlen1, ite_true] at hd
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hlen1
      by_cases h1 : (decide (232 ≤ b.toNat) && decide (b.toNat < 238)) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        cases q with
        | nil => simp at hlen1
        | cons a as => exact .inl ⟨b, a, as, .inl ⟨h1.1, by omega⟩, rfl⟩
      · rw [ite_cond_eq_false _ _ (eq_false h1)] at hd
        by_cases h2 : (decide (238 ≤ b.toNat) && decide (b.toNat < 242)) = true
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
          cases q with
          | nil => simp at hlen1
          | cons a as => exact .inl ⟨b, a, as, .inl ⟨by omega, by omega⟩, rfl⟩
        · rw [ite_cond_eq_false _ _ (eq_false h2)] at hd
          by_cases h2b : (decide (242 ≤ b.toNat) && decide (b.toNat < 244)) = true
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2b
            cases q with
            | nil => simp at hlen1
            | cons a as => exact .inl ⟨b, a, as, .inl ⟨by omega, by omega⟩, rfl⟩
          · rw [ite_cond_eq_false _ _ (eq_false h2b)] at hd
            by_cases h3 : ((decide (244 ≤ b.toNat) && decide (b.toNat < 247)) || b == 254 || b == 255 || b == 126) = true
            · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h3
              rcases h3 with ((hb | rfl) | rfl) | rfl
              · cases q with
                | nil => simp at hlen1
                | cons a as => exact .inl ⟨b, a, as, .inl ⟨by omega, hb.2⟩, rfl⟩
              · cases q with
                | nil => simp at hlen1
                | cons a as => exact .inl ⟨254, a, as, .inr (.inr (.inr (.inl rfl))), rfl⟩
              · cases q with
                | nil => simp at hlen1
                | cons a as => exact .inl ⟨255, a, as, .inr (.inr (.inr (.inr rfl))), rfl⟩
              · exact .inr (.inl ⟨q, hlen1.1, rfl⟩)
            · rw [ite_cond_eq_false _ _ (eq_false h3)] at hd
              cases hd
    · simp only [hlen1, Bool.false_eq_true, ite_false] at hd
      by_cases hlen2 : decide (124 ≤ q.length) = true
      · simp only [hlen2, ite_true] at hd
        simp only [decide_eq_true_eq] at hlen2
        by_cases h4a : (decide (84 ≤ b.toNat) && decide (b.toNat < 97)) = true
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h4a
          exact .inr (.inr ⟨b, q, h4a.1, by omega, hlen2, rfl⟩)
        · rw [ite_cond_eq_false _ _ (eq_false h4a)] at hd
          by_cases h4b : (decide (97 ≤ b.toNat) && decide (b.toNat < 108)) = true
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at h4b
            exact .inr (.inr ⟨b, q, by omega, by omega, hlen2, rfl⟩)
          · rw [ite_cond_eq_false _ _ (eq_false h4b)] at hd
            by_cases h4c : (decide (108 ≤ b.toNat) && decide (b.toNat < 111)) = true
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at h4c
              exact .inr (.inr ⟨b, q, by omega, by omega, hlen2, rfl⟩)
            · rw [ite_cond_eq_false _ _ (eq_false h4c)] at hd
              by_cases h4d : ((decide (232 ≤ b.toNat) && decide (b.toNat < 238)) ||
                  (decide (111 ≤ b.toNat) && decide (b.toNat < 120))) = true
              · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h4d
                rcases h4d with hb | hb
                · cases q with
                  | nil => simp at hlen2
                  | cons a as => exact .inl ⟨b, a, as, .inl ⟨hb.1, by omega⟩, rfl⟩
                · exact .inr (.inr ⟨b, q, by omega, by omega, hlen2, rfl⟩)
              · rw [ite_cond_eq_false _ _ (eq_false h4d)] at hd
                by_cases h5 : ((decide (238 ≤ b.toNat) && decide (b.toNat < 245)) ||
                    (decide (120 ≤ b.toNat) && decide (b.toNat < 127))) = true
                · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h5
                  rcases h5 with hb | hb
                  · cases q with
                    | nil => simp at hlen2
                    | cons a as => exact .inl ⟨b, a, as, .inl ⟨by omega, by omega⟩, rfl⟩
                  · by_cases hb126 : b = 126
                    · subst hb126; exact .inr (.inl ⟨q, by omega, rfl⟩)
                    · have hlt126 : b.toNat < 126 := by
                        have hne : b.toNat ≠ 126 := fun he => hb126 (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq he))
                        omega
                      exact .inr (.inr ⟨b, q, by omega, hlt126, hlen2, rfl⟩)
                · rw [ite_cond_eq_false _ _ (eq_false h5)] at hd
                  by_cases h6 : ((decide (245 ≤ b.toNat) && decide (b.toNat < 247)) || b == 254 || b == 255) = true
                  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h6
                    rcases h6 with (hb | rfl) | rfl
                    · cases q with
                      | nil => simp at hlen2
                      | cons a as => exact .inl ⟨b, a, as, .inl ⟨by omega, hb.2⟩, rfl⟩
                    · cases q with
                      | nil => simp at hlen2
                      | cons a as => exact .inl ⟨254, a, as, .inr (.inr (.inr (.inl rfl))), rfl⟩
                    · cases q with
                      | nil => simp at hlen2
                      | cons a as => exact .inl ⟨255, a, as, .inr (.inr (.inr (.inr rfl))), rfl⟩
                  · rw [ite_cond_eq_false _ _ (eq_false h6)] at hd
                    cases hd
      · simp only [hlen2, Bool.false_eq_true, ite_false] at hd
        cases hd
  · cases hd

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeHint_of_lt {b : UInt8} {r : ByteString}
    (h : b.toNat < 84 ∨ (127 ≤ b.toNat ∧ b.toNat < 232) ∨ (b.toNat < 126 ∧ r.length < 124) ∨
      (b.toNat < 232 ∧ r.length < 62)) :
    decodeHint (b :: r) = none := by
  have hlt232 : b.toNat < 232 := by
    rcases h with h0 | ⟨_, h0⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> omega
  have h1 : b ≠ 249 := fun heq => by rw [heq] at hlt232; simp at hlt232
  have h2 : b ≠ 250 := fun heq => by rw [heq] at hlt232; simp at hlt232
  have h254 : (b == 254) = false :=
    beq_eq_false_iff_ne.2 (fun heq => by rw [heq] at hlt232; simp at hlt232)
  have h255 : (b == 255) = false :=
    beq_eq_false_iff_ne.2 (fun heq => by rw [heq] at hlt232; simp at hlt232)
  have h3 : ¬ 232 ≤ b.toNat := by omega
  have h4 : ¬ 238 ≤ b.toNat := by omega
  have h4b : ¬ 242 ≤ b.toNat := by omega
  have h5 : ¬ 244 ≤ b.toNat := by omega
  have h5b : ¬ 245 ≤ b.toNat := by omega
  unfold decodeHint
  split
  · next heq => exact absurd (List.cons.inj heq).1 h1
  · next heq => exact absurd (List.cons.inj heq).1 h2
  · next b' q' _ _ heq =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj heq
    rcases h with h84 | ⟨h127, _⟩ | ⟨h126lt, hr124⟩ | ⟨_, hr62⟩
    · have h126 : (b == 126) = false :=
        beq_eq_false_iff_ne.2 (fun heq => by rw [heq] at h84; simp at h84)
      have hn84 : ¬ 84 ≤ b.toNat := by omega
      have hn97 : ¬ 97 ≤ b.toNat := by omega
      have hn108 : ¬ 108 ≤ b.toNat := by omega
      have hn111 : ¬ 111 ≤ b.toNat := by omega
      have hn120 : ¬ 120 ≤ b.toNat := by omega
      simp [h3, h4, h4b, h5, h5b, h254, h255, h126, hn84, hn97, hn108, hn111, hn120]
    · have h126 : (b == 126) = false :=
        beq_eq_false_iff_ne.2 (fun heq => by rw [heq] at h127; simp at h127)
      have hn97 : ¬ b.toNat < 97 := by omega
      have hn108 : ¬ b.toNat < 108 := by omega
      have hn111 : ¬ b.toNat < 111 := by omega
      have hn120 : ¬ b.toNat < 120 := by omega
      have hn127 : ¬ b.toNat < 127 := by omega
      simp [h3, h4, h4b, h5, h5b, h254, h255, h126, hn97, hn108, hn111, hn120, hn127]
    · have h126 : (b == 126) = false :=
        beq_eq_false_iff_ne.2 (fun heq => by rw [heq] at h126lt; simp at h126lt)
      have hn124 : ¬ 124 ≤ r.length := by omega
      simp [h3, h4, h4b, h5, h5b, h254, h255, h126, hn124]
    · have hn62 : ¬ 62 ≤ r.length := by omega
      have hn124 : ¬ 124 ≤ r.length := by omega
      simp [h3, hn62, hn124]
  · next heq => cases heq

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeHintRow_some {n src : ℕ} {p : ByteString} {h : List ℕ × Option ℕ × RowBody}
    (hd : decodeHintRow n src p = some h) :
    (∃ q, p = 253 :: 18 :: q) ∨
    (∃ q, p = 253 :: 21 :: q) ∨
    (∃ b, 83 ≤ b.toNat ∧ b.toNat < 125 ∧ p = [b]) ∨
    (∃ b0 b1, b0.toNat < 42 ∧ p = [b0, b1]) ∨
    (∃ b0 b1 e, b0.toNat < 21 ∧ (e.length = 64 ∨ 65 ≤ e.length) ∧ p = b0 :: b1 :: e) ∨
    (∃ b0 b1 e, 21 ≤ b0.toNat ∧ b0.toNat < 42 ∧ e.length % prefWidth = 0 ∧ p = b0 :: b1 :: e) ∨
    (∃ b0 b1 e, ((127 ≤ b0.toNat ∧ b0.toNat < 190) ∨ (190 ≤ b0.toNat ∧ b0.toNat < 232)) ∧
      62 ≤ (b1 :: e).length ∧ (b1 :: e).length ≤ 63 ∧ p = b0 :: b1 :: e) ∨
    (∃ b0 b1 e, 42 ≤ b0.toNat ∧ b0.toNat < 105 ∧ (b1 :: e).length = 64 ∧ p = b0 :: b1 :: e) ∨
    (∃ b0 b1 e, ((42 ≤ b0.toNat ∧ b0.toNat < 84) ∨ (190 ≤ b0.toNat ∧ b0.toNat < 232)) ∧
      124 ≤ (b1 :: e).length ∧ p = b0 :: b1 :: e) ∨
    (∃ b0 b1 e, 104 ≤ b0.toNat ∧ b0.toNat < 125 ∧ (b1 :: e).length ≤ 60 ∧
      (b1 :: e).length % prefWidth = 0 ∧ p = b0 :: b1 :: e) := by
  unfold decodeHintRow at hd
  split at hd
  · exact .inl ⟨_, rfl⟩
  · exact .inr (.inl ⟨_, rfl⟩)
  · split_ifs at hd with h1 h2
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      exact .inr (.inr (.inl ⟨_, h1.1.1, by omega, rfl⟩))
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      exact .inr (.inr (.inl ⟨_, by omega, h2.1.2, rfl⟩))
  · split_ifs at hd with h1 h2
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      exact .inr (.inr (.inr (.inl ⟨_, _, by omega, rfl⟩)))
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      exact .inr (.inr (.inr (.inl ⟨_, _, h2.1.2, rfl⟩)))
  · dsimp only at hd
    split_ifs at hd with h1 h2 h3 h4 h5 h6 h7
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
      exact .inr (.inr (.inr (.inr (.inl ⟨_, _, _, h1.1.1, .inl h1.1.2, rfl⟩))))
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      exact .inr (.inr (.inr (.inr (.inl ⟨_, _, _, h2.1.1, .inr h2.1.2, rfl⟩))))
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
      exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, h3.1.1.1, h3.1.1.2, h3.1.2.1, rfl⟩)))))
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
      cases hu : unpackHintRow1Tag _ with
      | none => rw [hu] at hd; cases hd
      | some code =>
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inl
          ⟨_, _, _, unpackHintRow1Tag_some hu, h4.1.1.1, h4.1.1.2, rfl⟩))))))
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h5
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
        ⟨_, _, _, h5.1.1.2, h5.1.2, h5.1.1.1, rfl⟩)))))))
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h6
      cases hu : unpackHintRow2Tag _ with
      | none => rw [hu] at hd; cases hd
      | some code =>
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
          ⟨_, _, _, unpackHintRow2Tag_some hu, h6.1.1, rfl⟩))))))))
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h7
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        ⟨_, _, _, h7.1.1.1.1, h7.1.1.1.2, h7.1.1.2, h7.1.2, rfl⟩))))))))
  · cases hd

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeHintRow_length {n src : ℕ} {p : ByteString} {h : List ℕ × Option ℕ × RowBody}
    (hd : decodeHintRow n src p = some h) : h.1.length ≤ n := by
  unfold decodeHintRow at hd
  split at hd
  · obtain ⟨m, -, hd⟩ := Option.bind_eq_some_iff.1 hd
    split_ifs at hd with hm
    obtain ⟨k, -, hd⟩ := Option.bind_eq_some_iff.1 hd
    obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 hd
    exact hm
  · obtain ⟨m, -, hd⟩ := Option.bind_eq_some_iff.1 hd
    split_ifs at hd with hm
    obtain ⟨k, -, hd⟩ := Option.bind_eq_some_iff.1 hd
    obtain ⟨ps, -, rfl⟩ := Option.map_eq_some_iff.1 hd
    exact hm
  · split_ifs at hd with h1 h2
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      cases hd
      rw [unpackQuorum5_len_lt (show _ - 83 < 21 by omega)]
      exact h1.2
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      cases hd
      rw [unpackQuorum5_len_lt (show _ - 104 < 21 by omega)]
      exact h2.2
  · split_ifs at hd with h1 h2
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      cases hd
      simpa [unpackQuorum5_len_lt h1.1] using h1.2
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      cases hd
      rw [unpackQuorum5_len_lt (show _ - 21 < 21 by omega)]
      exact h2.2
  · dsimp only at hd
    split_ifs at hd with h1 h2 h3 h4 h5 h6 h7
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
      obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 hd
      simpa [unpackQuorum5_len_lt h1.1.1] using h1.2
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.1 hd
      simpa [unpackQuorum5_len_lt h2.1.1] using h2.2
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
      cases hd
      rw [unpackQuorum5_len_lt (show _ - 21 < 21 by omega)]
      exact h3.2
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
      cases hu : unpackHintRow1Tag _ with
      | none => rw [hu] at hd; cases hd
      | some code =>
        rw [hu] at hd; dsimp only at hd
        cases hq : unpackQuorumFull7 src (code / hintRow1Mod src) with
        | none => rw [hq] at hd; cases hd
        | some S =>
          rw [hq] at hd
          cases hcb : decodeComb16ValsM (hintRow1Mod src) (code % hintRow1Mod src) _ with
          | none => rw [hcb] at hd; cases hd
          | some l =>
            rw [hcb] at hd; dsimp only at hd; cases hd
            simpa [unpackQuorumFull7_len hq] using h4.2
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h5
      obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.1 hd
      rw [unpackQuorum5_len_lt (show (_ - 42) / 3 < 21 by omega)]
      exact h5.2
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h6
      cases hu : unpackHintRow2Tag _ with
      | none => rw [hu] at hd; cases hd
      | some code =>
        rw [hu] at hd; dsimp only at hd
        cases hq : unpackQuorumFull7 src (code / hintRow2Mod src) with
        | none => rw [hq] at hd; cases hd
        | some S =>
          rw [hq] at hd
          cases hcb : decodeComb16ValsM (hintRow2Mod src) (code % hintRow2Mod src) _ with
          | none => rw [hcb] at hd; cases hd
          | some l =>
            rw [hcb] at hd; dsimp only at hd; cases hd
            simpa [unpackQuorumFull7_len hq] using h6.2
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h7
      cases hd
      rw [unpackQuorum5_len_lt (show _ - 104 < 21 by omega)]
      exact h7.2
  · cases hd

omit [ConsensusParticipant] [ConsensusCommittee] in
private theorem toUInt8_ne_253 {k : ℕ} (hk : k < 253) : k.toUInt8 ≠ 253 := by
  intro heq
  have := congrArg UInt8.toNat heq
  rw [toUInt8_toNat_lt (by omega)] at this
  simp at this
  omega

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeHint_encodeHintRow (src : ℕ) (S : List ℕ) (c : ℕ) (isFinal : Bool) (body : RowBody) :
    decodeHint (encodeHintRow src S c isFinal body) = none := by
  rcases encodeHintRow_cases src S c isFinal body with
    ⟨idx, -, hlt, -, -, h⟩ | ⟨idx, ps, -, hlt, -, -, hpslen, hpw, h⟩ | ⟨idx, -, hlt, -, -, h⟩ |
    ⟨idx, v, -, hlt, -, -, -, h⟩ | ⟨idx, late, payload, -, hlt, -, -, -, -, h⟩ |
    ⟨idx, rem, v, payload, -, hlt, -, -, -, hrem, hplen, h⟩ |
    ⟨k, rem, v, payload, -, -, -, hcode, -, -, -, -, -, h⟩ |
    ⟨k, rem, late, payload, -, -, -, hcode, -, -, -, -, h⟩ |
    ⟨idx, ps, -, hlt, -, -, -, h⟩ | ⟨late, -, h⟩ | ⟨ps, -, h⟩ <;> rw [h]
  · exact decodeHint_of_lt (.inr (.inr (.inr ⟨by rw [toUInt8_toNat_lt (by omega)]; omega, by simp⟩)))
  · have hfl := flatMap_id_prefWidth hpw
    exact decodeHint_of_lt (.inr (.inr (.inr ⟨by rw [toUInt8_toNat_lt (by omega)]; omega,
      by rw [hfl]; unfold prefWidth; omega⟩)))
  · exact decodeHint_of_lt (.inl (by rw [toUInt8_toNat_lt (by omega)]; omega))
  · exact decodeHint_of_lt (.inl (by rw [toUInt8_toNat_lt (by omega)]; omega))
  · exact decodeHint_of_lt (.inl (by rw [toUInt8_toNat_lt (by omega)]; omega))
  · exact decodeHint_of_lt (.inr (.inr (.inl ⟨by rw [toUInt8_toNat_lt (by omega)]; omega, by omega⟩)))
  · rcases (packHintRow1Tag_spec hcode).2 with hb | hb
    · exact decodeHint_of_lt (.inr (.inl ⟨hb.1, by omega⟩))
    · exact decodeHint_of_lt (.inr (.inl ⟨by omega, hb.2⟩))
  · rcases (packHintRow2Tag_spec hcode).2 with hb | hb
    · exact decodeHint_of_lt (.inl hb.2)
    · exact decodeHint_of_lt (.inr (.inl ⟨by omega, hb.2⟩))
  · exact decodeHint_of_lt (.inl (by rw [toUInt8_toNat_lt (by omega)]; omega))
  · simp [decodeHint]
  · simp [decodeHint]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem HintShape.decodeVoteSome_none {p : ByteString} (hs : HintShape p) :
    decodeVoteSome p = none := by
  obtain ⟨b, a, as, rfl, _, hlen124, _, hne253, _, _, _, _⟩ := hs.cons_cons
  unfold decodeVoteSome
  split
  · next he => cases he
  · next he => exact absurd (List.cons.inj he).1 hne253
  · next b' q _ he =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj he
    have hc1 : (decide (b = 125) && ((a :: as).length == 64)) = false := by
      rw [Bool.and_eq_false_iff]
      by_cases hb : b = 125
      · right; rw [beq_eq_false_iff_ne]; have := hlen124 (by rw [hb]; decide); omega
      · left; exact decide_eq_false hb
    have hc2 : (decide (b.toNat < 125) && ((a :: as).length == 63)) = false := by
      rw [Bool.and_eq_false_iff]
      by_cases hb : b.toNat < 125
      · right; rw [beq_eq_false_iff_ne]; have := hlen124 (by omega); omega
      · left; exact decide_eq_false hb
    simp only [hc1, hc2, Bool.false_eq_true, ite_false]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeHintRow_encodeHint (n src : ℕ) (isFinal : Bool) (off : ℕ) (vals : List ConsensusVal) :
    decodeHintRow n src (encodeHint isFinal off vals) = none := by
  obtain ⟨b, a, as, heq, hge84, hlen124, hbd, hne253, _, _, _, _⟩ :=
    (encodeHint_cases isFinal off vals).cons_cons
  rw [heq]
  cases hd : decodeHintRow n src (b :: a :: as) with
  | none => rfl
  | some h =>
    rcases decodeHintRow_some hd with
      ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, -, -, h1⟩ | ⟨_, _, hlt, h1⟩ | ⟨_, _, _, hlt, -, h1⟩ |
      ⟨_, _, _, -, hlt, -, h1⟩ | ⟨_, _, _, hb1, -, -, h1⟩ | ⟨_, _, _, -, hlt, he64, h1⟩ |
      ⟨_, _, _, hb2, -, h1⟩ | ⟨_, _, _, -, hlt, hle60, -, h1⟩
    · exact absurd (List.cons.inj h1).1 hne253
    · exact absurd (List.cons.inj h1).1 hne253
    · cases h1
    · have := (List.cons.inj h1).1; subst this; omega
    · have := (List.cons.inj h1).1; subst this; omega
    · have := (List.cons.inj h1).1; subst this; omega
    · have := (List.cons.inj h1).1; subst this
      rcases hbd with hlt127 | hge232 <;> rcases hb1 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · obtain ⟨rfl, htail⟩ := List.cons.inj h1
      rw [← htail] at he64
      have := hlen124 (by omega)
      omega
    · have := (List.cons.inj h1).1; subst this
      rcases hbd with hlt127 | hge232 <;> rcases hb2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · obtain ⟨rfl, htail⟩ := List.cons.inj h1
      rw [← htail] at hle60
      have := hlen124 (by omega)
      omega

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeActivated_encodeHint (isFinal : Bool) (off : ℕ) (vals : List ConsensusVal) :
    decodeActivated (encodeHint isFinal off vals) = none := by
  obtain ⟨b, a, as, heq, _, _, _, hne253, _, _, _, _⟩ :=
    (encodeHint_cases isFinal off vals).cons_cons
  rw [heq]
  unfold decodeActivated; split <;> simp_all

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeActivated_encodeHintRow {src : ℕ} (S : List ℕ) (c : ℕ) (isFinal : Bool) (body : RowBody) :
    decodeActivated (encodeHintRow src S c isFinal body) = none := by
  rcases encodeHintRow_cases src S c isFinal body with
    ⟨idx, -, hlt, -, -, h⟩ | ⟨idx, ps, -, hlt, -, -, -, -, h⟩ | ⟨idx, -, hlt, -, -, h⟩ |
    ⟨idx, v, -, hlt, -, -, -, h⟩ | ⟨idx, late, payload, -, hlt, -, -, -, -, h⟩ |
    ⟨idx, rem, v, payload, -, hlt, -, -, -, hrem, -, h⟩ |
    ⟨k, rem, v, payload, -, -, -, hcode, -, -, -, -, -, h⟩ |
    ⟨k, rem, late, payload, -, -, -, hcode, -, -, -, -, h⟩ |
    ⟨idx, ps, -, hlt, -, -, -, h⟩ | ⟨late, -, h⟩ | ⟨ps, -, h⟩ <;> rw [h]
  · simp [decodeActivated, toUInt8_ne_253 (show 83 + idx < 253 by omega)]
  · have hne := toUInt8_ne_253 (show 104 + idx < 253 by omega)
    unfold decodeActivated; split <;> simp_all
  · simp [decodeActivated, toUInt8_ne_253 (show idx < 253 by omega)]
  · simp [decodeActivated, toUInt8_ne_253 (show idx < 253 by omega)]
  · simp [decodeActivated, toUInt8_ne_253 (show idx < 253 by omega)]
  · have hne := toUInt8_ne_253 (show 42 + idx * 3 + rem < 253 by omega)
    unfold decodeActivated; split <;> simp_all
  · have hlt232 : (packHintRow1Tag (k * hintRow1Mod src + rem)).toNat < 232 := by
      rcases (packHintRow1Tag_spec hcode).2 with hb | hb <;> omega
    have hne : packHintRow1Tag (k * hintRow1Mod src + rem) ≠ 253 := fun he => by
      rw [he] at hlt232; simp at hlt232
    unfold decodeActivated; split <;> simp_all
  · have hlt232 : (packHintRow2Tag (k * hintRow2Mod src + rem)).toNat < 232 := by
      rcases (packHintRow2Tag_spec hcode).2 with hb | hb <;> omega
    have hne : packHintRow2Tag (k * hintRow2Mod src + rem) ≠ 253 := fun he => by
      rw [he] at hlt232; simp at hlt232
    unfold decodeActivated; split <;> simp_all
  · have hne := toUInt8_ne_253 (show 21 + idx < 253 by omega)
    unfold decodeActivated; split <;> simp_all
  · rfl
  · rfl

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeVoteSome_encodeHint (isFinal : Bool) (off : ℕ) (vals : List ConsensusVal) :
    decodeVoteSome (encodeHint isFinal off vals) = none :=
  (encodeHint_cases isFinal off vals).decodeVoteSome_none

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeVoteSome_encodeHintRow {src : ℕ} (S : List ℕ) (c : ℕ) (isFinal : Bool) (body : RowBody) :
    decodeVoteSome (encodeHintRow src S c isFinal body) = none := by
  rcases encodeHintRow_cases src S c isFinal body with
    ⟨idx, -, hlt, -, -, h⟩ | ⟨idx, ps, -, hlt, -, -, hpslen, hpw, h⟩ | ⟨idx, -, hlt, -, -, h⟩ |
    ⟨idx, v, -, hlt, -, -, hlen, h⟩ | ⟨idx, late, payload, -, hlt, -, -, -, hplen, h⟩ |
    ⟨idx, rem, v, payload, -, hlt, -, -, -, hrem, hplen, h⟩ |
    ⟨k, rem, v, payload, -, -, -, hcode, -, -, -, hlo, hhi, h⟩ |
    ⟨k, rem, late, payload, -, -, -, hcode, -, -, -, hplen, h⟩ |
    ⟨idx, ps, -, hlt, -, -, hpw, h⟩ | ⟨late, -, h⟩ | ⟨ps, -, h⟩ <;> rw [h]
  · simp [decodeVoteSome]
  · have hne := toUInt8_ne_253 (show 104 + idx < 253 by omega)
    have hto := toUInt8_toNat_lt (show 104 + idx < 256 by omega)
    have hne125 : (104 + idx).toUInt8 ≠ 125 := by
      intro heq; have := congrArg UInt8.toNat heq; rw [hto] at this; simp at this; omega
    have hfl := flatMap_id_prefWidth hpw
    have hne63 : (ps.flatMap id).length ≠ 63 := by rw [hfl]; unfold prefWidth; omega
    unfold decodeVoteSome
    split
    · next hq => cases hq
    · next q heq => exact absurd (List.cons.inj heq).1 hne
    · next b q _ heq =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      rw [if_neg (by intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact hne125 h.1),
          if_neg (by intro h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact hne63 h.2)]
  · have hne := toUInt8_ne_253 (show idx < 253 by omega)
    unfold decodeVoteSome
    split
    · next hq => cases hq
    · next q heq => exact absurd (List.cons.inj heq).1 hne
    · next b q _ heq =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      simp
  · have hne := toUInt8_ne_253 (show idx < 253 by omega)
    have h65 : (c.toUInt8 :: ConsensusValSerial.encode v).length = 65 := by simp [hlen]
    simp [decodeVoteSome, hne, h65]
  · have hne := toUInt8_ne_253 (show idx < 253 by omega)
    have hne63 : (c.toUInt8 :: payload).length ≠ 63 := by simp only [List.length_cons]; omega
    have hne64 : (c.toUInt8 :: payload).length ≠ 64 := by simp only [List.length_cons]; omega
    unfold decodeVoteSome
    split
    · next hq => cases hq
    · next q heq => exact absurd (List.cons.inj heq).1 hne
    · next b q _ heq =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      rw [if_neg (by intro h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact hne64 h.2),
          if_neg (by intro h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact hne63 h.2)]
  · have hne := toUInt8_ne_253 (show 42 + idx * 3 + rem < 253 by omega)
    have hto := toUInt8_toNat_lt (show 42 + idx * 3 + rem < 256 by omega)
    have hne125 : (42 + idx * 3 + rem).toUInt8 ≠ 125 := by
      intro heq; have := congrArg UInt8.toNat heq; rw [hto] at this; simp at this; omega
    have hne63 : payload.length ≠ 63 := by omega
    unfold decodeVoteSome
    split
    · next hq => cases hq
    · next q heq => exact absurd (List.cons.inj heq).1 hne
    · next b q _ heq =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      rw [if_neg (by intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact hne125 h.1),
          if_neg (by intro h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact hne63 h.2)]
  · have hbd : 127 ≤ (packHintRow1Tag (k * hintRow1Mod src + rem)).toNat ∧
        (packHintRow1Tag (k * hintRow1Mod src + rem)).toNat < 232 := by
      rcases (packHintRow1Tag_spec hcode).2 with hb | hb <;> exact ⟨by omega, by omega⟩
    have hne : packHintRow1Tag (k * hintRow1Mod src + rem) ≠ 253 := fun he => by
      rw [he] at hbd; simp at hbd
    have hne125 : packHintRow1Tag (k * hintRow1Mod src + rem) ≠ 125 := fun he => by
      rw [he] at hbd; simp at hbd
    have hnl125 : ¬ (packHintRow1Tag (k * hintRow1Mod src + rem)).toNat < 125 := by omega
    unfold decodeVoteSome
    split
    · next hq => cases hq
    · next q heq => exact absurd (List.cons.inj heq).1 hne
    · next b q _ heq =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      rw [if_neg (by intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact hne125 h.1),
          if_neg (by intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact hnl125 h.1)]
  · have hlt232 : (packHintRow2Tag (k * hintRow2Mod src + rem)).toNat < 232 := by
      rcases (packHintRow2Tag_spec hcode).2 with hb | hb <;> omega
    have hne : packHintRow2Tag (k * hintRow2Mod src + rem) ≠ 253 := fun he => by
      rw [he] at hlt232; simp at hlt232
    have hne63 : payload.length ≠ 63 := by omega
    have hne64 : payload.length ≠ 64 := by omega
    unfold decodeVoteSome
    split
    · next hq => cases hq
    · next q heq => exact absurd (List.cons.inj heq).1 hne
    · next b q _ heq =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      rw [if_neg (by intro h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact hne64 h.2),
          if_neg (by intro h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact hne63 h.2)]
  · have hne := toUInt8_ne_253 (show 21 + idx < 253 by omega)
    have hto := toUInt8_toNat_lt (show 21 + idx < 256 by omega)
    have hne125 : (21 + idx).toUInt8 ≠ 125 := by
      intro heq; have := congrArg UInt8.toNat heq; rw [hto] at this; simp at this; omega
    have h62 := hpw.2
    have hne63 : (c.toUInt8 :: ps.flatMap id).length ≠ 63 := by
      simp only [List.length_cons]
      omega
    unfold decodeVoteSome
    split
    · next hq => cases hq
    · next q heq =>
      exact absurd (List.cons.inj heq).1 hne
    · next b q _ heq =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      rw [if_neg (by intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact hne125 h.1),
          if_neg (by intro h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact hne63 h.2)]
  · simp [decodeVoteSome]
  · simp [decodeVoteSome]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeRow_encodeHint (n : ℕ) (isFinal : Bool) (off : ℕ) (vals : List ConsensusVal) :
    decodeRow n (encodeHint isFinal off vals) = none := by
  obtain ⟨b, a, as, heq, _, _, hbd, hne253, _, _, _, _⟩ :=
    (encodeHint_cases isFinal off vals).cons_cons
  rw [heq]
  rcases hbd with hlt | hge
  · have hng : ¬ 127 ≤ b.toNat := by omega
    simp only [decodeRow, hne253, ite_false, hng, decide_false, Bool.false_and, Bool.false_eq_true]
  · have hnl : ¬ b.toNat < 190 := by omega
    simp only [decodeRow, hne253, ite_false, hnl, decide_false, Bool.and_false, Bool.false_and,
      Bool.false_eq_true]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeRow_encodeHintRow {src : ℕ} (n : ℕ) (S : List ℕ) (c : ℕ) (isFinal : Bool) (body : RowBody) :
    decodeRow n (encodeHintRow src S c isFinal body) = none := by
  rcases encodeHintRow_cases src S c isFinal body with
    ⟨idx, -, hlt, -, -, h⟩ | ⟨idx, ps, -, hlt, -, -, -, -, h⟩ | ⟨idx, -, hlt, -, -, h⟩ |
    ⟨idx, v, -, hlt, -, -, -, h⟩ | ⟨idx, late, payload, -, hlt, -, -, -, -, h⟩ |
    ⟨idx, rem, v, payload, -, hlt, -, -, -, hrem, -, h⟩ |
    ⟨k, rem, v, payload, -, -, -, hcode, -, -, -, hlo, hhi, h⟩ |
    ⟨k, rem, late, payload, -, -, -, hcode, -, -, -, -, h⟩ |
    ⟨idx, ps, -, hlt, -, -, -, h⟩ | ⟨late, -, h⟩ | ⟨ps, -, h⟩ <;> rw [h]
  · have hto := toUInt8_toNat_lt (show 83 + idx < 256 by omega)
    have hne := toUInt8_ne_253 (show 83 + idx < 253 by omega)
    have hnl : ¬ 127 ≤ (83 + idx).toUInt8.toNat := by omega
    simp only [decodeRow, hne, ite_false, hnl, decide_false, Bool.false_and, Bool.false_eq_true]
  · have hto := toUInt8_toNat_lt (show 104 + idx < 256 by omega)
    have hne := toUInt8_ne_253 (show 104 + idx < 253 by omega)
    have hnl : ¬ 127 ≤ (104 + idx).toUInt8.toNat := by omega
    simp only [decodeRow, hne, ite_false, hnl, decide_false, Bool.false_and, Bool.false_eq_true]
  · have hto := toUInt8_toNat_lt (show idx < 256 by omega)
    have hne := toUInt8_ne_253 (show idx < 253 by omega)
    have hnl : ¬ 127 ≤ idx.toUInt8.toNat := by omega
    simp only [decodeRow, hne, ite_false, hnl, decide_false, Bool.false_and, Bool.false_eq_true]
  · have hto := toUInt8_toNat_lt (show idx < 256 by omega)
    have hne := toUInt8_ne_253 (show idx < 253 by omega)
    have hnl : ¬ 127 ≤ idx.toUInt8.toNat := by omega
    simp only [decodeRow, hne, ite_false, hnl, decide_false, Bool.false_and, Bool.false_eq_true]
  · have hto := toUInt8_toNat_lt (show idx < 256 by omega)
    have hne := toUInt8_ne_253 (show idx < 253 by omega)
    have hnl : ¬ 127 ≤ idx.toUInt8.toNat := by omega
    simp only [decodeRow, hne, ite_false, hnl, decide_false, Bool.false_and, Bool.false_eq_true]
  · have hto := toUInt8_toNat_lt (show 42 + idx * 3 + rem < 256 by omega)
    have hne := toUInt8_ne_253 (show 42 + idx * 3 + rem < 253 by omega)
    have hnl : ¬ 127 ≤ (42 + idx * 3 + rem).toUInt8.toNat := by omega
    simp only [decodeRow, hne, ite_false, hnl, decide_false, Bool.false_and, Bool.false_eq_true]
  · have hlt232 : (packHintRow1Tag (k * hintRow1Mod src + rem)).toNat < 232 := by
      rcases (packHintRow1Tag_spec hcode).2 with hb | hb <;> omega
    have hne : packHintRow1Tag (k * hintRow1Mod src + rem) ≠ 253 := fun he => by
      rw [he] at hlt232; simp at hlt232
    simp only [decodeRow, hne, ite_false, hlo, hhi, decide_true, Bool.and_self, Bool.not_true,
      Bool.and_false, Bool.false_and, Bool.false_eq_true]
  · rcases (packHintRow2Tag_spec hcode).2 with hb | hb
    · have hne : packHintRow2Tag (k * hintRow2Mod src + rem) ≠ 253 := fun he => by
        rw [he] at hb; simp at hb
      have hnl : ¬ 127 ≤ (packHintRow2Tag (k * hintRow2Mod src + rem)).toNat := by omega
      simp only [decodeRow, hne, ite_false, hnl, decide_false, Bool.false_and, Bool.false_eq_true]
    · have hne : packHintRow2Tag (k * hintRow2Mod src + rem) ≠ 253 := fun he => by
        rw [he] at hb; simp at hb
      have hnl : ¬ (packHintRow2Tag (k * hintRow2Mod src + rem)).toNat < 190 := by omega
      simp only [decodeRow, hne, ite_false, hnl, decide_false, Bool.and_false, Bool.false_and,
        Bool.false_eq_true]
  · have hto := toUInt8_toNat_lt (show 21 + idx < 256 by omega)
    have hne := toUInt8_ne_253 (show 21 + idx < 253 by omega)
    have hnl : ¬ 127 ≤ (21 + idx).toUInt8.toNat := by omega
    simp only [decodeRow, hne, ite_false, hnl, decide_false, Bool.false_and, Bool.false_eq_true]
  · simp [decodeRow]
  · simp [decodeRow]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeOwnRow_encodeHint (n : ℕ) (isFinal : Bool) (off : ℕ) (vals : List ConsensusVal) :
    decodeOwnRow n (encodeHint isFinal off vals) = none := rfl

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeOwnRow_encodeHintRow {src : ℕ} (n : ℕ) (S : List ℕ) (c : ℕ) (isFinal : Bool) (body : RowBody) :
    decodeOwnRow n (encodeHintRow src S c isFinal body) = none := rfl

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeBallot_encodeHint (n : ℕ) (isFinal : Bool) (off : ℕ) (vals : List ConsensusVal) :
    decodeBallot n (encodeHint isFinal off vals) = none := by
  obtain ⟨b, a, as, heq, _, _, hbd, hne253, _, _, _, _⟩ :=
    (encodeHint_cases isFinal off vals).cons_cons
  rw [heq]
  rcases hbd with hlt | hge
  · have hng : ¬ 211 ≤ b.toNat := by omega
    simp only [decodeBallot, hne253, ite_false, hng, decide_false, Bool.false_and, Bool.false_eq_true]
  · have hnl : ¬ b.toNat < 232 := by omega
    simp only [decodeBallot, hne253, ite_false, hnl, decide_false, Bool.and_false, Bool.false_and,
      Bool.false_eq_true]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeBallot_encodeHintRow {src : ℕ} (n : ℕ) (S : List ℕ) (c : ℕ) (isFinal : Bool) (body : RowBody) :
    decodeBallot n (encodeHintRow src S c isFinal body) = none := by
  rcases encodeHintRow_cases src S c isFinal body with
    ⟨idx, -, hlt, -, -, h⟩ | ⟨idx, ps, -, hlt, -, -, -, -, h⟩ | ⟨idx, -, hlt, -, -, h⟩ |
    ⟨idx, v, -, hlt, -, -, -, h⟩ | ⟨idx, late, payload, -, hlt, -, -, -, -, h⟩ |
    ⟨idx, rem, v, payload, -, hlt, -, -, -, hrem, -, h⟩ |
    ⟨k, rem, v, payload, -, -, -, hcode, -, -, -, -, hhi, h⟩ |
    ⟨k, rem, late, payload, -, -, -, hcode, -, -, -, hplen, h⟩ |
    ⟨idx, ps, -, hlt, -, -, -, h⟩ | ⟨late, -, h⟩ | ⟨ps, -, h⟩ <;> rw [h]
  · have hto := toUInt8_toNat_lt (show 83 + idx < 256 by omega)
    have hne := toUInt8_ne_253 (show 83 + idx < 253 by omega)
    have hnl : ¬ 211 ≤ (83 + idx).toUInt8.toNat := by omega
    simp only [decodeBallot, hne, ite_false, hnl, decide_false, Bool.false_and, Bool.false_eq_true]
  · have hto := toUInt8_toNat_lt (show 104 + idx < 256 by omega)
    have hne := toUInt8_ne_253 (show 104 + idx < 253 by omega)
    have hnl : ¬ 211 ≤ (104 + idx).toUInt8.toNat := by omega
    simp only [decodeBallot, hne, ite_false, hnl, decide_false, Bool.false_and, Bool.false_eq_true]
  · have hto := toUInt8_toNat_lt (show idx < 256 by omega)
    have hne := toUInt8_ne_253 (show idx < 253 by omega)
    have hnl : ¬ 211 ≤ idx.toUInt8.toNat := by omega
    simp only [decodeBallot, hne, ite_false, hnl, decide_false, Bool.false_and, Bool.false_eq_true]
  · have hto := toUInt8_toNat_lt (show idx < 256 by omega)
    have hne := toUInt8_ne_253 (show idx < 253 by omega)
    have hnl : ¬ 211 ≤ idx.toUInt8.toNat := by omega
    simp only [decodeBallot, hne, ite_false, hnl, decide_false, Bool.false_and, Bool.false_eq_true]
  · have hto := toUInt8_toNat_lt (show idx < 256 by omega)
    have hne := toUInt8_ne_253 (show idx < 253 by omega)
    have hnl : ¬ 211 ≤ idx.toUInt8.toNat := by omega
    simp only [decodeBallot, hne, ite_false, hnl, decide_false, Bool.false_and, Bool.false_eq_true]
  · have hto := toUInt8_toNat_lt (show 42 + idx * 3 + rem < 256 by omega)
    have hne := toUInt8_ne_253 (show 42 + idx * 3 + rem < 253 by omega)
    have hnl : ¬ 211 ≤ (42 + idx * 3 + rem).toUInt8.toNat := by omega
    simp only [decodeBallot, hne, ite_false, hnl, decide_false, Bool.false_and, Bool.false_eq_true]
  · have hlt232 : (packHintRow1Tag (k * hintRow1Mod src + rem)).toNat < 232 := by
      rcases (packHintRow1Tag_spec hcode).2 with hb | hb <;> omega
    have hne : packHintRow1Tag (k * hintRow1Mod src + rem) ≠ 253 := fun he => by
      rw [he] at hlt232; simp at hlt232
    have hne64 : (payload.length == 64) = false := beq_eq_false_iff_ne.2 (by omega)
    simp only [decodeBallot, hne, ite_false, hne64, Bool.and_false, Bool.false_and, Bool.false_eq_true]
  · have hlt232 : (packHintRow2Tag (k * hintRow2Mod src + rem)).toNat < 232 := by
      rcases (packHintRow2Tag_spec hcode).2 with hb | hb <;> omega
    have hne : packHintRow2Tag (k * hintRow2Mod src + rem) ≠ 253 := fun he => by
      rw [he] at hlt232; simp at hlt232
    have hne64 : (payload.length == 64) = false := beq_eq_false_iff_ne.2 (by omega)
    simp only [decodeBallot, hne, ite_false, hne64, Bool.and_false, Bool.false_and, Bool.false_eq_true]
  · have hto := toUInt8_toNat_lt (show 21 + idx < 256 by omega)
    have hne := toUInt8_ne_253 (show 21 + idx < 253 by omega)
    have hnl : ¬ 211 ≤ (21 + idx).toUInt8.toNat := by omega
    simp only [decodeBallot, hne, ite_false, hnl, decide_false, Bool.false_and, Bool.false_eq_true]
  · simp [decodeBallot]
  · simp [decodeBallot]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeAck_encodeHint (n : ℕ) (isFinal : Bool) (off : ℕ) (vals : List ConsensusVal) :
    decodeAck n (encodeHint isFinal off vals) = none := by
  obtain ⟨b, a, as, heq, _, _, _, hne253, _, _, _, _⟩ :=
    (encodeHint_cases isFinal off vals).cons_cons
  rw [heq]
  simp only [decodeAck, hne253, ite_false, List.isEmpty_cons, Bool.false_and, Bool.false_eq_true]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeAck_encodeHintRow {src : ℕ} (n : ℕ) (S : List ℕ) (c : ℕ) (isFinal : Bool) (body : RowBody) :
    decodeAck n (encodeHintRow src S c isFinal body) = none := by
  rcases encodeHintRow_cases src S c isFinal body with
    ⟨idx, -, hlt, -, -, h⟩ | ⟨idx, ps, -, hlt, -, -, -, -, h⟩ | ⟨idx, -, hlt, -, -, h⟩ |
    ⟨idx, v, -, hlt, -, -, -, h⟩ | ⟨idx, late, payload, -, hlt, -, -, -, -, h⟩ |
    ⟨idx, rem, v, payload, -, hlt, -, -, -, hrem, hplen, h⟩ |
    ⟨k, rem, v, payload, -, -, -, hcode, -, -, -, hplen, -, h⟩ |
    ⟨k, rem, late, payload, -, -, -, hcode, -, -, -, hplen, h⟩ |
    ⟨idx, ps, -, hlt, -, -, -, h⟩ | ⟨late, -, h⟩ | ⟨ps, -, h⟩ <;> rw [h]
  · have hto := toUInt8_toNat_lt (show 83 + idx < 256 by omega)
    have hne := toUInt8_ne_253 (show 83 + idx < 253 by omega)
    have hnl : ¬ 232 ≤ (83 + idx).toUInt8.toNat := by omega
    simp only [decodeAck, hne, ite_false, hnl, List.isEmpty_nil, decide_false, Bool.true_and,
      Bool.false_and, Bool.false_eq_true]
  · have hto := toUInt8_toNat_lt (show 104 + idx < 256 by omega)
    have hne := toUInt8_ne_253 (show 104 + idx < 253 by omega)
    have hnl : ¬ 232 ≤ (104 + idx).toUInt8.toNat := by omega
    cases ps.flatMap id <;>
      simp only [decodeAck, hne, ite_false, hnl, List.isEmpty_nil, List.isEmpty_cons, decide_false,
        Bool.true_and, Bool.false_and, Bool.and_false, Bool.false_eq_true]
  · simp [decodeAck, toUInt8_ne_253 (show idx < 253 by omega)]
  · simp [decodeAck, toUInt8_ne_253 (show idx < 253 by omega)]
  · simp [decodeAck, toUInt8_ne_253 (show idx < 253 by omega)]
  · have hne := toUInt8_ne_253 (show 42 + idx * 3 + rem < 253 by omega)
    have hne_nil : payload.isEmpty = false := List.isEmpty_eq_false_iff.2 (by intro he; rw [he] at hplen; simp at hplen)
    simp only [decodeAck, hne, ite_false, hne_nil, Bool.false_and, Bool.false_eq_true]
  · have hlt232 : (packHintRow1Tag (k * hintRow1Mod src + rem)).toNat < 232 := by
      rcases (packHintRow1Tag_spec hcode).2 with hb | hb <;> omega
    have hne : packHintRow1Tag (k * hintRow1Mod src + rem) ≠ 253 := fun he => by
      rw [he] at hlt232; simp at hlt232
    have hne_nil : payload.isEmpty = false := List.isEmpty_eq_false_iff.2 (by intro he; rw [he] at hplen; simp at hplen)
    simp only [decodeAck, hne, ite_false, hne_nil, Bool.false_and, Bool.false_eq_true]
  · have hlt232 : (packHintRow2Tag (k * hintRow2Mod src + rem)).toNat < 232 := by
      rcases (packHintRow2Tag_spec hcode).2 with hb | hb <;> omega
    have hne : packHintRow2Tag (k * hintRow2Mod src + rem) ≠ 253 := fun he => by
      rw [he] at hlt232; simp at hlt232
    have hne_nil : payload.isEmpty = false := List.isEmpty_eq_false_iff.2 (by intro he; rw [he] at hplen; simp at hplen)
    simp only [decodeAck, hne, ite_false, hne_nil, Bool.false_and, Bool.false_eq_true]
  · have hne := toUInt8_ne_253 (show 21 + idx < 253 by omega)
    simp only [decodeAck, hne, ite_false, List.isEmpty_cons, Bool.false_and, Bool.false_eq_true]
  · simp [decodeAck]
  · simp [decodeAck]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
/-- A row that refers to early candidate values leaves a vote of its sender recorded. -/
theorem Fast.recvHints_vote {n src : ℕ} {p : ByteString} {F : Fast}
    {h : List ℕ × Option ℕ × RowBody} (hd : decodeHint p = none)
    (hr : decodeHintRow n src p = some h) : ∃ w, (src, w) ∈ (F.recvHints n src p).voteMsgs := by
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
    (∃ b, b.toNat < 80 ∧ p = [b]) ∨ (∃ q, p = 253 :: 19 :: q) := by
  unfold decodeHintVote at hd
  split at hd
  · split_ifs at hd with h
    exact .inl ⟨_, h, rfl⟩
  · exact .inr ⟨_, rfl⟩
  · cases hd

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeHintVote_encodeHintVote (k : ℕ) :
    decodeHintVote (encodeHintVote k) = some (transmittedKey k) := by
  rcases encodeHintVote_cases k with ⟨hlt, h⟩ | ⟨hge, h⟩ <;> rw [h]
  · have hto := toUInt8_toNat_lt (show k < 256 by omega)
    simp [decodeHintVote, transmittedKey, hto, hlt]
  · simp [decodeHintVote, transmittedKey, Nat.not_lt.mpr hge]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeHintVote_encodeHint (isFinal : Bool) (off : ℕ) (vals : List ConsensusVal) :
    decodeHintVote (encodeHint isFinal off vals) = none := by
  obtain ⟨b, a, as, heq, _, _, _, hne253, _, _, _, _⟩ :=
    (encodeHint_cases isFinal off vals).cons_cons
  rw [heq]
  unfold decodeHintVote; split <;> simp_all

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeHintVote_encodeHintRow {src : ℕ} (S : List ℕ) (c : ℕ) (isFinal : Bool) (body : RowBody) :
    decodeHintVote (encodeHintRow src S c isFinal body) = none := by
  rcases encodeHintRow_cases src S c isFinal body with
    ⟨idx, -, hlt, -, -, h⟩ | ⟨idx, ps, -, hlt, -, -, -, -, h⟩ | ⟨idx, -, hlt, -, -, h⟩ |
    ⟨idx, v, -, hlt, -, -, -, h⟩ | ⟨idx, late, payload, -, hlt, -, -, -, -, h⟩ |
    ⟨idx, rem, v, payload, -, hlt, -, -, -, hrem, hplen, h⟩ |
    ⟨k, rem, v, payload, -, -, -, hcode, -, -, -, hplen, -, h⟩ |
    ⟨k, rem, late, payload, -, -, -, hcode, -, -, -, hplen, h⟩ |
    ⟨idx, ps, -, hlt, -, -, -, h⟩ | ⟨late, -, h⟩ | ⟨ps, -, h⟩ <;> rw [h]
  · simp [decodeHintVote]; omega
  · have hne := toUInt8_ne_253 (show 104 + idx < 253 by omega)
    cases ps.flatMap id with
    | nil => simp [decodeHintVote]; omega
    | cons _ _ => unfold decodeHintVote; split <;> simp_all
  · have hne := toUInt8_ne_253 (show idx < 253 by omega)
    unfold decodeHintVote; split <;> simp_all
  · have hne := toUInt8_ne_253 (show idx < 253 by omega)
    unfold decodeHintVote; split <;> simp_all
  · have hne := toUInt8_ne_253 (show idx < 253 by omega)
    unfold decodeHintVote; split <;> simp_all
  · have hne := toUInt8_ne_253 (show 42 + idx * 3 + rem < 253 by omega)
    cases payload with
    | nil => simp at hplen
    | cons _ _ => unfold decodeHintVote; split <;> simp_all
  · have hlt232 : (packHintRow1Tag (k * hintRow1Mod src + rem)).toNat < 232 := by
      rcases (packHintRow1Tag_spec hcode).2 with hb | hb <;> omega
    have hne : packHintRow1Tag (k * hintRow1Mod src + rem) ≠ 253 := fun he => by
      rw [he] at hlt232; simp at hlt232
    cases payload with
    | nil => simp at hplen
    | cons _ _ => unfold decodeHintVote; split <;> simp_all
  · have hlt232 : (packHintRow2Tag (k * hintRow2Mod src + rem)).toNat < 232 := by
      rcases (packHintRow2Tag_spec hcode).2 with hb | hb <;> omega
    have hne : packHintRow2Tag (k * hintRow2Mod src + rem) ≠ 253 := fun he => by
      rw [he] at hlt232; simp at hlt232
    cases payload with
    | nil => simp at hplen
    | cons _ _ => unfold decodeHintVote; split <;> simp_all
  · have hne := toUInt8_ne_253 (show 21 + idx < 253 by omega)
    unfold decodeHintVote; split <;> simp_all
  · simp [decodeHintVote]
  · simp [decodeHintVote]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeHint_encodeHintVote (k : ℕ) : decodeHint (encodeHintVote k) = none := by
  rcases encodeHintVote_cases k with ⟨hlt, h⟩ | ⟨-, h⟩ <;> rw [h]
  · exact decodeHint_of_lt (.inl (by rw [toUInt8_toNat_lt (by omega)]; omega))
  · simp [decodeHint]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeHintRow_encodeHintVote (n src k : ℕ) : decodeHintRow n src (encodeHintVote k) = none := by
  rcases encodeHintVote_cases k with ⟨hlt, h⟩ | ⟨-, h⟩ <;> rw [h]
  · have hto := toUInt8_toNat_lt (show k < 256 by omega)
    have h1 : ¬ 83 ≤ k.toUInt8.toNat := by omega
    have h2 : ¬ 104 ≤ k.toUInt8.toNat := by omega
    simp only [decodeHintRow, h1, h2, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]
  · cases hintKeyBytes k <;> simp [decodeHintRow, unpackHintRow1Tag, unpackHintRow2Tag]

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeActivated_encodeHintVote (k : ℕ) : decodeActivated (encodeHintVote k) = none := by
  rcases encodeHintVote_cases k with ⟨hlt, h⟩ | ⟨-, h⟩ <;> rw [h]
  · simp [decodeActivated, toUInt8_ne_253 (show k < 253 by omega)]
  · rfl

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeVoteSome_encodeHintVote (k : ℕ) : decodeVoteSome (encodeHintVote k) = none := by
  rcases encodeHintVote_cases k with ⟨hlt, h⟩ | ⟨-, h⟩ <;> rw [h]
  · simp [decodeVoteSome, toUInt8_ne_253 (show k < 253 by omega)]
  · simp [decodeVoteSome]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeRow_encodeHintVote (n k : ℕ) : decodeRow n (encodeHintVote k) = none := by
  rcases encodeHintVote_cases k with ⟨hlt, h⟩ | ⟨-, h⟩ <;> rw [h]
  · have hto := toUInt8_toNat_lt (show k < 256 by omega)
    have hne := toUInt8_ne_253 (show k < 253 by omega)
    have hnl : ¬ 127 ≤ k.toUInt8.toNat := by omega
    simp only [decodeRow, hne, ite_false, hnl, decide_false, Bool.false_and, Bool.false_eq_true]
  · simp [decodeRow]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeOwnRow_encodeHintVote (n k : ℕ) : decodeOwnRow n (encodeHintVote k) = none := rfl

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeBallot_encodeHintVote (n k : ℕ) : decodeBallot n (encodeHintVote k) = none := by
  rcases encodeHintVote_cases k with ⟨hlt, h⟩ | ⟨-, h⟩ <;> rw [h]
  · have hto := toUInt8_toNat_lt (show k < 256 by omega)
    have hne := toUInt8_ne_253 (show k < 253 by omega)
    have hnl : ¬ 211 ≤ k.toUInt8.toNat := by omega
    simp only [decodeBallot, hne, ite_false, hnl, decide_false, Bool.false_and, Bool.false_eq_true]
  · simp [decodeBallot]

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeAck_encodeHintVote (n k : ℕ) : decodeAck n (encodeHintVote k) = none := by
  rcases encodeHintVote_cases k with ⟨hlt, h⟩ | ⟨-, h⟩ <;> rw [h]
  · have hto := toUInt8_toNat_lt (show k < 256 by omega)
    have hne := toUInt8_ne_253 (show k < 253 by omega)
    have hnl : ¬ 232 ≤ k.toUInt8.toNat := by omega
    simp only [decodeAck, hne, ite_false, hnl, List.isEmpty_nil, decide_false, Bool.true_and,
      Bool.false_and, Bool.false_eq_true]
  · simp [decodeAck]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem encodeHintRow_ne_253 {src : ℕ} {S : List ℕ} {c : ℕ} {isFinal : Bool} {body : RowBody} {sub : UInt8}
    {q : ByteString} (h18 : sub ≠ 18 := by decide) (h21 : sub ≠ 21 := by decide) :
    encodeHintRow src S c isFinal body ≠ 253 :: sub :: q := by
  rcases encodeHintRow_cases src S c isFinal body with
    ⟨idx, -, hlt, -, -, h⟩ | ⟨idx, ps, -, hlt, -, -, -, -, h⟩ | ⟨idx, -, hlt, -, -, h⟩ |
    ⟨idx, v, -, hlt, -, -, -, h⟩ | ⟨idx, late, payload, -, hlt, -, -, -, -, h⟩ |
    ⟨idx, rem, v, payload, -, hlt, -, -, -, hrem, -, h⟩ |
    ⟨k, rem, v, payload, -, -, -, hcode, -, -, -, -, -, h⟩ |
    ⟨k, rem, late, payload, -, -, -, hcode, -, -, -, -, h⟩ |
    ⟨idx, ps, -, hlt, -, -, -, h⟩ | ⟨late, -, h⟩ | ⟨ps, -, h⟩ <;> rw [h]
  · intro heq; exact toUInt8_ne_253 (show 83 + idx < 253 by omega) (List.cons.inj heq).1
  · intro heq; exact toUInt8_ne_253 (show 104 + idx < 253 by omega) (List.cons.inj heq).1
  · intro heq; exact toUInt8_ne_253 (show idx < 253 by omega) (List.cons.inj heq).1
  · intro heq; exact toUInt8_ne_253 (show idx < 253 by omega) (List.cons.inj heq).1
  · intro heq; exact toUInt8_ne_253 (show idx < 253 by omega) (List.cons.inj heq).1
  · intro heq; exact toUInt8_ne_253 (show 42 + idx * 3 + rem < 253 by omega) (List.cons.inj heq).1
  · intro heq
    have hlt232 : (packHintRow1Tag (k * hintRow1Mod src + rem)).toNat < 232 := by
      rcases (packHintRow1Tag_spec hcode).2 with hb | hb <;> omega
    rw [(List.cons.inj heq).1] at hlt232; simp at hlt232
  · intro heq
    have hlt232 : (packHintRow2Tag (k * hintRow2Mod src + rem)).toNat < 232 := by
      rcases (packHintRow2Tag_spec hcode).2 with hb | hb <;> omega
    rw [(List.cons.inj heq).1] at hlt232; simp at hlt232
  · intro heq; exact toUInt8_ne_253 (show 21 + idx < 253 by omega) (List.cons.inj heq).1
  · intro heq; exact h18 (List.cons.inj (List.cons.inj heq).2).1.symm
  · intro heq; exact h21 (List.cons.inj (List.cons.inj heq).2).1.symm

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem encodeHintVote_ne_253 {k : ℕ} {sub : UInt8} {q : ByteString} (h19 : sub ≠ 19 := by decide) :
    encodeHintVote k ≠ 253 :: sub :: q := by
  rcases encodeHintVote_cases k with ⟨hlt, h⟩ | ⟨-, h⟩ <;> rw [h]
  · intro heq; exact toUInt8_ne_253 (show k < 253 by omega) (List.cons.inj heq).1
  · intro heq; exact h19 (List.cons.inj (List.cons.inj heq).2).1.symm

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem encodeHintRow_ne_voteOwn {src : ℕ} (S : List ℕ) (c : ℕ) (isFinal : Bool) (body : RowBody) :
    encodeHintRow src S c isFinal body ≠ encodeVoteOwn := by
  rcases encodeHintRow_cases src S c isFinal body with
    ⟨idx, -, hlt, -, -, h⟩ | ⟨idx, ps, -, hlt, -, -, -, -, h⟩ | ⟨idx, -, -, -, -, h⟩ |
    ⟨idx, v, -, -, -, -, -, h⟩ | ⟨idx, late, payload, -, -, -, -, -, -, h⟩ |
    ⟨idx, rem, v, payload, -, -, -, -, -, -, hplen, h⟩ |
    ⟨k, rem, v, payload, -, -, -, -, -, -, -, hplen, -, h⟩ |
    ⟨k, rem, late, payload, -, -, -, -, -, -, -, hplen, h⟩ |
    ⟨idx, ps, -, -, -, -, -, h⟩ | ⟨late, -, h⟩ | ⟨ps, -, h⟩ <;> rw [h]
  · intro heq
    have := congrArg UInt8.toNat (List.cons.inj heq).1
    rw [toUInt8_toNat_lt (by omega)] at this; simp [encodeVoteOwn] at this; omega
  · intro heq
    have := congrArg UInt8.toNat (List.cons.inj heq).1
    rw [toUInt8_toNat_lt (by omega)] at this; simp [encodeVoteOwn] at this; omega
  · simp [encodeVoteOwn]
  · simp [encodeVoteOwn]
  · simp [encodeVoteOwn]
  · intro heq; have hlen := congrArg List.length heq; simp only [encodeVoteOwn, List.length_cons, List.length_nil] at hlen; omega
  · intro heq; have hlen := congrArg List.length heq; simp only [encodeVoteOwn, List.length_cons, List.length_nil] at hlen; omega
  · intro heq; have hlen := congrArg List.length heq; simp only [encodeVoteOwn, List.length_cons, List.length_nil] at hlen; omega
  · simp [encodeVoteOwn]
  · simp [encodeVoteOwn]
  · simp [encodeVoteOwn]

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem encodeHintVote_ne_voteOwn (k : ℕ) : encodeHintVote k ≠ encodeVoteOwn := by
  rcases encodeHintVote_cases k with ⟨hlt, h⟩ | ⟨-, h⟩ <;> rw [h]
  · intro heq
    have := congrArg UInt8.toNat (List.cons.inj heq).1
    rw [toUInt8_toNat_lt (by omega)] at this; simp [encodeVoteOwn] at this; omega
  · simp [encodeVoteOwn]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem encodeHintRow_ne_rowAck {src : ℕ} (S : List ℕ) (c : ℕ) (isFinal : Bool) (body : RowBody) :
    encodeHintRow src S c isFinal body ≠ encodeRowAck := by
  rcases encodeHintRow_cases src S c isFinal body with
    ⟨idx, -, -, -, -, h⟩ | ⟨idx, ps, -, -, -, -, -, -, h⟩ | ⟨idx, -, -, -, -, h⟩ |
    ⟨idx, v, -, -, -, -, -, h⟩ | ⟨idx, late, payload, -, -, -, -, -, -, h⟩ |
    ⟨idx, rem, v, payload, -, -, -, -, -, -, -, h⟩ |
    ⟨k, rem, v, payload, -, -, -, -, -, -, -, -, -, h⟩ |
    ⟨k, rem, late, payload, -, -, -, -, -, -, -, -, h⟩ |
    ⟨idx, ps, -, -, -, -, -, h⟩ | ⟨late, -, h⟩ | ⟨ps, -, h⟩ <;>
    rw [h] <;> simp [encodeRowAck]

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem encodeHintVote_ne_rowAck (k : ℕ) : encodeHintVote k ≠ encodeRowAck := by
  rcases encodeHintVote_cases k with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> simp [encodeRowAck]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem encodeHintRow_ne_80 {src : ℕ} (S : List ℕ) (c : ℕ) (isFinal : Bool) (body : RowBody) :
    encodeHintRow src S c isFinal body ≠ [80] := by
  rcases encodeHintRow_cases src S c isFinal body with
    ⟨idx, -, hlt, -, -, h⟩ | ⟨idx, ps, -, hlt, -, -, -, -, h⟩ | ⟨idx, -, -, -, -, h⟩ |
    ⟨idx, v, -, -, -, -, -, h⟩ | ⟨idx, late, payload, -, -, -, -, -, -, h⟩ |
    ⟨idx, rem, v, payload, -, -, -, -, -, -, hplen, h⟩ |
    ⟨k, rem, v, payload, -, -, -, -, -, -, -, hplen, -, h⟩ |
    ⟨k, rem, late, payload, -, -, -, -, -, -, -, hplen, h⟩ |
    ⟨idx, ps, -, -, -, -, -, h⟩ | ⟨late, -, h⟩ | ⟨ps, -, h⟩ <;> rw [h]
  · intro heq
    have := congrArg UInt8.toNat (List.cons.inj heq).1
    rw [toUInt8_toNat_lt (by omega)] at this; simp at this; omega
  · intro heq
    have := congrArg UInt8.toNat (List.cons.inj heq).1
    rw [toUInt8_toNat_lt (by omega)] at this; simp at this; omega
  · simp
  · simp
  · simp
  · intro heq; have hlen := congrArg List.length heq; simp only [List.length_cons, List.length_nil] at hlen; omega
  · intro heq; have hlen := congrArg List.length heq; simp only [List.length_cons, List.length_nil] at hlen; omega
  · intro heq; have hlen := congrArg List.length heq; simp only [List.length_cons, List.length_nil] at hlen; omega
  · simp
  · simp
  · simp

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem encodeHintVote_ne_80 (k : ℕ) : encodeHintVote k ≠ [80] := by
  rcases encodeHintVote_cases k with ⟨hlt, h⟩ | ⟨-, h⟩ <;> rw [h]
  · intro heq
    have := congrArg UInt8.toNat (List.cons.inj heq).1
    rw [toUInt8_toNat_lt (by omega)] at this; simp at this; omega
  · simp

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodePreNomVal_encodeHint (isFinal : Bool) (off : ℕ) (vals : List ConsensusVal) :
    decodePreNomVal (encodeHint isFinal off vals) = none := by
  obtain ⟨b, a, as, heq, _, _, _, hne253, _, hne251, _, _⟩ :=
    (encodeHint_cases isFinal off vals).cons_cons
  rw [heq]
  unfold decodePreNomVal; split <;> simp_all

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodePreNomHint_encodeHint [ConsensusValSerial] (isFinal : Bool) (off : ℕ) (vals : List ConsensusVal) :
    decodePreNomHint (encodeHint isFinal off vals) = none := by
  obtain ⟨b, a, as, heq, _, _, _, _, hne252, _, _, _⟩ :=
    (encodeHint_cases isFinal off vals).cons_cons
  rw [heq]
  unfold decodePreNomHint; split <;> simp_all

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem encodeHint_ne_253 {isFinal : Bool} {off : ℕ} {vals : List ConsensusVal} {sub : UInt8}
    {q : ByteString} : encodeHint isFinal off vals ≠ 253 :: sub :: q := by
  obtain ⟨b, a, as, heq, _, _, _, hne253, _, _, _, _⟩ :=
    (encodeHint_cases isFinal off vals).cons_cons
  rw [heq]
  intro h
  exact hne253 (List.cons.inj h).1

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem encodeHint_ne_nil (isFinal : Bool) (off : ℕ) (vals : List ConsensusVal) :
    encodeHint isFinal off vals ≠ [] := by
  obtain ⟨b, a, as, heq, _, _, _, _, _, _, _, _⟩ :=
    (encodeHint_cases isFinal off vals).cons_cons
  rw [heq]; simp

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem encodeHint_ne_80 (isFinal : Bool) (off : ℕ) (vals : List ConsensusVal) :
    encodeHint isFinal off vals ≠ [80] := by
  obtain ⟨b, a, as, heq, _, _, _, _, _, _, _, _⟩ :=
    (encodeHint_cases isFinal off vals).cons_cons
  rw [heq]; simp

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem encodeHint_ne_voteOwn (isFinal : Bool) (off : ℕ) (vals : List ConsensusVal) :
    encodeHint isFinal off vals ≠ encodeVoteOwn := by
  obtain ⟨b, a, as, heq, _, _, _, _, _, _, _, _⟩ :=
    (encodeHint_cases isFinal off vals).cons_cons
  rw [heq]; simp [encodeVoteOwn]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeInputMsg_encodeHint (isFinal : Bool) (off : ℕ) (vals : List ConsensusVal) :
    decodeInputMsg (encodeHint isFinal off vals) = none := by
  obtain ⟨b, a, as, heq, _, _, _, hne253, _, _, hne248, hne247⟩ :=
    (encodeHint_cases isFinal off vals).cons_cons
  rw [heq]
  unfold decodeInputMsg; split <;> simp_all

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeInputMsg_of_lt {b : UInt8} {r : ByteString} (h : b.toNat < 247) :
    decodeInputMsg (b :: r) = none := by
  have h1 : b ≠ 253 := fun heq => by rw [heq] at h; simp at h
  have h2 : b ≠ 248 := fun heq => by rw [heq] at h; simp at h
  have h3 : b ≠ 247 := fun heq => by rw [heq] at h; simp at h
  unfold decodeInputMsg; split <;> simp_all

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeInputMsg_encodeHintRow {src : ℕ} (S : List ℕ) (c : ℕ) (isFinal : Bool) (body : RowBody) :
    decodeInputMsg (encodeHintRow src S c isFinal body) = none := by
  rcases encodeHintRow_cases src S c isFinal body with
    ⟨idx, -, hlt, -, -, h⟩ | ⟨idx, ps, -, hlt, -, -, -, -, h⟩ | ⟨idx, -, hlt, -, -, h⟩ |
    ⟨idx, v, -, hlt, -, -, -, h⟩ | ⟨idx, late, payload, -, hlt, -, -, -, -, h⟩ |
    ⟨idx, rem, v, payload, -, hlt, -, -, -, hrem, -, h⟩ |
    ⟨k, rem, v, payload, -, -, -, hcode, -, -, -, -, -, h⟩ |
    ⟨k, rem, late, payload, -, -, -, hcode, -, -, -, -, h⟩ |
    ⟨idx, ps, -, hlt, -, -, -, h⟩ | ⟨late, -, h⟩ | ⟨ps, -, h⟩ <;> rw [h]
  · exact decodeInputMsg_of_lt (by rw [toUInt8_toNat_lt (by omega)]; omega)
  · exact decodeInputMsg_of_lt (by rw [toUInt8_toNat_lt (by omega)]; omega)
  · exact decodeInputMsg_of_lt (by rw [toUInt8_toNat_lt (by omega)]; omega)
  · exact decodeInputMsg_of_lt (by rw [toUInt8_toNat_lt (by omega)]; omega)
  · exact decodeInputMsg_of_lt (by rw [toUInt8_toNat_lt (by omega)]; omega)
  · exact decodeInputMsg_of_lt (by rw [toUInt8_toNat_lt (by omega)]; omega)
  · exact decodeInputMsg_of_lt (by rcases (packHintRow1Tag_spec hcode).2 with hb | hb <;> omega)
  · exact decodeInputMsg_of_lt (by rcases (packHintRow2Tag_spec hcode).2 with hb | hb <;> omega)
  · exact decodeInputMsg_of_lt (by rw [toUInt8_toNat_lt (by omega)]; omega)
  · rfl
  · rfl

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodePreNomVal_of_lt {b : UInt8} {r : ByteString} (h : b.toNat < 251) :
    decodePreNomVal (b :: r) = none := by
  have h1 : b ≠ 253 := fun heq => by rw [heq] at h; simp at h
  have h2 : b ≠ 251 := fun heq => by rw [heq] at h; simp at h
  cases r with
  | nil => simp [decodePreNomVal]
  | cons c cs =>
    cases cs with
    | nil => unfold decodePreNomVal; simp [h1, h2]
    | cons d ds => unfold decodePreNomVal; simp [h2]

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
theorem decodePreNomHint_of_lt {b : UInt8} {r : ByteString} (h : b.toNat < 127) :
    decodePreNomHint (b :: r) = none := by
  have h1 : b ≠ 252 := fun heq => by rw [heq] at h; simp at h
  have h2 : ¬ 127 ≤ b.toNat := by omega
  cases r with
  | nil => simp [decodePreNomHint, h2]
  | cons c cs => unfold decodePreNomHint; simp [h1]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodePreNomVal_encodeHintRow {src : ℕ} (S : List ℕ) (c : ℕ) (isFinal : Bool) (body : RowBody) :
    decodePreNomVal (encodeHintRow src S c isFinal body) = none := by
  rcases encodeHintRow_cases src S c isFinal body with
    ⟨idx, -, hlt, -, -, h⟩ | ⟨idx, ps, -, hlt, -, -, -, -, h⟩ | ⟨idx, -, hlt, -, -, h⟩ |
    ⟨idx, v, -, hlt, -, -, -, h⟩ | ⟨idx, late, payload, -, hlt, -, -, -, -, h⟩ |
    ⟨idx, rem, v, payload, -, hlt, -, -, -, hrem, -, h⟩ |
    ⟨k, rem, v, payload, -, -, -, hcode, -, -, -, -, -, h⟩ |
    ⟨k, rem, late, payload, -, -, -, hcode, -, -, -, -, h⟩ |
    ⟨idx, ps, -, hlt, -, -, -, h⟩ | ⟨late, -, h⟩ | ⟨ps, -, h⟩ <;> rw [h]
  · exact decodePreNomVal_of_lt (by rw [toUInt8_toNat_lt (by omega)]; omega)
  · exact decodePreNomVal_of_lt (by rw [toUInt8_toNat_lt (by omega)]; omega)
  · exact decodePreNomVal_of_lt (by rw [toUInt8_toNat_lt (by omega)]; omega)
  · exact decodePreNomVal_of_lt (by rw [toUInt8_toNat_lt (by omega)]; omega)
  · exact decodePreNomVal_of_lt (by rw [toUInt8_toNat_lt (by omega)]; omega)
  · exact decodePreNomVal_of_lt (by rw [toUInt8_toNat_lt (by omega)]; omega)
  · exact decodePreNomVal_of_lt (by rcases (packHintRow1Tag_spec hcode).2 with hb | hb <;> omega)
  · exact decodePreNomVal_of_lt (by rcases (packHintRow2Tag_spec hcode).2 with hb | hb <;> omega)
  · exact decodePreNomVal_of_lt (by rw [toUInt8_toNat_lt (by omega)]; omega)
  · simp [decodePreNomVal]
  · simp [decodePreNomVal]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodePreNomHint_encodeHintRow {src : ℕ} (S : List ℕ) (c : ℕ) (isFinal : Bool) (body : RowBody) :
    decodePreNomHint (encodeHintRow src S c isFinal body) = none := by
  rcases encodeHintRow_cases src S c isFinal body with
    ⟨idx, -, hlt, -, -, h⟩ | ⟨idx, ps, -, hlt, -, -, -, -, h⟩ | ⟨idx, -, hlt, -, -, h⟩ |
    ⟨idx, v, -, hlt, -, -, -, h⟩ | ⟨idx, late, payload, -, hlt, -, -, -, -, h⟩ |
    ⟨idx, rem, v, payload, -, hlt, -, -, -, hrem, -, h⟩ |
    ⟨k, rem, v, payload, -, -, -, hcode, -, -, -, hplen, -, h⟩ |
    ⟨k, rem, late, payload, -, -, -, hcode, -, -, -, hplen, h⟩ |
    ⟨idx, ps, -, hlt, -, -, -, h⟩ | ⟨late, -, h⟩ | ⟨ps, -, h⟩ <;> rw [h]
  · exact decodePreNomHint_of_lt (by rw [toUInt8_toNat_lt (by omega)]; omega)
  · exact decodePreNomHint_of_lt (by rw [toUInt8_toNat_lt (by omega)]; omega)
  · exact decodePreNomHint_of_lt (by rw [toUInt8_toNat_lt (by omega)]; omega)
  · exact decodePreNomHint_of_lt (by rw [toUInt8_toNat_lt (by omega)]; omega)
  · exact decodePreNomHint_of_lt (by rw [toUInt8_toNat_lt (by omega)]; omega)
  · exact decodePreNomHint_of_lt (by rw [toUInt8_toNat_lt (by omega)]; omega)
  · have hlt232 : (packHintRow1Tag (k * hintRow1Mod src + rem)).toNat < 232 := by
      rcases (packHintRow1Tag_spec hcode).2 with hb | hb <;> omega
    have hne : packHintRow1Tag (k * hintRow1Mod src + rem) ≠ 252 := fun he => by
      rw [he] at hlt232; simp at hlt232
    cases payload with
    | nil => simp at hplen
    | cons _ _ => unfold decodePreNomHint; simp [hne]
  · have hlt232 : (packHintRow2Tag (k * hintRow2Mod src + rem)).toNat < 232 := by
      rcases (packHintRow2Tag_spec hcode).2 with hb | hb <;> omega
    have hne : packHintRow2Tag (k * hintRow2Mod src + rem) ≠ 252 := fun he => by
      rw [he] at hlt232; simp at hlt232
    cases payload with
    | nil => simp at hplen
    | cons _ _ => unfold decodePreNomHint; simp [hne]
  · exact decodePreNomHint_of_lt (by rw [toUInt8_toNat_lt (by omega)]; omega)
  · simp [decodePreNomHint]
  · simp [decodePreNomHint]

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodePreNomVal_encodeHintVote [ConsensusValSerial] (k : ℕ) :
    decodePreNomVal (encodeHintVote k) = none := by
  rcases encodeHintVote_cases k with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> simp [decodePreNomVal]

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodePreNomHint_encodeHintVote (k : ℕ) :
    decodePreNomHint (encodeHintVote k) = none := by
  rcases encodeHintVote_cases k with ⟨hlt, h⟩ | ⟨-, h⟩ <;> rw [h]
  · exact decodePreNomHint_of_lt (by rw [toUInt8_toNat_lt (by omega)]; omega)
  · simp [decodePreNomHint]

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
/-- Later hints cannot change a value already recovered from an earlier prefix. -/
theorem hintVoteAt_append {L : List ConsensusVal} {k : ℕ} {v : ConsensusVal}
    (h : hintVoteAt L k = some v) (tail : List ConsensusVal) :
    hintVoteAt (L ++ tail) k = some v := by
  unfold hintVoteAt at h ⊢
  dsimp only at h ⊢
  by_cases h0 : k < 80
  · simp only [if_pos h0] at h ⊢
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 h
    rw [List.getElem?_append_left hlt]
    exact h
  · simp only [if_neg h0] at h ⊢
    by_cases h1 : (decide (80 ≤ k % 256) && decide (k % 256 < 120)) = true
    · simp only [h1, ite_true] at h ⊢
      cases he : L[k % 256 - 80]? with
      | none => rw [he] at h; cases h
      | some w =>
        obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 he
        rw [List.getElem?_append_left hlt]
        exact h
    · simp only [h1, Bool.false_eq_true, ite_false] at h ⊢
      by_cases h2 : (decide (125 ≤ k % 256) && decide (k % 256 < 160)) = true
      · simp only [h2, ite_true] at h ⊢
        cases he : L[k % 256 - 125]? with
        | none => rw [he] at h; cases h
        | some w =>
          obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 he
          rw [List.getElem?_append_left hlt]
          exact h
      · simp only [h2, Bool.false_eq_true, ite_false] at h ⊢
        by_cases h3 : (decide (160 ≤ k % 256) && decide (k % 256 < 200)) = true
        · simp only [h3, ite_true] at h ⊢
          cases he : L[k % 256 - 160 + 2]? with
          | none => rw [he] at h; cases h
          | some w =>
            obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 he
            have hb : k % 256 - 160 + 1 < L.length := by omega
            have ha : k % 256 - 160 < L.length := by omega
            rw [List.getElem?_append_left hlt, List.getElem?_append_left hb,
              List.getElem?_append_left ha]
            exact h
        · simp only [h3, Bool.false_eq_true, ite_false] at h ⊢
          by_cases h4 : (decide (200 ≤ k % 256) && decide (k % 256 < 235)) = true
          · simp only [h4, ite_true] at h ⊢
            cases he : L[k % 256 - 200]? with
            | none => rw [he] at h; cases h
            | some w =>
              obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 he
              rw [List.getElem?_append_left hlt]
              exact h
          · simp only [h4, Bool.false_eq_true, ite_false] at h
            cases h

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem checkedHintKey_spec {v : ConsensusVal} {L : List ConsensusVal} {k : ℕ}
    (h : checkedHintKey v L = some k) : hintVoteAt L (transmittedKey k) = some v := by
  unfold checkedHintKey at h
  cases hi : proposedHintKey v L with
  | none => rw [hi] at h; cases h
  | some a =>
    rw [hi] at h
    cases hw : hintVoteAt L (transmittedKey a) with
    | none => simp [hw] at h
    | some w =>
      simp only [hw, bytesEqual_eq, decide_eq_true_eq, encode_inj_iff] at h
      split at h
      · next he => cases h; rw [hw, he]
      · cases h

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem Fast.revealVote_spec (v : ConsensusVal) (F : Fast) :
    F.revealVote v = encodeVote (some v) ∨
      ∃ k, F.rowResent = false ∧ hintVoteAt F.hintOut (transmittedKey k) = some v ∧
        F.revealVote v = encodeHintVote k := by
  unfold Fast.revealVote
  cases hr : F.rowResent with
  | true => exact .inl rfl
  | false =>
    rw [if_neg (by decide : false ≠ true)]
    cases hk : checkedHintKey v F.hintOut with
    | none => exact .inl rfl
    | some k => exact .inr ⟨k, rfl, checkedHintKey_spec hk, rfl⟩

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
/-- The vote carries an exact value or a checked reference to that value. -/
theorem Fast.voteMsg_spec (v : ConsensusVal) (F : Fast) :
    F.voteMsg v = encodeVote (some v) ∨
      ∃ k, F.rowResent = false ∧ F.voteTicks = 0 ∧ hintVoteAt F.hintOut (transmittedKey k) = some v ∧
        F.voteMsg v = encodeHintVote k := by
  unfold Fast.voteMsg
  split
  · next ht =>
    rcases F.revealVote_spec v with hv | ⟨k, hr, hk, hv⟩
    · exact .inl hv
    · exact .inr ⟨k, hr, ht, hk, hv⟩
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

variable [ConsensusValSerial] in
/-- Spec of `Fast.preNomStep`: either no change and no message, or an `isZeroPreNom` participant
sets `preNomOut` from `none` to `some u` and emits `encodePreNomVal u` or `encodePreNomHint k`
with `hintOut[k]? = some u`. -/
theorem Fast.preNomStep_spec (nid : ℕ) (votes : List ConsensusVal) (F : Fast) :
    ((F.preNomStep nid votes).1 = F.preNomOut ∧ (F.preNomStep nid votes).2 = []) ∨
      ∃ u, isZeroPreNom nid = true ∧ F.vote = none ∧ F.preNomOut = none ∧
        (F.preNomStep nid votes).1 = some u ∧
        ((F.preNomStep nid votes).2 = [encodePreNomVal u] ∨
          ∃ k, F.hintOut[k]? = some u ∧ (F.preNomStep nid votes).2 = [encodePreNomHint k]) := by
  unfold Fast.preNomStep
  split_ifs with h
  · simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨hpn, hv⟩, hpo⟩ := h
    cases hn : F.nomination nid votes with
    | none => exact .inl ⟨rfl, rfl⟩
    | some u =>
      dsimp only
      cases hi : hintIndex u F.hintOut with
      | none => exact .inr ⟨u, hpn, hv, hpo, rfl, .inl rfl⟩
      | some k => exact .inr ⟨u, hpn, hv, hpo, rfl, .inr ⟨k, hintIndex_spec hi, rfl⟩⟩
  · exact .inl ⟨rfl, rfl⟩

end Das
