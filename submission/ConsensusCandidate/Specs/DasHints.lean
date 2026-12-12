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
  | .pref lateP => .pref (H.map valPrefix ++ lateP)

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

omit [ConsensusParticipant] [ConsensusCommittee] in
/-- A vote that refers to an early candidate value records the value recorded for its sender. -/
theorem Fast.recvHintVote_spec (src k : ℕ) (F : Fast) :
    Fast.HintKeep F (F.recvHintVote src k) ∧ (F.recvHintVote src k).hintMsgs = F.hintMsgs ∧
      (F.recvHintVote src k).hintFinalMsgs = F.hintFinalMsgs ∧
      (F.recvHintVote src k).hintRowMsgs = F.hintRowMsgs ∧ (F.recvHintVote src k).grp = F.grp ∧
      (∀ e ∈ (F.recvHintVote src k).voteMsgs, e ∈ F.voteMsgs ∨
        ∃ h ∈ F.hintMsgs, ∃ w, h.1 = src ∧ h.2[k]? = some w ∧ e = (src, some w)) ∧
      (F.recvHintVote src k).hintChunkMsgs = F.hintChunkMsgs := by
  unfold Fast.recvHintVote
  cases hf : F.hintMsgs.findSome? fun e => if e.1 = src then e.2[k]? else none with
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
        (e = (src, none) ∧ ∃ h, decodeHintRow n p = some h) ∨
        ∃ k, decodeHintVote p = some k ∧ ∃ h ∈ F.hintMsgs, ∃ w, h.1 = src ∧ h.2[k]? = some w ∧
          e = (src, some w)) ∧
      (∀ e ∈ (F.recvHints n src p).hintRowMsgs, e ∈ F.hintRowMsgs ∨
        ∃ h, decodeHintRow n p = some h ∧ e = (src, h)) ∧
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
    cases hr : decodeHintRow n p with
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
    cases hr : decodeHintRow n p with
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
    (h2 : decodeHintRow n p = none) (h3 : decodeHintVote p = none)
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

variable [ConsensusValSerial] in
/-- Casting a row: the vote is blank, and the row is the given one sent as given, or a hint-backed
full or prefix row referring to early candidate values. -/
theorem Fast.castRow_spec (nid : ℕ) (r : Row) (dflt : ByteString) (F : Fast) :
    (F.castRow nid r dflt).1 =
        { F with vote := some none,
                 grp := { F.grp with row := (F.castRow nid r dflt).1.grp.row } } ∧
      (((F.castRow nid r dflt).1.grp.row = some r ∧ (F.castRow nid r dflt).2 = [dflt]) ∨
        (F.rowResent = false ∧ isEkrStub nid r.1 = true ∧
          (F.castRow nid r dflt).1.grp.row = some r ∧ (F.castRow nid r dflt).2 = [[]]) ∨
        (∃ L, F.rowResent = false ∧ r.2 = RowBody.full L ∧ nid ∈ rowFull r.1 ∧
          nodesOfMask (maskOfNodes r.1) = r.1 ∧ F.hintOut ≠ [] ∧
          let late := L.filter fun w => !isValid F.hintOut w
          let isFinal := F.hintFinalSent
          (F.castRow nid r dflt).1.grp.row = some (r.1, RowBody.full (F.hintOut ++ late)) ∧
          (F.castRow nid r dflt).2 = [encodeHintRow r.1 F.hintOut.length isFinal (.full late)]) ∨
        (∃ P, F.rowResent = false ∧ r.2 = RowBody.pref P ∧ nid ∈ rowKeep r.1 ∧ nid ∉ rowFull r.1 ∧
          nodesOfMask (maskOfNodes r.1) = r.1 ∧ F.hintOut ≠ [] ∧
          let lateP := P.filter fun p => !F.hintOut.any fun w => bytesEqual (valPrefix w) p
          let isFinal := F.hintFinalSent
          (F.castRow nid r dflt).1.grp.row =
            some (r.1, RowBody.pref (F.hintOut.map valPrefix ++ lateP)) ∧
          (F.castRow nid r dflt).2 = [encodeHintRow r.1 F.hintOut.length isFinal (.pref lateP)])) := by
  unfold Fast.castRow
  cases hb : r.2 with
  | full L =>
    dsimp only
    split_ifs with hc hekr
    · refine ⟨rfl, .inr (.inr (.inl ⟨L, ?_, rfl, ?_, ?_, ?_, rfl, rfl⟩))⟩
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        exact hc.2
      · simp only [Bool.and_eq_true] at hc
        exact (inNats_iff _ _).1 hc.1.1.1
      · simp only [Bool.and_eq_true, beq_iff_eq] at hc
        exact hc.1.2
      · simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hc
        exact hc.1.1.2
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hekr
      exact ⟨rfl, .inr (.inl ⟨hekr.2, hekr.1, rfl, rfl⟩)⟩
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
      ((F.castRow nid r dflt).1.grp.row = some r ∧ isEkrStub nid r.1 = true ∧ p = []) ∨
      ∃ body isFinal,
        nodesOfMask (maskOfNodes r.1) = r.1 ∧ F.hintOut ≠ [] ∧
        (isFinal = true → F.hintFinalSent = true) ∧
        (F.castRow nid r dflt).1.grp.row = some (r.1, resolveHintBody F.hintOut body) ∧
        p = encodeHintRow r.1 F.hintOut.length isFinal body := by
  rcases (Fast.castRow_spec nid r dflt F).2 with
    ⟨hr, hm⟩ | ⟨-, hekr, hr, hm⟩ | ⟨L, -, -, -, hmk, hne, hr, hm⟩ | ⟨P, -, -, -, -, hmk, hne, hr, hm⟩
  · rw [hm] at h
    exact .inl ⟨hr, List.mem_singleton.1 h⟩
  · rw [hm] at h
    exact .inr (.inl ⟨hr, hekr, List.mem_singleton.1 h⟩)
  · rw [hm] at h
    refine .inr (.inr ⟨.full (L.filter fun w => !isValid F.hintOut w),
      F.hintFinalSent,
      hmk, hne, id, hr, List.mem_singleton.1 h⟩)
  · rw [hm] at h
    refine .inr (.inr ⟨.pref (P.filter fun q => !F.hintOut.any fun w => bytesEqual (valPrefix w) q),
      F.hintFinalSent, hmk, hne, id, hr, List.mem_singleton.1 h⟩)

variable [ConsensusValSerial] in
/-- The row cast. -/
theorem Fast.castRow_new {nid : ℕ} {r : Row} {dflt : ByteString} {F : Fast} {b : Row}
    (h : (F.castRow nid r dflt).1.grp.row = some b) :
    (b = r ∧ (F.castRow nid r dflt).2 = [dflt]) ∨
      (b = r ∧ F.rowResent = false ∧ isEkrStub nid r.1 = true ∧ (F.castRow nid r dflt).2 = [[]]) ∨
      (∃ L, F.rowResent = false ∧ r.2 = RowBody.full L ∧ nodesOfMask (maskOfNodes r.1) = r.1 ∧
        let late := L.filter fun w => !isValid F.hintOut w
        let isFinal := F.hintFinalSent
        b = (r.1, RowBody.full (F.hintOut ++ late)) ∧
        (F.castRow nid r dflt).2 = [encodeHintRow r.1 F.hintOut.length isFinal (.full late)]) ∨
      (∃ P, F.rowResent = false ∧ r.2 = RowBody.pref P ∧ nodesOfMask (maskOfNodes r.1) = r.1 ∧
        let lateP := P.filter fun q => !F.hintOut.any fun w => bytesEqual (valPrefix w) q
        let isFinal := F.hintFinalSent
        b = (r.1, RowBody.pref (F.hintOut.map valPrefix ++ lateP)) ∧
        (F.castRow nid r dflt).2 = [encodeHintRow r.1 F.hintOut.length isFinal (.pref lateP)]) := by
  rcases (Fast.castRow_spec nid r dflt F).2 with
    ⟨hr, hm⟩ | ⟨hrs, hekr, hr, hm⟩ | ⟨L, hrs, hL, -, hmk, -, hr, hm⟩ | ⟨P, hrs, hP, -, -, hmk, -, hr, hm⟩
  · rw [hr] at h
    exact .inl ⟨(Option.some.inj h).symm, hm⟩
  · rw [hr] at h
    exact .inr (.inl ⟨(Option.some.inj h).symm, hrs, hekr, hm⟩)
  · rw [hr] at h
    exact .inr (.inr (.inl ⟨L, hrs, hL, hmk, (Option.some.inj h).symm, hm⟩))
  · rw [hr] at h
    exact .inr (.inr (.inr ⟨P, hrs, hP, hmk, (Option.some.inj h).symm, hm⟩))

variable [ConsensusValSerial] in
/-- The row cast has the nodes of the given one, valid votes, and its kind of body. -/
theorem Fast.castRow_row {nid : ℕ} {r : Row} {dflt : ByteString} {F : Fast}
    {votes : List ConsensusVal} (hH : F.hintOut ⊆ votes)
    (hL : ∀ L, r.2 = RowBody.full L → L ⊆ votes) {b : Row}
    (h : (F.castRow nid r dflt).1.grp.row = some b) :
    b.1 = r.1 ∧ (∀ L, b.2 = RowBody.full L → L ⊆ votes) ∧
      ((∃ L, r.2 = RowBody.full L) → ∃ L, b.2 = RowBody.full L) ∧
      ((∃ P, r.2 = RowBody.pref P) → ∃ P, b.2 = RowBody.pref P) := by
  rcases Fast.castRow_new h with ⟨rfl, -⟩ | ⟨rfl, -, -, -⟩ | ⟨L, -, hL', -, rfl, -⟩ | ⟨P, -, hP', -, rfl, -⟩
  · exact ⟨rfl, hL, id, id⟩
  · exact ⟨rfl, hL, id, id⟩
  · refine ⟨rfl, fun K hK => ?_, fun _ => ⟨_, rfl⟩, fun ⟨P, hP⟩ => by rw [hL'] at hP; cases hP⟩
    obtain rfl : _ = K := RowBody.full.inj hK
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hH hx
    · exact hL L hL' (List.mem_filter.1 hx).1
  · refine ⟨rfl, ?_, ?_, fun _ => ⟨_, rfl⟩⟩
    · intro K hK; cases hK
    · rintro ⟨L, hL'⟩; rw [hP'] at hL'; cases hL'

variable [ConsensusValSerial] in
/-- The row cast is sent: as given, as an EKR 0-byte stub row, or as a reference to the early candidate values. -/
theorem Fast.castRow_sent_plain (nid : ℕ) (r : Row) (F : Fast) (proposal : Option ConsensusVal) :
    ∃ b, (F.castRow nid r (encodeCast r)).1.grp.row = some b ∧
      (encodeCast b ∈ (F.castRow nid r (encodeCast r)).2 ∨
        (isEkrStub nid b.1 = true ∧ [] ∈ (F.castRow nid r (encodeCast r)).2) ∨
        (∃ v L, proposal = some v ∧ b = (b.1, RowBody.full (v :: L)) ∧
          encodeCastOwn b.1 v L ∈ (F.castRow nid r (encodeCast r)).2) ∨
        ∃ body isFinal, b = (b.1, resolveHintBody F.hintOut body) ∧
          nodesOfMask (maskOfNodes b.1) = b.1 ∧
          encodeHintRow b.1 F.hintOut.length isFinal body ∈ (F.castRow nid r (encodeCast r)).2) := by
  rcases (Fast.castRow_spec nid r (encodeCast r) F).2 with
    ⟨hr, hm⟩ | ⟨-, hekr, hr, hm⟩ | ⟨L, -, -, -, hmk, -, hr, hm⟩ | ⟨P, -, -, -, -, hmk, -, hr, hm⟩
  · exact ⟨_, hr, .inl (by rw [hm]; exact List.mem_singleton_self _)⟩
  · exact ⟨_, hr, .inr (.inl ⟨hekr, by rw [hm]; exact List.mem_singleton_self _⟩)⟩
  · exact ⟨_, hr, .inr (.inr (.inr ⟨.full _, _, rfl, hmk, by rw [hm]; exact List.mem_singleton_self _⟩))⟩
  · exact ⟨_, hr, .inr (.inr (.inr ⟨.pref _, _, rfl, hmk, by rw [hm]; exact List.mem_singleton_self _⟩))⟩

variable [ConsensusValSerial] in
/-- The own-input-omitted row cast is sent: as given, as an EKR stub row, or as a reference to the early candidate values. -/
theorem Fast.castRow_sent_own (nid : ℕ) (S : List ℕ) (v : ConsensusVal) (L : List ConsensusVal)
    (F : Fast) (proposal : Option ConsensusVal) (hp : proposal = some v) :
    ∃ b, (F.castRow nid (S, RowBody.full (v :: L)) (encodeCastOwn S v L)).1.grp.row = some b ∧
      (encodeCast b ∈ (F.castRow nid (S, RowBody.full (v :: L)) (encodeCastOwn S v L)).2 ∨
        (isEkrStub nid b.1 = true ∧ [] ∈ (F.castRow nid (S, RowBody.full (v :: L)) (encodeCastOwn S v L)).2) ∨
        (∃ v' L', proposal = some v' ∧ b = (b.1, RowBody.full (v' :: L')) ∧
          encodeCastOwn b.1 v' L' ∈
            (F.castRow nid (S, RowBody.full (v :: L)) (encodeCastOwn S v L)).2) ∨
        ∃ body isFinal, b = (b.1, resolveHintBody F.hintOut body) ∧
          nodesOfMask (maskOfNodes b.1) = b.1 ∧
          encodeHintRow b.1 F.hintOut.length isFinal body ∈
            (F.castRow nid (S, RowBody.full (v :: L)) (encodeCastOwn S v L)).2) := by
  rcases (Fast.castRow_spec nid (S, RowBody.full (v :: L)) (encodeCastOwn S v L) F).2 with
    ⟨hr, hm⟩ | ⟨-, hekr, hr, hm⟩ | ⟨K, -, -, -, hmk, -, hr, hm⟩ | ⟨P, -, hP, -, -, -, -, -, -⟩
  · exact ⟨_, hr, .inr (.inr (.inl ⟨v, L, hp, rfl, by rw [hm]; exact List.mem_singleton_self _⟩))⟩
  · exact ⟨_, hr, .inr (.inl ⟨hekr, by rw [hm]; exact List.mem_singleton_self _⟩)⟩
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
theorem hintCandsFiltered_subset (nid : ℕ) (proposal : Option ConsensusVal)
    (votes l : List ConsensusVal) : hintCandsFiltered nid proposal votes l ⊆ l :=
  fun _ hx => hintCands_subset _ _ (List.mem_filter.1 hx).1

variable [ConsensusValSerial] in
/-- A step of the early broadcast: nothing, or new candidate values among the valid votes, sent by a node
that has not voted and has not yet emitted its final chunk. -/
theorem Fast.hintStep_spec (nid : ℕ) (proposal : Option ConsensusVal) (votes : List ConsensusVal) (F : Fast) :
    ((F.hintStep nid proposal votes).1 = (F.hintOut, F.hintSeen, F.hintCount, F.hintFinalSent) ∧
      (F.hintStep nid proposal votes).2 = []) ∨
      ∃ isFinal emit, F.vote = none ∧ F.hintFinalSent = false ∧ emit ⊆ votes ∧
        (F.hintOut = [] → emit ≠ []) ∧
        (F.hintStep nid proposal votes).1.1 = F.hintOut ++ emit ∧
        (F.hintStep nid proposal votes).1.2.2.1 = F.hintCount + 1 ∧
        (F.hintStep nid proposal votes).1.2.2.2 = isFinal ∧
        (F.hintStep nid proposal votes).2 = [encodeHint isFinal F.hintCount emit] := by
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
    · exact fun x hx =>
        List.take_subset _ _ (hintCandsFiltered_subset _ _ _ _ (mem_sortByHead16_hints (hintFinalTake_subset _ _ _ hx)))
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
    · exact fun x hx => List.take_subset _ _ (hintCandsFiltered_subset _ _ _ _ (mem_sortByHead16_hints hx))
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
    · exact fun x hx => List.take_subset _ _ (hintCandsFiltered_subset _ _ _ _ (mem_sortByHead16_hints hx))
    · intro _
      simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff] at h5
      exact h5
  · exact .inl ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩

variable [ConsensusValSerial] in
/-- A payload of the early broadcast carries new candidate values, of a node that has not voted. -/
theorem Fast.mem_hintStep {nid : ℕ} {proposal : Option ConsensusVal} {votes : List ConsensusVal} {F : Fast}
    {p : ByteString} (h : p ∈ (F.hintStep nid proposal votes).2) :
    ∃ isFinal emit, F.vote = none ∧ F.hintFinalSent = false ∧ emit ⊆ votes ∧
      (F.hintOut = [] → emit ≠ []) ∧
      (F.hintStep nid proposal votes).1.1 = F.hintOut ++ emit ∧
      (F.hintStep nid proposal votes).1.2.2.1 = F.hintCount + 1 ∧
      (F.hintStep nid proposal votes).1.2.2.2 = isFinal ∧
      p = encodeHint isFinal F.hintCount emit := by
  rcases Fast.hintStep_spec nid proposal votes F with ⟨-, hm⟩ |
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
theorem encodeHintRow_cases (S : List ℕ) (c : ℕ) (isFinal : Bool) (body : RowBody) :
    (∃ idx, packQuorum5 S = some idx ∧ idx < 21 ∧ isFinal = true ∧ body = .full [] ∧
      encodeHintRow S c isFinal body = [(83 + idx).toUInt8]) ∨
    (∃ idx ps, packQuorum5 S = some idx ∧ idx < 21 ∧ isFinal = true ∧ body = .pref ps ∧
      ps.length ≤ 20 ∧ (∀ p ∈ ps, p.length = prefWidth) ∧
      encodeHintRow S c isFinal body = (104 + idx).toUInt8 :: ps.flatMap id) ∨
    (∃ idx, packQuorum5 S = some idx ∧ idx < 21 ∧ c < 256 ∧ body = .full [] ∧
      encodeHintRow S c isFinal body = [idx.toUInt8, c.toUInt8]) ∨
    (∃ idx v, packQuorum5 S = some idx ∧ idx < 21 ∧ c < 256 ∧ body = .full [v] ∧
      (ConsensusValSerial.encode v).length = 64 ∧
      encodeHintRow S c isFinal body = idx.toUInt8 :: c.toUInt8 :: ConsensusValSerial.encode v) ∨
    (∃ idx late payload, packQuorum5 S = some idx ∧ idx < 21 ∧ c < 256 ∧ body = .full late ∧
      encodeComb16Vals late = some payload ∧ 65 ≤ payload.length ∧
      encodeHintRow S c isFinal body = idx.toUInt8 :: c.toUInt8 :: payload) ∨
    (∃ idx rem late payload, packQuorum5 S = some idx ∧ idx < 21 ∧ isFinal = true ∧ body = .full late ∧
      encodeComb16Vals3 late = some (rem, payload) ∧ rem < 3 ∧ 64 ≤ payload.length ∧
      encodeHintRow S c isFinal body = (42 + idx * 3 + rem).toUInt8 :: payload) ∨
    (∃ idx ps, packQuorum5 S = some idx ∧ idx < 21 ∧ c < 256 ∧ body = .pref ps ∧
      ((∀ p ∈ ps, p.length = prefWidth) ∧ (ps.flatMap id).length ≠ 62) ∧
      encodeHintRow S c isFinal body = (21 + idx).toUInt8 :: c.toUInt8 :: ps.flatMap id) ∨
    (∃ late, body = .full late ∧
      encodeHintRow S c isFinal body =
        253 :: 18 :: (Serialize.encodeNat (maskOfNodes S) ++ (Serialize.encodeNat c ++ encodeRowValues late))) ∨
    (∃ ps, body = .pref ps ∧
      encodeHintRow S c isFinal body =
        253 :: 21 :: (Serialize.encodeNat (maskOfNodes S) ++ (Serialize.encodeNat c ++ encodePrefixes ps))) := by
  unfold encodeHintRow
  cases body with
  | full late =>
    dsimp only
    cases hp : packQuorum5 S with
    | none => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨late, rfl, rfl⟩)))))))
    | some idx =>
      have hlt := (packQuorum5_lt hp).1
      cases isFinal with
      | true =>
        cases late with
        | nil => exact .inl ⟨idx, rfl, hlt, rfl, rfl, rfl⟩
        | cons v rest =>
          dsimp only
          cases hcb : encodeComb16Vals3 (v :: rest) with
          | none =>
            cases rest with
            | nil =>
              dsimp only
              split_ifs with hc
              · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
                exact .inr (.inr (.inr (.inl ⟨idx, v, rfl, hlt, hc.1, rfl, hc.2, rfl⟩)))
              · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨[v], rfl, rfl⟩)))))))
            | cons _ _ =>
              exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl, rfl⟩)))))))
          | some rp =>
            rcases rp with ⟨rem, payload⟩
            dsimp only
            by_cases hrem : (decide (rem < 3) && decide (64 ≤ payload.length)) = true
            · rw [if_pos hrem]
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hrem
              exact .inr (.inr (.inr (.inr (.inr (.inl ⟨idx, rem, v :: rest, payload, rfl, hlt, rfl, rfl, hcb, hrem.1, hrem.2, rfl⟩)))))
            · rw [if_neg hrem]
              cases rest with
              | nil =>
                dsimp only
                split_ifs with hc
                · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
                  exact .inr (.inr (.inr (.inl ⟨idx, v, rfl, hlt, hc.1, rfl, hc.2, rfl⟩)))
                · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨[v], rfl, rfl⟩)))))))
              | cons _ _ =>
                exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl, rfl⟩)))))))
      | false =>
        cases late with
        | nil =>
          dsimp only
          split_ifs with hc
          · exact .inr (.inr (.inl ⟨idx, rfl, hlt, hc, rfl, rfl⟩))
          · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨[], rfl, rfl⟩)))))))
        | cons v rest =>
          cases rest with
          | nil =>
            dsimp only
            split_ifs with hc
            · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
              exact .inr (.inr (.inr (.inl ⟨idx, v, rfl, hlt, hc.1, rfl, hc.2, rfl⟩)))
            · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨[v], rfl, rfl⟩)))))))
          | cons w rest2 =>
            dsimp only
            cases hcb : encodeComb16Vals (v :: w :: rest2) with
            | none => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl, rfl⟩)))))))
            | some payload =>
              dsimp only
              split_ifs with hc
              · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                exact .inr (.inr (.inr (.inr (.inl ⟨idx, v :: w :: rest2, payload, rfl, hlt, hc.1, rfl, hcb, hc.2, rfl⟩))))
              · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl, rfl⟩)))))))
  | pref ps =>
    dsimp only
    cases hp : packQuorum5 S with
    | none => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨ps, rfl, rfl⟩)))))))
    | some idx =>
      have hlt := (packQuorum5_lt hp).1
      cases isFinal with
      | true =>
        dsimp only
        split_ifs with h1 h2
        · simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
          exact .inr (.inl ⟨idx, ps, rfl, hlt, rfl, rfl, h1.2, h1.1, rfl⟩)
        · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h2
          exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨idx, ps, rfl, hlt, h2.1, rfl, h2.2, rfl⟩))))))
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨ps, rfl, rfl⟩)))))))
      | false =>
        dsimp only
        split_ifs with hc
        · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hc
          exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨idx, ps, rfl, hlt, hc.1, rfl, hc.2, rfl⟩))))))
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨ps, rfl, rfl⟩)))))))

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem encodeHintVote_cases (k : ℕ) :
    (k < 80 ∧ encodeHintVote k = [k.toUInt8]) ∨
    (80 ≤ k ∧ encodeHintVote k = 253 :: 19 :: Serialize.encodeNat k) := by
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
  (∃ b q, 105 ≤ b.toNat ∧ b.toNat < 126 ∧ 124 ≤ q.length ∧ p = b :: q)

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
theorem HintShape.cons_cons {p : ByteString} (h : HintShape p) :
    ∃ b a as, p = b :: a :: as ∧ 105 ≤ b.toNat ∧ (b.toNat < 126 → 124 ≤ (a :: as).length) ∧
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
private theorem packHint2Tag_shape {rem : ℕ} {payload : ByteString}
    (h62 : 62 ≤ payload.length) (hrem : rem < 27) (h124 : 6 ≤ rem → 124 ≤ payload.length) :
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
  · have hto := toUInt8_toNat_lt (show 99 + rem < 256 by omega)
    exact .inr (.inr ⟨_, payload, by omega, by omega, h124 (by omega), rfl⟩)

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
    dsimp only
    by_cases h4 : (decide (idx = 2) && isFinal) = true
    · simp only [h4, ite_true]
      cases hc : encodeComb16ValsM (if rest.isEmpty then 6 else 27) (v :: rest) with
      | none => exact hfb 250 (.inr rfl)
      | some rp =>
        rcases rp with ⟨rem, payload⟩
        dsimp only
        by_cases hg : (decide (rem < if rest.isEmpty then 6 else 27) &&
            decide ((if rest.isEmpty then 62 else 124) ≤ payload.length)) = true
        · simp only [hg, ite_true]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
          cases hre : rest.isEmpty
          · simp only [hre, Bool.false_eq_true, ite_false] at hg
            exact packHint2Tag_shape (by omega) hg.1 (fun _ => hg.2)
          · simp only [hre, ite_true] at hg
            exact packHint2Tag_shape hg.2 (by omega) (fun h6 => absurd hg.1 (by omega))
        · simp only [hg, Bool.false_eq_true, ite_false]
          exact hfb 250 (.inr rfl)
    · simp only [h4, Bool.false_eq_true, ite_false]
      cases hc : encodeComb16Vals3 (v :: rest) with
      | none =>
        cases isFinal
        · exact hfb 249 (.inl rfl)
        · exact hfb 250 (.inr rfl)
      | some rp =>
        rcases rp with ⟨rem, payload⟩
        dsimp only
        by_cases h1 : (decide (rem < 3) && decide (62 ≤ payload.length)) = true
        · simp only [h1, ite_true]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
          by_cases h2 : idx = 0
          · simp only [h2, ite_true]
            cases payload with
            | nil => simp at h1
            | cons a as =>
              have hto := toUInt8_toNat_lt (show 232 + (if isFinal then 3 else 0) + rem < 256 by
                cases isFinal <;> simp <;> omega)
              exact .inl ⟨_, a, as, .inl ⟨by cases isFinal <;> simp at hto ⊢ <;> omega,
                by cases isFinal <;> simp at hto ⊢ <;> omega⟩, rfl⟩
          · simp only [h2, ite_false]
            by_cases h3 : idx = 1
            · simp only [h3, ite_true]
              cases payload with
              | nil => simp at h1
              | cons a as =>
                have hto := toUInt8_toNat_lt (show 238 + (if isFinal then 3 else 0) + rem < 256 by
                  cases isFinal <;> simp <;> omega)
                exact .inl ⟨_, a, as, .inl ⟨by cases isFinal <;> simp at hto ⊢ <;> omega,
                  by cases isFinal <;> simp at hto ⊢ <;> omega⟩, rfl⟩
            · simp only [h3, ite_false]
              cases isFinal
              · exact hfb 249 (.inl rfl)
              · exact hfb 250 (.inr rfl)
        · simp only [h1, ite_false]
          cases isFinal
          · exact hfb 249 (.inl rfl)
          · exact hfb 250 (.inr rfl)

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
    by_cases h1 : (!q.isEmpty && decide (232 ≤ b.toNat) && decide (b.toNat < 238)) = true
    · simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        decide_eq_true_eq] at h1
      cases q with
      | nil => exact absurd rfl h1.1.1
      | cons a as => exact .inl ⟨b, a, as, .inl ⟨h1.1.2, by omega⟩, rfl⟩
    · simp only [h1, Bool.false_eq_true, ite_false] at hd
      by_cases h2 : (!q.isEmpty && decide (238 ≤ b.toNat) && decide (b.toNat < 244)) = true
      · simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
          decide_eq_true_eq] at h2
        cases q with
        | nil => exact absurd rfl h2.1.1
        | cons a as => exact .inl ⟨b, a, as, .inl ⟨by omega, by omega⟩, rfl⟩
      · simp only [h2, Bool.false_eq_true, ite_false] at hd
        by_cases h3 : (((decide (244 ≤ b.toNat) && decide (b.toNat < 247)) ||
            b == 254 || b == 255 || b == 126) && decide (62 ≤ q.length)) = true
        · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h3
          rcases h3 with ⟨((hb | rfl) | rfl) | rfl, hq⟩
          · cases q with
            | nil => simp at hq
            | cons a as => exact .inl ⟨b, a, as, .inl ⟨by omega, hb.2⟩, rfl⟩
          · cases q with
            | nil => simp at hq
            | cons a as => exact .inl ⟨254, a, as, .inr (.inr (.inr (.inl rfl))), rfl⟩
          · cases q with
            | nil => simp at hq
            | cons a as => exact .inl ⟨255, a, as, .inr (.inr (.inr (.inr rfl))), rfl⟩
          · exact .inr (.inl ⟨q, hq, rfl⟩)
        · simp only [h3, Bool.false_eq_true, ite_false] at hd
          by_cases h4 : (decide (105 ≤ b.toNat) && decide (b.toNat < 126) &&
              decide (124 ≤ q.length)) = true
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
            exact .inr (.inr ⟨b, q, h4.1.1, h4.1.2, h4.2, rfl⟩)
          · simp only [h4, Bool.false_eq_true, ite_false] at hd
            cases hd
  · cases hd

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeHint_of_lt {b : UInt8} {r : ByteString}
    (h : b.toNat < 105 ∨ (b.toNat < 232 ∧ r.length < 62)) :
    decodeHint (b :: r) = none := by
  have hlt232 : b.toNat < 232 := by rcases h with h0 | ⟨h0, _⟩ <;> omega
  have h1 : b ≠ 249 := fun heq => by rw [heq] at hlt232; simp at hlt232
  have h2 : b ≠ 250 := fun heq => by rw [heq] at hlt232; simp at hlt232
  have h254 : (b == 254) = false :=
    beq_eq_false_iff_ne.2 (fun heq => by rw [heq] at hlt232; simp at hlt232)
  have h255 : (b == 255) = false :=
    beq_eq_false_iff_ne.2 (fun heq => by rw [heq] at hlt232; simp at hlt232)
  have h3 : ¬ 232 ≤ b.toNat := by omega
  have h4 : ¬ 238 ≤ b.toNat := by omega
  have h5 : ¬ 244 ≤ b.toNat := by omega
  unfold decodeHint
  split
  · next heq => exact absurd (List.cons.inj heq).1 h1
  · next heq => exact absurd (List.cons.inj heq).1 h2
  · next b' q' _ _ heq =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj heq
    rcases h with h105 | ⟨_, hr62⟩
    · have h126 : (b == 126) = false :=
        beq_eq_false_iff_ne.2 (fun heq => by rw [heq] at h105; simp at h105)
      have hn105 : ¬ 105 ≤ b.toNat := by omega
      simp [h3, h4, h5, h254, h255, h126, hn105]
    · have hn62 : ¬ 62 ≤ r.length := by omega
      have hn124 : ¬ 124 ≤ r.length := by omega
      simp [h3, h4, hn62, hn124]
  · next heq => cases heq

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeHintRow_some {n : ℕ} {p : ByteString} {h : List ℕ × Option ℕ × RowBody}
    (hd : decodeHintRow n p = some h) :
    (∃ q, p = 253 :: 18 :: q) ∨
    (∃ q, p = 253 :: 21 :: q) ∨
    (∃ b, 83 ≤ b.toNat ∧ b.toNat < 125 ∧ p = [b]) ∨
    (∃ b0 b1, b0.toNat < 42 ∧ p = [b0, b1]) ∨
    (∃ b0 b1 e, b0.toNat < 21 ∧ (e.length = 64 ∨ 65 ≤ e.length) ∧ p = b0 :: b1 :: e) ∨
    (∃ b0 b1 e, 21 ≤ b0.toNat ∧ b0.toNat < 42 ∧ e.length % prefWidth = 0 ∧ p = b0 :: b1 :: e) ∨
    (∃ b0 b1 e, 42 ≤ b0.toNat ∧ b0.toNat < 105 ∧ 63 ≤ e.length ∧ p = b0 :: b1 :: e) ∨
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
  · split_ifs at hd with h1 h2 h3 h4 h5
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
      exact .inr (.inr (.inr (.inr (.inl ⟨_, _, _, h1.1.1, .inl h1.1.2, rfl⟩))))
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      exact .inr (.inr (.inr (.inr (.inl ⟨_, _, _, h2.1.1, .inr h2.1.2, rfl⟩))))
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
      exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, h3.1.1.1, h3.1.1.2, h3.1.2.1, rfl⟩)))))
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, h4.1.1.1, h4.1.1.2, h4.1.2, rfl⟩))))))
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h5
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, _, h5.1.1.1.1, h5.1.1.1.2, h5.1.1.2, h5.1.2, rfl⟩))))))
  · cases hd

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeHintRow_length {n : ℕ} {p : ByteString} {h : List ℕ × Option ℕ × RowBody}
    (hd : decodeHintRow n p = some h) : h.1.length ≤ n := by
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
  · split_ifs at hd with h1 h2 h3 h4 h5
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
      obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.1 hd
      rw [unpackQuorum5_len_lt (show (_ - 42) / 3 < 21 by omega)]
      exact h4.2
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h5
      cases hd
      rw [unpackQuorum5_len_lt (show _ - 104 < 21 by omega)]
      exact h5.2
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
theorem decodeHint_encodeHintRow (S : List ℕ) (c : ℕ) (isFinal : Bool) (body : RowBody) :
    decodeHint (encodeHintRow S c isFinal body) = none := by
  rcases encodeHintRow_cases S c isFinal body with
    ⟨idx, -, hlt, -, -, h⟩ | ⟨idx, ps, -, hlt, -, -, hpslen, hpw, h⟩ | ⟨idx, -, hlt, -, -, h⟩ |
    ⟨idx, v, -, hlt, -, -, -, h⟩ | ⟨idx, late, payload, -, hlt, -, -, -, -, h⟩ |
    ⟨idx, rem, late, payload, -, hlt, -, -, -, hrem, -, h⟩ |
    ⟨idx, ps, -, hlt, -, -, -, h⟩ | ⟨late, -, h⟩ | ⟨ps, -, h⟩ <;> rw [h]
  · exact decodeHint_of_lt (.inl (by rw [toUInt8_toNat_lt (by omega)]; omega))
  · have hfl := flatMap_id_prefWidth hpw
    exact decodeHint_of_lt (.inr ⟨by rw [toUInt8_toNat_lt (by omega)]; omega,
      by rw [hfl]; unfold prefWidth; omega⟩)
  · exact decodeHint_of_lt (.inl (by rw [toUInt8_toNat_lt (by omega)]; omega))
  · exact decodeHint_of_lt (.inl (by rw [toUInt8_toNat_lt (by omega)]; omega))
  · exact decodeHint_of_lt (.inl (by rw [toUInt8_toNat_lt (by omega)]; omega))
  · exact decodeHint_of_lt (.inl (by rw [toUInt8_toNat_lt (by omega)]; omega))
  · exact decodeHint_of_lt (.inl (by rw [toUInt8_toNat_lt (by omega)]; omega))
  · rfl
  · rfl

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
theorem decodeHintRow_encodeHint (n : ℕ) (isFinal : Bool) (off : ℕ) (vals : List ConsensusVal) :
    decodeHintRow n (encodeHint isFinal off vals) = none := by
  obtain ⟨b, a, as, heq, hge105, hlen124, _, hne253, _, _, _, _⟩ :=
    (encodeHint_cases isFinal off vals).cons_cons
  rw [heq]
  cases hd : decodeHintRow n (b :: a :: as) with
  | none => rfl
  | some h =>
    rcases decodeHintRow_some hd with
      ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, -, -, h1⟩ | ⟨_, _, hlt, h1⟩ | ⟨_, _, _, hlt, -, h1⟩ |
      ⟨_, _, _, -, hlt, -, h1⟩ | ⟨_, _, _, -, hlt, -, h1⟩ | ⟨_, _, _, -, hlt, hle60, -, h1⟩
    · exact absurd (List.cons.inj h1).1 hne253
    · exact absurd (List.cons.inj h1).1 hne253
    · cases h1
    · have := (List.cons.inj h1).1; subst this; omega
    · have := (List.cons.inj h1).1; subst this; omega
    · have := (List.cons.inj h1).1; subst this; omega
    · have := (List.cons.inj h1).1; subst this; omega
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
theorem decodeActivated_encodeHintRow (S : List ℕ) (c : ℕ) (isFinal : Bool) (body : RowBody) :
    decodeActivated (encodeHintRow S c isFinal body) = none := by
  rcases encodeHintRow_cases S c isFinal body with
    ⟨idx, -, hlt, -, -, h⟩ | ⟨idx, ps, -, hlt, -, -, -, -, h⟩ | ⟨idx, -, hlt, -, -, h⟩ |
    ⟨idx, v, -, hlt, -, -, -, h⟩ | ⟨idx, late, payload, -, hlt, -, -, -, -, h⟩ |
    ⟨idx, rem, late, payload, -, hlt, -, -, -, hrem, -, h⟩ |
    ⟨idx, ps, -, hlt, -, -, -, h⟩ | ⟨late, -, h⟩ | ⟨ps, -, h⟩ <;> rw [h]
  · simp [decodeActivated, toUInt8_ne_253 (show 83 + idx < 253 by omega)]
  · have hne := toUInt8_ne_253 (show 104 + idx < 253 by omega)
    unfold decodeActivated; split <;> simp_all
  · simp [decodeActivated, toUInt8_ne_253 (show idx < 253 by omega)]
  · simp [decodeActivated, toUInt8_ne_253 (show idx < 253 by omega)]
  · simp [decodeActivated, toUInt8_ne_253 (show idx < 253 by omega)]
  · have hne := toUInt8_ne_253 (show 42 + idx * 3 + rem < 253 by omega)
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
theorem decodeVoteSome_encodeHintRow (S : List ℕ) (c : ℕ) (isFinal : Bool) (body : RowBody) :
    decodeVoteSome (encodeHintRow S c isFinal body) = none := by
  rcases encodeHintRow_cases S c isFinal body with
    ⟨idx, -, hlt, -, -, h⟩ | ⟨idx, ps, -, hlt, -, -, hpslen, hpw, h⟩ | ⟨idx, -, hlt, -, -, h⟩ |
    ⟨idx, v, -, hlt, -, -, hlen, h⟩ | ⟨idx, late, payload, -, hlt, -, -, -, hplen, h⟩ |
    ⟨idx, rem, late, payload, -, hlt, -, -, -, hrem, hplen, h⟩ |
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
theorem decodeRow_encodeHintRow (n : ℕ) (S : List ℕ) (c : ℕ) (isFinal : Bool) (body : RowBody) :
    decodeRow n (encodeHintRow S c isFinal body) = none := by
  rcases encodeHintRow_cases S c isFinal body with
    ⟨idx, -, hlt, -, -, h⟩ | ⟨idx, ps, -, hlt, -, -, -, -, h⟩ | ⟨idx, -, hlt, -, -, h⟩ |
    ⟨idx, v, -, hlt, -, -, -, h⟩ | ⟨idx, late, payload, -, hlt, -, -, -, -, h⟩ |
    ⟨idx, rem, late, payload, -, hlt, -, -, -, hrem, -, h⟩ |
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
  · have hto := toUInt8_toNat_lt (show 21 + idx < 256 by omega)
    have hne := toUInt8_ne_253 (show 21 + idx < 253 by omega)
    have hnl : ¬ 127 ≤ (21 + idx).toUInt8.toNat := by omega
    simp only [decodeRow, hne, ite_false, hnl, decide_false, Bool.false_and, Bool.false_eq_true]
  · simp [decodeRow]
  · simp [decodeRow]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeOwnRow_encodeHint (n : ℕ) (isFinal : Bool) (off : ℕ) (vals : List ConsensusVal) :
    decodeOwnRow n (encodeHint isFinal off vals) = none := by
  obtain ⟨b, a, as, heq, _, _, hbd, _, _, _, _, _⟩ :=
    (encodeHint_cases isFinal off vals).cons_cons
  rw [heq]
  rcases hbd with hlt | hge
  · have hng : ¬ 190 ≤ b.toNat := by omega
    simp only [decodeOwnRow, hng, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]
  · have hnl : ¬ b.toNat < 211 := by omega
    simp only [decodeOwnRow, hnl, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true,
      ite_false]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeOwnRow_encodeHintRow (n : ℕ) (S : List ℕ) (c : ℕ) (isFinal : Bool) (body : RowBody) :
    decodeOwnRow n (encodeHintRow S c isFinal body) = none := by
  rcases encodeHintRow_cases S c isFinal body with
    ⟨idx, -, hlt, -, -, h⟩ | ⟨idx, ps, -, hlt, -, -, -, -, h⟩ | ⟨idx, -, hlt, -, -, h⟩ |
    ⟨idx, v, -, hlt, -, -, -, h⟩ | ⟨idx, late, payload, -, hlt, -, -, -, -, h⟩ |
    ⟨idx, rem, late, payload, -, hlt, -, -, -, hrem, -, h⟩ |
    ⟨idx, ps, -, hlt, -, -, -, h⟩ | ⟨late, -, h⟩ | ⟨ps, -, h⟩ <;> rw [h]
  · have hto := toUInt8_toNat_lt (show 83 + idx < 256 by omega)
    have hnl : ¬ 190 ≤ (83 + idx).toUInt8.toNat := by omega
    simp only [decodeOwnRow, hnl, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]
  · have hto := toUInt8_toNat_lt (show 104 + idx < 256 by omega)
    have hnl : ¬ 190 ≤ (104 + idx).toUInt8.toNat := by omega
    simp only [decodeOwnRow, hnl, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]
  · have hto := toUInt8_toNat_lt (show idx < 256 by omega)
    have hnl : ¬ 190 ≤ idx.toUInt8.toNat := by omega
    simp only [decodeOwnRow, hnl, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]
  · have hto := toUInt8_toNat_lt (show idx < 256 by omega)
    have hnl : ¬ 190 ≤ idx.toUInt8.toNat := by omega
    simp only [decodeOwnRow, hnl, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]
  · have hto := toUInt8_toNat_lt (show idx < 256 by omega)
    have hnl : ¬ 190 ≤ idx.toUInt8.toNat := by omega
    simp only [decodeOwnRow, hnl, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]
  · have hto := toUInt8_toNat_lt (show 42 + idx * 3 + rem < 256 by omega)
    have hnl : ¬ 190 ≤ (42 + idx * 3 + rem).toUInt8.toNat := by omega
    simp only [decodeOwnRow, hnl, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]
  · have hto := toUInt8_toNat_lt (show 21 + idx < 256 by omega)
    have hnl : ¬ 190 ≤ (21 + idx).toUInt8.toNat := by omega
    simp only [decodeOwnRow, hnl, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]
  · simp [decodeOwnRow]
  · simp [decodeOwnRow]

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
theorem decodeBallot_encodeHintRow (n : ℕ) (S : List ℕ) (c : ℕ) (isFinal : Bool) (body : RowBody) :
    decodeBallot n (encodeHintRow S c isFinal body) = none := by
  rcases encodeHintRow_cases S c isFinal body with
    ⟨idx, -, hlt, -, -, h⟩ | ⟨idx, ps, -, hlt, -, -, -, -, h⟩ | ⟨idx, -, hlt, -, -, h⟩ |
    ⟨idx, v, -, hlt, -, -, -, h⟩ | ⟨idx, late, payload, -, hlt, -, -, -, -, h⟩ |
    ⟨idx, rem, late, payload, -, hlt, -, -, -, hrem, -, h⟩ |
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
theorem decodeAck_encodeHintRow (n : ℕ) (S : List ℕ) (c : ℕ) (isFinal : Bool) (body : RowBody) :
    decodeAck n (encodeHintRow S c isFinal body) = none := by
  rcases encodeHintRow_cases S c isFinal body with
    ⟨idx, -, hlt, -, -, h⟩ | ⟨idx, ps, -, hlt, -, -, -, -, h⟩ | ⟨idx, -, hlt, -, -, h⟩ |
    ⟨idx, v, -, hlt, -, -, -, h⟩ | ⟨idx, late, payload, -, hlt, -, -, -, -, h⟩ |
    ⟨idx, rem, late, payload, -, hlt, -, -, -, hrem, hplen, h⟩ |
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
  · have hne := toUInt8_ne_253 (show 21 + idx < 253 by omega)
    simp only [decodeAck, hne, ite_false, List.isEmpty_cons, Bool.false_and, Bool.false_eq_true]
  · simp [decodeAck]
  · simp [decodeAck]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
/-- A row that refers to early candidate values leaves a vote of its sender recorded. -/
theorem Fast.recvHints_vote {n src : ℕ} {p : ByteString} {F : Fast}
    {h : List ℕ × Option ℕ × RowBody} (hd : decodeHint p = none)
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
    (∃ b, b.toNat < 80 ∧ p = [b]) ∨ (∃ q, p = 253 :: 19 :: q) := by
  unfold decodeHintVote at hd
  split at hd
  · split_ifs at hd with h
    exact .inl ⟨_, h, rfl⟩
  · exact .inr ⟨_, rfl⟩
  · cases hd

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodeHintVote_encodeHintVote (k : ℕ) : decodeHintVote (encodeHintVote k) = some k := by
  rcases encodeHintVote_cases k with ⟨hlt, h⟩ | ⟨-, h⟩ <;> rw [h]
  · have hto := toUInt8_toNat_lt (show k < 256 by omega)
    simp [decodeHintVote, hto, hlt]
  · have hn := Serialize.decodeNat_encodeNat k []
    rw [List.append_nil] at hn
    simp only [decodeHintVote, hn, Option.map_some]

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
theorem decodeHintVote_encodeHintRow (S : List ℕ) (c : ℕ) (isFinal : Bool) (body : RowBody) :
    decodeHintVote (encodeHintRow S c isFinal body) = none := by
  rcases encodeHintRow_cases S c isFinal body with
    ⟨idx, -, hlt, -, -, h⟩ | ⟨idx, ps, -, hlt, -, -, -, -, h⟩ | ⟨idx, -, hlt, -, -, h⟩ |
    ⟨idx, v, -, hlt, -, -, -, h⟩ | ⟨idx, late, payload, -, hlt, -, -, -, -, h⟩ |
    ⟨idx, rem, late, payload, -, hlt, -, -, -, hrem, hplen, h⟩ |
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
theorem decodeHintRow_encodeHintVote (n k : ℕ) : decodeHintRow n (encodeHintVote k) = none := by
  rcases encodeHintVote_cases k with ⟨hlt, h⟩ | ⟨-, h⟩ <;> rw [h]
  · have hto := toUInt8_toNat_lt (show k < 256 by omega)
    have h1 : ¬ 83 ≤ k.toUInt8.toNat := by omega
    have h2 : ¬ 104 ≤ k.toUInt8.toNat := by omega
    simp only [decodeHintRow, h1, h2, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]
  · cases Serialize.encodeNat k <;> simp [decodeHintRow]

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
theorem decodeOwnRow_encodeHintVote (n k : ℕ) : decodeOwnRow n (encodeHintVote k) = none := by
  rcases encodeHintVote_cases k with ⟨hlt, h⟩ | ⟨-, h⟩ <;> rw [h]
  · have hto := toUInt8_toNat_lt (show k < 256 by omega)
    have hnl : ¬ 190 ≤ k.toUInt8.toNat := by omega
    simp only [decodeOwnRow, hnl, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]
  · simp [decodeOwnRow]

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
theorem encodeHintRow_ne_253 {S : List ℕ} {c : ℕ} {isFinal : Bool} {body : RowBody} {sub : UInt8}
    {q : ByteString} (h18 : sub ≠ 18 := by decide) (h21 : sub ≠ 21 := by decide) :
    encodeHintRow S c isFinal body ≠ 253 :: sub :: q := by
  rcases encodeHintRow_cases S c isFinal body with
    ⟨idx, -, hlt, -, -, h⟩ | ⟨idx, ps, -, hlt, -, -, -, -, h⟩ | ⟨idx, -, hlt, -, -, h⟩ |
    ⟨idx, v, -, hlt, -, -, -, h⟩ | ⟨idx, late, payload, -, hlt, -, -, -, -, h⟩ |
    ⟨idx, rem, late, payload, -, hlt, -, -, -, hrem, -, h⟩ |
    ⟨idx, ps, -, hlt, -, -, -, h⟩ | ⟨late, -, h⟩ | ⟨ps, -, h⟩ <;> rw [h]
  · intro heq; exact toUInt8_ne_253 (show 83 + idx < 253 by omega) (List.cons.inj heq).1
  · intro heq; exact toUInt8_ne_253 (show 104 + idx < 253 by omega) (List.cons.inj heq).1
  · intro heq; exact toUInt8_ne_253 (show idx < 253 by omega) (List.cons.inj heq).1
  · intro heq; exact toUInt8_ne_253 (show idx < 253 by omega) (List.cons.inj heq).1
  · intro heq; exact toUInt8_ne_253 (show idx < 253 by omega) (List.cons.inj heq).1
  · intro heq; exact toUInt8_ne_253 (show 42 + idx * 3 + rem < 253 by omega) (List.cons.inj heq).1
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
theorem encodeHintRow_ne_voteOwn (S : List ℕ) (c : ℕ) (isFinal : Bool) (body : RowBody) :
    encodeHintRow S c isFinal body ≠ encodeVoteOwn := by
  rcases encodeHintRow_cases S c isFinal body with
    ⟨idx, -, hlt, -, -, h⟩ | ⟨idx, ps, -, hlt, -, -, -, -, h⟩ | ⟨idx, -, -, -, -, h⟩ |
    ⟨idx, v, -, -, -, -, -, h⟩ | ⟨idx, late, payload, -, -, -, -, -, -, h⟩ |
    ⟨idx, rem, late, payload, -, -, -, -, -, -, hplen, h⟩ |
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
theorem encodeHintRow_ne_rowAck (S : List ℕ) (c : ℕ) (isFinal : Bool) (body : RowBody) :
    encodeHintRow S c isFinal body ≠ encodeRowAck := by
  rcases encodeHintRow_cases S c isFinal body with
    ⟨idx, -, -, -, -, h⟩ | ⟨idx, ps, -, -, -, -, -, -, h⟩ | ⟨idx, -, -, -, -, h⟩ |
    ⟨idx, v, -, -, -, -, -, h⟩ | ⟨idx, late, payload, -, -, -, -, -, -, h⟩ |
    ⟨idx, rem, late, payload, -, -, -, -, -, -, -, h⟩ |
    ⟨idx, ps, -, -, -, -, -, h⟩ | ⟨late, -, h⟩ | ⟨ps, -, h⟩ <;>
    rw [h] <;> simp [encodeRowAck]

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem encodeHintVote_ne_rowAck (k : ℕ) : encodeHintVote k ≠ encodeRowAck := by
  rcases encodeHintVote_cases k with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> simp [encodeRowAck]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem encodeHintRow_ne_80 (S : List ℕ) (c : ℕ) (isFinal : Bool) (body : RowBody) :
    encodeHintRow S c isFinal body ≠ [80] := by
  rcases encodeHintRow_cases S c isFinal body with
    ⟨idx, -, hlt, -, -, h⟩ | ⟨idx, ps, -, hlt, -, -, -, -, h⟩ | ⟨idx, -, -, -, -, h⟩ |
    ⟨idx, v, -, -, -, -, -, h⟩ | ⟨idx, late, payload, -, -, -, -, -, -, h⟩ |
    ⟨idx, rem, late, payload, -, -, -, -, -, -, hplen, h⟩ |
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
theorem decodePreNomVal_encodeHintRow (S : List ℕ) (c : ℕ) (isFinal : Bool) (body : RowBody) :
    decodePreNomVal (encodeHintRow S c isFinal body) = none := by
  rcases encodeHintRow_cases S c isFinal body with
    ⟨idx, -, hlt, -, -, h⟩ | ⟨idx, ps, -, hlt, -, -, -, -, h⟩ | ⟨idx, -, hlt, -, -, h⟩ |
    ⟨idx, v, -, hlt, -, -, -, h⟩ | ⟨idx, late, payload, -, hlt, -, -, -, -, h⟩ |
    ⟨idx, rem, late, payload, -, hlt, -, -, -, hrem, -, h⟩ |
    ⟨idx, ps, -, hlt, -, -, -, h⟩ | ⟨late, -, h⟩ | ⟨ps, -, h⟩ <;> rw [h]
  · exact decodePreNomVal_of_lt (by rw [toUInt8_toNat_lt (by omega)]; omega)
  · exact decodePreNomVal_of_lt (by rw [toUInt8_toNat_lt (by omega)]; omega)
  · exact decodePreNomVal_of_lt (by rw [toUInt8_toNat_lt (by omega)]; omega)
  · exact decodePreNomVal_of_lt (by rw [toUInt8_toNat_lt (by omega)]; omega)
  · exact decodePreNomVal_of_lt (by rw [toUInt8_toNat_lt (by omega)]; omega)
  · exact decodePreNomVal_of_lt (by rw [toUInt8_toNat_lt (by omega)]; omega)
  · exact decodePreNomVal_of_lt (by rw [toUInt8_toNat_lt (by omega)]; omega)
  · simp [decodePreNomVal]
  · simp [decodePreNomVal]

variable [ConsensusValSerial] in
omit [ConsensusParticipant] [ConsensusCommittee] in
theorem decodePreNomHint_encodeHintRow (S : List ℕ) (c : ℕ) (isFinal : Bool) (body : RowBody) :
    decodePreNomHint (encodeHintRow S c isFinal body) = none := by
  rcases encodeHintRow_cases S c isFinal body with
    ⟨idx, -, hlt, -, -, h⟩ | ⟨idx, ps, -, hlt, -, -, -, -, h⟩ | ⟨idx, -, hlt, -, -, h⟩ |
    ⟨idx, v, -, hlt, -, -, -, h⟩ | ⟨idx, late, payload, -, hlt, -, -, -, -, h⟩ |
    ⟨idx, rem, late, payload, -, hlt, -, -, -, hrem, -, h⟩ |
    ⟨idx, ps, -, hlt, -, -, -, h⟩ | ⟨late, -, h⟩ | ⟨ps, -, h⟩ <;> rw [h]
  · exact decodePreNomHint_of_lt (by rw [toUInt8_toNat_lt (by omega)]; omega)
  · exact decodePreNomHint_of_lt (by rw [toUInt8_toNat_lt (by omega)]; omega)
  · exact decodePreNomHint_of_lt (by rw [toUInt8_toNat_lt (by omega)]; omega)
  · exact decodePreNomHint_of_lt (by rw [toUInt8_toNat_lt (by omega)]; omega)
  · exact decodePreNomHint_of_lt (by rw [toUInt8_toNat_lt (by omega)]; omega)
  · exact decodePreNomHint_of_lt (by rw [toUInt8_toNat_lt (by omega)]; omega)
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

variable [ConsensusValSerial] in
omit [ConsensusCommittee] in
/-- Spec of `Fast.preNomStep`: either no change and no message, or participant `1` sets `preNomOut`
from `none` to `some u` and emits `encodePreNomVal u` or `encodePreNomHint k` with `hintOut[k]? = some u`. -/
theorem Fast.preNomStep_spec (nid : ℕ) (votes : List ConsensusVal) (F : Fast) :
    ((F.preNomStep nid votes).1 = F.preNomOut ∧ (F.preNomStep nid votes).2 = []) ∨
      ∃ u, nid = 1 ∧ F.vote = none ∧ F.preNomOut = none ∧ (F.preNomStep nid votes).1 = some u ∧
        ((F.preNomStep nid votes).2 = [encodePreNomVal u] ∨
          ∃ k, F.hintOut[k]? = some u ∧ (F.preNomStep nid votes).2 = [encodePreNomHint k]) :=
  .inl ⟨rfl, rfl⟩

end Das
