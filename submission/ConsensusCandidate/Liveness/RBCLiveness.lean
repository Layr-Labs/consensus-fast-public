import Consensus.Support.NetworkFairness
import ConsensusCandidate.Specs.RBCImpl

/-!
# Liveness of reliable broadcast

Liveness of Bracha's algorithm (`MvaImplWithRBC.withBracha`), following the structure of
`liveness/ReliableBroadcast.v`.

We consider a segmented trace `mJ` of an implementation `J` using the reliable broadcast
functionality, refined (with `MvaImplWithRBC.Sim`) by a segmented trace `m` of `J.withBracha` which
is a fair network trace (`FairNetworkTrace`). If every honest node has activated an instance `i`,
and either
1. the sender of `i` is honest and has broadcast a value in `i`, or
2. some honest node has delivered the value of `i`,
then within `3 * (bigStep + smallStep)` time steps, every honest node delivers the value of `i`
(`rbc_liveness`).

Unlike the Rocq development, we do not assume that honest nodes act as soon as they can: they only
send messages (and run Bracha's algorithm, see `MvaImplWithRBC.brachaSend`) at least once per
`smallStep`, and messages between honest nodes are delivered within `bigStep`. Hence each phase of
the algorithm (echo, ready, output) takes `bigStep + smallStep` time steps (`round`).
-/

open Byzantine Semantics

/-! ### Bracha nodes -/

private theorem foldl_inv {α β : Type*} {f : α → β → α} {P : α → Prop} (l : List β)
    (hf : ∀ a x, P a → P (f a x)) : ∀ a, P a → P (l.foldl f a) := by
  induction l with
  | nil => exact fun _ h => h
  | cons x l ih => exact fun a h => ih _ (hf a x h)

/-- If `I` is invariant, `Q` is stable, and processing `x0` establishes `Q` under `I`, then
processing a list containing `x0` establishes `Q`. -/
private theorem foldl_establish {α β : Type*} {f : α → β → α} {I Q : α → Prop} {x0 : β}
    (hI : ∀ a x, I a → I (f a x)) (hQ : ∀ a x, Q a → Q (f a x)) (hest : ∀ a, I a → Q (f a x0)) :
    ∀ (l : List β), x0 ∈ l → ∀ a, I a → Q (l.foldl f a) := by
  intro l
  induction l with
  | nil => intro h; cases h
  | cons x l ih =>
    intro hx a ha
    rw [List.foldl_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact foldl_inv l hQ _ (hest a ha)
    · exact ih hx _ (hI a x ha)


section BrachaNodeProps

variable [ConsensusParticipant] [ConsensusCommittee]

namespace BrachaNode

/-- `b'` extends `b`. -/
structure Grows (b b' : BrachaNode) : Prop where
  activated : b.activated ⊆ b'.activated
  received : b.received ⊆ b'.received
  sentMsgs : b.sentMsgs ⊆ b'.sentMsgs
  echoed : b.echoed ⊆ b'.echoed
  readied : b.readied ⊆ b'.readied
  outputs : b.outputs ⊆ b'.outputs

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem Grows.refl (b : BrachaNode) : b.Grows b :=
  ⟨List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _,
    List.Subset.refl _, List.Subset.refl _⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem Grows.trans {b b' b'' : BrachaNode} (h : b.Grows b') (h' : b'.Grows b'') : b.Grows b'' :=
  ⟨List.Subset.trans h.activated h'.activated, List.Subset.trans h.received h'.received,
    List.Subset.trans h.sentMsgs h'.sentMsgs, List.Subset.trans h.echoed h'.echoed,
    List.Subset.trans h.readied h'.readied, List.Subset.trans h.outputs h'.outputs⟩

/-- Local invariant of a node: what it has recorded doing, it has done. -/
structure NodeInv (b : BrachaNode) : Prop where
  init : ∀ i v, b.inputs.lookup i = some v → .init i v ∈ b.sentMsgs
  echo : ∀ i ∈ b.echoed, ∃ v, .echo i v ∈ b.sentMsgs
  ready : ∀ i ∈ b.readied, ∃ v, .ready i v ∈ b.sentMsgs
  output : ∀ i ∈ b.outputs, ∃ v, b.DeliveryEvidence i v

omit [ConsensusCommittee] in
theorem readiers_mono {b b' : BrachaNode} (h : b.received ⊆ b'.received) (i : RbcId)
    (v : ByteString) : b.readiers i v ⊆ b'.readiers i v := by
  intro n hn
  simp only [readiers, List.mem_filter, decide_eq_true_eq] at hn ⊢
  exact ⟨hn.1, h hn.2⟩

omit [ConsensusCommittee] in
theorem echoers_mono {b b' : BrachaNode} (h : b.received ⊆ b'.received) (i : RbcId)
    (v : ByteString) : b.echoers i v ⊆ b'.echoers i v := by
  intro n hn
  simp only [echoers, List.mem_filter, decide_eq_true_eq] at hn ⊢
  exact ⟨hn.1, h hn.2⟩

theorem NodeInv.receive {b : BrachaNode} (h : b.NodeInv) (src : ℕ) (m : BrachaMsg) :
    (b.receive src m).NodeInv where
  init := h.init
  echo := h.echo
  ready := h.ready
  output i hi := by
    obtain ⟨v, hv⟩ := h.output i hi
    refine ⟨v, hv.imp (fun hq => is_quorum_superset hq
      (readiers_mono (List.subset_cons_self _ _) i v)) fun he k hk => ?_⟩
    exact List.mem_cons_of_mem _ (he k hk)

/-- One step of the first stages of sending (`prepare`): the node grows, keeps its received
messages, keeps the messages to send, records the new messages to send as sent, and keeps its local
invariant. -/
structure StepOK (p p' : BrachaNode × List BrachaMsg) : Prop where
  grows : p.1.Grows p'.1
  received : p'.1.received = p.1.received
  out : p.2 ⊆ p'.2
  sent : ∀ m ∈ p'.1.sentMsgs, m ∈ p.1.sentMsgs ∨ m ∈ p'.2
  inv : p.1.NodeInv → p'.1.NodeInv

theorem StepOK.refl (p : BrachaNode × List BrachaMsg) : StepOK p p :=
  ⟨Grows.refl _, rfl, List.Subset.refl _, fun _ h => .inl h, id⟩

theorem StepOK.trans {p p' p'' : BrachaNode × List BrachaMsg} (h : StepOK p p')
    (h' : StepOK p' p'') : StepOK p p'' where
  grows := h.grows.trans h'.grows
  received := h'.received.trans h.received
  out := List.Subset.trans h.out h'.out
  sent m hm := by
    rcases h'.sent m hm with hm | hm
    · rcases h.sent m hm with hm | hm
      · exact .inl hm
      · exact .inr (h'.out hm)
    · exact .inr hm
  inv hi := h'.inv (h.inv hi)

theorem StepOK.foldl {β : Type*} {f : BrachaNode × List BrachaMsg → β → BrachaNode × List BrachaMsg}
    (hf : ∀ p x, StepOK p (f p x)) (l : List β) (p : BrachaNode × List BrachaMsg) :
    StepOK p (l.foldl f p) := by
  induction l generalizing p with
  | nil => exact StepOK.refl p
  | cons x l ih => exact (hf p x).trans (ih _)

theorem stepOK_broadcastStep (nid : ℕ) (p : BrachaNode × List BrachaMsg)
    (b : ByteString × ByteString) : StepOK p (broadcastStep nid p b) := by
  unfold broadcastStep
  split_ifs with hc
  · refine ⟨⟨fun _ h => h, fun _ h => h, List.subset_cons_self _ _, fun _ h => h, fun _ h => h,
      fun _ h => h⟩, rfl, List.subset_cons_self _ _, fun m hm => ?_, fun h => ⟨?_, ?_, ?_, ?_⟩⟩
    · rcases List.mem_cons.1 hm with rfl | hm
      · exact .inr List.mem_cons_self
      · exact .inl hm
    · intro i v hi
      by_cases he : i = (nid, b.1)
      · subst he
        simp only [Finmap.lookup_insert, Option.some.injEq] at hi
        subst hi
        exact List.mem_cons_self
      · rw [Finmap.lookup_insert_of_ne _ he] at hi
        exact List.mem_cons_of_mem _ (h.init i v hi)
    · intro i hi
      obtain ⟨v, hv⟩ := h.echo i hi
      exact ⟨v, List.mem_cons_of_mem _ hv⟩
    · intro i hi
      obtain ⟨v, hv⟩ := h.ready i hi
      exact ⟨v, List.mem_cons_of_mem _ hv⟩
    · exact h.output
  · exact StepOK.refl p

theorem stepOK_echoStep (p : BrachaNode × List BrachaMsg) (r : ℕ × BrachaMsg) :
    StepOK p (echoStep p r) := by
  obtain ⟨src, m⟩ := r
  cases m with
  | echo => exact StepOK.refl p
  | ready => exact StepOK.refl p
  | init i v =>
    simp only [echoStep]
    split_ifs with hc
    · refine ⟨⟨fun _ h => h, fun _ h => h, List.subset_cons_self _ _, List.subset_cons_self _ _,
        fun _ h => h, fun _ h => h⟩, rfl, List.subset_cons_self _ _, fun m hm => ?_,
        fun h => ⟨?_, ?_, ?_, h.output⟩⟩
      · rcases List.mem_cons.1 hm with rfl | hm
        · exact .inr List.mem_cons_self
        · exact .inl hm
      · exact fun i v hi => List.mem_cons_of_mem _ (h.init i v hi)
      · intro i' hi'
        rcases List.mem_cons.1 hi' with rfl | hi'
        · exact ⟨v, List.mem_cons_self⟩
        · obtain ⟨v', hv'⟩ := h.echo i' hi'
          exact ⟨v', List.mem_cons_of_mem _ hv'⟩
      · intro i' hi'
        obtain ⟨v', hv'⟩ := h.ready i' hi'
        exact ⟨v', List.mem_cons_of_mem _ hv'⟩
    · exact StepOK.refl p

theorem stepOK_readyFor (p : BrachaNode × List BrachaMsg) (i : RbcId) (v : ByteString) :
    StepOK p (readyFor p i v) := by
  unfold readyFor
  split_ifs with hc
  · refine ⟨⟨fun _ h => h, fun _ h => h, List.subset_cons_self _ _, fun _ h => h,
      List.subset_cons_self _ _, fun _ h => h⟩, rfl, List.subset_cons_self _ _, fun m hm => ?_,
      fun h => ⟨?_, ?_, ?_, h.output⟩⟩
    · rcases List.mem_cons.1 hm with rfl | hm
      · exact .inr List.mem_cons_self
      · exact .inl hm
    · exact fun i v hi => List.mem_cons_of_mem _ (h.init i v hi)
    · intro i' hi'
      obtain ⟨v', hv'⟩ := h.echo i' hi'
      exact ⟨v', List.mem_cons_of_mem _ hv'⟩
    · intro i' hi'
      rcases List.mem_cons.1 hi' with rfl | hi'
      · exact ⟨v, List.mem_cons_self⟩
      · obtain ⟨v', hv'⟩ := h.ready i' hi'
        exact ⟨v', List.mem_cons_of_mem _ hv'⟩
  · exact StepOK.refl p

theorem stepOK_readyStep (p : BrachaNode × List BrachaMsg) (r : ℕ × BrachaMsg) :
    StepOK p (readyStep p r) := by
  obtain ⟨src, m⟩ := r
  cases m with
  | init => exact StepOK.refl p
  | echo i v => exact stepOK_readyFor p i v
  | ready i v => exact stepOK_readyFor p i v

theorem stepOK_echoStepIn (R : List (ℕ × BrachaMsg)) (p : BrachaNode × List BrachaMsg)
    (r : ℕ × BrachaMsg) : StepOK p (echoStepIn R p r) := by
  unfold echoStepIn
  split_ifs
  · exact stepOK_echoStep p r
  · exact StepOK.refl p

/-- Sending `Ready(i, v)`. -/
theorem stepOK_sendReady (p : BrachaNode × List BrachaMsg) (i : RbcId) (v : ByteString) :
    StepOK p ({ p.1 with readied := i :: p.1.readied, sentMsgs := .ready i v :: p.1.sentMsgs },
      .ready i v :: p.2) := by
  refine ⟨⟨fun _ h => h, fun _ h => h, List.subset_cons_self _ _, fun _ h => h,
    List.subset_cons_self _ _, fun _ h => h⟩, rfl, List.subset_cons_self _ _, fun m hm => ?_,
    fun h => ⟨?_, ?_, ?_, h.output⟩⟩
  · rcases List.mem_cons.1 hm with rfl | hm
    · exact .inr List.mem_cons_self
    · exact .inl hm
  · exact fun i v hi => List.mem_cons_of_mem _ (h.init i v hi)
  · intro i' hi'
    obtain ⟨v', hv'⟩ := h.echo i' hi'
    exact ⟨v', List.mem_cons_of_mem _ hv'⟩
  · intro i' hi'
    rcases List.mem_cons.1 hi' with rfl | hi'
    · exact ⟨v, List.mem_cons_self⟩
    · obtain ⟨v', hv'⟩ := h.ready i' hi'
      exact ⟨v', List.mem_cons_of_mem _ hv'⟩

/-- The scan of `prepare` that sends `Ready`, whatever list it searches the senders in. -/
theorem stepOK_readyScanP (L : List (ℕ × BrachaMsg)) (done : List RbcId)
    (fail : List (RbcId × ByteString)) (acc : List (ℕ × BrachaMsg))
    (p : BrachaNode × List BrachaMsg) (l : List (ℕ × BrachaMsg)) :
    StepOK p (readyScanP L done fail acc p l).1 := by
  induction l generalizing done fail acc p with
  | nil => exact StepOK.refl p
  | cons r l ih =>
    obtain ⟨src, m⟩ := r
    cases m with
    | init i v => rw [readyScanP]; exact ih _ _ _ _
    | echo i v | ready i v =>
      rw [readyScanP]
      dsimp only
      split_ifs
      · exact ih _ _ _ _
      · exact ih _ _ _ _
      · exact ih _ _ _ _
      · exact (stepOK_sendReady p i v).trans (ih _ _ _ _)
      · exact ih _ _ _ _

/-- Changing the pending lists only. -/
theorem stepOK_pend (p : BrachaNode × List BrachaMsg) (E R : List (ℕ × BrachaMsg)) :
    StepOK p ({ p.1 with pendE := E, pendR := R }, p.2) :=
  ⟨⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩, rfl,
    List.Subset.refl _, fun _ h => .inl h, fun h => ⟨h.init, h.echo, h.ready, h.output⟩⟩

theorem stepOK_prepare (b : BrachaNode) (nid : ℕ) (acts : List RbcId)
    (bs : List (ByteString × ByteString)) : StepOK (b, []) (b.prepare nid acts bs) := by
  have h0 : StepOK (b, []) ({ b with activated := acts ++ b.activated }, []) :=
    ⟨⟨List.subset_append_right _ _, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h,
      fun _ h => h⟩, rfl, List.Subset.refl _, fun _ h => .inl h,
      fun h => ⟨h.init, h.echo, h.ready, h.output⟩⟩
  simp only [prepare, echoScanP_fst]
  exact (((h0.trans (StepOK.foldl (stepOK_broadcastStep nid) _ _)).trans
    (StepOK.foldl (stepOK_echoStepIn _) _ _)).trans (stepOK_readyScanP _ _ _ _ _ _)).trans
    (stepOK_pend _ _ _)

theorem collectOutputs_received (b : BrachaNode) : b.collectOutputs.1.received = b.received := by
  rw [b.collectOutputs_spec.1]

theorem collectOutputs_grows (b : BrachaNode) : b.Grows b.collectOutputs.1 := by
  rw [b.collectOutputs_spec.1]
  exact ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h,
    List.subset_append_right _ _⟩

theorem NodeInv.collectOutputs {b : BrachaNode} (h : b.NodeInv) (hp : b.PendOk) :
    b.collectOutputs.1.NodeInv := by
  obtain ⟨hX, -⟩ := b.collectOutputs_spec
  have hjust := collectOutputs_evidence hp
  rw [hX]
  refine ⟨h.init, h.echo, h.ready, fun i hi => ?_⟩
  rcases List.mem_append.1 hi with hi | hi
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hi
    exact ⟨o.2, (hjust o ho).2⟩
  · exact h.output i hi

/-! #### Effects of sending -/

/-- When sending, a node echoes the `Init` it has received in an activated instance. -/
theorem prepare_echoed {b : BrachaNode} {nid : ℕ} {acts : List RbcId}
    {bs : List (ByteString × ByteString)} {i : RbcId} {v : ByteString} (hpend : b.PendOk)
    (hact : i ∈ b.activated) (hr : (i.1, .init i v) ∈ b.received) :
    i ∈ (b.prepare nid acts bs).1.echoed := by
  have h2 := StepOK.foldl (stepOK_broadcastStep nid) bs
    ({ b with activated := acts ++ b.activated }, [])
  simp only [prepare_eq hpend]
  rw [hpend.echo_fold _ h2.grows.echoed]
  refine (StepOK.foldl stepOK_readyStep _ _).grows.echoed ?_
  refine foldl_establish (I := fun a => i ∈ a.1.activated) (Q := fun a => i ∈ a.1.echoed)
    (x0 := (i.1, .init i v)) (fun a x ha => (stepOK_echoStep a x).grows.activated ha)
    (fun a x ha => (stepOK_echoStep a x).grows.echoed ha) ?_ _ ?_ _ ?_
  · intro a ha
    simp only [echoStep]
    split_ifs with hc
    · exact List.mem_cons_self
    · simp only [true_and, not_and, not_not] at hc
      exact hc ha
  · exact hr
  · exact h2.grows.activated (List.mem_append_right _ hact)

/-- When sending, a node sends `Ready` in an activated instance in which it has received `Echo`
from a quorum, or `Ready` from a weak quorum. -/
theorem prepare_readied {b : BrachaNode} {nid : ℕ} {acts : List RbcId}
    {bs : List (ByteString × ByteString)} {i : RbcId} {v : ByteString} {src : ℕ}
    (hpend : b.PendOk) (hact : i ∈ b.activated)
    (hr : ((src, .echo i v) ∈ b.received ∧ IsQuorum (b.echoers i v)) ∨
      ((src, .ready i v) ∈ b.received ∧ IsWeakQuorum (b.readiers i v))) :
    i ∈ (b.prepare nid acts bs).1.readied := by
  have h3 := (StepOK.foldl (stepOK_broadcastStep nid) bs
    ({ b with activated := acts ++ b.activated }, [])).trans
    (StepOK.foldl (stepOK_echoStepIn b.received) b.pendE _)
  have hest : ∀ a : BrachaNode × List BrachaMsg, i ∈ a.1.activated ∧ a.1.received = b.received →
      i ∈ (readyFor a i v).1.readied := by
    rintro a ⟨ha, harec⟩
    unfold readyFor
    split_ifs with hc
    · exact List.mem_cons_self
    · have he : a.1.echoers i v = b.echoers i v := by simp only [echoers, harec]
      have hrd : a.1.readiers i v = b.readiers i v := by simp only [readiers, harec]
      simp only [CanReady, he, hrd, not_and] at hc
      by_contra hn
      exact hc ha hn (hr.elim (fun h => .inl h.2) (fun h => .inr h.2))
  simp only [prepare_eq hpend]
  rw [hpend.ready_fold _ h3.grows.readied]
  have hI : ∀ (a : BrachaNode × List BrachaMsg) x,
      i ∈ a.1.activated ∧ a.1.received = b.received →
      i ∈ (readyStep a x).1.activated ∧ (readyStep a x).1.received = b.received :=
    fun a x ha => ⟨(stepOK_readyStep a x).grows.activated ha.1,
      (stepOK_readyStep a x).received.trans ha.2⟩
  have hQ : ∀ (a : BrachaNode × List BrachaMsg) x, i ∈ a.1.readied →
      i ∈ (readyStep a x).1.readied := fun a x ha => (stepOK_readyStep a x).grows.readied ha
  have hstart := And.intro (h3.grows.activated (List.mem_append_right _ hact)) h3.received
  rcases hr with ⟨hr, -⟩ | ⟨hr, -⟩
  · exact foldl_establish (x0 := (src, BrachaMsg.echo i v)) hI hQ (fun a ha => hest a ha) _
      hr _ hstart
  · exact foldl_establish (x0 := (src, BrachaMsg.ready i v)) hI hQ (fun a ha => hest a ha) _
      hr _ hstart

/-- When sending, a node outputs in an activated instance in which it has received `Ready` from a
quorum. -/
theorem collectOutputs_outputs {b : BrachaNode} {i : RbcId} {v : ByteString} {src : ℕ}
    (hpend : b.PendOk) (hact : i ∈ b.activated) (hr : (src, .ready i v) ∈ b.received)
    (hq : IsQuorum (b.readiers i v)) : i ∈ b.collectOutputs.1.outputs := by
  simp only [collectOutputs_eq hpend]
  rw [hpend.output_fold (b, []) (List.Subset.refl _)]
  have hstep : ∀ (a : BrachaNode × List (RbcId × ByteString)) x,
      a.1.Grows (outputStep a x).1 ∧ (outputStep a x).1.received = a.1.received := by
    rintro a ⟨s, m⟩
    cases m with
    | echo i' v' | ready i' v' =>
      simp only [outputStep]
      split_ifs
      · exact ⟨⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h,
          List.subset_cons_self _ _⟩, rfl⟩
      · exact ⟨Grows.refl _, rfl⟩
    | _ => exact ⟨Grows.refl _, rfl⟩
  refine foldl_establish (I := fun a => i ∈ a.1.activated ∧ a.1.received = b.received)
    (Q := fun a => i ∈ a.1.outputs) (x0 := (src, .ready i v))
    (fun a x ha => ⟨(hstep a x).1.activated ha.1, (hstep a x).2.trans ha.2⟩)
    (fun a x ha => (hstep a x).1.outputs ha) ?_ _ hr (b, []) ⟨hact, rfl⟩
  rintro a ⟨ha, harec⟩
  simp only [outputStep]
  split_ifs with hc
  · exact List.mem_cons_self
  · have hrd : a.1.readiers i v = b.readiers i v := by simp only [readiers, harec]
    simp only [CanOutput, not_and] at hc
    by_contra hn
    exact hc ha hn (.inl (hrd ▸ hq))

end BrachaNode

end BrachaNodeProps

/-! ### Segmented traces -/

section SgtHelpers

variable {State State' : Type*} {sem : Semantics State} {P : ProbSemantics sem}
  {m : ℕ → List (Dist State)}

/-- Every state of a segmented trace has a related state in a refined trace. -/
theorem always_of_sgt_refinement {m2 : ℕ → List (Dist State')} {R : State → State' → Prop}
    (href : SgtRefinement m m2 R) : Always m fun s => ∃ s2, R s s2 := by
  intro k i e he e' he'
  rw [segmentTraceSubtree, segmentTraceConcatRangeStart, segmentTraceConcatRangeStart,
    Nat.add_zero, he, List.mem_singleton] at he'
  subst he'
  have h := sgt_refine_extract href k i (i + 1)
  rw [he, List.forall₂_cons_left_iff] at h
  obtain ⟨e2, -, hr, -, -⟩ := h
  exact ⟨rfl, e2.1, hr.1⟩

/-- A property that always holds can be assumed at both ends of an eventual guarantee. -/
theorem bounded_eventual_with_always (sgt : SegmentTrace P m) {Q : State → Prop}
    {A : State → State → Prop} {t : ℕ} (hQ : Always m Q) (hA : BoundedEventual m A t) :
    BoundedEventual m (fun s s' => Q s ∧ Q s' ∧ A s s') t := by
  have h1 := bounded_eventual_bounded_eventual sgt
    (C := fun s s' => Q s ∧ A s s') (fun s s' s'' _ _ _ h1 h2 => by
      obtain ⟨rfl, hq⟩ := h1
      exact ⟨hq, h2⟩) hQ hA
  have h2 := bounded_eventual_bounded_eventual sgt
    (C := fun s s' => Q s ∧ Q s' ∧ A s s') (fun s s' s'' _ _ _ h1 h2 => by
      obtain ⟨rfl, hq⟩ := h2
      exact ⟨h1.1, hq, h1.2⟩) h1 hQ
  rwa [Nat.zero_add, Nat.add_zero] at h2

end SgtHelpers

/-! ### States of `J.withBracha` -/

namespace MvaImplWithRBC

section WithBracha

variable [ConsensusInputConfig] [ConsensusParticipant] [ConsensusNodeAssump] [ConsensusCommittee]
  [AsksConfig] {J : MvaImplWithRBC}

/-- The state of node `n` in Bracha's algorithm. -/
abbrev bnode (st : J.withBracha.State) (n : ℕ) : BrachaNode := (J.withBracha.node st n).2

variable (J) in
/-- The first stages of sending in `brachaSend`. -/
def sendPrep (nid : ℕ) (s : J.NodeState × BrachaNode) : BrachaNode × List BrachaMsg :=
  s.2.prepare nid (J.rbcActivate nid s.1).2 (J.rbcBroadcast nid (J.rbcActivate nid s.1).1).2

omit [ConsensusNodeAssump] [AsksConfig] in
theorem bnode_doSend_self (nid : ℕ) (st : J.withBracha.State) :
    bnode (J.withBracha.doSend nid st) nid =
      (J.sendPrep nid (J.withBracha.node st nid)).1.collectOutputs.1 := by
  simp only [bnode, MvaImpl.node_doSend]
  rfl

omit [ConsensusNodeAssump] [AsksConfig] in
theorem bnode_doSend_ne {nid n : ℕ} (st : J.withBracha.State) (h : n ≠ nid) :
    bnode (J.withBracha.doSend nid st) n = bnode st n := by
  simp only [bnode, MvaImpl.node_doSend, h, ↓reduceIte]

omit [ConsensusNodeAssump] [AsksConfig] in
theorem sent_doSend {nid : ℕ} {st : J.withBracha.State} {m : BrachaMsg}
    (h : m ∈ (J.sendPrep nid (J.withBracha.node st nid)).2) :
    (nid, rbcFrame m) ∈ (J.withBracha.doSend nid st).sent :=
  List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_right _ (List.mem_map_of_mem h)))

omit [ConsensusNodeAssump] [AsksConfig] in
theorem bnode_doDeliver (nid : ℕ) (msg : Message) (st : J.withBracha.State) (n : ℕ) :
    bnode (J.withBracha.doDeliver nid msg st) n =
      if n = nid then
        (match rbcPayload msg.2 with
          | some m => (bnode st nid).receive msg.1 m
          | none => bnode st nid)
      else bnode st n := by
  simp only [bnode, MvaImpl.node_doDeliver]
  split_ifs
  · simp only [withBracha, brachaHandleMsg]
    rcases rbcPayload msg.2 with _ | m <;> rcases protoPayload msg.2 with _ | q <;> rfl
  · rfl

omit [ConsensusNodeAssump] [AsksConfig] in
private theorem bnode_frame {st st' : J.withBracha.State} {nid : ℕ}
    {s : J.NodeState × BrachaNode}
    (h : ∀ n, J.withBracha.node st' n = if n = nid then s else J.withBracha.node st n)
    (hs : s.2 = bnode st nid) (n : ℕ) : bnode st' n = bnode st n := by
  simp only [bnode, h]
  split_ifs with hn
  · rw [hn]
    exact hs
  · rfl

open Byzantine in
/-- The steps of `J.withBracha`, from the point of view of Bracha's algorithm: steps that do not
touch it, deliveries, and sends. -/
theorem step_cases {st st' : J.withBracha.State} (h : J.withBracha.sem.step st st') :
    ((∀ n, bnode st' n = bnode st n) ∧ st.sent ⊆ st'.sent ∧ st'.delivered = st.delivered) ∨
    (∃ nid msg, st' = J.withBracha.doDeliver nid msg st) ∨
    (∃ nid, nodeIsByz nid = false ∧ st' = J.withBracha.doSend nid st) := by
  cases h with
  | @addValidVote nid v _ =>
    exact .inl ⟨bnode_frame (J.withBracha.node_doAddValidVote nid v st) rfl,
      List.Subset.refl _, rfl⟩
  | @propose nid v _ =>
    exact .inl ⟨bnode_frame (J.withBracha.node_doPropose nid v st) rfl, List.Subset.refl _, rfl⟩
  | @«return» nid _ _ =>
    exact .inl ⟨bnode_frame (J.withBracha.node_doReturn nid st) rfl, List.Subset.refl _, rfl⟩
  | ofLocal h he =>
    cases h with
    | deliver =>
      rw [List.mem_singleton.1 he]
      exact .inr (.inl ⟨_, _, rfl⟩)
    | @send nid _ _ h2 =>
      rw [List.mem_singleton.1 he]
      exact .inr (.inr ⟨nid, h2, rfl⟩)
    | @localStep nid _ =>
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
      obtain ⟨e1, -, rfl⟩ := List.mem_map.1 he0
      exact .inl ⟨bnode_frame (J.withBracha.node_doLocalStep nid _ st) rfl, List.Subset.refl _,
        rfl⟩
    | @asksActivate nid =>
      rw [List.mem_singleton.1 he]
      exact .inl ⟨bnode_frame (J.withBracha.node_doAsksActivate nid st) rfl,
        List.Subset.refl _, rfl⟩
    | @asksDeal nid =>
      rw [List.mem_singleton.1 he]
      exact .inl ⟨bnode_frame (J.withBracha.node_doAsksDeal nid st) rfl, List.Subset.refl _, rfl⟩
    | @asksReconstruct nid =>
      rw [List.mem_singleton.1 he]
      exact .inl ⟨bnode_frame (J.withBracha.node_doAsksReconstruct nid st) rfl,
        List.Subset.refl _, rfl⟩
    | @asksCallEval nid =>
      rw [List.mem_singleton.1 he]
      exact .inl ⟨bnode_frame (J.withBracha.node_doAsksCallEval nid st) rfl,
        List.Subset.refl _, rfl⟩
    | @crhCallEval nid =>
      rw [List.mem_singleton.1 he]
      exact .inl ⟨bnode_frame (J.withBracha.node_doCrhCallEval nid st) rfl,
        List.Subset.refl _, rfl⟩
    | @asksDelivDeal nid d =>
      rw [List.mem_singleton.1 he]
      exact .inl ⟨bnode_frame (J.withBracha.node_doAsksDelivDeal nid d st) rfl,
        List.Subset.refl _, rfl⟩
    | @asksDelivEval nid e v =>
      rw [List.mem_singleton.1 he]
      exact .inl ⟨bnode_frame (J.withBracha.node_doAsksDelivEval nid e v st) rfl,
        List.Subset.refl _, rfl⟩
    | @crhDelivEval nid str hh =>
      rw [List.mem_singleton.1 he]
      exact .inl ⟨bnode_frame (J.withBracha.node_doCrhDelivEval nid str hh st) rfl,
        List.Subset.refl _, rfl⟩
    | byzSend =>
      rw [List.mem_singleton.1 he]
      exact .inl ⟨fun _ => rfl, List.subset_cons_self _ _, rfl⟩
    | asksAdversary =>
      obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
      exact .inl ⟨fun _ => rfl, List.Subset.refl _, rfl⟩
    | crhByzCall =>
      rw [List.mem_singleton.1 he]
      exact .inl ⟨fun _ => rfl, List.Subset.refl _, rfl⟩
    | crhFix =>
      rw [List.mem_singleton.1 he]
      exact .inl ⟨fun _ => rfl, List.Subset.refl _, rfl⟩
    | pollReturn =>
      rw [List.mem_singleton.1 he]
      exact .inl ⟨fun _ => rfl, List.Subset.refl _, rfl⟩

open Byzantine in
/-- Along steps, the states of Bracha's algorithm grow, and sent messages are kept. -/
theorem step_grows {st st' : J.withBracha.State} (h : J.withBracha.sem.step st st') :
    (∀ n, (bnode st n).Grows (bnode st' n)) ∧ st.sent ⊆ st'.sent := by
  rcases step_cases h with ⟨hn, hs, -⟩ | ⟨nid, msg, rfl⟩ | ⟨nid, -, rfl⟩
  · exact ⟨fun n => hn n ▸ BrachaNode.Grows.refl _, hs⟩
  · refine ⟨fun n => ?_, List.Subset.refl _⟩
    rw [bnode_doDeliver]
    split_ifs with hn
    · subst hn
      split
      · exact ⟨fun _ h => h, List.subset_cons_self _ _, fun _ h => h, fun _ h => h, fun _ h => h,
          fun _ h => h⟩
      · exact BrachaNode.Grows.refl _
    · exact BrachaNode.Grows.refl _
  · refine ⟨fun n => ?_, List.subset_append_right _ _⟩
    by_cases hn : n = nid
    · subst hn
      rw [bnode_doSend_self]
      exact (BrachaNode.stepOK_prepare _ _ _ _).grows.trans (BrachaNode.collectOutputs_grows _)
    · rw [bnode_doSend_ne _ hn]
      exact BrachaNode.Grows.refl _

theorem reach_grows {st st' : J.withBracha.State} (h : J.withBracha.sem.Reachable st st') :
    (∀ n, (bnode st n).Grows (bnode st' n)) ∧ st.sent ⊆ st'.sent := by
  induction h with
  | refl => exact ⟨fun _ => BrachaNode.Grows.refl _, List.Subset.refl _⟩
  | tail _ hstep ih =>
    obtain ⟨h1, h2⟩ := step_grows hstep
    exact ⟨fun n => (ih.1 n).trans (h1 n), List.Subset.trans ih.2 h2⟩

open Byzantine in
/-- The invariant of the states of `J.withBracha` used in liveness proofs. -/
structure WInv (st : J.withBracha.State) : Prop where
  node : ∀ n, (bnode st n).NodeInv
  sent : ∀ n, nodeIsByz n = false → ∀ m ∈ (bnode st n).sentMsgs, (n, rbcFrame m) ∈ st.sent
  recv : ∀ n msg m, (n, msg) ∈ st.delivered → rbcPayload msg.2 = some m →
    (msg.1, m) ∈ (bnode st n).received
  pend : ∀ n, (bnode st n).PendOk

theorem wInv_of_valid {st : J.withBracha.State} (h : J.withBracha.sem.ValidState st) :
    WInv st := by
  induction h with
  | init =>
    refine ⟨fun n => ⟨?_, ?_, ?_, ?_⟩, fun n _ m hm => ?_, fun n msg m hm => ?_,
      fun n => ?_⟩ <;>
      first
      | exact BrachaNode.pendOk_init
      | simp_all [bnode, MvaImpl.node, MvaImpl.init, withBracha, BrachaNode.init, MvaImpl.sem]
  | @step st st' _ hstep ih =>
    have hgrow := (step_grows hstep).1
    rcases step_cases hstep with ⟨hn, hs, hd⟩ | ⟨nid, msg, rfl⟩ | ⟨nid, hnid, rfl⟩
    · refine ⟨fun n => hn n ▸ ih.node n, fun n hb m hm => hs (ih.sent n hb m ?_),
        fun n msg m hm hp => ?_, fun n => hn n ▸ ih.pend n⟩
      · rwa [hn n] at hm
      · rw [hn n]
        exact ih.recv n msg m (hd ▸ hm) hp
    · have hsm : ∀ n, (bnode (J.withBracha.doDeliver nid msg st) n).sentMsgs =
          (bnode st n).sentMsgs := by
        intro n
        rw [bnode_doDeliver]
        split_ifs with hn
        · subst hn
          split <;> rfl
        · rfl
      refine ⟨fun n => ?_, fun n hb m hm => ih.sent n hb m (hsm n ▸ hm),
        fun n msg' m hm hp => ?_, fun n => ?_⟩
      · rw [bnode_doDeliver]
        split_ifs
        · split
          · exact (ih.node nid).receive _ _
          · exact ih.node nid
        · exact ih.node n
      · rcases List.mem_cons.1 hm with he | hm
        · cases he
          rw [bnode_doDeliver, ite_eq_left rfl, hp]
          exact List.mem_cons_self
        · exact (hgrow n).received (ih.recv n msg' m hm hp)
      · rw [bnode_doDeliver]
        split_ifs
        · split
          · exact (ih.pend nid).receive _ _
          · exact ih.pend nid
        · exact ih.pend n
    · have hstep' := BrachaNode.stepOK_prepare (bnode st nid) nid
        (J.rbcActivate nid (J.withBracha.node st nid).1).2
        (J.rbcBroadcast nid (J.rbcActivate nid (J.withBracha.node st nid).1).1).2
      refine ⟨fun n => ?_, fun n hb m hm => ?_, fun n msg m hm hp => ?_, fun n => ?_⟩
      · by_cases hn : n = nid
        · subst hn
          rw [bnode_doSend_self]
          exact (hstep'.inv (ih.node n)).collectOutputs ((ih.pend n).prepare _ _ _)
        · rw [bnode_doSend_ne _ hn]
          exact ih.node n
      · by_cases hn : n = nid
        · subst hn
          rw [bnode_doSend_self, (BrachaNode.collectOutputs_spec _).1] at hm
          rcases hstep'.sent m hm with hm | hm
          · exact List.mem_append_right _ (ih.sent n hb m hm)
          · exact sent_doSend hm
        · rw [bnode_doSend_ne _ hn] at hm
          exact List.mem_append_right _ (ih.sent n hb m hm)
      · exact (hgrow n).received (ih.recv n msg m hm hp)
      · by_cases hn : n = nid
        · subst hn
          rw [bnode_doSend_self]
          exact ((ih.pend n).prepare _ _ _).collectOutputs
        · rw [bnode_doSend_ne _ hn]
          exact ih.pend n

end WithBracha

end MvaImplWithRBC

/-! ### Liveness -/

namespace MvaImplWithRBC

section Liveness

open Byzantine

variable [ConsensusInputConfig] [ConsensusParticipant] [ConsensusNodeAssump] [ConsensusCommittee]
  [ConsensusAssump] [AsksConfig] {J : MvaImplWithRBC} {m : ℕ → List (Dist J.withBracha.State)}
  {bigStep smallStep : ℕ}

/-- Every honest node has activated instance `i` (in Bracha's algorithm). -/
def Activated (st : J.withBracha.State) (i : RbcId) : Prop :=
  ∀ n, n ∈ participants → nodeIsByz n = false → i ∈ (bnode st n).activated

omit [ConsensusAssump] in
theorem Activated.reach {st st' : J.withBracha.State} {i : RbcId} (h : Activated st i)
    (hr : J.withBracha.sem.Reachable st st') : Activated st' i :=
  fun n h1 h2 => ((reach_grows hr).1 n).activated (h n h1 h2)

omit [ConsensusAssump] in
/-- Within `bigStep + smallStep`, each honest node `n` sends (at `t`) after receiving all the
messages of Bracha's algorithm sent by honest nodes at the start. -/
theorem round (hfair : FairNetworkTrace J.withBracha m bigStep smallStep) :
    BoundedEventual m (fun s s'' => ∀ n, n ∈ participants → nodeIsByz n = false →
      ∃ t, J.withBracha.sem.Reachable s t ∧
        J.withBracha.sem.Reachable (J.withBracha.doSend n t) s'' ∧
        ∀ src, src ∈ participants → nodeIsByz src = false →
          ∀ msg ∈ (bnode s src).sentMsgs, (src, msg) ∈ (bnode t n).received)
      (bigStep + smallStep) := by
  have hsend : BoundedEventual m (fun s s' => ∀ n, n ∈ participants ∧ nodeIsByz n = false →
      s.sendCountOf n < s'.sendCountOf n) smallStep :=
    (bounded_eventual_forall_with_cond
      (A := fun n (s s' : J.withBracha.State) => s.sendCountOf n < s'.sendCountOf n)
      (F := fun n => n ∈ participants ∧ nodeIsByz n = false)).1
      fun n hn => hfair.progress .send n hn.1 hn.2
  refine bounded_eventual_bounded_eventual hfair.sgt ?_ hfair.delivery hsend
  intro s s' s'' hval hr1 hr2 hdel hcnt n hn1 hn2
  obtain ⟨t, ht, -, -, ht'⟩ :=
    J.withBracha.exists_send_of_sendCountOf_lt hr2 (hcnt n ⟨hn1, hn2⟩)
  refine ⟨t, hr1.trans ht, ht', fun src hs1 hs2 msg hmsg => ?_⟩
  have hd := hdel _ ((wInv_of_valid hval).sent src hs2 msg hmsg) hs1 hs2 n hn1 hn2
  exact ((reach_grows ht).1 n).received
    ((wInv_of_valid (valid_reach_valid hval hr1)).recv n _ msg hd (rbcPayload_rbcFrame msg))

/-- The states of the trace are related to states of `J`. -/
abbrev SimOK (s : J.withBracha.State) : Prop := ∃ sJ : J.State, Sim s sJ

omit [ConsensusAssump] in
/-- Echo: if the sender of `i` is honest and has broadcast `v`, then every honest node echoes `v`
within `bigStep + smallStep`. -/
theorem phase_echo (hfair : FairNetworkTrace J.withBracha m bigStep smallStep)
    (hsim : Always m SimOK) :
    BoundedEventual m (fun s s'' => ∀ i v, Activated s i → i.1 ∈ participants →
      nodeIsByz i.1 = false → .init i v ∈ (bnode s i.1).sentMsgs →
      ∀ n, n ∈ participants → nodeIsByz n = false → .echo i v ∈ (bnode s'' n).sentMsgs)
      (bigStep + smallStep) := by
  refine bounded_eventual_imp hfair.sgt ?_
    (bounded_eventual_with_always hfair.sgt hsim (round hfair))
  rintro s s'' hval hreach ⟨-, ⟨sJ, hS⟩, hround⟩ i v hact hi1 hi2 hinit n hn1 hn2
  obtain ⟨t, hst, hts, hrecv⟩ := hround n hn1 hn2
  have hech : i ∈ (bnode s'' n).echoed := by
    refine ((reach_grows hts).1 n).echoed ?_
    rw [bnode_doSend_self]
    exact (BrachaNode.collectOutputs_grows _).echoed
      (BrachaNode.prepare_echoed ((wInv_of_valid (valid_reach_valid hval hst)).pend n)
        (hact.reach hst n hn1 hn2) (hrecv _ hi1 hi2 _ hinit))
  obtain ⟨v', hv'⟩ := ((wInv_of_valid (valid_reach_valid hval hreach)).node n).echo i hech
  have hj := hS.bracha.inv.sent n _ hn2 hv'
  simp only [BrachaNode.Justified] at hj
  have h1 := hS.bracha.inv.sent _ _ hi2 ((hS.bracha.inv.recv n _ _ hn2 hj.1).2 hi2)
  have h2 := hS.bracha.inv.sent _ _ hi2 (((reach_grows hreach).1 i.1).sentMsgs hinit)
  simp only [BrachaNode.Justified] at h1 h2
  rw [h1.2, Option.some.injEq] at h2
  rwa [h2.2] at hv'

/-- The step of `phase_ready` from the round of `s` to `s''`. -/
theorem ready_of_echo_round {s s'' : J.withBracha.State} (hval : J.withBracha.sem.ValidState s)
    (hreach : J.withBracha.sem.Reachable s s'') {sJ : J.State} (hS : Sim s'' sJ)
    (hround : ∀ n, n ∈ participants → nodeIsByz n = false →
      ∃ t, J.withBracha.sem.Reachable s t ∧
        J.withBracha.sem.Reachable (J.withBracha.doSend n t) s'' ∧
        ∀ src, src ∈ participants → nodeIsByz src = false →
          ∀ msg ∈ (bnode s src).sentMsgs, (src, msg) ∈ (bnode t n).received)
    {i : RbcId} {v : ByteString} (hact : Activated s i)
    (hecho : ∀ k, k ∈ participants → nodeIsByz k = false → .echo i v ∈ (bnode s k).sentMsgs)
    (n : ℕ) (hn1 : n ∈ participants) (hn2 : nodeIsByz n = false) :
    .ready i v ∈ (bnode s'' n).sentMsgs := by
  obtain ⟨t, hst, hts, hrecv⟩ := hround n hn1 hn2
  have hhon : ∀ k ∈ honestSet, k ∈ participants ∧ nodeIsByz k = false := fun k hk =>
    ⟨((honest_set_correct k).1 hk).1, (node_is_byz_false k).2 ((honest_set_correct k).1 hk).2⟩
  have hq : IsQuorum ((bnode t n).echoers i v) := by
    refine is_quorum_superset honest_set_quorum fun k hk => ?_
    simp only [BrachaNode.echoers, List.mem_filter, decide_eq_true_eq]
    exact ⟨(hhon k hk).1,
      hrecv k (hhon k hk).1 (hhon k hk).2 _ (hecho k (hhon k hk).1 (hhon k hk).2)⟩
  obtain ⟨k0, hk0⟩ := honest_set_nonempty
  have hrd : i ∈ (bnode s'' n).readied := by
    refine ((reach_grows hts).1 n).readied ?_
    rw [bnode_doSend_self]
    exact (BrachaNode.collectOutputs_grows _).readied
      (BrachaNode.prepare_readied (src := k0)
        ((wInv_of_valid (valid_reach_valid hval hst)).pend n) (hact.reach hst n hn1 hn2)
        (.inl ⟨hrecv k0 (hhon k0 hk0).1 (hhon k0 hk0).2 _
          (hecho k0 (hhon k0 hk0).1 (hhon k0 hk0).2), hq⟩))
  obtain ⟨v', hv'⟩ := ((wInv_of_valid (valid_reach_valid hval hreach)).node n).ready i hrd
  have hj := hS.bracha.inv.sent n _ hn2 hv'
  simp only [BrachaNode.Justified] at hj
  obtain ⟨q, hq', he⟩ := hj
  obtain ⟨k, hkq, hkH, hkhon⟩ := quorum_overlap_exists_honest hq' honest_set_quorum
  have hkb : nodeIsByz k = false := (node_is_byz_false k).2 hkhon
  have hjk := hS.bracha.inv.sent k _ hkb
    (((reach_grows hreach).1 k).sentMsgs (hecho k (hhon k hkH).1 hkb))
  simp only [BrachaNode.Justified] at hjk
  rwa [hjk.2.2 v' (he k hkq hkb)] at hv'

/-- Ready: if every honest node has echoed `v` in instance `i`, then every honest node sends
`Ready(i, v)` within `bigStep + smallStep`. -/
theorem phase_ready (hfair : FairNetworkTrace J.withBracha m bigStep smallStep)
    (hsim : Always m SimOK) :
    BoundedEventual m (fun s s'' => ∀ i v, Activated s i →
      (∀ k, k ∈ participants → nodeIsByz k = false → .echo i v ∈ (bnode s k).sentMsgs) →
      ∀ n, n ∈ participants → nodeIsByz n = false → .ready i v ∈ (bnode s'' n).sentMsgs)
      (bigStep + smallStep) := by
  refine bounded_eventual_imp hfair.sgt ?_
    (bounded_eventual_with_always hfair.sgt hsim (round hfair))
  rintro s s'' hval hreach ⟨-, ⟨sJ, hS⟩, hround⟩ i v hact hecho n hn1 hn2
  exact ready_of_echo_round hval hreach hS hround hact hecho n hn1 hn2

/-- Amplification: if some honest node has output in instance `i`, then there is a value `v` such
that every honest node sends `Ready(i, v)` within `bigStep + smallStep`. -/
theorem phase_amplify (hfair : FairNetworkTrace J.withBracha m bigStep smallStep)
    (hsim : Always m SimOK) :
    BoundedEventual m (fun s s'' => ∀ i, Activated s i →
      (∃ n0, nodeIsByz n0 = false ∧ i ∈ (bnode s n0).outputs) →
      ∃ v, ∀ n, n ∈ participants → nodeIsByz n = false → .ready i v ∈ (bnode s'' n).sentMsgs)
      (bigStep + smallStep) := by
  refine bounded_eventual_imp hfair.sgt ?_
    (bounded_eventual_with_always hfair.sgt hsim (round hfair))
  rintro s s'' hval hreach ⟨⟨sJ, hS⟩, ⟨sJ'', hS''⟩, hround⟩ i hact ⟨n0, hn0, hout⟩
  obtain ⟨v, hq | hall⟩ := ((wInv_of_valid hval).node n0).output i hout
  swap
  · -- fast path: `Echo(i, v)` from every participant, so every honest node has echoed `v`
    exact ⟨v, fun n hn1 hn2 => ready_of_echo_round hval hreach hS'' hround hact
      (fun k hk1 hk2 => (hS.bracha.inv.recv n0 _ _ hn0 (hall k hk1)).2 hk2) n hn1 hn2⟩
  obtain ⟨wq, hwq, hsub, hhon⟩ := quorum_exists_honest_weak_quorum hq
  have hready : ∀ k ∈ wq, k ∈ participants ∧ nodeIsByz k = false ∧
      .ready i v ∈ (bnode s k).sentMsgs := by
    intro k hk
    have hkb : nodeIsByz k = false := (node_is_byz_false k).2 (hhon k hk).2
    have hk' := hsub hk
    simp only [BrachaNode.readiers, List.mem_filter, decide_eq_true_eq] at hk'
    exact ⟨(hhon k hk).1, hkb, (hS.bracha.inv.recv n0 _ _ hn0 hk'.2).2 hkb⟩
  refine ⟨v, fun n hn1 hn2 => ?_⟩
  obtain ⟨t, hst, hts, hrecv⟩ := hround n hn1 hn2
  have hw : IsWeakQuorum ((bnode t n).readiers i v) := by
    refine is_weak_quorum_superset hwq fun k hk => ?_
    simp only [BrachaNode.readiers, List.mem_filter, decide_eq_true_eq]
    obtain ⟨h1, h2, h3⟩ := hready k hk
    exact ⟨h1, hrecv k h1 h2 _ h3⟩
  obtain ⟨k0, hk0, -⟩ := weak_quorum_exists_honest hwq
  obtain ⟨hk01, hk02, hk03⟩ := hready k0 hk0
  have hrd : i ∈ (bnode s'' n).readied := by
    refine ((reach_grows hts).1 n).readied ?_
    rw [bnode_doSend_self]
    exact (BrachaNode.collectOutputs_grows _).readied
      (BrachaNode.prepare_readied (src := k0)
        ((wInv_of_valid (valid_reach_valid hval hst)).pend n) (hact.reach hst n hn1 hn2)
        (.inr ⟨hrecv k0 hk01 hk02 _ hk03, hw⟩))
  obtain ⟨v', hv'⟩ := ((wInv_of_valid (valid_reach_valid hval hreach)).node n).ready i hrd
  rwa [hS''.bracha.inv.ready_agree hn2 hk02 hv' (((reach_grows hreach).1 k0).sentMsgs hk03)] at hv'

/-- Output: if every honest node has sent `Ready(i, v)`, then every honest node outputs in
instance `i` within `bigStep + smallStep`. -/
theorem phase_output (hfair : FairNetworkTrace J.withBracha m bigStep smallStep) :
    BoundedEventual m (fun s s'' => ∀ i v, Activated s i →
      (∀ k, k ∈ participants → nodeIsByz k = false → .ready i v ∈ (bnode s k).sentMsgs) →
      ∀ n, n ∈ participants → nodeIsByz n = false → i ∈ (bnode s'' n).outputs)
      (bigStep + smallStep) := by
  refine bounded_eventual_imp hfair.sgt ?_ (round hfair)
  intro s s'' hval _ hround i v hact hready n hn1 hn2
  obtain ⟨t, hst, hts, hrecv⟩ := hround n hn1 hn2
  have hhon : ∀ k ∈ honestSet, k ∈ participants ∧ nodeIsByz k = false := fun k hk =>
    ⟨((honest_set_correct k).1 hk).1, (node_is_byz_false k).2 ((honest_set_correct k).1 hk).2⟩
  have hp : BrachaNode.StepOK (bnode t n, []) (J.sendPrep n (J.withBracha.node t n)) :=
    BrachaNode.stepOK_prepare _ _ _ _
  have hq : IsQuorum ((J.sendPrep n (J.withBracha.node t n)).1.readiers i v) := by
    refine is_quorum_superset honest_set_quorum fun k hk => ?_
    simp only [BrachaNode.readiers, List.mem_filter, decide_eq_true_eq, hp.received]
    exact ⟨(hhon k hk).1,
      hrecv k (hhon k hk).1 (hhon k hk).2 _ (hready k (hhon k hk).1 (hhon k hk).2)⟩
  obtain ⟨k0, hk0⟩ := honest_set_nonempty
  refine ((reach_grows hts).1 n).outputs ?_
  rw [bnode_doSend_self]
  refine BrachaNode.collectOutputs_outputs (src := k0)
    (((wInv_of_valid (valid_reach_valid hval hst)).pend n).prepare _ _ _)
    (hp.grows.activated (hact.reach hst n hn1 hn2)) ?_ hq
  rw [hp.received]
  exact hrecv k0 (hhon k0 hk0).1 (hhon k0 hk0).2 _ (hready k0 (hhon k0 hk0).1 (hhon k0 hk0).2)

/-- Liveness of Bracha's algorithm. -/
theorem bracha_liveness (hfair : FairNetworkTrace J.withBracha m bigStep smallStep)
    (hsim : Always m SimOK) :
    BoundedEventual m (fun s s' => ∀ i, Activated s i →
      ((i.1 ∈ participants ∧ nodeIsByz i.1 = false ∧ ∃ v, .init i v ∈ (bnode s i.1).sentMsgs) ∨
        (∃ n0, nodeIsByz n0 = false ∧ i ∈ (bnode s n0).outputs)) →
      ∀ n, n ∈ participants → nodeIsByz n = false → i ∈ (bnode s' n).outputs)
      (3 * (bigStep + smallStep)) := by
  have e3 : 3 * (bigStep + smallStep) =
      bigStep + smallStep + (bigStep + smallStep) + (bigStep + smallStep) := by ring
  -- honest sender
  have h12 := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s'' => ∀ i v, Activated s i → i.1 ∈ participants → nodeIsByz i.1 = false →
      .init i v ∈ (bnode s i.1).sentMsgs →
      ∀ n, n ∈ participants → nodeIsByz n = false → .ready i v ∈ (bnode s'' n).sentMsgs)
    (fun s s' s'' _ hr1 _ hA hB i v hact hi1 hi2 hinit =>
      hB i v (hact.reach hr1) (hA i v hact hi1 hi2 hinit))
    (phase_echo hfair hsim) (phase_ready hfair hsim)
  have h1 := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s'' => ∀ i v, Activated s i → i.1 ∈ participants → nodeIsByz i.1 = false →
      .init i v ∈ (bnode s i.1).sentMsgs →
      ∀ n, n ∈ participants → nodeIsByz n = false → i ∈ (bnode s'' n).outputs)
    (fun s s' s'' _ hr1 _ hA hB i v hact hi1 hi2 hinit =>
      hB i v (hact.reach hr1) (hA i v hact hi1 hi2 hinit))
    h12 (phase_output hfair)
  rw [← e3] at h1
  -- some honest node has output
  have h23 := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s'' => ∀ i, Activated s i →
      (∃ n0, nodeIsByz n0 = false ∧ i ∈ (bnode s n0).outputs) →
      ∀ n, n ∈ participants → nodeIsByz n = false → i ∈ (bnode s'' n).outputs)
    (fun s s' s'' _ hr1 _ hA hB i hact hout => by
      obtain ⟨v, hv⟩ := hA i hact hout
      exact hB i v (hact.reach hr1) hv)
    (phase_amplify hfair hsim) (phase_output hfair)
  have h2 := bounded_eventual_extension hfair.sgt
    (fun s s' s'' _ _ hr2 hA i hact hout n hn1 hn2 =>
      ((reach_grows hr2).1 n).outputs (hA i hact hout n hn1 hn2))
    h23 (show bigStep + smallStep + (bigStep + smallStep) ≤ 3 * (bigStep + smallStep) by omega)
  intro k j e he e' he' i hact hpre n hn1 hn2
  rcases hpre with ⟨hi1, hi2, v, hinit⟩ | hout
  · exact h1 k j e he e' he' i v hact hi1 hi2 hinit n hn1 hn2
  · exact h2 k j e he e' he' i hact hout n hn1 hn2

/-- Liveness of reliable broadcast. Let `mJ` be a segmented trace of `J`, refined by a fair network
trace `m` of `J.withBracha`. If every honest node has activated instance `i`, and either the sender
of `i` is honest and has broadcast a value, or some honest node has delivered the value of `i`,
then every honest node delivers the value of `i` within `3 * (bigStep + smallStep)`. -/
theorem rbc_liveness (hfair : FairNetworkTrace J.withBracha m bigStep smallStep)
    {mJ : ℕ → List (Dist J.State)} (sgtJ : SegmentTrace J.probSem mJ)
    (href : SgtRefinement m mJ Sim) :
    BoundedEventual mJ (fun st st' => ∀ i,
      (∀ n, n ∈ participants → nodeIsByz n = false → (n, i) ∈ st.2.activations) →
      ((nodeIsByz i.1 = false ∧ st.2.valueOf i ≠ none) ∨
        (∃ n, nodeIsByz n = false ∧ (n, i) ∈ st.2.delivs)) →
      ∀ n, n ∈ participants → nodeIsByz n = false → (n, i) ∈ st'.2.delivs)
      (3 * (bigStep + smallStep)) := by
  refine bounded_eventual_refine hfair.sgt sgtJ href ?_
    (bracha_liveness hfair (always_of_sgt_refinement href))
  intro s1 s1' s2 s2' hv1 _ hA _ _ hS hS' i hact hpre n hn1 hn2
  refine (hS'.deliv n i hn2).2
    (hA i (fun k hk1 hk2 => (hS.bracha.act k i hk2).1 (hact k hk1 hk2)) ?_ n hn1 hn2)
  rcases hpre with ⟨hi, hval⟩ | ⟨n0, hn0, hd⟩
  · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hval
    rw [hS.bracha.valHonest i hi] at hv
    have hinit := ((wInv_of_valid hv1).node i.1).init i v hv
    exact .inl ⟨hS.bracha.part _ _ ((wInv_of_valid hv1).sent i.1 hi _ hinit), hi, v, hinit⟩
  · exact .inr ⟨n0, hn0, (hS.deliv n0 i hn0).1 hd⟩

end Liveness

end MvaImplWithRBC
