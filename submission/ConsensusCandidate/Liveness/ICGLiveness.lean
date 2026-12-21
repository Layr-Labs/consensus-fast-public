import ConsensusCandidate.Liveness.RBCLiveness
import ConsensusCandidate.Specs.IndexCoverGatherRefinement

/-!
# Liveness of index cover gather

Liveness of the implementation of ICG (`IndexCoverGather.impl`), following the structure of
`liveness/IndexCoverGather.v`, `liveness/IndexGather.v` and `liveness/ReliableAgreement.v`.

We consider a segmented trace `mJ` of an implementation `J` using the ICG functionality, refined
(with `MvaImplWithRbcIcg.IcgSim`) by a segmented trace `mW` of `J.withIcg IndexCoverGather.impl`,
itself refined (with `MvaImplWithRBC.Sim`) by a fair network trace `m` of its implementation with
Bracha's algorithm. We fix an ICG instance `i` that every honest node has activated, and assume that
valid votes spread: within `voteDelay`, every index validated by an honest node is validated by
every honest node (`hvote`). Then, once every honest node has validated a quorum of indices, every
honest node outputs within `icgDelay bigStep smallStep voteDelay` (`icg_liveness`).

The proof follows the phases of the algorithm:
1. Every honest node either withdraws or votes (in RA) for the indices validated by honest nodes;
   by the validity and the totality of RA, every honest node gets a quorum of RA outputs
   (`phase_raQuorum`).
2. Every honest node withdraws, and receives `Withdraw` from a quorum (`phase_withdraw`).
3. Index gather: `Inform`, `Ack`, `Prepare` and the IG output (`phase_inform` ... `phase_ig`). The
   sets of `Inform` and `Prepare` messages are RA outputs, and RA totality makes them IG-validated
   by every honest node.
4. Every index of the IG output has been validated by an honest node, hence by every honest node
   after `voteDelay`, and every honest node outputs (`phase_output`).

As in `ConsensusCandidate.Liveness.RBCLiveness`, honest nodes only send at least once per `smallStep` and
take a local step at least once per `smallStep`, and messages between honest nodes are delivered
within `bigStep`. The reasoning is carried out on the fair network trace, using the invariant
`IInv` of its reachable states, and the refinement relations at the time points of the trace.
-/

open Byzantine Semantics

namespace IndexCoverGather

namespace Node

section NodeLemmas

variable [ConsensusParticipant] [ConsensusCommittee]

/-- How a node changes when it sends: the flags only grow, and every newly set flag comes with
the corresponding message in `out`. -/
structure StepFlags (b c : Node) (out : List Msg) : Prop where
  raVoted : b.raVoted ⊆ c.raVoted ∧ ∀ j ∈ c.raVoted, j ∈ b.raVoted ∨ Msg.raVote j ∈ out
  raReadied : b.raReadied ⊆ c.raReadied ∧ ∀ j ∈ c.raReadied, j ∈ b.raReadied ∨ Msg.raReady j ∈ out
  acked : b.acked ⊆ c.acked ∧ ∀ k ∈ c.acked, k ∈ b.acked ∨ Msg.ack k ∈ out
  withdrawn : (b.withdrawn = true → c.withdrawn = true) ∧
    (c.withdrawn = true → b.withdrawn = true ∨ Msg.withdraw ∈ out)
  informSent : (b.informSent = true → c.informSent = true) ∧
    (c.informSent = true → b.informSent = true ∨ ∃ S, Msg.inform S ∈ out)
  prepareSent : (b.prepareSent = true → c.prepareSent = true) ∧
    (c.prepareSent = true → b.prepareSent = true ∨ ∃ S, Msg.prepare S ∈ out) ∧
    (∀ S, Msg.prepare S ∈ out → b.prepareSent = false ∧ c.prepareSent = true)

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem StepFlags.refl (b : Node) : StepFlags b b [] :=
  ⟨⟨List.Subset.refl _, fun _ h => .inl h⟩, ⟨List.Subset.refl _, fun _ h => .inl h⟩,
    ⟨List.Subset.refl _, fun _ h => .inl h⟩, ⟨id, .inl⟩, ⟨id, .inl⟩, ⟨id, .inl, by simp⟩⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem StepFlags.trans {b c d : Node} {o1 o2 : List Msg} (h1 : StepFlags b c o1)
    (h2 : StepFlags c d o2) : StepFlags b d (o2 ++ o1) where
  raVoted := ⟨List.Subset.trans h1.raVoted.1 h2.raVoted.1, fun j hj => by
    rcases h2.raVoted.2 j hj with hj | hj
    · rcases h1.raVoted.2 j hj with hj | hj
      · exact .inl hj
      · exact .inr (List.mem_append_right _ hj)
    · exact .inr (List.mem_append_left _ hj)⟩
  raReadied := ⟨List.Subset.trans h1.raReadied.1 h2.raReadied.1, fun j hj => by
    rcases h2.raReadied.2 j hj with hj | hj
    · rcases h1.raReadied.2 j hj with hj | hj
      · exact .inl hj
      · exact .inr (List.mem_append_right _ hj)
    · exact .inr (List.mem_append_left _ hj)⟩
  acked := ⟨List.Subset.trans h1.acked.1 h2.acked.1, fun j hj => by
    rcases h2.acked.2 j hj with hj | hj
    · rcases h1.acked.2 j hj with hj | hj
      · exact .inl hj
      · exact .inr (List.mem_append_right _ hj)
    · exact .inr (List.mem_append_left _ hj)⟩
  withdrawn := ⟨fun h => h2.withdrawn.1 (h1.withdrawn.1 h), fun h => by
    rcases h2.withdrawn.2 h with h | h
    · rcases h1.withdrawn.2 h with h | h
      · exact .inl h
      · exact .inr (List.mem_append_right _ h)
    · exact .inr (List.mem_append_left _ h)⟩
  informSent := ⟨fun h => h2.informSent.1 (h1.informSent.1 h), fun h => by
    rcases h2.informSent.2 h with h | ⟨S, h⟩
    · rcases h1.informSent.2 h with h | ⟨S, h⟩
      · exact .inl h
      · exact .inr ⟨S, List.mem_append_right _ h⟩
    · exact .inr ⟨S, List.mem_append_left _ h⟩⟩
  prepareSent := ⟨fun h => h2.prepareSent.1 (h1.prepareSent.1 h), fun h => by
    rcases h2.prepareSent.2.1 h with h | ⟨S, h⟩
    · rcases h1.prepareSent.2.1 h with h | ⟨S, h⟩
      · exact .inl h
      · exact .inr ⟨S, List.mem_append_right _ h⟩
    · exact .inr ⟨S, List.mem_append_left _ h⟩, fun S hS => by
    rcases List.mem_append.1 hS with hS | hS
    · refine ⟨?_, (h2.prepareSent.2.2 S hS).2⟩
      cases hb : b.prepareSent
      · rfl
      · have := h1.prepareSent.1 hb
        rw [(h2.prepareSent.2.2 S hS).1] at this
        cases this
    · exact ⟨(h1.prepareSent.2.2 S hS).1, h2.prepareSent.1 (h1.prepareSent.2.2 S hS).2⟩⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
/-- Steps of `sendSteps`, with the messages they add. -/
private theorem foldl_stepFlags {β : Type} (f : Node × List Msg → β → Node × List Msg)
    (hf : ∀ p x, ∃ X, (f p x).2 = X ++ p.2 ∧ StepFlags p.1 (f p x).1 X) (l : List β) :
    ∀ p, ∃ X, (l.foldl f p).2 = X ++ p.2 ∧ StepFlags p.1 (l.foldl f p).1 X := by
  induction l with
  | nil => exact fun p => ⟨[], rfl, StepFlags.refl _⟩
  | cons x l ih =>
    intro p
    obtain ⟨X1, h1, f1⟩ := hf p x
    obtain ⟨X2, h2, f2⟩ := ih (f p x)
    exact ⟨X2 ++ X1, by rw [List.foldl_cons, h2, h1, List.append_assoc], f1.trans f2⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
private theorem stepFlags_none (p : Node × List Msg) :
    ∃ X, p.2 = X ++ p.2 ∧ StepFlags p.1 p.1 X := ⟨[], rfl, StepFlags.refl _⟩

theorem sendSteps_flags (nid : ℕ) (b : Node) :
    ∃ X, (sendSteps nid b).2 = X ∧ StepFlags b (sendSteps nid b).1 X := by
  have h1 := foldl_stepFlags raVoteStep (fun p j => by
    unfold raVoteStep
    split_ifs with hc
    · refine ⟨[.raVote j], rfl, ⟨⟨List.subset_cons_self _ _, fun j' hj' => ?_⟩,
        ⟨List.Subset.refl _, fun _ h => .inl h⟩, ⟨List.Subset.refl _, fun _ h => .inl h⟩,
        ⟨id, .inl⟩, ⟨id, .inl⟩, ⟨id, .inl, by simp⟩⟩⟩
      rcases List.mem_cons.1 hj' with rfl | hj'
      · exact .inr List.mem_cons_self
      · exact .inl hj'
    · exact stepFlags_none p) participants
  have h2 := foldl_stepFlags raReadyStep (fun p j => by
    rw [raReadyStep_eq]
    unfold raReadyStepSpec
    split_ifs with hc
    · refine ⟨[.raReady j], rfl, ⟨⟨List.Subset.refl _, fun _ h => .inl h⟩,
        ⟨List.subset_cons_self _ _, fun j' hj' => ?_⟩, ⟨List.Subset.refl _, fun _ h => .inl h⟩,
        ⟨id, .inl⟩, ⟨id, .inl⟩, ⟨id, .inl, by simp⟩⟩⟩
      rcases List.mem_cons.1 hj' with rfl | hj'
      · exact .inr List.mem_cons_self
      · exact .inl hj'
    · exact stepFlags_none p) participants
  have h3 : ∀ p : Node × List Msg, ∃ X, (withdrawStep p).2 = X ++ p.2 ∧
      StepFlags p.1 (withdrawStep p).1 X := fun p => by
    unfold withdrawStep
    split_ifs with hc
    · exact ⟨[.withdraw], rfl, ⟨⟨List.Subset.refl _, fun _ h => .inl h⟩,
        ⟨List.Subset.refl _, fun _ h => .inl h⟩, ⟨List.Subset.refl _, fun _ h => .inl h⟩,
        ⟨fun _ => rfl, fun _ => .inr List.mem_cons_self⟩, ⟨id, .inl⟩, ⟨id, .inl, by simp⟩⟩⟩
    · exact stepFlags_none p
  have h4 : ∀ p : Node × List Msg, ∃ X, (informStep p).2 = X ++ p.2 ∧
      StepFlags p.1 (informStep p).1 X := fun p => by
    unfold informStep
    split_ifs with hc
    · exact ⟨[.inform p.1.raOutputs], rfl, ⟨⟨List.Subset.refl _, fun _ h => .inl h⟩,
        ⟨List.Subset.refl _, fun _ h => .inl h⟩, ⟨List.Subset.refl _, fun _ h => .inl h⟩,
        ⟨id, .inl⟩, ⟨fun _ => rfl, fun _ => .inr ⟨_, List.mem_cons_self⟩⟩,
        ⟨id, .inl, by simp⟩⟩⟩
    · exact stepFlags_none p
  have h5 := foldl_stepFlags ackStep (fun p k => by
    unfold ackStep
    split_ifs with hc
    · refine ⟨[.ack k], rfl, ⟨⟨List.Subset.refl _, fun _ h => .inl h⟩,
        ⟨List.Subset.refl _, fun _ h => .inl h⟩, ⟨List.subset_cons_self _ _, fun k' hk' => ?_⟩,
        ⟨id, .inl⟩, ⟨id, .inl⟩, ⟨id, .inl, by simp⟩⟩⟩
      rcases List.mem_cons.1 hk' with rfl | hk'
      · exact .inr List.mem_cons_self
      · exact .inl hk'
    · exact stepFlags_none p) participants
  have h6 : ∀ p : Node × List Msg, ∃ X, (prepareStep nid p).2 = X ++ p.2 ∧
      StepFlags p.1 (prepareStep nid p).1 X := fun p => by
    unfold prepareStep
    split_ifs with hc
    · refine ⟨[.prepare p.1.raOutputs], rfl, ⟨⟨List.Subset.refl _, fun _ h => .inl h⟩,
        ⟨List.Subset.refl _, fun _ h => .inl h⟩, ⟨List.Subset.refl _, fun _ h => .inl h⟩,
        ⟨id, .inl⟩, ⟨id, .inl⟩, ⟨fun _ => rfl, fun _ => .inr ⟨_, List.mem_cons_self⟩,
        fun S hS => ⟨hc.1, rfl⟩⟩⟩⟩
    · exact stepFlags_none p
  obtain ⟨X1, e1, f1⟩ := h1 (b, [])
  obtain ⟨X2, e2, f2⟩ := h2 (participants.foldl raVoteStep (b, []))
  obtain ⟨X3, e3, f3⟩ := h3 (participants.foldl raReadyStep (participants.foldl raVoteStep (b, [])))
  obtain ⟨X4, e4, f4⟩ := h4 (withdrawStep
    (participants.foldl raReadyStep (participants.foldl raVoteStep (b, []))))
  obtain ⟨X5, e5, f5⟩ := h5 (informStep (withdrawStep
    (participants.foldl raReadyStep (participants.foldl raVoteStep (b, [])))))
  obtain ⟨X6, e6, f6⟩ := h6 (participants.foldl ackStep (informStep (withdrawStep
    (participants.foldl raReadyStep (participants.foldl raVoteStep (b, []))))))
  refine ⟨_, rfl, ?_⟩
  have := ((((f1.trans f2).trans f3).trans f4).trans f5).trans f6
  unfold sendSteps
  simp only [e6, e5, e4, e3, e2, e1, List.append_nil] at this ⊢
  simpa [List.append_assoc] using this

/-- The fields that a local step does not change. -/
def Same (b c : Node) : Prop :=
  c.validVotes = b.validVotes ∧ c.received = b.received ∧ c.raVoted = b.raVoted ∧
    c.raReadied = b.raReadied ∧ c.withdrawn = b.withdrawn ∧ c.informSent = b.informSent ∧
    c.acked = b.acked ∧ c.prepareSent = b.prepareSent ∧ c.output = b.output

theorem localStep_same (nid : ℕ) (b : Node) : Same b (localStep nid b) := by
  have hfold := foldl_induction (Same b) raOutputStep participants (by
      rintro c j - hc
      unfold raOutputStep
      split_ifs
      · exact hc
      · exact hc) b ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold localStep igOutputStep
  split_ifs
  · exact hfold
  · exact hfold

theorem localStep_igOutput_some {nid : ℕ} {b : Node} {out : List ℕ}
    (h : b.igOutput = some out) : (localStep nid b).igOutput = some out := by
  have hfold := foldl_induction (fun c : Node => c.igOutput = b.igOutput) raOutputStep participants
    (by
      rintro c j - hc
      unfold raOutputStep
      split_ifs
      · exact hc
      · exact hc) b rfl
  unfold localStep igOutputStep
  split_ifs with hc
  · rw [hfold, h] at hc
    exact absurd hc.1 (by simp)
  · rw [hfold, h]

/-- A local step outputs in the RA instance `j`, once `RAReady(j)` has been received from a
quorum. -/
theorem mem_raOutputs_localStep {nid j : ℕ} {b : Node} (hj : j ∈ participants)
    (hq : IsQuorum (b.senders (.raReady j))) : j ∈ (localStep nid b).raOutputs := by
  have hmem : j ∈ (participants.foldl raOutputStep b).raOutputs := by
    have key : ∀ (l : List ℕ) (c : Node), c.received = b.received →
        (j ∈ l → j ∈ (l.foldl raOutputStep c).raOutputs) ∧
        (j ∈ c.raOutputs → j ∈ (l.foldl raOutputStep c).raOutputs) := by
      intro l
      induction l with
      | nil => exact fun c _ => ⟨(fun h => by simp at h), id⟩
      | cons j' l ih =>
        intro c hc
        have hc' : (raOutputStep c j').received = b.received := by
          unfold raOutputStep
          split_ifs
          · exact hc
          · exact hc
        have hmono : j ∈ c.raOutputs → j ∈ (raOutputStep c j').raOutputs := fun h => by
          unfold raOutputStep
          split_ifs
          · exact List.mem_append_left _ h
          · exact h
        refine ⟨fun h => ?_, fun h => (ih _ hc').2 (hmono h)⟩
        rw [List.foldl_cons]
        rcases List.mem_cons.1 h with rfl | h
        · refine (ih _ hc').2 ?_
          unfold raOutputStep
          split_ifs with hcond
          · exact List.mem_append_right _ (List.mem_singleton_self _)
          · have hs : c.senders (.raReady j) = b.senders (.raReady j) := by simp [senders, hc]
            simp only [not_and, hs] at hcond
            by_contra hn
            exact hcond hn hq
        · exact (ih _ hc').1 h
    exact (key participants b rfl).1 hj
  unfold localStep igOutputStep
  split_ifs
  · exact hmem
  · exact hmem

theorem prepared_mono {b c : Node} (hr : c.received = b.received)
    (ho : b.raOutputs ⊆ c.raOutputs) : b.prepared ⊆ c.prepared := by
  intro k hk
  simp only [prepared, List.mem_filter] at hk ⊢
  refine ⟨hk.1, ?_⟩
  have hp : c.prepareOf k = b.prepareOf k := by simp [prepareOf, hr]
  rw [hp]
  obtain ⟨s, hs, hsub⟩ := includedIn_eq_true hk.2
  rw [hs]
  simp only [includedIn, List.all_eq_true, decide_eq_true_eq]
  exact fun x hx => ho (hsub hx)

/-- A local step outputs in IG, once a quorum of `Prepare` sets is IG-validated. -/
theorem igOutput_localStep {nid : ℕ} {b : Node} (hq : IsQuorum b.prepared) :
    (localStep nid b).igOutput ≠ none := by
  have hfold := foldl_induction
    (fun c : Node => c.received = b.received ∧ b.raOutputs ⊆ c.raOutputs ∧
      c.igOutput = b.igOutput) raOutputStep participants (by
      rintro c j - ⟨h1, h2, h3⟩
      unfold raOutputStep
      split_ifs
      · exact ⟨h1, List.Subset.trans h2 (List.subset_append_left _ _), h3⟩
      · exact ⟨h1, h2, h3⟩) b ⟨rfl, List.Subset.refl _, rfl⟩
  obtain ⟨h1, h2, -⟩ := hfold
  unfold localStep igOutputStep
  split_ifs with hc
  · simp
  · simp only [not_and] at hc
    intro hn
    exact hc hn (is_quorum_superset hq (prepared_mono h1 h2))

/-- If `src` has only sent one well-formed `Inform` set `S`, it is the one used. -/
theorem informOf_eq {b : Node} {src : ℕ} {S : List ℕ} (hS : (src, .inform S) ∈ b.received)
    (hw : WellFormed S) (huniq : ∀ S', (src, .inform S') ∈ b.received → S' = S) :
    b.informOf src = some S := by
  unfold informOf
  cases h : b.received.findSome? _ with
  | none =>
    rw [List.findSome?_eq_none_iff] at h
    have := h _ hS
    simp [hw] at this
  | some x =>
    obtain ⟨⟨n, m⟩, hm, he⟩ := List.exists_of_findSome?_eq_some h
    cases m <;> simp only [reduceCtorEq] at he
    split_ifs at he with hc
    cases he
    rw [hc.1] at hm
    rw [huniq _ hm]

/-- If `src` has only sent one well-formed `Prepare` set `S`, it is the one used. -/
theorem prepareOf_eq {b : Node} {src : ℕ} {S : List ℕ} (hS : (src, .prepare S) ∈ b.received)
    (hw : WellFormed S) (huniq : ∀ S', (src, .prepare S') ∈ b.received → S' = S) :
    b.prepareOf src = some S := by
  unfold prepareOf
  cases h : b.received.findSome? _ with
  | none =>
    rw [List.findSome?_eq_none_iff] at h
    have := h _ hS
    simp [hw] at this
  | some x =>
    obtain ⟨⟨n, m⟩, hm, he⟩ := List.exists_of_findSome?_eq_some h
    cases m <;> simp only [reduceCtorEq] at he
    split_ifs at he with hc
    cases he
    rw [hc.1] at hm
    rw [huniq _ hm]

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem includedIn_some {S l : List ℕ} (h : S ⊆ l) : includedIn (some S) l = true := by
  simp only [includedIn, List.all_eq_true, decide_eq_true_eq]
  exact fun x hx => h hx

theorem tryOutput_of {nid : ℕ} {b : Node} {out : List ℕ} (h1 : b.output = false)
    (h2 : IsQuorum (b.senders .withdraw)) (h3 : b.igOutput = some out)
    (h4 : ∀ n ∈ out, n ∈ b.validVotes) : tryOutput nid b = some out := by
  unfold tryOutput
  simp only [h1, h2, h3, true_and, ↓reduceIte]
  rw [ite_eq_left h4]

/-! #### Effects of sending -/

omit [ConsensusParticipant] [ConsensusCommittee] in
private theorem foldl_est {α β : Type*} {f : α → β → α} {I Q : α → Prop} {x0 : β}
    (hI : ∀ a x, I a → I (f a x)) (hQ : ∀ a x, I a → Q a → Q (f a x))
    (hest : ∀ a, I a → Q (f a x0)) :
    ∀ (l : List β), x0 ∈ l → ∀ a, I a → Q (l.foldl f a) := by
  intro l
  induction l with
  | nil => intro h; cases h
  | cons x l ih =>
    intro hx a ha
    rw [List.foldl_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · have key : ∀ (l : List β) (a : α), I a → Q a → Q (l.foldl f a) := by
        intro l
        induction l with
        | nil => exact fun _ _ h => h
        | cons y l ih' => exact fun a ha hq => ih' _ (hI a y ha) (hQ a y ha hq)
      exact key l _ (hI a _ ha) (hest a ha)
    · exact ih hx _ (hI a x ha)

omit [ConsensusParticipant] [ConsensusCommittee] in
private theorem foldl_pres {α β : Type*} {f : α → β → α} {P : α → Prop}
    (hP : ∀ a x, P a → P (f a x)) : ∀ (l : List β) (a : α), P a → P (l.foldl f a) := by
  intro l
  induction l with
  | nil => exact fun _ h => h
  | cons x l ih => exact fun a ha => ih _ (hP a x ha)

/-- The flags only grow. -/
structure Mono (b c : Node) : Prop where
  raVoted : b.raVoted ⊆ c.raVoted
  raReadied : b.raReadied ⊆ c.raReadied
  acked : b.acked ⊆ c.acked
  withdrawn : b.withdrawn = true → c.withdrawn = true
  informSent : b.informSent = true → c.informSent = true
  prepareSent : b.prepareSent = true → c.prepareSent = true

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem StepFlags.mono {b c : Node} {X : List Msg} (h : StepFlags b c X) : Mono b c :=
  ⟨h.raVoted.1, h.raReadied.1, h.acked.1, h.withdrawn.1, h.informSent.1, h.prepareSent.1⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem Mono.trans {b c d : Node} (h1 : Mono b c) (h2 : Mono c d) : Mono b d :=
  ⟨List.Subset.trans h1.raVoted h2.raVoted, List.Subset.trans h1.raReadied h2.raReadied,
    List.Subset.trans h1.acked h2.acked, fun h => h2.withdrawn (h1.withdrawn h),
    fun h => h2.informSent (h1.informSent h), fun h => h2.prepareSent (h1.prepareSent h)⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem Mono.of_eq {b c : Node} (h1 : c.raVoted = b.raVoted) (h2 : c.raReadied = b.raReadied)
    (h3 : c.acked = b.acked) (h4 : c.withdrawn = b.withdrawn) (h5 : c.informSent = b.informSent)
    (h6 : c.prepareSent = b.prepareSent) : Mono b c :=
  ⟨h1 ▸ List.Subset.refl _, h2 ▸ List.Subset.refl _, h3 ▸ List.Subset.refl _, fun h => h4 ▸ h,
    fun h => h5 ▸ h, fun h => h6 ▸ h⟩

/-- A step of `sendSteps`: the flags only grow, and the frozen fields are unchanged. -/
def Adv (p q : Node × List Msg) : Prop := Mono p.1 q.1 ∧ q.1.frozen = p.1.frozen

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem Adv.refl (p : Node × List Msg) : Adv p p := ⟨(StepFlags.refl _).mono, rfl⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem Adv.trans {p q r : Node × List Msg} (h1 : Adv p q) (h2 : Adv q r) : Adv p r :=
  ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem Adv.foldl {β : Type} {f : Node × List Msg → β → Node × List Msg}
    (hf : ∀ p x, Adv p (f p x)) : ∀ (l : List β) (p : Node × List Msg), Adv p (l.foldl f p) := by
  intro l
  induction l with
  | nil => exact fun p => Adv.refl p
  | cons x l ih => exact fun p => (hf p x).trans (ih _)

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem Adv.received {p q : Node × List Msg} (h : Adv p q) : q.1.received = p.1.received :=
  (frozen_eq h.2).2.1

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem Adv.raOutputs {p q : Node × List Msg} (h : Adv p q) : q.1.raOutputs = p.1.raOutputs :=
  (frozen_eq h.2).2.2.1

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem Adv.validVotes {p q : Node × List Msg} (h : Adv p q) :
    q.1.validVotes = p.1.validVotes :=
  (frozen_eq h.2).1

omit [ConsensusParticipant] [ConsensusCommittee] in
private theorem adv_of (p : Node × List Msg) (c : Node) (m : Msg) (hz : c.frozen = p.1.frozen)
    (hf : StepFlags p.1 c [m]) : Adv p (c, m :: p.2) := ⟨hf.mono, hz⟩

omit [ConsensusCommittee] [ConsensusParticipant] in
theorem adv_raVoteStep (p : Node × List Msg) (j : ℕ) : Adv p (raVoteStep p j) := by
  unfold raVoteStep
  split_ifs
  · refine adv_of p _ _ rfl ⟨⟨List.subset_cons_self _ _, fun j' hj' => ?_⟩,
      ⟨List.Subset.refl _, fun _ h => .inl h⟩, ⟨List.Subset.refl _, fun _ h => .inl h⟩,
      ⟨id, .inl⟩, ⟨id, .inl⟩, ⟨id, .inl, by simp⟩⟩
    rcases List.mem_cons.1 hj' with rfl | hj'
    · exact .inr List.mem_cons_self
    · exact .inl hj'
  · exact Adv.refl p

theorem adv_raReadyStep (p : Node × List Msg) (j : ℕ) : Adv p (raReadyStep p j) := by
  rw [raReadyStep_eq]
  unfold raReadyStepSpec
  split_ifs
  · refine adv_of p _ _ rfl ⟨⟨List.Subset.refl _, fun _ h => .inl h⟩,
      ⟨List.subset_cons_self _ _, fun j' hj' => ?_⟩, ⟨List.Subset.refl _, fun _ h => .inl h⟩,
      ⟨id, .inl⟩, ⟨id, .inl⟩, ⟨id, .inl, by simp⟩⟩
    rcases List.mem_cons.1 hj' with rfl | hj'
    · exact .inr List.mem_cons_self
    · exact .inl hj'
  · exact Adv.refl p

omit [ConsensusParticipant] in
theorem adv_withdrawStep (p : Node × List Msg) : Adv p (withdrawStep p) := by
  unfold withdrawStep
  split_ifs
  · exact adv_of p _ _ rfl ⟨⟨List.Subset.refl _, fun _ h => .inl h⟩,
      ⟨List.Subset.refl _, fun _ h => .inl h⟩, ⟨List.Subset.refl _, fun _ h => .inl h⟩,
      ⟨fun _ => rfl, fun _ => .inr List.mem_cons_self⟩, ⟨id, .inl⟩, ⟨id, .inl, by simp⟩⟩
  · exact Adv.refl p

omit [ConsensusParticipant] in
theorem adv_informStep (p : Node × List Msg) : Adv p (informStep p) := by
  unfold informStep
  split_ifs
  · exact adv_of p _ _ rfl ⟨⟨List.Subset.refl _, fun _ h => .inl h⟩,
      ⟨List.Subset.refl _, fun _ h => .inl h⟩, ⟨List.Subset.refl _, fun _ h => .inl h⟩,
      ⟨id, .inl⟩, ⟨fun _ => rfl, fun _ => .inr ⟨_, List.mem_cons_self⟩⟩, ⟨id, .inl, by simp⟩⟩
  · exact Adv.refl p

theorem adv_ackStep (p : Node × List Msg) (k : ℕ) : Adv p (ackStep p k) := by
  unfold ackStep
  split_ifs
  · refine adv_of p _ _ rfl ⟨⟨List.Subset.refl _, fun _ h => .inl h⟩,
      ⟨List.Subset.refl _, fun _ h => .inl h⟩, ⟨List.subset_cons_self _ _, fun k' hk' => ?_⟩,
      ⟨id, .inl⟩, ⟨id, .inl⟩, ⟨id, .inl, by simp⟩⟩
    rcases List.mem_cons.1 hk' with rfl | hk'
    · exact .inr List.mem_cons_self
    · exact .inl hk'
  · exact Adv.refl p

theorem adv_prepareStep (nid : ℕ) (p : Node × List Msg) : Adv p (prepareStep nid p) := by
  unfold prepareStep
  split_ifs with hc
  · exact adv_of p _ _ rfl ⟨⟨List.Subset.refl _, fun _ h => .inl h⟩,
      ⟨List.Subset.refl _, fun _ h => .inl h⟩, ⟨List.Subset.refl _, fun _ h => .inl h⟩,
      ⟨id, .inl⟩, ⟨id, .inl⟩, ⟨fun _ => rfl, fun _ => .inr ⟨_, List.mem_cons_self⟩,
      fun S hS => ⟨hc.1, rfl⟩⟩⟩
  · exact Adv.refl p

/-- The stages of `sendSteps`. -/
abbrev stage1 (b : Node) : Node × List Msg := participants.foldl raVoteStep (b, [])
abbrev stage2 (b : Node) : Node × List Msg := participants.foldl raReadyStep (stage1 b)
abbrev stage3 (b : Node) : Node × List Msg := withdrawStep (stage2 b)
abbrev stage4 (b : Node) : Node × List Msg := informStep (stage3 b)
abbrev stage5 (b : Node) : Node × List Msg := participants.foldl ackStep (stage4 b)

theorem sendSteps_eq (nid : ℕ) (b : Node) : sendSteps nid b = prepareStep nid (stage5 b) := rfl

theorem adv_stage5 (nid : ℕ) (b : Node) : Adv (stage5 b) (sendSteps nid b) :=
  adv_prepareStep nid _

theorem adv_stage4 (nid : ℕ) (b : Node) : Adv (stage4 b) (sendSteps nid b) :=
  (Adv.foldl adv_ackStep participants _).trans (adv_stage5 nid b)

theorem adv_stage3 (nid : ℕ) (b : Node) : Adv (stage3 b) (sendSteps nid b) :=
  (adv_informStep _).trans (adv_stage4 nid b)

theorem adv_stage2 (nid : ℕ) (b : Node) : Adv (stage2 b) (sendSteps nid b) :=
  (adv_withdrawStep _).trans (adv_stage3 nid b)

theorem adv_stage1 (nid : ℕ) (b : Node) : Adv (stage1 b) (sendSteps nid b) :=
  (Adv.foldl adv_raReadyStep participants _).trans (adv_stage2 nid b)

omit [ConsensusCommittee] in
theorem adv_stage0 (b : Node) : Adv (b, []) (stage1 b) := Adv.foldl adv_raVoteStep participants _

theorem adv_b_stage2 (b : Node) : Adv (b, []) (stage2 b) :=
  (adv_stage0 b).trans (Adv.foldl adv_raReadyStep participants _)

theorem adv_b_stage3 (b : Node) : Adv (b, []) (stage3 b) :=
  (adv_b_stage2 b).trans (adv_withdrawStep _)

theorem adv_b_stage4 (b : Node) : Adv (b, []) (stage4 b) :=
  (adv_b_stage3 b).trans (adv_informStep _)

theorem adv_b_stage5 (b : Node) : Adv (b, []) (stage5 b) :=
  (adv_b_stage4 b).trans (Adv.foldl adv_ackStep participants _)

/-- When sending, a node votes in RA for a validated participant, unless it has withdrawn. -/
theorem raVoted_sendSteps {nid j : ℕ} {b : Node} (hj : j ∈ participants)
    (hv : j ∈ b.validVotes) : j ∈ (sendSteps nid b).1.raVoted ∨ b.withdrawn = true := by
  have hest : j ∈ (stage1 b).1.raVoted ∨ b.withdrawn = true := by
    refine foldl_est (I := fun a : Node × List Msg => a.1.validVotes = b.validVotes ∧
        a.1.withdrawn = b.withdrawn)
      (Q := fun a : Node × List Msg => j ∈ a.1.raVoted ∨ b.withdrawn = true) (x0 := j)
      ?_ ?_ ?_ participants hj (b, []) ⟨rfl, rfl⟩
    · intro a x ha
      refine ⟨(adv_raVoteStep a x).validVotes.trans ha.1, ?_⟩
      unfold raVoteStep
      split_ifs
      · exact ha.2
      · exact ha.2
    · intro a x _ hq
      rcases hq with hq | hq
      · exact .inl ((adv_raVoteStep a x).1.raVoted hq)
      · exact .inr hq
    · intro a ha
      unfold raVoteStep
      split_ifs with hc
      · exact .inl List.mem_cons_self
      · rw [ha.1, ha.2] at hc
        simp only [hv, true_and, not_and, Bool.not_eq_false] at hc
        by_cases hr : j ∈ a.1.raVoted
        · exact .inl hr
        · exact .inr (hc hr)
  rcases hest with h | h
  · exact .inl ((adv_stage1 nid b).1.raVoted h)
  · exact .inr h

/-- When sending, a node sends `RAReady(j)` once it has received `RAVote(j)` from a quorum or
`RAReady(j)` from a weak quorum. -/
theorem raReadied_sendSteps {nid j : ℕ} {b : Node} (hj : j ∈ participants)
    (hq : IsQuorum (b.senders (.raVote j)) ∨ IsWeakQuorum (b.senders (.raReady j))) :
    j ∈ (sendSteps nid b).1.raReadied := by
  have hest : j ∈ (stage2 b).1.raReadied := by
    refine foldl_est (I := fun a : Node × List Msg => a.1.received = b.received)
      (Q := fun a : Node × List Msg => j ∈ a.1.raReadied) (x0 := j)
      (fun a x ha => (adv_raReadyStep a x).received.trans ha)
      (fun a x _ hq => (adv_raReadyStep a x).1.raReadied hq) ?_ participants hj _
      (adv_stage0 b).received
    intro a ha
    rw [raReadyStep_eq]
    unfold raReadyStepSpec
    split_ifs with hc
    · exact List.mem_cons_self
    · have hs : ∀ m, a.1.senders m = b.senders m := fun m => by simp [senders, ha]
      simp only [hs, not_and] at hc
      by_contra hn
      exact hc hn hq
  exact (adv_stage2 nid b).1.raReadied hest

/-- When sending, a node withdraws once a quorum of RA instances has output. -/
theorem withdrawn_sendSteps {nid : ℕ} {b : Node} (hq : IsQuorum b.raOutputs) :
    (sendSteps nid b).1.withdrawn = true := by
  refine (adv_stage3 nid b).1.withdrawn ?_
  unfold stage3 withdrawStep
  split_ifs with hc
  · rfl
  · rw [(adv_b_stage2 b).raOutputs] at hc
    simp only [hq, and_true, Bool.not_eq_false] at hc
    exact hc

/-- When sending, a node sends `Inform` once a quorum of RA instances has output. -/
theorem informSent_sendSteps {nid : ℕ} {b : Node} (hq : IsQuorum b.raOutputs) :
    (sendSteps nid b).1.informSent = true := by
  refine (adv_stage4 nid b).1.informSent ?_
  unfold stage4 informStep
  split_ifs with hc
  · rfl
  · rw [(adv_b_stage3 b).raOutputs] at hc
    simp only [hq, and_true, Bool.not_eq_false] at hc
    exact hc

/-- When sending, a node acknowledges an `Inform` set that is IG-validated. -/
theorem acked_sendSteps {nid k : ℕ} {b : Node} (hk : k ∈ participants)
    (hi : includedIn (b.informOf k) b.raOutputs = true) : k ∈ (sendSteps nid b).1.acked := by
  have hest : k ∈ (stage5 b).1.acked := by
    refine foldl_est (I := fun a : Node × List Msg => a.1.received = b.received ∧
        a.1.raOutputs = b.raOutputs)
      (Q := fun a : Node × List Msg => k ∈ a.1.acked) (x0 := k)
      (fun a x ha => ⟨(adv_ackStep a x).received.trans ha.1,
        (adv_ackStep a x).raOutputs.trans ha.2⟩)
      (fun a x _ hq => (adv_ackStep a x).1.acked hq) ?_ participants hk _
      ⟨(adv_b_stage4 b).received, (adv_b_stage4 b).raOutputs⟩
    intro a ha
    unfold ackStep
    split_ifs with hc
    · exact List.mem_cons_self
    · have hio : a.1.informOf k = b.informOf k := by simp [informOf, ha.1]
      simp only [hio, ha.2, hi, and_true, not_not] at hc
      exact hc
  exact (adv_stage5 nid b).1.acked hest

/-- When sending, a node sends `Prepare` once it has received `Ack` from a quorum. -/
theorem prepareSent_sendSteps {nid : ℕ} {b : Node} (hq : IsQuorum (b.senders (.ack nid))) :
    (sendSteps nid b).1.prepareSent = true := by
  rw [sendSteps_eq]
  unfold prepareStep
  split_ifs with hc
  · rfl
  · have hs : (stage5 b).1.senders (.ack nid) = b.senders (.ack nid) := by
      simp [senders, (adv_b_stage5 b).received]
    rw [hs] at hc
    simp only [hq, and_true, Bool.not_eq_false] at hc
    exact hc

end NodeLemmas

end Node

end IndexCoverGather

/-! ### Instances of an ICG implementation -/

namespace IcgImpl

variable (I : IcgImpl)

/-- Processing the activated instances one by one (without duplicates), with a step `G` that only
changes instance `j` (by `f j`) when processing `j`. -/
theorem foldl_proj {α : Type} (π : α → Instances I.NodeState) (G : α → ℕ → α)
    (f : ℕ → I.NodeState → I.NodeState) (nid : ℕ)
    (hG : ∀ a j k, I.instOf nid (π (G a j)) k =
      if k = j then f j (I.instOf nid (π a) j) else I.instOf nid (π a) k)
    (hGa : ∀ a j, (π (G a j)).activated = (π a).activated) :
    ∀ (l : List ℕ), l.Nodup → ∀ (a : α) (i : ℕ),
      I.instOf nid (π (l.foldl G a)) i =
        (if i ∈ l then f i (I.instOf nid (π a) i) else I.instOf nid (π a) i) ∧
      (π (l.foldl G a)).activated = (π a).activated := by
  intro l
  induction l with
  | nil => intro _ a i; simp
  | cons j l ih =>
    intro hnd a i
    obtain ⟨hj, hnd⟩ := List.nodup_cons.1 hnd
    obtain ⟨h1, h2⟩ := ih hnd (G a j) i
    refine ⟨?_, by rw [List.foldl_cons, h2, hGa]⟩
    rw [List.foldl_cons, h1]
    by_cases hi : i ∈ l
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      rw [ite_eq_left hi, ite_eq_left (List.mem_cons_of_mem _ hi), hG, ite_eq_right hij]
    · rw [ite_eq_right hi, hG]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left List.mem_cons_self, ite_eq_left rfl]
      · rw [ite_eq_right hij, ite_eq_right (show i ∉ j :: l by simp [hij, hi])]

theorem instOf_setInst' (nid : ℕ) (w : Instances I.NodeState) (j k : ℕ) (x : I.NodeState) :
    I.instOf nid (w.setInst j x) k = if k = j then x else I.instOf nid w k :=
  Instances.inst_setInst _ _ _ _ _

theorem sendAll_inst (nid : ℕ) (w : Instances I.NodeState) (hnd : w.activated.Nodup) (i : ℕ) :
    I.instOf nid (I.sendAll nid w).1 i =
      if i ∈ w.activated then (I.send nid (I.instOf nid w i)).1 else I.instOf nid w i :=
  (foldl_proj I Prod.fst (fun p j =>
    let r := I.send nid (I.instOf nid p.1 j)
    (p.1.setInst j r.1, p.2 ++ r.2.map (instFrame j))) (fun _ c => (I.send nid c).1) nid
    (fun _ _ _ => instOf_setInst' I nid _ _ _ _) (fun _ _ => rfl) w.activated hnd (w, []) i).1

theorem sendAll_activated (nid : ℕ) (w : Instances I.NodeState) (hnd : w.activated.Nodup) :
    (I.sendAll nid w).1.activated = w.activated :=
  (foldl_proj I Prod.fst (fun p j =>
    let r := I.send nid (I.instOf nid p.1 j)
    (p.1.setInst j r.1, p.2 ++ r.2.map (instFrame j))) (fun _ c => (I.send nid c).1) nid
    (fun _ _ _ => instOf_setInst' I nid _ _ _ _) (fun _ _ => rfl) w.activated hnd (w, []) 0).2

theorem sendAll_msgs (nid : ℕ) (w : Instances I.NodeState) (hnd : w.activated.Nodup) :
    (I.sendAll nid w).2 =
      w.activated.flatMap fun j => (I.send nid (I.instOf nid w j)).2.map (instFrame j) := by
  suffices ∀ (l : List ℕ), l.Nodup → (∀ j ∈ l, j ∈ w.activated) →
      ∀ p : Instances I.NodeState × List ByteString,
      (∀ j ∈ l, I.instOf nid p.1 j = I.instOf nid w j) →
      (l.foldl (fun p j =>
        let r := I.send nid (I.instOf nid p.1 j)
        (p.1.setInst j r.1, p.2 ++ r.2.map (instFrame j))) p).2 =
        p.2 ++ l.flatMap fun j => (I.send nid (I.instOf nid w j)).2.map (instFrame j) by
    have := this w.activated hnd (fun _ h => h) (w, []) (fun _ _ => rfl)
    rw [List.nil_append] at this
    exact this
  intro l
  induction l with
  | nil => intro _ _ p _; simp
  | cons j l ih =>
    intro hnd hl p hp
    obtain ⟨hj, hnd⟩ := List.nodup_cons.1 hnd
    rw [List.foldl_cons, ih hnd (fun k hk => hl k (List.mem_cons_of_mem _ hk))]
    · simp only [List.flatMap_cons, List.append_assoc, hp j List.mem_cons_self]
    · intro k hk
      simp only
      rw [instOf_setInst', ite_eq_right (show k ≠ j from fun h => hj (h ▸ hk)),
        hp k (List.mem_cons_of_mem _ hk)]

theorem localStepAll_inst (nid : ℕ) (w : Instances I.NodeState) (hnd : w.activated.Nodup)
    (i : ℕ) : I.instOf nid (I.localStepAll nid w) i =
      if i ∈ w.activated then I.localStep nid (I.instOf nid w i) else I.instOf nid w i :=
  (foldl_proj I id (fun w j => w.setInst j (I.localStep nid (I.instOf nid w j)))
    (fun _ => I.localStep nid) nid (fun _ _ _ => instOf_setInst' I nid _ _ _ _)
    (fun _ _ => rfl) w.activated hnd w i).1

theorem localStepAll_activated (nid : ℕ) (w : Instances I.NodeState) :
    (I.localStepAll nid w).activated = w.activated := by
  suffices ∀ (l : List ℕ) (w : Instances I.NodeState),
      (l.foldl (fun w j => w.setInst j (I.localStep nid (I.instOf nid w j))) w).activated =
        w.activated from this _ _
  intro l
  induction l with
  | nil => exact fun _ => rfl
  | cons j l ih => intro w; rw [List.foldl_cons, ih]; rfl

end IcgImpl

namespace MvaImplWithRbcIcg

variable [ConsensusInputConfig] (J : MvaImplWithRbcIcg) (I : IcgImpl)

/-- The output step of an instance in `collectOutputs`. -/
def outStep (nid : ℕ) (c : I.NodeState) : I.NodeState :=
  match I.tryOutput nid c with
  | some _ => I.markOutput nid c
  | none => c

theorem collectOutputs_inst (nid : ℕ) (s : J.IcgNodeState I) (hnd : s.2.activated.Nodup)
    (i : ℕ) : I.instOf nid (J.collectOutputs I nid s).2 i =
      if i ∈ s.2.activated then outStep I nid (I.instOf nid s.2 i) else I.instOf nid s.2 i := by
  refine (IcgImpl.foldl_proj I Prod.snd _ (fun _ => outStep I nid) nid (fun a j k => ?_)
    (fun a j => ?_) s.2.activated hnd s i).1
  · unfold outStep
    cases h : I.tryOutput nid (I.instOf nid a.2 j) with
    | some out =>
      simp only
      exact IcgImpl.instOf_setInst' I nid _ _ _ _
    | none =>
      simp only
      split_ifs with hk
      · rw [hk]
      · rfl
  · cases I.tryOutput nid (I.instOf nid a.2 j) <;> rfl

theorem collectOutputs_activated (nid : ℕ) (s : J.IcgNodeState I) :
    (J.collectOutputs I nid s).2.activated = s.2.activated := by
  suffices ∀ (l : List ℕ) (s : J.IcgNodeState I), (l.foldl (fun p i =>
      match I.tryOutput nid (I.instOf nid p.2 i) with
      | some out =>
        (J.icgHandleOutput nid i out p.1, p.2.setInst i (I.markOutput nid (I.instOf nid p.2 i)))
      | none => p) s).2.activated = s.2.activated from this _ _
  intro l
  induction l with
  | nil => exact fun _ => rfl
  | cons j l ih =>
    intro s
    rw [List.foldl_cons, ih]
    cases I.tryOutput nid (I.instOf nid s.2 j) <;> rfl

end MvaImplWithRbcIcg

/-! ### The ICG instances in the fair network trace -/

namespace MvaImplWithRbcIcg

open IndexCoverGather

section IcgNet

variable [ConsensusInputConfig] [ConsensusParticipant] [ConsensusNodeAssump] [ConsensusCommittee]
  [AsksConfig]

variable (J : MvaImplWithRbcIcg) in
/-- `J`, with ICG implemented by `IndexCoverGather.impl` and reliable broadcast by Bracha's
algorithm. -/
abbrev icgM : MvaImpl := (J.withIcg impl).withBracha

variable {J : MvaImplWithRbcIcg}

/-- The state of node `n` in ICG instance `i`. -/
abbrev inode (st : J.icgM.State) (n : ℕ) (i : IcgId) : Node :=
  impl.instOf n (J.icgM.node st n).1.2 i

/-- The message of ICG instance `i` carried by the payload `p` of the network, if any. -/
def decI (i : IcgId) (p : ByteString) : Option Msg :=
  match protoPayload p with
  | some q =>
    match instPayload q with
    | some (j, q') => if j = i then Msg.decode q' else none
    | none => none
  | none => none

/-- Node `src` has sent the message `m` of ICG instance `i`. -/
def SentI (st : J.icgM.State) (i : IcgId) (src : ℕ) (m : Msg) : Prop :=
  ∃ p, (src, p) ∈ st.sent ∧ decI i p = some m

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusNodeAssump] [ConsensusCommittee]
  [AsksConfig] in
@[simp] theorem decI_rbcFrame (i : IcgId) (m : BrachaMsg) : decI i (rbcFrame m) = none := by
  simp [decI]

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusNodeAssump] [ConsensusCommittee]
  [AsksConfig] in
@[simp] theorem decI_protoFrame_slimFrame (src : ℕ) (i : IcgId) (q : ByteString) :
    decI i (protoFrame (slimFrame src q)) = none := by
  simp [decI]

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusNodeAssump] [ConsensusCommittee]
  [AsksConfig] in
theorem decI_protoFrame_instFrame (i j : IcgId) (q : ByteString) :
    decI i (protoFrame (instFrame j q)) = if j = i then Msg.decode q else none := by
  simp [decI]

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusNodeAssump] [ConsensusCommittee]
  [AsksConfig] in
theorem decI_encode (i : IcgId) (m : Msg) :
    decI i (protoFrame (instFrame i m.encode)) = some m := by
  rw [decI_protoFrame_instFrame, ite_eq_left rfl, Msg.decode_encode]

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusNodeAssump] [ConsensusCommittee]
  [AsksConfig] in
theorem protoPayload_of_decI {i : IcgId} {p : ByteString} {m : Msg} (h : decI i p = some m) :
    ∃ q, protoPayload p = some q ∧ ∃ q', instPayload q = some (i, q') ∧ Msg.decode q' = some m := by
  unfold decI at h
  split at h
  · next q hq =>
    split at h
    · next j q' hj =>
      split_ifs at h with hji
      subst hji
      exact ⟨q, hq, q', hj, h⟩
    · cases h
  · cases h

/-- Receiving the message carried by `msg` in instance `i`. -/
def recvI (i : IcgId) (msg : Message) (b : Node) : Node :=
  match decI i msg.2 with
  | some m => { b with received := (msg.1, m) :: b.received }
  | none => b

omit [ConsensusNodeAssump] [AsksConfig] in
theorem inode_doDeliver (nid : ℕ) (msg : Message) (st : J.icgM.State) (n : ℕ) (i : IcgId) :
    inode (J.icgM.doDeliver nid msg st) n i =
      if n = nid then recvI i msg (inode st nid i) else inode st n i := by
  by_cases hn : n = nid
  · subst hn
    rw [ite_eq_left rfl]
    simp only [inode, MvaImpl.node_doDeliver, ite_true]
    change impl.instOf n ((J.withIcg impl).brachaHandleMsg n msg (J.icgM.node st n)).1.2 i = _
    unfold MvaImplWithRBC.brachaHandleMsg recvI
    rcases hr : rbcPayload msg.2 with _ | bm
    · rcases hp : protoPayload msg.2 with _ | q
      · have : decI i msg.2 = none := by simp [decI, hp]
        rw [this]
      · change impl.instOf n (J.icgHandleMsg impl n (msg.1, q) (J.icgM.node st n).1).2 i = _
        unfold icgHandleMsg
        rcases hi : instPayload q with _ | ⟨j, q'⟩
        · have : decI i msg.2 = none := by simp [decI, hp, hi]
          rw [this]
          rcases slimPayload msg.1 q <;> rfl
        · have : decI i msg.2 = if j = i then Msg.decode q' else none := by simp [decI, hp, hi]
          rw [this]
          simp only
          rw [IcgImpl.instOf_setInst']
          by_cases hij : i = j
          · subst hij
            rw [ite_eq_left rfl, ite_eq_left rfl]
            simp only [impl, Node.handleMsg]
            rcases Msg.decode q' <;> rfl
          · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij)]
    · have : decI i msg.2 = none := by simp [decI, protoPayload_eq_none_of_rbcPayload hr]
      rw [this]
  · rw [ite_eq_right hn]
    simp only [inode, MvaImpl.node_doDeliver, ite_eq_right hn]
    rfl

omit [ConsensusNodeAssump] [AsksConfig] in
theorem activated_doDeliver (nid : ℕ) (msg : Message) (st : J.icgM.State) (n : ℕ) :
    (J.icgM.node (J.icgM.doDeliver nid msg st) n).1.2.activated =
      (J.icgM.node st n).1.2.activated := by
  simp only [MvaImpl.node_doDeliver]
  split_ifs with hn
  · subst hn
    simp only [MvaImplWithRBC.brachaHandleMsg]
    rcases rbcPayload msg.2 with _ | bm
    · rcases hp : protoPayload msg.2 with _ | q
      · rfl
      · simp only [icgHandleMsg]
        rcases instPayload q with _ | ⟨j, q'⟩
        · rcases slimPayload msg.1 q <;> rfl
        · rfl
    · rfl
  · rfl

/-- `c` is `b` with more valid votes, for participants. -/
def VoteOnly (b c : Node) : Prop :=
  c.received = b.received ∧ c.raVoted = b.raVoted ∧ c.raReadied = b.raReadied ∧
    c.raOutputs = b.raOutputs ∧ c.withdrawn = b.withdrawn ∧ c.informSent = b.informSent ∧
    c.acked = b.acked ∧ c.prepareSent = b.prepareSent ∧ c.igOutput = b.igOutput ∧
    c.output = b.output ∧ b.validVotes ⊆ c.validVotes ∧
    ∀ j ∈ c.validVotes, j ∈ b.validVotes ∨ j ∈ participants

omit [ConsensusInputConfig] [ConsensusNodeAssump] [ConsensusCommittee] [AsksConfig] in
theorem VoteOnly.refl (b : Node) : VoteOnly b b :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ h => .inl h⟩

omit [ConsensusInputConfig] [ConsensusNodeAssump] [ConsensusCommittee] [AsksConfig] in
theorem VoteOnly.trans {b c d : Node} (h1 : VoteOnly b c) (h2 : VoteOnly c d) : VoteOnly b d := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := h2
  refine ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6,
    b7.trans a7, b8.trans a8, b9.trans a9, b10.trans a10, List.Subset.trans a11 b11,
    fun j hj => ?_⟩
  rcases b12 j hj with hj | hj
  · exact a12 j hj
  · exact .inr hj

omit [ConsensusInputConfig] [ConsensusNodeAssump] [AsksConfig] in
theorem voteAll_inst (nid : ℕ) (reqs : List (IcgId × ℕ)) (w : Instances impl.NodeState)
    (i : IcgId) :
    VoteOnly (impl.instOf nid w i) (impl.instOf nid (impl.voteAll nid reqs w) i) ∧
      (impl.voteAll nid reqs w).activated = w.activated := by
  induction reqs generalizing w with
  | nil => exact ⟨VoteOnly.refl _, rfl⟩
  | cons q reqs ih =>
    have hstep : impl.voteAll nid (q :: reqs) w = impl.voteAll nid reqs
        (if q.1 ∈ w.activated ∧ q.2 ∈ participants then
          w.setInst q.1 (impl.addValidVote nid q.2 (impl.instOf nid w q.1)) else w) := rfl
    rw [hstep]
    by_cases hq : q.1 ∈ w.activated ∧ q.2 ∈ participants
    · rw [ite_eq_left hq]
      obtain ⟨h1, h2⟩ := ih (w.setInst q.1 (impl.addValidVote nid q.2 (impl.instOf nid w q.1)))
      refine ⟨VoteOnly.trans ?_ h1, h2⟩
      rw [IcgImpl.instOf_setInst']
      split_ifs with hi
      · subst hi
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          fun _ h => List.mem_insert_iff.2 (Or.inr h),
          fun j hj => by
            rcases List.mem_insert_iff.1 hj with rfl | hj
            · exact .inr hq.2
            · exact .inl hj⟩
      · exact VoteOnly.refl _
    · rw [ite_eq_right hq]
      exact ih w

omit [ConsensusNodeAssump] [AsksConfig] in
theorem doSend_spec (nid : ℕ) (st : J.icgM.State) :
    ∃ (acts : List IcgId) (reqs : List (IcgId × ℕ)) (ps : List ByteString) (rb : List BrachaMsg),
      (J.icgM.node (J.icgM.doSend nid st) nid).1.2 =
        (impl.sendAll nid (impl.voteAll nid reqs ((J.icgM.node st nid).1.2.activateAll acts))).1 ∧
      (J.icgM.doSend nid st).sent =
        ((ps.map (slimFrame nid) ++ (impl.sendAll nid (impl.voteAll nid reqs
          ((J.icgM.node st nid).1.2.activateAll acts))).2).map protoFrame ++
          rb.map rbcFrame).map (nid, ·) ++ st.sent := by
  have hf : ∀ (l : List (RbcId × ByteString)) (y : (J.withIcg impl).NodeState),
      (l.foldl (fun s o => (J.withIcg impl).rbcHandleDeliver nid o.1 o.2 s) y).2 = y.2 := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons o l ih => exact fun y => (ih _).trans rfl
  set s := J.icgM.node st nid with hs
  set r1 := (J.withIcg impl).rbcActivate nid s.1
  set r2 := (J.withIcg impl).rbcBroadcast nid r1.1
  set p := s.2.prepare nid r1.2 r2.2
  set o := p.1.collectOutputs
  set y := o.2.foldl (fun s o => (J.withIcg impl).rbcHandleDeliver nid o.1 o.2 s) r2.1 with hy'
  have hy : y.2 = s.1.2 := (hf _ _).trans rfl
  have hsend : (J.withIcg impl).send nid y = J.icgSend impl nid (y.1, s.1.2) := by
    rw [← hy]
  have hnode : J.icgM.node (J.icgM.doSend nid st) nid =
      (((J.withIcg impl).send nid y).1, o.1) := by
    rw [MvaImpl.node_doSend, ite_eq_left rfl]
    rfl
  have hsent : (J.icgM.doSend nid st).sent =
      (((J.withIcg impl).send nid y).2.map protoFrame ++ p.2.map rbcFrame).map (nid, ·) ++
        st.sent := rfl
  rw [hsend] at hnode hsent
  exact ⟨_, _, _, p.2, by rw [hnode]; rfl, by rw [hsent]; rfl⟩

omit [ConsensusNodeAssump] [AsksConfig] in
theorem doLocalStep_spec {nid : ℕ} {st : J.icgM.State} {e : J.icgM.NodeState × ℚ}
    (he : e ∈ J.icgM.localStep nid (J.icgM.node st nid)) :
    ∃ x, (J.icgM.node (J.icgM.doLocalStep nid e.1 st) nid).1.2 =
      (J.collectOutputs impl nid (x, impl.localStepAll nid (J.icgM.node st nid).1.2)).2 := by
  obtain ⟨e1, he1, rfl⟩ := List.mem_map.1 he
  obtain ⟨e2, -, rfl⟩ := List.mem_map.1 he1
  refine ⟨e2.1, ?_⟩
  rw [MvaImpl.node_doLocalStep, ite_eq_left rfl]

omit [ConsensusNodeAssump] [AsksConfig] in
theorem inode_doSend (nid : ℕ) (st : J.icgM.State)
    (hnd : (J.icgM.node st nid).1.2.activated.Nodup) :
    ∃ (acts : List IcgId) (reqs : List (IcgId × ℕ)),
      (∀ i, VoteOnly (inode st nid i)
        (impl.instOf nid (impl.voteAll nid reqs ((J.icgM.node st nid).1.2.activateAll acts)) i)) ∧
      (J.icgM.node (J.icgM.doSend nid st) nid).1.2.activated =
        ((J.icgM.node st nid).1.2.activateAll acts).activated ∧
      (∀ i, inode (J.icgM.doSend nid st) nid i =
        if i ∈ ((J.icgM.node st nid).1.2.activateAll acts).activated then
          (Node.sendSteps nid (impl.instOf nid
            (impl.voteAll nid reqs ((J.icgM.node st nid).1.2.activateAll acts)) i)).1
        else
          impl.instOf nid (impl.voteAll nid reqs ((J.icgM.node st nid).1.2.activateAll acts)) i) ∧
      (∀ n i m, SentI (J.icgM.doSend nid st) i n m ↔ SentI st i n m ∨
        (n = nid ∧ i ∈ ((J.icgM.node st nid).1.2.activateAll acts).activated ∧
          m ∈ (Node.sendSteps nid (impl.instOf nid
            (impl.voteAll nid reqs ((J.icgM.node st nid).1.2.activateAll acts)) i)).2)) := by
  obtain ⟨acts, reqs, ps, rb, h1, h2⟩ := doSend_spec nid st
  set w1 := (J.icgM.node st nid).1.2.activateAll acts with hw1
  set w2 := impl.voteAll nid reqs w1 with hw2
  have hnd1 : w1.activated.Nodup := Instances.nodup_activateAll _ _ hnd
  have hact2 : w2.activated = w1.activated := (voteAll_inst nid reqs w1 0).2
  have hnd2 : w2.activated.Nodup := hact2 ▸ hnd1
  refine ⟨acts, reqs, fun i => (voteAll_inst nid reqs w1 i).1, ?_, fun i => ?_, ?_⟩
  · rw [h1, IcgImpl.sendAll_activated impl nid w2 hnd2, hact2]
  · simp only [inode, h1]
    rw [IcgImpl.sendAll_inst impl nid w2 hnd2, hact2]
    rfl
  · intro n i m
    unfold SentI
    rw [h2]
    constructor
    · rintro ⟨p, hp, hdec⟩
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨x, hx, he⟩ := List.mem_map.1 hp
        cases he
        refine .inr ⟨rfl, ?_⟩
        rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          rcases List.mem_append.1 hy with hy | hy
          · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hy
            simp at hdec
          · rw [IcgImpl.sendAll_msgs impl nid w2 hnd2] at hy
            obtain ⟨j, hj, hy⟩ := List.mem_flatMap.1 hy
            obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
            simp only [impl, Node.send, List.mem_map, List.mem_reverse] at hq
            obtain ⟨m', hm', rfl⟩ := hq
            rw [decI_protoFrame_instFrame] at hdec
            split_ifs at hdec with hji
            subst hji
            rw [Msg.decode_encode] at hdec
            cases hdec
            exact ⟨hact2 ▸ hj, hm'⟩
        · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
          simp at hdec
      · exact .inl ⟨p, hp, hdec⟩
    · rintro (⟨p, hp, hdec⟩ | ⟨rfl, hi, hm⟩)
      · exact ⟨p, List.mem_append_right _ hp, hdec⟩
      · refine ⟨protoFrame (instFrame i m.encode), List.mem_append_left _ ?_, decI_encode i m⟩
        refine List.mem_map.2 ⟨_, List.mem_append_left _ (List.mem_map.2
          ⟨instFrame i m.encode, List.mem_append_right _ ?_, rfl⟩), rfl⟩
        rw [IcgImpl.sendAll_msgs impl _ w2 hnd2]
        refine List.mem_flatMap.2 ⟨i, hact2 ▸ hi, List.mem_map.2 ⟨m.encode, ?_, rfl⟩⟩
        simp only [impl, Node.send, List.mem_map, List.mem_reverse]
        exact ⟨m, hm, rfl⟩

omit [ConsensusNodeAssump] [AsksConfig] in
theorem inode_doLocalStep {nid : ℕ} {st : J.icgM.State} {e : J.icgM.NodeState × ℚ}
    (he : e ∈ J.icgM.localStep nid (J.icgM.node st nid))
    (hnd : (J.icgM.node st nid).1.2.activated.Nodup) :
    (J.icgM.node (J.icgM.doLocalStep nid e.1 st) nid).1.2.activated =
        (J.icgM.node st nid).1.2.activated ∧
      ∀ i, inode (J.icgM.doLocalStep nid e.1 st) nid i =
        if i ∈ (J.icgM.node st nid).1.2.activated then
          outStep impl nid (Node.localStep nid (inode st nid i))
        else inode st nid i := by
  obtain ⟨x, hx⟩ := doLocalStep_spec he
  have hla := IcgImpl.localStepAll_activated impl nid (J.icgM.node st nid).1.2
  refine ⟨by rw [hx, collectOutputs_activated, hla], fun i => ?_⟩
  simp only [inode]
  rw [hx, collectOutputs_inst J impl nid _ (by rw [hla]; exact hnd), hla,
    IcgImpl.localStepAll_inst impl nid _ hnd]
  split_ifs <;> rfl

omit [ConsensusNodeAssump] [AsksConfig] in
private theorem inode_frame {st st' : J.icgM.State} {nid : ℕ} {s : J.icgM.NodeState}
    (h : ∀ n, J.icgM.node st' n = if n = nid then s else J.icgM.node st n)
    (hs : s.1.2 = (J.icgM.node st nid).1.2) (n : ℕ) :
    (J.icgM.node st' n).1.2 = (J.icgM.node st n).1.2 := by
  rw [h]
  split_ifs with hn
  · rw [hn]
    exact hs
  · rfl

/-- The steps of the fair network trace, from the point of view of the ICG instances: steps that
do not touch them (and only add messages of byzantine nodes), deliveries, sends and local
steps. -/
theorem icg_step_cases {st st' : J.icgM.State} (h : J.icgM.sem.step st st') :
    ((∀ n, (J.icgM.node st' n).1.2 = (J.icgM.node st n).1.2) ∧
      (∀ n p, (n, p) ∈ st'.sent → (n, p) ∈ st.sent ∨ nodeIsByz n = true) ∧
      st.sent ⊆ st'.sent ∧ st'.delivered = st.delivered) ∨
    (∃ nid msg, msg ∈ st.sent ∧ st' = J.icgM.doDeliver nid msg st) ∨
    (∃ nid, nodeIsByz nid = false ∧ st' = J.icgM.doSend nid st) ∨
    (∃ nid, ∃ e ∈ J.icgM.localStep nid (J.icgM.node st nid), nodeIsByz nid = false ∧
      st' = J.icgM.doLocalStep nid e.1 st) := by
  have hsame : ∀ (x : J.icgM.State), x.sent = st.sent →
      ∀ n p, (n, p) ∈ x.sent → (n, p) ∈ st.sent ∨ nodeIsByz n = true :=
    fun x hx n p hp => .inl (hx ▸ hp)
  cases h with
  | @addValidVote nid v _ =>
    exact .inl ⟨inode_frame (J.icgM.node_doAddValidVote nid v st) rfl, hsame _ rfl,
      List.Subset.refl _, rfl⟩
  | @propose nid v _ =>
    exact .inl ⟨inode_frame (J.icgM.node_doPropose nid v st) rfl, hsame _ rfl,
      List.Subset.refl _, rfl⟩
  | @«return» nid _ _ =>
    exact .inl ⟨inode_frame (J.icgM.node_doReturn nid st) rfl, hsame _ rfl,
      List.Subset.refl _, rfl⟩
  | ofLocal h he =>
    cases h with
    | @deliver nid msg _ _ _ hmsg =>
      rw [List.mem_singleton.1 he]
      exact .inr (.inl ⟨_, _, hmsg, rfl⟩)
    | @send nid _ _ h2 =>
      rw [List.mem_singleton.1 he]
      exact .inr (.inr (.inl ⟨nid, h2, rfl⟩))
    | @localStep nid _ _ h2 =>
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
      exact .inr (.inr (.inr ⟨nid, e0, he0, h2, rfl⟩))
    | @asksActivate nid =>
      rw [List.mem_singleton.1 he]
      exact .inl ⟨inode_frame (J.icgM.node_doAsksActivate nid st) rfl, hsame _ rfl,
        List.Subset.refl _, rfl⟩
    | @asksDeal nid =>
      rw [List.mem_singleton.1 he]
      exact .inl ⟨inode_frame (J.icgM.node_doAsksDeal nid st) rfl, hsame _ rfl,
        List.Subset.refl _, rfl⟩
    | @asksReconstruct nid =>
      rw [List.mem_singleton.1 he]
      exact .inl ⟨inode_frame (J.icgM.node_doAsksReconstruct nid st) rfl, hsame _ rfl,
        List.Subset.refl _, rfl⟩
    | @asksCallEval nid =>
      rw [List.mem_singleton.1 he]
      exact .inl ⟨inode_frame (J.icgM.node_doAsksCallEval nid st) rfl, hsame _ rfl,
        List.Subset.refl _, rfl⟩
    | @crhCallEval nid =>
      rw [List.mem_singleton.1 he]
      exact .inl ⟨inode_frame (J.icgM.node_doCrhCallEval nid st) rfl, hsame _ rfl,
        List.Subset.refl _, rfl⟩
    | @asksDelivDeal nid d =>
      rw [List.mem_singleton.1 he]
      exact .inl ⟨inode_frame (J.icgM.node_doAsksDelivDeal nid d st) rfl, hsame _ rfl,
        List.Subset.refl _, rfl⟩
    | @asksDelivEval nid e v =>
      rw [List.mem_singleton.1 he]
      exact .inl ⟨inode_frame (J.icgM.node_doAsksDelivEval nid e v st) rfl, hsame _ rfl,
        List.Subset.refl _, rfl⟩
    | @crhDelivEval nid str hh =>
      rw [List.mem_singleton.1 he]
      exact .inl ⟨inode_frame (J.icgM.node_doCrhDelivEval nid str hh st) rfl, hsame _ rfl,
        List.Subset.refl _, rfl⟩
    | @byzSend nid payload _ _ h2 =>
      rw [List.mem_singleton.1 he]
      refine .inl ⟨fun _ => rfl, fun n p hp => ?_, List.subset_cons_self _ _, rfl⟩
      rcases List.mem_cons.1 hp with hp | hp
      · cases hp
        exact .inr h2
      · exact .inl hp
    | asksAdversary =>
      obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
      exact .inl ⟨fun _ => rfl, hsame _ rfl, List.Subset.refl _, rfl⟩
    | crhByzCall =>
      rw [List.mem_singleton.1 he]
      exact .inl ⟨fun _ => rfl, hsame _ rfl, List.Subset.refl _, rfl⟩
    | crhFix =>
      rw [List.mem_singleton.1 he]
      exact .inl ⟨fun _ => rfl, hsame _ rfl, List.Subset.refl _, rfl⟩
    | pollReturn =>
      rw [List.mem_singleton.1 he]
      exact .inl ⟨fun _ => rfl, hsame _ rfl, List.Subset.refl _, rfl⟩

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusNodeAssump] [ConsensusCommittee]
  [AsksConfig] in
theorem recvI_same (i : IcgId) (msg : Message) (b : Node) :
    (recvI i msg b).validVotes = b.validVotes ∧ (recvI i msg b).raVoted = b.raVoted ∧
      (recvI i msg b).raReadied = b.raReadied ∧ (recvI i msg b).raOutputs = b.raOutputs ∧
      (recvI i msg b).withdrawn = b.withdrawn ∧ (recvI i msg b).informSent = b.informSent ∧
      (recvI i msg b).acked = b.acked ∧ (recvI i msg b).prepareSent = b.prepareSent ∧
      (recvI i msg b).igOutput = b.igOutput ∧ (recvI i msg b).output = b.output := by
  unfold recvI
  cases decI i msg.2 <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusNodeAssump] [ConsensusCommittee]
  [AsksConfig] in
theorem recvI_received (i : IcgId) (msg : Message) (b : Node) :
    b.received ⊆ (recvI i msg b).received ∧
      ∀ x ∈ (recvI i msg b).received, x ∈ b.received ∨ (x.1 = msg.1 ∧ decI i msg.2 = some x.2) := by
  unfold recvI
  cases h : decI i msg.2 with
  | none => exact ⟨List.Subset.refl _, fun x hx => .inl hx⟩
  | some m =>
    refine ⟨List.subset_cons_self _ _, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact .inr ⟨rfl, rfl⟩
    · exact .inl hx

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusNodeAssump] [ConsensusCommittee]
  [AsksConfig] in
theorem mem_recvI {i : IcgId} {msg : Message} {m : Msg} (b : Node) (h : decI i msg.2 = some m) :
    (msg.1, m) ∈ (recvI i msg b).received := by
  unfold recvI
  rw [h]
  exact List.mem_cons_self

omit [ConsensusInputConfig] [ConsensusNodeAssump] [AsksConfig] in
theorem outStep_same (nid : ℕ) (c : Node) :
    (outStep impl nid c).validVotes = c.validVotes ∧ (outStep impl nid c).received = c.received ∧
      (outStep impl nid c).raVoted = c.raVoted ∧ (outStep impl nid c).raReadied = c.raReadied ∧
      (outStep impl nid c).raOutputs = c.raOutputs ∧
      (outStep impl nid c).withdrawn = c.withdrawn ∧
      (outStep impl nid c).informSent = c.informSent ∧ (outStep impl nid c).acked = c.acked ∧
      (outStep impl nid c).prepareSent = c.prepareSent ∧
      (outStep impl nid c).igOutput = c.igOutput ∧
      (c.output = true → (outStep impl nid c).output = true) := by
  unfold outStep
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩

omit [ConsensusInputConfig] [ConsensusNodeAssump] [ConsensusCommittee] [AsksConfig] in
theorem StepFlags.of_voteOnly {b b2 c : Node} {X : List Msg} (hv : VoteOnly b b2)
    (h : Node.StepFlags b2 c X) : Node.StepFlags b c X := by
  obtain ⟨-, e2, e3, -, e5, e6, e7, e8, -⟩ := hv
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := h
  exact ⟨e2 ▸ f1, e3 ▸ f2, e7 ▸ f3, e5 ▸ f4, e6 ▸ f5, e8 ▸ f6⟩

omit [ConsensusNodeAssump] [AsksConfig] in
/-- The changes of the ICG instances of node `nid` when it sends. -/
theorem send_facts (nid : ℕ) (st : J.icgM.State)
    (hnd : (J.icgM.node st nid).1.2.activated.Nodup) :
    ∃ X : IcgId → List Msg,
      (J.icgM.node (J.icgM.doSend nid st) nid).1.2.activated.Nodup ∧
      (∀ i, i ∈ (J.icgM.node st nid).1.2.activated →
        i ∈ (J.icgM.node (J.icgM.doSend nid st) nid).1.2.activated) ∧
      (∀ n i, n ≠ nid → inode (J.icgM.doSend nid st) n i = inode st n i) ∧
      (∀ n i m, SentI (J.icgM.doSend nid st) i n m ↔ SentI st i n m ∨ (n = nid ∧ m ∈ X i)) ∧
      ∀ i, ∃ b2, VoteOnly (inode st nid i) b2 ∧
        (inode (J.icgM.doSend nid st) nid i).frozen = b2.frozen ∧
        Node.StepFlags b2 (inode (J.icgM.doSend nid st) nid i) (X i) ∧
        ∀ m ∈ X i, Node.MsgOK nid b2 (inode (J.icgM.doSend nid st) nid i) m := by
  obtain ⟨acts, reqs, hvo, hact, hinode, hsent⟩ := inode_doSend nid st hnd
  set w1 := (J.icgM.node st nid).1.2.activateAll acts with hw1
  set w2 := impl.voteAll nid reqs w1 with hw2
  refine ⟨fun i => if i ∈ w1.activated then (Node.sendSteps nid (impl.instOf nid w2 i)).2 else [],
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hact]
    exact Instances.nodup_activateAll _ _ hnd
  · intro i hi
    rw [hact, Instances.mem_activateAll]
    exact .inr hi
  · intro n i hn
    change impl.instOf n (J.icgM.node (J.icgM.doSend nid st) n).1.2 i = _
    rw [MvaImpl.node_doSend, ite_eq_right hn]
  · intro n i m
    rw [hsent]
    by_cases hi : i ∈ w1.activated
    · simp [hi]
    · simp [hi]
  · intro i
    refine ⟨impl.instOf nid w2 i, hvo i, ?_⟩
    by_cases hi : i ∈ w1.activated
    · simp only [hinode i, hi, ↓reduceIte]
      obtain ⟨X, hX, hf⟩ := Node.sendSteps_flags nid (impl.instOf nid w2 i)
      have hok := Node.sendSteps_ok nid (impl.instOf nid w2 i)
      exact ⟨hok.1, hX ▸ hf, hok.2.2.2⟩
    · simp only [hinode i, hi, ↓reduceIte]
      exact ⟨trivial, Node.StepFlags.refl _, by simp⟩

/-- The invariant of the reachable states of the fair network trace, for the ICG instances. -/
structure IInv (st : J.icgM.State) : Prop where
  nodup : ∀ n, (J.icgM.node st n).1.2.activated.Nodup
  recv : ∀ n i src m, (src, m) ∈ (inode st n i).received → SentI st i src m
  deliv : ∀ n i msg m, (n, msg) ∈ st.delivered → decI i msg.2 = some m →
    (msg.1, m) ∈ (inode st n i).received
  votes : ∀ n i, (inode st n i).validVotes ⊆ participants
  withdrawn : ∀ n i, (inode st n i).withdrawn = true → IsQuorum (inode st n i).raOutputs
  raOut : ∀ n i j, j ∈ (inode st n i).raOutputs →
    j ∈ participants ∧ IsQuorum ((inode st n i).senders (.raReady j))
  igOut : ∀ n i out, (inode st n i).igOutput = some out → out ⊆ (inode st n i).raOutputs
  raVoted : ∀ n, nodeIsByz n = false → ∀ i j, j ∈ (inode st n i).raVoted →
    SentI st i n (.raVote j)
  raReadied : ∀ n, nodeIsByz n = false → ∀ i j, j ∈ (inode st n i).raReadied →
    SentI st i n (.raReady j)
  wSent : ∀ n, nodeIsByz n = false → ∀ i, (inode st n i).withdrawn = true →
    SentI st i n .withdraw
  acked : ∀ n, nodeIsByz n = false → ∀ i k, k ∈ (inode st n i).acked → SentI st i n (.ack k)
  informSent : ∀ n, nodeIsByz n = false → ∀ i, (inode st n i).informSent = true →
    ∃ S, SentI st i n (.inform S)
  prepareSent : ∀ n, nodeIsByz n = false → ∀ i, (inode st n i).prepareSent = true →
    ∃ S, SentI st i n (.prepare S)
  inform : ∀ n, nodeIsByz n = false → ∀ i S, SentI st i n (.inform S) →
    (inode st n i).informSent = true ∧ S ⊆ (inode st n i).raOutputs ∧ IsQuorum S
  prepare : ∀ n, nodeIsByz n = false → ∀ i S, SentI st i n (.prepare S) →
    (inode st n i).prepareSent = true ∧ S ⊆ (inode st n i).raOutputs ∧ IsQuorum S
  ack : ∀ n, nodeIsByz n = false → ∀ i k, SentI st i n (.ack k) →
    ∃ S, (k, .inform S) ∈ (inode st n i).received
  informU : ∀ n, nodeIsByz n = false → ∀ i S S', SentI st i n (.inform S) →
    SentI st i n (.inform S') → S = S'
  prepareU : ∀ n, nodeIsByz n = false → ∀ i S S', SentI st i n (.prepare S) →
    SentI st i n (.prepare S') → S = S'

omit [AsksConfig] in
theorem IInv.frame {st st' : J.icgM.State} (h : IInv st)
    (hn : ∀ n, (J.icgM.node st' n).1.2 = (J.icgM.node st n).1.2)
    (hs : ∀ n p, (n, p) ∈ st'.sent → (n, p) ∈ st.sent ∨ nodeIsByz n = true)
    (hsub : st.sent ⊆ st'.sent) (hd : st'.delivered = st.delivered) : IInv st' := by
  have hi : ∀ n i, inode st' n i = inode st n i := fun n i => by
    change impl.instOf n (J.icgM.node st' n).1.2 i = _
    rw [hn]
  have hS : ∀ i src m, SentI st i src m → SentI st' i src m :=
    fun i src m ⟨p, hp, hdec⟩ => ⟨p, hsub hp, hdec⟩
  have hS' : ∀ i n m, nodeIsByz n = false → SentI st' i n m → SentI st i n m := by
    rintro i n m hb ⟨p, hp, hdec⟩
    rcases hs n p hp with hp | hp
    · exact ⟨p, hp, hdec⟩
    · rw [hb] at hp
      cases hp
  refine ⟨fun n => hn n ▸ h.nodup n, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩ <;> try simp only [hi]
  · exact fun n i src m hm => hS _ _ _ (h.recv n i src m hm)
  · exact fun n i msg m hm => h.deliv n i msg m (hd ▸ hm)
  · exact h.votes
  · exact h.withdrawn
  · exact h.raOut
  · exact h.igOut
  · exact fun n hb i j hj => hS _ _ _ (h.raVoted n hb i j hj)
  · exact fun n hb i j hj => hS _ _ _ (h.raReadied n hb i j hj)
  · exact fun n hb i hw => hS _ _ _ (h.wSent n hb i hw)
  · exact fun n hb i k hk => hS _ _ _ (h.acked n hb i k hk)
  · exact fun n hb i hw => (h.informSent n hb i hw).imp fun S => hS _ _ _
  · exact fun n hb i hw => (h.prepareSent n hb i hw).imp fun S => hS _ _ _
  · exact fun n hb i S hS0 => h.inform n hb i S (hS' _ _ _ hb hS0)
  · exact fun n hb i S hS0 => h.prepare n hb i S (hS' _ _ _ hb hS0)
  · exact fun n hb i k hk => h.ack n hb i k (hS' _ _ _ hb hk)
  · exact fun n hb i S S' h1 h2 => h.informU n hb i S S' (hS' _ _ _ hb h1) (hS' _ _ _ hb h2)
  · exact fun n hb i S S' h1 h2 => h.prepareU n hb i S S' (hS' _ _ _ hb h1) (hS' _ _ _ hb h2)

omit [AsksConfig] in
theorem IInv.deliver {st : J.icgM.State} (h : IInv st) {nid : ℕ} {msg : Message}
    (hmsg : msg ∈ st.sent) : IInv (J.icgM.doDeliver nid msg st) := by
  have hi := inode_doDeliver nid msg st
  have hS : ∀ i src m, SentI (J.icgM.doDeliver nid msg st) i src m ↔ SentI st i src m :=
    fun _ _ _ => Iff.rfl
  have hall : ∀ n i, (inode (J.icgM.doDeliver nid msg st) n i).validVotes =
        (inode st n i).validVotes ∧
      (inode (J.icgM.doDeliver nid msg st) n i).raVoted = (inode st n i).raVoted ∧
      (inode (J.icgM.doDeliver nid msg st) n i).raReadied = (inode st n i).raReadied ∧
      (inode (J.icgM.doDeliver nid msg st) n i).raOutputs = (inode st n i).raOutputs ∧
      (inode (J.icgM.doDeliver nid msg st) n i).withdrawn = (inode st n i).withdrawn ∧
      (inode (J.icgM.doDeliver nid msg st) n i).informSent = (inode st n i).informSent ∧
      (inode (J.icgM.doDeliver nid msg st) n i).acked = (inode st n i).acked ∧
      (inode (J.icgM.doDeliver nid msg st) n i).prepareSent = (inode st n i).prepareSent ∧
      (inode (J.icgM.doDeliver nid msg st) n i).igOutput = (inode st n i).igOutput ∧
      (inode (J.icgM.doDeliver nid msg st) n i).output = (inode st n i).output := by
    intro n i
    rw [hi]
    split_ifs with hn
    · subst hn
      exact recvI_same _ _ _
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hrec : ∀ n i, (inode st n i).received ⊆ (inode (J.icgM.doDeliver nid msg st) n i).received ∧
      ∀ x ∈ (inode (J.icgM.doDeliver nid msg st) n i).received, x ∈ (inode st n i).received ∨
        (x.1 = msg.1 ∧ decI i msg.2 = some x.2) := by
    intro n i
    rw [hi]
    split_ifs with hn
    · subst hn
      exact recvI_received _ _ _
    · exact ⟨List.Subset.refl _, fun x hx => .inl hx⟩
  refine ⟨fun n => (activated_doDeliver nid msg st n).symm ▸ h.nodup n, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n i src m hm
    rcases (hrec n i).2 _ hm with hm | ⟨h1, h2⟩
    · exact (hS _ _ _).2 (h.recv n i src m hm)
    · have h1' : src = msg.1 := h1
      exact ⟨msg.2, by rw [h1']; exact hmsg, h2⟩
  · intro n i msg' m hm hd
    rcases List.mem_cons.1 hm with he | hm
    · cases he
      rw [hi, ite_eq_left rfl]
      exact mem_recvI _ hd
    · exact (hrec n i).1 (h.deliv n i msg' m hm hd)
  · intro n i
    rw [(hall n i).1]
    exact h.votes n i
  · intro n i hw
    rw [(hall n i).2.2.2.1]
    exact h.withdrawn n i ((hall n i).2.2.2.2.1 ▸ hw)
  · intro n i j hj
    rw [(hall n i).2.2.2.1] at hj
    obtain ⟨h1, h2⟩ := h.raOut n i j hj
    exact ⟨h1, is_quorum_superset h2 (Node.senders_mono (hrec n i).1 _)⟩
  · intro n i out ho
    rw [(hall n i).2.2.2.1]
    exact h.igOut n i out ((hall n i).2.2.2.2.2.2.2.2.1 ▸ ho)
  · intro n hb i j hj
    exact h.raVoted n hb i j ((hall n i).2.1 ▸ hj)
  · intro n hb i j hj
    exact h.raReadied n hb i j ((hall n i).2.2.1 ▸ hj)
  · intro n hb i hw
    exact h.wSent n hb i ((hall n i).2.2.2.2.1 ▸ hw)
  · intro n hb i k hk
    exact h.acked n hb i k ((hall n i).2.2.2.2.2.2.1 ▸ hk)
  · intro n hb i hw
    exact h.informSent n hb i ((hall n i).2.2.2.2.2.1 ▸ hw)
  · intro n hb i hw
    exact h.prepareSent n hb i ((hall n i).2.2.2.2.2.2.2.1 ▸ hw)
  · intro n hb i S hS0
    rw [(hall n i).2.2.2.2.2.1, (hall n i).2.2.2.1]
    exact h.inform n hb i S hS0
  · intro n hb i S hS0
    rw [(hall n i).2.2.2.2.2.2.2.1, (hall n i).2.2.2.1]
    exact h.prepare n hb i S hS0
  · intro n hb i k hk
    obtain ⟨S, hS0⟩ := h.ack n hb i k hk
    exact ⟨S, (hrec n i).1 hS0⟩
  · exact h.informU
  · exact h.prepareU

omit [AsksConfig] in
theorem IInv.localStep {st : J.icgM.State} (h : IInv st) {nid : ℕ} {e : J.icgM.NodeState × ℚ}
    (he : e ∈ J.icgM.localStep nid (J.icgM.node st nid)) :
    IInv (J.icgM.doLocalStep nid e.1 st) := by
  obtain ⟨hact, hinst⟩ := inode_doLocalStep he (h.nodup nid)
  have hne : ∀ n i, n ≠ nid → inode (J.icgM.doLocalStep nid e.1 st) n i = inode st n i := by
    intro n i hn
    change impl.instOf n (J.icgM.node (J.icgM.doLocalStep nid e.1 st) n).1.2 i = _
    rw [MvaImpl.node_doLocalStep, ite_eq_right hn]
  -- the relation between the old and new states of a node in an instance
  have hrel : ∀ n i, let b := inode st n i; let c := inode (J.icgM.doLocalStep nid e.1 st) n i
      c.validVotes = b.validVotes ∧ c.received = b.received ∧ c.raVoted = b.raVoted ∧
      c.raReadied = b.raReadied ∧ c.withdrawn = b.withdrawn ∧ c.informSent = b.informSent ∧
      c.acked = b.acked ∧ c.prepareSent = b.prepareSent ∧ b.raOutputs ⊆ c.raOutputs ∧
      (∀ j ∈ c.raOutputs, j ∈ b.raOutputs ∨
        (j ∈ participants ∧ IsQuorum (b.senders (.raReady j)))) ∧
      (c.igOutput = b.igOutput ∨ c.igOutput = some c.raOutputs) := by
    intro n i
    by_cases hn : n = nid
    · subst hn
      simp only
      rw [hinst i]
      split_ifs with hi
      · obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, -⟩ :=
          outStep_same n (Node.localStep n (inode st n i))
        obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, -⟩ := Node.localStep_same n (inode st n i)
        have hok := Node.localStep_ok n (inode st n i)
        rw [o1, o2, o3, o4, o5, o6, o7, o8, o9, o10]
        refine ⟨l1, l2, l3, l4, l5, l6, l7, l8, hok.raOutputs_mono, hok.raOutputs, ?_⟩
        rcases hok.igOutput with h1 | h1
        · exact .inl h1
        · exact .inr h1.2
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun j hj => .inl hj,
          .inl rfl⟩
    · simp only
      rw [hne n i hn]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun j hj => .inl hj,
        .inl rfl⟩
  have hS : ∀ i src m, SentI (J.icgM.doLocalStep nid e.1 st) i src m ↔ SentI st i src m :=
    fun _ _ _ => Iff.rfl
  refine ⟨fun n => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hn : n = nid
    · subst hn
      rw [hact]
      exact h.nodup n
    · rw [MvaImpl.node_doLocalStep, ite_eq_right hn]
      exact h.nodup n
  · intro n i src m hm
    exact h.recv n i src m ((hrel n i).2.1 ▸ hm)
  · intro n i msg m hm hd
    rw [(hrel n i).2.1]
    exact h.deliv n i msg m hm hd
  · intro n i
    rw [(hrel n i).1]
    exact h.votes n i
  · intro n i hw
    exact is_quorum_superset (h.withdrawn n i ((hrel n i).2.2.2.2.1 ▸ hw))
      (hrel n i).2.2.2.2.2.2.2.2.1
  · intro n i j hj
    have hs : (inode (J.icgM.doLocalStep nid e.1 st) n i).senders (.raReady j) =
        (inode st n i).senders (.raReady j) := by
      simp only [Node.senders, (hrel n i).2.1]
    rw [hs]
    rcases (hrel n i).2.2.2.2.2.2.2.2.2.1 j hj with hj | hj
    · exact h.raOut n i j hj
    · exact hj
  · intro n i out ho
    rcases (hrel n i).2.2.2.2.2.2.2.2.2.2 with h1 | h1
    · rw [h1] at ho
      exact List.Subset.trans (h.igOut n i out ho) (hrel n i).2.2.2.2.2.2.2.2.1
    · rw [h1] at ho
      cases ho
      exact List.Subset.refl _
  · intro n hb i j hj
    exact h.raVoted n hb i j ((hrel n i).2.2.1 ▸ hj)
  · intro n hb i j hj
    exact h.raReadied n hb i j ((hrel n i).2.2.2.1 ▸ hj)
  · intro n hb i hw
    exact h.wSent n hb i ((hrel n i).2.2.2.2.1 ▸ hw)
  · intro n hb i k hk
    exact h.acked n hb i k ((hrel n i).2.2.2.2.2.2.1 ▸ hk)
  · intro n hb i hw
    exact h.informSent n hb i ((hrel n i).2.2.2.2.2.1 ▸ hw)
  · intro n hb i hw
    exact h.prepareSent n hb i ((hrel n i).2.2.2.2.2.2.2.1 ▸ hw)
  · intro n hb i S hS0
    obtain ⟨h1, h2, h3⟩ := h.inform n hb i S hS0
    exact ⟨(hrel n i).2.2.2.2.2.1 ▸ h1, List.Subset.trans h2 (hrel n i).2.2.2.2.2.2.2.2.1, h3⟩
  · intro n hb i S hS0
    obtain ⟨h1, h2, h3⟩ := h.prepare n hb i S hS0
    exact ⟨(hrel n i).2.2.2.2.2.2.2.1 ▸ h1, List.Subset.trans h2 (hrel n i).2.2.2.2.2.2.2.2.1, h3⟩
  · intro n hb i k hk
    rw [(hrel n i).2.1]
    exact h.ack n hb i k hk
  · exact h.informU
  · exact h.prepareU

omit [AsksConfig] in
theorem IInv.send [ConsensusAssump] {st : J.icgM.State} (h : IInv st) {nid : ℕ}
    (hnid : nodeIsByz nid = false) : IInv (J.icgM.doSend nid st) := by
  obtain ⟨X, hnd', -, hne, hsc, K⟩ := send_facts nid st (h.nodup nid)
  set st' := J.icgM.doSend nid st with hst'
  have hold : ∀ i src m, SentI st i src m → SentI st' i src m :=
    fun i src m hm => (hsc src i m).2 (.inl hm)
  have hother : ∀ n i m, n ≠ nid → SentI st' i n m → SentI st i n m := by
    intro n i m hn hm
    rcases (hsc n i m).1 hm with hm | ⟨rfl, -⟩
    · exact hm
    · exact absurd rfl hn
  -- the facts on the states of `nid`
  have F : ∀ i, ∃ b2 : Node, VoteOnly (inode st nid i) b2 ∧
      (inode st' nid i).validVotes = b2.validVotes ∧
      (inode st' nid i).received = (inode st nid i).received ∧
      (inode st' nid i).raOutputs = (inode st nid i).raOutputs ∧
      (inode st' nid i).igOutput = (inode st nid i).igOutput ∧
      Node.StepFlags (inode st nid i) (inode st' nid i) (X i) ∧
      Node.StepFlags b2 (inode st' nid i) (X i) ∧
      ∀ m ∈ X i, Node.MsgOK nid b2 (inode st' nid i) m := by
    intro i
    obtain ⟨b2, hvo, hfr, hfl, hm⟩ := K i
    obtain ⟨f1, f2, f3, f4, -⟩ := Node.frozen_eq hfr
    obtain ⟨v1, -, -, v4, -, -, -, -, v9, -⟩ := id hvo
    exact ⟨b2, hvo, f1, f2.trans v1, f3.trans v4, f4.trans v9, StepFlags.of_voteOnly hvo hfl,
      hfl, hm⟩
  have hsame : ∀ n i, n ≠ nid → inode st' n i = inode st n i := hne
  have hrecv : ∀ n i, (inode st' n i).received = (inode st n i).received := by
    intro n i
    by_cases hn : n = nid
    · subst hn
      obtain ⟨b2, -, -, h2, -⟩ := F i
      exact h2
    · rw [hsame n i hn]
  have hraOut : ∀ n i, (inode st' n i).raOutputs = (inode st n i).raOutputs := by
    intro n i
    by_cases hn : n = nid
    · subst hn
      obtain ⟨b2, -, -, -, h3, -⟩ := F i
      exact h3
    · rw [hsame n i hn]
  have hsenders : ∀ n i m, (inode st' n i).senders m = (inode st n i).senders m := by
    intro n i m
    simp only [Node.senders, hrecv]
  refine ⟨fun n => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hn : n = nid
    · subst hn
      exact hnd'
    · rw [MvaImpl.node_doSend, ite_eq_right hn]
      exact h.nodup n
  · intro n i src m hm
    rw [hrecv] at hm
    exact hold _ _ _ (h.recv n i src m hm)
  · intro n i msg m hm hd
    rw [hrecv]
    exact h.deliv n i msg m hm hd
  · intro n i j hj
    by_cases hn : n = nid
    · subst hn
      obtain ⟨b2, hvo, h1, -⟩ := F i
      rw [h1] at hj
      rcases hvo.2.2.2.2.2.2.2.2.2.2.2 j hj with hj | hj
      · exact h.votes n i hj
      · exact hj
    · rw [hsame n i hn] at hj
      exact h.votes n i hj
  · intro n i hw
    rw [hraOut]
    by_cases hn : n = nid
    · subst hn
      obtain ⟨b2, hvo, -, -, -, -, hfl, -, hm⟩ := F i
      rcases hfl.withdrawn.2 hw with hw | hw
      · exact h.withdrawn n i hw
      · have := (hm _ hw).2
        rwa [hvo.2.2.2.1] at this
    · rw [hsame n i hn] at hw
      exact h.withdrawn n i hw
  · intro n i j hj
    rw [hraOut] at hj
    rw [hsenders]
    exact h.raOut n i j hj
  · intro n i out ho
    rw [hraOut]
    by_cases hn : n = nid
    · subst hn
      obtain ⟨b2, -, -, -, -, h4, -⟩ := F i
      rw [h4] at ho
      exact h.igOut n i out ho
    · rw [hsame n i hn] at ho
      exact h.igOut n i out ho
  · intro n hb i j hj
    by_cases hn : n = nid
    · subst hn
      obtain ⟨b2, -, -, -, -, -, hfl, -⟩ := F i
      rcases hfl.raVoted.2 j hj with hj | hj
      · exact hold _ _ _ (h.raVoted n hb i j hj)
      · exact (hsc n i _).2 (.inr ⟨rfl, hj⟩)
    · rw [hsame n i hn] at hj
      exact hold _ _ _ (h.raVoted n hb i j hj)
  · intro n hb i j hj
    by_cases hn : n = nid
    · subst hn
      obtain ⟨b2, -, -, -, -, -, hfl, -⟩ := F i
      rcases hfl.raReadied.2 j hj with hj | hj
      · exact hold _ _ _ (h.raReadied n hb i j hj)
      · exact (hsc n i _).2 (.inr ⟨rfl, hj⟩)
    · rw [hsame n i hn] at hj
      exact hold _ _ _ (h.raReadied n hb i j hj)
  · intro n hb i hw
    by_cases hn : n = nid
    · subst hn
      obtain ⟨b2, -, -, -, -, -, hfl, -⟩ := F i
      rcases hfl.withdrawn.2 hw with hw | hw
      · exact hold _ _ _ (h.wSent n hb i hw)
      · exact (hsc n i _).2 (.inr ⟨rfl, hw⟩)
    · rw [hsame n i hn] at hw
      exact hold _ _ _ (h.wSent n hb i hw)
  · intro n hb i k hk
    by_cases hn : n = nid
    · subst hn
      obtain ⟨b2, -, -, -, -, -, hfl, -⟩ := F i
      rcases hfl.acked.2 k hk with hk | hk
      · exact hold _ _ _ (h.acked n hb i k hk)
      · exact (hsc n i _).2 (.inr ⟨rfl, hk⟩)
    · rw [hsame n i hn] at hk
      exact hold _ _ _ (h.acked n hb i k hk)
  · intro n hb i hw
    by_cases hn : n = nid
    · subst hn
      obtain ⟨b2, -, -, -, -, -, hfl, -⟩ := F i
      rcases hfl.informSent.2 hw with hw | ⟨S, hS⟩
      · obtain ⟨S, hS⟩ := h.informSent n hb i hw
        exact ⟨S, hold _ _ _ hS⟩
      · exact ⟨S, (hsc n i _).2 (.inr ⟨rfl, hS⟩)⟩
    · rw [hsame n i hn] at hw
      obtain ⟨S, hS⟩ := h.informSent n hb i hw
      exact ⟨S, hold _ _ _ hS⟩
  · intro n hb i hw
    by_cases hn : n = nid
    · subst hn
      obtain ⟨b2, -, -, -, -, -, hfl, -⟩ := F i
      rcases hfl.prepareSent.2.1 hw with hw | ⟨S, hS⟩
      · obtain ⟨S, hS⟩ := h.prepareSent n hb i hw
        exact ⟨S, hold _ _ _ hS⟩
      · exact ⟨S, (hsc n i _).2 (.inr ⟨rfl, hS⟩)⟩
    · rw [hsame n i hn] at hw
      obtain ⟨S, hS⟩ := h.prepareSent n hb i hw
      exact ⟨S, hold _ _ _ hS⟩
  · intro n hb i S hS
    rw [hraOut]
    by_cases hn : n = nid
    · subst hn
      obtain ⟨b2, hvo, -, -, -, -, hfl, -, hm⟩ := F i
      rcases (hsc n i _).1 hS with hS | ⟨-, hS⟩
      · obtain ⟨h1, h2, h3⟩ := h.inform n hb i S hS
        exact ⟨hfl.informSent.1 h1, h2, h3⟩
      · obtain ⟨h1, h2, -, h4⟩ := hm _ hS
        rw [hvo.2.2.2.1] at h1
        exact ⟨h4, h1 ▸ List.Subset.refl _, h1 ▸ h2⟩
    · rw [hsame n i hn]
      exact h.inform n hb i S (hother n i _ hn hS)
  · intro n hb i S hS
    rw [hraOut]
    by_cases hn : n = nid
    · subst hn
      obtain ⟨b2, hvo, -, -, -, -, hfl, hfl2, hm⟩ := F i
      rcases (hsc n i _).1 hS with hS | ⟨-, hS⟩
      · obtain ⟨h1, h2, h3⟩ := h.prepare n hb i S hS
        exact ⟨hfl.prepareSent.1 h1, h2, h3⟩
      · obtain ⟨h1, h2⟩ := hm _ hS
        have hsend : b2.senders (.ack n) = (inode st n i).senders (.ack n) := by
          simp only [Node.senders, hvo.1]
        rw [hsend] at h2
        rw [hvo.2.2.2.1] at h1
        refine ⟨(hfl2.prepareSent.2.2 S hS).2, h1 ▸ List.Subset.refl _, h1 ▸ ?_⟩
        -- a quorum of `Ack(n)` implies that `n` has sent `Inform` with a quorum of RA outputs
        obtain ⟨k, hk, hkh⟩ := quorum_exists_honest h2
        obtain ⟨-, hkr⟩ := Node.mem_senders.1 hk
        have hkb : nodeIsByz k = false := (node_is_byz_false k).2 hkh
        obtain ⟨S', hS'⟩ := h.ack k hkb i n (h.recv n i k _ hkr)
        obtain ⟨-, h5, h6⟩ := h.inform n hb i S' (h.recv k i n _ hS')
        exact is_quorum_superset h6 h5
    · rw [hsame n i hn]
      exact h.prepare n hb i S (hother n i _ hn hS)
  · intro n hb i k hk
    rw [hrecv]
    by_cases hn : n = nid
    · subst hn
      obtain ⟨b2, hvo, -, -, -, -, -, -, hm⟩ := F i
      rcases (hsc n i _).1 hk with hk | ⟨-, hk⟩
      · exact h.ack n hb i k hk
      · have h1 := hm _ hk
        obtain ⟨s, hs, -⟩ := Node.includedIn_eq_true h1
        refine ⟨s, ?_⟩
        rw [← hvo.1]
        exact Node.informOf_eq_some hs
    · exact h.ack n hb i k (hother n i _ hn hk)
  · intro n hb i S S' h1 h2
    by_cases hn : n = nid
    · subst hn
      obtain ⟨b2, hvo, -, -, -, -, -, -, hm⟩ := F i
      rcases (hsc n i _).1 h1 with h1 | ⟨-, h1⟩ <;> rcases (hsc n i _).1 h2 with h2 | ⟨-, h2⟩
      · exact h.informU n hb i S S' h1 h2
      · have := (h.inform n hb i S h1).1
        have h3 := (hm _ h2).2.2.1
        rw [hvo.2.2.2.2.2.1, this] at h3
        cases h3
      · have := (h.inform n hb i S' h2).1
        have h3 := (hm _ h1).2.2.1
        rw [hvo.2.2.2.2.2.1, this] at h3
        cases h3
      · exact (hm _ h1).1.trans (hm _ h2).1.symm
    · exact h.informU n hb i S S' (hother n i _ hn h1) (hother n i _ hn h2)
  · intro n hb i S S' h1 h2
    by_cases hn : n = nid
    · subst hn
      obtain ⟨b2, hvo, -, -, -, -, -, hfl2, hm⟩ := F i
      rcases (hsc n i _).1 h1 with h1 | ⟨-, h1⟩ <;> rcases (hsc n i _).1 h2 with h2 | ⟨-, h2⟩
      · exact h.prepareU n hb i S S' h1 h2
      · have := (h.prepare n hb i S h1).1
        have h3 := (hfl2.prepareSent.2.2 S' h2).1
        rw [hvo.2.2.2.2.2.2.2.1, this] at h3
        cases h3
      · have := (h.prepare n hb i S' h2).1
        have h3 := (hfl2.prepareSent.2.2 S h1).1
        rw [hvo.2.2.2.2.2.2.2.1, this] at h3
        cases h3
      · exact (hm _ h1).1.trans (hm _ h2).1.symm
    · exact h.prepareU n hb i S S' (hother n i _ hn h1) (hother n i _ hn h2)

omit [ConsensusNodeAssump] [AsksConfig] in
theorem inode_init (n : ℕ) (i : IcgId) : inode J.icgM.init n i = Node.init := by
  have : (J.icgM.node J.icgM.init n).1.2 = Instances.init := by
    simp [MvaImpl.node, MvaImpl.init]
  simp only [inode, IcgImpl.instOf, this, Instances.inst_init]
  rfl

omit [AsksConfig] in
theorem iInv_init : IInv J.icgM.init := by
  have hS : ∀ i src m, ¬ SentI J.icgM.init i src m := by
    rintro i src m ⟨p, hp, -⟩
    cases hp
  have hD : ∀ x, x ∉ J.icgM.init.delivered := fun x hx => by cases hx
  refine ⟨fun n => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (try simp only [inode_init]) <;> try simp [Node.init, hS, hD]
  · have : (J.icgM.node J.icgM.init n).1.2 = Instances.init := by
      simp [MvaImpl.node, MvaImpl.init]
    rw [this]
    exact List.nodup_nil

theorem iInv_of_valid [ConsensusAssump] {st : J.icgM.State} (h : J.icgM.sem.ValidState st) :
    IInv st := by
  induction h with
  | init => exact iInv_init
  | step _ hstep ih =>
    rcases icg_step_cases hstep with ⟨h1, h2, h3, h4⟩ | ⟨nid, msg, hmsg, rfl⟩ | ⟨nid, hb, rfl⟩ |
      ⟨nid, e, he, hb, rfl⟩
    · exact ih.frame h1 h2 h3 h4
    · exact ih.deliver hmsg
    · exact ih.send hb
    · exact ih.localStep he

/-- `c` extends `b`. -/
structure NGrows (b c : Node) : Prop where
  validVotes : b.validVotes ⊆ c.validVotes
  received : b.received ⊆ c.received
  raOutputs : b.raOutputs ⊆ c.raOutputs
  mono : Node.Mono b c
  igOutput : ∀ o, b.igOutput = some o → c.igOutput = some o
  output : b.output = true → c.output = true

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusNodeAssump] [ConsensusCommittee]
  [AsksConfig] in
theorem NGrows.refl (b : Node) : NGrows b b :=
  ⟨List.Subset.refl _, List.Subset.refl _, List.Subset.refl _,
    (Node.StepFlags.refl b).mono, fun _ h => h, id⟩

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusNodeAssump] [ConsensusCommittee]
  [AsksConfig] in
theorem NGrows.trans {b c d : Node} (h1 : NGrows b c) (h2 : NGrows c d) : NGrows b d :=
  ⟨List.Subset.trans h1.validVotes h2.validVotes, List.Subset.trans h1.received h2.received,
    List.Subset.trans h1.raOutputs h2.raOutputs, h1.mono.trans h2.mono,
    fun o h => h2.igOutput o (h1.igOutput o h), fun h => h2.output (h1.output h)⟩

theorem step_grows [ConsensusAssump] {st st' : J.icgM.State} (h : IInv st)
    (hs : J.icgM.sem.step st st') :
    (∀ n i, NGrows (inode st n i) (inode st' n i)) ∧
      (∀ n, (J.icgM.node st n).1.2.activated ⊆ (J.icgM.node st' n).1.2.activated) ∧
      st.sent ⊆ st'.sent := by
  rcases icg_step_cases hs with ⟨h1, -, h3, -⟩ | ⟨nid, msg, -, rfl⟩ | ⟨nid, hb, rfl⟩ |
    ⟨nid, e, he, hb, rfl⟩
  · refine ⟨fun n i => ?_, fun n => by rw [h1 n], h3⟩
    have : inode st' n i = inode st n i := by
      change impl.instOf n (J.icgM.node st' n).1.2 i = _
      rw [h1]
    rw [this]
    exact NGrows.refl _
  · refine ⟨fun n i => ?_, fun n => by rw [activated_doDeliver], List.Subset.refl _⟩
    rw [inode_doDeliver]
    split_ifs with hn
    · subst hn
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := recvI_same i msg (inode st n i)
      exact ⟨e1 ▸ List.Subset.refl _, (recvI_received i msg _).1, e4 ▸ List.Subset.refl _,
        Node.Mono.of_eq e2 e3 e7 e5 e6 e8, fun o ho => e9 ▸ ho, fun ho => e10 ▸ ho⟩
    · exact NGrows.refl _
  · obtain ⟨X, -, hact, hne, -, K⟩ := send_facts nid st (h.nodup nid)
    refine ⟨fun n i => ?_, fun n => ?_, List.subset_append_right _ _⟩
    · by_cases hn : n = nid
      · subst hn
        obtain ⟨b2, hvo, hfr, hfl, -⟩ := K i
        obtain ⟨f1, f2, f3, f4, f5⟩ := Node.frozen_eq hfr
        obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, -⟩ := id hvo
        exact ⟨f1 ▸ v11, f2 ▸ v1 ▸ List.Subset.refl _, f3 ▸ v4 ▸ List.Subset.refl _,
          (Node.Mono.of_eq v2 v3 v7 v5 v6 v8).trans hfl.mono, fun o ho => f4 ▸ v9 ▸ ho,
          fun ho => f5 ▸ v10 ▸ ho⟩
      · rw [hne n i hn]
        exact NGrows.refl _
    · by_cases hn : n = nid
      · subst hn
        exact fun x hx => hact x hx
      · rw [MvaImpl.node_doSend, ite_eq_right hn]
  · obtain ⟨hact, hinst⟩ := inode_doLocalStep he (h.nodup nid)
    refine ⟨fun n i => ?_, fun n => ?_, List.Subset.refl _⟩
    · by_cases hn : n = nid
      · subst hn
        rw [hinst i]
        split_ifs
        · obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11⟩ :=
            outStep_same n (Node.localStep n (inode st n i))
          obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9⟩ := Node.localStep_same n (inode st n i)
          refine ⟨by rw [o1, l1], by rw [o2, l2], ?_, Node.Mono.of_eq (o3.trans l3) (o4.trans l4)
            (o8.trans l7) (o6.trans l5) (o7.trans l6) (o9.trans l8), fun o ho => ?_,
            fun ho => o11 (l9 ▸ ho)⟩
          · rw [o5]
            exact (Node.localStep_ok n _).raOutputs_mono
          · rw [o10]
            exact Node.localStep_igOutput_some ho
        · exact NGrows.refl _
      · have : inode (J.icgM.doLocalStep nid e.1 st) n i = inode st n i := by
          change impl.instOf n (J.icgM.node (J.icgM.doLocalStep nid e.1 st) n).1.2 i = _
          rw [MvaImpl.node_doLocalStep, ite_eq_right hn]
        rw [this]
        exact NGrows.refl _
    · by_cases hn : n = nid
      · subst hn
        rw [hact]
      · rw [MvaImpl.node_doLocalStep, ite_eq_right hn]

theorem reach_grows [ConsensusAssump] {st st' : J.icgM.State} (hv : J.icgM.sem.ValidState st)
    (hr : J.icgM.sem.Reachable st st') :
    (∀ n i, NGrows (inode st n i) (inode st' n i)) ∧
      (∀ n, (J.icgM.node st n).1.2.activated ⊆ (J.icgM.node st' n).1.2.activated) ∧
      st.sent ⊆ st'.sent := by
  induction hr with
  | refl => exact ⟨fun _ _ => NGrows.refl _, fun _ => List.Subset.refl _, List.Subset.refl _⟩
  | @tail mid st' hmid hstep ih =>
    obtain ⟨h1, h2, h3⟩ := step_grows (iInv_of_valid (valid_reach_valid hv hmid)) hstep
    exact ⟨fun n i => (ih.1 n i).trans (h1 n i), fun n => List.Subset.trans (ih.2.1 n) (h2 n),
      List.Subset.trans ih.2.2 h3⟩

omit [ConsensusNodeAssump] [AsksConfig] in
theorem SentI.mono {st st' : J.icgM.State} (h : st.sent ⊆ st'.sent) {i : IcgId} {src : ℕ}
    {m : Msg} (hm : SentI st i src m) : SentI st' i src m := by
  obtain ⟨p, hp, hd⟩ := hm
  exact ⟨p, h hp, hd⟩

omit [AsksConfig] in
/-- The effect of a send on an activated instance. -/
theorem send_inst {st : J.icgM.State} {nid : ℕ} {i : IcgId} (h : IInv st)
    (hi : i ∈ (J.icgM.node st nid).1.2.activated) :
    ∃ b2, VoteOnly (inode st nid i) b2 ∧
      inode (J.icgM.doSend nid st) nid i = (Node.sendSteps nid b2).1 := by
  obtain ⟨acts, reqs, hvo, -, hinode, -⟩ := inode_doSend nid st (h.nodup nid)
  have hmem : i ∈ ((J.icgM.node st nid).1.2.activateAll acts).activated :=
    (Instances.mem_activateAll _ _ _).2 (.inr hi)
  refine ⟨_, hvo i, ?_⟩
  simp only [hinode i, hmem, ↓reduceIte]

omit [AsksConfig] in
/-- The effect of a local step on an activated instance. -/
theorem local_inst {st : J.icgM.State} {nid : ℕ} {i : IcgId} {e : J.icgM.NodeState × ℚ}
    (h : IInv st) (he : e ∈ J.icgM.localStep nid (J.icgM.node st nid))
    (hi : i ∈ (J.icgM.node st nid).1.2.activated) :
    inode (J.icgM.doLocalStep nid e.1 st) nid i =
      outStep impl nid (Node.localStep nid (inode st nid i)) := by
  rw [(inode_doLocalStep he (h.nodup nid)).2 i, ite_eq_left hi]

end IcgNet

end MvaImplWithRbcIcg

/-! ### Liveness -/

namespace MvaImplWithRbcIcg

open IndexCoverGather

section Liveness

variable [ConsensusInputConfig] [ConsensusParticipant] [ConsensusNodeAssump] [ConsensusCommittee]
  [ConsensusAssump] [AsksConfig] {J : MvaImplWithRbcIcg}

/-- The relation between the states of the fair network trace and of `J`: the composition of the
refinement relations of Bracha's algorithm and of `withIcg`. -/
def RelX (s : J.icgM.State) (sJ : J.State) : Prop :=
  ∃ sW, MvaImplWithRBC.Sim (J := J.withIcg impl) s sW ∧ ∃ σ, IcgSim (J := J) refinement sW sJ σ

omit [AsksConfig] in
theorem RelX.spec {s : J.icgM.State} {sJ : J.State} (h : RelX s sJ) :
    ∃ σ : IcgId → impl.State, (∀ n i, inode s n i = impl.node (σ i) n) ∧
      (∀ i, Inv (σ i) ∧ Ref (σ i) (sJ.2.inst i)) ∧
      ∀ n i, (i ∈ (J.icgM.node s n).1.2.activated ↔ (n, i) ∈ sJ.2.activations) := by
  obtain ⟨sW, hS, σ, hI⟩ := h
  refine ⟨σ, fun n i => ?_, hI.refine, fun n i => ?_⟩
  · rw [hI.inode i n]
    simp only [inode, hS.node n]
    rfl
  · rw [← hI.act n i, hS.node n]

omit [AsksConfig] in
theorem RelX.act {s : J.icgM.State} {sJ : J.State} (h : RelX s sJ) (n : ℕ) (i : IcgId) :
    i ∈ (J.icgM.node s n).1.2.activated ↔ (n, i) ∈ sJ.2.activations := by
  obtain ⟨σ, -, -, h3⟩ := h.spec
  exact h3 n i

omit [AsksConfig] in
theorem RelX.votes {s : J.icgM.State} {sJ : J.State} (h : RelX s sJ) (n : ℕ) (i : IcgId)
    (j : ℕ) : j ∈ (inode s n i).validVotes ↔ (n, j) ∈ (sJ.2.inst i).validVotes := by
  obtain ⟨σ, h1, h2, -⟩ := h.spec
  rw [h1]
  exact (h2 i).2.base.votes n j

omit [AsksConfig] in
theorem RelX.output {s : J.icgM.State} {sJ : J.State} (h : RelX s sJ) (n : ℕ) (i : IcgId) :
    (inode s n i).output = true ↔ (sJ.2.inst i).outputs.lookup n ≠ none := by
  obtain ⟨σ, h1, h2, -⟩ := h.spec
  rw [h1]
  exact (h2 i).2.base.outputs n

omit [AsksConfig] in
/-- An RA output of an honest node has been validated by an honest participant. -/
theorem RelX.raOut_voted {s : J.icgM.State} {sJ : J.State} (h : RelX s sJ) {n : ℕ} {i : IcgId}
    {j : ℕ} (hn : nodeIsByz n = false) (hj : j ∈ (inode s n i).raOutputs) :
    ∃ v, v ∈ participants ∧ nodeIsByz v = false ∧ j ∈ (inode s v i).validVotes := by
  obtain ⟨σ, h1, h2, -⟩ := h.spec
  rw [h1] at hj
  obtain ⟨V, hV, hvote⟩ := (h2 i).1.raOut_votes ((node_is_byz_false n).1 hn) hj
  obtain ⟨wq, hwq, hsub, hhon⟩ := quorum_exists_honest_weak_quorum hV
  obtain ⟨v, hv, -⟩ := weak_quorum_exists_honest hwq
  obtain ⟨hvp, hvh⟩ := hhon v hv
  refine ⟨v, hvp, (node_is_byz_false v).2 hvh, ?_⟩
  rw [h1]
  exact (h2 i).1.just v hvh _ (hvote v (hsub hv) hvh)

variable {m : ℕ → List (Dist J.icgM.State)} {bigStep smallStep : ℕ}

/-- Every honest node has activated instance `i`. -/
def Act (i : IcgId) (s : J.icgM.State) : Prop :=
  ∀ n, n ∈ participants → nodeIsByz n = false → i ∈ (J.icgM.node s n).1.2.activated

theorem Act.reach {i : IcgId} {s s' : J.icgM.State} (hv : J.icgM.sem.ValidState s)
    (hr : J.icgM.sem.Reachable s s') (h : Act i s) : Act i s' :=
  fun n h1 h2 => (reach_grows hv hr).2.1 n (h n h1 h2)

omit [ConsensusAssump] in
/-- Chaining two eventual guarantees, under a stable assumption `G`. -/
theorem chainG (hfair : FairNetworkTrace J.icgM m bigStep smallStep)
    {G P Q R : J.icgM.State → Prop} {t1 t2 : ℕ}
    (hG : ∀ s s', J.icgM.sem.ValidState s → J.icgM.sem.Reachable s s' → G s → G s')
    (h1 : BoundedEventual m (fun s s' => G s → P s → Q s') t1)
    (h2 : BoundedEventual m (fun s s' => G s → Q s → R s') t2) :
    BoundedEventual m (fun s s' => G s → P s → R s') (t1 + t2) :=
  bounded_eventual_bounded_eventual hfair.sgt
    (fun s s' _ hv hr1 _ hA hB hg hp => hB (hG s s' hv hr1 hg) (hA hg hp)) h1 h2

omit [ConsensusAssump] in
/-- Carrying a stable property through an eventual guarantee. -/
theorem carry (hfair : FairNetworkTrace J.icgM m bigStep smallStep)
    {G C P Q : J.icgM.State → Prop} {t : ℕ}
    (hC : ∀ s s', J.icgM.sem.ValidState s → J.icgM.sem.Reachable s s' → C s → C s')
    (h : BoundedEventual m (fun s s' => G s → P s → Q s') t) :
    BoundedEventual m (fun s s' => G s → C s ∧ P s → C s' ∧ Q s') t :=
  bounded_eventual_imp hfair.sgt (fun s s' hv hr hA hg hcp => ⟨hC s s' hv hr hcp.1, hA hg hcp.2⟩) h

theorem act_stable (i : IcgId) : ∀ s s' : J.icgM.State, J.icgM.sem.ValidState s →
    J.icgM.sem.Reachable s s' → Act i s → Act i s' := fun _ _ hv hr h => h.reach hv hr

/-! #### Valid votes -/

/-- The propagation of valid votes, at the level of `J`. -/
def VoteSpread (i : IcgId) (st st' : J.State) : Prop :=
  (∀ n, n ∈ participants → nodeIsByz n = false → (n, i) ∈ st.2.activations) →
    ∀ n n' x, n ∈ participants → nodeIsByz n = false → n' ∈ participants →
      nodeIsByz n' = false → (n, x) ∈ (st.2.inst i).validVotes → (n', x) ∈ (st'.2.inst i).validVotes

theorem phase_vote (hfair : FairNetworkTrace J.icgM m bigStep smallStep)
    {mJ : ℕ → List (Dist J.State)} (sgtJ : SegmentTrace J.probSem mJ)
    (href : SgtRefinement m mJ RelX) {i : IcgId} {voteDelay : ℕ}
    (hvote : BoundedEventual mJ (VoteSpread i) voteDelay) :
    BoundedEventual m (fun s s' => Act i s → ∀ h, h ∈ participants → nodeIsByz h = false →
      ∀ n, n ∈ participants → nodeIsByz n = false →
        (inode s h i).validVotes ⊆ (inode s' n i).validVotes) voteDelay := by
  refine bounded_eventual_refine sgtJ hfair.sgt (sgt_refinement_sym.1 href) ?_ hvote
  intro sJ sJ' s s' _ _ hA _ _ hr hr' hact h h1 h2 n hn1 hn2 j hj
  rw [RelX.votes hr']
  rw [RelX.votes hr] at hj
  exact hA (fun k hk1 hk2 => (hr.act k i).1 (hact k hk1 hk2)) h n j h1 h2 hn1 hn2 hj

omit [ConsensusAssump] in
theorem valid_doSend {t : J.icgM.State} (hv : J.icgM.sem.ValidState t) {n : ℕ}
    (hn1 : n ∈ participants) (hn2 : nodeIsByz n = false) :
    J.icgM.sem.ValidState (J.icgM.doSend n t) :=
  .step hv (MvaImpl.Step.ofLocal (MvaImpl.LocalProbStep.send hn1 hn2) List.mem_cons_self)

omit [ConsensusAssump] in
theorem valid_doLocalStep {t : J.icgM.State} (hv : J.icgM.sem.ValidState t) {n : ℕ}
    (hn1 : n ∈ participants) (hn2 : nodeIsByz n = false) {e : J.icgM.NodeState × ℚ}
    (he : e ∈ J.icgM.localStep n (J.icgM.node t n)) :
    J.icgM.sem.ValidState (J.icgM.doLocalStep n e.1 t) :=
  .step hv (MvaImpl.Step.ofLocal (e := (J.icgM.doLocalStep n e.1 t, e.2))
    (MvaImpl.LocalProbStep.localStep hn1 hn2) (List.mem_map.2 ⟨e, he, rfl⟩))

omit [ConsensusAssump] [AsksConfig] in
/-- Messages sent by honest participants at `s`, delivered by `t`, have been received. -/
theorem recv_of_sent {s t : J.icgM.State} (ht : IInv t) {n k : ℕ} {i : IcgId} {msg : Msg}
    (hd : ∀ x ∈ s.sent, x.1 ∈ participants → nodeIsByz x.1 = false → (n, x) ∈ t.delivered)
    (hk1 : k ∈ participants) (hk2 : nodeIsByz k = false) (hs : SentI s i k msg) :
    (k, msg) ∈ (inode t n i).received := by
  obtain ⟨p, hp, hdec⟩ := hs
  exact ht.deliv n i (k, p) msg (hd _ hp hk1 hk2) hdec

omit [ConsensusAssump] [ConsensusInputConfig] [ConsensusCommittee] [AsksConfig] in
theorem mem_honestSet {k : ℕ} (hk : k ∈ honestSet) : k ∈ participants ∧ nodeIsByz k = false :=
  ⟨((honest_set_correct k).1 hk).1, (node_is_byz_false k).2 ((honest_set_correct k).1 hk).2⟩

/-- RA: once every honest node has voted for `j`, every honest node sends `RAReady(j)` within
`bigStep + smallStep`. -/
theorem phase_raReady_vote (hfair : FairNetworkTrace J.icgM m bigStep smallStep) (i : IcgId) :
    BoundedEventual m (fun s s'' => Act i s → ∀ j, j ∈ participants →
      (∀ k, k ∈ participants → nodeIsByz k = false → SentI s i k (.raVote j)) →
      ∀ n, n ∈ participants → nodeIsByz n = false → SentI s'' i n (.raReady j))
      (bigStep + smallStep) := by
  refine bounded_eventual_imp hfair.sgt ?_ (round_send hfair)
  intro s s'' hv _ hround hact j hj hvote n hn1 hn2
  obtain ⟨t, hst, hts, hdel⟩ := hround n hn1 hn2
  have hvt := valid_reach_valid hv hst
  have ht := iInv_of_valid hvt
  have hq : IsQuorum ((inode t n i).senders (.raVote j)) :=
    is_quorum_superset honest_set_quorum fun k hk => Node.mem_senders.2
      ⟨(mem_honestSet hk).1, recv_of_sent ht hdel (mem_honestSet hk).1 (mem_honestSet hk).2
        (hvote k (mem_honestSet hk).1 (mem_honestSet hk).2)⟩
  obtain ⟨b2, hvo, heq⟩ := send_inst ht (hact.reach hv hst n hn1 hn2)
  have hs : b2.senders (.raVote j) = (inode t n i).senders (.raVote j) := by
    simp only [Node.senders, hvo.1]
  have hrd : j ∈ (inode (J.icgM.doSend n t) n i).raReadied := by
    rw [heq]
    exact Node.raReadied_sendSteps hj (.inl (hs ▸ hq))
  have hv' := valid_doSend hvt hn1 hn2
  exact SentI.mono (reach_grows hv' hts).2.2 ((iInv_of_valid hv').raReadied n hn2 i j hrd)

/-- RA: once a weak quorum of honest nodes has sent `RAReady(j)`, every honest node sends
`RAReady(j)` within `bigStep + smallStep`. -/
theorem phase_raReady_weak (hfair : FairNetworkTrace J.icgM m bigStep smallStep) (i : IcgId) :
    BoundedEventual m (fun s s'' => Act i s → ∀ j, j ∈ participants →
      (∃ wq, IsWeakQuorum wq ∧ ∀ k ∈ wq, k ∈ participants ∧ nodeIsByz k = false ∧
        SentI s i k (.raReady j)) →
      ∀ n, n ∈ participants → nodeIsByz n = false → SentI s'' i n (.raReady j))
      (bigStep + smallStep) := by
  refine bounded_eventual_imp hfair.sgt ?_ (round_send hfair)
  intro s s'' hv _ hround hact j hj ⟨wq, hwq, hready⟩ n hn1 hn2
  obtain ⟨t, hst, hts, hdel⟩ := hround n hn1 hn2
  have hvt := valid_reach_valid hv hst
  have ht := iInv_of_valid hvt
  have hq : IsWeakQuorum ((inode t n i).senders (.raReady j)) :=
    is_weak_quorum_superset hwq fun k hk => Node.mem_senders.2
      ⟨(hready k hk).1, recv_of_sent ht hdel (hready k hk).1 (hready k hk).2.1 (hready k hk).2.2⟩
  obtain ⟨b2, hvo, heq⟩ := send_inst ht (hact.reach hv hst n hn1 hn2)
  have hs : b2.senders (.raReady j) = (inode t n i).senders (.raReady j) := by
    simp only [Node.senders, hvo.1]
  have hrd : j ∈ (inode (J.icgM.doSend n t) n i).raReadied := by
    rw [heq]
    exact Node.raReadied_sendSteps hj (.inr (hs ▸ hq))
  have hv' := valid_doSend hvt hn1 hn2
  exact SentI.mono (reach_grows hv' hts).2.2 ((iInv_of_valid hv').raReadied n hn2 i j hrd)

/-- RA: once every honest node has sent `RAReady(j)`, every honest node outputs `j` within
`bigStep + smallStep`. -/
theorem phase_raOutput (hfair : FairNetworkTrace J.icgM m bigStep smallStep) (i : IcgId) :
    BoundedEventual m (fun s s'' => Act i s → ∀ j, j ∈ participants →
      (∀ k, k ∈ participants → nodeIsByz k = false → SentI s i k (.raReady j)) →
      ∀ n, n ∈ participants → nodeIsByz n = false → j ∈ (inode s'' n i).raOutputs)
      (bigStep + smallStep) := by
  refine bounded_eventual_imp hfair.sgt ?_ (round_localStep hfair)
  intro s s'' hv _ hround hact j hj hready n hn1 hn2
  obtain ⟨t, e, he, hst, hts, hdel⟩ := hround n hn1 hn2
  have hvt := valid_reach_valid hv hst
  have ht := iInv_of_valid hvt
  have hq : IsQuorum ((inode t n i).senders (.raReady j)) :=
    is_quorum_superset honest_set_quorum fun k hk => Node.mem_senders.2
      ⟨(mem_honestSet hk).1, recv_of_sent ht hdel (mem_honestSet hk).1 (mem_honestSet hk).2
        (hready k (mem_honestSet hk).1 (mem_honestSet hk).2)⟩
  have hout : j ∈ (inode (J.icgM.doLocalStep n e.1 t) n i).raOutputs := by
    rw [local_inst ht he (hact.reach hv hst n hn1 hn2),
      (outStep_same n (Node.localStep n (inode t n i))).2.2.2.2.1]
    exact Node.mem_raOutputs_localStep hj hq
  exact ((reach_grows (valid_doLocalStep hvt hn1 hn2 he) hts).1 n i).raOutputs hout

/-- RA totality: once an honest node has output `j`, every honest node outputs `j` within
`2 * (bigStep + smallStep)`. -/
theorem phase_raTotal (hfair : FairNetworkTrace J.icgM m bigStep smallStep) (i : IcgId) :
    BoundedEventual m (fun s s'' => Act i s → ∀ j,
      (∃ n0, nodeIsByz n0 = false ∧ j ∈ (inode s n0 i).raOutputs) →
      ∀ n, n ∈ participants → nodeIsByz n = false → j ∈ (inode s'' n i).raOutputs)
      (bigStep + smallStep + (bigStep + smallStep)) := by
  refine bounded_eventual_bounded_eventual hfair.sgt ?_ (phase_raReady_weak hfair i)
    (phase_raOutput hfair i)
  intro s s' s'' hv hr1 _ hA hB hact j ⟨n0, hn0, hj⟩ n hn1 hn2
  have hs := iInv_of_valid hv
  obtain ⟨hjp, hq⟩ := hs.raOut n0 i j hj
  obtain ⟨wq, hwq, hsub, hhon⟩ := quorum_exists_honest_weak_quorum hq
  refine hB (hact.reach hv hr1) j hjp (hA hact j hjp ⟨wq, hwq, fun k hk => ?_⟩) n hn1 hn2
  have hkb : nodeIsByz k = false := (node_is_byz_false k).2 (hhon k hk).2
  exact ⟨(hhon k hk).1, hkb, hs.recv n0 i k _ (Node.mem_senders.1 (hsub hk)).2⟩

/-- RA validity: once every honest node has voted for `j`, every honest node outputs `j` within
`2 * (bigStep + smallStep)`. -/
theorem phase_raValid (hfair : FairNetworkTrace J.icgM m bigStep smallStep) (i : IcgId) :
    BoundedEventual m (fun s s'' => Act i s → ∀ j, j ∈ participants →
      (∀ k, k ∈ participants → nodeIsByz k = false → SentI s i k (.raVote j)) →
      ∀ n, n ∈ participants → nodeIsByz n = false → j ∈ (inode s'' n i).raOutputs)
      (bigStep + smallStep + (bigStep + smallStep)) :=
  bounded_eventual_bounded_eventual hfair.sgt
    (fun _ _ _ hv hr1 _ hA hB hact j hj hvote => hB (hact.reach hv hr1) j hj (hA hact j hj hvote))
    (phase_raReady_vote hfair i) (phase_raOutput hfair i)

omit [ConsensusInputConfig] [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig] in
theorem mono_sendSteps (nid : ℕ) (b : Node) : Node.Mono b (Node.sendSteps nid b).1 :=
  ((Node.adv_stage0 b).trans (Node.adv_stage1 nid b)).1

/-- Within `voteDelay + smallStep`, every honest node has withdrawn, or voted in RA for every index
that an honest node had validated at the start. -/
theorem phase_raVote (hfair : FairNetworkTrace J.icgM m bigStep smallStep)
    {mJ : ℕ → List (Dist J.State)} (sgtJ : SegmentTrace J.probSem mJ)
    (href : SgtRefinement m mJ RelX) {i : IcgId} {voteDelay : ℕ}
    (hvote : BoundedEventual mJ (VoteSpread i) voteDelay) :
    BoundedEventual m (fun s s'' => Act i s → ∀ h, h ∈ participants → nodeIsByz h = false →
      ∀ j ∈ (inode s h i).validVotes, ∀ n, n ∈ participants → nodeIsByz n = false →
        SentI s'' i n (.raVote j) ∨ (inode s'' n i).withdrawn = true)
      (voteDelay + smallStep) := by
  refine bounded_eventual_bounded_eventual hfair.sgt ?_ (phase_vote hfair sgtJ href hvote)
    (eventually_send hfair)
  intro s s' s'' hv hr1 _ hA hB hact h hh1 hh2 j hj n hn1 hn2
  obtain ⟨t, hst, hts⟩ := hB n hn1 hn2
  have hv' := valid_reach_valid hv hr1
  have hvt := valid_reach_valid hv' hst
  have ht := iInv_of_valid hvt
  have hjp : j ∈ participants := (iInv_of_valid hv).votes h i hj
  have hjt : j ∈ (inode t n i).validVotes :=
    ((reach_grows hv' hst).1 n i).validVotes (hA hact h hh1 hh2 n hn1 hn2 hj)
  obtain ⟨b2, hvo, heq⟩ := send_inst ht ((hact.reach hv hr1).reach hv' hst n hn1 hn2)
  have hvd := valid_doSend hvt hn1 hn2
  have hg := (reach_grows hvd hts).1 n i
  rcases Node.raVoted_sendSteps (nid := n) hjp (hvo.2.2.2.2.2.2.2.2.2.2.1 hjt) with h1 | h1
  · rw [← heq] at h1
    exact .inl (SentI.mono (reach_grows hvd hts).2.2 ((iInv_of_valid hvd).raVoted n hn2 i j h1))
  · refine .inr (hg.mono.withdrawn ?_)
    rw [heq]
    exact (mono_sendSteps n b2).withdrawn h1

/-- Every honest node gets a quorum of RA outputs. -/
theorem phase_raQuorum (hfair : FairNetworkTrace J.icgM m bigStep smallStep)
    {mJ : ℕ → List (Dist J.State)} (sgtJ : SegmentTrace J.probSem mJ)
    (href : SgtRefinement m mJ RelX) {i : IcgId} {voteDelay : ℕ}
    (hvote : BoundedEventual mJ (VoteSpread i) voteDelay) :
    BoundedEventual m (fun s s'' => Act i s →
      (∀ n, n ∈ participants → nodeIsByz n = false → IsQuorum (inode s n i).validVotes) →
      ∀ n, n ∈ participants → nodeIsByz n = false → IsQuorum (inode s'' n i).raOutputs)
      (voteDelay + smallStep + (bigStep + smallStep + (bigStep + smallStep))) := by
  refine bounded_eventual_bounded_eventual hfair.sgt ?_ (phase_raVote hfair sgtJ href hvote)
    (bounded_eventual_conjunction (phase_raTotal hfair i) (phase_raValid hfair i))
  intro s s' s'' hv hr1 _ hA hB hact hq n hn1 hn2
  have hv' := valid_reach_valid hv hr1
  have hact' := hact.reach hv hr1
  obtain ⟨h0, hh0⟩ := honest_set_nonempty
  obtain ⟨hh1, hh2⟩ := mem_honestSet hh0
  by_cases hw : ∃ k, k ∈ participants ∧ nodeIsByz k = false ∧ (inode s' k i).withdrawn = true
  · obtain ⟨k, -, hk2, hk3⟩ := hw
    exact is_quorum_superset ((iInv_of_valid hv').withdrawn k i hk3)
      fun j hj => hB.1 hact' j ⟨k, hk2, hj⟩ n hn1 hn2
  · push Not at hw
    refine is_quorum_superset (hq h0 hh1 hh2) fun j hj => ?_
    refine hB.2 hact' j ((iInv_of_valid hv).votes h0 i hj) (fun k hk1 hk2 => ?_) n hn1 hn2
    rcases hA hact h0 hh1 hh2 j hj k hk1 hk2 with h | h
    · exact h
    · exact absurd h (hw k hk1 hk2)

/-- Every honest node withdraws, and receives `Withdraw` from a quorum. -/
theorem phase_withdraw (hfair : FairNetworkTrace J.icgM m bigStep smallStep) (i : IcgId) :
    BoundedEventual m (fun s s'' => Act i s →
      (∀ n, n ∈ participants → nodeIsByz n = false → IsQuorum (inode s n i).raOutputs) →
      ∀ n, n ∈ participants → nodeIsByz n = false → IsQuorum ((inode s'' n i).senders .withdraw))
      (smallStep + bigStep) := by
  refine bounded_eventual_bounded_eventual hfair.sgt ?_ (eventually_send hfair) hfair.delivery
  intro s s' s'' hv hr1 hr2 hA hB hact hq n hn1 hn2
  have hv' := valid_reach_valid hv hr1
  have hv'' := valid_reach_valid hv' hr2
  refine is_quorum_superset honest_set_quorum fun k hk => ?_
  obtain ⟨hk1, hk2⟩ := mem_honestSet hk
  obtain ⟨t, hst, hts⟩ := hA k hk1 hk2
  have hvt := valid_reach_valid hv hst
  have ht := iInv_of_valid hvt
  obtain ⟨b2, hvo, heq⟩ := send_inst ht (hact.reach hv hst k hk1 hk2)
  have hvd := valid_doSend hvt hk1 hk2
  have hw : (inode (J.icgM.doSend k t) k i).withdrawn = true := by
    rw [heq]
    refine Node.withdrawn_sendSteps ?_
    rw [hvo.2.2.2.1]
    exact is_quorum_superset (hq k hk1 hk2) ((reach_grows hv hst).1 k i).raOutputs
  obtain ⟨p, hp, hdec⟩ :=
    SentI.mono (reach_grows hvd hts).2.2 ((iInv_of_valid hvd).wSent k hk2 i hw)
  exact Node.mem_senders.2 ⟨hk1, (iInv_of_valid hv'').deliv n i (k, p) _
    (hB _ hp hk1 hk2 n hn1 hn2) hdec⟩

/-- Every honest node sends `Inform`. -/
theorem phase_inform (hfair : FairNetworkTrace J.icgM m bigStep smallStep) (i : IcgId) :
    BoundedEventual m (fun s s' => Act i s →
      (∀ n, n ∈ participants → nodeIsByz n = false → IsQuorum (inode s n i).raOutputs) →
      ∀ k, k ∈ participants → nodeIsByz k = false → ∃ S, SentI s' i k (.inform S)) smallStep := by
  refine bounded_eventual_imp hfair.sgt ?_ (eventually_send hfair)
  intro s s' hv _ hA hact hq k hk1 hk2
  obtain ⟨t, hst, hts⟩ := hA k hk1 hk2
  have hvt := valid_reach_valid hv hst
  have ht := iInv_of_valid hvt
  obtain ⟨b2, hvo, heq⟩ := send_inst ht (hact.reach hv hst k hk1 hk2)
  have hvd := valid_doSend hvt hk1 hk2
  have hw : (inode (J.icgM.doSend k t) k i).informSent = true := by
    rw [heq]
    refine Node.informSent_sendSteps ?_
    rw [hvo.2.2.2.1]
    exact is_quorum_superset (hq k hk1 hk2) ((reach_grows hv hst).1 k i).raOutputs
  obtain ⟨S, hS⟩ := (iInv_of_valid hvd).informSent k hk2 i hw
  exact ⟨S, SentI.mono (reach_grows hvd hts).2.2 hS⟩

omit [ConsensusAssump] in
/-- Delivery within `bigStep`, extended to `2 * (bigStep + smallStep)`. -/
theorem delivery_ext (hfair : FairNetworkTrace J.icgM m bigStep smallStep) :
    BoundedEventual m (fun st st' => ∀ msg ∈ st.sent, msg.1 ∈ participants →
      nodeIsByz msg.1 = false → ∀ nid, nid ∈ participants → nodeIsByz nid = false →
        (nid, msg) ∈ st'.delivered) (bigStep + smallStep + (bigStep + smallStep)) :=
  bounded_eventual_extension hfair.sgt
    (fun s s' s'' _ _ hr2 h msg hmsg h1 h2 nid hn1 hn2 =>
      J.icgM.delivered_reach hr2 (h msg hmsg h1 h2 nid hn1 hn2)) hfair.delivery (by omega)

/-- The sets of messages sent by honest nodes are delivered, and become IG-validated. -/
theorem phase_sets (hfair : FairNetworkTrace J.icgM m bigStep smallStep) (i : IcgId)
    (mk : List ℕ → Msg)
    (hmk : ∀ (st : J.icgM.State), J.icgM.sem.ValidState st → ∀ k, nodeIsByz k = false →
      ∀ S, SentI st i k (mk S) → S ⊆ (inode st k i).raOutputs) :
    BoundedEventual m (fun s s'' => Act i s →
      (∀ k, k ∈ participants → nodeIsByz k = false → ∃ S, SentI s i k (mk S)) →
      ∀ n k, n ∈ participants → nodeIsByz n = false → k ∈ participants → nodeIsByz k = false →
        ∃ S, (k, mk S) ∈ (inode s'' n i).received ∧ S ⊆ (inode s'' n i).raOutputs)
      (bigStep + smallStep + (bigStep + smallStep)) := by
  refine bounded_eventual_imp hfair.sgt ?_
    (bounded_eventual_conjunction (delivery_ext hfair) (phase_raTotal hfair i))
  intro s s'' hv hr ⟨hdel, htot⟩ hact hsent n k hn1 hn2 hk1 hk2
  obtain ⟨S, hS⟩ := hsent k hk1 hk2
  refine ⟨S, ?_, fun j hj => htot hact j ⟨k, hk2, hmk s hv k hk2 S hS hj⟩ n hn1 hn2⟩
  obtain ⟨p, hp, hdec⟩ := hS
  exact (iInv_of_valid (valid_reach_valid hv hr)).deliv n i (k, p) _ (hdel _ hp hk1 hk2 n hn1 hn2)
    hdec

/-- Every honest node acknowledges the `Inform` sets of the honest nodes. -/
theorem phase_ack (hfair : FairNetworkTrace J.icgM m bigStep smallStep) (i : IcgId) :
    BoundedEventual m (fun s s' => Act i s →
      (∀ n k, n ∈ participants → nodeIsByz n = false → k ∈ participants → nodeIsByz k = false →
        ∃ S, (k, .inform S) ∈ (inode s n i).received ∧ S ⊆ (inode s n i).raOutputs) →
      ∀ n k, n ∈ participants → nodeIsByz n = false → k ∈ participants → nodeIsByz k = false →
        SentI s' i n (.ack k)) smallStep := by
  refine bounded_eventual_imp hfair.sgt ?_ (eventually_send hfair)
  intro s s' hv _ hA hact hinf n k hn1 hn2 hk1 hk2
  obtain ⟨t, hst, hts⟩ := hA n hn1 hn2
  have hvt := valid_reach_valid hv hst
  have ht := iInv_of_valid hvt
  have hg := (reach_grows hv hst).1 n i
  obtain ⟨S, hS1, hS2⟩ := hinf n k hn1 hn2 hk1 hk2
  have hSt : SentI t i k (.inform S) := ht.recv n i k _ (hg.received hS1)
  obtain ⟨-, hS3, hS4⟩ := ht.inform k hk2 i S hSt
  have hio : (inode t n i).informOf k = some S :=
    Node.informOf_eq (hg.received hS1) ⟨hS4, fun x hx => (ht.raOut k i x (hS3 hx)).1⟩
      fun S' h => ht.informU k hk2 i S' S (ht.recv n i k _ h) hSt
  obtain ⟨b2, hvo, heq⟩ := send_inst ht (hact.reach hv hst n hn1 hn2)
  have hio2 : b2.informOf k = some S := by
    rw [← hio]
    simp only [Node.informOf, hvo.1]
  have hack : k ∈ (inode (J.icgM.doSend n t) n i).acked := by
    rw [heq]
    refine Node.acked_sendSteps hk1 ?_
    rw [hio2, hvo.2.2.2.1]
    exact Node.includedIn_some (List.Subset.trans hS2 hg.raOutputs)
  have hvd := valid_doSend hvt hn1 hn2
  exact SentI.mono (reach_grows hvd hts).2.2 ((iInv_of_valid hvd).acked n hn2 i k hack)

/-- Every honest node receives `Ack` from the honest nodes and sends `Prepare`. -/
theorem phase_prepare (hfair : FairNetworkTrace J.icgM m bigStep smallStep) (i : IcgId) :
    BoundedEventual m (fun s s'' => Act i s →
      (∀ n k, n ∈ participants → nodeIsByz n = false → k ∈ participants → nodeIsByz k = false →
        SentI s i n (.ack k)) →
      ∀ k, k ∈ participants → nodeIsByz k = false → ∃ S, SentI s'' i k (.prepare S))
      (bigStep + smallStep) := by
  refine bounded_eventual_imp hfair.sgt ?_ (round_send hfair)
  intro s s'' hv _ hround hact hack k hk1 hk2
  obtain ⟨t, hst, hts, hdel⟩ := hround k hk1 hk2
  have hvt := valid_reach_valid hv hst
  have ht := iInv_of_valid hvt
  have hq : IsQuorum ((inode t k i).senders (.ack k)) :=
    is_quorum_superset honest_set_quorum fun n hn => Node.mem_senders.2
      ⟨(mem_honestSet hn).1, recv_of_sent ht hdel (mem_honestSet hn).1 (mem_honestSet hn).2
        (hack n k (mem_honestSet hn).1 (mem_honestSet hn).2 hk1 hk2)⟩
  obtain ⟨b2, hvo, heq⟩ := send_inst ht (hact.reach hv hst k hk1 hk2)
  have hs : b2.senders (.ack k) = (inode t k i).senders (.ack k) := by
    simp only [Node.senders, hvo.1]
  have hp : (inode (J.icgM.doSend k t) k i).prepareSent = true := by
    rw [heq]
    exact Node.prepareSent_sendSteps (hs ▸ hq)
  have hvd := valid_doSend hvt hk1 hk2
  obtain ⟨S, hS⟩ := (iInv_of_valid hvd).prepareSent k hk2 i hp
  exact ⟨S, SentI.mono (reach_grows hvd hts).2.2 hS⟩

/-- Every honest node outputs in IG. -/
theorem phase_ig (hfair : FairNetworkTrace J.icgM m bigStep smallStep) (i : IcgId) :
    BoundedEventual m (fun s s' => Act i s →
      (∀ n k, n ∈ participants → nodeIsByz n = false → k ∈ participants → nodeIsByz k = false →
        ∃ S, (k, .prepare S) ∈ (inode s n i).received ∧ S ⊆ (inode s n i).raOutputs) →
      ∀ n, n ∈ participants → nodeIsByz n = false → (inode s' n i).igOutput ≠ none) smallStep := by
  refine bounded_eventual_imp hfair.sgt ?_ (eventually_localStep hfair)
  intro s s' hv _ hA hact hprep n hn1 hn2
  obtain ⟨t, e, he, hst, hts⟩ := hA n hn1 hn2
  have hvt := valid_reach_valid hv hst
  have ht := iInv_of_valid hvt
  have hg := (reach_grows hv hst).1 n i
  have hq : IsQuorum (inode t n i).prepared := by
    refine is_quorum_superset honest_set_quorum fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := mem_honestSet hk
    obtain ⟨S, hS1, hS2⟩ := hprep n k hn1 hn2 hk1 hk2
    have hSt : SentI t i k (.prepare S) := ht.recv n i k _ (hg.received hS1)
    obtain ⟨-, hS3, hS4⟩ := ht.prepare k hk2 i S hSt
    have hpo : (inode t n i).prepareOf k = some S :=
      Node.prepareOf_eq (hg.received hS1) ⟨hS4, fun x hx => (ht.raOut k i x (hS3 hx)).1⟩
        fun S' h => ht.prepareU k hk2 i S' S (ht.recv n i k _ h) hSt
    simp only [Node.prepared, List.mem_filter, hpo]
    exact ⟨hk1, Node.includedIn_some (List.Subset.trans hS2 hg.raOutputs)⟩
  have hig : (inode (J.icgM.doLocalStep n e.1 t) n i).igOutput ≠ none := by
    rw [local_inst ht he (hact.reach hv hst n hn1 hn2),
      (outStep_same n (Node.localStep n (inode t n i))).2.2.2.2.2.2.2.2.2.1]
    exact Node.igOutput_localStep hq
  obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 hig
  rw [((reach_grows (valid_doLocalStep hvt hn1 hn2 he) hts).1 n i).igOutput o ho]
  simp

/-- The indices of the IG outputs are validated by every honest node. -/
theorem phase_outVotes (hfair : FairNetworkTrace J.icgM m bigStep smallStep)
    {mJ : ℕ → List (Dist J.State)} (sgtJ : SegmentTrace J.probSem mJ)
    (href : SgtRefinement m mJ RelX) {i : IcgId} {voteDelay : ℕ}
    (hvote : BoundedEventual mJ (VoteSpread i) voteDelay) :
    BoundedEventual m (fun s s' => Act i s →
      (∀ n, n ∈ participants → nodeIsByz n = false → (inode s n i).igOutput ≠ none) →
      ∀ n, n ∈ participants → nodeIsByz n = false → ∃ out, (inode s' n i).igOutput = some out ∧
        ∀ j ∈ out, j ∈ (inode s' n i).validVotes) voteDelay := by
  refine bounded_eventual_imp hfair.sgt ?_ (bounded_eventual_with_always hfair.sgt
    (always_of_sgt_refinement href) (phase_vote hfair sgtJ href hvote))
  rintro s s' hv hr ⟨⟨sJ, hR⟩, -, hA⟩ hact hig n hn1 hn2
  obtain ⟨out, hout⟩ := Option.ne_none_iff_exists'.1 (hig n hn1 hn2)
  refine ⟨out, ((reach_grows hv hr).1 n i).igOutput out hout, fun j hj => ?_⟩
  obtain ⟨v, hv1, hv2, hv3⟩ := hR.raOut_voted hn2 ((iInv_of_valid hv).igOut n i out hout hj)
  exact hA hact v hv1 hv2 n hn1 hn2 hv3

/-- Every honest node outputs. -/
theorem phase_output (hfair : FairNetworkTrace J.icgM m bigStep smallStep) (i : IcgId) :
    BoundedEventual m (fun s s' => Act i s →
      (∀ n, n ∈ participants → nodeIsByz n = false →
        IsQuorum ((inode s n i).senders .withdraw) ∧ ∃ out, (inode s n i).igOutput = some out ∧
          ∀ j ∈ out, j ∈ (inode s n i).validVotes) →
      ∀ n, n ∈ participants → nodeIsByz n = false → (inode s' n i).output = true) smallStep := by
  refine bounded_eventual_imp hfair.sgt ?_ (eventually_localStep hfair)
  intro s s' hv _ hA hact hpre n hn1 hn2
  obtain ⟨t, e, he, hst, hts⟩ := hA n hn1 hn2
  have hvt := valid_reach_valid hv hst
  have ht := iInv_of_valid hvt
  have hg := (reach_grows hv hst).1 n i
  obtain ⟨hw, out, hout, hvv⟩ := hpre n hn1 hn2
  obtain ⟨l1, l2, -, -, -, -, -, -, l9⟩ := Node.localStep_same n (inode t n i)
  have hout' : (inode t n i).igOutput = some out := hg.igOutput out hout
  have ho : (outStep impl n (Node.localStep n (inode t n i))).output = true := by
    by_cases hb : (inode t n i).output = true
    · exact (outStep_same n _).2.2.2.2.2.2.2.2.2.2 (l9 ▸ hb)
    · have htry : impl.tryOutput n (Node.localStep n (inode t n i)) = some out := by
        refine Node.tryOutput_of (nid := n) (by rw [l9]; simpa using hb) ?_
          (Node.localStep_igOutput_some hout') ?_
        · have : (Node.localStep n (inode t n i)).senders .withdraw =
              (inode t n i).senders .withdraw := by simp only [Node.senders, l2]
          rw [this]
          exact is_quorum_superset hw (Node.senders_mono hg.received _)
        · intro j hj
          rw [l1]
          exact hg.validVotes (hvv j hj)
      unfold outStep
      rw [htry]
      rfl
  have h1 : (inode (J.icgM.doLocalStep n e.1 t) n i).output = true := by
    rw [local_inst ht he (hact.reach hv hst n hn1 hn2)]
    exact ho
  exact ((reach_grows (valid_doLocalStep hvt hn1 hn2 he) hts).1 n i).output h1

theorem qw_stable (i : IcgId) {s s' : J.icgM.State} (hv : J.icgM.sem.ValidState s)
    (hr : J.icgM.sem.Reachable s s')
    (h : ∀ n, n ∈ participants → nodeIsByz n = false → IsQuorum ((inode s n i).senders .withdraw)) :
    ∀ n, n ∈ participants → nodeIsByz n = false → IsQuorum ((inode s' n i).senders .withdraw) :=
  fun n h1 h2 => is_quorum_superset (h n h1 h2)
    (Node.senders_mono ((reach_grows hv hr).1 n i).received _)

theorem qa_stable (i : IcgId) {s s' : J.icgM.State} (hv : J.icgM.sem.ValidState s)
    (hr : J.icgM.sem.Reachable s s')
    (h : ∀ n, n ∈ participants → nodeIsByz n = false → IsQuorum (inode s n i).raOutputs) :
    ∀ n, n ∈ participants → nodeIsByz n = false → IsQuorum (inode s' n i).raOutputs :=
  fun n h1 h2 => is_quorum_superset (h n h1 h2) ((reach_grows hv hr).1 n i).raOutputs

end Liveness

/-- The time bound of the liveness of ICG. -/
def icgDelay (bigStep smallStep voteDelay : ℕ) : ℕ :=
  2 * voteDelay + 8 * (bigStep + smallStep) + 5 * smallStep

section LivenessMain

variable [ConsensusInputConfig] [ConsensusParticipant] [ConsensusNodeAssump] [ConsensusCommittee]
  [ConsensusAssump] [AsksConfig] {J : MvaImplWithRbcIcg} {m : ℕ → List (Dist J.icgM.State)}
  {bigStep smallStep : ℕ}

/-- Liveness of ICG, on the fair network trace. -/
theorem icg_liveness_net (hfair : FairNetworkTrace J.icgM m bigStep smallStep)
    {mJ : ℕ → List (Dist J.State)} (sgtJ : SegmentTrace J.probSem mJ)
    (href : SgtRefinement m mJ RelX) (i : IcgId) {voteDelay : ℕ}
    (hvote : BoundedEventual mJ (VoteSpread i) voteDelay) :
    BoundedEventual m (fun s s' => Act i s →
      (∀ n, n ∈ participants → nodeIsByz n = false → IsQuorum (inode s n i).validVotes) →
      ∀ n, n ∈ participants → nodeIsByz n = false → (inode s' n i).output = true)
      (icgDelay bigStep smallStep voteDelay) := by
  have c1 := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s'' => Act i s →
      (∀ n, n ∈ participants → nodeIsByz n = false → IsQuorum (inode s n i).validVotes) →
      (∀ n, n ∈ participants → nodeIsByz n = false → IsQuorum (inode s'' n i).raOutputs) ∧
      ∀ n, n ∈ participants → nodeIsByz n = false → IsQuorum ((inode s'' n i).senders .withdraw))
    (fun s s' s'' hv hr1 hr2 hA hB hact hvq =>
      ⟨qa_stable i (valid_reach_valid hv hr1) hr2 (hA hact hvq),
        hB (hact.reach hv hr1) (hA hact hvq)⟩)
    (phase_raQuorum hfair sgtJ href hvote) (phase_withdraw hfair i)
  have c2 := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s'' => Act i s →
      (∀ n, n ∈ participants → nodeIsByz n = false → IsQuorum (inode s n i).validVotes) →
      (∀ n, n ∈ participants → nodeIsByz n = false → IsQuorum ((inode s'' n i).senders .withdraw)) ∧
      ∀ k, k ∈ participants → nodeIsByz k = false → ∃ S, SentI s'' i k (.inform S))
    (fun s s' s'' hv hr1 hr2 hA hB hact hvq =>
      ⟨qw_stable i (valid_reach_valid hv hr1) hr2 (hA hact hvq).2,
        hB (hact.reach hv hr1) (hA hact hvq).1⟩) c1 (phase_inform hfair i)
  have c3 := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s'' => Act i s →
      (∀ n, n ∈ participants → nodeIsByz n = false → IsQuorum (inode s n i).validVotes) →
      (∀ n, n ∈ participants → nodeIsByz n = false → IsQuorum ((inode s'' n i).senders .withdraw)) ∧
      ∀ n k, n ∈ participants → nodeIsByz n = false → k ∈ participants → nodeIsByz k = false →
        ∃ S, (k, .inform S) ∈ (inode s'' n i).received ∧ S ⊆ (inode s'' n i).raOutputs)
    (fun s s' s'' hv hr1 hr2 hA hB hact hvq =>
      ⟨qw_stable i (valid_reach_valid hv hr1) hr2 (hA hact hvq).1,
        hB (hact.reach hv hr1) (hA hact hvq).2⟩) c2
    (phase_sets hfair i Msg.inform fun st hst k hk S hS =>
      ((iInv_of_valid hst).inform k hk i S hS).2.1)
  have c4 := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s'' => Act i s →
      (∀ n, n ∈ participants → nodeIsByz n = false → IsQuorum (inode s n i).validVotes) →
      (∀ n, n ∈ participants → nodeIsByz n = false → IsQuorum ((inode s'' n i).senders .withdraw)) ∧
      ∀ n k, n ∈ participants → nodeIsByz n = false → k ∈ participants → nodeIsByz k = false →
        SentI s'' i n (.ack k))
    (fun s s' s'' hv hr1 hr2 hA hB hact hvq =>
      ⟨qw_stable i (valid_reach_valid hv hr1) hr2 (hA hact hvq).1,
        hB (hact.reach hv hr1) (hA hact hvq).2⟩) c3 (phase_ack hfair i)
  have c5 := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s'' => Act i s →
      (∀ n, n ∈ participants → nodeIsByz n = false → IsQuorum (inode s n i).validVotes) →
      (∀ n, n ∈ participants → nodeIsByz n = false → IsQuorum ((inode s'' n i).senders .withdraw)) ∧
      ∀ k, k ∈ participants → nodeIsByz k = false → ∃ S, SentI s'' i k (.prepare S))
    (fun s s' s'' hv hr1 hr2 hA hB hact hvq =>
      ⟨qw_stable i (valid_reach_valid hv hr1) hr2 (hA hact hvq).1,
        hB (hact.reach hv hr1) (hA hact hvq).2⟩) c4 (phase_prepare hfair i)
  have c6 := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s'' => Act i s →
      (∀ n, n ∈ participants → nodeIsByz n = false → IsQuorum (inode s n i).validVotes) →
      (∀ n, n ∈ participants → nodeIsByz n = false → IsQuorum ((inode s'' n i).senders .withdraw)) ∧
      ∀ n k, n ∈ participants → nodeIsByz n = false → k ∈ participants → nodeIsByz k = false →
        ∃ S, (k, .prepare S) ∈ (inode s'' n i).received ∧ S ⊆ (inode s'' n i).raOutputs)
    (fun s s' s'' hv hr1 hr2 hA hB hact hvq =>
      ⟨qw_stable i (valid_reach_valid hv hr1) hr2 (hA hact hvq).1,
        hB (hact.reach hv hr1) (hA hact hvq).2⟩) c5
    (phase_sets hfair i Msg.prepare fun st hst k hk S hS =>
      ((iInv_of_valid hst).prepare k hk i S hS).2.1)
  have c7 := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s'' => Act i s →
      (∀ n, n ∈ participants → nodeIsByz n = false → IsQuorum (inode s n i).validVotes) →
      (∀ n, n ∈ participants → nodeIsByz n = false → IsQuorum ((inode s'' n i).senders .withdraw)) ∧
      ∀ n, n ∈ participants → nodeIsByz n = false → (inode s'' n i).igOutput ≠ none)
    (fun s s' s'' hv hr1 hr2 hA hB hact hvq =>
      ⟨qw_stable i (valid_reach_valid hv hr1) hr2 (hA hact hvq).1,
        hB (hact.reach hv hr1) (hA hact hvq).2⟩) c6 (phase_ig hfair i)
  have c8 := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s'' => Act i s →
      (∀ n, n ∈ participants → nodeIsByz n = false → IsQuorum (inode s n i).validVotes) →
      ∀ n, n ∈ participants → nodeIsByz n = false →
        IsQuorum ((inode s'' n i).senders .withdraw) ∧ ∃ out, (inode s'' n i).igOutput = some out ∧
          ∀ j ∈ out, j ∈ (inode s'' n i).validVotes)
    (fun s s' s'' hv hr1 hr2 hA hB hact hvq n hn1 hn2 =>
      ⟨qw_stable i (valid_reach_valid hv hr1) hr2 (hA hact hvq).1 n hn1 hn2,
        hB (hact.reach hv hr1) (hA hact hvq).2 n hn1 hn2⟩) c7
    (phase_outVotes hfair sgtJ href hvote)
  have c9 := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s'' => Act i s →
      (∀ n, n ∈ participants → nodeIsByz n = false → IsQuorum (inode s n i).validVotes) →
      ∀ n, n ∈ participants → nodeIsByz n = false → (inode s'' n i).output = true)
    (fun s s' s'' hv hr1 _ hA hB hact hvq => hB (hact.reach hv hr1) (hA hact hvq)) c8
    (phase_output hfair i)
  have e : voteDelay + smallStep + (bigStep + smallStep + (bigStep + smallStep)) +
      (smallStep + bigStep) + smallStep + (bigStep + smallStep + (bigStep + smallStep)) +
      smallStep + (bigStep + smallStep) + (bigStep + smallStep + (bigStep + smallStep)) +
      smallStep + voteDelay + smallStep = icgDelay bigStep smallStep voteDelay := by
    unfold icgDelay
    ring
  rwa [e] at c9

/-- Liveness of ICG. Let `mJ` be a segmented trace of `J`, refined by a segmented trace `mW` of
`J.withIcg IndexCoverGather.impl`, itself refined by a fair network trace `m`. Assume that, in
instance `i`, the valid votes of honest nodes spread to all honest nodes within `voteDelay`. If
every honest node has activated instance `i` and validated a quorum of indices in it, then every
honest node outputs in instance `i` within `icgDelay bigStep smallStep voteDelay`. -/
theorem icg_liveness (hfair : FairNetworkTrace J.icgM m bigStep smallStep)
    {mW : ℕ → List (Dist (J.withIcg impl).State)} (sgtW : SegmentTrace (J.withIcg impl).probSem mW)
    (hrefW : SgtRefinement m mW MvaImplWithRBC.Sim)
    {mJ : ℕ → List (Dist J.State)} (sgtJ : SegmentTrace J.probSem mJ)
    (hrefJ : SgtRefinement mW mJ fun sW sJ => ∃ σ, IcgSim (J := J) refinement sW sJ σ)
    (i : IcgId) {voteDelay : ℕ} (hvote : BoundedEventual mJ (VoteSpread i) voteDelay) :
    BoundedEventual mJ (fun st st' =>
      (∀ n, n ∈ participants → nodeIsByz n = false → (n, i) ∈ st.2.activations) →
      (∀ n, n ∈ participants → nodeIsByz n = false →
        ∃ q, IsQuorum q ∧ ∀ x ∈ q, (n, x) ∈ (st.2.inst i).validVotes) →
      ∀ n, n ∈ participants → nodeIsByz n = false → (st'.2.inst i).outputs.lookup n ≠ none)
      (icgDelay bigStep smallStep voteDelay) := by
  have href : SgtRefinement m mJ RelX := sgt_refinement_trans hfair.sgt sgtW sgtJ hrefW hrefJ
    fun _ st' _ _ _ _ h1 h2 => ⟨st', h1, h2⟩
  refine bounded_eventual_refine hfair.sgt sgtJ href ?_ (icg_liveness_net hfair sgtJ href i hvote)
  intro s s' sJ sJ' _ _ hA _ _ hR hR' hact hvq n hn1 hn2
  refine (hR'.output n i).1 (hA (fun k hk1 hk2 => (hR.act k i).2 (hact k hk1 hk2)) ?_ n hn1 hn2)
  intro k hk1 hk2
  obtain ⟨q, hq, hsub⟩ := hvq k hk1 hk2
  exact is_quorum_superset hq fun x hx => (hR.votes k i x).2 (hsub x hx)

end LivenessMain

end MvaImplWithRbcIcg
