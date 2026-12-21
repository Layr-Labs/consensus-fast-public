import ConsensusCandidate.Specs.IndexCoverGather

/-!
# Refinement of the implementation of index cover gather

Port of `refine/IndexCoverGather.v`, `refine/IndexGather.v` and `refine/ReliableAgreement.v`:
`IndexCoverGather.refinement` is a refinement (`IcgRefinement`) from `IndexCoverGather.impl` to the
ICG specification `IcgInst`.

In Rocq, the three layers are refined separately (RA to `ra_state`, IG to `ig_state`, and the ICG
application of IG and RA to `icg_state`). Since `IndexCoverGather.impl` runs the three layers in the
same nodes, we refine it directly to `IcgInst`. The refinement relation is `Inv st ∧ Ref st σ`:
* `Inv`: invariants of the implementation alone. Messages received by honest nodes have been sent
  (the network is authenticated), and the messages sent by honest nodes are justified by their
  states (`Just`), as in the proof of Bracha's algorithm (`ConsensusCandidate.Specs.RBCImpl`).
* `Ref`: the relation with the specification state `σ`. The votes and outputs agree. As in Rocq
  (`igim_refine_ig_core_set`, `icgim_refine_icg_cover_set`), the core comes with a quorum of nodes
  that have IG-validated it and only send `Prepare` sets including it, and the cover is the set of
  indices voted for in RA by the honest nodes of a quorum of nodes that have withdrawn. The core
  (resp. cover) is fixed as soon as some honest node has received `Ack` (resp. `Withdraw`) from a
  quorum (`CoreExist`, `CoverExist`).

The core and cover are fixed by the generic lemmas `ensureCore` and `ensureCover`, applied after
every local step: if the core (resp. cover) is not fixed yet although some honest node has received
`Ack` (resp. `Withdraw`) from a quorum, the corresponding adversarial step of the specification is
taken.
-/

open Semantics Byzantine

namespace IndexCoverGather

/-! ### Lemmas on node states -/

namespace Node

variable [ConsensusParticipant] [ConsensusCommittee]

omit [ConsensusCommittee] in
theorem mem_senders {b : Node} {m : Msg} {n : ℕ} :
    n ∈ b.senders m ↔ n ∈ participants ∧ (n, m) ∈ b.received := by
  simp [senders]

omit [ConsensusCommittee] in
theorem senders_mono {b b' : Node} (h : b.received ⊆ b'.received) (m : Msg) :
    b.senders m ⊆ b'.senders m := fun _ hn =>
  mem_senders.2 ⟨(mem_senders.1 hn).1, h (mem_senders.1 hn).2⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem includedIn_eq_true {o : Option (List ℕ)} {l : List ℕ} (h : includedIn o l = true) :
    ∃ s, o = some s ∧ s ⊆ l := by
  cases o with
  | none => simp [includedIn] at h
  | some s =>
    refine ⟨s, rfl, fun x hx => ?_⟩
    simp only [includedIn, List.all_eq_true, decide_eq_true_eq] at h
    exact h x hx

theorem informOf_eq_some {b : Node} {src : ℕ} {s : List ℕ} (h : b.informOf src = some s) :
    (src, .inform s) ∈ b.received := by
  obtain ⟨⟨n, m⟩, hm, he⟩ := List.exists_of_findSome?_eq_some h
  cases m <;> simp only [reduceCtorEq] at he
  split_ifs at he with hc
  cases he
  rw [← hc.1]
  exact hm

theorem prepareOf_eq_some {b : Node} {src : ℕ} {s : List ℕ} (h : b.prepareOf src = some s) :
    (src, .prepare s) ∈ b.received := by
  obtain ⟨⟨n, m⟩, hm, he⟩ := List.exists_of_findSome?_eq_some h
  cases m <;> simp only [reduceCtorEq] at he
  split_ifs at he with hc
  cases he
  rw [← hc.1]
  exact hm

/-- A member of `prepared` has sent a `Prepare` set included in the IG-validated set. -/
theorem mem_prepared {b : Node} {n : ℕ} (h : n ∈ b.prepared) :
    ∃ s, (n, .prepare s) ∈ b.received ∧ s ⊆ b.raOutputs := by
  obtain ⟨s, hs, hsub⟩ := includedIn_eq_true (List.mem_filter.1 h).2
  exact ⟨s, prepareOf_eq_some hs, hsub⟩

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem foldl_induction {α β : Type} (P : α → Prop) (f : α → β → α) (l : List β)
    (h : ∀ a x, x ∈ l → P a → P (f a x)) : ∀ a, P a → P (l.foldl f a) := by
  induction l with
  | nil => exact fun _ h => h
  | cons x l ih =>
    intro a ha
    exact ih (fun a y hy => h a y (List.mem_cons_of_mem _ hy)) _ (h a x List.mem_cons_self ha)

/-! #### Local steps -/

/-- The effect of a local step: only the RA outputs (with a quorum of `RAReady`) and the IG output
(with a quorum of IG-validated `Prepare` sets) change. -/
structure LocalOK (b b' : Node) : Prop where
  validVotes : b'.validVotes = b.validVotes
  received : b'.received = b.received
  withdrawn : b'.withdrawn = b.withdrawn
  informSent : b'.informSent = b.informSent
  output : b'.output = b.output
  raOutputs_mono : b.raOutputs ⊆ b'.raOutputs
  raOutputs : ∀ j ∈ b'.raOutputs, j ∈ b.raOutputs ∨
    (j ∈ participants ∧ IsQuorum (b.senders (.raReady j)))
  igOutput : b'.igOutput = b.igOutput ∨ (IsQuorum b'.prepared ∧ b'.igOutput = some b'.raOutputs)

theorem localStep_ok (nid : ℕ) (b : Node) : LocalOK b (localStep nid b) := by
  have hfold := foldl_induction (fun c : Node => c.validVotes = b.validVotes ∧
      c.received = b.received ∧ c.withdrawn = b.withdrawn ∧ c.informSent = b.informSent ∧
      c.output = b.output ∧ c.igOutput = b.igOutput ∧ b.raOutputs ⊆ c.raOutputs ∧
      ∀ j ∈ c.raOutputs, j ∈ b.raOutputs ∨
        (j ∈ participants ∧ IsQuorum (b.senders (.raReady j))))
    raOutputStep participants (by
      rintro c j hj ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      unfold raOutputStep
      split_ifs with hc
      · refine ⟨h1, h2, h3, h4, h5, h6, List.Subset.trans h7 (List.subset_append_left _ _),
          fun j' hj' => ?_⟩
        rcases List.mem_append.1 hj' with hj' | hj'
        · exact h8 j' hj'
        · rw [List.mem_singleton.1 hj']
          have : c.senders (.raReady j) = b.senders (.raReady j) := by simp [senders, h2]
          exact .inr ⟨hj, this ▸ hc.2⟩
      · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩) b
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun j hj => .inl hj⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hfold
  unfold localStep igOutputStep
  split_ifs with hc
  · exact ⟨h1, h2, h3, h4, h5, h7, h8, .inr ⟨hc.2, rfl⟩⟩
  · exact ⟨h1, h2, h3, h4, h5, h7, h8, .inl h6⟩

/-! #### Sending -/

/-- The fields that sending does not change. -/
def frozen (b : Node) : List ℕ × List (ℕ × Msg) × List ℕ × Option (List ℕ) × Bool :=
  (b.validVotes, b.received, b.raOutputs, b.igOutput, b.output)

/-- Why node `nid`, in state `b` before sending and `c` after sending, sends `m`. -/
def MsgOK (nid : ℕ) (b c : Node) : Msg → Prop
  | .raVote j => j ∈ b.validVotes ∧ b.withdrawn = false
  | .raReady j => IsQuorum (b.senders (.raVote j)) ∨ IsWeakQuorum (b.senders (.raReady j))
  | .withdraw => c.withdrawn = true ∧ IsQuorum b.raOutputs
  | .inform s => s = b.raOutputs ∧ IsQuorum s ∧ b.informSent = false ∧ c.informSent = true
  | .ack m => includedIn (b.informOf m) b.raOutputs = true
  | .prepare s => s = b.raOutputs ∧ IsQuorum (b.senders (.ack nid))

/-- The invariant of the steps of `sendSteps`. -/
def SendOK (nid : ℕ) (b : Node) (p : Node × List Msg) : Prop :=
  p.1.frozen = b.frozen ∧ (b.withdrawn = true → p.1.withdrawn = true) ∧
    (b.informSent = true → p.1.informSent = true) ∧ ∀ m ∈ p.2, MsgOK nid b p.1 m

theorem MsgOK.mono {nid : ℕ} {b c c' : Node} {m : Msg} (h : MsgOK nid b c m)
    (hw : c.withdrawn = true → c'.withdrawn = true)
    (hi : c.informSent = true → c'.informSent = true) : MsgOK nid b c' m := by
  cases m with
  | withdraw => exact ⟨hw h.1, h.2⟩
  | inform s => exact ⟨h.1, h.2.1, h.2.2.1, hi h.2.2.2⟩
  | _ => exact h

omit [ConsensusParticipant] [ConsensusCommittee] in
theorem frozen_eq {b c : Node} (h : c.frozen = b.frozen) :
    c.validVotes = b.validVotes ∧ c.received = b.received ∧ c.raOutputs = b.raOutputs ∧
      c.igOutput = b.igOutput ∧ c.output = b.output := by
  simp only [frozen, Prod.mk.injEq] at h
  exact h

/-- A step of `sendSteps` that may send one message. -/
theorem SendOK.step {nid : ℕ} {b : Node} {p : Node × List Msg} (h : SendOK nid b p) (c : Node)
    (m : Msg) (hf : c.frozen = p.1.frozen) (hw : p.1.withdrawn = true → c.withdrawn = true)
    (hi : p.1.informSent = true → c.informSent = true) (hm : MsgOK nid b c m) :
    SendOK nid b (c, m :: p.2) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨hf.trans h1, fun h => hw (h2 h), fun h => hi (h3 h), fun m' hm' => ?_⟩
  rcases List.mem_cons.1 hm' with rfl | hm'
  · exact hm
  · exact (h4 m' hm').mono hw hi

theorem sendSteps_ok (nid : ℕ) (b : Node) : SendOK nid b (sendSteps nid b) := by
  have h0 : SendOK nid b (b, []) := ⟨rfl, id, id, by simp⟩
  have hsend : ∀ {p : Node × List Msg}, SendOK nid b p →
      p.1.received = b.received ∧ p.1.raOutputs = b.raOutputs ∧ p.1.validVotes = b.validVotes :=
    fun h => by
      obtain ⟨e1, e2, e3, -, -⟩ := frozen_eq h.1
      exact ⟨e2, e3, e1⟩
  have hsenders : ∀ {p : Node × List Msg}, SendOK nid b p → ∀ m, p.1.senders m = b.senders m :=
    fun h m => by simp [senders, (hsend h).1]
  have hinformOf : ∀ {p : Node × List Msg}, SendOK nid b p → ∀ m, p.1.informOf m = b.informOf m :=
    fun h m => by simp [informOf, (hsend h).1]
  have h1 := foldl_induction (SendOK nid b) raVoteStep participants (by
    intro p j _ h
    unfold raVoteStep
    split_ifs with hc
    · refine h.step _ _ rfl id id ⟨(hsend h).2.2 ▸ hc.1, ?_⟩
      cases hb : b.withdrawn
      · rfl
      · rw [h.2.1 hb] at hc
        exact absurd hc.2.2 (by simp)
    · exact h) _ h0
  have h2 := foldl_induction (SendOK nid b) raReadyStep participants (by
    intro p j _ h
    rw [raReadyStep_eq]
    unfold raReadyStepSpec
    split_ifs with hc
    · exact h.step _ _ rfl id id (by simpa [MsgOK, hsenders h] using hc.2)
    · exact h) _ h1
  have h3 : SendOK nid b (withdrawStep (participants.foldl raReadyStep
      (participants.foldl raVoteStep (b, [])))) := by
    unfold withdrawStep
    split_ifs with hc
    · exact h2.step _ _ rfl (fun _ => rfl) id ⟨rfl, (hsend h2).2.1 ▸ hc.2⟩
    · exact h2
  have h4 : SendOK nid b (informStep (withdrawStep (participants.foldl raReadyStep
      (participants.foldl raVoteStep (b, []))))) := by
    unfold informStep
    split_ifs with hc
    · refine h3.step _ _ rfl id (fun _ => rfl) ⟨(hsend h3).2.1, (hsend h3).2.1 ▸ hc.2, ?_, rfl⟩
      cases hb : b.informSent
      · rfl
      · rw [h3.2.2.1 hb] at hc
        exact absurd hc.1 (by simp)
    · exact h3
  have h5 := foldl_induction (SendOK nid b) ackStep participants (by
    intro p src _ h
    unfold ackStep
    split_ifs with hc
    · exact h.step _ _ rfl id id (by
        simpa [MsgOK, hinformOf h, (hsend h).2.1] using hc.2)
    · exact h) _ h4
  unfold sendSteps
  simp only
  unfold prepareStep
  split_ifs with hc
  · exact h5.step _ _ rfl id id ⟨(hsend h5).2.1, (hsenders h5 _) ▸ hc.2⟩
  · exact h5

end Node

/-! ### Invariants of the implementation -/

section Invariants

variable [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump]

/-- The local state of node `n`. -/
abbrev nd (st : impl.State) (n : ℕ) : Node := impl.node st n

/-- Node `n` has sent `m`. -/
def Sent (st : impl.State) (n : ℕ) (m : Msg) : Prop :=
  ∃ p, (n, p) ∈ st.sent ∧ Msg.decode p = some m

/-- Why honest node `nid`, in state `b`, has sent `m`, given the messages sent `S`. -/
def Just (S : ℕ → Msg → Prop) (nid : ℕ) (b : Node) : Msg → Prop
  | .raVote j => j ∈ b.validVotes
  | .raReady j => ∃ V, IsQuorum V ∧ ∀ v ∈ V, nodeAssump v = .honest → S v (.raVote j)
  | .withdraw => b.withdrawn = true ∧ IsQuorum b.raOutputs
  | .inform s => b.informSent = true ∧ IsQuorum s ∧ s ⊆ b.raOutputs
  | .ack m => ∃ s, (m, .inform s) ∈ b.received ∧ s ⊆ b.raOutputs
  | .prepare _ => IsQuorum (b.senders (.ack nid))

/-- `b'` extends `b`. -/
structure NodeLe (b b' : Node) : Prop where
  validVotes : b.validVotes ⊆ b'.validVotes
  received : b.received ⊆ b'.received
  raOutputs : b.raOutputs ⊆ b'.raOutputs
  withdrawn : b.withdrawn = true → b'.withdrawn = true
  informSent : b.informSent = true → b'.informSent = true

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] in
theorem NodeLe.refl (b : Node) : NodeLe b b :=
  ⟨List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, id, id⟩

omit [ConsensusCommittee] [ConsensusNodeAssump] in
theorem NodeLe.senders {b b' : Node} (h : NodeLe b b') (m : Msg) : b.senders m ⊆ b'.senders m :=
  Node.senders_mono h.received m

theorem Just.mono {S S' : ℕ → Msg → Prop} {nid : ℕ} {b b' : Node} {m : Msg} (h : Just S nid b m)
    (hle : NodeLe b b') (hS : ∀ n m, S n m → S' n m) : Just S' nid b' m := by
  cases m with
  | raVote j => exact hle.validVotes h
  | raReady j =>
    obtain ⟨V, hV, hv⟩ := h
    exact ⟨V, hV, fun v hv' hh => hS _ _ (hv v hv' hh)⟩
  | withdraw => exact ⟨hle.withdrawn h.1, is_quorum_superset h.2 hle.raOutputs⟩
  | inform s => exact ⟨hle.informSent h.1, h.2.1, List.Subset.trans h.2.2 hle.raOutputs⟩
  | ack m =>
    obtain ⟨s, hs, hsub⟩ := h
    exact ⟨s, hle.received hs, List.Subset.trans hsub hle.raOutputs⟩
  | prepare s => exact is_quorum_superset h (hle.senders _)

/-- The invariants of the implementation. -/
structure Inv (st : impl.State) : Prop where
  /-- Messages received by honest nodes have been sent (by their originator). -/
  recv : ∀ n, nodeAssump n = .honest → ∀ src m, (src, m) ∈ (nd st n).received → Sent st src m
  /-- RA instances output after receiving `RAReady` from a quorum. -/
  raOut : ∀ n, nodeAssump n = .honest → ∀ j ∈ (nd st n).raOutputs,
    j ∈ participants ∧ IsQuorum ((nd st n).senders (.raReady j))
  /-- The messages sent by honest nodes are justified. -/
  just : ∀ n, nodeAssump n = .honest → ∀ m, Sent st n m → Just (Sent st) n (nd st n) m
  /-- Honest nodes send at most one `Inform` set. -/
  inform : ∀ n, nodeAssump n = .honest → ∀ s s',
    Sent st n (.inform s) → Sent st n (.inform s') → s = s'
  /-- The IG output is IG-validated. -/
  igOut : ∀ n, nodeAssump n = .honest → ∀ out, (nd st n).igOutput = some out →
    out ⊆ (nd st n).raOutputs

/-- Updating the state of node `nid` to `b'` and sending the messages `new` in its name preserves
the invariants, if the new messages received have been sent, the new RA outputs have a quorum of
`RAReady`, the new messages are justified, and at most one `Inform` set is sent. -/
theorem Inv.update {st st' : impl.State} {nid : ℕ} {b' : Node} {new : List Msg} (h : Inv st)
    (hnode : ∀ n, nd st' n = if n = nid then b' else nd st n)
    (hsent : ∀ n m, Sent st' n m ↔ Sent st n m ∨ (n = nid ∧ m ∈ new))
    (hle : NodeLe (nd st nid) b')
    (hrecv : ∀ src m, (src, m) ∈ b'.received → (src, m) ∈ (nd st nid).received ∨ Sent st src m)
    (hraOut : ∀ j ∈ b'.raOutputs, j ∈ (nd st nid).raOutputs ∨
      (j ∈ participants ∧ IsQuorum (b'.senders (.raReady j))))
    (hjust : ∀ m ∈ new, Just (Sent st') nid b' m)
    (hinf1 : ∀ s s', .inform s ∈ new → Sent st nid (.inform s') → False)
    (hinf2 : ∀ s s', .inform s ∈ new → .inform s' ∈ new → s = s')
    (higOut : ∀ out, b'.igOutput = some out → out ⊆ b'.raOutputs) : Inv st' := by
  have hmono : ∀ n m, Sent st n m → Sent st' n m := fun n m h => (hsent n m).2 (.inl h)
  have hself : nd st' nid = b' := by rw [hnode, ite_eq_left rfl]
  have hother : ∀ n, n ≠ nid → nd st' n = nd st n := fun n hn => by rw [hnode, ite_eq_right hn]
  have hle' : ∀ n, NodeLe (nd st n) (nd st' n) := fun n => by
    by_cases hn : n = nid
    · subst hn
      rw [hself]
      exact hle
    · rw [hother n hn]
      exact NodeLe.refl _
  constructor
  · intro n hn src m hm
    by_cases hnn : n = nid
    · subst hnn
      rw [hself] at hm
      rcases hrecv src m hm with hm | hm
      · exact hmono _ _ (h.recv n hn src m hm)
      · exact hmono _ _ hm
    · rw [hother n hnn] at hm
      exact hmono _ _ (h.recv n hn src m hm)
  · intro n hn j hj
    by_cases hnn : n = nid
    · subst hnn
      rw [hself] at hj ⊢
      rcases hraOut j hj with hj | hj
      · obtain ⟨h1, h2⟩ := h.raOut n hn j hj
        exact ⟨h1, is_quorum_superset h2 (hle.senders _)⟩
      · exact hj
    · rw [hother n hnn] at hj ⊢
      exact h.raOut n hn j hj
  · intro n hn m hm
    rcases (hsent n m).1 hm with hm | ⟨rfl, hm⟩
    · exact (h.just n hn m hm).mono (hle' n) hmono
    · rw [hself]
      exact hjust m hm
  · intro n hn s s' h1 h2
    rcases (hsent _ _).1 h1 with h1 | ⟨rfl, h1⟩ <;> rcases (hsent _ _).1 h2 with h2 | ⟨h2e, h2⟩
    · exact h.inform n hn s s' h1 h2
    · exact (hinf1 s' s h2 (h2e ▸ h1)).elim
    · exact (hinf1 s s' h1 h2).elim
    · exact hinf2 s s' h1 h2
  · intro n hn out hout
    by_cases hnn : n = nid
    · subst hnn
      rw [hself] at hout ⊢
      exact higOut out hout
    · rw [hother n hnn] at hout ⊢
      exact h.igOut n hn out hout

/-- A message sent by a byzantine node preserves the invariants. -/
theorem Inv.byz {st st' : impl.State} {nid : ℕ} (h : Inv st) (hnid : nodeAssump nid = .byzantine)
    (hnode : ∀ n, nd st' n = nd st n) (hsent : ∀ n m, Sent st' n m → Sent st n m ∨ n = nid)
    (hmono : ∀ n m, Sent st n m → Sent st' n m) : Inv st' := by
  have hh : ∀ n, nodeAssump n = .honest → ∀ m, Sent st' n m → Sent st n m := fun n hn m hm =>
    (hsent n m hm).resolve_right fun he => by rw [he, hnid] at hn; cases hn
  refine ⟨fun n hn src m hm => ?_, fun n hn => ?_, fun n hn m hm => ?_, fun n hn s s' h1 h2 => ?_,
    fun n hn => ?_⟩
  · rw [hnode] at hm
    exact hmono _ _ (h.recv n hn src m hm)
  · rw [hnode]
    exact h.raOut n hn
  · rw [hnode]
    exact (h.just n hn m (hh n hn m hm)).mono (NodeLe.refl _) hmono
  · exact h.inform n hn s s' (hh n hn _ h1) (hh n hn _ h2)
  · rw [hnode]
    exact h.igOut n hn

/-- If an honest node's RA instance `j` has output, then a quorum has voted in it. -/
theorem Inv.raOut_votes [ConsensusAssump] {st : impl.State} (h : Inv st) {n j : ℕ}
    (hn : nodeAssump n = .honest) (hj : j ∈ (nd st n).raOutputs) :
    ∃ V, IsQuorum V ∧ ∀ v ∈ V, nodeAssump v = .honest → Sent st v (.raVote j) := by
  obtain ⟨-, hq⟩ := h.raOut n hn j hj
  obtain ⟨r, hr, hrh⟩ := quorum_exists_honest hq
  exact h.just r hrh _ (h.recv n hn _ _ (Node.mem_senders.1 hr).2)

/-! #### Effects of the steps on node states and sent messages -/

omit [ConsensusNodeAssump] in
theorem nd_doAddValidVote (nid nid' : ℕ) (st : impl.State) (n : ℕ) :
    nd (impl.doAddValidVote nid nid' st) n =
      if n = nid then Node.addValidVote nid nid' (nd st nid) else nd st n :=
  impl.node_doAddValidVote _ _ _ _

omit [ConsensusNodeAssump] in
theorem nd_doOutput (nid : ℕ) (st : impl.State) (n : ℕ) :
    nd (impl.doOutput nid st) n = if n = nid then Node.markOutput nid (nd st nid) else nd st n :=
  impl.node_doOutput _ _ _

omit [ConsensusNodeAssump] in
theorem nd_doDeliver (nid : ℕ) (msg : Message) (st : impl.State) (n : ℕ) :
    nd (impl.doDeliver nid msg st) n =
      if n = nid then Node.handleMsg nid msg (nd st nid) else nd st n :=
  impl.node_doDeliver _ _ _ _

omit [ConsensusNodeAssump] in
theorem nd_doLocalStep (nid : ℕ) (st : impl.State) (n : ℕ) :
    nd (impl.doLocalStep nid st) n = if n = nid then Node.localStep nid (nd st nid) else nd st n :=
  impl.node_doLocalStep _ _ _

omit [ConsensusNodeAssump] in
theorem nd_doSend (nid : ℕ) (st : impl.State) (n : ℕ) :
    nd (impl.doSend nid st) n =
      if n = nid then (Node.sendSteps nid (nd st nid)).1 else nd st n :=
  impl.node_doSend _ _ _

omit [ConsensusNodeAssump] in
theorem Sent_of_sent_eq {st st' : impl.State} (h : st'.sent = st.sent) (n : ℕ) (m : Msg) :
    Sent st' n m ↔ Sent st n m := by
  simp only [Sent, h]

omit [ConsensusNodeAssump] in
theorem Sent_doSend (nid : ℕ) (st : impl.State) (n : ℕ) (m : Msg) :
    Sent (impl.doSend nid st) n m ↔
      Sent st n m ∨ (n = nid ∧ m ∈ (Node.sendSteps nid (nd st nid)).2) := by
  constructor
  · rintro ⟨p, hp, hd⟩
    change (n, p) ∈ (Node.send nid (nd st nid)).2.map (nid, ·) ++ st.sent at hp
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨q, hq, he⟩ := List.mem_map.1 hp
      cases he
      simp only [Node.send, List.mem_map, List.mem_reverse] at hq
      obtain ⟨m', hm', rfl⟩ := hq
      rw [Msg.decode_encode, Option.some.injEq] at hd
      subst hd
      exact .inr ⟨rfl, hm'⟩
    · exact .inl ⟨p, hp, hd⟩
  · rintro (⟨p, hp, hd⟩ | ⟨rfl, hm⟩)
    · exact ⟨p, List.mem_append_right _ hp, hd⟩
    · refine ⟨m.encode, ?_, Msg.decode_encode m⟩
      change (n, m.encode) ∈ (Node.send n (nd st n)).2.map (n, ·) ++ st.sent
      exact List.mem_append_left _ (List.mem_map.2 ⟨_, by
        simp only [Node.send, List.mem_map, List.mem_reverse]
        exact ⟨m, hm, rfl⟩, rfl⟩)

omit [ConsensusNodeAssump] in
theorem Sent_doByzSend (nid : ℕ) (payload : ByteString) (st : impl.State) (n : ℕ) (m : Msg) :
    Sent (impl.doByzSend nid payload st) n m ↔
      Sent st n m ∨ (n = nid ∧ Msg.decode payload = some m) := by
  simp only [Sent, impl.sent_doByzSend, List.mem_cons, Prod.mk.injEq]
  constructor
  · rintro ⟨p, ⟨rfl, rfl⟩ | hp, hd⟩
    · exact .inr ⟨rfl, hd⟩
    · exact .inl ⟨p, hp, hd⟩
  · rintro (⟨p, hp, hd⟩ | ⟨rfl, hd⟩)
    · exact ⟨p, .inr hp, hd⟩
    · exact ⟨payload, .inl ⟨rfl, rfl⟩, hd⟩

end Invariants

/-! ### The refinement relation -/

section Refinement

variable [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump]

/-- The relation between the implementation state `st` and the specification state `σ`, except for
the existence of the core and of the cover. -/
structure RefBase (st : impl.State) (σ : IcgInst) : Prop where
  votes : ∀ n j, j ∈ (nd st n).validVotes ↔ (n, j) ∈ σ.validVotes
  outputs : ∀ n, (nd st n).output = true ↔ σ.outputs.lookup n ≠ none
  /-- No honest node sends `Prepare` before the core is fixed. -/
  noPrep : σ.core = none → ∀ k s, nodeAssump k = .honest → Sent st k (.prepare s) → False
  /-- The core is IG-validated by the honest nodes of a quorum, and included in their `Prepare`
  sets. -/
  core : ∀ c, σ.core = some c → ∃ Q, IsQuorum Q ∧ ∀ k ∈ Q, nodeAssump k = .honest →
    c ⊆ (nd st k).raOutputs ∧ ∀ s, Sent st k (.prepare s) → c ⊆ s
  /-- IG outputs include the core. -/
  igOut : ∀ n, nodeAssump n = .honest → ∀ out, (nd st n).igOutput = some out →
    ∃ c, σ.core = some c ∧ c ⊆ out
  /-- The cover is the set of indices voted for in RA by the honest nodes of a quorum of nodes that
  have withdrawn. -/
  cover : ∀ cv, σ.cover = some cv → ∃ Q, IsQuorum Q ∧ (∀ w ∈ Q, Sent st w .withdraw) ∧
    ∀ j, j ∈ cv ↔ j ∈ participants ∧ ∃ v ∈ Q, nodeAssump v = .honest ∧ Sent st v (.raVote j)

/-- The core is fixed once an honest node has received `Ack` from a quorum. -/
def CoreExist (st : impl.State) (σ : IcgInst) : Prop :=
  ∀ n, nodeAssump n = .honest → IsQuorum ((nd st n).senders (.ack n)) → σ.core ≠ none

/-- The cover is fixed once an honest node has received `Withdraw` from a quorum. -/
def CoverExist (st : impl.State) (σ : IcgInst) : Prop :=
  ∀ n, nodeAssump n = .honest → IsQuorum ((nd st n).senders .withdraw) → σ.cover ≠ none

structure Ref (st : impl.State) (σ : IcgInst) : Prop where
  base : RefBase st σ
  coreExist : CoreExist st σ
  coverExist : CoverExist st σ

variable [ConsensusAssump]

/-- The RA outputs of honest nodes are in the cover. -/
theorem RefBase.mem_cover {st : impl.State} {σ : IcgInst} (hR : RefBase st σ) (h : Inv st)
    {cv : List ℕ} (hcv : σ.cover = some cv) {n j : ℕ} (hn : nodeAssump n = .honest)
    (hj : j ∈ (nd st n).raOutputs) : j ∈ cv := by
  obtain ⟨Q, hQ, -, hmem⟩ := hR.cover cv hcv
  obtain ⟨V, hV, hvote⟩ := h.raOut_votes hn hj
  obtain ⟨v, hvQ, hvV, hvh⟩ := quorum_overlap_exists_honest hQ hV
  exact (hmem j).2 ⟨(h.raOut n hn j hj).1, v, hvQ, hvh, hvote v hvV hvh⟩

omit [ConsensusAssump] in
/-- The indices voted for in RA by honest nodes are valid. -/
theorem RefBase.vote_of_sent {st : impl.State} {σ : IcgInst} (hR : RefBase st σ) (h : Inv st)
    {v j : ℕ} (hv : nodeAssump v = .honest) (hs : Sent st v (.raVote j)) :
    j ∈ σ.validVotes.map Prod.snd :=
  List.mem_map.2 ⟨(v, j), (hR.votes v j).1 (h.just v hv _ hs), rfl⟩

/-- The RA outputs of honest nodes are valid. -/
theorem RefBase.vote_of_raOut {st : impl.State} {σ : IcgInst} (hR : RefBase st σ) (h : Inv st)
    {n j : ℕ} (hn : nodeAssump n = .honest) (hj : j ∈ (nd st n).raOutputs) :
    j ∈ σ.validVotes.map Prod.snd := by
  obtain ⟨V, hV, hvote⟩ := h.raOut_votes hn hj
  obtain ⟨v, hvV, hvh⟩ := quorum_exists_honest hV
  exact hR.vote_of_sent h hvh (hvote v hvV hvh)

/-- Zero or more local steps of the specification. -/
abbrev ReachL (σ σ' : IcgInst) : Prop := icgInstProbLSem.Reachable [(σ, 1)] [(σ', 1)]

omit [ConsensusAssump] in
theorem reachL_single {σ σ' : IcgInst} (h : IcgInst.ProbLStep σ [(σ', 1)]) : ReachL σ σ' := by
  have := ProbSemantics.Step.action (P := icgInstProbLSem) (d := [(σ, 1)]) (d1 := []) (d2 := [])
    (s := (σ, 1)) (s' := [(σ', 1)]) rfl h
  simpa using Relation.ReflTransGen.single this

/-- Fix the core if some honest node has received `Ack` from a quorum. The core is the `Inform` set
of that node. -/
theorem ensureCore {st : impl.State} {σ : IcgInst} (h : Inv st) (hR : RefBase st σ) :
    ∃ σ', ReachL σ σ' ∧ RefBase st σ' ∧ CoreExist st σ' ∧ σ'.cover = σ.cover := by
  by_cases hc : σ.core = none ∧
      ∃ n, nodeAssump n = .honest ∧ IsQuorum ((nd st n).senders (.ack n))
  swap
  · exact ⟨σ, .refl, hR, fun n hn hq hcn => hc ⟨hcn, n, hn, hq⟩, rfl⟩
  obtain ⟨hnone, n, hn, hq⟩ := hc
  have hack : ∀ k ∈ (nd st n).senders (.ack n), nodeAssump k = .honest →
      ∃ s, Sent st n (.inform s) ∧ s ⊆ (nd st k).raOutputs := by
    intro k hk hkh
    obtain ⟨s, hs, hsub⟩ := h.just k hkh _ (h.recv n hn _ _ (Node.mem_senders.1 hk).2)
    exact ⟨s, h.recv k hkh _ _ hs, hsub⟩
  obtain ⟨k₀, hk₀, hk₀h⟩ := quorum_exists_honest hq
  obtain ⟨s, hs, hsub⟩ := hack k₀ hk₀ hk₀h
  obtain ⟨-, hsq, -⟩ := h.just n hn _ hs
  have hstep : IcgInst.ProbLStep σ [(σ.setCore s, 1)] := by
    refine .setCore hnone hsq ?_ fun j hj => hR.vote_of_raOut h hk₀h (hsub hj)
    split
    · trivial
    · rename_i cv hcv
      exact fun j hj => hR.mem_cover h hcv hk₀h (hsub hj)
  refine ⟨σ.setCore s, reachL_single hstep, ⟨hR.votes, hR.outputs, ?_, ?_, ?_, hR.cover⟩, ?_, rfl⟩
  · intro hc
    cases hc
  · intro c hc
    cases hc
    refine ⟨_, hq, fun k hk hkh => ⟨?_, fun s' hs' => (hR.noPrep hnone k s' hkh hs').elim⟩⟩
    obtain ⟨s', hs', hsub'⟩ := hack k hk hkh
    rw [h.inform n hn s s' hs hs']
    exact hsub'
  · intro n' hn' out hout
    obtain ⟨c, hc, -⟩ := hR.igOut n' hn' out hout
    rw [hnone] at hc
    cases hc
  · intro _ _ _ hc
    cases hc

/-- Fix the cover if some honest node has received `Withdraw` from a quorum. The cover is the set
of indices voted for in RA by the honest nodes of that quorum. -/
theorem ensureCover {st : impl.State} {σ : IcgInst} (h : Inv st) (hR : RefBase st σ)
    (hcore : CoreExist st σ) : ∃ σ', ReachL σ σ' ∧ Ref st σ' := by
  by_cases hc : σ.cover = none ∧
      ∃ n, nodeAssump n = .honest ∧ IsQuorum ((nd st n).senders .withdraw)
  swap
  · exact ⟨σ, .refl, hR, hcore, fun n hn hq hcn => hc ⟨hcn, n, hn, hq⟩⟩
  classical
  obtain ⟨hnone, n, hn, hq⟩ := hc
  set Q := (nd st n).senders .withdraw
  set cv := participants.filter fun j =>
    decide (∃ v ∈ Q, nodeAssump v = .honest ∧ Sent st v (.raVote j))
  have hmem : ∀ j, j ∈ cv ↔ j ∈ participants ∧
      ∃ v ∈ Q, nodeAssump v = .honest ∧ Sent st v (.raVote j) := fun j => by
    simp [cv]
  have hraOut : ∀ k j, nodeAssump k = .honest → j ∈ (nd st k).raOutputs → j ∈ cv := by
    intro k j hk hj
    obtain ⟨V, hV, hvote⟩ := h.raOut_votes hk hj
    obtain ⟨v, hvQ, hvV, hvh⟩ := quorum_overlap_exists_honest hq hV
    exact (hmem j).2 ⟨(h.raOut k hk j hj).1, v, hvQ, hvh, hvote v hvV hvh⟩
  have hwithdraw : ∀ w ∈ Q, Sent st w .withdraw := fun w hw =>
    h.recv n hn _ _ (Node.mem_senders.1 hw).2
  obtain ⟨w, hw, hwh⟩ := quorum_exists_honest hq
  have hcvq : IsQuorum cv :=
    is_quorum_superset (h.just w hwh _ (hwithdraw w hw)).2 fun j hj => hraOut w j hwh hj
  have hstep : IcgInst.ProbLStep σ [(σ.setCover cv, 1)] := by
    refine .setCover hnone hcvq ?_ fun j hj => ?_
    · split
      · trivial
      · rename_i c hc
        obtain ⟨Qc, hQc, hk⟩ := hR.core c hc
        obtain ⟨k, hkQ, hkh⟩ := quorum_exists_honest hQc
        exact fun j hj => hraOut k j hkh ((hk k hkQ hkh).1 hj)
    · obtain ⟨-, v, -, hvh, hvs⟩ := (hmem j).1 hj
      exact hR.vote_of_sent h hvh hvs
  refine ⟨σ.setCover cv, reachL_single hstep,
    ⟨hR.votes, hR.outputs, hR.noPrep, hR.core, hR.igOut, ?_⟩, hcore, ?_⟩
  · intro cv' hcv'
    cases hcv'
    exact ⟨Q, hq, hwithdraw, hmem⟩
  · intro _ _ _ hc
    cases hc

/-- Fix the core and the cover when needed. -/
theorem ensure {st : impl.State} {σ : IcgInst} (h : Inv st) (hR : RefBase st σ) :
    ∃ σ', ReachL σ σ' ∧ Ref st σ' := by
  obtain ⟨σ1, h1, hR1, hcore1, -⟩ := ensureCore h hR
  obtain ⟨σ2, h2, hR2⟩ := ensureCover h hR1 hcore1
  exact ⟨σ2, h1.trans h2, hR2⟩

end Refinement

/-! ### Preservation by the steps -/

section Steps

variable [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [ConsensusAssump]

/-- Updating the state of honest node `nid` to `b'` and sending the messages `new` in its name
preserves `RefBase` (the specification state `σ'` differs from `σ` only in its votes and outputs),
if the new `Prepare` sets are IG-validated by a node that has received `Ack` from a quorum, the
node has not withdrawn when voting in RA, and the new IG output is that of a quorum of `Prepare`
sets. -/
theorem RefBase.update {st st' : impl.State} {σ σ' : IcgInst} {nid : ℕ} {b' : Node}
    {new : List Msg} (hR : RefBase st σ) (h : Inv st) (hcoreE : CoreExist st σ) (h' : Inv st')
    (hnid : nodeAssump nid = .honest)
    (hnode : ∀ n, nd st' n = if n = nid then b' else nd st n)
    (hsent : ∀ n m, Sent st' n m ↔ Sent st n m ∨ (n = nid ∧ m ∈ new))
    (hle : NodeLe (nd st nid) b') (hcore : σ'.core = σ.core) (hcover : σ'.cover = σ.cover)
    (hvotes : ∀ n j, j ∈ (nd st' n).validVotes ↔ (n, j) ∈ σ'.validVotes)
    (houtputs : ∀ n, (nd st' n).output = true ↔ σ'.outputs.lookup n ≠ none)
    (hprep : ∀ s, .prepare s ∈ new →
      s = (nd st nid).raOutputs ∧ IsQuorum ((nd st nid).senders (.ack nid)))
    (hvote : ∀ j, .raVote j ∈ new → (nd st nid).withdrawn = false)
    (higOut : ∀ out, b'.igOutput = some out →
      (nd st nid).igOutput = some out ∨ (IsQuorum b'.prepared ∧ out = b'.raOutputs)) :
    RefBase st' σ' := by
  have hmono : ∀ n m, Sent st n m → Sent st' n m := fun n m h => (hsent n m).2 (.inl h)
  have hself : nd st' nid = b' := by rw [hnode, ite_eq_left rfl]
  have hother : ∀ n, n ≠ nid → nd st' n = nd st n := fun n hn => by rw [hnode, ite_eq_right hn]
  have hle' : ∀ n, NodeLe (nd st n) (nd st' n) := fun n => by
    by_cases hn : n = nid
    · subst hn
      rw [hself]
      exact hle
    · rw [hother n hn]
      exact NodeLe.refl _
  have noPrep : σ'.core = none → ∀ k s, nodeAssump k = .honest → Sent st' k (.prepare s) →
      False := by
    intro hc k s hk hs
    rw [hcore] at hc
    rcases (hsent k _).1 hs with hs | ⟨rfl, hs⟩
    · exact hR.noPrep hc k s hk hs
    · exact hcoreE k hk (hprep s hs).2 hc
  have core : ∀ c, σ'.core = some c → ∃ Q, IsQuorum Q ∧ ∀ k ∈ Q, nodeAssump k = .honest →
      c ⊆ (nd st' k).raOutputs ∧ ∀ s, Sent st' k (.prepare s) → c ⊆ s := by
    intro c hc
    rw [hcore] at hc
    obtain ⟨Q, hQ, hk⟩ := hR.core c hc
    refine ⟨Q, hQ, fun k hkQ hkh =>
      ⟨List.Subset.trans (hk k hkQ hkh).1 (hle' k).raOutputs, fun s hs => ?_⟩⟩
    rcases (hsent k _).1 hs with hs | ⟨rfl, hs⟩
    · exact (hk k hkQ hkh).2 s hs
    · rw [(hprep s hs).1]
      exact (hk k hkQ hkh).1
  refine ⟨hvotes, houtputs, noPrep, core, ?_, ?_⟩
  · intro n hn out hout
    by_cases hnn : n = nid
    · subst hnn
      rw [hself] at hout
      rcases higOut out hout with hout | ⟨hq, rfl⟩
      · obtain ⟨c, hc, hsub⟩ := hR.igOut n hn out hout
        exact ⟨c, by rw [hcore]; exact hc, hsub⟩
      · obtain ⟨k, hk, hkh⟩ := quorum_exists_honest hq
        obtain ⟨s, hs, -⟩ := Node.mem_prepared hk
        have hs' : Sent st' k (.prepare s) := h'.recv n hn _ _ (by rw [hself]; exact hs)
        cases hc : σ'.core with
        | none => exact (noPrep hc k s hkh hs').elim
        | some c =>
          obtain ⟨Q, hQ, hQk⟩ := core c hc
          obtain ⟨k', hk'Q, hk'p, hk'h⟩ := quorum_overlap_exists_honest hQ hq
          obtain ⟨s', hs'r, hsub'⟩ := Node.mem_prepared hk'p
          have := (hQk k' hk'Q hk'h).2 s' (h'.recv n hn _ _ (by rw [hself]; exact hs'r))
          exact ⟨c, rfl, List.Subset.trans this hsub'⟩
    · rw [hother n hnn] at hout
      obtain ⟨c, hc, hsub⟩ := hR.igOut n hn out hout
      exact ⟨c, by rw [hcore]; exact hc, hsub⟩
  · intro cv hcv
    rw [hcover] at hcv
    obtain ⟨Q, hQ, hw, hmem⟩ := hR.cover cv hcv
    refine ⟨Q, hQ, fun w hw' => hmono _ _ (hw w hw'), fun j => ?_⟩
    rw [hmem j]
    constructor
    · rintro ⟨hj, v, hvQ, hvh, hvs⟩
      exact ⟨hj, v, hvQ, hvh, hmono _ _ hvs⟩
    · rintro ⟨hj, v, hvQ, hvh, hvs⟩
      refine ⟨hj, v, hvQ, hvh, ?_⟩
      rcases (hsent v _).1 hvs with hvs | ⟨rfl, hvs⟩
      · exact hvs
      · have hwd := (h.just v hvh _ (hw v hvQ)).1
        rw [hvote j hvs] at hwd
        cases hwd

omit [ConsensusAssump] in
/-- Steps that change no received messages, nor the core and cover, preserve `CoreExist` and
`CoverExist`. -/
theorem exist_transfer {st st' : impl.State} {σ σ' : IcgInst}
    (hrecv : ∀ n, (nd st' n).received = (nd st n).received) (hcore : σ'.core = σ.core)
    (hcover : σ'.cover = σ.cover) (hR : Ref st σ) : CoreExist st' σ' ∧ CoverExist st' σ' := by
  have hs : ∀ n m, (nd st' n).senders m = (nd st n).senders m := fun n m => by
    simp [Node.senders, hrecv]
  refine ⟨fun n hn hq => ?_, fun n hn hq => ?_⟩
  · rw [hcore]
    exact hR.coreExist n hn (hs n _ ▸ hq)
  · rw [hcover]
    exact hR.coverExist n hn (hs n _ ▸ hq)

omit [ConsensusAssump] [ConsensusNodeAssump] in
theorem nd_init (n : ℕ) : nd impl.init n = Node.init := by
  simp [nd, IcgImpl.node, IcgImpl.init, Finmap.lookup_empty]
  rfl

theorem not_isQuorum_nil : ¬ IsQuorum ([] : List ℕ) := fun h => by
  obtain ⟨_, h, -⟩ := quorum_exists_honest h
  cases h

omit [ConsensusAssump] in
theorem init_inv : Inv impl.init := by
  have hS : ∀ n m, ¬ Sent impl.init n m := fun n m ⟨p, hp, _⟩ => by
    simp [IcgImpl.init] at hp
  refine ⟨fun n _ src m hm => ?_, fun n _ j hj => ?_, fun n _ m hm => (hS n m hm).elim,
    fun n _ s _ hs => (hS n _ hs).elim, fun n _ out hout => ?_⟩
  · simp [nd_init, Node.init] at hm
  · simp [nd_init, Node.init] at hj
  · simp [nd_init, Node.init] at hout

theorem init_ref : Ref impl.init IcgInst.init := by
  have hS : ∀ n m, ¬ Sent impl.init n m := fun n m ⟨p, hp, _⟩ => by
    simp [IcgImpl.init] at hp
  have hsend : ∀ n m, (nd impl.init n).senders m = [] := fun n m => by
    simp [nd_init, Node.senders, Node.init]
  refine ⟨⟨fun n j => ?_, fun n => ?_, fun _ k s _ hs => hS k _ hs, fun c hc => ?_,
    fun n _ out hout => ?_, fun cv hcv => ?_⟩, fun n _ hq => ?_, fun n _ hq => ?_⟩
  · simp [nd_init, Node.init, IcgInst.init]
  · simp [nd_init, Node.init, IcgInst.init, Finmap.lookup_empty]
  · cases hc
  · simp [nd_init, Node.init] at hout
  · cases hcv
  · rw [hsend] at hq
    exact (not_isQuorum_nil hq).elim
  · rw [hsend] at hq
    exact (not_isQuorum_nil hq).elim

/-- A local step of the implementation preserves the invariants and `RefBase` (with the same
specification state). -/
theorem local_step {st : impl.State} {σ : IcgInst} {D : Dist impl.State} (h : Inv st)
    (hR : Ref st σ) (hstep : impl.LocalProbStep st D) :
    ∃ st', D = [(st', 1)] ∧ Inv st' ∧ RefBase st' σ := by
  cases hstep with
  | @deliver nid msg _ hnid hh hmsg =>
    refine ⟨_, rfl, ?_⟩
    set b := nd st nid
    set b' := Node.handleMsg nid msg b with hb'
    have hnode : ∀ n, nd (impl.doDeliver nid msg st) n = if n = nid then b' else nd st n :=
      nd_doDeliver nid msg st
    have hsent : ∀ n m, Sent (impl.doDeliver nid msg st) n m ↔ Sent st n m ∨ (n = nid ∧ m ∈ []) :=
      fun n m => by simp [Sent_of_sent_eq (impl.sent_doDeliver nid msg st)]
    have hb : (b'.validVotes = b.validVotes ∧ b'.raOutputs = b.raOutputs ∧
        b'.withdrawn = b.withdrawn ∧ b'.informSent = b.informSent ∧ b'.igOutput = b.igOutput ∧
        b'.output = b.output) ∧ b.received ⊆ b'.received ∧
        ∀ src m, (src, m) ∈ b'.received → (src, m) ∈ b.received ∨ Sent st src m := by
      rw [hb']
      unfold Node.handleMsg
      cases hd : Msg.decode msg.2 with
      | none => exact ⟨by simp, List.Subset.refl _, fun _ _ h => .inl h⟩
      | some m =>
        refine ⟨by simp, List.subset_cons_self _ _, fun src m' hm' => ?_⟩
        rcases List.mem_cons.1 hm' with he | hm'
        · cases he
          exact .inr ⟨msg.2, hmsg, hd⟩
        · exact .inl hm'
    obtain ⟨⟨e1, e2, e3, e4, e5, e6⟩, hrec, hrecv⟩ := hb
    have hle : NodeLe b b' := ⟨e1 ▸ List.Subset.refl _, hrec, e2 ▸ List.Subset.refl _,
      fun h => e3 ▸ h, fun h => e4 ▸ h⟩
    have h' : Inv (impl.doDeliver nid msg st) :=
      h.update hnode hsent hle hrecv (fun j hj => .inl (e2 ▸ hj)) (by simp) (by simp) (by simp)
        (fun out hout => by rw [e2]; exact h.igOut nid hh out (e5 ▸ hout))
    refine ⟨h', hR.base.update h hR.coreExist h' hh hnode hsent hle rfl rfl ?_ ?_ (by simp)
      (by simp) (fun out hout => .inl (e5 ▸ hout))⟩
    · intro n j
      rw [hnode]
      split_ifs with hn
      · subst hn
        rw [e1]
        exact hR.base.votes _ j
      · exact hR.base.votes n j
    · intro n
      rw [hnode]
      split_ifs with hn
      · subst hn
        rw [e6]
        exact hR.base.outputs _
      · exact hR.base.outputs n
  | @localStep nid _ hnid hh =>
    refine ⟨_, rfl, ?_⟩
    set b := nd st nid
    set b' := Node.localStep nid b
    have hok : Node.LocalOK b b' := Node.localStep_ok nid b
    have hnode : ∀ n, nd (impl.doLocalStep nid st) n = if n = nid then b' else nd st n :=
      nd_doLocalStep nid st
    have hsent : ∀ n m, Sent (impl.doLocalStep nid st) n m ↔ Sent st n m ∨ (n = nid ∧ m ∈ []) :=
      fun n m => by simp [Sent_of_sent_eq (impl.sent_doLocalStep nid st)]
    have hle : NodeLe b b' := ⟨hok.validVotes ▸ List.Subset.refl _,
      hok.received ▸ List.Subset.refl _, hok.raOutputs_mono, fun h => hok.withdrawn ▸ h,
      fun h => hok.informSent ▸ h⟩
    have hsenders : ∀ m, b'.senders m = b.senders m := fun m => by
      simp [Node.senders, hok.received]
    have h' : Inv (impl.doLocalStep nid st) := by
      refine h.update hnode hsent hle (fun _ _ hm => .inl (hok.received ▸ hm)) (fun j hj => ?_)
        (by simp) (by simp) (by simp) (fun out hout => ?_)
      · rw [hsenders]
        exact hok.raOutputs j hj
      · rcases hok.igOutput with he | ⟨-, he⟩
        · rw [he] at hout
          exact List.Subset.trans (h.igOut nid hh out hout) hok.raOutputs_mono
        · rw [he] at hout
          cases hout
          exact List.Subset.refl _
    refine ⟨h', hR.base.update h hR.coreExist h' hh hnode hsent hle rfl rfl ?_ ?_ (by simp)
      (by simp) (fun out hout => ?_)⟩
    · intro n j
      rw [hnode]
      split_ifs with hn
      · subst hn
        rw [hok.validVotes]
        exact hR.base.votes _ j
      · exact hR.base.votes n j
    · intro n
      rw [hnode]
      split_ifs with hn
      · subst hn
        rw [hok.output]
        exact hR.base.outputs _
      · exact hR.base.outputs n
    · rcases hok.igOutput with he | ⟨hq, he⟩
      · exact .inl (he ▸ hout)
      · rw [he] at hout
        cases hout
        exact .inr ⟨hq, rfl⟩
  | @send nid _ hnid hh =>
    refine ⟨_, rfl, ?_⟩
    set b := nd st nid
    set b' := (Node.sendSteps nid b).1
    set new := (Node.sendSteps nid b).2
    obtain ⟨hfr, hw, hi, hmsg⟩ := Node.sendSteps_ok nid b
    have e1 : b'.validVotes = b.validVotes := (Node.frozen_eq hfr).1
    have e2 : b'.received = b.received := (Node.frozen_eq hfr).2.1
    have e3 : b'.raOutputs = b.raOutputs := (Node.frozen_eq hfr).2.2.1
    have e4 : b'.igOutput = b.igOutput := (Node.frozen_eq hfr).2.2.2.1
    have e5 : b'.output = b.output := (Node.frozen_eq hfr).2.2.2.2
    have hnode : ∀ n, nd (impl.doSend nid st) n = if n = nid then b' else nd st n :=
      nd_doSend nid st
    have hsent : ∀ n m, Sent (impl.doSend nid st) n m ↔ Sent st n m ∨ (n = nid ∧ m ∈ new) :=
      Sent_doSend nid st
    have hmono : ∀ n m, Sent st n m → Sent (impl.doSend nid st) n m :=
      fun n m h => (hsent n m).2 (.inl h)
    have hle : NodeLe b b' := ⟨e1 ▸ List.Subset.refl _, e2 ▸ List.Subset.refl _,
      e3 ▸ List.Subset.refl _, hw, hi⟩
    have hsenders : ∀ m, b'.senders m = b.senders m := fun m => by simp [Node.senders, e2]
    have hjust : ∀ m ∈ new, Just (Sent (impl.doSend nid st)) nid b' m := by
      intro m hm
      have := hmsg m hm
      cases m with
      | raVote j => exact (show j ∈ b'.validVotes by rw [e1]; exact this.1)
      | raReady j =>
        rcases this with hq | hq
        · exact ⟨_, hq, fun v hv hvh =>
            hmono _ _ (h.recv nid hh _ _ (Node.mem_senders.1 hv).2)⟩
        · obtain ⟨r, hr, hrh⟩ := weak_quorum_exists_honest hq
          obtain ⟨V, hV, hvote⟩ :=
            h.just r hrh _ (h.recv nid hh _ _ (Node.mem_senders.1 hr).2)
          exact ⟨V, hV, fun v hv hvh => hmono _ _ (hvote v hv hvh)⟩
      | withdraw => exact ⟨this.1, e3 ▸ this.2⟩
      | inform s => exact ⟨this.2.2.2, this.2.1, by rw [e3, this.1]⟩
      | ack m =>
        obtain ⟨s, hs, hsub⟩ := Node.includedIn_eq_true this
        exact ⟨s, e2 ▸ Node.informOf_eq_some hs, e3 ▸ hsub⟩
      | prepare s =>
        exact (show IsQuorum (b'.senders (.ack nid)) by rw [hsenders]; exact this.2)
    have h' : Inv (impl.doSend nid st) := by
      refine h.update hnode hsent hle (fun _ _ hm => .inl (e2 ▸ hm)) (fun j hj => .inl (e3 ▸ hj))
        hjust (fun s s' hs hs' => ?_) (fun s s' hs hs' => ?_) (fun out hout => ?_)
      · have h1 := (hmsg _ hs).2.2.1
        have h2 := (h.just nid hh _ hs').1
        rw [h1] at h2
        cases h2
      · rw [(hmsg _ hs).1, (hmsg _ hs').1]
      · rw [e3]
        exact h.igOut nid hh out (e4 ▸ hout)
    refine ⟨h', hR.base.update h hR.coreExist h' hh hnode hsent hle rfl rfl ?_ ?_
      (fun s hs => (hmsg _ hs)) (fun j hj => (hmsg _ hj).2) (fun out hout => .inl (e4 ▸ hout))⟩
    · intro n j
      rw [hnode]
      split_ifs with hn
      · subst hn
        rw [e1]
        exact hR.base.votes _ j
      · exact hR.base.votes n j
    · intro n
      rw [hnode]
      split_ifs with hn
      · subst hn
        rw [e5]
        exact hR.base.outputs _
      · exact hR.base.outputs n
  | @byzSend nid payload _ hnid hb =>
    refine ⟨_, rfl, ?_⟩
    have hsent := Sent_doByzSend nid payload st
    have hmono : ∀ n m, Sent st n m → Sent (impl.doByzSend nid payload st) n m :=
      fun n m h => (hsent n m).2 (.inl h)
    have hh : ∀ n, nodeAssump n = .honest → ∀ m, Sent (impl.doByzSend nid payload st) n m →
        Sent st n m := fun n hn m hm =>
      ((hsent n m).1 hm).resolve_right fun ⟨he, _⟩ => by rw [he, hb] at hn; cases hn
    refine ⟨Inv.byz h hb (fun n => rfl) (fun n m hm => ((hsent n m).1 hm).imp_right And.left)
      hmono, hR.base.votes, hR.base.outputs, fun hc k s hk hs => hR.base.noPrep hc k s hk
      (hh k hk _ hs), fun c hc => ?_, hR.base.igOut, fun cv hcv => ?_⟩
    · obtain ⟨Q, hQ, hk⟩ := hR.base.core c hc
      exact ⟨Q, hQ, fun k hkQ hkh =>
        ⟨(hk k hkQ hkh).1, fun s hs => (hk k hkQ hkh).2 s (hh k hkh _ hs)⟩⟩
    · obtain ⟨Q, hQ, hw, hmem⟩ := hR.base.cover cv hcv
      refine ⟨Q, hQ, fun w hw' => hmono _ _ (hw w hw'), fun j => ?_⟩
      rw [hmem j]
      constructor
      · rintro ⟨hj, v, hvQ, hvh, hvs⟩
        exact ⟨hj, v, hvQ, hvh, hmono _ _ hvs⟩
      · rintro ⟨hj, v, hvQ, hvh, hvs⟩
        exact ⟨hj, v, hvQ, hvh, hh v hvh _ hvs⟩

omit [ConsensusNodeAssump] [ConsensusAssump] in
theorem Node.tryOutput_eq_some {nid : ℕ} {b : Node} {out : List ℕ}
    (h : Node.tryOutput nid b = some out) :
    b.output = false ∧ IsQuorum (b.senders .withdraw) ∧ b.igOutput = some out ∧
      ∀ n ∈ out, n ∈ b.validVotes := by
  unfold Node.tryOutput at h
  split_ifs at h with h1
  revert h
  cases h2 : b.igOutput with
  | none => simp
  | some o =>
    simp only
    split_ifs with h3
    · intro h
      cases h
      exact ⟨h1.1, h1.2, rfl, h3⟩
    · simp

/-! ### The refinement -/

/-- The refinement from `IndexCoverGather.impl` to the ICG specification. -/
def refinement : IcgRefinement impl where
  refine st σ := Inv st ∧ Ref st σ
  refine_init := ⟨init_inv, init_ref⟩
  refine_add_valid_vote nid j st σ _ _ := by
    rintro ⟨h, hR⟩ hnid hh hj
    set st' := impl.doAddValidVote nid j st
    set b' : Node := { nd st nid with validVotes := (nd st nid).validVotes.insert j }
    have hnode : ∀ n, nd st' n = if n = nid then b' else nd st n := nd_doAddValidVote nid j st
    have hsent : ∀ n m, Sent st' n m ↔ Sent st n m ∨ (n = nid ∧ m ∈ []) :=
      fun n m => by simp [st', Sent_of_sent_eq (impl.sent_doAddValidVote nid j st)]
    have hle : NodeLe (nd st nid) b' := ⟨fun _ h => List.mem_insert_iff.2 (Or.inr h),
      List.Subset.refl _, List.Subset.refl _, id, id⟩
    have h' : Inv st' := h.update hnode hsent hle (fun _ _ hm => .inl hm) (fun _ hj => .inl hj)
      (by simp) (by simp) (by simp) (h.igOut nid hh)
    have hex := exist_transfer (st := st) (st' := st') (σ := σ) (σ' := σ.addValidVote nid j)
      (fun n => by rw [hnode]; by_cases hn : n = nid <;> simp [hn, b']) rfl rfl hR
    refine ⟨h', hR.base.update h hR.coreExist h' hh hnode hsent hle rfl rfl ?_ ?_ (by simp)
      (by simp) (fun out hout => .inl hout), hex.1, hex.2⟩
    · intro n j'
      rw [hnode]
      simp only [IcgInst.addValidVote, List.mem_cons, Prod.mk.injEq]
      split_ifs with hn
      · subst hn
        simp only [b', List.mem_insert_iff, true_and]
        rw [hR.base.votes]
      · simp only [hn, false_and, false_or]
        exact hR.base.votes n j'
    · intro n
      rw [hnode]
      split_ifs with hn
      · subst hn
        exact hR.base.outputs _
      · exact hR.base.outputs n
  refine_local st σ D _ _ := by
    rintro ⟨h, hR⟩ hstep
    obtain ⟨st', rfl, h', hR'⟩ := local_step h hR hstep
    obtain ⟨σ', hreach, hR''⟩ := ensure h' hR'
    exact ⟨[(σ', 1)], hreach, .cons ⟨⟨h', hR''⟩, rfl⟩ .nil⟩
  refine_try_output nid out st σ _ _ := by
    rintro ⟨h, hR⟩ hnid hh hout
    obtain ⟨ho, hq, hig, hvv⟩ := Node.tryOutput_eq_some (nid := nid) (b := nd st nid) hout
    obtain ⟨c, hc, hcsub⟩ := hR.base.igOut nid hh out hig
    have hcv := hR.coverExist nid hh hq
    obtain ⟨cv, hcv⟩ := Option.ne_none_iff_exists'.1 hcv
    have hlookup : σ.outputs.lookup nid = none := by
      by_contra hne
      have := (hR.base.outputs nid).2 hne
      rw [ho] at this
      cases this
    refine ⟨⟨c, cv, hc, hcv, hcsub, fun j hj =>
      hR.base.mem_cover h hcv hh (h.igOut nid hh out hig hj)⟩, hlookup,
      fun j hj => (hR.base.votes nid j).1 (hvv j hj), ?_⟩
    set st' := impl.doOutput nid st
    set b' : Node := { nd st nid with output := true }
    have hnode : ∀ n, nd st' n = if n = nid then b' else nd st n := nd_doOutput nid st
    have hsent : ∀ n m, Sent st' n m ↔ Sent st n m ∨ (n = nid ∧ m ∈ []) :=
      fun n m => by simp [st', Sent_of_sent_eq (impl.sent_doOutput nid st)]
    have hle : NodeLe (nd st nid) b' := ⟨List.Subset.refl _, List.Subset.refl _,
      List.Subset.refl _, id, id⟩
    have h' : Inv st' := h.update hnode hsent hle (fun _ _ hm => .inl hm) (fun _ hj => .inl hj)
      (by simp) (by simp) (by simp) (h.igOut nid hh)
    have hex := exist_transfer (st := st) (st' := st') (σ := σ) (σ' := σ.setOutput nid out)
      (fun n => by rw [hnode]; by_cases hn : n = nid <;> simp [hn, b']) rfl rfl hR
    refine ⟨h', hR.base.update h hR.coreExist h' hh hnode hsent hle rfl rfl ?_ ?_ (by simp)
      (by simp) (fun out hout => .inl hout), hex.1, hex.2⟩
    · intro n j
      rw [hnode]
      split_ifs with hn
      · subst hn
        exact hR.base.votes _ j
      · exact hR.base.votes n j
    · intro n
      rw [hnode, IcgInst.outputs_setOutput]
      split_ifs with hn
      · simp [b']
      · exact hR.base.outputs n

end Steps

end IndexCoverGather
