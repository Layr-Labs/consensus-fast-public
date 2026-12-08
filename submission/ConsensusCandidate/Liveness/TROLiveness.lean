import ConsensusCandidate.Liveness.ICGLiveness
import ConsensusCandidate.Specs.DasRoundRefinement

/-!
# Liveness of the threshold ranking oracle

Liveness of one round of Das et al. (`DasRound.impl f`) as an implementation of TRO, following
the structure of `liveness/DasRound.v`.

We consider a segmented trace `mJ` of an implementation `J` using the TRO functionality, refined
by a segmented trace of `J.withTro (DasRound.impl f)` (with `MvaImplWithRbcTro.TroSim`), itself
refined by a segmented trace of its implementation of ICG (with `MvaImplWithRbcIcg.IcgSim`), itself
refined by a fair network trace of its implementation with Bracha's algorithm. We fix a round `r`
that every honest node has activated, and assume that valid votes and proposals spread: within
`voteDelay`, every value validated or proposed by an honest node is validated by every honest node.
Then, once every honest node has proposed, every honest node outputs within
`troDelay bigStep smallStep voteDelay` (`tro_liveness`).

The proof follows the steps of the round. The ICG instance of the round is live, since the valid
votes of ICG spread (`icg_vote_spread`), so `ConsensusCandidate.Liveness.ICGLiveness` applies; reliable
broadcast is live by `ConsensusCandidate.Liveness.RBCLiveness`; secret sharing is live by the fairness of
the network trace.
-/

open Byzantine Semantics

/-! ### Instances -/

namespace Instances

variable {S : Type}

theorem inst_setInst_self (w : Instances S) (s0 : S) (j k : ℕ) :
    (w.setInst j (w.inst s0 j)).inst s0 k = w.inst s0 k := by
  rw [inst_setInst]
  split_ifs with h
  · rw [h]
  · rfl

/-- Processing the activated instances one by one (without duplicates), with a step `G` that only
changes instance `j` (by `f j`) when processing `j`. -/
theorem foldl_proj {α : Type} (s0 : S) (π : α → Instances S) (G : α → ℕ → α) (f : ℕ → S → S)
    (hG : ∀ a j k, (π (G a j)).inst s0 k =
      if k = j then f j ((π a).inst s0 j) else (π a).inst s0 k)
    (hGa : ∀ a j, (π (G a j)).activated = (π a).activated) :
    ∀ (l : List ℕ), l.Nodup → ∀ (a : α) (i : ℕ),
      (π (l.foldl G a)).inst s0 i =
        (if i ∈ l then f i ((π a).inst s0 i) else (π a).inst s0 i) ∧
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

/-- Steps that do not change the view of the instances. -/
theorem foldl_view {α β : Type} (s0 : S) (π : α → Instances S) (G : α → β → α)
    (hG : ∀ a x k, (π (G a x)).inst s0 k = (π a).inst s0 k)
    (hGa : ∀ a x, (π (G a x)).activated = (π a).activated) :
    ∀ (l : List β) (a : α) (i : ℕ),
      (π (l.foldl G a)).inst s0 i = (π a).inst s0 i ∧
      (π (l.foldl G a)).activated = (π a).activated := by
  intro l
  induction l with
  | nil => intro a i; exact ⟨rfl, rfl⟩
  | cons x l ih =>
    intro a i
    obtain ⟨h1, h2⟩ := ih (G a x) i
    exact ⟨by rw [List.foldl_cons, h1, hG], by rw [List.foldl_cons, h2, hGa]⟩

end Instances

namespace TroImpl

variable [ConsensusInputConfig] (T : TroImpl)

/-- A call that does not change the states of the instances. -/
theorem instOf_setInst (nid : ℕ) (w : Instances T.NodeState) (j k : ℕ) (x : T.NodeState) :
    T.instOf nid (w.setInst j x) k = if k = j then x else T.instOf nid w k :=
  Instances.inst_setInst _ _ _ _ _

theorem callAll_id {α β : Type} (call : ℕ → T.NodeState → T.NodeState × List α)
    (frame : TroId → α → β) (nid : ℕ) (hcall : ∀ s, (call nid s).1 = s)
    (w : Instances T.NodeState) :
    (∀ k, T.instOf nid (T.callAll call frame nid w).1 k = T.instOf nid w k) ∧
      (T.callAll call frame nid w).1.activated = w.activated ∧
      (T.callAll call frame nid w).2 =
        w.activated.flatMap fun r => (call nid (T.instOf nid w r)).2.map (frame r) := by
  suffices ∀ (l : List ℕ) (p : Instances T.NodeState × List β),
      (∀ k, T.instOf nid p.1 k = T.instOf nid w k) →
      (∀ k, T.instOf nid (l.foldl (fun p r =>
        let x := call nid (T.instOf nid p.1 r)
        (p.1.setInst r x.1, p.2 ++ x.2.map (frame r))) p).1 k = T.instOf nid w k) ∧
      (l.foldl (fun p r =>
        let x := call nid (T.instOf nid p.1 r)
        (p.1.setInst r x.1, p.2 ++ x.2.map (frame r))) p).1.activated = p.1.activated ∧
      (l.foldl (fun p r =>
        let x := call nid (T.instOf nid p.1 r)
        (p.1.setInst r x.1, p.2 ++ x.2.map (frame r))) p).2 =
        p.2 ++ l.flatMap fun r => (call nid (T.instOf nid w r)).2.map (frame r) by
    have := this w.activated (w, []) (fun _ => rfl)
    rw [List.nil_append] at this
    exact this
  intro l
  induction l with
  | nil => intro p hp; simp [hp]
  | cons j l ih =>
    intro p hp
    have hp' : ∀ k, T.instOf nid (p.1.setInst j (call nid (T.instOf nid p.1 j)).1) k =
        T.instOf nid w k := by
      intro k
      rw [hcall, instOf, Instances.inst_setInst_self]
      exact hp k
    obtain ⟨h1, h2, h3⟩ := ih (p.1.setInst j (call nid (T.instOf nid p.1 j)).1,
      p.2 ++ (call nid (T.instOf nid p.1 j)).2.map (frame j)) hp'
    refine ⟨h1, by rw [List.foldl_cons, h2]; rfl, ?_⟩
    rw [List.foldl_cons, h3]
    simp only [List.flatMap_cons, List.append_assoc, hp j]

/-- The first call of an activated instance `r` is made on its unchanged state, so its requests are
among those of the calls of all the instances, even when the calls change the states. -/
theorem callAll_mem {α β : Type} (call : ℕ → T.NodeState → T.NodeState × List α)
    (frame : TroId → α → β) (nid : ℕ) (w : Instances T.NodeState) {r : TroId}
    (hr : r ∈ w.activated) {a : α} (ha : a ∈ (call nid (T.instOf nid w r)).2) :
    frame r a ∈ (T.callAll call frame nid w).2 := by
  have hmono : ∀ (l : List ℕ) (p : Instances T.NodeState × List β) (y : β), y ∈ p.2 →
      y ∈ (l.foldl (fun p r =>
        let x := call nid (T.instOf nid p.1 r)
        (p.1.setInst r x.1, p.2 ++ x.2.map (frame r))) p).2 := by
    intro l
    induction l with
    | nil => intro p y hy; exact hy
    | cons j l ih =>
      intro p y hy
      rw [List.foldl_cons]
      exact ih _ y (List.mem_append_left _ hy)
  suffices ∀ (l : List ℕ) (p : Instances T.NodeState × List β),
      T.instOf nid p.1 r = T.instOf nid w r → r ∈ l →
      frame r a ∈ (l.foldl (fun p r =>
        let x := call nid (T.instOf nid p.1 r)
        (p.1.setInst r x.1, p.2 ++ x.2.map (frame r))) p).2 by
    exact this w.activated (w, []) rfl hr
  intro l
  induction l with
  | nil => intro p _ h; cases h
  | cons j l ih =>
    intro p hp hrl
    rw [List.foldl_cons]
    by_cases hj : j = r
    · subst hj
      apply hmono
      refine List.mem_append_right _ (List.mem_map.2 ⟨a, ?_, rfl⟩)
      rw [hp]
      exact ha
    · apply ih
      · show T.instOf nid (p.1.setInst j (call nid (T.instOf nid p.1 j)).1) r = T.instOf nid w r
        rw [instOf_setInst, if_neg (fun h => hj h.symm)]
        exact hp
      · rcases List.mem_cons.1 hrl with h | h
        · exact absurd h.symm hj
        · exact h

/-- Calls that only let the states of the instances grow, for a reflexive and transitive relation
`R`: every instance grows and the activated instances stay the same. -/
theorem callAll_grows {α β : Type} (call : ℕ → T.NodeState → T.NodeState × List α)
    (frame : TroId → α → β) (nid : ℕ) (R : T.NodeState → T.NodeState → Prop)
    (hrefl : ∀ s, R s s) (htrans : ∀ a b c, R a b → R b c → R a c)
    (hcall : ∀ s, R s (call nid s).1) (w : Instances T.NodeState) :
    (∀ k, R (T.instOf nid w k) (T.instOf nid (T.callAll call frame nid w).1 k)) ∧
      (T.callAll call frame nid w).1.activated = w.activated := by
  suffices ∀ (l : List ℕ) (p : Instances T.NodeState × List β),
      (∀ k, R (T.instOf nid w k) (T.instOf nid p.1 k)) → p.1.activated = w.activated →
      (∀ k, R (T.instOf nid w k) (T.instOf nid (l.foldl (fun p r =>
        let x := call nid (T.instOf nid p.1 r)
        (p.1.setInst r x.1, p.2 ++ x.2.map (frame r))) p).1 k)) ∧
      (l.foldl (fun p r =>
        let x := call nid (T.instOf nid p.1 r)
        (p.1.setInst r x.1, p.2 ++ x.2.map (frame r))) p).1.activated = w.activated by
    exact this w.activated (w, []) (fun _ => hrefl _) rfl
  intro l
  induction l with
  | nil => intro p h1 h2; exact ⟨h1, h2⟩
  | cons j l ih =>
    intro p h1 h2
    rw [List.foldl_cons]
    apply ih
    · intro k
      show R (T.instOf nid w k)
        (T.instOf nid (p.1.setInst j (call nid (T.instOf nid p.1 j)).1) k)
      rw [instOf_setInst]
      split_ifs with hk
      · subst hk
        exact htrans _ _ _ (h1 _) (hcall _)
      · exact h1 k
    · exact h2

end TroImpl

/-! ### The TRO instances in the fair network trace -/

namespace MvaImplWithRbcTro

section TroNet

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusNodeAssump]
  [ConsensusCommittee] [AsksConfig] (f : ℕ) [StandardConfig f] {J : MvaImplWithRbcTro}

variable (J) in
/-- `J`, with TRO implemented by one round of Das et al. -/
abbrev troX : MvaImplWithRbcIcg := J.withTro (DasRound.impl f)

/-- The state of node `n` (in `J.troX f`) in the fair network trace. -/
abbrev xnode (st : (J.troX f).icgM.State) (n : ℕ) : (J.troX f).NodeState :=
  ((J.troX f).icgM.node st n).1.1

/-- The state of node `n` in the TRO instance of round `r`. -/
abbrev tnode (st : (J.troX f).icgM.State) (n : ℕ) (r : TroId) : DasRound.Node :=
  (DasRound.impl f).instOf n (xnode f st n).2 r

/-- Two states of node `n` with the same view of the TRO instances. -/
def SameT (x y : (J.troX f).NodeState) : Prop :=
  y.2.activated = x.2.activated ∧
    ∀ nid r, (DasRound.impl f).instOf nid y.2 r = (DasRound.impl f).instOf nid x.2 r

omit [ConsensusNodeAssump] in
theorem SameT.refl (x : (J.troX f).NodeState) : SameT f x x := ⟨rfl, fun _ _ => rfl⟩

omit [ConsensusNodeAssump] in
/-- A call of the functionalities by the TRO instances, which does not change their states. -/
theorem sameT_liftTroCall {α β : Type} (callJ : ℕ → J.NodeState → J.NodeState × List α)
    (frameJ : α → β) (callT : ℕ → (DasRound.impl f).NodeState → (DasRound.impl f).NodeState × List
        α)
    (frameT : TroId → α → β) (nid : ℕ) (hcall : ∀ s, (callT nid s).1 = s)
    (x : (J.troX f).NodeState) :
    SameT f x (J.liftTroCall (DasRound.impl f) callJ frameJ callT frameT nid x).1 := by
  obtain ⟨h1, h2, -⟩ := TroImpl.callAll_id (DasRound.impl f) callT frameT nid hcall x.2
  exact ⟨h2, fun _ r => h1 r⟩

end TroNet

end MvaImplWithRbcTro

/-! ### Partners of the reachable states -/

private theorem forall₂_exists_left {α β : Type*} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) {a : α} (ha : a ∈ l1) : ∃ b ∈ l2, R a b := by
  induction h with
  | nil => cases ha
  | cons hr _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨b, hb, hab⟩ := ih ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hab⟩

namespace MvaImplWithRBC

variable [ConsensusInputConfig] [ConsensusParticipant] [ConsensusNodeAssump] [ConsensusCommittee]
  [ConsensusAssump] [AsksConfig] {J : MvaImplWithRBC}

omit [ConsensusAssump] [ConsensusCommittee] in
theorem detSteps_reach {a b : J.State} (h : Relation.ReflTransGen J.DetStep a b) :
    J.sem.Reachable a b := by
  induction h with
  | refl => exact .refl
  | tail _ hd ih => exact ih.tail (DetStep.step hd)

/-- Every reachable state of `J.withBracha` is related to a reachable state of `J`. -/
theorem exists_sim {st : J.withBracha.State} (h : J.withBracha.sem.ValidState st) :
    ∃ st_J, J.sem.ValidState st_J ∧ Sim st st_J := by
  induction h with
  | init => exact ⟨J.init, .init, sim_init⟩
  | @step st st' _ hstep ih =>
    obtain ⟨st_J, hv, hs⟩ := ih
    cases hstep with
    | @addValidVote nid v _ h1 h2 =>
      refine ⟨J.doAddValidVote nid v st_J, .step hv (.addValidVote h1 h2), ?_⟩
      refine hs.step_node (J.withBracha.node_eq_of_nodes rfl) (J.base.node_eq_of_nodes rfl) ?_ rfl
        rfl (List.Subset.refl _) rfl hs.asks hs.crh
      change J.addValidVote nid v (J.withBracha.node st nid).1 = _
      rw [hs.node]
    | @propose nid v _ h1 h2 =>
      refine ⟨J.doPropose nid v st_J, .step hv (.propose h1 h2), ?_⟩
      refine hs.step_node (J.withBracha.node_eq_of_nodes rfl) (J.base.node_eq_of_nodes rfl) ?_ rfl
        rfl (List.Subset.refl _) rfl hs.asks hs.crh
      change J.propose nid v (J.withBracha.node st nid).1 = _
      rw [hs.node]
    | @«return» nid v _ h1 h2 hret =>
      have hret' : J.tryReturn nid (J.node st_J nid) = some v := by
        rw [← hs.node]
        exact hret
      refine ⟨J.doReturn nid st_J, .step hv (.return h1 h2 hret'), ?_⟩
      refine hs.step_node (J.withBracha.node_eq_of_nodes rfl) (J.base.node_eq_of_nodes rfl) ?_ rfl
        rfl (List.Subset.refl _) rfl hs.asks hs.crh
      change J.markReturned nid (J.withBracha.node st nid).1 = _
      rw [hs.node]
    | ofLocal hl he =>
      obtain ⟨st_J', D_J, hc, hfin, hF⟩ := sim_local hs hl
      have hv' : J.sem.ValidState st_J' := valid_reach_valid hv (detSteps_reach hc)
      obtain ⟨e', he', hse, -⟩ := forall₂_exists_left hF he
      refine ⟨e'.1, ?_, hse⟩
      rcases hfin with rfl | hstep
      · rw [List.mem_singleton.1 he']
        exact hv'
      · exact .step hv' (Step.ofLocal hstep he')

end MvaImplWithRBC

namespace MvaImplWithRbcIcg

variable [ConsensusInputConfig] [ConsensusParticipant] [ConsensusNodeAssump] [ConsensusCommittee]
  [AsksConfig] {J : MvaImplWithRbcIcg} {I : IcgImpl} {RI : IcgRefinement I}

/-- Every reachable state of `J.withIcg I` is related to a reachable state of `J`. -/
theorem exists_icgSim {st : (J.withIcg I).State} (h : (J.withIcg I).sem.ValidState st) :
    ∃ stJ σ, J.sem.ValidState stJ ∧ IcgSim RI st stJ σ := by
  induction h with
  | init => exact ⟨J.init, fun _ => I.init, .init, sim_init⟩
  | @step st st' _ hstep ih =>
    obtain ⟨stJ, σ, hv, h⟩ := ih
    cases hstep with
    | @addValidVote nid v _ h1 h2 =>
      refine ⟨J.doAddValidVote nid v stJ, σ, .step hv (.addValidVote h1 h2),
        h.jstep (fun n => ?_) rfl h.asks h.crh h.rbc (List.Subset.refl _) rfl⟩
      change (J.withIcg I).base.node ((J.withIcg I).base.doAddValidVote nid v st.1) n =
        (J.base.node (J.base.doAddValidVote nid v stJ.1.1) n, _)
      rw [MvaImpl.node_doAddValidVote, MvaImpl.node_doAddValidVote]
      split_ifs with hn
      · subst hn
        exact Prod.ext (congrArg (J.addValidVote n v) (h.node n)) rfl
      · exact Prod.ext (h.node n) rfl
    | @propose nid v _ h1 h2 =>
      refine ⟨J.doPropose nid v stJ, σ, .step hv (.propose h1 h2),
        h.jstep (fun n => ?_) rfl h.asks h.crh h.rbc (List.Subset.refl _) rfl⟩
      change (J.withIcg I).base.node ((J.withIcg I).base.doPropose nid v st.1) n =
        (J.base.node (J.base.doPropose nid v stJ.1.1) n, _)
      rw [MvaImpl.node_doPropose, MvaImpl.node_doPropose]
      split_ifs with hn
      · subst hn
        exact Prod.ext (congrArg (J.propose n v) (h.node n)) rfl
      · exact Prod.ext (h.node n) rfl
    | @«return» nid v _ h1 h2 hret =>
      have hret' : J.tryReturn nid (J.node stJ nid) = some v := by
        rw [← h.node]
        exact hret
      refine ⟨J.doReturn nid stJ, σ, .step hv (.return h1 h2 hret'),
        h.jstep (fun n => ?_) rfl h.asks h.crh h.rbc (List.Subset.refl _) rfl⟩
      change (J.withIcg I).base.node ((J.withIcg I).base.doReturn nid st.1) n =
        (J.base.node (J.base.doReturn nid stJ.1.1) n, _)
      rw [MvaImpl.node_doReturn, MvaImpl.node_doReturn]
      split_ifs with hn
      · subst hn
        exact Prod.ext (congrArg (J.markReturned n) (h.node n)) rfl
      · exact Prod.ext (h.node n) rfl
    | ofLocal hl he =>
      obtain ⟨DJ, hreach, hF⟩ := sim_local h hv hl
      obtain ⟨e', he', ⟨σ', hs⟩, -⟩ := forall₂_exists_left hF he
      exact ⟨e'.1, σ', valid_reach_valid hv
        (ProbSemantics.reachable_dist_single_root hreach _ he'), hs⟩

end MvaImplWithRbcIcg

namespace MvaImplWithRbcTro

variable [ConsensusInputConfig] [ConsensusParticipant] [ConsensusNodeAssump] [ConsensusCommittee]
  [AsksConfig] [TroConfig] {J : MvaImplWithRbcTro} {T : TroImpl} {RT : TroRefinement T}

/-- Every reachable state of `J.withTro T` is related to a reachable state of `J`. -/
theorem exists_troSim {st : (J.withTro T).State} (h : (J.withTro T).sem.ValidState st) :
    ∃ stJ σ, J.sem.ValidState stJ ∧ TroSim RT st stJ σ := by
  induction h with
  | init => exact ⟨J.init, fun _ => T.init, .init, sim_init⟩
  | @step st st' _ hstep ih =>
    obtain ⟨stJ, σ, hv, h⟩ := ih
    cases hstep with
    | @addValidVote nid v _ h1 h2 =>
      refine ⟨J.doAddValidVote nid v stJ, σ, .step hv (.addValidVote h1 h2),
        h.jstep (fun n => ?_) (fun m hm => h.sent m hm) h.crh rfl rfl rfl rfl rfl rfl⟩
      change (J.withTro T).base.node ((J.withTro T).base.doAddValidVote nid v st.1.1) n =
        (J.base.node (J.base.doAddValidVote nid v stJ.1.1) n, _)
      rw [MvaImpl.node_doAddValidVote, MvaImpl.node_doAddValidVote]
      split_ifs with hn
      · subst hn
        exact Prod.ext (congrArg (J.addValidVote n v) (h.node n)) rfl
      · exact Prod.ext (h.node n) rfl
    | @propose nid v _ h1 h2 =>
      refine ⟨J.doPropose nid v stJ, σ, .step hv (.propose h1 h2),
        h.jstep (fun n => ?_) (fun m hm => h.sent m hm) h.crh rfl rfl rfl rfl rfl rfl⟩
      change (J.withTro T).base.node ((J.withTro T).base.doPropose nid v st.1.1) n =
        (J.base.node (J.base.doPropose nid v stJ.1.1) n, _)
      rw [MvaImpl.node_doPropose, MvaImpl.node_doPropose]
      split_ifs with hn
      · subst hn
        exact Prod.ext (congrArg (J.propose n v) (h.node n)) rfl
      · exact Prod.ext (h.node n) rfl
    | @«return» nid v _ h1 h2 hret =>
      have hret' : J.tryReturn nid (J.node stJ nid) = some v := by
        rw [← h.node]
        exact hret
      refine ⟨J.doReturn nid stJ, σ, .step hv (.return h1 h2 hret'),
        h.jstep (fun n => ?_) (fun m hm => h.sent m hm) h.crh rfl rfl rfl rfl rfl rfl⟩
      change (J.withTro T).base.node ((J.withTro T).base.doReturn nid st.1.1) n =
        (J.base.node (J.base.doReturn nid stJ.1.1) n, _)
      rw [MvaImpl.node_doReturn, MvaImpl.node_doReturn]
      split_ifs with hn
      · subst hn
        exact Prod.ext (congrArg (J.markReturned n) (h.node n)) rfl
      · exact Prod.ext (h.node n) rfl
    | ofLocal hl he =>
      obtain ⟨DJ0, DJ, hreach, hp, hF⟩ := sim_local h hv hl
      obtain ⟨e', he', ⟨σ', hs⟩, -⟩ := forall₂_exists_left hF he
      exact ⟨e'.1, σ', valid_reach_valid hv
        (ProbSemantics.reachable_dist_single_root hreach _ (hp.symm.subset he')), hs⟩

end MvaImplWithRbcTro

/-! ### Chains of partners -/

namespace MvaImplWithRbcTro

open DasRound

section Chain

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusNodeAssump]
  [ConsensusCommittee] [ConsensusAssump] [AsksConfig] [TroConfig] (f : ℕ) [StandardConfig f]
  {J : MvaImplWithRbcTro} (RT : TroRefinement (DasRound.impl f))

/-- A state of the fair network trace, related to states of `J.troX f` and of `J`. -/
def Chain (st : (J.troX f).icgM.State) (sX : (J.troX f).State) (sJ : J.State)
    (σ : TroId → (DasRound.impl f).State) : Prop :=
  MvaImplWithRbcIcg.RelX st sX ∧ (J.troX f).sem.ValidState sX ∧ J.sem.ValidState sJ ∧
    TroSim RT sX sJ σ

/-- Every reachable state of the fair network trace has a chain of partners. -/
theorem exists_chain {st : (J.troX f).icgM.State} (hv : (J.troX f).icgM.sem.ValidState st) :
    ∃ sX sJ σ, Chain f RT st sX sJ σ := by
  obtain ⟨sW, hvW, hS⟩ := MvaImplWithRBC.exists_sim hv
  obtain ⟨sX, σI, hvX, hI⟩ :=
    MvaImplWithRbcIcg.exists_icgSim (RI := IndexCoverGather.refinement) hvW
  obtain ⟨sJ, σ, hvJ, hT⟩ := exists_troSim (RT := RT) hvX
  exact ⟨sX, sJ, σ, ⟨sW, hS, σI, hI⟩, hvX, hvJ, hT⟩

variable {f RT} {st : (J.troX f).icgM.State} {sX : (J.troX f).State} {sJ : J.State}
  {σ : TroId → (DasRound.impl f).State}

theorem Chain.xnode_eq (h : Chain f RT st sX sJ σ) (n : ℕ) :
    xnode f st n = (J.troX f).node sX n := by
  obtain ⟨⟨sW, hS, σI, hI⟩, -⟩ := h
  rw [← hI.node n]
  exact congrArg Prod.fst (hS.node n)

theorem Chain.tnode_eq (h : Chain f RT st sX sJ σ) (n : ℕ) (r : TroId) :
    tnode f st n r = nodeAt f (σ r) n := by
  rw [nodeAt, h.2.2.2.inode r n, MvaImplWithRbcTro.tnode, h.xnode_eq n]

theorem Chain.asks (h : Chain f RT st sX sJ σ) : st.asks = sX.1.1.asks := by
  obtain ⟨⟨sW, hS, σI, hI⟩, -⟩ := h
  exact hS.asks.trans hI.asks

/-- The reliable broadcast functionality of `J.troX f` is that of the partner of Bracha's
algorithm. -/
theorem Chain.rbc (h : Chain f RT st sX sJ σ) :
    ∃ sW, MvaImplWithRBC.Sim (J := (J.troX f).withIcg IndexCoverGather.impl) st sW ∧
      sW.2 = sX.1.2 := by
  obtain ⟨⟨sW, hS, σI, hI⟩, -⟩ := h
  exact ⟨sW, hS, hI.rbc⟩

theorem Chain.dealSet (h : Chain f RT st sX sJ σ) (n k : ℕ) (r : TroId) :
    k ∈ (tnode f st n r).dealSet ↔ (n, (k, instFrame r [])) ∈ st.asks.delivDeals := by
  rw [h.tnode_eq, das_round_node_asks_deal_set_correct f (h.2.2.2.valid r), h.asks]
  exact (h.2.2.2.iasks r).delivDeals n (dealId k)

theorem Chain.evalSet (h : Chain f RT st sX sJ σ) (n d j : ℕ) (r : TroId) :
    (tnode f st n r).evalSet.lookup (d, j) ≠ none ↔
      (n, ((d, instFrame r []), Serialize.encodeNat j)) ∈ st.asks.evalDelivs := by
  rw [h.tnode_eq, das_round_node_asks_eval_set_received f (h.2.2.2.valid r), h.asks]
  exact (h.2.2.2.iasks r).evalDelivs n (dealId d) _

theorem Chain.icgOutput (h : Chain f RT st sX sJ σ) (n : ℕ) (r : TroId) :
    (tnode f st n r).icgOutput = (sX.2.inst r).outputs.lookup n := by
  rw [h.tnode_eq, das_round_node_icg_output_correct f (h.2.2.2.valid r), h.2.2.2.iicg r]

/-- The typed value of the RBC instance of proposer `j` in round `r`. -/
def rbcVal (rbc : RbcState) (r : TroId) (j : ℕ) : Option (ConsensusVal × List ℕ) :=
  (rbc.valueOf (j, instFrame r [])).bind decodeRbcValue

theorem Chain.rbcOutput (h : Chain f RT st sX sJ σ) {n j : ℕ} {r : TroId}
    {p : ConsensusVal × List ℕ} (hp : (tnode f st n r).rbcOutputs.lookup j = some p) :
    rbcVal sX.1.2 r j = some p := by
  rw [h.tnode_eq] at hp
  have := das_round_node_rbc_output_set_correct f (h.2.2.2.valid r) n j p hp
  rw [rbcValue, (h.2.2.2.irbc r).value] at this
  exact this

theorem Chain.rbcDeliv (h : Chain f RT st sX sJ σ) (n j : ℕ) (r : TroId) :
    (tnode f st n r).rbcOutputs.lookup j ≠ none ↔
      (n, (j, instFrame r [])) ∈ sX.1.2.delivs ∧ rbcVal sX.1.2 r j ≠ none := by
  rw [h.tnode_eq, das_round_node_rbc_output_set_received f (h.2.2.2.valid r), RbcDelivered,
    rbcValue, (h.2.2.2.irbc r).value, (h.2.2.2.irbc r).delivs]
  rfl

theorem Chain.icgVote (h : Chain f RT st sX sJ σ) {n j : ℕ} {r : TroId}
    (hn : nodeIsByz n = false) (hj : (n, j) ∈ (sX.2.inst r).validVotes) :
    ∃ v deals, (tnode f st n r).rbcOutputs.lookup j = some (v, deals) ∧
      v ∈ (tnode f st n r).validVotes ∧ deals.Nodup ∧ IsWeakQuorum deals ∧
      deals ⊆ (tnode f st n r).dealSet := by
  have := das_round_icg_vote_inv f (h.2.2.2.valid r) n j ((node_is_byz_false n).1 hn)
    (by rw [h.2.2.2.iicg r]; exact hj)
  rw [h.tnode_eq]
  revert this
  cases (nodeAt f (σ r) n).rbcOutputs.lookup j with
  | none => exact False.elim
  | some p => exact fun h' => ⟨p.1, p.2, rfl, h'⟩

theorem Chain.rbcInput (h : Chain f RT st sX sJ σ) {n : ℕ} {r : TroId}
    (hn : nodeIsByz n = false) {p : ConsensusVal × List ℕ}
    (hp : sX.1.2.valueOf (n, instFrame r []) = some (encodeRbcValue p)) :
    (tnode f st n r).proposal = some p.1 ∧ p.2 ⊆ (tnode f st n r).dealSet ∧ p.2.Nodup ∧
      IsWeakQuorum p.2 := by
  rw [h.tnode_eq]
  exact das_round_rbc_input_inv f (h.2.2.2.valid r) n p ((node_is_byz_false n).1 hn)
    (by rw [(h.2.2.2.irbc r).value]; exact hp)

/-- The request flags of an honest node in the TRO instance of round `r`. -/
theorem Chain.req (h : Chain f RT st sX sJ σ) {n : ℕ} (hn : nodeIsByz n = false) (r : TroId) :
    ((tnode f st n r).actReq = true ↔ (n, (n, instFrame r [])) ∈ st.asks.activations) ∧
      ((tnode f st n r).dealReq = true → (n, instFrame r []) ∈ st.asks.deals) := by
  have hinv := das_round_req_inv f (h.2.2.2.valid r) n ((node_is_byz_false n).1 hn)
  rw [h.tnode_eq, h.asks]
  exact ⟨hinv.1.trans ((h.2.2.2.iasks r).act n (dealId n)),
    fun hq => ((h.2.2.2.iasks r).deals (dealId n)).1 (hinv.2 hq)⟩

end Chain

end MvaImplWithRbcTro

/-! ### Round nodes -/

namespace DasRound

section NodeGrows

variable [ConsensusInputConfig]

/-- `c` extends `b`. -/
structure TGrows (b c : Node) : Prop where
  validVotes : b.validVotes ⊆ c.validVotes
  proposal : ∀ v, b.proposal = some v → c.proposal = some v
  dealSet : b.dealSet ⊆ c.dealSet
  evalSet : ∀ key, b.evalSet.lookup key ≠ none → c.evalSet.lookup key ≠ none
  rbcOutputs : ∀ j p, b.rbcOutputs.lookup j = some p → c.rbcOutputs.lookup j = some p
  icgOutput : ∀ o, b.icgOutput = some o → c.icgOutput = some o
  returned : b.returned = true → c.returned = true

theorem TGrows.refl (b : Node) : TGrows b b :=
  ⟨List.Subset.refl _, fun _ h => h, List.Subset.refl _, fun _ h => h, fun _ _ h => h,
    fun _ h => h, id⟩

theorem TGrows.trans {b c d : Node} (h1 : TGrows b c) (h2 : TGrows c d) : TGrows b d :=
  ⟨List.Subset.trans h1.validVotes h2.validVotes, fun v h => h2.proposal v (h1.proposal v h),
    List.Subset.trans h1.dealSet h2.dealSet, fun k h => h2.evalSet k (h1.evalSet k h),
    fun j p h => h2.rbcOutputs j p (h1.rbcOutputs j p h), fun o h => h2.icgOutput o (h1.icgOutput
        o h),
    fun h => h2.returned (h1.returned h)⟩

theorem TGrows.of_eq {b c : Node} (h : c = b) : TGrows b c := h ▸ TGrows.refl b

variable [ConsensusValSerial] in
theorem tgrows_addValidVote (v : ConsensusVal) (b : Node) : TGrows b (b.addValidVote v) := by
  refine ⟨fun _ h => ?_, fun _ h => h, List.Subset.refl _, fun _ h => h, fun _ _ h => h,
    fun _ h => h, id⟩
  simp only [Node.addValidVote, insertEnc_eq]
  exact List.mem_insert_iff.2 (Or.inr h)

theorem tgrows_propose (v : ConsensusVal) {b : Node} (hb : b.proposal = none) :
    TGrows b (b.propose v) :=
  ⟨List.Subset.refl _, (fun _ h => by rw [hb] at h; cases h), List.Subset.refl _, fun _ h => h,
    fun _ _ h => h, fun _ h => h, id⟩

theorem tgrows_recvDeal (k : ℕ) (b : Node) : TGrows b (b.recvDeal k) :=
  ⟨List.Subset.refl _, fun _ h => h, List.subset_cons_self _ _, fun _ h => h, fun _ _ h => h,
    fun _ h => h, id⟩

theorem tgrows_recvHash (d i v : ℕ) (b : Node) : TGrows b (b.recvHash d i v) := by
  refine ⟨List.Subset.refl _, fun _ h => h, List.Subset.refl _, fun k h => ?_, fun _ _ h => h,
    fun _ h => h, id⟩
  simp only [Node.recvHash]
  by_cases hk : k = (d, i)
  · subst hk
    simp
  · rwa [Finmap.lookup_insert_of_ne _ hk]

theorem tgrows_markReturned (b : Node) : TGrows b b.markReturned :=
  ⟨List.Subset.refl _, fun _ h => h, List.Subset.refl _, fun _ h => h, fun _ _ h => h,
    fun _ h => h, fun _ => rfl⟩

theorem tgrows_recvIcg (out : List ℕ) {b : Node} (hb : b.icgOutput = none) :
    TGrows b (b.recvIcg out) :=
  ⟨List.Subset.refl _, fun _ h => h, List.Subset.refl _, fun _ h => h, fun _ _ h => h,
    (fun _ h => by rw [hb] at h; cases h), id⟩

theorem tgrows_recvRbc (j : ℕ) (v : ConsensusVal) (deals : List ℕ) {b : Node}
    (hb : b.rbcOutputs.lookup j = none) : TGrows b (b.recvRbc j v deals) := by
  refine ⟨List.Subset.refl _, fun _ h => h, List.Subset.refl _, fun _ h => h, fun j' p h => ?_,
    fun _ h => h, id⟩
  simp only [Node.recvRbc]
  by_cases hj : j' = j
  · subst hj
    rw [hb] at h
    cases h
  · rwa [Finmap.lookup_insert_of_ne _ hj]

variable [ConsensusValSerial] [ConsensusParticipant] [AsksConfig] [ConsensusCommittee]
  [ConsensusNodeAssump]

omit [ConsensusValSerial] [ConsensusParticipant] [AsksConfig] [ConsensusCommittee]
  [ConsensusNodeAssump] in
theorem tgrows_recvEval (e : EvalId) (v : ℕ) (b : Node) : TGrows b (recvEval e v b) := by
  unfold recvEval
  split_ifs
  · split
    · exact tgrows_recvHash _ _ _ _
    · exact TGrows.refl _
  · exact TGrows.refl _

omit [ConsensusParticipant] [AsksConfig] [ConsensusCommittee] [ConsensusNodeAssump] in
theorem tgrows_recvRbcOutput (i : RbcId) (payload : ByteString) {b : Node}
    (hb : i.2 = [] → b.rbcOutputs.lookup i.1 = none) : TGrows b (recvRbcOutput i payload b) := by
  unfold recvRbcOutput
  split_ifs with h
  · split
    · exact tgrows_recvRbc _ _ _ (hb h)
    · exact TGrows.refl _
  · exact TGrows.refl _

omit [ConsensusParticipant] [AsksConfig] [ConsensusCommittee] [ConsensusNodeAssump] in
/-- Receiving an RBC output only changes the output of its proposer. -/
theorem recvRbcOutput_other (i : RbcId) (payload : ByteString) (b : Node) :
    (recvRbcOutput i payload b).validVotes = b.validVotes ∧
      (recvRbcOutput i payload b).dealSet = b.dealSet ∧
      ∀ j, (i.2 ≠ [] ∨ j ≠ i.1) →
        (recvRbcOutput i payload b).rbcOutputs.lookup j = b.rbcOutputs.lookup j := by
  unfold recvRbcOutput
  split_ifs with h
  · split
    · refine ⟨rfl, rfl, fun j hj => ?_⟩
      rcases hj with hj | hj
      · exact absurd h hj
      · simp only [Node.recvRbc]
        rw [Finmap.lookup_insert_of_ne _ hj]
    · exact ⟨rfl, rfl, fun _ _ => rfl⟩
  · exact ⟨rfl, rfl, fun _ _ => rfl⟩

omit [ConsensusNodeAssump] [AsksConfig] [ConsensusParticipant] in
theorem validRbcOutput_mono {b c : Node} {j : ℕ} (g : TGrows b c) (hd : c.dealSet = b.dealSet)
    (h : validRbcOutput b j = true) : validRbcOutput c j = true := by
  rw [validRbcOutput_eq] at h ⊢
  cases hb : b.rbcOutputs.lookup j with
  | none => rw [hb] at h; cases h
  | some p =>
    rw [hb] at h
    rw [g.rbcOutputs j p hb]
    simp only [decide_eq_true_eq] at h ⊢
    exact ⟨g.validVotes h.1, h.2.1, h.2.2.1, hd ▸ h.2.2.2⟩

end NodeGrows

end DasRound

namespace MvaImplWithRbcTro

open DasRound

section TroNode

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusNodeAssump]
  [ConsensusCommittee] [AsksConfig] (f : ℕ) [StandardConfig f] {J : MvaImplWithRbcTro}

omit [ConsensusNodeAssump] in
/-- Delivering RBC outputs with canonical identifiers to the node. -/
theorem deliverAll_tro (nid : ℕ) (r : TroId) :
    ∀ (outs : List (RbcId × ByteString)) (x : (J.troX f).NodeState),
      (∀ o ∈ outs, ∃ ow xw, o.1 = ownId ow xw) →
      (outs.map Prod.fst).Nodup →
      (∀ o ∈ outs, ∀ j, o.1 = (j, instFrame r []) →
        ((DasRound.impl f).instOf nid x.2 r).rbcOutputs.lookup j = none) →
      (outs.foldl (fun s o => (J.troX f).rbcHandleDeliver nid o.1 o.2 s) x).2.activated =
          x.2.activated ∧
        TGrows ((DasRound.impl f).instOf nid x.2 r)
          ((DasRound.impl f).instOf nid
            (outs.foldl (fun s o => (J.troX f).rbcHandleDeliver nid o.1 o.2 s) x).2 r) ∧
        ((DasRound.impl f).instOf nid
            (outs.foldl (fun s o => (J.troX f).rbcHandleDeliver nid o.1 o.2 s) x).2 r).dealSet =
          ((DasRound.impl f).instOf nid x.2 r).dealSet ∧
        ∀ j, (j, instFrame r []) ∉ outs.map Prod.fst →
          ((DasRound.impl f).instOf nid
            (outs.foldl (fun s o => (J.troX f).rbcHandleDeliver nid o.1 o.2 s) x).2
                r).rbcOutputs.lookup
            j = ((DasRound.impl f).instOf nid x.2 r).rbcOutputs.lookup j := by
  intro outs
  induction outs with
  | nil => exact fun x _ _ _ => ⟨rfl, TGrows.refl _, rfl, fun _ _ => rfl⟩
  | cons o outs ih =>
    intro x hcanon hnd hfresh
    obtain ⟨ow, xw, ho⟩ := hcanon o List.mem_cons_self
    obtain ⟨hno, hnd'⟩ := List.nodup_cons.1 hnd
    set x1 := (J.troX f).rbcHandleDeliver nid o.1 o.2 x with hx1
    -- the effect of the first delivery on instance `r`
    have h1 : x1.2.activated = x.2.activated ∧
        TGrows ((DasRound.impl f).instOf nid x.2 r) ((DasRound.impl f).instOf nid x1.2 r) ∧
        ((DasRound.impl f).instOf nid x1.2 r).dealSet =
          ((DasRound.impl f).instOf nid x.2 r).dealSet ∧
        ∀ j, (j, instFrame r []) ≠ o.1 →
          ((DasRound.impl f).instOf nid x1.2 r).rbcOutputs.lookup j =
            ((DasRound.impl f).instOf nid x.2 r).rbcOutputs.lookup j := by
      cases ow with
      | none =>
        have hx : x1 = (J.rbcHandleDeliver nid xw o.2 x.1, x.2) := by
          rw [hx1, ho]
          exact routeId_none (J := J) (T := DasRound.impl f) nid xw
            (fun i => J.rbcHandleDeliver nid i o.2)
            (fun i => (DasRound.impl f).rbcHandleDeliver nid i o.2) x
        rw [hx]
        exact ⟨rfl, TGrows.refl _, rfl, fun _ _ => rfl⟩
      | some r' =>
        have hx : x1 = (x.1, x.2.setInst r' ((DasRound.impl f).rbcHandleDeliver nid xw o.2
            ((DasRound.impl f).instOf nid x.2 r'))) := by
          rw [hx1, ho]
          exact routeId_some (J := J) (T := DasRound.impl f) nid r' xw
            (fun i => J.rbcHandleDeliver nid i o.2)
            (fun i => (DasRound.impl f).rbcHandleDeliver nid i o.2) x
        rw [hx]
        refine ⟨rfl, ?_, ?_, fun j hj => ?_⟩ <;> dsimp only <;> rw [TroImpl.instOf_setInst]
        · by_cases hr : r = r'
          · subst hr
            rw [ite_eq_left rfl]
            refine tgrows_recvRbcOutput xw o.2 fun hxw => ?_
            exact hfresh o List.mem_cons_self xw.1 (by rw [ho]; simp [ownId, ownerFrame, hxw])
          · rw [ite_eq_right hr]
            exact TGrows.refl _
        · by_cases hr : r = r'
          · subst hr
            rw [ite_eq_left rfl]
            exact (recvRbcOutput_other xw o.2 _).2.1
          · rw [ite_eq_right hr]
        · by_cases hr : r = r'
          · subst hr
            rw [ite_eq_left rfl]
            refine (recvRbcOutput_other xw o.2 _).2.2 j ?_
            by_contra hc
            push Not at hc
            apply hj
            rw [ho]
            simp [ownId, ownerFrame, hc.1, hc.2]
          · rw [ite_eq_right hr]
    obtain ⟨a1, g1, d1, l1⟩ := h1
    obtain ⟨a2, g2, d2, l2⟩ := ih x1 (fun o' ho' => hcanon o' (List.mem_cons_of_mem _ ho')) hnd'
      (fun o' ho' j hj => by
        rw [l1 j (fun h => hno (by rw [← h, ← hj]; exact List.mem_map_of_mem ho'))]
        exact hfresh o' (List.mem_cons_of_mem _ ho') j hj)
    refine ⟨by rw [List.foldl_cons, a2, a1], ?_, by rw [List.foldl_cons, d2, d1], fun j hj => ?_⟩
    · rw [List.foldl_cons]
      exact g1.trans g2
    · rw [List.foldl_cons, l2 j (fun h => hj (List.mem_cons_of_mem _ h)),
        l1 j (fun h => hj (by rw [h]; exact List.mem_cons_self))]

/-- The TRO instances of the node state `y` have grown from those of `x`. -/
def GrowT (x y : (J.troX f).NodeState) : Prop :=
  x.2.activated ⊆ y.2.activated ∧
    ∀ nid r, TGrows ((DasRound.impl f).instOf nid x.2 r) ((DasRound.impl f).instOf nid y.2 r)

omit [ConsensusNodeAssump] in
/-- A call of the functionalities by the TRO instances that lets every instance grow. -/
theorem growT_liftTroCall {α β : Type} (callJ : ℕ → J.NodeState → J.NodeState × List α)
    (frameJ : α → β)
    (callT : ℕ → (DasRound.impl f).NodeState → (DasRound.impl f).NodeState × List α)
    (frameT : TroId → α → β) (nid : ℕ) (hcall : ∀ s, TGrows s (callT nid s).1)
    (x : (J.troX f).NodeState) :
    GrowT f x (J.liftTroCall (DasRound.impl f) callJ frameJ callT frameT nid x).1 := by
  obtain ⟨h1, h2⟩ := TroImpl.callAll_grows (DasRound.impl f) callT frameT nid TGrows TGrows.refl
    (fun _ _ _ => TGrows.trans) hcall x.2
  refine ⟨fun a ha => ?_, fun _ r => h1 r⟩
  show a ∈ ((DasRound.impl f).callAll callT frameT nid x.2).1.activated
  rw [h2]
  exact ha

omit [ConsensusNodeAssump] in
/-- Requesting the activations only sets a request flag. -/
theorem tgrows_asksActivate (nid : ℕ) (s : Node) :
    TGrows s ((DasRound.impl f).asksActivate nid s).1 :=
  ⟨List.Subset.refl _, fun _ h => h, List.Subset.refl _, fun _ h => h, fun _ _ h => h,
    fun _ h => h, id⟩

omit [ConsensusNodeAssump] in
/-- Requesting the own deal only sets a request flag. -/
theorem tgrows_asksDeal (nid : ℕ) (s : Node) : TGrows s ((DasRound.impl f).asksDeal nid s).1 := by
  show TGrows s (if (s.actReq && !s.dealReq && !Das.inNats nid s.dealSet) = true then
    (({ s with dealReq := true } : Node), ([[]] : List ByteString))
    else (s, ([] : List ByteString))).1
  split
  · exact ⟨List.Subset.refl _, fun _ h => h, List.Subset.refl _, fun _ h => h, fun _ _ h => h,
      fun _ h => h, id⟩
  · exact TGrows.refl s

end TroNode

end MvaImplWithRbcTro

/-! ### Bracha and ICG helpers -/

namespace BrachaNode

variable [ConsensusParticipant] [ConsensusCommittee]

/-- The outputs collected in one send are new and distinct. -/
theorem collectOutputs_fresh (b : BrachaNode) :
    (b.collectOutputs.2.map Prod.fst).Nodup ∧ ∀ o ∈ b.collectOutputs.2, o.1 ∉ b.outputs := by
  obtain ⟨-, -, h3, h4⟩ := outputScanP_spec b b.pendO [] [] [] (b, []) b.pendO (by simp)
    (by simp) (by simp) (by simp)
  exact ⟨h3, h4⟩

/-- The instances output in one send have been activated. -/
theorem collectOutputs_activated (b : BrachaNode) :
    ∀ o ∈ b.collectOutputs.2, o.1 ∈ b.activated := fun o ho =>
  b.collectOutputs_spec.2 o ho

omit [ConsensusParticipant] [ConsensusCommittee] in
private theorem foldl_activated {α β : Type} (f : BrachaNode × List β → α → BrachaNode × List β)
    (hf : ∀ p x, (f p x).1.activated = p.1.activated) (l : List α) (p : BrachaNode × List β) :
    (l.foldl f p).1.activated = p.1.activated := by
  induction l generalizing p with
  | nil => rfl
  | cons x l ih => rw [List.foldl_cons, ih, hf]

theorem prepare_activated (b : BrachaNode) (nid : ℕ) (acts : List RbcId)
    (bs : List (ByteString × ByteString)) :
    (b.prepare nid acts bs).1.activated = acts ++ b.activated := by
  simp only [prepare, echoScanP_fst]
  rw [readyScanP_activated, foldl_activated, foldl_activated]
  · intro p x
    simp only [broadcastStep]
    split_ifs <;> rfl
  · rintro p ⟨src, m⟩
    simp only [echoStepIn]
    split_ifs
    · cases m with
      | init => simp only [echoStep]; split_ifs <;> rfl
      | _ => rfl
    · rfl

theorem collectOutputs_activated' (b : BrachaNode) :
    b.collectOutputs.1.activated = b.activated := by
  rw [b.collectOutputs_spec.1]

/-- When sending, a node broadcasts in an activated instance of its own that it has not broadcast
in yet. -/
theorem prepare_inputs {b : BrachaNode} {nid : ℕ} {acts : List RbcId}
    {bs : List (ByteString × ByteString)} {t v : ByteString} (hb : (t, v) ∈ bs)
    (hact : (nid, t) ∈ acts ++ b.activated) :
    ((b.prepare nid acts bs).1.inputs.lookup (nid, t)).isSome := by
  have hkeep : ∀ (l : List (ℕ × BrachaMsg)) (f : BrachaNode × List BrachaMsg → ℕ × BrachaMsg →
      BrachaNode × List BrachaMsg), (∀ p x, (f p x).1.inputs = p.1.inputs) →
      ∀ p, (l.foldl f p).1.inputs = p.1.inputs := by
    intro l f hf
    induction l with
    | nil => exact fun _ => rfl
    | cons x l ih => exact fun p => by rw [List.foldl_cons, ih, hf]
  have hbr : ∀ (l : List (ByteString × ByteString)) (p : BrachaNode × List BrachaMsg),
      (nid, t) ∈ p.1.activated →
      ((t, v) ∈ l ∨ (p.1.inputs.lookup (nid, t)).isSome) →
      ((l.foldl (broadcastStep nid) p).1.inputs.lookup (nid, t)).isSome := by
    intro l
    induction l with
    | nil =>
      intro p _ h
      rcases h with h | h
      · cases h
      · exact h
    | cons x l ih =>
      intro p ha h
      rw [List.foldl_cons]
      have ha' : (nid, t) ∈ (broadcastStep nid p x).1.activated := by
        unfold broadcastStep
        split_ifs
        · exact ha
        · exact ha
      refine ih _ ha' ?_
      rcases h with h | h
      · rcases List.mem_cons.1 h with rfl | h
        · refine .inr ?_
          unfold broadcastStep
          split_ifs with hc
          · simp
          · simp only [not_and] at hc
            exact Option.isSome_iff_ne_none.2 (hc ha)
        · exact .inl h
      · refine .inr ?_
        unfold broadcastStep
        split_ifs with hc
        · simp only
          by_cases hk : (nid, t) = (nid, x.1)
          · rw [hk, Finmap.lookup_insert]
            rfl
          · rw [Finmap.lookup_insert_of_ne _ hk]
            exact h
        · exact h
  simp only [prepare, echoScanP_fst]
  rw [readyScanP_inputs, hkeep]
  · exact hbr bs _ (by simpa using hact) (.inl hb)
  · rintro p ⟨src, m⟩
    simp only [echoStepIn]
    split_ifs
    · cases m with
      | init => simp only [echoStep]; split_ifs <;> rfl
      | _ => rfl
    · rfl

end BrachaNode

/-! #### Calls of the secret sharing functionality -/

namespace AsksState

theorem mem_dealAll (nid : ℕ) {tag : ByteString} :
    ∀ (tags : List ByteString) (st : AsksState), tag ∈ tags →
      (nid, (nid, tag)) ∈ st.activations → (nid, tag) ∈ (st.dealAll nid tags).deals := by
  intro tags
  induction tags with
  | nil => intro _ h; cases h
  | cons t tags ih =>
    intro st ht ha
    have hstep : st.dealAll nid (t :: tags) = (if (nid, (nid, t)) ∈ st.activations ∧
        (nid, t) ∉ st.deals then st.deal (nid, t) else st).dealAll nid tags := rfl
    have hmono : ∀ (l : List ByteString) (s : AsksState), (nid, tag) ∈ s.deals →
        (nid, tag) ∈ (s.dealAll nid l).deals := by
      intro l
      induction l with
      | nil => exact fun _ h => h
      | cons t' l ih' =>
        intro s hs
        have hs' : s.dealAll nid (t' :: l) = (if (nid, (nid, t')) ∈ s.activations ∧
            (nid, t') ∉ s.deals then s.deal (nid, t') else s).dealAll nid l := rfl
        rw [hs']
        refine ih' _ ?_
        split_ifs
        · exact List.mem_cons_of_mem _ hs
        · exact hs
    rw [hstep]
    rcases List.mem_cons.1 ht with rfl | ht
    · refine hmono _ _ ?_
      split_ifs with hc
      · exact List.mem_cons_self
      · simp only [not_and, not_not] at hc
        exact hc ha
    · refine ih _ ht ?_
      split_ifs
      · exact ha
      · exact ha

theorem mem_reconstructAll (nid : ℕ) {d : DealId} :
    ∀ (ds : List DealId) (st : AsksState), d ∈ ds → (nid, d) ∈ st.activations →
      (nid, d) ∈ st.delivDeals → (nid, d) ∈ (st.reconstructAll nid ds).recons := by
  intro ds
  induction ds with
  | nil => intro _ h; cases h
  | cons d' ds ih =>
    intro st hd ha hdd
    have hstep : st.reconstructAll nid (d' :: ds) = (if (nid, d') ∈ st.activations ∧
        (nid, d') ∈ st.delivDeals then st.reconstruct nid d' else st).reconstructAll nid ds := rfl
    have hmono : ∀ (l : List DealId) (s : AsksState), (nid, d) ∈ s.recons →
        (nid, d) ∈ (s.reconstructAll nid l).recons := by
      intro l
      induction l with
      | nil => exact fun _ h => h
      | cons d'' l ih' =>
        intro s hs
        have hs' : s.reconstructAll nid (d'' :: l) = (if (nid, d'') ∈ s.activations ∧
            (nid, d'') ∈ s.delivDeals then s.reconstruct nid d'' else s).reconstructAll nid l := rfl
        rw [hs']
        refine ih' _ ?_
        split_ifs
        · exact List.mem_cons_of_mem _ hs
        · exact hs
    rw [hstep]
    rcases List.mem_cons.1 hd with rfl | hd
    · refine hmono _ _ ?_
      rw [ite_eq_left ⟨ha, hdd⟩]
      exact List.mem_cons_self
    · refine ih _ hd ?_ ?_
      · split_ifs
        · exact ha
        · exact ha
      · split_ifs
        · exact hdd
        · exact hdd

theorem mem_callEvalAll (nid : ℕ) {e : EvalId} :
    ∀ (es : List EvalId) (st : AsksState), e ∈ es → (nid, e.1) ∈ st.recons →
      (nid, e) ∈ (st.callEvalAll nid es).evalCalls := by
  intro es
  induction es with
  | nil => intro _ h; cases h
  | cons e' es ih =>
    intro st he hr
    have hstep : st.callEvalAll nid (e' :: es) = (if (nid, e'.1) ∈ st.recons then
        st.callEval nid e' else st).callEvalAll nid es := rfl
    have hmono : ∀ (l : List EvalId) (s : AsksState), (nid, e) ∈ s.evalCalls →
        (nid, e) ∈ (s.callEvalAll nid l).evalCalls := by
      intro l
      induction l with
      | nil => exact fun _ h => h
      | cons e'' l ih' =>
        intro s hs
        have hs' : s.callEvalAll nid (e'' :: l) = (if (nid, e''.1) ∈ s.recons then
            s.callEval nid e'' else s).callEvalAll nid l := rfl
        rw [hs']
        refine ih' _ ?_
        split_ifs
        · exact List.mem_cons_of_mem _ hs
        · exact hs
    rw [hstep]
    rcases List.mem_cons.1 he with rfl | he
    · refine hmono _ _ ?_
      rw [ite_eq_left hr]
      exact List.mem_cons_self
    · refine ih _ he ?_
      split_ifs
      · exact hr
      · exact hr

end AsksState

namespace MvaImplWithRbcIcg

open IndexCoverGather

variable [ConsensusParticipant] [ConsensusCommittee]

/-- Voting for a participant in an activated instance. -/
theorem voteAll_mem (nid : ℕ) {i : IcgId} {j : ℕ} (hj : j ∈ participants) :
    ∀ (reqs : List (IcgId × ℕ)) (w : Instances impl.NodeState), (i, j) ∈ reqs →
      i ∈ w.activated → j ∈ (impl.instOf nid (impl.voteAll nid reqs w) i).validVotes := by
  intro reqs
  induction reqs with
  | nil => intro _ h; cases h
  | cons q reqs ih =>
    intro w hq hi
    have hstep : impl.voteAll nid (q :: reqs) w = impl.voteAll nid reqs
        (if q.1 ∈ w.activated ∧ q.2 ∈ participants then
          w.setInst q.1 (impl.addValidVote nid q.2 (impl.instOf nid w q.1)) else w) := rfl
    rw [hstep]
    by_cases hc : q.1 ∈ w.activated ∧ q.2 ∈ participants
    · rw [ite_eq_left hc]
      rcases List.mem_cons.1 hq with rfl | hq
      · refine (voteAll_inst nid reqs _ i).1.2.2.2.2.2.2.2.2.2.2.1 ?_
        rw [IcgImpl.instOf_setInst', ite_eq_left rfl]
        exact List.mem_insert_iff.2 (Or.inl rfl)
      · exact ih _ hq hi
    · rw [ite_eq_right hc]
      exact ih w (by
        rcases List.mem_cons.1 hq with rfl | hq
        · exact absurd ⟨hi, hj⟩ hc
        · exact hq) hi

end MvaImplWithRbcIcg

namespace MvaImplWithRbcTro

open DasRound

section TroSend

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusNodeAssump]
  [ConsensusCommittee] [AsksConfig] (f : ℕ) [StandardConfig f] {J : MvaImplWithRbcTro}

/-- The state of node `nid` of `J.troX f` after the reliable broadcast stage of a send:
activations, broadcasts, and the delivery of the collected outputs. -/
def sendRbcX (nid : ℕ) (s : (J.troX f).icgM.NodeState) : (J.troX f).NodeState :=
  ((((J.troX f).withIcg IndexCoverGather.impl).sendPrep nid s).1.collectOutputs.2.foldl
    (fun x o => (J.troX f).rbcHandleDeliver nid o.1 o.2 x)
    ((MvaImplWithRBC.readyPairs (((J.troX f).withIcg IndexCoverGather.impl).sendPrep nid s).2).foldl
      (fun x o => (J.troX f).rbcHandlePeek nid o.1 o.2 x)
      ((J.troX f).rbcBroadcast nid ((J.troX f).rbcActivate nid s.1.1).1).1))

omit [ConsensusNodeAssump] in
theorem foldl_rbcHandlePeek (nid : ℕ) :
    ∀ (outs : List (RbcId × ByteString)) (y : ((J.troX f).withIcg IndexCoverGather.impl).NodeState),
      outs.foldl (fun s o =>
        ((J.troX f).withIcg IndexCoverGather.impl).rbcHandlePeek nid o.1 o.2 s) y =
      (outs.foldl (fun x o => (J.troX f).rbcHandlePeek nid o.1 o.2 x) y.1, y.2) := by
  intro outs
  induction outs with
  | nil => exact fun _ => rfl
  | cons o outs ih => exact fun y => ih _

omit [ConsensusNodeAssump] in
/-- Peeks do not change the TRO instances. -/
theorem foldl_rbcHandlePeek_snd (nid : ℕ) :
    ∀ (outs : List (RbcId × ByteString)) (y : (J.troX f).NodeState),
      (outs.foldl (fun x o => (J.troX f).rbcHandlePeek nid o.1 o.2 x) y).2 = y.2 := by
  intro outs
  induction outs with
  | nil => exact fun _ => rfl
  | cons o outs ih =>
    intro y
    refine (ih _).trans ?_
    change ((match o.1.2 with
      | 1 :: tag => (J.rbcHandlePeek nid (o.1.1, tag) o.2 y.1, y.2)
      | _ => y) : (J.troX f).NodeState).2 = y.2
    split <;> rfl

omit [ConsensusNodeAssump] in
theorem foldl_rbcHandleDeliver (nid : ℕ) :
    ∀ (outs : List (RbcId × ByteString)) (y : ((J.troX f).withIcg IndexCoverGather.impl).NodeState),
      outs.foldl (fun s o =>
        ((J.troX f).withIcg IndexCoverGather.impl).rbcHandleDeliver nid o.1 o.2 s) y =
      (outs.foldl (fun x o => (J.troX f).rbcHandleDeliver nid o.1 o.2 x) y.1, y.2) := by
  intro outs
  induction outs with
  | nil => exact fun _ => rfl
  | cons o outs ih => exact fun y => ih _

omit [ConsensusNodeAssump] in
/-- The states of node `nid` in the TRO and ICG instances after a send. -/
theorem node_doSend_tro (nid : ℕ) (st : (J.troX f).icgM.State) :
    let x := sendRbcX f nid ((J.troX f).icgM.node st nid)
    let a := (J.troX f).icgActivate nid x
    let v := (J.troX f).icgAddValidVote nid a.1
    xnode f ((J.troX f).icgM.doSend nid st) nid = ((J.troX f).send nid v.1).1 ∧
      ((J.troX f).icgM.node ((J.troX f).icgM.doSend nid st) nid).1.2 =
        (IndexCoverGather.impl.sendAll nid (IndexCoverGather.impl.voteAll nid v.2
          (((J.troX f).icgM.node st nid).1.2.activateAll a.2))).1 := by
  intro x a v
  have h := MvaImpl.node_doSend (J.troX f).icgM nid st nid
  rw [ite_eq_left rfl] at h
  refine ⟨?_, ?_⟩
  · simp only [xnode, h]
    change ((((J.troX f).withIcg IndexCoverGather.impl).send nid _).1).1 = _
    rw [foldl_rbcHandlePeek f nid, foldl_rbcHandleDeliver f nid]
    rfl
  · rw [h]
    change ((((J.troX f).withIcg IndexCoverGather.impl).send nid _).1).2 = _
    rw [foldl_rbcHandlePeek f nid, foldl_rbcHandleDeliver f nid]
    rfl

end TroSend

end MvaImplWithRbcTro

namespace MvaImplWithRbcTro

open DasRound

section TroSendEffects

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusNodeAssump]
  [ConsensusCommittee] [AsksConfig] (f : ℕ) [StandardConfig f] {J : MvaImplWithRbcTro}

omit [ConsensusNodeAssump] in
theorem voteAll_tro (nid : ℕ) (r : TroId) :
    ∀ (reqs : List (TroId × ConsensusVal)) (w : Instances (DasRound.impl f).NodeState),
      ((DasRound.impl f).voteAll nid reqs w).activated = w.activated ∧
        TGrows ((DasRound.impl f).instOf nid w r)
          ((DasRound.impl f).instOf nid ((DasRound.impl f).voteAll nid reqs w) r) ∧
        ((DasRound.impl f).instOf nid ((DasRound.impl f).voteAll nid reqs w) r).dealSet =
          ((DasRound.impl f).instOf nid w r).dealSet := by
  intro reqs
  induction reqs with
  | nil => exact fun w => ⟨rfl, TGrows.refl _, rfl⟩
  | cons q reqs ih =>
    intro w
    have hstep : (DasRound.impl f).voteAll nid (q :: reqs) w = (DasRound.impl f).voteAll nid reqs
        (if q.1 ∈ w.activated then w.setInst q.1 ((DasRound.impl f).addValidVote nid q.2
          ((DasRound.impl f).instOf nid w q.1)) else w) := rfl
    rw [hstep]
    by_cases hc : q.1 ∈ w.activated
    · rw [ite_eq_left hc]
      obtain ⟨h1, h2, h3⟩ := ih (w.setInst q.1 ((DasRound.impl f).addValidVote nid q.2
        ((DasRound.impl f).instOf nid w q.1)))
      refine ⟨h1, TGrows.trans ?_ h2, by
        rw [h3, TroImpl.instOf_setInst]
        split_ifs with hr
        · subst hr
          rfl
        · rfl⟩
      rw [TroImpl.instOf_setInst]
      split_ifs with hr
      · subst hr
        exact tgrows_addValidVote q.2 _
      · exact TGrows.refl _
    · rw [ite_eq_right hc]
      exact ih w

omit [ConsensusNodeAssump] in
theorem proposeAll_tro (nid : ℕ) (r : TroId) :
    ∀ (reqs : List (TroId × ConsensusVal)) (w : Instances (DasRound.impl f).NodeState),
      ((DasRound.impl f).proposeAll nid reqs w).activated = w.activated ∧
        TGrows ((DasRound.impl f).instOf nid w r)
          ((DasRound.impl f).instOf nid ((DasRound.impl f).proposeAll nid reqs w) r) ∧
        ((DasRound.impl f).instOf nid ((DasRound.impl f).proposeAll nid reqs w) r).dealSet =
          ((DasRound.impl f).instOf nid w r).dealSet := by
  intro reqs
  induction reqs with
  | nil => exact fun w => ⟨rfl, TGrows.refl _, rfl⟩
  | cons q reqs ih =>
    intro w
    have hstep : (DasRound.impl f).proposeAll nid (q :: reqs) w =
        (DasRound.impl f).proposeAll nid reqs
          (if q.1 ∈ w.activated ∧
              (DasRound.impl f).hasProposed nid ((DasRound.impl f).instOf nid w q.1) = false then
            w.setInst q.1 ((DasRound.impl f).propose nid q.2
              ((DasRound.impl f).instOf nid w q.1)) else w) := rfl
    rw [hstep]
    by_cases hc : q.1 ∈ w.activated ∧
        (DasRound.impl f).hasProposed nid ((DasRound.impl f).instOf nid w q.1) = false
    · rw [ite_eq_left hc]
      obtain ⟨h1, h2, h3⟩ := ih (w.setInst q.1 ((DasRound.impl f).propose nid q.2
        ((DasRound.impl f).instOf nid w q.1)))
      refine ⟨h1, TGrows.trans ?_ h2, by
        rw [h3, TroImpl.instOf_setInst]
        split_ifs with hr
        · subst hr
          rfl
        · rfl⟩
      rw [TroImpl.instOf_setInst]
      split_ifs with hr
      · subst hr
        refine tgrows_propose q.2 ?_
        have := hc.2
        simp only [DasRound.impl, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at this
        exact this
      · exact TGrows.refl _
    · rw [ite_eq_right hc]
      exact ih w

omit [ConsensusNodeAssump] in
/-- The reliable broadcast requests of a node. -/
theorem rbc_requests (nid : ℕ) (x0 : (J.troX f).NodeState) :
    SameT f x0 ((J.troX f).rbcBroadcast nid ((J.troX f).rbcActivate nid x0).1).1 ∧
      (∀ i ∈ ((J.troX f).rbcActivate nid x0).2, ∃ ow xw, i = ownId ow xw) ∧
      (∀ r ∈ x0.2.activated, ∀ k ∈ participants,
        (k, instFrame r []) ∈ ((J.troX f).rbcActivate nid x0).2) ∧
      (∀ r ∈ x0.2.activated, ∀ v, ((DasRound.impl f).instOf nid x0.2 r).proposal = some v →
        IsWeakQuorum ((DasRound.impl f).instOf nid x0.2 r).dealSet.dedup →
        (instFrame r [], encodeRbcValue (v, ((DasRound.impl f).instOf nid x0.2 r).dealSet.dedup)) ∈
          ((J.troX f).rbcBroadcast nid ((J.troX f).rbcActivate nid x0).1).2) := by
  have ha := TroImpl.callAll_id (DasRound.impl f) (DasRound.impl f).rbcActivate troInstId nid
    (fun _ => rfl) x0.2
  set x1 := ((J.troX f).rbcActivate nid x0).1 with hx1
  have hs1 : SameT f x0 x1 := sameT_liftTroCall f _ _ _ _ nid (fun _ => rfl) x0
  have hb := TroImpl.callAll_id (DasRound.impl f) (DasRound.impl f).rbcBroadcast
    (fun r b => (instFrame r b.1, b.2)) nid (fun _ => rfl) x1.2
  have hs2 : SameT f x1 ((J.troX f).rbcBroadcast nid x1).1 :=
    sameT_liftTroCall f _ _ _ _ nid (fun _ => rfl) x1
  refine ⟨⟨hs2.1.trans hs1.1, fun n r => (hs2.2 n r).trans (hs1.2 n r)⟩, fun i hi => ?_,
    fun r hr k hk => ?_, fun r hr v hv hq => ?_⟩
  · change i ∈ (J.rbcActivate nid x0.1).2.map protoId ++
      ((DasRound.impl f).callAll (DasRound.impl f).rbcActivate troInstId nid x0.2).2 at hi
    rw [List.mem_append, ha.2.2] at hi
    rcases hi with hi | hi
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hi
      exact ⟨none, x, rfl⟩
    · obtain ⟨r, -, hi⟩ := List.mem_flatMap.1 hi
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hi
      exact ⟨some r, x, rfl⟩
  · change (k, instFrame r []) ∈ (J.rbcActivate nid x0.1).2.map protoId ++
      ((DasRound.impl f).callAll (DasRound.impl f).rbcActivate troInstId nid x0.2).2
    rw [List.mem_append, ha.2.2]
    refine .inr (List.mem_flatMap.2 ⟨r, hr, List.mem_map.2 ⟨rbcId k, ?_, rfl⟩⟩)
    exact List.mem_map.2 ⟨k, hk, rfl⟩
  · change _ ∈ (J.rbcBroadcast nid x1.1).2.map (fun b => (protoFrame b.1, b.2)) ++
      ((DasRound.impl f).callAll (DasRound.impl f).rbcBroadcast
        (fun r b => (instFrame r b.1, b.2)) nid x1.2).2
    rw [List.mem_append, hb.2.2]
    refine .inr (List.mem_flatMap.2 ⟨r, hs1.1 ▸ hr, List.mem_map.2 ⟨([], _), ?_, rfl⟩⟩)
    have hview : (DasRound.impl f).instOf nid x1.2 r = (DasRound.impl f).instOf nid x0.2 r :=
      hs1.2 nid r
    change ([], _) ∈ (match ((DasRound.impl f).instOf nid x1.2 r).proposal with
      | none => []
      | some value =>
        let deals := ((DasRound.impl f).instOf nid x1.2 r).dealSet.dedup
        if IsWeakQuorum deals then [([], encodeRbcValue (value, deals))] else [])
    rw [hview, hv]
    simp only [hq, ↓reduceIte, List.mem_singleton]
    rfl

omit [ConsensusNodeAssump] in
/-- The effects of a send on the TRO instances of the sender, its votes in the ICG instances, and
its instances of reliable broadcast. -/
theorem send_effects {st : (J.troX f).icgM.State} {nid : ℕ} (hnid1 : nid ∈ participants)
    (hcanon : ∀ i ∈ (MvaImplWithRBC.bnode (J := (J.troX f).withIcg IndexCoverGather.impl)
      st nid).activated, ∃ ow xw, i = ownId ow xw)
    (hout : ∀ r j, (tnode f st nid r).rbcOutputs.lookup j ≠ none →
      (j, instFrame r []) ∈ (MvaImplWithRBC.bnode (J := (J.troX f).withIcg IndexCoverGather.impl)
        st nid).outputs)
    (hnd : ((J.troX f).icgM.node st nid).1.2.activated.Nodup) (r : TroId) :
    TGrows (tnode f st nid r) (tnode f ((J.troX f).icgM.doSend nid st) nid r) ∧
      (xnode f st nid).2.activated ⊆ (xnode f ((J.troX f).icgM.doSend nid st) nid).2.activated ∧
      (r ∈ (xnode f st nid).2.activated → r ∈ ((J.troX f).icgM.node st nid).1.2.activated →
        ∀ j ∈ participants, validRbcOutput (tnode f st nid r) j = true →
          j ∈ (MvaImplWithRbcIcg.inode ((J.troX f).icgM.doSend nid st) nid r).validVotes) ∧
      (r ∈ (xnode f st nid).2.activated → ∀ k ∈ participants,
        (k, instFrame r []) ∈ (MvaImplWithRBC.bnode (J := (J.troX f).withIcg IndexCoverGather.impl)
          ((J.troX f).icgM.doSend nid st) nid).activated) ∧
      (r ∈ (xnode f st nid).2.activated → ∀ v, (tnode f st nid r).proposal = some v →
        IsWeakQuorum (tnode f st nid r).dealSet.dedup →
        ((MvaImplWithRBC.bnode (J := (J.troX f).withIcg IndexCoverGather.impl)
          ((J.troX f).icgM.doSend nid st) nid).inputs.lookup (nid, instFrame r [])).isSome) := by
  set s := (J.troX f).icgM.node st nid with hs
  obtain ⟨hs0, hacan, hamem, hbmem⟩ := rbc_requests f nid s.1.1
  set P := ((J.troX f).withIcg IndexCoverGather.impl).sendPrep nid s with hP
  set x1 := (MvaImplWithRBC.readyPairs P.2).foldl
    (fun x o => (J.troX f).rbcHandlePeek nid o.1 o.2 x)
    ((J.troX f).rbcBroadcast nid ((J.troX f).rbcActivate nid s.1.1).1).1 with hx1
  have hs1 : SameT f s.1.1 x1 := by
    have hpk := foldl_rbcHandlePeek_snd f nid (MvaImplWithRBC.readyPairs P.2)
      ((J.troX f).rbcBroadcast nid ((J.troX f).rbcActivate nid s.1.1).1).1
    unfold SameT at hs0 ⊢
    rw [hpk]
    exact hs0
  have hPeq : P = s.2.prepare nid ((J.troX f).rbcActivate nid s.1.1).2
      ((J.troX f).rbcBroadcast nid ((J.troX f).rbcActivate nid s.1.1).1).2 := rfl
  have hPact : P.1.activated = ((J.troX f).rbcActivate nid s.1.1).2 ++ s.2.activated := by
    rw [hPeq]
    exact BrachaNode.prepare_activated _ _ _ _
  have hPout : P.1.outputs = s.2.outputs := by
    rw [hPeq]
    exact BrachaNode.prepare_outputs _ _ _ _
  set outs := P.1.collectOutputs.2 with houts
  have hcanon' : ∀ o ∈ outs, ∃ ow xw, o.1 = ownId ow xw := fun o ho => by
    have := BrachaNode.collectOutputs_activated P.1 o ho
    rw [hPact, List.mem_append] at this
    rcases this with h | h
    · exact hacan _ h
    · exact hcanon _ h
  obtain ⟨hnd', hfr⟩ := BrachaNode.collectOutputs_fresh P.1
  have hfresh : ∀ o ∈ outs, ∀ j, o.1 = (j, instFrame r []) →
      ((DasRound.impl f).instOf nid x1.2 r).rbcOutputs.lookup j = none := by
    intro o ho j hj
    rw [hs1.2 nid r]
    by_contra hne
    have := hout r j hne
    rw [← hj] at this
    exact hfr o ho (by rw [hPout]; exact this)
  obtain ⟨d1, d2, d3, -⟩ := deliverAll_tro f nid r outs x1 hcanon' hnd' hfresh
  -- the remaining stages of the send
  have hx : sendRbcX f nid s = outs.foldl (fun x o => (J.troX f).rbcHandleDeliver nid o.1 o.2 x)
      x1 :=
    rfl
  obtain ⟨hxn, hicg⟩ := node_doSend_tro f nid st
  set x := sendRbcX f nid s with hxdef
  set a := (J.troX f).icgActivate nid x with ha
  set w := (DasRound.impl f).proposeAll nid (J.troPropose nid (J.troAddValidVote nid a.1.1).1).2
    ((DasRound.impl f).voteAll nid (J.troAddValidVote nid a.1.1).2 a.1.2) with hw
  have hcall := TroImpl.callAll_id (DasRound.impl f) (DasRound.impl f).icgVote (fun r j => (r, j))
    nid (fun _ => rfl) w
  have hv1 : ((J.troX f).icgAddValidVote nid a.1).1.2 =
      ((DasRound.impl f).callAll (DasRound.impl f).icgVote (fun r j => (r, j)) nid w).1 := rfl
  have hv2 : ((J.troX f).icgAddValidVote nid a.1).2 =
      ((DasRound.impl f).callAll (DasRound.impl f).icgVote (fun r j => (r, j)) nid w).2 := rfl
  have ha1 : a.1.2 = x.2.activateAll a.2 := rfl
  have hxn' : (xnode f ((J.troX f).icgM.doSend nid st) nid).2 =
      ((DasRound.impl f).callAll (DasRound.impl f).icgVote (fun r j => (r, j)) nid w).1 := by
    rw [hxn]
    exact hv1
  obtain ⟨vA, vG, vD⟩ := voteAll_tro f nid r (J.troAddValidVote nid a.1.1).2 a.1.2
  obtain ⟨pA, pG, pD⟩ := proposeAll_tro f nid r (J.troPropose nid (J.troAddValidVote nid a.1.1).1).2
    ((DasRound.impl f).voteAll nid (J.troAddValidVote nid a.1.1).2 a.1.2)
  have hxv : (DasRound.impl f).instOf nid x.2 r = (DasRound.impl f).instOf nid a.1.2 r := rfl
  have hg : TGrows (tnode f st nid r) ((DasRound.impl f).instOf nid w r) := by
    refine TGrows.trans ?_ (vG.trans pG)
    rw [← hxv, hx]
    exact (TGrows.of_eq (hs1.2 nid r)).trans d2
  have hdeal : ((DasRound.impl f).instOf nid w r).dealSet = (tnode f st nid r).dealSet := by
    rw [pD, vD, ← hxv, hx, d3]
    exact congrArg DasRound.Node.dealSet (hs1.2 nid r)
  have hactw : (xnode f st nid).2.activated ⊆ w.activated := by
    rw [pA, vA, ha1]
    intro r' hr'
    rw [Instances.mem_activateAll]
    refine .inr ?_
    rw [hx, d1, hs1.1]
    exact hr'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [tnode, hxn']
    rw [hcall.1 r]
    exact hg
  · rw [hxn', hcall.2.1]
    exact hactw
  · intro hr hri j hj hval
    have hvw : validRbcOutput ((DasRound.impl f).instOf nid w r) j = true :=
      validRbcOutput_mono hg hdeal hval
    have hreq : (r, j) ∈ ((J.troX f).icgAddValidVote nid a.1).2 := by
      rw [hv2, hcall.2.2]
      refine List.mem_flatMap.2 ⟨r, hactw hr, List.mem_map.2 ⟨j, ?_, rfl⟩⟩
      exact List.mem_filter.2 ⟨hj, hvw⟩
    have hnd2 : (s.1.2.activateAll a.2).activated.Nodup := Instances.nodup_activateAll _ _ hnd
    have hri' : r ∈ (s.1.2.activateAll a.2).activated :=
      (Instances.mem_activateAll _ _ _).2 (.inr hri)
    have hvote := MvaImplWithRbcIcg.voteAll_mem nid hj _ _ hreq hri'
    obtain ⟨-, hvact⟩ := MvaImplWithRbcIcg.voteAll_inst nid ((J.troX f).icgAddValidVote nid a.1).2
      (s.1.2.activateAll a.2) r
    simp only [MvaImplWithRbcIcg.inode, hicg]
    rw [IcgImpl.sendAll_inst _ _ _ (hvact ▸ hnd2), hvact, ite_eq_left hri']
    have key : ∀ b : IndexCoverGather.Node, j ∈ b.validVotes →
        j ∈ (IndexCoverGather.Node.sendSteps nid b).1.validVotes := fun b hb => by
      rw [(IndexCoverGather.Node.frozen_eq (IndexCoverGather.Node.sendSteps_ok nid b).1).1]
      exact hb
    exact key _ hvote
  · intro hr k hk
    rw [MvaImplWithRBC.bnode_doSend_self, BrachaNode.collectOutputs_activated', ← hP, hPact]
    exact List.mem_append_left _ (hamem r hr k hk)
  · intro hr v hv hq
    rw [MvaImplWithRBC.bnode_doSend_self, (BrachaNode.collectOutputs_spec _).1, ← hP, hPeq]
    exact BrachaNode.prepare_inputs (hbmem r hr v hv hq)
      (List.mem_append_left _ (hamem r hr nid hnid1))

omit [ConsensusNodeAssump] in
/-- A local step of the TRO instances: the instances that can deliver do so. -/
theorem collectTro_inst (nid : ℕ) (z : J.NodeState) (w : Instances (DasRound.impl f).NodeState)
    (hnd : w.activated.Nodup) (r : TroId) :
    (DasRound.impl f).instOf nid (J.collectTroOutputs (DasRound.impl f) nid (z, w)).2 r =
      if r ∈ w.activated then
        (match (DasRound.impl f).tryDeliver nid ((DasRound.impl f).instOf nid w r) with
          | some _ => (DasRound.impl f).markDelivered nid ((DasRound.impl f).instOf nid w r)
          | none => (DasRound.impl f).instOf nid w r)
      else (DasRound.impl f).instOf nid w r := by
  refine (Instances.foldl_proj _ Prod.snd _ (fun _ b =>
    match (DasRound.impl f).tryDeliver nid b with
    | some _ => (DasRound.impl f).markDelivered nid b
    | none => b) (fun a j k => ?_) (fun a j => ?_) w.activated hnd (z, w) r).1
  · cases h : (DasRound.impl f).tryDeliver nid ((DasRound.impl f).instOf nid a.2 j) with
    | some out =>
      simp only
      exact TroImpl.instOf_setInst _ _ _ _ _ _
    | none =>
      simp only
      split_ifs with hk
      · rw [hk]
      · rfl
  · cases (DasRound.impl f).tryDeliver nid ((DasRound.impl f).instOf nid a.2 j) <;> rfl

omit [ConsensusNodeAssump] in
theorem collectTro_activated (nid : ℕ) (z : J.NodeState)
    (w : Instances (DasRound.impl f).NodeState) :
    (J.collectTroOutputs (DasRound.impl f) nid (z, w)).2.activated = w.activated := by
  suffices ∀ (l : List TroId) (p : J.TroNodeState (DasRound.impl f)), (l.foldl (fun p r =>
      match (DasRound.impl f).tryDeliver nid ((DasRound.impl f).instOf nid p.2 r) with
      | some out => (J.troHandleDeliver nid r out p.1,
          p.2.setInst r ((DasRound.impl f).markDelivered nid ((DasRound.impl f).instOf nid p.2 r)))
      | none => p) p).2.activated = p.2.activated from this _ _
  intro l
  induction l with
  | nil => exact fun _ => rfl
  | cons j l ih =>
    intro p
    rw [List.foldl_cons, ih]
    cases (DasRound.impl f).tryDeliver nid ((DasRound.impl f).instOf nid p.2 j) <;> rfl

omit [ConsensusNodeAssump] in
/-- The outputs of ICG are handed to the TRO instances. -/
theorem icgCollect_tro (nid : ℕ) (r : TroId) (w2 : Instances IndexCoverGather.impl.NodeState) :
    ∀ (l : List IcgId), l.Nodup → ∀ (p : (J.troX f).IcgNodeState IndexCoverGather.impl),
      (∀ i ∈ l, IndexCoverGather.impl.instOf nid p.2 i = IndexCoverGather.impl.instOf nid w2 i) →
      (l.foldl (fun p i =>
        match IndexCoverGather.impl.tryOutput nid (IndexCoverGather.impl.instOf nid p.2 i) with
        | some out => ((J.troX f).icgHandleOutput nid i out p.1,
            p.2.setInst i (IndexCoverGather.impl.markOutput nid
              (IndexCoverGather.impl.instOf nid p.2 i)))
        | none => p) p).1.2.activated = p.1.2.activated ∧
      ((DasRound.impl f).instOf nid (l.foldl (fun p i =>
        match IndexCoverGather.impl.tryOutput nid (IndexCoverGather.impl.instOf nid p.2 i) with
        | some out => ((J.troX f).icgHandleOutput nid i out p.1,
            p.2.setInst i (IndexCoverGather.impl.markOutput nid
              (IndexCoverGather.impl.instOf nid p.2 i)))
        | none => p) p).1.2 r = (DasRound.impl f).instOf nid p.1.2 r ∨
        r ∈ l ∧
        ∃ out, IndexCoverGather.impl.tryOutput nid (IndexCoverGather.impl.instOf nid w2 r) = some
            out ∧
          (DasRound.impl f).instOf nid (l.foldl (fun p i =>
            match IndexCoverGather.impl.tryOutput nid (IndexCoverGather.impl.instOf nid p.2 i) with
            | some out => ((J.troX f).icgHandleOutput nid i out p.1,
                p.2.setInst i (IndexCoverGather.impl.markOutput nid
                  (IndexCoverGather.impl.instOf nid p.2 i)))
            | none => p) p).1.2 r =
            ((DasRound.impl f).instOf nid p.1.2 r).recvIcg out) := by
  intro l
  induction l with
  | nil => exact fun _ p _ => ⟨rfl, .inl rfl⟩
  | cons i l ih =>
    intro hnd p hp
    obtain ⟨hi, hnd'⟩ := List.nodup_cons.1 hnd
    rw [List.foldl_cons]
    cases ht : IndexCoverGather.impl.tryOutput nid (IndexCoverGather.impl.instOf nid p.2 i) with
    | none =>
      simp only
      obtain ⟨h1, h2⟩ := ih hnd' p fun k hk => hp k (List.mem_cons_of_mem _ hk)
      refine ⟨h1, ?_⟩
      rcases h2 with h2 | ⟨hrl, h2⟩
      · exact .inl h2
      · exact .inr ⟨List.mem_cons_of_mem _ hrl, h2⟩
    | some out =>
      simp only
      have hp' : ∀ k ∈ l, IndexCoverGather.impl.instOf nid (p.2.setInst i
          (IndexCoverGather.impl.markOutput nid (IndexCoverGather.impl.instOf nid p.2 i))) k =
          IndexCoverGather.impl.instOf nid w2 k := fun k hk => by
        rw [IcgImpl.instOf_setInst', ite_eq_right (show k ≠ i from fun h => hi (h ▸ hk))]
        exact hp k (List.mem_cons_of_mem _ hk)
      obtain ⟨h1, h2⟩ := ih hnd' ((J.troX f).icgHandleOutput nid i out p.1, p.2.setInst i
        (IndexCoverGather.impl.markOutput nid (IndexCoverGather.impl.instOf nid p.2 i))) hp'
      refine ⟨h1, ?_⟩
      have hstep : (DasRound.impl f).instOf nid ((J.troX f).icgHandleOutput nid i out p.1).2 r =
          if r = i then ((DasRound.impl f).instOf nid p.1.2 r).recvIcg out
          else (DasRound.impl f).instOf nid p.1.2 r := by
        change (DasRound.impl f).instOf nid (p.1.2.setInst i
          ((DasRound.impl f).icgHandleOutput nid out ((DasRound.impl f).instOf nid p.1.2 i))) r = _
        rw [TroImpl.instOf_setInst]
        by_cases hr : r = i
        · subst hr
          simp only [↓reduceIte]
          rfl
        · simp only [hr, ↓reduceIte]
      rcases h2 with h2 | ⟨hrl, out', hout', h2⟩
      · rw [h2, hstep]
        by_cases hr : r = i
        · subst hr
          simp only [↓reduceIte]
          exact .inr ⟨List.mem_cons_self, out, by rw [← hp r List.mem_cons_self]; exact ht, rfl⟩
        · simp only [hr, ↓reduceIte]
          exact .inl trivial
      · have hr : r ≠ i := fun h => hi (h ▸ hrl)
        rw [h2, hstep]
        simp only [hr, ↓reduceIte]
        exact .inr ⟨List.mem_cons_of_mem _ hrl, out', hout', rfl⟩

omit [ConsensusNodeAssump] in
theorem icgCollect_tro' (nid : ℕ) (r : TroId) (s : (J.troX f).IcgNodeState IndexCoverGather.impl)
    (hnd : s.2.activated.Nodup) :
    ((J.troX f).collectOutputs IndexCoverGather.impl nid s).1.2.activated = s.1.2.activated ∧
      ((DasRound.impl f).instOf nid ((J.troX f).collectOutputs IndexCoverGather.impl nid s).1.2 r =
          (DasRound.impl f).instOf nid s.1.2 r ∨
        r ∈ s.2.activated ∧ ∃ out,
          IndexCoverGather.impl.tryOutput nid (IndexCoverGather.impl.instOf nid s.2 r) = some out ∧
          (DasRound.impl f).instOf nid ((J.troX f).collectOutputs IndexCoverGather.impl nid s).1.2
              r =
            ((DasRound.impl f).instOf nid s.1.2 r).recvIcg out) :=
  icgCollect_tro f nid r s.2 s.2.activated hnd s (fun _ _ => rfl)

omit [ConsensusNodeAssump] in
theorem localStepAll_tro (nid : ℕ) (w : Instances (DasRound.impl f).NodeState) :
    ((DasRound.impl f).localStepAll nid w).activated = w.activated ∧
      ∀ r, (DasRound.impl f).instOf nid ((DasRound.impl f).localStepAll nid w) r =
        (DasRound.impl f).instOf nid w r := by
  have h := Instances.foldl_view ((DasRound.impl f).nodeInit nid) id
    (fun w r => w.setInst r ((DasRound.impl f).localStep nid ((DasRound.impl f).instOf nid w r)))
    (fun a x k => Instances.inst_setInst_self a _ x k) (fun _ _ => rfl) w.activated w
  exact ⟨(h 0).2, fun r => (h r).1⟩

omit [ConsensusNodeAssump] in
/-- The effects of a local step on the TRO instances of the node. -/
theorem local_effects {st : (J.troX f).icgM.State} {nid : ℕ} {e : (J.troX f).icgM.NodeState × ℚ}
    (he : e ∈ (J.troX f).icgM.localStep nid ((J.troX f).icgM.node st nid))
    (hndT : (xnode f st nid).2.activated.Nodup)
    (hndI : ((J.troX f).icgM.node st nid).1.2.activated.Nodup) (r : TroId)
    (hicg : (tnode f st nid r).icgOutput ≠ none →
      (MvaImplWithRbcIcg.inode st nid r).output = true) :
    (xnode f ((J.troX f).icgM.doLocalStep nid e.1 st) nid).2.activated =
        (xnode f st nid).2.activated ∧
      TGrows (tnode f st nid r) (tnode f ((J.troX f).icgM.doLocalStep nid e.1 st) nid r) ∧
      (r ∈ (xnode f st nid).2.activated →
        (DasRound.impl f).tryDeliver nid (tnode f st nid r) ≠ none →
        (tnode f ((J.troX f).icgM.doLocalStep nid e.1 st) nid r).returned = true) := by
  have key : ∃ z, xnode f ((J.troX f).icgM.doLocalStep nid e.1 st) nid =
      ((J.troX f).collectOutputs IndexCoverGather.impl nid
        (J.collectTroOutputs (DasRound.impl f) nid
          (z, (DasRound.impl f).localStepAll nid (xnode f st nid).2),
          IndexCoverGather.impl.localStepAll nid ((J.troX f).icgM.node st nid).1.2)).1 := by
    obtain ⟨e1, he1, rfl⟩ := List.mem_map.1 he
    obtain ⟨e2, he2, rfl⟩ := List.mem_map.1 he1
    obtain ⟨e3, -, rfl⟩ := List.mem_map.1 he2
    exact ⟨e3.1, by simp only [xnode, MvaImpl.node_doLocalStep, ite_true]⟩
  obtain ⟨z, hz⟩ := key
  simp only [tnode, hz]
  set w0 := ((J.troX f).icgM.node st nid).1.2 with hw0
  set y := J.collectTroOutputs (DasRound.impl f) nid
    (z, (DasRound.impl f).localStepAll nid (xnode f st nid).2) with hy
  obtain ⟨lA, lV⟩ := localStepAll_tro f nid (xnode f st nid).2
  have hla := IcgImpl.localStepAll_activated IndexCoverGather.impl nid w0
  obtain ⟨c1, c2⟩ := icgCollect_tro' f nid r (y, IndexCoverGather.impl.localStepAll nid w0)
    (by rw [hla]; exact hndI)
  have hyA : y.2.activated = (xnode f st nid).2.activated := by
    rw [hy, collectTro_activated, lA]
  have hyI : (DasRound.impl f).instOf nid y.2 r =
      if r ∈ (xnode f st nid).2.activated then
        (match (DasRound.impl f).tryDeliver nid (tnode f st nid r) with
          | some _ => (DasRound.impl f).markDelivered nid (tnode f st nid r)
          | none => tnode f st nid r)
      else tnode f st nid r := by
    rw [hy, collectTro_inst f nid _ _ (by rw [lA]; exact hndT), lA]
    simp only [lV]
    rfl
  have hg1 : TGrows (tnode f st nid r) ((DasRound.impl f).instOf nid y.2 r) := by
    rw [hyI]
    split_ifs
    · split
      · exact tgrows_markReturned _
      · exact TGrows.refl _
    · exact TGrows.refl _
  have hicg1 : ((DasRound.impl f).instOf nid y.2 r).icgOutput = (tnode f st nid r).icgOutput := by
    rw [hyI]
    split_ifs
    · split
      · rfl
      · rfl
    · rfl
  refine ⟨by rw [c1]; exact hyA, ?_, fun hr hd => ?_⟩
  · rcases c2 with c2 | ⟨-, out, hout, c2⟩
    · rw [c2]
      exact hg1
    · rw [c2]
      refine hg1.trans (tgrows_recvIcg out ?_)
      rw [hicg1]
      by_contra hne
      have ho := hicg hne
      rw [IcgImpl.localStepAll_inst _ _ _ hndI] at hout
      by_cases hri : r ∈ w0.activated
      · simp only [hri, ↓reduceIte] at hout
        have hfalse := (IndexCoverGather.Node.tryOutput_eq_some (nid := nid)
          (b := IndexCoverGather.Node.localStep nid (MvaImplWithRbcIcg.inode st nid r)) hout).1
        rw [(IndexCoverGather.Node.localStep_same nid _).2.2.2.2.2.2.2.2, ho] at hfalse
        cases hfalse
      · simp only [hri, ↓reduceIte] at hout
        have hfalse := (IndexCoverGather.Node.tryOutput_eq_some (nid := nid)
          (b := MvaImplWithRbcIcg.inode st nid r) hout).1
        rw [ho] at hfalse
        cases hfalse
  · obtain ⟨o, hdo⟩ := Option.ne_none_iff_exists'.1 hd
    have hret : ((DasRound.impl f).instOf nid y.2 r).returned = true := by
      rw [hyI, ite_eq_left hr, hdo]
      rfl
    rcases c2 with c2 | ⟨-, out, -, c2⟩
    · rw [c2]
      exact hret
    · rw [c2]
      exact hret

omit [ConsensusNodeAssump] in
/-- Routing an output of a functionality to the TRO instances. -/
theorem routeId_tro (nid : ℕ) (x : ℕ × ByteString) (fJ : ℕ × ByteString → J.NodeState → J.NodeState)
    (fT : ℕ × ByteString → (DasRound.impl f).NodeState → (DasRound.impl f).NodeState)
    (s : J.TroNodeState (DasRound.impl f)) (r : TroId) :
    (J.routeId (DasRound.impl f) nid x fJ fT s).2.activated = s.2.activated ∧
      ((DasRound.impl f).instOf nid (J.routeId (DasRound.impl f) nid x fJ fT s).2 r =
          (DasRound.impl f).instOf nid s.2 r ∨
        ∃ tag, instPayload x.2 = some (r, tag) ∧
          (DasRound.impl f).instOf nid (J.routeId (DasRound.impl f) nid x fJ fT s).2 r =
            fT (x.1, tag) ((DasRound.impl f).instOf nid s.2 r)) := by
  unfold routeId
  rcases hi : instPayload x.2 with _ | ⟨r', tag⟩
  · rcases protoPayload x.2 with _ | q
    · exact ⟨rfl, .inl rfl⟩
    · exact ⟨rfl, .inl rfl⟩
  · refine ⟨rfl, ?_⟩
    dsimp only
    rw [TroImpl.instOf_setInst]
    by_cases hr : r = r'
    · subst hr
      simp only [↓reduceIte]
      exact .inr ⟨tag, rfl, rfl⟩
    · simp only [hr, ↓reduceIte]
      exact .inl trivial

omit [ConsensusNodeAssump] in
/-- Deliveries of messages do not change the TRO instances. -/
theorem xnode_doDeliver (nid : ℕ) (msg : Message) (st : (J.troX f).icgM.State) (n : ℕ) :
    (xnode f ((J.troX f).icgM.doDeliver nid msg st) n).2 = (xnode f st n).2 := by
  simp only [xnode, MvaImpl.node_doDeliver]
  split_ifs with hn
  · subst hn
    simp only [MvaImplWithRBC.brachaHandleMsg]
    rcases rbcPayload msg.2 with _ | bm
    · rcases protoPayload msg.2 with _ | q
      · rfl
      · simp only [MvaImplWithRbcIcg.icgHandleMsg]
        rcases instPayload q with _ | ⟨j, q'⟩
        · rcases protoPayload q <;> rfl
        · rfl
    · rfl
  · rfl

omit [ConsensusNodeAssump] in
/-- Activating the deals of an activated round. -/
theorem asksActivate_effect (nid : ℕ) (st : (J.troX f).icgM.State) {r : TroId}
    (hr : r ∈ (xnode f st nid).2.activated) {k : ℕ} (hk : k ∈ participants) :
    (nid, (k, instFrame r [])) ∈ ((J.troX f).icgM.doAsksActivate nid st).asks.activations := by
  have h : ((J.troX f).icgM.doAsksActivate nid st).asks =
      st.asks.activateAll nid ((J.troX f).asksActivate nid (xnode f st nid)).2 := rfl
  rw [h, AsksState.mem_activateAll]
  refine .inl ⟨rfl, ?_⟩
  change _ ∈ (J.asksActivate nid (xnode f st nid).1).2.map protoId ++
    ((DasRound.impl f).callAll (DasRound.impl f).asksActivate troInstId nid (xnode f st nid).2).2
  exact List.mem_append_right _ (TroImpl.callAll_mem (DasRound.impl f) _ troInstId nid _ hr
    (a := dealId k) (List.mem_map.2 ⟨k, hk, rfl⟩))

omit [ConsensusNodeAssump] in
/-- Dealing the secret of an activated round, once the activations are requested and while the
deal is neither requested nor learned. -/
theorem asksDeal_effect (nid : ℕ) (st : (J.troX f).icgM.State) {r : TroId}
    (hr : r ∈ (xnode f st nid).2.activated) (hact : (tnode f st nid r).actReq = true)
    (hdr : (tnode f st nid r).dealReq = false) (hnd : nid ∉ (tnode f st nid r).dealSet)
    (ha : (nid, (nid, instFrame r [])) ∈ st.asks.activations) :
    (nid, instFrame r []) ∈ ((J.troX f).icgM.doAsksDeal nid st).asks.deals := by
  have h : ((J.troX f).icgM.doAsksDeal nid st).asks =
      st.asks.dealAll nid ((J.troX f).asksDeal nid (xnode f st nid)).2 := rfl
  rw [h]
  refine AsksState.mem_dealAll nid _ _ ?_ ha
  change _ ∈ (J.asksDeal nid (xnode f st nid).1).2.map protoFrame ++
    ((DasRound.impl f).callAll (DasRound.impl f).asksDeal instFrame nid (xnode f st nid).2).2
  refine List.mem_append_right _ (TroImpl.callAll_mem (DasRound.impl f) _ instFrame nid _ hr
    (a := []) ?_)
  have hin : Das.inNats nid (tnode f st nid r).dealSet = false := by
    cases h' : Das.inNats nid (tnode f st nid r).dealSet
    · rfl
    · exact absurd ((Das.inNats_iff _ _).1 h') hnd
  show [] ∈ (if ((tnode f st nid r).actReq && !(tnode f st nid r).dealReq &&
      !Das.inNats nid (tnode f st nid r).dealSet) = true then
      (({ tnode f st nid r with dealReq := true } : Node), ([[]] : List ByteString))
    else (tnode f st nid r, ([] : List ByteString))).2
  rw [if_pos (by rw [hact, hdr, hin]; rfl)]
  exact List.mem_singleton_self _

omit [ConsensusNodeAssump] in
/-- Requesting the reconstruction of the deals received in an activated round, once ICG has
output. -/
theorem asksReconstruct_effect (nid : ℕ) (st : (J.troX f).icgM.State) {r : TroId}
    (hr : r ∈ (xnode f st nid).2.activated) (hi : (tnode f st nid r).icgOutput ≠ none) {k : ℕ}
    (hk : k ∈ (tnode f st nid r).dealSet)
    (hne : ∀ j ∈ participants, (tnode f st nid r).evalSet.lookup (k, j) = none)
    (ha : (nid, (k, instFrame r [])) ∈ st.asks.activations)
    (hd : (nid, (k, instFrame r [])) ∈ st.asks.delivDeals) :
    (nid, (k, instFrame r [])) ∈ ((J.troX f).icgM.doAsksReconstruct nid st).asks.recons := by
  have h : ((J.troX f).icgM.doAsksReconstruct nid st).asks =
      st.asks.reconstructAll nid ((J.troX f).asksReconstruct nid (xnode f st nid)).2 := rfl
  rw [h]
  refine AsksState.mem_reconstructAll nid _ _ ?_ ha hd
  change _ ∈ (J.asksReconstruct nid (xnode f st nid).1).2.map protoId ++
    ((DasRound.impl f).callAll (DasRound.impl f).asksReconstruct troInstId nid
      (xnode f st nid).2).2
  rw [List.mem_append, (TroImpl.callAll_id _ _ _ nid (fun _ => rfl) _).2.2]
  refine .inr (List.mem_flatMap.2 ⟨r, hr, List.mem_map.2 ⟨dealId k, ?_, rfl⟩⟩)
  change dealId k ∈ (if (tnode f st nid r).icgOutput.isSome then
    ((tnode f st nid r).dealSet.filter fun k' => !(participants.any fun j =>
      ((tnode f st nid r).evalSet.lookup (k', j)).isSome)).map dealId else [])
  rw [ite_eq_left (Option.isSome_iff_ne_none.2 hi)]
  have hany : (participants.any fun j => ((tnode f st nid r).evalSet.lookup (k, j)).isSome) =
      false := by
    rw [List.any_eq_false]
    intro j hj
    simp [hne j hj]
  exact List.mem_map.2 ⟨k, List.mem_filter.2 ⟨hk, by rw [hany]; rfl⟩, rfl⟩

omit [ConsensusNodeAssump] in
/-- Requesting the hashes of the deals of the RBC outputs of the ICG output. -/
theorem asksCallEval_effect (nid : ℕ) (st : (J.troX f).icgM.State) {r : TroId}
    (hr : r ∈ (xnode f st nid).2.activated) {out : List ℕ}
    (hout : (tnode f st nid r).icgOutput = some out) {j : ℕ} (hj : j ∈ out)
    {v : ConsensusVal} {deals : List ℕ}
    (hp : (tnode f st nid r).rbcOutputs.lookup j = some (v, deals)) {d : ℕ} (hd : d ∈ deals)
    (hne : (tnode f st nid r).evalSet.lookup (d, j) = none)
    (hrec : (nid, (d, instFrame r [])) ∈ st.asks.recons) :
    (nid, ((d, instFrame r []), Serialize.encodeNat j)) ∈
      ((J.troX f).icgM.doAsksCallEval nid st).asks.evalCalls := by
  have h : ((J.troX f).icgM.doAsksCallEval nid st).asks =
      st.asks.callEvalAll nid ((J.troX f).asksCallEval nid (xnode f st nid)).2 := rfl
  rw [h]
  refine AsksState.mem_callEvalAll nid _ _ ?_ hrec
  change _ ∈ (J.asksCallEval nid (xnode f st nid).1).2.map (fun e => (protoId e.1, e.2)) ++
    ((DasRound.impl f).callAll (DasRound.impl f).asksCallEval
      (fun r e => (troInstId r e.1, e.2)) nid (xnode f st nid).2).2
  rw [List.mem_append, (TroImpl.callAll_id _ _ _ nid (fun _ => rfl) _).2.2]
  refine .inr (List.mem_flatMap.2 ⟨r, hr, List.mem_map.2 ⟨(dealId d, Serialize.encodeNat j), ?_,
    rfl⟩⟩)
  change _ ∈ (match (tnode f st nid r).icgOutput with
    | none => []
    | some out => out.flatMap fun proposer =>
        match (tnode f st nid r).rbcOutputs.lookup proposer with
        | none => []
        | some (_, deals) => (deals.filter fun dealer =>
            ((tnode f st nid r).evalSet.lookup (dealer, proposer)).isNone).map fun dealer =>
              (dealId dealer, Serialize.encodeNat proposer))
  rw [hout]
  refine List.mem_flatMap.2 ⟨j, hj, ?_⟩
  rw [hp]
  exact List.mem_map.2 ⟨d, List.mem_filter.2 ⟨hd, by simp [hne]⟩, rfl⟩

end TroSendEffects

end MvaImplWithRbcTro


section IcgOutputVoted

variable [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump]

/-- An honest node has voted for every index of its ICG output. -/
theorem icg_output_voted {st : IcgInst} (hval : icgInstSem.ValidState st) :
    ∀ n out, st.outputs.lookup n = some out → ∀ j ∈ out, (n, j) ∈ st.validVotes := by
  induction hval with
  | init => simp [icgInstSem, IcgInst.init]
  | step _ hstep ih =>
    cases hstep with
    | addValidVote =>
      intro n out ho j hj
      exact List.mem_cons_of_mem _ (ih n out ho j hj)
    | output _ _ _ _ _ _ _ h8 =>
      intro n out ho j hj
      rw [IcgInst.outputs_setOutput] at ho
      split_ifs at ho with hn
      · cases ho
        subst hn
        exact h8 j hj
      · exact ih n out ho j hj
    | _ => exact ih

end IcgOutputVoted

namespace MvaImplWithRbcTro

open DasRound

section TroGrows

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusNodeAssump]
  [ConsensusCommittee] [ConsensusAssump] [AsksConfig] [TroConfig] (f : ℕ) [StandardConfig f]
  {J : MvaImplWithRbcTro} (RT : TroRefinement (DasRound.impl f))

/-- Facts on the reachable states of the fair network trace, obtained from their partners. -/
structure ChainOK (st : (J.troX f).icgM.State) : Prop where
  canon : ∀ n, nodeIsByz n = false → ∀ i ∈ (MvaImplWithRBC.bnode
    (J := (J.troX f).withIcg IndexCoverGather.impl) st n).activated, ∃ ow xw, i = ownId ow xw
  rbcOut : ∀ n, nodeIsByz n = false → ∀ r j, (tnode f st n r).rbcOutputs.lookup j ≠ none →
    (j, instFrame r []) ∈ (MvaImplWithRBC.bnode
      (J := (J.troX f).withIcg IndexCoverGather.impl) st n).outputs
  icgOut : ∀ n r, (tnode f st n r).icgOutput ≠ none →
    (MvaImplWithRbcIcg.inode st n r).output = true
  nodup : ∀ n, (xnode f st n).2.activated.Nodup

theorem chainOK_of_chain {st : (J.troX f).icgM.State} {sX : (J.troX f).State} {sJ : J.State}
    {σ : TroId → (DasRound.impl f).State} (hc : Chain f RT st sX sJ σ) : ChainOK f st := by
  have hc0 := hc
  obtain ⟨⟨sW, hS, σI, hI⟩, -, -, hT⟩ := hc
  refine ⟨fun n hn i hi => ?_, fun n hn r j hj => ?_, fun n r hne => ?_, fun n => ?_⟩
  · have h1 := (hS.bracha.act n i hn).2 hi
    rw [hI.rbc] at h1
    exact hT.canonR n i h1
  · obtain ⟨h1, -⟩ := (hc0.rbcDeliv n j r).1 hj
    rw [← hI.rbc] at h1
    exact (hS.deliv n _ hn).1 h1
  · rw [hc0.icgOutput n r] at hne
    exact (MvaImplWithRbcIcg.RelX.output ⟨sW, hS, σI, hI⟩ n r).2 hne
  · rw [hc0.xnode_eq n]
    exact hT.nodup n

include RT in
theorem chainOK_of_valid {st : (J.troX f).icgM.State}
    (hv : (J.troX f).icgM.sem.ValidState st) : ChainOK f st := by
  obtain ⟨sX, sJ, σ, hc⟩ := exists_chain f RT hv
  exact chainOK_of_chain f RT hc

omit [ConsensusNodeAssump] [ConsensusAssump] [TroConfig] in
private theorem tgrows_of_eq {st st' : (J.troX f).icgM.State} {n : ℕ}
    (h : (xnode f st' n).2 = (xnode f st n).2) (r : TroId) :
    TGrows (tnode f st n r) (tnode f st' n r) ∧
      (xnode f st n).2.activated ⊆ (xnode f st' n).2.activated := by
  simp only [tnode, h]
  exact ⟨TGrows.refl _, List.Subset.refl _⟩

omit [ConsensusNodeAssump] [ConsensusAssump] [TroConfig] in
private theorem tgrows_of_sameT {st st' : (J.troX f).icgM.State} {n : ℕ}
    (h : SameT f (xnode f st n) (xnode f st' n)) (r : TroId) :
    TGrows (tnode f st n r) (tnode f st' n r) ∧
      (xnode f st n).2.activated ⊆ (xnode f st' n).2.activated :=
  ⟨TGrows.of_eq (h.2 n r), h.1 ▸ List.Subset.refl _⟩

omit [ConsensusNodeAssump] [ConsensusAssump] [TroConfig] in
private theorem tgrows_of_growT {st st' : (J.troX f).icgM.State} {n : ℕ}
    (h : GrowT f (xnode f st n) (xnode f st' n)) (r : TroId) :
    TGrows (tnode f st n r) (tnode f st' n r) ∧
      (xnode f st n).2.activated ⊆ (xnode f st' n).2.activated :=
  ⟨h.2 n r, h.1⟩

include RT in
/-- Along a step, the states of the TRO instances only grow. -/
theorem step_tgrows {st st' : (J.troX f).icgM.State} (hv : (J.troX f).icgM.sem.ValidState st)
    (hstep : (J.troX f).icgM.sem.step st st') (n : ℕ) (r : TroId) :
    TGrows (tnode f st n r) (tnode f st' n r) ∧
      (xnode f st n).2.activated ⊆ (xnode f st' n).2.activated := by
  have hc := chainOK_of_valid f RT hv
  have hi := MvaImplWithRbcIcg.iInv_of_valid hv
  cases hstep with
  | @addValidVote nid v _ =>
    refine tgrows_of_eq f ?_ r
    simp only [xnode, MvaImpl.node_doAddValidVote]
    split_ifs with hn
    · subst hn
      rfl
    · rfl
  | @propose nid v _ =>
    refine tgrows_of_eq f ?_ r
    simp only [xnode, MvaImpl.node_doPropose]
    split_ifs with hn
    · subst hn
      rfl
    · rfl
  | @«return» nid _ _ =>
    refine tgrows_of_eq f ?_ r
    simp only [xnode, MvaImpl.node_doReturn]
    split_ifs with hn
    · subst hn
      rfl
    · rfl
  | ofLocal h he =>
    cases h with
    | @deliver nid msg =>
      rw [List.mem_singleton.1 he]
      exact tgrows_of_eq f (xnode_doDeliver f nid msg st n) r
    | @localStep nid _ h1 h2 =>
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
      by_cases hn : n = nid
      · subst hn
        obtain ⟨a, g, -⟩ := local_effects f he0 (hc.nodup n) (hi.nodup n) r (hc.icgOut n r)
        exact ⟨g, a ▸ List.Subset.refl _⟩
      · refine tgrows_of_eq f ?_ r
        simp only [xnode, MvaImpl.node_doLocalStep, hn, ↓reduceIte]
    | @send nid _ h1 h2 =>
      rw [List.mem_singleton.1 he]
      by_cases hn : n = nid
      · subst hn
        obtain ⟨g, a, -⟩ := send_effects f h1 (hc.canon n h2) (hc.rbcOut n h2) (hi.nodup n) r
        exact ⟨g, a⟩
      · refine tgrows_of_eq f ?_ r
        simp only [xnode, MvaImpl.node_doSend, hn, ↓reduceIte]
    | @asksActivate nid =>
      rw [List.mem_singleton.1 he]
      by_cases hn : n = nid
      · subst hn
        refine tgrows_of_growT f ?_ r
        simp only [xnode, MvaImpl.node_doAsksActivate, ↓reduceIte]
        exact growT_liftTroCall f J.asksActivate protoId (DasRound.impl f).asksActivate troInstId
            n (tgrows_asksActivate f n) _
      · refine tgrows_of_eq f ?_ r
        simp only [xnode, MvaImpl.node_doAsksActivate, hn, ↓reduceIte]
    | @asksDeal nid =>
      rw [List.mem_singleton.1 he]
      by_cases hn : n = nid
      · subst hn
        refine tgrows_of_growT f ?_ r
        simp only [xnode, MvaImpl.node_doAsksDeal, ↓reduceIte]
        exact growT_liftTroCall f J.asksDeal protoFrame (DasRound.impl f).asksDeal instFrame n
            (tgrows_asksDeal f n) _
      · refine tgrows_of_eq f ?_ r
        simp only [xnode, MvaImpl.node_doAsksDeal, hn, ↓reduceIte]
    | @asksReconstruct nid =>
      rw [List.mem_singleton.1 he]
      by_cases hn : n = nid
      · subst hn
        refine tgrows_of_sameT f ?_ r
        simp only [xnode, MvaImpl.node_doAsksReconstruct, ↓reduceIte]
        exact sameT_liftTroCall f J.asksReconstruct protoId (DasRound.impl f).asksReconstruct
            troInstId n (fun _ => rfl) _
      · refine tgrows_of_eq f ?_ r
        simp only [xnode, MvaImpl.node_doAsksReconstruct, hn, ↓reduceIte]
    | @asksCallEval nid =>
      rw [List.mem_singleton.1 he]
      by_cases hn : n = nid
      · subst hn
        refine tgrows_of_sameT f ?_ r
        simp only [xnode, MvaImpl.node_doAsksCallEval, ↓reduceIte]
        exact sameT_liftTroCall f J.asksCallEval (fun e => (protoId e.1, e.2)) (DasRound.impl
            f).asksCallEval (fun r e => (troInstId r e.1, e.2)) n (fun _ => rfl) _
      · refine tgrows_of_eq f ?_ r
        simp only [xnode, MvaImpl.node_doAsksCallEval, hn, ↓reduceIte]
    | @crhCallEval nid =>
      rw [List.mem_singleton.1 he]
      refine tgrows_of_eq f ?_ r
      simp only [xnode, MvaImpl.node_doCrhCallEval]
      split_ifs with hn
      · subst hn
        try rfl
      · rfl
    | @asksDelivDeal nid d =>
      rw [List.mem_singleton.1 he]
      by_cases hn : n = nid
      · subst hn
        have hx : xnode f ((J.troX f).icgM.doAsksDelivDeal n d st) n =
            J.routeId (DasRound.impl f) n d (J.asksHandleDelivDeal n)
              ((DasRound.impl f).asksHandleDelivDeal n) (xnode f st n) := by
          simp only [xnode, MvaImpl.node_doAsksDelivDeal, ↓reduceIte]
        obtain ⟨a, h | ⟨tag, -, h⟩⟩ := routeId_tro f n d (J.asksHandleDelivDeal n)
          ((DasRound.impl f).asksHandleDelivDeal n) (xnode f st n) r
        · refine ⟨?_, by rw [hx, a]⟩
          simp only [tnode, hx, h]
          exact TGrows.refl _
        · refine ⟨?_, by rw [hx, a]⟩
          simp only [tnode, hx, h]
          change TGrows _ (if tag = [] then _ else _)
          by_cases ht : tag = []
          · simp only [ht, ↓reduceIte]
            exact tgrows_recvDeal _ _
          · simp only [ht, ↓reduceIte]
            exact TGrows.refl _
      · refine tgrows_of_eq f ?_ r
        simp only [xnode, MvaImpl.node_doAsksDelivDeal, hn, ↓reduceIte]
    | @asksDelivEval nid e v =>
      rw [List.mem_singleton.1 he]
      by_cases hn : n = nid
      · subst hn
        have hx : xnode f ((J.troX f).icgM.doAsksDelivEval n e v st) n =
            J.routeId (DasRound.impl f) n e.1 (fun d => J.asksHandleDelivEval n (d, e.2) v)
              (fun d => (DasRound.impl f).asksHandleDelivEval n (d, e.2) v) (xnode f st n) := by
          simp only [xnode, MvaImpl.node_doAsksDelivEval, ↓reduceIte]
        obtain ⟨a, h | ⟨tag, -, h⟩⟩ := routeId_tro f n e.1
          (fun d => J.asksHandleDelivEval n (d, e.2) v)
          (fun d => (DasRound.impl f).asksHandleDelivEval n (d, e.2) v) (xnode f st n) r
        · refine ⟨?_, by rw [hx, a]⟩
          simp only [tnode, hx, h]
          exact TGrows.refl _
        · refine ⟨?_, by rw [hx, a]⟩
          simp only [tnode, hx, h]
          exact tgrows_recvEval _ _ _
      · refine tgrows_of_eq f ?_ r
        simp only [xnode, MvaImpl.node_doAsksDelivEval, hn, ↓reduceIte]
    | @crhDelivEval nid str hh =>
      rw [List.mem_singleton.1 he]
      refine tgrows_of_eq f ?_ r
      simp only [xnode, MvaImpl.node_doCrhDelivEval]
      split_ifs with hn
      · subst hn
        try rfl
      · rfl
    | byzSend =>
      rw [List.mem_singleton.1 he]
      exact tgrows_of_eq f rfl r
    | asksAdversary =>
      obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
      exact tgrows_of_eq f rfl r
    | crhByzCall =>
      rw [List.mem_singleton.1 he]
      exact tgrows_of_eq f rfl r
    | crhFix =>
      rw [List.mem_singleton.1 he]
      exact tgrows_of_eq f rfl r
    | pollReturn =>
      rw [List.mem_singleton.1 he]
      exact tgrows_of_eq f rfl r

include RT in
/-- Along an execution, the states of the TRO instances only grow. -/
theorem reach_tgrows {st st' : (J.troX f).icgM.State} (hv : (J.troX f).icgM.sem.ValidState st)
    (hr : (J.troX f).icgM.sem.Reachable st st') (n : ℕ) (r : TroId) :
    TGrows (tnode f st n r) (tnode f st' n r) ∧
      (xnode f st n).2.activated ⊆ (xnode f st' n).2.activated := by
  induction hr with
  | refl => exact ⟨TGrows.refl _, List.Subset.refl _⟩
  | @tail mid st' hmid hstep ih =>
    obtain ⟨g, a⟩ := step_tgrows f RT (valid_reach_valid hv hmid) hstep n r
    exact ⟨ih.1.trans g, List.Subset.trans ih.2 a⟩

/-! #### Facts on the reachable states, from their partners -/

section TroFacts

variable {st : (J.troX f).icgM.State} (hv : (J.troX f).icgM.sem.ValidState st)
include RT hv

theorem tf_dealSet (n k : ℕ) (r : TroId) :
    k ∈ (tnode f st n r).dealSet ↔ (n, (k, instFrame r [])) ∈ st.asks.delivDeals := by
  obtain ⟨sX, sJ, σ, hc⟩ := exists_chain f RT hv
  exact hc.dealSet n k r

theorem tf_evalSet (n d j : ℕ) (r : TroId) :
    (tnode f st n r).evalSet.lookup (d, j) ≠ none ↔
      (n, ((d, instFrame r []), Serialize.encodeNat j)) ∈ st.asks.evalDelivs := by
  obtain ⟨sX, sJ, σ, hc⟩ := exists_chain f RT hv
  exact hc.evalSet n d j r

theorem tf_icgOut (n : ℕ) (r : TroId) :
    (tnode f st n r).icgOutput ≠ none ↔ (MvaImplWithRbcIcg.inode st n r).output = true := by
  obtain ⟨sX, sJ, σ, hc⟩ := exists_chain f RT hv
  rw [hc.icgOutput n r]
  exact (MvaImplWithRbcIcg.RelX.output hc.1 n r).symm

theorem tf_icgOutVotes {n : ℕ} {r : TroId} {out : List ℕ}
    (h : (tnode f st n r).icgOutput = some out) :
    ∀ j ∈ out, j ∈ (MvaImplWithRbcIcg.inode st n r).validVotes := by
  obtain ⟨sX, sJ, σ, hc⟩ := exists_chain f RT hv
  rw [hc.icgOutput n r] at h
  intro j hj
  rw [MvaImplWithRbcIcg.RelX.votes hc.1]
  exact icg_output_voted (icg_state_valid_inst
    (MvaImplWithRbcIcg.icg_valid_of_valid (J.troX f) hc.2.1) r) n out h j hj

theorem tf_icgVote {n j : ℕ} {r : TroId} (hn : nodeIsByz n = false)
    (hj : j ∈ (MvaImplWithRbcIcg.inode st n r).validVotes) :
    ∃ v deals, (tnode f st n r).rbcOutputs.lookup j = some (v, deals) ∧
      v ∈ (tnode f st n r).validVotes ∧ deals.Nodup ∧ IsWeakQuorum deals ∧
      deals ⊆ (tnode f st n r).dealSet := by
  obtain ⟨sX, sJ, σ, hc⟩ := exists_chain f RT hv
  exact hc.icgVote hn ((MvaImplWithRbcIcg.RelX.votes hc.1 n r j).1 hj)

omit hv in
/-- The reliable broadcast state of the partner of Bracha's algorithm. -/
theorem tf_rbc {sX : (J.troX f).State} {sJ : J.State} {σ : TroId → (DasRound.impl f).State}
    (hc : Chain f RT st sX sJ σ) :
    (∀ n, nodeIsByz n = false → ∀ i, (n, i) ∈ sX.1.2.delivs ↔
      i ∈ (MvaImplWithRBC.bnode (J := (J.troX f).withIcg IndexCoverGather.impl) st n).outputs) ∧
    (∀ i, nodeIsByz i.1 = false → sX.1.2.valueOf i =
      (MvaImplWithRBC.bnode (J := (J.troX f).withIcg IndexCoverGather.impl) st i.1).inputs.lookup
        i) := by
  obtain ⟨sW, hS, hrbc⟩ := hc.rbc
  rw [← hrbc]
  exact ⟨fun n hn i => hS.deliv n i hn, fun i hi => hS.bracha.valHonest i hi⟩

theorem tf_input {n : ℕ} {r : TroId} (hn : nodeIsByz n = false) {w : ByteString}
    (h : (MvaImplWithRBC.bnode (J := (J.troX f).withIcg IndexCoverGather.impl) st n).inputs.lookup
      (n, instFrame r []) = some w) :
    ∃ p, w = encodeRbcValue p ∧ (tnode f st n r).proposal = some p.1 ∧
      p.2 ⊆ (tnode f st n r).dealSet ∧ p.2.Nodup ∧ IsWeakQuorum p.2 := by
  obtain ⟨sX, sJ, σ, hc⟩ := exists_chain f RT hv
  have hval : sX.1.2.valueOf (n, instFrame r []) = some w := by
    rw [(tf_rbc f RT hc).2 (n, instFrame r []) hn]
    exact h
  obtain ⟨p, rfl⟩ := honest_rbc_input_encoded f (hc.2.2.2.valid r) n w
    ((node_is_byz_false n).1 hn) (by rw [(hc.2.2.2.irbc r).value]; exact hval)
  exact ⟨p, rfl, hc.rbcInput hn hval⟩

theorem tf_rbcHonest {n j : ℕ} {r : TroId} (hn : nodeIsByz n = false) (hj : nodeIsByz j = false)
    (ho : (j, instFrame r []) ∈
      (MvaImplWithRBC.bnode (J := (J.troX f).withIcg IndexCoverGather.impl) st n).outputs)
    {p : ConsensusVal × List ℕ}
    (hi : (MvaImplWithRBC.bnode (J := (J.troX f).withIcg IndexCoverGather.impl) st j).inputs.lookup
      (j, instFrame r []) = some (encodeRbcValue p)) :
    (tnode f st n r).rbcOutputs.lookup j = some p := by
  obtain ⟨sX, sJ, σ, hc⟩ := exists_chain f RT hv
  obtain ⟨hd, hvl⟩ := tf_rbc f RT hc
  have hrv : rbcVal sX.1.2 r j = some p := by
    rw [rbcVal, hvl (j, instFrame r []) hj, hi]
    simp [decodeRbcValue_encodeRbcValue]
  have hne : (tnode f st n r).rbcOutputs.lookup j ≠ none :=
    (hc.rbcDeliv n j r).2 ⟨(hd n hn _).2 ho, by rw [hrv]; simp⟩
  obtain ⟨p', hp'⟩ := Option.ne_none_iff_exists'.1 hne
  rw [hp', ← Option.some.inj (hrv.symm.trans (hc.rbcOutput hp'))]

theorem tf_rbcAgree {n n' j : ℕ} {r : TroId} {p p' : ConsensusVal × List ℕ}
    (h : (tnode f st n r).rbcOutputs.lookup j = some p)
    (h' : (tnode f st n' r).rbcOutputs.lookup j = some p') : p = p' := by
  obtain ⟨sX, sJ, σ, hc⟩ := exists_chain f RT hv
  exact Option.some.inj ((hc.rbcOutput h).symm.trans (hc.rbcOutput h'))

theorem tf_rbcTotal {n n' j : ℕ} {r : TroId} (hn' : nodeIsByz n' = false)
    (h : (tnode f st n r).rbcOutputs.lookup j ≠ none)
    (ho : (j, instFrame r []) ∈
      (MvaImplWithRBC.bnode (J := (J.troX f).withIcg IndexCoverGather.impl) st n').outputs) :
    (tnode f st n' r).rbcOutputs.lookup j ≠ none := by
  obtain ⟨sX, sJ, σ, hc⟩ := exists_chain f RT hv
  obtain ⟨hd, -⟩ := tf_rbc f RT hc
  exact (hc.rbcDeliv n' j r).2 ⟨(hd n' hn' _).2 ho, ((hc.rbcDeliv n j r).1 h).2⟩

theorem tf_req {n : ℕ} (hn : nodeIsByz n = false) (r : TroId) :
    ((tnode f st n r).actReq = true ↔ (n, (n, instFrame r [])) ∈ st.asks.activations) ∧
      ((tnode f st n r).dealReq = true → (n, instFrame r []) ∈ st.asks.deals) := by
  obtain ⟨sX, sJ, σ, hc⟩ := exists_chain f RT hv
  exact hc.req hn r

end TroFacts

end TroGrows

end MvaImplWithRbcTro

/-! ### Liveness -/

namespace MvaImplWithRbcTro

open DasRound

section TroLive

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusNodeAssump]
  [ConsensusCommittee] [ConsensusAssump] [AsksConfig] [TroConfig] (f : ℕ) [StandardConfig f]
  {J : MvaImplWithRbcTro} (RT : TroRefinement (DasRound.impl f))

/-- The node of Bracha's algorithm of node `n`. -/
abbrev bn (st : (J.troX f).icgM.State) (n : ℕ) : BrachaNode :=
  MvaImplWithRBC.bnode (J := (J.troX f).withIcg IndexCoverGather.impl) st n

omit [ConsensusAssump] [TroConfig] in
theorem asks_reach {s s' : (J.troX f).icgM.State} (h : (J.troX f).icgM.sem.Reachable s s') :
    asksSem.Reachable s.asks s'.asks := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.trans ((J.troX f).icgM.step_asks_reachable hs)

section TroFacts2

variable {st : (J.troX f).icgM.State} (hv : (J.troX f).icgM.sem.ValidState st)
include RT hv

theorem tf_act (n : ℕ) (r : TroId) :
    r ∈ (xnode f st n).2.activated ↔ r ∈ ((J.troX f).icgM.node st n).1.2.activated := by
  obtain ⟨sX, sJ, σ, hc⟩ := exists_chain f RT hv
  rw [hc.xnode_eq n]
  exact ((hc.2.2.2.actT n r).trans (hc.2.2.2.actI n r).symm).trans
    (MvaImplWithRbcIcg.RelX.act hc.1 n r).symm

/-- The RBC output of an honest proposer, at an honest node. -/
theorem tf_rbcOutHonest {n k : ℕ} {r : TroId} (hn : nodeIsByz n = false)
    (hk : nodeIsByz k = false) (ho : (k, instFrame r []) ∈ (bn f st n).outputs) :
    ∃ p, (tnode f st n r).rbcOutputs.lookup k = some p ∧ (tnode f st k r).proposal = some p.1 ∧
      p.2 ⊆ (tnode f st k r).dealSet ∧ p.2.Nodup ∧ IsWeakQuorum p.2 := by
  obtain ⟨sW, hvW, hS⟩ := MvaImplWithRBC.exists_sim hv
  obtain ⟨sX, σI, hvX, hI⟩ :=
    MvaImplWithRbcIcg.exists_icgSim (RI := IndexCoverGather.refinement) hvW
  obtain ⟨sJ, σ, hvJ, hT⟩ := exists_troSim (RT := RT) hvX
  have hc : Chain f RT st sX sJ σ := ⟨⟨sW, hS, σI, hI⟩, hvX, hvJ, hT⟩
  have hrbcv : rbcSem.ValidState sX.1.2 := hI.rbc ▸ ((J.troX f).withIcg
      IndexCoverGather.impl).rbc_valid_of_valid hvW
  obtain ⟨hd, hvl⟩ := tf_rbc f RT hc
  have hdl : (n, (k, instFrame r [])) ∈ sX.1.2.delivs := (hd n hn _).2 ho
  obtain ⟨-, -, -, hval⟩ := rbc_deliv_valid hrbcv n _ hdl
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 hval
  have hin : (bn f st k).inputs.lookup (k, instFrame r []) = some w := by
    rw [← hvl (k, instFrame r []) hk]
    exact hw
  obtain ⟨p, rfl, hp1, hp2, hp3, hp4⟩ := tf_input f RT hv hk hin
  have hrv : rbcVal sX.1.2 r k = some p := by
    rw [rbcVal, hw]
    simp [decodeRbcValue_encodeRbcValue]
  have hne := (hc.rbcDeliv n k r).2 ⟨hdl, by rw [hrv]; simp⟩
  obtain ⟨p', hp'⟩ := Option.ne_none_iff_exists'.1 hne
  have h' := hc.rbcOutput hp'
  rw [hrv, Option.some.injEq] at h'
  subst h'
  exact ⟨p, hp', hp1, hp2, hp3, hp4⟩

end TroFacts2

variable {m : ℕ → List (Dist (J.troX f).icgM.State)} {bigStep smallStep : ℕ}

/-- Every honest node has activated round `r`. -/
def TAct (r : TroId) (s : (J.troX f).icgM.State) : Prop :=
  ∀ n, n ∈ participants → nodeIsByz n = false → r ∈ (xnode f s n).2.activated

include RT in
theorem TAct.reach {r : TroId} {s s' : (J.troX f).icgM.State}
    (hv : (J.troX f).icgM.sem.ValidState s) (hr : (J.troX f).icgM.sem.Reachable s s')
    (h : TAct f r s) : TAct f r s' :=
  fun n h1 h2 => (reach_tgrows f RT hv hr n r).2 (h n h1 h2)

include RT in
theorem TAct.act {r : TroId} {s : (J.troX f).icgM.State} (hv : (J.troX f).icgM.sem.ValidState s)
    (h : TAct f r s) : MvaImplWithRbcIcg.Act r s :=
  fun n h1 h2 => (tf_act f RT hv n r).1 (h n h1 h2)

/-- Every honest node has activated the deals of round `r`. -/
def AA (r : TroId) (s : (J.troX f).icgM.State) : Prop :=
  ∀ n k, n ∈ participants → nodeIsByz n = false → k ∈ participants →
    (n, (k, instFrame r [])) ∈ s.asks.activations

omit [ConsensusAssump] [TroConfig] in
theorem AA.reach {r : TroId} {s s' : (J.troX f).icgM.State}
    (hr : (J.troX f).icgM.sem.Reachable s s') (h : AA f r s) : AA f r s' :=
  fun n k h1 h2 h3 => asks_activation_mono (asks_reach f hr) (h n k h1 h2 h3)

include RT in
/-- Activating the deals of round `r`. -/
theorem phase_aa (hfair : FairNetworkTrace (J.troX f).icgM m bigStep smallStep) (r : TroId) :
    BoundedEventual m (fun s s' => TAct f r s → AA f r s') smallStep := by
  refine bounded_eventual_imp hfair.sgt ?_ (eventually_asksActivate hfair)
  intro s s' hv _ h hact n k hn1 hn2 hk
  obtain ⟨t, hst, hts⟩ := h n hn1 hn2
  exact asks_activation_mono (asks_reach f hts)
    (asksActivate_effect f n t ((hact.reach f RT hv hst) n hn1 hn2) hk)

include RT in
/-- Dealing the secrets of round `r`. -/
theorem phase_deal (hfair : FairNetworkTrace (J.troX f).icgM m bigStep smallStep) (r : TroId) :
    BoundedEventual m (fun s s' => TAct f r s → AA f r s ∧
      (∀ n, n ∈ participants → nodeIsByz n = false → (tnode f s n r).proposal ≠ none) →
      ∀ n, n ∈ participants → nodeIsByz n = false → (n, instFrame r []) ∈ s'.asks.deals)
      smallStep := by
  refine bounded_eventual_imp hfair.sgt ?_ (eventually_asksDeal hfair)
  intro s s' hv _ h hact ⟨haa, _⟩ n hn1 hn2
  obtain ⟨t, hst, hts⟩ := h n hn1 hn2
  have hvt := valid_reach_valid hv hst
  -- a deal that exists when the node polls still exists afterwards
  have hkeep : (n, instFrame r []) ∈ t.asks.deals → (n, instFrame r []) ∈ s'.asks.deals :=
    fun hd => asks_deal_mono
      ((AsksState.dealAll_reachable hn1 hn2 _ t.asks).trans (asks_reach f hts)) hd
  by_cases hnd : n ∈ (tnode f t n r).dealSet
  · have hdd := (tf_dealSet f RT hvt n n r).1 hnd
    exact hkeep (asks_deliv_deal_valid ((J.troX f).icgM.asks_valid_of_valid hvt) _ _ hdd).2.2
  have hreq := tf_req f RT hvt hn2 r
  by_cases hdr : (tnode f t n r).dealReq = true
  · exact hkeep (hreq.2 hdr)
  have hat : (tnode f t n r).actReq = true := hreq.1.2 ((haa.reach f hst) n n hn1 hn2 hn1)
  exact asks_deal_mono (asks_reach f hts)
    (asksDeal_effect f n t ((hact.reach f RT hv hst) n hn1 hn2) hat (by simpa using hdr) hnd
      ((haa.reach f hst) n n hn1 hn2 hn1))

include RT in
/-- The deals of honest dealers are learned of by every honest node. -/
theorem phase_dealHonest (hfair : FairNetworkTrace (J.troX f).icgM m bigStep smallStep)
    (r : TroId) :
    BoundedEventual m (fun s s' => AA f r s →
      (∀ k, k ∈ participants → nodeIsByz k = false → (k, instFrame r []) ∈ s.asks.deals) →
      ∀ n k, n ∈ participants → nodeIsByz n = false → k ∈ participants → nodeIsByz k = false →
        k ∈ (tnode f s' n r).dealSet) bigStep := by
  refine bounded_eventual_imp hfair.sgt ?_ hfair.dealDelivery
  intro s s' hv hr h haa hd n k hn1 hn2 hk1 hk2
  exact (tf_dealSet f RT (valid_reach_valid hv hr) n k r).2
    (h _ (hd k hk1 hk2) (.inl hk2) n hn1 hn2 (haa n k hn1 hn2 hk1))

include RT in
/-- The deals learned of by an honest node are learned of by every honest node. -/
theorem phase_dealTotal (hfair : FairNetworkTrace (J.troX f).icgM m bigStep smallStep)
    (r : TroId) :
    BoundedEventual m (fun s s' => AA f r s →
      ∀ n n' d, n ∈ participants → nodeIsByz n = false → n' ∈ participants →
        nodeIsByz n' = false → d ∈ (tnode f s n r).dealSet → d ∈ (tnode f s' n' r).dealSet)
      bigStep := by
  refine bounded_eventual_imp hfair.sgt ?_ hfair.dealDelivery
  intro s s' hv hr h haa n n' d hn1 hn2 hn1' hn2' hd
  have hdd := (tf_dealSet f RT hv n d r).1 hd
  have hav := (J.troX f).icgM.asks_valid_of_valid hv
  have hdeal := (asks_deliv_deal_valid hav _ _ hdd).2.2
  exact (tf_dealSet f RT (valid_reach_valid hv hr) n' d r).2
    (h _ hdeal (.inr ⟨n, hn1, hn2, hdd⟩) n' hn1' hn2'
      (haa n' d hn1' hn2' (asks_deal_valid hav _ hdeal)))

omit [ConsensusParticipant] [ConsensusNodeAssump] [ConsensusAssump]
  [AsksConfig] [TroConfig] in
theorem validRbcOutput_of {b : Node} {j : ℕ} {v : ConsensusVal} {deals : List ℕ}
    (h : b.rbcOutputs.lookup j = some (v, deals)) (hv : v ∈ b.validVotes) (hnd : deals.Nodup)
    (hwq : IsWeakQuorum deals) (hd : deals ⊆ b.dealSet) : validRbcOutput b j = true := by
  rw [validRbcOutput_eq, h]
  exact decide_eq_true ⟨hv, hnd, hwq, hd⟩

/-- An RBC output of node `n` in round `r` that it considers valid. -/
def GoodOut (s : (J.troX f).icgM.State) (n : ℕ) (r : TroId) (j : ℕ) (v : ConsensusVal)
    (deals : List ℕ) : Prop :=
  (tnode f s n r).rbcOutputs.lookup j = some (v, deals) ∧ v ∈ (tnode f s n r).validVotes ∧
    deals.Nodup ∧ IsWeakQuorum deals ∧ deals ⊆ (tnode f s n r).dealSet

omit [ConsensusNodeAssump] [ConsensusAssump] [TroConfig] in
theorem GoodOut.grow {s s' : (J.troX f).icgM.State} {n : ℕ} {r : TroId} {j : ℕ}
    {v : ConsensusVal} {deals : List ℕ} (g : TGrows (tnode f s n r) (tnode f s' n r))
    (h : GoodOut f s n r j v deals) : GoodOut f s' n r j v deals :=
  ⟨g.rbcOutputs _ _ h.1, g.validVotes h.2.1, h.2.2.1, h.2.2.2.1,
    List.Subset.trans h.2.2.2.2 g.dealSet⟩

include RT in
/-- Sending: the RBC instances of round `r` are activated, honest nodes broadcast their proposals,
and the valid RBC outputs are voted for in ICG. -/
theorem phase_send (hfair : FairNetworkTrace (J.troX f).icgM m bigStep smallStep) (r : TroId) :
    BoundedEventual m (fun s s' => TAct f r s → ∀ n, n ∈ participants → nodeIsByz n = false →
      (∀ k ∈ participants, (k, instFrame r []) ∈ (bn f s' n).activated) ∧
      ((∀ k, k ∈ participants → nodeIsByz k = false → k ∈ (tnode f s n r).dealSet) →
        (tnode f s n r).proposal ≠ none →
        ∃ w, .init (n, instFrame r []) w ∈ (bn f s' n).sentMsgs) ∧
      (∀ j ∈ participants, ∀ v deals, GoodOut f s n r j v deals →
        j ∈ (MvaImplWithRbcIcg.inode s' n r).validVotes)) smallStep := by
  refine bounded_eventual_imp hfair.sgt ?_ (eventually_send hfair)
  intro s s' hv _ h hact n hn1 hn2
  obtain ⟨t, hst, hts⟩ := h n hn1 hn2
  have hvt := valid_reach_valid hv hst
  have co := chainOK_of_valid f RT hvt
  have hnd := (MvaImplWithRbcIcg.iInv_of_valid hvt).nodup n
  obtain ⟨-, -, hvote, hbact, hinp⟩ :=
    send_effects f hn1 (co.canon n hn2) (co.rbcOut n hn2) hnd r
  have hrt := (hact.reach f RT hv hst) n hn1 hn2
  have hvs := MvaImplWithRbcIcg.valid_doSend hvt hn1 hn2
  have hgB := (MvaImplWithRBC.reach_grows hts).1 n
  have hgI := (MvaImplWithRbcIcg.reach_grows hvs hts).1 n r
  have hgT := (reach_tgrows f RT hv hst n r).1
  refine ⟨fun k hk => hgB.activated (hbact hrt k hk), fun hds hp => ?_, fun j hj v deals hg => ?_⟩
  · obtain ⟨v, hv'⟩ := Option.ne_none_iff_exists'.1 hp
    have hwq : IsWeakQuorum (tnode f t n r).dealSet.dedup :=
      quorum_is_weak_quorum (is_quorum_superset honest_set_quorum fun k hk =>
        List.mem_dedup.2 (hgT.dealSet (hds k (MvaImplWithRbcIcg.mem_honestSet hk).1
          (MvaImplWithRbcIcg.mem_honestSet hk).2)))
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (hinp hrt v (hgT.proposal v hv') hwq)
    exact ⟨w, hgB.sentMsgs (((MvaImplWithRBC.wInv_of_valid hvs).node n).init _ w hw)⟩
  · have hg' := hg.grow f hgT
    exact hgI.validVotes (hvote hrt ((tf_act f RT hvt n r).1 hrt) j hj
      (validRbcOutput_of hg'.1 hg'.2.1 hg'.2.2.1 hg'.2.2.2.1 hg'.2.2.2.2))

/-- The propagation of valid votes and proposals in round `r`, at the level of `J`. -/
def TroVoteSpread (r : TroId) (st st' : J.State) : Prop :=
  (∀ n, n ∈ participants → nodeIsByz n = false → (n, r) ∈ st.2.activations) →
    ∀ n n' v, n ∈ participants → nodeIsByz n = false → n' ∈ participants →
      nodeIsByz n' = false →
      ((n, v) ∈ (st.2.inst r).validVotes ∨ (n, v) ∈ (st.2.inst r).proposals) →
      (n', v) ∈ (st'.2.inst r).validVotes

/-- The relation between the states of the fair network trace and of `J`. -/
def RelT (s : (J.troX f).icgM.State) (sJ : J.State) : Prop :=
  ∃ sX σ, Chain f RT s sX sJ σ

/-- The propagation of valid votes and proposals of round `r`, on the fair network trace. -/
def TVote (r : TroId) (s s' : (J.troX f).icgM.State) : Prop :=
  TAct f r s → ∀ h n v, h ∈ participants → nodeIsByz h = false → n ∈ participants →
    nodeIsByz n = false → (v ∈ (tnode f s h r).validVotes ∨ (tnode f s h r).proposal = some v) →
    v ∈ (tnode f s' n r).validVotes

/-- The propagation of valid votes and proposals, on the fair network trace. -/
theorem phase_tvote (hfair : FairNetworkTrace (J.troX f).icgM m bigStep smallStep)
    {mJ : ℕ → List (Dist J.State)} (sgtJ : SegmentTrace J.probSem mJ)
    (href : SgtRefinement m mJ (RelT f RT))
    (hRT : ∀ st stTro, RT.refine st stTro → DasRoundRefineTro f st stTro) {r : TroId}
    {voteDelay : ℕ} (hvote : BoundedEventual mJ (TroVoteSpread r) voteDelay) :
    BoundedEventual m (TVote f r) voteDelay := by
  refine bounded_eventual_refine sgtJ hfair.sgt (sgt_refinement_sym.1 href) ?_ hvote
  intro sJ sJ' s s' _ _ hA _ _ ⟨sX, σ, hc⟩ ⟨sX', σ', hc'⟩ hact h n v hh1 hh2 hn1 hn2 hvv
  have D := hRT _ _ (hc.2.2.2.refine r)
  have D' := hRT _ _ (hc'.2.2.2.refine r)
  have hJ : (h, v) ∈ (sJ.2.inst r).validVotes ∨ (h, v) ∈ (sJ.2.inst r).proposals := by
    rw [hc.tnode_eq] at hvv
    rcases hvv with hvv | hvv
    · exact .inl ((D.valid_vote h v).1 hvv)
    · exact .inr ((D.proposal_honest h v ((node_is_byz_false h).1 hh2)).1 hvv)
  rw [hc'.tnode_eq]
  refine (D'.valid_vote n v).2 (hA (fun k hk1 hk2 => (hc.2.2.2.actT k r).1 ?_) h n v hh1 hh2
    hn1 hn2 hJ)
  rw [← hc.xnode_eq]
  exact hact k hk1 hk2

/-- The time within which the valid votes of ICG spread, in a round. -/
def icgVoteDelay (bigStep smallStep voteDelay : ℕ) : ℕ :=
  voteDelay + 4 * bigStep + 6 * smallStep

include RT in
/-- The valid votes of the ICG instance of round `r` spread, on the fair network trace: an RBC
output validated by an honest node is output by every honest node, whose value is validated by
every honest node, and whose deals are learned of by every honest node. -/
theorem phase_ivote (hfair : FairNetworkTrace (J.troX f).icgM m bigStep smallStep)
    (hsim : Always m (MvaImplWithRBC.SimOK (J := (J.troX f).withIcg IndexCoverGather.impl)))
    {r : TroId} {voteDelay : ℕ} (htv : BoundedEventual m (TVote f r) voteDelay) :
    BoundedEventual m (fun s s' => TAct f r s → ∀ h n j, h ∈ participants →
      nodeIsByz h = false → n ∈ participants → nodeIsByz n = false →
      j ∈ (MvaImplWithRbcIcg.inode s h r).validVotes →
      j ∈ (MvaImplWithRbcIcg.inode s' n r).validVotes)
      (icgVoteDelay bigStep smallStep voteDelay) := by
  have c1 := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s2 => TAct f r s → AA f r s2 ∧ ∀ n, n ∈ participants → nodeIsByz n = false →
      ∀ k ∈ participants, (k, instFrame r []) ∈ (bn f s2 n).activated)
    (fun s s1 s2 hv hr1 hr2 hA hB hact =>
      ⟨(hA hact).reach f hr2, fun n hn1 hn2 => (hB (hact.reach f RT hv hr1) n hn1 hn2).1⟩)
    (phase_aa f RT hfair r) (phase_send f RT hfair r)
  have c2 := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s3 => TAct f r s → AA f r s3 ∧ ∀ h j, h ∈ participants → nodeIsByz h = false →
      j ∈ (MvaImplWithRbcIcg.inode s h r).validVotes →
      ∀ n, n ∈ participants → nodeIsByz n = false → (j, instFrame r []) ∈ (bn f s3 n).outputs)
    (fun s s2 s3 hv hr1 hr2 hA hB hact => by
      obtain ⟨haa, hba⟩ := hA hact
      refine ⟨haa.reach f hr2, fun h j _ hh2 hj n hn1 hn2 => ?_⟩
      have co := chainOK_of_valid f RT hv
      have hjp : j ∈ participants := (MvaImplWithRbcIcg.iInv_of_valid hv).votes h r hj
      obtain ⟨v, deals, hl, -⟩ := tf_icgVote f RT hv hh2 hj
      have ho := co.rbcOut h hh2 r j (by rw [hl]; simp)
      exact hB (j, instFrame r []) (fun k hk1 hk2 => hba k hk1 hk2 j hjp)
        (.inr ⟨h, hh2, ((MvaImplWithRBC.reach_grows hr1).1 h).outputs ho⟩) n hn1 hn2)
    c1 (MvaImplWithRBC.bracha_liveness hfair hsim)
  have c3 := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s4 => TAct f r s → AA f r s4 ∧ ∀ h j, h ∈ participants → nodeIsByz h = false →
      j ∈ (MvaImplWithRbcIcg.inode s h r).validVotes → ∃ v deals, GoodOut f s4 h r j v deals ∧
        ∀ n, n ∈ participants → nodeIsByz n = false →
          (j, instFrame r []) ∈ (bn f s4 n).outputs ∧ v ∈ (tnode f s4 n r).validVotes)
    (fun s s3 s4 hv hr1 hr2 hA hB hact => by
      obtain ⟨haa, hout⟩ := hA hact
      refine ⟨haa.reach f hr2, fun h j hh1 hh2 hj => ?_⟩
      obtain ⟨v, deals, hl, hvv, hnd, hwq, hds⟩ := tf_icgVote f RT hv hh2 hj
      have g1 := (reach_tgrows f RT hv hr1 h r).1
      have g2 := (reach_tgrows f RT (valid_reach_valid hv hr1) hr2 h r).1
      have hg : GoodOut f s h r j v deals := ⟨hl, hvv, hnd, hwq, hds⟩
      exact ⟨v, deals, (hg.grow f g1).grow f g2, fun n hn1 hn2 =>
        ⟨((MvaImplWithRBC.reach_grows hr2).1 n).outputs (hout h j hh1 hh2 hj n hn1 hn2),
          hB (hact.reach f RT hv hr1) h n v hh1 hh2 hn1 hn2 (.inl (g1.validVotes hvv))⟩⟩)
    c2 htv
  have c4 := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s5 => TAct f r s → ∀ h j, h ∈ participants → nodeIsByz h = false →
      j ∈ (MvaImplWithRbcIcg.inode s h r).validVotes → j ∈ participants ∧
        ∀ n, n ∈ participants → nodeIsByz n = false → ∃ v deals, GoodOut f s5 n r j v deals)
    (fun s s4 s5 hv hr1 hr2 hA hB hact h j hh1 hh2 hj => by
      obtain ⟨haa, hx⟩ := hA hact
      refine ⟨(MvaImplWithRbcIcg.iInv_of_valid hv).votes h r hj, fun n hn1 hn2 => ?_⟩
      obtain ⟨v, deals, hg, hall⟩ := hx h j hh1 hh2 hj
      obtain ⟨ho, hvn⟩ := hall n hn1 hn2
      have hv4 := valid_reach_valid hv hr1
      have hv5 := valid_reach_valid hv4 hr2
      have hg5 := hg.grow f (reach_tgrows f RT hv4 hr2 h r).1
      have ho5 := ((MvaImplWithRBC.reach_grows hr2).1 n).outputs ho
      have hne := tf_rbcTotal f RT hv5 hn2 (by rw [hg5.1]; simp) ho5
      obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hne
      have he := tf_rbcAgree f RT hv5 hg5.1 hp
      subst he
      exact ⟨v, deals, hp, (reach_tgrows f RT hv4 hr2 n r).1.validVotes hvn, hg.2.2.1,
        hg.2.2.2.1, fun d hd => hB haa h n d hh1 hh2 hn1 hn2 (hg.2.2.2.2 hd)⟩)
    c3 (phase_dealTotal f RT hfair r)
  have c5 := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s6 => TAct f r s → ∀ h n j, h ∈ participants → nodeIsByz h = false →
      n ∈ participants → nodeIsByz n = false →
      j ∈ (MvaImplWithRbcIcg.inode s h r).validVotes →
      j ∈ (MvaImplWithRbcIcg.inode s6 n r).validVotes)
    (fun s s5 s6 hv hr1 _ hA hB hact h n j hh1 hh2 hn1 hn2 hj => by
      obtain ⟨hjp, hx⟩ := hA hact h j hh1 hh2 hj
      obtain ⟨v, deals, hg⟩ := hx n hn1 hn2
      exact (hB (hact.reach f RT hv hr1) n hn1 hn2).2.2 j hjp v deals hg)
    c4 (phase_send f RT hfair r)
  have e : smallStep + smallStep + 3 * (bigStep + smallStep) + voteDelay + bigStep + smallStep =
      icgVoteDelay bigStep smallStep voteDelay := by
    unfold icgVoteDelay
    ring
  rwa [e] at c5

include RT in
/-- The valid votes of the ICG instance of round `r` spread, at the level of `J.troX f`: the
assumption of the liveness of ICG holds. -/
theorem icg_vote_spread (hfair : FairNetworkTrace (J.troX f).icgM m bigStep smallStep)
    (hsim : Always m (MvaImplWithRBC.SimOK (J := (J.troX f).withIcg IndexCoverGather.impl)))
    {mX : ℕ → List (Dist (J.troX f).State)} (sgtX : SegmentTrace (J.troX f).probSem mX)
    (hrefX : SgtRefinement m mX MvaImplWithRbcIcg.RelX) {r : TroId}
    {voteDelay : ℕ} (htv : BoundedEventual m (TVote f r) voteDelay) :
    BoundedEventual mX (MvaImplWithRbcIcg.VoteSpread r)
      (icgVoteDelay bigStep smallStep voteDelay) := by
  refine bounded_eventual_refine hfair.sgt sgtX hrefX ?_
    (phase_ivote f RT hfair hsim htv)
  intro s s' sX sX' hv _ hA _ _ hR hR' hact n n' x hn1 hn2 hn1' hn2' hx
  refine (MvaImplWithRbcIcg.RelX.votes hR' n' r x).1
    (hA (fun k hk1 hk2 => (tf_act f RT hv k r).2 ((MvaImplWithRbcIcg.RelX.act hR k r).2
      (hact k hk1 hk2))) n n' x hn1 hn2 hn1' hn2' ((MvaImplWithRbcIcg.RelX.votes hR n r x).2 hx))

include RT in
/-- Requesting the reconstruction of the deals of round `r`, once ICG has output. -/
theorem phase_recons (hfair : FairNetworkTrace (J.troX f).icgM m bigStep smallStep)
    (r : TroId) :
    BoundedEventual m (fun s s' => TAct f r s → AA f r s → ∀ n d, n ∈ participants →
      nodeIsByz n = false → (tnode f s n r).icgOutput ≠ none → d ∈ (tnode f s n r).dealSet →
      (n, (d, instFrame r [])) ∈ s'.asks.recons) smallStep := by
  refine bounded_eventual_imp hfair.sgt ?_ (eventually_asksReconstruct hfair)
  intro s s' hv _ h hact haa n d hn1 hn2 hi hd
  obtain ⟨t, hst, hts⟩ := h n hn1 hn2
  have hvt := valid_reach_valid hv hst
  have g := (reach_tgrows f RT hv hst n r).1
  obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 hi
  have hdt := g.dealSet hd
  have hdd := (tf_dealSet f RT hvt n d r).1 hdt
  have hdeal := (asks_deliv_deal_valid ((J.troX f).icgM.asks_valid_of_valid hvt) _ _ hdd).2.2
  have hdp := asks_deal_valid ((J.troX f).icgM.asks_valid_of_valid hvt) _ hdeal
  by_cases hex : ∃ j ∈ participants, (tnode f t n r).evalSet.lookup (d, j) ≠ none
  · obtain ⟨j, -, hj⟩ := hex
    have hed := (tf_evalSet f RT hvt n d j r).1 hj
    have hec := (asks_eval_deliv_valid ((J.troX f).icgM.asks_valid_of_valid hvt) _ _ hed).1
    have hrec := (asks_eval_call_valid ((J.troX f).icgM.asks_valid_of_valid hvt) _ _ _ hec).2.2
    exact asks_recons_mono
      ((AsksState.reconstructAll_reachable (nid := n) _ t.asks).trans (asks_reach f hts)) hrec
  push_neg at hex
  exact asks_recons_mono (asks_reach f hts)
    (asksReconstruct_effect f n t ((hact.reach f RT hv hst) n hn1 hn2)
      (by rw [g.icgOutput o ho]; simp) hdt hex ((haa.reach f hst) n d hn1 hn2 hdp) hdd)

include RT in
/-- Requesting the hashes of the deals of the RBC outputs of the ICG output, in round `r`. -/
theorem phase_callEval (hfair : FairNetworkTrace (J.troX f).icgM m bigStep smallStep)
    (r : TroId) :
    BoundedEventual m (fun s s' => TAct f r s → ∀ n out j v deals d, n ∈ participants →
      nodeIsByz n = false → (tnode f s n r).icgOutput = some out → j ∈ out →
      (tnode f s n r).rbcOutputs.lookup j = some (v, deals) → d ∈ deals →
      (n, (d, instFrame r [])) ∈ s.asks.recons →
      (n, ((d, instFrame r []), Serialize.encodeNat j)) ∈ s'.asks.evalCalls) smallStep := by
  refine bounded_eventual_imp hfair.sgt ?_ (eventually_asksCallEval hfair)
  intro s s' hv _ h hact n out j v deals d hn1 hn2 ho hj hl hd hrec
  obtain ⟨t, hst, hts⟩ := h n hn1 hn2
  have g := (reach_tgrows f RT hv hst n r).1
  by_cases hne : (tnode f t n r).evalSet.lookup (d, j) = none
  · exact asks_eval_call_mono (asks_reach f hts)
      (asksCallEval_effect f n t ((hact.reach f RT hv hst) n hn1 hn2) (g.icgOutput out ho) hj
        (g.rbcOutputs _ _ hl) hd hne (asks_recons_mono (asks_reach f hst) hrec))
  have hvt := valid_reach_valid hv hst
  have hed := (tf_evalSet f RT hvt n d j r).1 hne
  exact asks_eval_call_mono
    ((AsksState.callEvalAll_reachable hn1 hn2 _ t.asks).trans (asks_reach f hts))
    (asks_eval_deliv_valid ((J.troX f).icgM.asks_valid_of_valid hvt) _ _ hed).1

/-- Node `n` can return in round `r`. -/
def CanRet (s : (J.troX f).icgM.State) (n : ℕ) (r : TroId) : Prop :=
  ∃ out, (tnode f s n r).icgOutput = some out ∧ ∀ j ∈ out, ∃ v deals,
    (tnode f s n r).rbcOutputs.lookup j = some (v, deals) ∧ v ∈ (tnode f s n r).validVotes ∧
    ∀ d ∈ deals, (tnode f s n r).evalSet.lookup (d, j) ≠ none

omit [ConsensusNodeAssump] [ConsensusAssump] [TroConfig] in
theorem CanRet.grow {s s' : (J.troX f).icgM.State} {n : ℕ} {r : TroId}
    (g : TGrows (tnode f s n r) (tnode f s' n r)) (h : CanRet f s n r) : CanRet f s' n r := by
  obtain ⟨out, ho, hall⟩ := h
  refine ⟨out, g.icgOutput out ho, fun j hj => ?_⟩
  obtain ⟨v, deals, hl, hvv, hev⟩ := hall j hj
  exact ⟨v, deals, g.rbcOutputs _ _ hl, g.validVotes hvv, fun d hd => g.evalSet _ (hev d hd)⟩

omit [ConsensusNodeAssump] [ConsensusAssump] [TroConfig] in
theorem CanRet.tryDeliver {s : (J.troX f).icgM.State} {n : ℕ} {r : TroId} (h : CanRet f s n r)
    (hret : (tnode f s n r).returned = false) :
    (DasRound.impl f).tryDeliver n (tnode f s n r) ≠ none := by
  obtain ⟨out, ho, hall⟩ := h
  have hpre : (tnode f s n r).ReturnPre := by
    unfold Node.ReturnPre
    rw [ho]
    refine List.forall_iff_forall_mem.2 fun j hj => ?_
    obtain ⟨v, deals, hl, hvv, hev⟩ := hall j hj
    unfold Node.ReturnItem
    rw [hl]
    exact ⟨hvv, List.forall_iff_forall_mem.2 hev⟩
  have e : (DasRound.impl f).tryDeliver n (tnode f s n r) = (tnode f s n r).deliverResult := by
    change (if (tnode f s n r).returned = false ∧ (tnode f s n r).ReturnPre then
      (tnode f s n r).deliverResult else none) = _
    rw [ite_eq_left ⟨hret, hpre⟩]
  rw [e]
  exact Option.isSome_iff_ne_none.1 ((Node.deliverResult_isSome_iff _).2 (by rw [ho]; rfl))

include RT in
/-- Returning in round `r`. -/
theorem phase_return (hfair : FairNetworkTrace (J.troX f).icgM m bigStep smallStep)
    (r : TroId) :
    BoundedEventual m (fun s s' => TAct f r s → ∀ n, n ∈ participants → nodeIsByz n = false →
      CanRet f s n r → (tnode f s' n r).returned = true) smallStep := by
  refine bounded_eventual_imp hfair.sgt ?_ (eventually_localStep hfair)
  intro s s' hv _ h hact n hn1 hn2 hcr
  obtain ⟨t, e, he, hst, hts⟩ := h n hn1 hn2
  have hvt := valid_reach_valid hv hst
  have co := chainOK_of_valid f RT hvt
  obtain ⟨-, g, hret⟩ := local_effects f he (co.nodup n)
    ((MvaImplWithRbcIcg.iInv_of_valid hvt).nodup n) r (co.icgOut n r)
  have hvl := MvaImplWithRbcIcg.valid_doLocalStep hvt hn1 hn2 he
  refine (reach_tgrows f RT hvl hts n r).1.returned ?_
  cases hb : (tnode f t n r).returned with
  | true => exact g.returned hb
  | false =>
    exact hret ((hact.reach f RT hv hst) n hn1 hn2)
      ((hcr.grow f (reach_tgrows f RT hv hst n r).1).tryDeliver f hb)

/-- Every honest node has proposed in round `r`. -/
def Proposed (r : TroId) (s : (J.troX f).icgM.State) : Prop :=
  ∀ n, n ∈ participants → nodeIsByz n = false → (tnode f s n r).proposal ≠ none

include RT in
theorem Proposed.reach {r : TroId} {s s' : (J.troX f).icgM.State}
    (hv : (J.troX f).icgM.sem.ValidState s) (hr : (J.troX f).icgM.sem.Reachable s s')
    (h : Proposed f r s) : Proposed f r s' := fun n h1 h2 => by
  obtain ⟨v, hv'⟩ := Option.ne_none_iff_exists'.1 (h n h1 h2)
  rw [(reach_tgrows f RT hv hr n r).1.proposal v hv']
  simp

/-- The time bound of the liveness of TRO. -/
def troDelay (bigStep smallStep voteDelay : ℕ) : ℕ :=
  voteDelay + 6 * bigStep + 10 * smallStep +
    MvaImplWithRbcIcg.icgDelay bigStep smallStep (icgVoteDelay bigStep smallStep voteDelay)

include RT in
/-- Liveness of TRO, on the fair network trace. -/
theorem tro_liveness_net (hfair : FairNetworkTrace (J.troX f).icgM m bigStep smallStep)
    (hsim : Always m (MvaImplWithRBC.SimOK (J := (J.troX f).withIcg IndexCoverGather.impl)))
    {mX : ℕ → List (Dist (J.troX f).State)} (sgtX : SegmentTrace (J.troX f).probSem mX)
    (hrefX : SgtRefinement m mX MvaImplWithRbcIcg.RelX)
    (hrecons : ∀ q, IsQuorum q → IsReconsQuorum q) (r : TroId)
    {voteDelay : ℕ} (htv : BoundedEventual m (TVote f r) voteDelay) :
    BoundedEventual m (fun s s' => TAct f r s → Proposed f r s →
      ∀ n, n ∈ participants → nodeIsByz n = false → (tnode f s' n r).returned = true)
      (troDelay bigStep smallStep voteDelay) := by
  -- dealing
  have c2 := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s2 => TAct f r s → Proposed f r s → AA f r s2 ∧
      ∀ k, k ∈ participants → nodeIsByz k = false → (k, instFrame r []) ∈ s2.asks.deals)
    (fun s s1 s2 hv hr1 hr2 hA hB hact hp =>
      ⟨(hA hact).reach f hr2, hB (hact.reach f RT hv hr1) ⟨hA hact, hp.reach f RT hv hr1⟩⟩)
    (phase_aa f RT hfair r) (phase_deal f RT hfair r)
  have c3 := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s3 => TAct f r s → Proposed f r s → AA f r s3 ∧
      ∀ n k, n ∈ participants → nodeIsByz n = false → k ∈ participants → nodeIsByz k = false →
        k ∈ (tnode f s3 n r).dealSet)
    (fun s s2 s3 _ _ hr2 hA hB hact hp =>
      ⟨(hA hact hp).1.reach f hr2, hB (hA hact hp).1 (hA hact hp).2⟩)
    c2 (phase_dealHonest f RT hfair r)
  -- reliable broadcast of the proposals
  have c4 := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s4 => TAct f r s → Proposed f r s → AA f r s4 ∧
      ∀ k, k ∈ participants → nodeIsByz k = false →
        (∀ n, n ∈ participants → nodeIsByz n = false → (k, instFrame r []) ∈ (bn f s4
            n).activated) ∧
        ∃ w, .init (k, instFrame r []) w ∈ (bn f s4 k).sentMsgs)
    (fun s s3 s4 hv hr1 hr2 hA hB hact hp => by
      obtain ⟨haa, hds⟩ := hA hact hp
      refine ⟨haa.reach f hr2, fun k hk1 hk2 => ⟨fun n hn1 hn2 => ?_, ?_⟩⟩
      · exact (hB (hact.reach f RT hv hr1) n hn1 hn2).1 k hk1
      · exact (hB (hact.reach f RT hv hr1) k hk1 hk2).2.1 (hds k · hk1 hk2)
          (hp.reach f RT hv hr1 k hk1 hk2))
    c3 (phase_send f RT hfair r)
  have c5 := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s5 => TAct f r s → Proposed f r s → AA f r s5 ∧
      ∀ n k, n ∈ participants → nodeIsByz n = false → k ∈ participants → nodeIsByz k = false →
        ∃ p, (tnode f s5 n r).rbcOutputs.lookup k = some p ∧
          (tnode f s5 k r).proposal = some p.1 ∧ p.2 ⊆ (tnode f s5 k r).dealSet ∧ p.2.Nodup ∧
          IsWeakQuorum p.2)
    (fun s s4 s5 hv hr1 hr2 hA hB hact hp => by
      obtain ⟨haa, hk⟩ := hA hact hp
      refine ⟨haa.reach f hr2, fun n k hn1 hn2 hk1 hk2 => ?_⟩
      obtain ⟨hbact, w, hw⟩ := hk k hk1 hk2
      exact tf_rbcOutHonest f RT (valid_reach_valid (valid_reach_valid hv hr1) hr2) hn2 hk2
        (hB (k, instFrame r []) hbact (.inl ⟨hk1, hk2, w, hw⟩) n hn1 hn2))
    c4 (MvaImplWithRBC.bracha_liveness hfair hsim)
  -- validation of the proposals
  have c6 := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s6 => TAct f r s → Proposed f r s → AA f r s6 ∧
      ∀ n k, n ∈ participants → nodeIsByz n = false → k ∈ participants → nodeIsByz k = false →
        ∃ p, (tnode f s6 n r).rbcOutputs.lookup k = some p ∧
          p.1 ∈ (tnode f s6 n r).validVotes ∧ p.2 ⊆ (tnode f s6 k r).dealSet ∧ p.2.Nodup ∧
          IsWeakQuorum p.2)
    (fun s s5 s6 hv hr1 hr2 hA hB hact hp => by
      obtain ⟨haa, hx⟩ := hA hact hp
      refine ⟨haa.reach f hr2, fun n k hn1 hn2 hk1 hk2 => ?_⟩
      obtain ⟨p, hl, hpr, hds, hnd, hwq⟩ := hx n k hn1 hn2 hk1 hk2
      have hv5 := valid_reach_valid hv hr1
      exact ⟨p, (reach_tgrows f RT hv5 hr2 n r).1.rbcOutputs _ _ hl,
        hB (hact.reach f RT hv hr1) k n p.1 hk1 hk2 hn1 hn2 (.inr hpr),
        List.Subset.trans hds (reach_tgrows f RT hv5 hr2 k r).1.dealSet, hnd, hwq⟩)
    c5 htv
  have c7 := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s7 => TAct f r s → Proposed f r s → AA f r s7 ∧
      ∀ n k, n ∈ participants → nodeIsByz n = false → k ∈ participants → nodeIsByz k = false →
        ∃ p : ConsensusVal × List ℕ, GoodOut f s7 n r k p.1 p.2)
    (fun s s6 s7 hv hr1 hr2 hA hB hact hp => by
      obtain ⟨haa, hx⟩ := hA hact hp
      refine ⟨haa.reach f hr2, fun n k hn1 hn2 hk1 hk2 => ?_⟩
      obtain ⟨p, hl, hvv, hds, hnd, hwq⟩ := hx n k hn1 hn2 hk1 hk2
      have g := (reach_tgrows f RT (valid_reach_valid hv hr1) hr2 n r).1
      exact ⟨p, g.rbcOutputs _ _ hl, g.validVotes hvv, hnd, hwq,
        fun d hd => hB haa k n d hk1 hk2 hn1 hn2 (hds hd)⟩)
    c6 (phase_dealTotal f RT hfair r)
  -- validation in ICG
  have c8 := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s8 => TAct f r s → Proposed f r s → AA f r s8 ∧
      ∀ n, n ∈ participants → nodeIsByz n = false →
        IsQuorum (MvaImplWithRbcIcg.inode s8 n r).validVotes)
    (fun s s7 s8 hv hr1 hr2 hA hB hact hp => by
      obtain ⟨haa, hx⟩ := hA hact hp
      refine ⟨haa.reach f hr2, fun n hn1 hn2 => is_quorum_superset honest_set_quorum ?_⟩
      intro k hk
      obtain ⟨hk1, hk2⟩ := MvaImplWithRbcIcg.mem_honestSet hk
      obtain ⟨p, hg⟩ := hx n k hn1 hn2 hk1 hk2
      exact (hB (hact.reach f RT hv hr1) n hn1 hn2).2.2 k hk1 p.1 p.2 hg)
    c7 (phase_send f RT hfair r)
  -- output of ICG
  have hvoteX := icg_vote_spread f RT hfair hsim sgtX hrefX htv
  have c9 := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s9 => TAct f r s → Proposed f r s → AA f r s9 ∧
      ∀ n, n ∈ participants → nodeIsByz n = false → (tnode f s9 n r).icgOutput ≠ none)
    (fun s s8 s9 hv hr1 hr2 hA hB hact hp => by
      obtain ⟨haa, hq⟩ := hA hact hp
      have hv8 := valid_reach_valid hv hr1
      refine ⟨haa.reach f hr2, fun n hn1 hn2 => ?_⟩
      exact (tf_icgOut f RT (valid_reach_valid hv8 hr2) n r).2
        (hB ((hact.reach f RT hv hr1).act f RT hv8) hq n hn1 hn2))
    c8 (MvaImplWithRbcIcg.icg_liveness_net hfair sgtX hrefX r hvoteX)
  -- secret sharing
  have c10 := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s10 => TAct f r s → Proposed f r s → AA f r s10 ∧
      ∀ n, n ∈ participants → nodeIsByz n = false → ∃ out,
        (tnode f s10 n r).icgOutput = some out ∧ ∀ j ∈ out, ∃ v deals,
          (tnode f s10 n r).rbcOutputs.lookup j = some (v, deals) ∧
          v ∈ (tnode f s10 n r).validVotes ∧ ∀ d ∈ deals, ∀ n', n' ∈ participants →
            nodeIsByz n' = false → d ∈ (tnode f s10 n' r).dealSet)
    (fun s s9 s10 hv hr1 hr2 hA hB hact hp => by
      obtain ⟨haa, ho⟩ := hA hact hp
      have hv9 := valid_reach_valid hv hr1
      refine ⟨haa.reach f hr2, fun n hn1 hn2 => ?_⟩
      have g := (reach_tgrows f RT hv9 hr2 n r).1
      obtain ⟨out, hout⟩ := Option.ne_none_iff_exists'.1 (ho n hn1 hn2)
      refine ⟨out, g.icgOutput out hout, fun j hj => ?_⟩
      obtain ⟨v, deals, hl, hvv, -, -, hds⟩ :=
        tf_icgVote f RT hv9 hn2 (tf_icgOutVotes f RT hv9 hout j hj)
      exact ⟨v, deals, g.rbcOutputs _ _ hl, g.validVotes hvv,
        fun d hd n' hn1' hn2' => hB haa n n' d hn1 hn2 hn1' hn2' (hds hd)⟩)
    c9 (phase_dealTotal f RT hfair r)
  have c11 := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s11 => TAct f r s → Proposed f r s →
      ∀ n, n ∈ participants → nodeIsByz n = false → ∃ out,
        (tnode f s11 n r).icgOutput = some out ∧ ∀ j ∈ out, ∃ v deals,
          (tnode f s11 n r).rbcOutputs.lookup j = some (v, deals) ∧
          v ∈ (tnode f s11 n r).validVotes ∧ ∀ d ∈ deals, d ∈ (tnode f s11 n r).dealSet ∧
            ∀ n', n' ∈ participants → nodeIsByz n' = false →
              (n', (d, instFrame r [])) ∈ s11.asks.recons)
    (fun s s10 s11 hv hr1 hr2 hA hB hact hp n hn1 hn2 => by
      obtain ⟨haa, hx⟩ := hA hact hp
      have hv10 := valid_reach_valid hv hr1
      have g := (reach_tgrows f RT hv10 hr2 n r).1
      obtain ⟨out, hout, hall⟩ := hx n hn1 hn2
      refine ⟨out, g.icgOutput out hout, fun j hj => ?_⟩
      obtain ⟨v, deals, hl, hvv, hds⟩ := hall j hj
      refine ⟨v, deals, g.rbcOutputs _ _ hl, g.validVotes hvv, fun d hd =>
        ⟨g.dealSet (hds d hd n hn1 hn2), fun n' hn1' hn2' => ?_⟩⟩
      obtain ⟨out', hout', -⟩ := hx n' hn1' hn2'
      exact hB (hact.reach f RT hv hr1) haa n' d hn1' hn2' (by rw [hout']; simp)
        (hds d hd n' hn1' hn2'))
    c10 (phase_recons f RT hfair r)
  have c12 := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s12 => TAct f r s → Proposed f r s →
      ∀ n, n ∈ participants → nodeIsByz n = false → ∃ out,
        (tnode f s12 n r).icgOutput = some out ∧ ∀ j ∈ out, ∃ v deals,
          (tnode f s12 n r).rbcOutputs.lookup j = some (v, deals) ∧
          v ∈ (tnode f s12 n r).validVotes ∧ ∀ d ∈ deals, d ∈ (tnode f s12 n r).dealSet ∧
            (∀ n', n' ∈ participants → nodeIsByz n' = false →
              (n', (d, instFrame r [])) ∈ s12.asks.recons) ∧
            (n, ((d, instFrame r []), Serialize.encodeNat j)) ∈ s12.asks.evalCalls)
    (fun s s11 s12 hv hr1 hr2 hA hB hact hp n hn1 hn2 => by
      have hv11 := valid_reach_valid hv hr1
      have g := (reach_tgrows f RT hv11 hr2 n r).1
      obtain ⟨out, hout, hall⟩ := hA hact hp n hn1 hn2
      refine ⟨out, g.icgOutput out hout, fun j hj => ?_⟩
      obtain ⟨v, deals, hl, hvv, hds⟩ := hall j hj
      refine ⟨v, deals, g.rbcOutputs _ _ hl, g.validVotes hvv, fun d hd =>
        ⟨g.dealSet (hds d hd).1, fun n' hn1' hn2' =>
          asks_recons_mono (asks_reach f hr2) ((hds d hd).2 n' hn1' hn2'), ?_⟩⟩
      exact hB (hact.reach f RT hv hr1) n out j v deals d hn1 hn2 hout hj hl hd
        ((hds d hd).2 n hn1 hn2))
    c11 (phase_callEval f RT hfair r)
  have c12' := bounded_eventual_imp hfair.sgt
    (B := fun s s12 => TAct f r s → Proposed f r s →
      ∀ n, n ∈ participants → nodeIsByz n = false → CanRet f s12 n r)
    (fun s s12 hv hr ⟨_, hQ, hA⟩ hact hp n hn1 hn2 => by
      have hv12 := valid_reach_valid hv hr
      obtain ⟨out, hout, hall⟩ := hA hact hp n hn1 hn2
      refine ⟨out, hout, fun j hj => ?_⟩
      obtain ⟨v, deals, hl, hvv, hds⟩ := hall j hj
      refine ⟨v, deals, hl, hvv, fun d hd => ?_⟩
      obtain ⟨hdn, hrec, hcall⟩ := hds d hd
      refine (tf_evalSet f RT hv12 n d j r).2 (hQ n _ hn1 hn2 hcall ⟨?_, .inr ?_⟩)
      · have hav := (J.troX f).icgM.asks_valid_of_valid hv12
        exact (asks_deliv_deal_valid hav _ _ ((tf_dealSet f RT hv12 n d r).1 hdn)).2.2
      · refine hrecons _ (is_quorum_superset honest_set_quorum fun k hk => ?_)
        obtain ⟨hk1, hk2⟩ := MvaImplWithRbcIcg.mem_honestSet hk
        exact List.mem_map.2 ⟨(k, (d, instFrame r [])),
          List.mem_filter.2 ⟨hrec k hk1 hk2, by simp⟩, rfl⟩)
    (bounded_eventual_with_always hfair.sgt hfair.asksEval c12)
  -- returning
  have c13 := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s13 => TAct f r s → Proposed f r s →
      ∀ n, n ∈ participants → nodeIsByz n = false → (tnode f s13 n r).returned = true)
    (fun s s12 s13 hv hr1 _ hA hB hact hp n hn1 hn2 =>
      hB (hact.reach f RT hv hr1) n hn1 hn2 (hA hact hp n hn1 hn2))
    c12' (phase_return f RT hfair r)
  have e : smallStep + smallStep + bigStep + smallStep + 3 * (bigStep + smallStep) + voteDelay +
      bigStep + smallStep +
      MvaImplWithRbcIcg.icgDelay bigStep smallStep (icgVoteDelay bigStep smallStep voteDelay) +
      bigStep + smallStep + smallStep + smallStep = troDelay bigStep smallStep voteDelay := by
    unfold troDelay
    ring
  rwa [e] at c13

include RT in
/-- Liveness of TRO. Let `mJ` be a segmented trace of `J`, refined by a segmented trace `mX` of
`J.troX f`, itself refined by a segmented trace `mW` of its implementation of ICG, itself refined by
a fair network trace `m`. Assume that, in round `r`, the values validated or proposed by honest
nodes are validated by all honest nodes within `voteDelay`. If every honest node has activated
round `r` and proposed in it, then every honest node outputs in round `r` within
`troDelay bigStep smallStep voteDelay`. -/
theorem tro_liveness (hfair : FairNetworkTrace (J.troX f).icgM m bigStep smallStep)
    {mW : ℕ → List (Dist ((J.troX f).withIcg IndexCoverGather.impl).State)}
    (sgtW : SegmentTrace ((J.troX f).withIcg IndexCoverGather.impl).probSem mW)
    (hrefW : SgtRefinement m mW MvaImplWithRBC.Sim)
    {mX : ℕ → List (Dist (J.troX f).State)} (sgtX : SegmentTrace (J.troX f).probSem mX)
    (hrefX : SgtRefinement mW mX fun sW sX =>
      ∃ σ, MvaImplWithRbcIcg.IcgSim (J := J.troX f) IndexCoverGather.refinement sW sX σ)
    {mJ : ℕ → List (Dist J.State)} (sgtJ : SegmentTrace J.probSem mJ)
    (hrefJ : SgtRefinement mX mJ fun sX sJ => ∃ σ, TroSim RT sX sJ σ)
    (hRT : ∀ st stTro, RT.refine st stTro → DasRoundRefineTro f st stTro)
    (hrecons : ∀ q, IsQuorum q → IsReconsQuorum q) (r : TroId)
    {voteDelay : ℕ} (hvote : BoundedEventual mJ (TroVoteSpread r) voteDelay) :
    BoundedEventual mJ (fun st st' =>
      (∀ n, n ∈ participants → nodeIsByz n = false → (n, r) ∈ st.2.activations) →
      (∀ n, n ∈ participants → nodeIsByz n = false → ∃ v, (n, v) ∈ (st.2.inst r).proposals) →
      ∀ n, n ∈ participants → nodeIsByz n = false → (st'.2.inst r).outputs.lookup n ≠ none)
      (troDelay bigStep smallStep voteDelay) := by
  have hrefX' : SgtRefinement m mX fun s sX =>
      MvaImplWithRbcIcg.RelX s sX ∧ (J.troX f).sem.ValidState sX :=
    sgt_refinement_trans hfair.sgt sgtW sgtX hrefW hrefX
      fun _ st' _ _ _ hv'' h1 h2 => ⟨⟨st', h1, h2⟩, hv''⟩
  have href : SgtRefinement m mJ (RelT f RT) :=
    sgt_refinement_trans hfair.sgt sgtX sgtJ hrefX' hrefJ
      fun _ sX _ _ _ hvJ h1 ⟨σ, h2⟩ => ⟨sX, σ, h1.1, h1.2, hvJ, h2⟩
  have hrefX0 : SgtRefinement m mX MvaImplWithRbcIcg.RelX :=
    sgt_refinement_trans hfair.sgt sgtW sgtX hrefW hrefX fun _ st' _ _ _ _ h1 h2 => ⟨st', h1, h2⟩
  refine bounded_eventual_refine hfair.sgt sgtJ href ?_
    (tro_liveness_net f RT hfair (always_of_sgt_refinement hrefW) sgtX hrefX0 hrecons r
      (phase_tvote f RT hfair sgtJ href hRT hvote))
  intro s s' sJ sJ' _ _ hA _ _ ⟨sX, σ, hc⟩ ⟨sX', σ', hc'⟩ hact hprop n hn1 hn2
  refine ((hRT _ _ (hc'.2.2.2.refine r)).returned n).1 ?_
  rw [← hc'.tnode_eq]
  refine hA (fun k hk1 hk2 => ?_) (fun k hk1 hk2 => ?_) n hn1 hn2
  · rw [hc.xnode_eq]
    exact (hc.2.2.2.actT k r).2 (hact k hk1 hk2)
  · obtain ⟨v, hv⟩ := hprop k hk1 hk2
    rw [hc.tnode_eq, ((hRT _ _ (hc.2.2.2.refine r)).proposal_honest k v
      ((node_is_byz_false k).1 hk2)).2 hv]
    simp

end TroLive

end MvaImplWithRbcTro

/-! ### Partners along executions

The partners of the states of the fair network trace can be chosen along an execution: a partner
of the first state is extended into a partner of the last one, reachable from it. -/

namespace MvaImplWithRBC

variable [ConsensusInputConfig] [ConsensusParticipant] [ConsensusNodeAssump] [ConsensusCommittee]
  [ConsensusAssump] [AsksConfig] {J : MvaImplWithRBC}

/-- A step of `J.withBracha` is simulated by an execution of `J`. -/
theorem sim_step {st st' : J.withBracha.State} {sJ : J.State} (hs : Sim st sJ)
    (hstep : J.withBracha.sem.step st st') : ∃ sJ', J.sem.Reachable sJ sJ' ∧ Sim st' sJ' := by
  cases hstep with
  | @addValidVote nid v _ h1 h2 =>
    refine ⟨J.doAddValidVote nid v sJ, .single (.addValidVote h1 h2), ?_⟩
    refine hs.step_node (J.withBracha.node_eq_of_nodes rfl) (J.base.node_eq_of_nodes rfl) ?_ rfl
      rfl (List.Subset.refl _) rfl hs.asks hs.crh
    change J.addValidVote nid v (J.withBracha.node st nid).1 = _
    rw [hs.node]
  | @propose nid v _ h1 h2 =>
    refine ⟨J.doPropose nid v sJ, .single (.propose h1 h2), ?_⟩
    refine hs.step_node (J.withBracha.node_eq_of_nodes rfl) (J.base.node_eq_of_nodes rfl) ?_ rfl
      rfl (List.Subset.refl _) rfl hs.asks hs.crh
    change J.propose nid v (J.withBracha.node st nid).1 = _
    rw [hs.node]
  | @«return» nid v _ h1 h2 hret =>
    have hret' : J.tryReturn nid (J.node sJ nid) = some v := by
      rw [← hs.node]
      exact hret
    refine ⟨J.doReturn nid sJ, .single (.return h1 h2 hret'), ?_⟩
    refine hs.step_node (J.withBracha.node_eq_of_nodes rfl) (J.base.node_eq_of_nodes rfl) ?_ rfl
      rfl (List.Subset.refl _) rfl hs.asks hs.crh
    change J.markReturned nid (J.withBracha.node st nid).1 = _
    rw [hs.node]
  | ofLocal hl he =>
    obtain ⟨sJ', D_J, hc, hfin, hF⟩ := sim_local hs hl
    obtain ⟨e', he', hse, -⟩ := forall₂_exists_left hF he
    refine ⟨e'.1, ?_, hse⟩
    rcases hfin with rfl | hstep
    · rw [List.mem_singleton.1 he']
      exact detSteps_reach hc
    · exact (detSteps_reach hc).tail (Step.ofLocal hstep he')

theorem sim_reach {st st' : J.withBracha.State} {sJ : J.State} (hs : Sim st sJ)
    (hr : J.withBracha.sem.Reachable st st') : ∃ sJ', J.sem.Reachable sJ sJ' ∧ Sim st' sJ' := by
  induction hr with
  | refl => exact ⟨sJ, .refl, hs⟩
  | tail _ hstep ih =>
    obtain ⟨sJ1, hr1, hs1⟩ := ih
    obtain ⟨sJ2, hr2, hs2⟩ := sim_step hs1 hstep
    exact ⟨sJ2, hr1.trans hr2, hs2⟩

end MvaImplWithRBC

namespace MvaImplWithRbcIcg

variable [ConsensusInputConfig] [ConsensusParticipant] [ConsensusNodeAssump] [ConsensusCommittee]
  [AsksConfig] {J : MvaImplWithRbcIcg} {I : IcgImpl} {RI : IcgRefinement I}

/-- A step of `J.withIcg I` is simulated by an execution of `J`. -/
theorem icgSim_step {st st' : (J.withIcg I).State} {stJ : J.State} {σ : IcgId → I.State}
    (hv : J.sem.ValidState stJ) (h : IcgSim RI st stJ σ) (hstep : (J.withIcg I).sem.step st st') :
    ∃ stJ' σ', J.sem.Reachable stJ stJ' ∧ IcgSim RI st' stJ' σ' := by
  cases hstep with
  | @addValidVote nid v _ h1 h2 =>
    refine ⟨J.doAddValidVote nid v stJ, σ, .single (.addValidVote h1 h2),
      h.jstep (fun n => ?_) rfl h.asks h.crh h.rbc (List.Subset.refl _) rfl⟩
    change (J.withIcg I).base.node ((J.withIcg I).base.doAddValidVote nid v st.1) n =
      (J.base.node (J.base.doAddValidVote nid v stJ.1.1) n, _)
    rw [MvaImpl.node_doAddValidVote, MvaImpl.node_doAddValidVote]
    split_ifs with hn
    · subst hn
      exact Prod.ext (congrArg (J.addValidVote n v) (h.node n)) rfl
    · exact Prod.ext (h.node n) rfl
  | @propose nid v _ h1 h2 =>
    refine ⟨J.doPropose nid v stJ, σ, .single (.propose h1 h2),
      h.jstep (fun n => ?_) rfl h.asks h.crh h.rbc (List.Subset.refl _) rfl⟩
    change (J.withIcg I).base.node ((J.withIcg I).base.doPropose nid v st.1) n =
      (J.base.node (J.base.doPropose nid v stJ.1.1) n, _)
    rw [MvaImpl.node_doPropose, MvaImpl.node_doPropose]
    split_ifs with hn
    · subst hn
      exact Prod.ext (congrArg (J.propose n v) (h.node n)) rfl
    · exact Prod.ext (h.node n) rfl
  | @«return» nid v _ h1 h2 hret =>
    have hret' : J.tryReturn nid (J.node stJ nid) = some v := by
      rw [← h.node]
      exact hret
    refine ⟨J.doReturn nid stJ, σ, .single (.return h1 h2 hret'),
      h.jstep (fun n => ?_) rfl h.asks h.crh h.rbc (List.Subset.refl _) rfl⟩
    change (J.withIcg I).base.node ((J.withIcg I).base.doReturn nid st.1) n =
      (J.base.node (J.base.doReturn nid stJ.1.1) n, _)
    rw [MvaImpl.node_doReturn, MvaImpl.node_doReturn]
    split_ifs with hn
    · subst hn
      exact Prod.ext (congrArg (J.markReturned n) (h.node n)) rfl
    · exact Prod.ext (h.node n) rfl
  | ofLocal hl he =>
    obtain ⟨DJ, hreach, hF⟩ := sim_local h hv hl
    obtain ⟨e', he', ⟨σ', hs⟩, -⟩ := forall₂_exists_left hF he
    exact ⟨e'.1, σ', ProbSemantics.reachable_dist_single_root hreach _ he', hs⟩

theorem icgSim_reach {st st' : (J.withIcg I).State} {stJ : J.State} {σ : IcgId → I.State}
    (hv : J.sem.ValidState stJ) (h : IcgSim RI st stJ σ)
    (hr : (J.withIcg I).sem.Reachable st st') :
    ∃ stJ' σ', J.sem.Reachable stJ stJ' ∧ IcgSim RI st' stJ' σ' := by
  induction hr with
  | refl => exact ⟨stJ, σ, .refl, h⟩
  | tail _ hstep ih =>
    obtain ⟨sJ1, σ1, hr1, hs1⟩ := ih
    obtain ⟨sJ2, σ2, hr2, hs2⟩ := icgSim_step (valid_reach_valid hv hr1) hs1 hstep
    exact ⟨sJ2, σ2, hr1.trans hr2, hs2⟩

end MvaImplWithRbcIcg

namespace MvaImplWithRbcTro

variable [ConsensusInputConfig] [ConsensusParticipant] [ConsensusNodeAssump] [ConsensusCommittee]
  [AsksConfig] [TroConfig] {J : MvaImplWithRbcTro} {T : TroImpl} {RT : TroRefinement T}

/-- A step of `J.withTro T` is simulated by an execution of `J`. -/
theorem troSim_step {st st' : (J.withTro T).State} {stJ : J.State} {σ : TroId → T.State}
    (hv : J.sem.ValidState stJ) (h : TroSim RT st stJ σ) (hstep : (J.withTro T).sem.step st st') :
    ∃ stJ' σ', J.sem.Reachable stJ stJ' ∧ TroSim RT st' stJ' σ' := by
  cases hstep with
  | @addValidVote nid v _ h1 h2 =>
    refine ⟨J.doAddValidVote nid v stJ, σ, .single (.addValidVote h1 h2),
      h.jstep (fun n => ?_) (fun m hm => h.sent m hm) h.crh rfl rfl rfl rfl rfl rfl⟩
    change (J.withTro T).base.node ((J.withTro T).base.doAddValidVote nid v st.1.1) n =
      (J.base.node (J.base.doAddValidVote nid v stJ.1.1) n, _)
    rw [MvaImpl.node_doAddValidVote, MvaImpl.node_doAddValidVote]
    split_ifs with hn
    · subst hn
      exact Prod.ext (congrArg (J.addValidVote n v) (h.node n)) rfl
    · exact Prod.ext (h.node n) rfl
  | @propose nid v _ h1 h2 =>
    refine ⟨J.doPropose nid v stJ, σ, .single (.propose h1 h2),
      h.jstep (fun n => ?_) (fun m hm => h.sent m hm) h.crh rfl rfl rfl rfl rfl rfl⟩
    change (J.withTro T).base.node ((J.withTro T).base.doPropose nid v st.1.1) n =
      (J.base.node (J.base.doPropose nid v stJ.1.1) n, _)
    rw [MvaImpl.node_doPropose, MvaImpl.node_doPropose]
    split_ifs with hn
    · subst hn
      exact Prod.ext (congrArg (J.propose n v) (h.node n)) rfl
    · exact Prod.ext (h.node n) rfl
  | @«return» nid v _ h1 h2 hret =>
    have hret' : J.tryReturn nid (J.node stJ nid) = some v := by
      rw [← h.node]
      exact hret
    refine ⟨J.doReturn nid stJ, σ, .single (.return h1 h2 hret'),
      h.jstep (fun n => ?_) (fun m hm => h.sent m hm) h.crh rfl rfl rfl rfl rfl rfl⟩
    change (J.withTro T).base.node ((J.withTro T).base.doReturn nid st.1.1) n =
      (J.base.node (J.base.doReturn nid stJ.1.1) n, _)
    rw [MvaImpl.node_doReturn, MvaImpl.node_doReturn]
    split_ifs with hn
    · subst hn
      exact Prod.ext (congrArg (J.markReturned n) (h.node n)) rfl
    · exact Prod.ext (h.node n) rfl
  | ofLocal hl he =>
    obtain ⟨DJ0, DJ, hreach, hp, hF⟩ := sim_local h hv hl
    obtain ⟨e', he', ⟨σ', hs⟩, -⟩ := forall₂_exists_left hF he
    exact ⟨e'.1, σ', ProbSemantics.reachable_dist_single_root hreach _ (hp.symm.subset he'), hs⟩

theorem troSim_reach {st st' : (J.withTro T).State} {stJ : J.State} {σ : TroId → T.State}
    (hv : J.sem.ValidState stJ) (h : TroSim RT st stJ σ)
    (hr : (J.withTro T).sem.Reachable st st') :
    ∃ stJ' σ', J.sem.Reachable stJ stJ' ∧ TroSim RT st' stJ' σ' := by
  induction hr with
  | refl => exact ⟨stJ, σ, .refl, h⟩
  | tail _ hstep ih =>
    obtain ⟨sJ1, σ1, hr1, hs1⟩ := ih
    obtain ⟨sJ2, σ2, hr2, hs2⟩ := troSim_step (valid_reach_valid hv hr1) hs1 hstep
    exact ⟨sJ2, σ2, hr1.trans hr2, hs2⟩

open DasRound in
/-- A chain of partners is extended along an execution of the fair network trace. -/
theorem Chain.reach [ConsensusValSerial] [ConsensusAssump] {f : ℕ} [StandardConfig f]
    {RT : TroRefinement (DasRound.impl f)} {st st' : (J.troX f).icgM.State}
    {sX : (J.troX f).State} {sJ : J.State} {σ : TroId → (DasRound.impl f).State}
    (hc : Chain f RT st sX sJ σ) (hr : (J.troX f).icgM.sem.Reachable st st') :
    ∃ sX' sJ' σ', Chain f RT st' sX' sJ' σ' ∧ (J.troX f).sem.Reachable sX sX' ∧
      J.sem.Reachable sJ sJ' := by
  obtain ⟨⟨sW, hS, σI, hI⟩, hvX, hvJ, hT⟩ := hc
  obtain ⟨sW', hrW, hS'⟩ := MvaImplWithRBC.sim_reach hS hr
  obtain ⟨sX', σI', hrX, hI'⟩ := MvaImplWithRbcIcg.icgSim_reach hvX hI hrW
  obtain ⟨sJ', σ', hrJ, hT'⟩ := troSim_reach hvJ hT hrX
  exact ⟨sX', sJ', σ', ⟨⟨sW', hS', σI', hI'⟩, valid_reach_valid hvX hrX,
    valid_reach_valid hvJ hrJ, hT'⟩, hrX, hrJ⟩

end MvaImplWithRbcTro
