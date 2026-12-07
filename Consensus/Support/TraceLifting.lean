import Consensus.Model.SegmentTrace

open Semantics

/-! ### Lifting segmented traces along simulations -/

section SgtLift

variable {A B : Type*} {semA : Semantics A} {semB : Semantics B} {PA : ProbSemantics semA}
  {PB : ProbSemantics semB}

theorem forall₂_flatten {α β : Type*} {R : α → β → Prop} :
    ∀ {L1 : List (List α)} {L2 : List (List β)}, List.Forall₂ (List.Forall₂ R) L1 L2 →
      List.Forall₂ R L1.flatten L2.flatten
  | _, _, .nil => .nil
  | _, _, .cons h hs => by simpa using List.rel_append h (forall₂_flatten hs)

theorem forall₂_of_exists {α β : Type*} {R : α → β → Prop} :
    ∀ l : List α, (∀ a ∈ l, ∃ b, R a b) → ∃ l', List.Forall₂ R l l'
  | [], _ => ⟨[], .nil⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    obtain ⟨l', hl'⟩ := forall₂_of_exists l fun x hx => h x (List.mem_cons_of_mem a hx)
    exact ⟨b :: l', .cons hb hl'⟩

theorem forall₂_mem_right {α β : Type*} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) {b : β} (hb : b ∈ l2) : ∃ a ∈ l1, R a b := by
  induction h with
  | nil => cases hb
  | cons hr _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨a, ha, hab⟩ := ih hb
      exact ⟨a, List.mem_cons_of_mem _ ha, hab⟩

theorem forall₂_mem_left {α β : Type*} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) {a : α} (ha : a ∈ l1) : ∃ b ∈ l2, R a b := by
  induction h with
  | nil => cases ha
  | cons hr _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨b, hb, hab⟩ := ih ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hab⟩

/-- A single transition, as a reachability from a point mass. -/
theorem single_reach {S : Type*} {sem : Semantics S} (P : ProbSemantics sem) {a : S} {d : Dist S}
    (h : P.transition a d) : P.Reachable [(a, 1)] d := by
  have := ProbSemantics.Step.action (P := P) (d := [(a, 1)]) (d1 := []) (d2 := []) (s := (a, 1))
    rfl h
  simpa using Relation.ReflTransGen.single this

/-- Lifting a segmented trace along a forward simulation `G`: if every valid concrete state is
related to a valid abstract state, and every transition of the concrete system is matched from a
related abstract state by a reachable abstract distribution related element by element, then every
segmented trace of the concrete system refines a segmented trace of the abstract system. -/
theorem sgt_lift_initial {mA : ℕ → List (Dist A)} (sgt : SegmentTrace PA mA) (G : A → B → Prop)
    (hinit : ∀ e ∈ (mA 0).flatten, ∃ b, semB.ValidState b ∧ G e.1 b)
    (hsim : ∀ a b da, semA.ValidState a → semB.ValidState b → G a b → PA.transition a da →
      ∃ db, PB.Reachable [(b, 1)] db ∧ List.Forall₂ (fun e e' => G e.1 e'.1 ∧ e.2 = e'.2) da db) :
    ∃ mB : ℕ → List (Dist B), SegmentTrace PB mB ∧
      SgtRefinement mA mB fun a b => G a b ∧ semB.ValidState b := by
  let G' : A → B → Prop := fun a b => G a b ∧ semA.ValidState a ∧ semB.ValidState b
  let Rel : A × ℚ → B × ℚ → Prop := fun e e' => G' e.1 e'.1 ∧ e.2 = e'.2
  have hsim' : ∀ a b da, G' a b → PA.transition a da →
      ∃ db, PB.Reachable [(b, 1)] db ∧ List.Forall₂ Rel da db := by
    rintro a b da ⟨hg, hva, hvb⟩ ht
    obtain ⟨db, hr, hF⟩ := hsim a b da hva hvb hg ht
    refine ⟨db, hr, forall₂_imp_mem hF fun x hx y hy hxy =>
      ⟨⟨hxy.1, ?_, ?_⟩, hxy.2⟩⟩
    · exact valid_reach_valid hva (PA.transition_reachable a da ht x hx)
    · exact ProbSemantics.reachable_dist_state_valid (P := PB)
        (fun z hz => by rw [List.mem_singleton.1 hz]; exact hvb) hr y hy
  -- one time step
  have hstep : ∀ (d : Dist A) (db : Dist B) (d' : List (Dist A)), List.Forall₂ Rel d db →
      ValidTimeStep PA d d' → ∃ db', ValidTimeStep PB db db' ∧
        List.Forall₂ (List.Forall₂ Rel) d' db' := by
    intro d db d' hF hT
    induction hF generalizing d' with
    | nil =>
      cases hT
      exact ⟨[], .nil, .nil⟩
    | cons hr _ ih =>
      cases hT with
      | cons hx hrest =>
        obtain ⟨y, hy, hxy⟩ := ProbSemantics.reachable_sim PA PB G' hsim' hx (.cons hr .nil)
        obtain ⟨ys, hys, hF⟩ := ih _ hrest
        exact ⟨y :: ys, .cons hy hys, .cons hxy hF⟩
  have hinit0 : ∃ y, List.Forall₂ (List.Forall₂ Rel) (mA 0) y := by
    refine forall₂_of_exists _ fun l hl => forall₂_of_exists _ fun e he => ?_
    have hmem : e ∈ (mA 0).flatten := List.mem_flatten.2 ⟨l, hl, he⟩
    have hva := sgt.init_state_valid e hmem
    obtain ⟨b, hvb, hg⟩ := hinit e hmem
    exact ⟨(b, e.2), ⟨hg, hva, hvb⟩, rfl⟩
  have hnext : ∀ k (y : List (Dist B)), List.Forall₂ (List.Forall₂ Rel) (mA k) y →
      ∃ y', ValidTimeStep PB y.flatten y' ∧ List.Forall₂ (List.Forall₂ Rel) (mA (k + 1)) y' :=
    fun k y hy => hstep _ _ _ (forall₂_flatten hy) (sgt.step_valid k)
  -- the abstract trace, built by choice
  let seq : (k : ℕ) → {y : List (Dist B) // List.Forall₂ (List.Forall₂ Rel) (mA k) y} :=
    fun k => Nat.rec
      (motive := fun k => {y : List (Dist B) // List.Forall₂ (List.Forall₂ Rel) (mA k) y})
      ⟨Classical.choose hinit0, Classical.choose_spec hinit0⟩
      (fun k ih => ⟨Classical.choose (hnext k ih.1 ih.2),
        (Classical.choose_spec (hnext k ih.1 ih.2)).2⟩) k
  refine ⟨fun k => (seq k).1, ⟨fun e he => ?_, fun e he => ?_, fun k => ?_⟩, fun k => ?_⟩
  · obtain ⟨a, ha, hr⟩ := forall₂_mem_right (forall₂_flatten (seq 0).2) he
    rw [← hr.2]
    exact sgt.init_prob_valid a ha
  · obtain ⟨a, -, hr⟩ := forall₂_mem_right (forall₂_flatten (seq 0).2) he
    exact hr.1.2.2
  · exact (Classical.choose_spec (hnext k (seq k).1 (seq k).2)).1
  · exact (seq k).2.imp fun _ _ h => h.imp fun _ _ h => ⟨⟨h.1.1, h.1.2.2⟩, h.2⟩

/-- Convenience form when every valid concrete state has an abstract representative. -/
theorem sgt_lift {mA : ℕ → List (Dist A)} (sgt : SegmentTrace PA mA) (G : A → B → Prop)
    (hinit : ∀ a, semA.ValidState a → ∃ b, semB.ValidState b ∧ G a b)
    (hsim : ∀ a b da, semA.ValidState a → semB.ValidState b → G a b → PA.transition a da →
      ∃ db, PB.Reachable [(b, 1)] db ∧ List.Forall₂ (fun e e' => G e.1 e'.1 ∧ e.2 = e'.2) da db) :
    ∃ mB : ℕ → List (Dist B), SegmentTrace PB mB ∧
      SgtRefinement mA mB fun a b => G a b ∧ semB.ValidState b :=
  sgt_lift_initial sgt G (fun e he => hinit e.1 (sgt.init_state_valid e he)) hsim

theorem sgt_refinement_imp {mA : ℕ → List (Dist A)} {mB : ℕ → List (Dist B)}
    {R R' : A → B → Prop} (h : SgtRefinement mA mB R) (himp : ∀ a b, R a b → R' a b) :
    SgtRefinement mA mB R' :=
  fun k => (h k).imp fun _ _ h => h.imp fun _ _ h => ⟨himp _ _ h.1, h.2⟩

end SgtLift
