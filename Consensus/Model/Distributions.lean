import Consensus.Model.Semantics
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Probabilistic transition systems

Port of `specs/Distributions.v`.

A probabilistic transition system is represented as a deterministic transition system whose states
are (finite, list-based) distributions over the states of an underlying deterministic system.

Differences from the Rocq development:
* Probabilities are Mathlib's `ℚ`. Unlike Rocq's `Q`, it uses normalized representations, so `Qeq`
  is just `=`. As a result, `dist_eq`, `dist_elem_eq` and their lemmas are omitted (use `=`), and
  so is the third Rocq step constructor `prob_sem_step_equiv`, which would only be a self-loop.
* Helper lemmas that are already in the Lean/Mathlib library (`concat_singleton`,
  `map_eq_singleton`, ...) are omitted.
* `qsum` is `List.sum`, `Forall P l` is `∀ x ∈ l, P x`, and `concat` is `List.flatten`.
* `Probabilistic_Semantics sem prob_sem_transition` bundles the transition relation together with
  its two properties into the structure `ProbSemantics sem`. The Rocq `prob_sem_semantics` is
  `ProbSemantics.toSemantics`, and `reachable (prob_sem_semantics prob_sem)` is `P.Reachable`.
-/

open Semantics

section Lemmas

theorem list_app_split {T : Type*} {l l1 l2 l'1 l'2 : List T} {x : T} :
    l = l1 ++ l2 → l = l'1 ++ x :: l'2 →
    ∃ m, (l1 = l'1 ++ x :: m ∧ l'2 = m ++ l2) ∨ (l2 = m ++ x :: l'2 ∧ l'1 = l1 ++ m) := by
  rintro rfl h
  induction l1 generalizing l'1 with
  | nil => exact ⟨l'1, Or.inr ⟨h, rfl⟩⟩
  | cons a l1 ih =>
    cases l'1 with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨l1, Or.inl ⟨rfl, rfl⟩⟩
    | cons b l'1 =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨m, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := ih h
      · exact ⟨m, Or.inl ⟨by simp [h1], h2⟩⟩
      · exact ⟨m, Or.inr ⟨h1, by simp [h2]⟩⟩

theorem list_concat_split {T : Type*} (l : List (List T)) {l'1 l'2 : List T} {x : T} :
    l.flatten = l'1 ++ x :: l'2 →
    ∃ l1 l2 m1 m2 y, l = l1 ++ y :: l2 ∧ y = m1 ++ x :: m2 ∧
      l'1 = l1.flatten ++ m1 ∧ l'2 = m2 ++ l2.flatten := by
  induction l generalizing l'1 with
  | nil => intro h; simp at h
  | cons a l ih =>
    intro h
    obtain ⟨m, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := list_app_split (l1 := a) (l2 := l.flatten) (by simp) h
    · exact ⟨[], l, l'1, m, a, rfl, h1, by simp, h2⟩
    · obtain ⟨l1, l2, m1, m2, y, rfl, rfl, rfl, rfl⟩ := ih h1
      exact ⟨a :: l1, l2, m1, m2, _, rfl, rfl, by simp [h2], rfl⟩

theorem sum_map_mul_const (l : List ℚ) (r : ℚ) : (l.map fun x => x * r).sum = l.sum * r := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, add_mul]

end Lemmas

/-- A distribution over `State`: a finite list of (state, probability) pairs. -/
abbrev Dist (State : Type*) := List (State × ℚ)

section Distributions

variable {State : Type*}

/-- The probabilities are non-negative and sum to 1. -/
def DistProbValid (d : Dist State) : Prop :=
  (∀ e ∈ d, 0 ≤ e.2) ∧ (d.map Prod.snd).sum = 1

theorem dist_prob_valid_single (s : State) : DistProbValid [(s, (1 : ℚ))] :=
  ⟨by simp, by simp⟩

/-- Changing the states of a distribution (but not the probabilities) preserves validity. -/
theorem dist_prob_valid_map_fst {State' : Type*} (f : State → State') {D : Dist State}
    (h : DistProbValid D) : DistProbValid (D.map fun e => (f e.1, e.2)) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun e he => ?_, ?_⟩
  · obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
    exact h1 e0 he0
  · simpa [Function.comp_def] using h2

/-- Every transition to a single state with probability `1` along a step of `sem` is a valid
probabilistic transition. -/
theorem single_transition_valid {sem : Semantics State} {st st' : State}
    (h : sem.step st st') :
    DistProbValid [(st', (1 : ℚ))] ∧ ∀ e ∈ [(st', (1 : ℚ))], sem.Reachable st e.1 := by
  refine ⟨⟨by simp, by simp⟩, ?_⟩
  simp only [List.mem_singleton, forall_eq]
  exact Relation.ReflTransGen.single h

/-- A probabilistic transition system on top of the deterministic system `sem`.
Each transition takes a state to a valid distribution over states reachable from it. -/
structure ProbSemantics (sem : Semantics State) where
  transition : State → Dist State → Prop
  transition_valid : ∀ st d, transition st d → DistProbValid d
  transition_reachable : ∀ st d, transition st d → ∀ e ∈ d, sem.Reachable st e.1

namespace ProbSemantics

variable {sem : Semantics State} (P : ProbSemantics sem)

/-- One step of the distribution-level transition system. -/
inductive Step : Dist State → Dist State → Prop
  /-- A single state is split into multiple identical states, with probabilities summing to 1.
  This corresponds to the adversary determining its next step probabilistically. -/
  | split {d d1 d2 : Dist State} {s : State × ℚ} {l : List ℚ} :
      d = d1 ++ s :: d2 → (∀ x ∈ l, 0 ≤ x) → l.sum = 1 →
      Step d (d1 ++ (l.map (fun x => (s.1, x * s.2)) ++ d2))
  /-- The adversary takes a step in a single state, and the state branches into multiple states,
  with probabilities summing to 1. -/
  | action {d d1 d2 : Dist State} {s : State × ℚ} {s' : Dist State} :
      d = d1 ++ s :: d2 → P.transition s.1 s' →
      Step d (d1 ++ (s'.map (fun x => (x.1, x.2 * s.2)) ++ d2))
  /-- A distribution is a multiset: its elements may be reordered. -/
  | perm {d d' : Dist State} : d.Perm d' → Step d d'

/-- The distribution-level deterministic transition system (`prob_sem_semantics` in Rocq). -/
abbrev toSemantics : Semantics (Dist State) := ⟨[(sem.init, 1)], P.Step⟩

/-- Reachability between distributions. -/
abbrev Reachable : Dist State → Dist State → Prop := P.toSemantics.Reachable

end ProbSemantics

end Distributions

/-- The distribution `D` of implementation states refines zero or more local steps of a target
probabilistic semantics from `st`: there is a target distribution `D'` reachable from `st`, whose
elements correspond in order to those of `D`, with refined states and equal probabilities.

Unlike the Rocq `tro_impl_refine_l_step` obligation, this definition does not permit an intermediate
permutation: the two distributions are related directly by `List.Forall₂`. -/
def RefinesLocalSteps' {S T : Type*} {sem : Semantics T} (P : ProbSemantics sem)
    (refine : S → T → Prop) (st : T) (D : Dist S) : Prop :=
  ∃ D', P.Reachable [(st, 1)] D' ∧
    List.Forall₂ (fun e e' => refine e.1 e'.1 ∧ e.2 = e'.2) D D'

namespace ProbSemantics

variable {State : Type*} {sem : Semantics State} {P : ProbSemantics sem}

/-! ### Framing: steps can be performed inside a larger distribution -/

theorem step_frame {d d' : Dist State} (A B : Dist State) :
    P.Step d d' → P.Step (A ++ d ++ B) (A ++ d' ++ B) := by
  intro h
  cases h with
  | @split d1 d2 s l h hl hsum =>
    subst h
    simpa using Step.split (P := P) (d1 := A ++ _) (d2 := _ ++ B) (by simp) hl hsum
  | @action d1 d2 s s' h ht =>
    subst h
    simpa using Step.action (P := P) (d1 := A ++ _) (d2 := _ ++ B) (by simp) ht
  | perm hp => exact .perm ((hp.append_left A).append_right B)

theorem reachable_frame {d d' : Dist State} (A B : Dist State) :
    P.Reachable d d' → P.Reachable (A ++ d ++ B) (A ++ d' ++ B) := by
  intro h
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (step_frame A B hs)

theorem reachable_dist_app' (D1 : Dist State) {D2 D2' : Dist State} :
    P.Reachable D2 D2' → P.Reachable (D1 ++ D2) (D1 ++ D2') := by
  simpa using reachable_frame (P := P) D1 []

theorem reachable_dist_app {D1 D1' D2 D2' : Dist State} :
    P.Reachable D1 D1' → P.Reachable D2 D2' → P.Reachable (D1 ++ D2) (D1' ++ D2') := by
  intro h1 h2
  refine Relation.ReflTransGen.trans ?_ (reachable_dist_app' D1' h2)
  simpa using reachable_frame (P := P) [] D2 h1

/-- Every step permutes the distribution, or rewrites a single element `s` of the distribution into
a sub-distribution `t`, where `[s]` steps to `t`. -/
theorem step_decompose {d d' : Dist State} :
    P.Step d d' → d.Perm d' ∨
      ∃ d1 s d2 t, d = d1 ++ s :: d2 ∧ d' = d1 ++ (t ++ d2) ∧ P.Step [s] t := by
  intro h
  refine (?_ : d.Perm d' ∨ _)
  cases h with
  | perm hp => exact .inl hp
  | @split d1 d2 s l h hl hsum =>
    exact .inr ⟨_, _, _, _, h, rfl,
      by simpa using Step.split (P := P) (d1 := []) (d2 := []) rfl hl hsum⟩
  | @action d1 d2 s s' h ht =>
    exact .inr ⟨_, _, _, _, h, rfl,
      by simpa using Step.action (P := P) (d1 := []) (d2 := []) rfl ht⟩

/-! ### Properties of reachable distributions -/

theorem reachable_dist_prob_sum_eq {d d' : Dist State} :
    P.Reachable d d' → (d'.map Prod.snd).sum = (d.map Prod.snd).sum := by
  intro h
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    rw [← ih]
    cases hs with
    | @split d1 d2 s l h hl hsum =>
      subst h
      simp [Function.comp_def, sum_map_mul_const, hsum]
    | @action d1 d2 s s' h ht =>
      subst h
      have hsum := (P.transition_valid _ _ ht).2
      simp [Function.comp_def, List.sum_map_mul_right, hsum]
    | perm hp => exact ((hp.map Prod.snd).sum_eq).symm

theorem reachable_dist_nonneg {d d' : Dist State} :
    (∀ e ∈ d, 0 ≤ e.2) → P.Reachable d d' → ∀ e ∈ d', 0 ≤ e.2 := by
  intro hinit h
  induction h with
  | refl => exact hinit
  | tail _ hs ih =>
    cases hs with
    | @split d1 d2 s l h hl _ =>
      subst h
      have hs : (0 : ℚ) ≤ s.2 := ih s (by simp)
      simp only [List.mem_append, List.mem_cons, List.mem_map] at ih ⊢
      rintro e (he | ⟨x, hx, rfl⟩ | he)
      · exact ih e (Or.inl he)
      · exact mul_nonneg (hl x hx) hs
      · exact ih e (Or.inr (Or.inr he))
    | @action d1 d2 s s' h ht =>
      subst h
      have hs : (0 : ℚ) ≤ s.2 := ih s (by simp)
      have hpos := (P.transition_valid _ _ ht).1
      simp only [List.mem_append, List.mem_cons, List.mem_map] at ih ⊢
      rintro e (he | ⟨x, hx, rfl⟩ | he)
      · exact ih e (Or.inl he)
      · exact mul_nonneg (hpos x hx) hs
      · exact ih e (Or.inr (Or.inr he))
    | perm hp => exact fun e he => ih e (hp.mem_iff.2 he)

theorem reachable_dist_prob_valid {d d' : Dist State} :
    DistProbValid d → P.Reachable d d' → DistProbValid d' := by
  intro ⟨h1, h2⟩ h
  exact ⟨reachable_dist_nonneg h1 h, by rw [reachable_dist_prob_sum_eq h, h2]⟩

theorem reachable_dist_state_valid {d d' : Dist State} :
    (∀ e ∈ d, sem.ValidState e.1) → P.Reachable d d' → ∀ e ∈ d', sem.ValidState e.1 := by
  intro hval h
  induction h with
  | refl => exact hval
  | tail _ hs ih =>
    cases hs with
    | @split d1 d2 s l h _ _ =>
      subst h
      have hs := ih s (by simp)
      simp only [List.mem_append, List.mem_cons, List.mem_map] at ih ⊢
      rintro e (he | ⟨x, _, rfl⟩ | he)
      · exact ih e (Or.inl he)
      · exact hs
      · exact ih e (Or.inr (Or.inr he))
    | @action d1 d2 s s' h ht =>
      subst h
      have hs := ih s (by simp)
      have hreach := P.transition_reachable _ _ ht
      simp only [List.mem_append, List.mem_cons, List.mem_map] at ih ⊢
      rintro e (he | ⟨x, hx, rfl⟩ | he)
      · exact ih e (Or.inl he)
      · exact valid_reach_valid hs (hreach x hx)
      · exact ih e (Or.inr (Or.inr he))
    | perm hp => exact fun e he => ih e (hp.mem_iff.2 he)

theorem reachable_dist_single_root {e : State × ℚ} {d' : Dist State} :
    P.Reachable [e] d' → ∀ e' ∈ d', sem.Reachable e.1 e'.1 := by
  intro h
  induction h with
  | refl => simpa using Relation.ReflTransGen.refl
  | tail _ hs ih =>
    cases hs with
    | @split d1 d2 s l h _ _ =>
      subst h
      have hs := ih s (by simp)
      simp only [List.mem_append, List.mem_cons, List.mem_map] at ih ⊢
      rintro e (he | ⟨x, _, rfl⟩ | he)
      · exact ih e (Or.inl he)
      · exact hs
      · exact ih e (Or.inr (Or.inr he))
    | @action d1 d2 s s' h ht =>
      subst h
      have hs := ih s (by simp)
      have hreach := P.transition_reachable _ _ ht
      simp only [List.mem_append, List.mem_cons, List.mem_map] at ih ⊢
      rintro e (he | ⟨x, hx, rfl⟩ | he)
      · exact ih e (Or.inl he)
      · exact Relation.ReflTransGen.trans hs (hreach x hx)
      · exact ih e (Or.inr (Or.inr he))
    | perm hp => exact fun e he => ih e (hp.mem_iff.2 he)

theorem reachable_dist_nil {d' : Dist State} : P.Reachable [] d' → d' = [] := by
  intro h
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    subst ih
    rcases step_decompose hs with hp | ⟨d1, _, _, _, h, -⟩
    · exact (List.Perm.nil_eq hp).symm
    · simp at h

/-- A reachable distribution is, up to permutation, the concatenation of distributions reachable
from the individual elements. -/
theorem reachable_dist_split {d d' : Dist State} :
    P.Reachable d d' →
    ∃ D : List ((State × ℚ) × Dist State),
      d = D.map Prod.fst ∧ d'.Perm (D.map Prod.snd).flatten ∧ ∀ x ∈ D, P.Reachable [x.1] x.2 := by
  intro h
  induction h with
  | refl =>
    refine ⟨d.map fun x => (x, [x]), by simp [Function.comp_def], ?_, fun x hx => ?_⟩
    · simp [Function.comp_def, ← List.flatMap_def]
    · obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
      exact .refl
  | tail _ hs ih =>
    obtain ⟨D, hD1, hD2, hD3⟩ := ih
    rcases step_decompose hs with hp | ⟨d1, s, d2, t, rfl, rfl, hst⟩
    · exact ⟨D, hD1, hp.symm.trans hD2, hD3⟩
    -- the element `s` is in the block of some element `p` of `D`
    obtain ⟨blk, hblk, hsb⟩ := List.mem_flatten.1 (hD2.subset (by simp : s ∈ d1 ++ s :: d2))
    obtain ⟨p, hpD, rfl⟩ := List.mem_map.1 hblk
    obtain ⟨D1, D2, rfl⟩ := List.append_of_mem hpD
    obtain ⟨m1, m2, hm⟩ := List.append_of_mem hsb
    refine ⟨D1 ++ (p.1, m1 ++ (t ++ m2)) :: D2, by simp [hD1], ?_, ?_⟩
    · set F1 := (D1.map Prod.snd).flatten
      set F2 := (D2.map Prod.snd).flatten
      have hD2' : (d1 ++ s :: d2).Perm ((F1 ++ m1) ++ s :: (m2 ++ F2)) := by
        simpa [F1, F2, hm] using hD2
      have h3 : (d1 ++ d2).Perm ((F1 ++ m1) ++ (m2 ++ F2)) :=
        (List.perm_middle.symm.trans (hD2'.trans List.perm_middle)).cons_inv
      have e : ((D1 ++ (p.1, m1 ++ (t ++ m2)) :: D2).map Prod.snd).flatten =
          (F1 ++ m1) ++ (t ++ (m2 ++ F2)) := by simp [F1, F2]
      rw [e]
      have hl : (d1 ++ (t ++ d2)).Perm (t ++ (d1 ++ d2)) := by
        have := (List.perm_append_comm (l₁ := d1) (l₂ := t)).append_right d2
        simpa only [List.append_assoc] using this
      have hr : ((F1 ++ m1) ++ (t ++ (m2 ++ F2))).Perm (t ++ ((F1 ++ m1) ++ (m2 ++ F2))) := by
        have := (List.perm_append_comm (l₁ := F1 ++ m1) (l₂ := t)).append_right (m2 ++ F2)
        simpa only [List.append_assoc] using this
      exact hl.trans ((h3.append_left t).trans hr.symm)
    · simp only [List.mem_append, List.mem_cons] at hD3 ⊢
      rintro x (hx | rfl | hx)
      · exact hD3 x (Or.inl hx)
      · refine Relation.ReflTransGen.trans (hm ▸ hD3 p (Or.inr (Or.inl rfl))) ?_
        have := reachable_frame (P := P) m1 m2 (Relation.ReflTransGen.single hst)
        simpa using this
      · exact hD3 x (Or.inr (Or.inr hx))

theorem reachable_dist_concat (D : List (Dist State × Dist State)) :
    (∀ x ∈ D, P.Reachable x.1 x.2) →
    P.Reachable (D.map Prod.fst).flatten (D.map Prod.snd).flatten := by
  induction D with
  | nil => intro; exact .refl
  | cons x D ih =>
    intro h
    simp only [List.map_cons, List.flatten_cons]
    exact reachable_dist_app (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem reachable_dist_scaling {d d' : Dist State} (q : ℚ) :
    P.Reachable d d' →
    P.Reachable (d.map fun x => (x.1, x.2 * q)) (d'.map fun x => (x.1, x.2 * q)) := by
  intro h
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    refine ih.tail ?_
    cases hs with
    | @split d1 d2 s l h hl hsum =>
      subst h
      have := Step.split (P := P) (d1 := d1.map fun x => (x.1, x.2 * q))
        (d2 := d2.map fun x => (x.1, x.2 * q))
        (s := (s.1, s.2 * q)) rfl hl hsum
      simpa [Function.comp_def, mul_assoc] using this
    | @action d1 d2 s s' h ht =>
      subst h
      have := Step.action (P := P) (d1 := d1.map fun x => (x.1, x.2 * q))
        (d2 := d2.map fun x => (x.1, x.2 * q))
        (s := (s.1, s.2 * q)) rfl ht
      simpa [Function.comp_def, mul_assoc] using this
    | perm hp => exact .perm (hp.map _)

/-! ### Submartingales

A submartingale is a state function whose expectation never decreases. This means that if
`s → D` is a probabilistic action step, then `f s ≤ E_D[f]`. If `f` is a submartingale and
`D →* D'`, then `E_D[f] ≤ E_D'[f]`. We prove two versions: in the first the inequality holds for
every `s`, in the second only for valid `s`. -/

private theorem expectation_step_le (f : State → ℚ) {d d' : Dist State}
    (hsm : ∀ s ∈ d, ∀ st', P.transition s.1 st' →
      f s.1 * s.2 ≤ (st'.map fun e => f e.1 * (e.2 * s.2)).sum) :
    P.Step d d' →
    (d.map fun e => f e.1 * e.2).sum ≤ (d'.map fun e => f e.1 * e.2).sum := by
  intro hs
  cases hs with
  | @split d1 d2 s l h hl hsum =>
    subst h
    have : ∀ x, f s.1 * (x * s.2) = x * (f s.1 * s.2) := fun x => by ring
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, List.map_map,
      Function.comp_def, this, sum_map_mul_const, hsum, one_mul, le_refl]
  | @action d1 d2 s s' h ht =>
    subst h
    have := hsm s (by simp) _ ht
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, List.map_map,
      Function.comp_def]
    linarith
  | perm hp => exact le_of_eq (hp.map _).sum_eq

theorem reachable_dist_submartingale_mono (f : State → ℚ) {D D' : Dist State} :
    (∀ st st', P.transition st st' → f st ≤ (st'.map fun e => f e.1 * e.2).sum) →
    (∀ e ∈ D, 0 ≤ e.2) →
    P.Reachable D D' →
    (D.map fun e => f e.1 * e.2).sum ≤ (D'.map fun e => f e.1 * e.2).sum := by
  intro hsm hpos h
  induction h with
  | refl => exact le_refl _
  | @tail b c hreach hs ih =>
    refine ih.trans (expectation_step_le f ?_ hs)
    intro s hs st' ht
    have hs2 := reachable_dist_nonneg hpos hreach s hs
    have : (st'.map fun e => f e.1 * (e.2 * s.2)).sum =
        (st'.map fun e => f e.1 * e.2).sum * s.2 := by
      rw [← List.sum_map_mul_right]; congr 1; simp [mul_assoc]
    rw [this, mul_comm (f _)]
    nlinarith [hsm _ _ ht]

theorem reachable_dist_submartingale_mono' (f : State → ℚ) {D D' : Dist State} :
    (∀ st st', sem.ValidState st → P.transition st st' →
      f st ≤ (st'.map fun e => f e.1 * e.2).sum) →
    (∀ e ∈ D, 0 ≤ e.2) →
    (∀ e ∈ D, sem.ValidState e.1) →
    P.Reachable D D' →
    (D.map fun e => f e.1 * e.2).sum ≤ (D'.map fun e => f e.1 * e.2).sum := by
  intro hsm hpos hval h
  induction h with
  | refl => exact le_refl _
  | @tail b c hreach hs ih =>
    refine ih.trans (expectation_step_le f ?_ hs)
    intro s hs st' ht
    have hs2 := reachable_dist_nonneg hpos hreach s hs
    have hsv := reachable_dist_state_valid hval hreach s hs
    have : (st'.map fun e => f e.1 * (e.2 * s.2)).sum =
        (st'.map fun e => f e.1 * e.2).sum * s.2 := by
      rw [← List.sum_map_mul_right]; congr 1; simp [mul_assoc]
    rw [this, mul_comm (f _)]
    nlinarith [hsm _ _ hsv ht]

/-! ### Subsystems

In many cases a transition system is embedded into a larger transition system. If every
probabilistic step of the larger system respects the rules of the smaller system, then
probabilistic transitions of the larger system are also transitions of the smaller system. -/

variable {State' : Type*} {sem' : Semantics State'} {P' : ProbSemantics sem'}

private theorem step_subsystem (f : State → State') {d d' : Dist State}
    (hsub : ∀ s ∈ d, ∀ st', P.transition s.1 st' →
      P'.Reachable [(f s.1, 1)] (st'.map fun s => (f s.1, s.2))) :
    P.Step d d' →
    P'.Reachable (d.map fun s => (f s.1, s.2)) (d'.map fun s => (f s.1, s.2)) := by
  intro hs
  cases hs with
  | @split d1 d2 s l h hl hsum =>
    subst h
    refine Relation.ReflTransGen.single ?_
    have := Step.split (P := P') (d1 := d1.map fun s => (f s.1, s.2))
      (d2 := d2.map fun s => (f s.1, s.2)) (s := (f s.1, s.2)) rfl hl hsum
    simpa [Function.comp_def] using this
  | @action d1 d2 s s' h ht =>
    subst h
    have := reachable_frame (d1.map fun s => (f s.1, s.2)) (d2.map fun s => (f s.1, s.2))
      (reachable_dist_scaling s.2 (hsub s (by simp) _ ht))
    simpa [Function.comp_def] using this
  | perm hp => exact .single (.perm (hp.map _))

theorem reachable_dist_subsystem (f : State → State')
    (subsys_reachable : ∀ st st', P.transition st st' →
      P'.Reachable [(f st, 1)] (st'.map fun s => (f s.1, s.2))) {d d' : Dist State} :
    P.Reachable d d' →
    P'.Reachable (d.map fun s => (f s.1, s.2)) (d'.map fun s => (f s.1, s.2)) := by
  intro h
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.trans (step_subsystem f (fun _ _ _ ht => subsys_reachable _ _ ht) hs)

theorem reachable_dist_subsystem' (f : State → State')
    (subsys_reachable : ∀ st st', sem.ValidState st → P.transition st st' →
      P'.Reachable [(f st, 1)] (st'.map fun s => (f s.1, s.2))) {d d' : Dist State} :
    (∀ e ∈ d, sem.ValidState e.1) →
    P.Reachable d d' →
    P'.Reachable (d.map fun s => (f s.1, s.2)) (d'.map fun s => (f s.1, s.2)) := by
  intro hval h
  induction h with
  | refl => exact .refl
  | @tail b c hreach hs ih =>
    refine ih.trans (step_subsystem f ?_ hs)
    intro s hs st' ht
    exact subsys_reachable _ _ (reachable_dist_state_valid hval hreach s hs) ht

end ProbSemantics

/-! ### Simulations between probabilistic systems -/

section Simulation

variable {A B : Type*} {semA : Semantics A} {semB : Semantics B}

theorem forall₂_append_cons_inv {α β : Type*} {R : α → β → Prop} {l1 l2 : List α} {a : α}
    {lb : List β} (h : List.Forall₂ R (l1 ++ a :: l2) lb) :
    ∃ m1 b m2, lb = m1 ++ b :: m2 ∧ List.Forall₂ R l1 m1 ∧ R a b ∧ List.Forall₂ R l2 m2 := by
  induction l1 generalizing lb with
  | nil =>
    cases h with
    | cons hab hrest => exact ⟨[], _, _, rfl, .nil, hab, hrest⟩
  | cons x l1 ih =>
    cases h with
    | cons hxy hrest =>
      obtain ⟨m1, b, m2, rfl, h1, h2, h3⟩ := ih hrest
      exact ⟨_ :: m1, b, m2, rfl, .cons hxy h1, h2, h3⟩

theorem forall₂_append' {α β : Type*} {R : α → β → Prop} {l1 l2 : List α} {m1 m2 : List β}
    (h1 : List.Forall₂ R l1 m1) (h2 : List.Forall₂ R l2 m2) :
    List.Forall₂ R (l1 ++ l2) (m1 ++ m2) := by
  induction h1 with
  | nil => exact h2
  | cons hab _ ih => exact .cons hab ih

theorem forall₂_scale {G : A → B → Prop} {da : Dist A} {db : Dist B} (q q' : ℚ) (hq : q = q')
    (h : List.Forall₂ (fun e e' => G e.1 e'.1 ∧ e.2 = e'.2) da db) :
    List.Forall₂ (fun e e' => G e.1 e'.1 ∧ e.2 = e'.2) (da.map fun x => (x.1, x.2 * q))
      (db.map fun x => (x.1, x.2 * q')) := by
  subst hq
  induction h with
  | nil => exact .nil
  | cons hab _ ih => exact .cons ⟨hab.1, by simp [hab.2]⟩ ih

/-- `Forall₂` can be transported along a permutation of its left list. -/
theorem forall₂_perm_left {α β : Type*} {R : α → β → Prop} {l1 l1' : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) (hp : l1.Perm l1') :
    ∃ l2', l2.Perm l2' ∧ List.Forall₂ R l1' l2' := by
  induction hp generalizing l2 with
  | nil => exact ⟨l2, .refl _, h⟩
  | cons x _ ih =>
    cases h with
    | cons hxy hrest =>
      obtain ⟨l2', hp', hr'⟩ := ih hrest
      exact ⟨_, hp'.cons _, .cons hxy hr'⟩
  | swap x y l =>
    cases h with
    | cons hy hrest =>
      cases hrest with
      | cons hx hrest' => exact ⟨_, .swap _ _ _, .cons hx (.cons hy hrest')⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨m1, hp1, h1⟩ := ih1 h
    obtain ⟨m2, hp2, h2⟩ := ih2 h1
    exact ⟨m2, hp1.trans hp2, h2⟩

/-- Forward simulation: if every transition of `PA` from `a` is matched, from any `b` related to
`a` by `G`, by a distribution reachable in `PB` and related elementwise (with equal probabilities),
then so is every distribution reachable in `PA`. -/
theorem ProbSemantics.reachable_sim (PA : ProbSemantics semA) (PB : ProbSemantics semB)
    (G : A → B → Prop)
    (h : ∀ a b da, G a b → PA.transition a da → ∃ db, PB.Reachable [(b, 1)] db ∧
      List.Forall₂ (fun e e' => G e.1 e'.1 ∧ e.2 = e'.2) da db)
    {da da' : Dist A} (hr : PA.Reachable da da') {db : Dist B}
    (hrel : List.Forall₂ (fun e e' => G e.1 e'.1 ∧ e.2 = e'.2) da db) :
    ∃ db', PB.Reachable db db' ∧ List.Forall₂ (fun e e' => G e.1 e'.1 ∧ e.2 = e'.2) da' db' := by
  induction hr with
  | refl => exact ⟨db, .refl, hrel⟩
  | tail _ hstep ih =>
    obtain ⟨db1, hr1, hrel1⟩ := ih
    cases hstep with
    | @split d1 d2 s l hd hl hsum =>
      subst hd
      obtain ⟨m1, t, m2, rfl, h1, ht, h2⟩ := forall₂_append_cons_inv hrel1
      refine ⟨m1 ++ (l.map (fun x => (t.1, x * t.2)) ++ m2),
        hr1.tail (ProbSemantics.Step.split rfl hl hsum), ?_⟩
      refine forall₂_append' h1 (forall₂_append' ?_ h2)
      clear hl hsum hr1
      induction l with
      | nil => exact .nil
      | cons x l ih => exact .cons ⟨ht.1, by simp [ht.2]⟩ ih
    | @action d1 d2 s s' hd htr =>
      subst hd
      obtain ⟨m1, t, m2, rfl, h1, ht, h2⟩ := forall₂_append_cons_inv hrel1
      obtain ⟨dbs, hrs, hrels⟩ := h s.1 t.1 s' ht.1 htr
      refine ⟨m1 ++ (dbs.map (fun x => (x.1, x.2 * t.2)) ++ m2), hr1.trans ?_, ?_⟩
      · have hsc := PB.reachable_dist_scaling t.2 hrs
        simp only [List.map_cons, List.map_nil, one_mul] at hsc
        simpa using PB.reachable_frame m1 m2 hsc
      · exact forall₂_append' h1 (forall₂_append' (forall₂_scale _ _ ht.2 hrels) h2)
    | perm hp =>
      obtain ⟨db', hp', hrel'⟩ := forall₂_perm_left hrel1 hp
      exact ⟨db', hr1.tail (.perm hp'), hrel'⟩

/-- Point-mass chains can be run independently on every element of a distribution. -/
theorem ProbSemantics.reachable_pointwise (P : ProbSemantics semB) {α : Type*} (f : α → B)
    (Q : α → B → Prop) (L : Dist α)
    (h : ∀ e ∈ L, ∃ y, P.Reachable [(f e.1, 1)] [(y, 1)] ∧ Q e.1 y) :
    ∃ db, P.Reachable (L.map fun e => (f e.1, e.2)) db ∧
      List.Forall₂ (fun e y => Q e.1 y.1 ∧ e.2 = y.2) L db := by
  induction L with
  | nil => exact ⟨[], .refl, .nil⟩
  | cons e L ih =>
    obtain ⟨y, hy, hq⟩ := h e List.mem_cons_self
    obtain ⟨db, hdb, hrel⟩ := ih fun e' he' => h e' (List.mem_cons_of_mem _ he')
    refine ⟨(y, e.2) :: db, ?_, .cons ⟨hq, rfl⟩ hrel⟩
    have hsc := P.reachable_dist_scaling e.2 hy
    simp only [List.map_cons, List.map_nil, one_mul] at hsc
    simpa using P.reachable_dist_app (D1 := [(f e.1, e.2)]) hsc hdb

theorem forall₂_imp_mem {α β : Type*} {R S : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) (himp : ∀ a ∈ l1, ∀ b ∈ l2, R a b → S a b) :
    List.Forall₂ S l1 l2 := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih =>
    exact .cons (himp _ List.mem_cons_self _ List.mem_cons_self hab)
      (ih fun a ha b hb => himp a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))

/-- For a probabilistic semantics whose transitions all have a single outcome (with probability
`1`), the distributions reachable from a point mass are the valid distributions over states
reachable from it. -/
theorem ProbSemantics.reachable_single_iff (P : ProbSemantics semB)
    (h1 : ∀ s d, P.transition s d → ∃ s', d = [(s', 1)]) (a : B) (D : Dist B) :
    P.Reachable [(a, 1)] D ↔ DistProbValid D ∧ ∀ e ∈ D, P.Reachable [(a, 1)] [(e.1, 1)] := by
  constructor
  · intro hr
    refine ⟨P.reachable_dist_prob_valid (dist_prob_valid_single a) hr, ?_⟩
    induction hr with
    | refl => simp only [List.mem_singleton]; rintro e rfl; exact .refl
    | tail _ hs ih =>
      cases hs with
      | @split d1 d2 s l hd _ _ =>
        subst hd
        intro e he
        simp only [List.mem_append, List.mem_map] at he
        rcases he with he | ⟨x, -, rfl⟩ | he
        · exact ih e (by simp [he])
        · exact ih s (by simp)
        · exact ih e (by simp [he])
      | @action d1 d2 s s' hd ht =>
        subst hd
        obtain ⟨y, rfl⟩ := h1 _ _ ht
        intro e he
        simp only [List.mem_append, List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false] at he
        rcases he with he | rfl | he
        · exact ih e (by simp [he])
        · have hstep := ProbSemantics.Step.action (P := P) (d := [(s.1, 1)]) (d1 := [])
            (d2 := []) (s := (s.1, 1)) rfl ht
          exact (ih s (by simp)).tail (by simpa using hstep)
        · exact ih e (by simp [he])
      | perm hp => exact fun e he => ih e (hp.mem_iff.2 he)
  · rintro ⟨⟨hnn, hsum⟩, hr⟩
    have hsplit := ProbSemantics.Step.split (P := P) (d := [(a, 1)]) (d1 := []) (d2 := [])
      (s := (a, 1)) (l := D.map Prod.snd) rfl
      (fun x hx => by obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx; exact hnn e he) hsum
    obtain ⟨db, hdb, hF⟩ := P.reachable_pointwise (fun _ => a) (fun x y => y = x) D
      fun e he => ⟨e.1, hr e he, rfl⟩
    have heq : db = D := by
      clear hdb hnn hsum hr hsplit
      induction hF with
      | nil => rfl
      | cons hab _ ih =>
        rw [ih]
        congr 1
        exact Prod.ext hab.1 hab.2.symm
    rw [← heq]
    refine (Relation.ReflTransGen.single hsplit).trans ?_
    simpa [Function.comp_def] using hdb

/-- For a probabilistic semantics whose transitions all have a single outcome, the distributions
reachable from a point mass are closed under permutation. -/
theorem ProbSemantics.reachable_perm (P : ProbSemantics semB)
    (h1 : ∀ s d, P.transition s d → ∃ s', d = [(s', 1)]) {a : B} {D D' : Dist B}
    (hr : P.Reachable [(a, 1)] D) (hp : D.Perm D') : P.Reachable [(a, 1)] D' := by
  rw [P.reachable_single_iff h1] at hr ⊢
  obtain ⟨⟨hnn, hsum⟩, hall⟩ := hr
  exact ⟨⟨fun e he => hnn e (hp.mem_iff.2 he), by rw [← (hp.map Prod.snd).sum_eq]; exact hsum⟩,
    fun e he => hall e (hp.mem_iff.2 he)⟩

end Simulation
