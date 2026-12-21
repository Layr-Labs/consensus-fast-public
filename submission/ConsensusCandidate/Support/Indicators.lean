import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Indicator-variable mathematics

Port of `lib/Indicators.v`.

An eventual indicator is a rational-valued variable in `[0, 1]` that eventually becomes either
zero or one. `indListAtLeastTTrue t l` combines independent eventual indicators in `l` into the
probability that at least `t` of them become true.

Differences from the Rocq development:
* Rocq's rational setoid equality `==` is ordinary equality on Lean's normalized rationals.
* Rocq's `binomial` is `Nat.choose`, and `Qpower` at a nonnegative integer exponent is `(^)`.
* Rocq's custom `sublist` relation is Mathlib's order-preserving `List.Sublist`.
-/

/-- If the entries of `l` are probabilities, the probability that at least `t` events occur. -/
def indListAtLeastTTrue : ℕ → List ℚ → ℚ
  | 0, _ => 1
  | _ + 1, [] => 0
  | t + 1, q :: l =>
      q * indListAtLeastTTrue t l + (1 - q) * indListAtLeastTTrue (t + 1) l

theorem ind_list_at_least_t_true_cons (t : ℕ) (q : ℚ) (l : List ℚ) :
    indListAtLeastTTrue t (q :: l) =
      q * indListAtLeastTTrue (t - 1) l + (1 - q) * indListAtLeastTTrue t l := by
  cases t <;> simp [indListAtLeastTTrue]

theorem ind_list_at_least_t_true_cons' (t : ℕ) (q : ℚ) (l : List ℚ) :
    indListAtLeastTTrue (t + 1) (q :: l) =
      q * indListAtLeastTTrue t l + (1 - q) * indListAtLeastTTrue (t + 1) l := by
  rfl

theorem ind_list_at_least_t_true_pos (t : ℕ) (l : List ℚ)
    (hl : ∀ q ∈ l, 0 ≤ q ∧ q ≤ 1) :
    0 ≤ indListAtLeastTTrue t l ∧ indListAtLeastTTrue t l ≤ 1 := by
  induction l generalizing t with
  | nil =>
      cases t <;> simp [indListAtLeastTTrue]
  | cons q l ih =>
      have hq := hl q List.mem_cons_self
      have htail : ∀ x ∈ l, 0 ≤ x ∧ x ≤ 1 :=
        fun x hx => hl x (List.mem_cons_of_mem q hx)
      cases t with
      | zero => simp [indListAtLeastTTrue]
      | succ t =>
          have h1 := ih t htail
          have h2 := ih (t + 1) htail
          simp only [indListAtLeastTTrue]
          constructor <;> nlinarith

/-- Requiring more events to occur can only decrease the probability. -/
theorem ind_list_at_least_t_true_mono (t t' : ℕ) (l : List ℚ) (htt' : t ≤ t')
    (hl : ∀ q ∈ l, 0 ≤ q ∧ q ≤ 1) :
    indListAtLeastTTrue t' l ≤ indListAtLeastTTrue t l := by
  induction l generalizing t t' with
  | nil =>
      cases t <;> cases t' <;> simp_all [indListAtLeastTTrue]
  | cons q l ih =>
      have hq := hl q List.mem_cons_self
      have htail : ∀ x ∈ l, 0 ≤ x ∧ x ≤ 1 :=
        fun x hx => hl x (List.mem_cons_of_mem q hx)
      cases t' with
      | zero =>
          have : t = 0 := Nat.eq_zero_of_le_zero htt'
          subst t
          simp [indListAtLeastTTrue]
      | succ t' =>
          cases t with
          | zero =>
              exact (ind_list_at_least_t_true_pos (t' + 1) (q :: l) hl).2
          | succ t =>
              have h1 := ih t t' (Nat.succ_le_succ_iff.mp htt') htail
              have h2 := ih (t + 1) (t' + 1) htt' htail
              simp only [indListAtLeastTTrue]
              nlinarith

/-- Pointwise domination of two equally long lists. -/
inductive IndListDominate : List ℚ → List ℚ → Prop
  | nil : IndListDominate [] []
  | cons {q q' l l'} : q ≤ q' → IndListDominate l l' → IndListDominate (q :: l) (q' :: l')

/-- Increasing each probability increases the probability that at least `t` events occur. -/
theorem ind_list_at_least_t_true_dominate (t : ℕ) (l l' : List ℚ)
    (hl : ∀ q ∈ l, 0 ≤ q ∧ q ≤ 1) (hl' : ∀ q ∈ l', 0 ≤ q ∧ q ≤ 1)
    (hdom : IndListDominate l l') :
    indListAtLeastTTrue t l ≤ indListAtLeastTTrue t l' := by
  induction hdom generalizing t with
  | nil =>
      cases t <;> simp [indListAtLeastTTrue]
  | @cons q q' l l' hqq' hdom ih =>
      have hq := hl q List.mem_cons_self
      have hq' := hl' q' List.mem_cons_self
      have hlTail : ∀ x ∈ l, 0 ≤ x ∧ x ≤ 1 :=
        fun x hx => hl x (List.mem_cons_of_mem q hx)
      have hl'Tail : ∀ x ∈ l', 0 ≤ x ∧ x ≤ 1 :=
        fun x hx => hl' x (List.mem_cons_of_mem q' hx)
      cases t with
      | zero => simp [indListAtLeastTTrue]
      | succ t =>
          have h1 := ih t hlTail hl'Tail
          have h2 := ih (t + 1) hlTail hl'Tail
          have h3 := ind_list_at_least_t_true_mono t (t + 1) l (by omega) hlTail
          simp only [indListAtLeastTTrue]
          nlinarith

/-- `indListAtLeastTTrue` is affine in each list entry. -/
theorem ind_list_at_least_t_true_linear (t : ℕ) (l l' : List ℚ) (q : ℚ) :
    indListAtLeastTTrue t (l ++ [q] ++ l') =
      q * indListAtLeastTTrue (t - 1) (l ++ l') +
        (1 - q) * indListAtLeastTTrue t (l ++ l') := by
  induction l generalizing t with
  | nil =>
      cases t <;> simp [indListAtLeastTTrue]
  | cons a l ih =>
      cases t with
      | zero => simp [indListAtLeastTTrue]
      | succ t =>
          simp only [List.cons_append, indListAtLeastTTrue, Nat.add_sub_cancel]
          rw [ind_list_at_least_t_true_cons, ih t, ih (t + 1)]
          simp only [Nat.add_sub_cancel]
          ring

private theorem ind_list_at_least_t_true_indicator_count (t : ℕ) (l : List ℚ)
    (hl : ∀ q ∈ l, q = 0 ∨ q = 1) :
    indListAtLeastTTrue t l = if t ≤ (l.filter (· = 1)).length then 1 else 0 := by
  induction l generalizing t with
  | nil =>
      cases t <;> simp [indListAtLeastTTrue]
  | cons q l ih =>
      have hq := hl q List.mem_cons_self
      have htail : ∀ x ∈ l, x = 0 ∨ x = 1 :=
        fun x hx => hl x (List.mem_cons_of_mem q hx)
      rcases hq with rfl | rfl
      · cases t <;> simp [indListAtLeastTTrue, ih _ htail]
      · cases t <;> simp [indListAtLeastTTrue, ih _ htail]

/-- On zero-one inputs, `indListAtLeastTTrue` is the indicator of the existence of a sufficiently
long all-one sublist. -/
theorem ind_list_at_least_t_true_indicator (t : ℕ) (l : List ℚ)
    (hl : ∀ q ∈ l, q = 0 ∨ q = 1) :
    (indListAtLeastTTrue t l = 1 ∧
        ∃ l', t ≤ l'.length ∧ List.Sublist l' l ∧ ∀ q ∈ l', q = 1) ∨
      (indListAtLeastTTrue t l = 0 ∧
        ∀ l', t ≤ l'.length → List.Sublist l' l → ¬(∀ q ∈ l', q = 1)) := by
  rw [ind_list_at_least_t_true_indicator_count t l hl]
  by_cases hcount : t ≤ (l.filter (· = 1)).length
  · left
    refine ⟨ite_eq_left hcount, l.filter (· = 1), hcount, List.filter_sublist, ?_⟩
    intro q hq
    exact of_decide_eq_true (List.mem_filter.mp hq).2
  · right
    refine ⟨ite_eq_right hcount, fun l' hlen hsub hall => ?_⟩
    have hfilter : l'.filter (· = 1) = l' := by
      apply List.filter_eq_self.mpr
      intro q hq
      exact decide_eq_true (hall q hq)
    have hfilteredSub := hsub.filter (· = 1)
    have hlength := hfilteredSub.length_le
    rw [hfilter] at hlength
    exact hcount (hlen.trans hlength)

/-- The uniform lower bound, written as one minus successive binomial masses. -/
def indListAtLeastTTrueLowerBound : ℕ → ℕ → ℚ → ℚ
  | 0, _, _ => 1
  | t + 1, n, q =>
      indListAtLeastTTrueLowerBound t n q -
        (n.choose t : ℚ) * (1 - q) ^ (n - t) * q ^ t

theorem ind_list_at_least_t_true_lower_bound_S_t_zero (t : ℕ) (q : ℚ) :
    indListAtLeastTTrueLowerBound (t + 1) 0 q = 0 := by
  induction t with
  | zero => simp [indListAtLeastTTrueLowerBound]
  | succ t ih =>
      rw [show indListAtLeastTTrueLowerBound (t + 2) 0 q =
        indListAtLeastTTrueLowerBound (t + 1) 0 q -
          (Nat.choose 0 (t + 1) : ℚ) * (1 - q) ^ (0 - (t + 1)) * q ^ (t + 1) from rfl, ih,
        Nat.choose_eq_zero_of_lt (Nat.zero_lt_succ t)]
      ring

theorem ind_list_at_least_t_true_lower_bound_shift (t n : ℕ) (q : ℚ) :
    (1 - indListAtLeastTTrueLowerBound (t + 1) n q) * (1 - q) +
        (n.choose (t + 1) : ℚ) * (1 - q) ^ (n - t) * q ^ (t + 1) =
      (1 - indListAtLeastTTrueLowerBound (t + 2) n q) * (1 - q) := by
  by_cases h : n ≤ t
  · have h1 : n < t + 1 := by omega
    simp [indListAtLeastTTrueLowerBound, Nat.choose_eq_zero_of_lt h1]
  · have hexp : n - t = (n - (t + 1)) + 1 := by omega
    simp only [indListAtLeastTTrueLowerBound]
    rw [hexp, pow_succ]
    ring

theorem ind_list_at_least_t_true_lower_bound_S_n (t n : ℕ) (q : ℚ) :
    indListAtLeastTTrueLowerBound t (n + 1) q =
      1 - (1 - indListAtLeastTTrueLowerBound t n q) * (1 - q) -
        (1 - indListAtLeastTTrueLowerBound (t - 1) n q) * q := by
  induction t with
  | zero =>
      simp [indListAtLeastTTrueLowerBound]
  | succ t ih =>
      cases t with
      | zero =>
          simp [indListAtLeastTTrueLowerBound, pow_succ]
      | succ t =>
          have hpow : n + 1 - (t + 1) = n - t := by omega
          calc
            indListAtLeastTTrueLowerBound (t + 2) (n + 1) q =
                (1 - (1 - indListAtLeastTTrueLowerBound (t + 1) n q) * (1 - q) -
                    (1 - indListAtLeastTTrueLowerBound t n q) * q) -
                  (((n.choose t : ℚ) + (n.choose (t + 1) : ℚ)) *
                    (1 - q) ^ (n - t) * q ^ (t + 1)) := by
              rw [show indListAtLeastTTrueLowerBound (t + 2) (n + 1) q =
                indListAtLeastTTrueLowerBound (t + 1) (n + 1) q -
                  ((n + 1).choose (t + 1) : ℚ) *
                    (1 - q) ^ (n + 1 - (t + 1)) * q ^ (t + 1) from rfl]
              rw [ih]
              simp only [Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.cast_add, hpow]
            _ = 1 -
                  ((1 - indListAtLeastTTrueLowerBound (t + 1) n q) * (1 - q) +
                    (n.choose (t + 1) : ℚ) * (1 - q) ^ (n - t) * q ^ (t + 1)) -
                  ((1 - indListAtLeastTTrueLowerBound t n q) * q +
                    (n.choose t : ℚ) * (1 - q) ^ (n - t) * q ^ (t + 1)) := by
              ring
            _ = 1 - (1 - indListAtLeastTTrueLowerBound (t + 2) n q) * (1 - q) -
                  ((1 - indListAtLeastTTrueLowerBound t n q) * q +
                    (n.choose t : ℚ) * (1 - q) ^ (n - t) * q ^ (t + 1)) := by
              rw [ind_list_at_least_t_true_lower_bound_shift t n q]
            _ = 1 - (1 - indListAtLeastTTrueLowerBound (t + 2) n q) * (1 - q) -
                  (1 - indListAtLeastTTrueLowerBound (t + 1) n q) * q := by
              rw [show indListAtLeastTTrueLowerBound (t + 1) n q =
                indListAtLeastTTrueLowerBound t n q -
                  (n.choose t : ℚ) * (1 - q) ^ (n - t) * q ^ t from rfl, pow_succ]
              ring

theorem ind_list_uniform_lower_bound (t n : ℕ) (q : ℚ) :
    indListAtLeastTTrue t (List.replicate n q) =
      indListAtLeastTTrueLowerBound t n q := by
  induction n generalizing t with
  | zero =>
      cases t with
      | zero => rfl
      | succ t =>
          change 0 = indListAtLeastTTrueLowerBound (t + 1) 0 q
          exact (ind_list_at_least_t_true_lower_bound_S_t_zero t q).symm
  | succ n ih =>
      cases t with
      | zero => rfl
      | succ t =>
          simp only [List.replicate_succ, indListAtLeastTTrue]
          rw [ih t, ih (t + 1), ind_list_at_least_t_true_lower_bound_S_n (t + 1) n q]
          simp only [Nat.add_sub_cancel]
          ring

/-- For threshold one, the lower bound is the familiar probability that at least one of `n`
independent events of probability `q` occurs. -/
theorem ind_list_at_least_t_true_lower_bound_one (n : ℕ) (q : ℚ) :
    indListAtLeastTTrueLowerBound 1 n q = 1 - (1 - q) ^ n := by
  simp [indListAtLeastTTrueLowerBound]
