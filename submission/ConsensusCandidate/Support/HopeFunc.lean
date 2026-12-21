import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The TRO hope function

Port of `specs/TROHopeFunc.v`.

Differences from the Rocq development:
* Rocq's `qsum (map ... (list_between_m_n (S l) N))` is represented by a `Finset.Ico` sum.
* Rocq's `telescoping_sum` is replaced by private telescoping helpers proved from Mathlib's
  finite-interval decomposition identities.
* Rocq's `Qpower_le_compat_*` helper lemmas are replaced by Mathlib's `pow_le_pow_left₀`,
  `pow_le_pow_of_le_one`, `pow_le_one₀`, and standard monotonicity lemmas for powers.
* Rocq's `Q_of_nat_*` helper lemmas are replaced by `Nat.cast_*` lemmas and `exact_mod_cast`.
-/

open scoped BigOperators

def hopeG (N k1 k2 l : ℕ) : ℚ :=
  (k1 : ℚ) * ∑ i ∈ Finset.Ico (l + 1) N,
    (1 / (N : ℚ)) * ((i : ℚ) / (N : ℚ)) ^ (k1 + k2 - 1)

def hopeH (N k1 k2 l : ℕ) : ℚ :=
  hopeG N k1 k2 l + ((l : ℚ) / (N : ℚ)) ^ (k1 + k2)

theorem qsc_hope_g_pos (N k1 k2 l : ℕ) : 0 ≤ hopeG N k1 k2 l := by
  unfold hopeG
  positivity

theorem qsc_hope_g_le_h (N k1 k2 l : ℕ) : hopeG N k1 k2 l ≤ hopeH N k1 k2 l := by
  unfold hopeH
  apply le_add_of_nonneg_right
  exact pow_nonneg (div_nonneg (by positivity) (by positivity)) _

theorem qsc_hope_h_pos (N k1 k2 l : ℕ) : 0 ≤ hopeH N k1 k2 l :=
  (qsc_hope_g_pos N k1 k2 l).trans (qsc_hope_g_le_h N k1 k2 l)

private theorem sum_Ico_succ_sub (f : ℕ → ℚ) {a b : ℕ} (hab : a ≤ b) :
    (∑ i ∈ Finset.Ico a b, (f (i + 1) - f i)) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ih]
    ring

private theorem sum_Ico_sub_pred (f : ℕ → ℚ) {a b : ℕ} (hab : a < b) :
    (∑ i ∈ Finset.Ico (a + 1) b, (f i - f (i - 1))) = f (b - 1) - f a := by
  have hb : 1 ≤ b := by omega
  rw [← Nat.sub_add_cancel hb]
  rw [← Finset.sum_Ico_add (fun i => f i - f (i - 1)) a (b - 1) 1]
  simp only [Nat.one_add]
  exact sum_Ico_succ_sub f (Nat.le_sub_one_of_lt hab)

private theorem pow_step_lower (a b : ℚ) (n : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (n : ℚ) * a ^ (n - 1) * b ≤ (a + b) ^ n - a ^ n := by
  have h := pow_add_mul_le_add_pow (a := a) (b := b) ha (by positivity) n
  linarith

private theorem pow_step_upper (a b : ℚ) (n : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ n - a ^ n ≤ (n : ℚ) * (a + b) ^ (n - 1) * b := by
  have h := pow_add_mul_le_add_pow (a := a + b) (b := -b) (by positivity) (by nlinarith) n
  simp only [add_neg_cancel_right] at h
  nlinarith

theorem qsc_hope_g_upper_bound (N k1 k2 l : ℕ)
    (hN : 1 ≤ N) (hk : 1 ≤ k1 + k2) (hl : l < N) :
    hopeG N k1 k2 l ≤
      (k1 : ℚ) * (1 - (((l + 1 : ℕ) : ℚ) / (N : ℚ)) ^ (k1 + k2)) /
        (k1 + k2 : ℚ) := by
  have hNq : (0 : ℚ) < N := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hkq : (0 : ℚ) < k1 + k2 := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  unfold hopeG
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    (∑ i ∈ Finset.Ico (l + 1) N,
        (1 / (N : ℚ)) * ((i : ℚ) / (N : ℚ)) ^ (k1 + k2 - 1)) ≤
        ∑ i ∈ Finset.Ico (l + 1) N,
          ((((i + 1 : ℕ) : ℚ) / (N : ℚ)) ^ (k1 + k2) -
            ((i : ℚ) / (N : ℚ)) ^ (k1 + k2)) / (k1 + k2 : ℚ) := by
      gcongr with i hi
      apply (le_div_iff₀ hkq).2
      have hadd : (i : ℚ) / (N : ℚ) + 1 / (N : ℚ) =
          ((i + 1 : ℕ) : ℚ) / (N : ℚ) := by
        push_cast
        field_simp
      have hdiff := pow_step_lower ((i : ℚ) / (N : ℚ)) (1 / (N : ℚ))
        (k1 + k2) (div_nonneg (by positivity) hNq.le) (one_div_nonneg.mpr hNq.le)
      rw [hadd] at hdiff
      push_cast at hdiff ⊢
      nlinarith [hdiff]
    _ = (1 - (((l + 1 : ℕ) : ℚ) / (N : ℚ)) ^ (k1 + k2)) /
        (k1 + k2 : ℚ) := by
      rw [← Finset.sum_div]
      rw [sum_Ico_succ_sub (fun i => ((i : ℚ) / (N : ℚ)) ^ (k1 + k2))
        (Nat.succ_le_iff.mpr hl)]
      have hNN : (N : ℚ) / (N : ℚ) = 1 := div_self hNq.ne'
      rw [hNN, one_pow]

theorem qsc_hope_g_lower_bound (N k1 k2 l : ℕ)
    (hN : 1 ≤ N) (hk : 1 ≤ k1 + k2) (hl : l < N) :
    (k1 : ℚ) *
        ((((N - 1 : ℕ) : ℚ) / (N : ℚ)) ^ (k1 + k2) -
          ((l : ℚ) / (N : ℚ)) ^ (k1 + k2)) /
      (k1 + k2 : ℚ) ≤ hopeG N k1 k2 l := by
  have hNq : (0 : ℚ) < N := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hkq : (0 : ℚ) < k1 + k2 := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  unfold hopeG
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    ((((N - 1 : ℕ) : ℚ) / (N : ℚ)) ^ (k1 + k2) -
        ((l : ℚ) / (N : ℚ)) ^ (k1 + k2)) / (k1 + k2 : ℚ) =
        ∑ i ∈ Finset.Ico (l + 1) N,
          (((i : ℚ) / (N : ℚ)) ^ (k1 + k2) -
            (((i - 1 : ℕ) : ℚ) / (N : ℚ)) ^ (k1 + k2)) / (k1 + k2 : ℚ) := by
      rw [← Finset.sum_div]
      rw [sum_Ico_sub_pred (fun i => ((i : ℚ) / (N : ℚ)) ^ (k1 + k2)) hl]
    _ ≤ ∑ i ∈ Finset.Ico (l + 1) N,
        (1 / (N : ℚ)) * ((i : ℚ) / (N : ℚ)) ^ (k1 + k2 - 1) := by
      gcongr with i hi
      apply (div_le_iff₀ hkq).2
      have hiLow : l + 1 ≤ i := (Finset.mem_Ico.mp hi).1
      have hi1 : 1 ≤ i := le_trans (Nat.succ_le_succ (Nat.zero_le l)) hiLow
      have hadd : (((i - 1 : ℕ) : ℚ) / (N : ℚ)) + 1 / (N : ℚ) =
          (i : ℚ) / (N : ℚ) := by
        rw [Nat.cast_sub hi1]
        push_cast
        field_simp
        ring
      have hdiff := pow_step_upper (((i - 1 : ℕ) : ℚ) / (N : ℚ)) (1 / (N : ℚ))
        (k1 + k2) (div_nonneg (by positivity) hNq.le) (one_div_nonneg.mpr hNq.le)
      rw [hadd] at hdiff
      push_cast at hdiff ⊢
      nlinarith [hdiff]

theorem qsc_hope_g_le_1 (N k1 k2 l : ℕ)
    (hN : 1 ≤ N) (hk : 1 ≤ k1 + k2) (hl : l < N) :
    hopeG N k1 k2 l ≤ 1 := by
  have hs : (0 : ℚ) < k1 + k2 := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hNq : (0 : ℚ) < N := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  let x : ℚ := ((l + 1 : ℕ) : ℚ) / (N : ℚ)
  have hx0 : 0 ≤ x := div_nonneg (by positivity) hNq.le
  have hx1 : x ≤ 1 := (div_le_one hNq).2 (by exact_mod_cast Nat.succ_le_iff.mpr hl)
  have hp0 : 0 ≤ x ^ (k1 + k2) := pow_nonneg hx0 _
  have hp1 : x ^ (k1 + k2) ≤ 1 := pow_le_one₀ hx0 hx1
  calc
    hopeG N k1 k2 l ≤ (k1 : ℚ) * (1 - x ^ (k1 + k2)) / (k1 + k2 : ℚ) :=
      qsc_hope_g_upper_bound N k1 k2 l hN hk hl
    _ ≤ 1 := by
      apply (div_le_one hs).2
      have hkcast : (k1 : ℚ) ≤ (k1 : ℚ) + (k2 : ℚ) :=
        le_add_of_nonneg_right (Nat.cast_nonneg k2)
      calc
        (k1 : ℚ) * (1 - x ^ (k1 + k2)) ≤
            (k1 + k2 : ℚ) * (1 - x ^ (k1 + k2)) :=
          mul_le_mul_of_nonneg_right hkcast (sub_nonneg.mpr hp1)
        _ ≤ (k1 + k2 : ℚ) := by
          simpa using mul_le_mul_of_nonneg_left (sub_le_self 1 hp0) hs.le

set_option maxHeartbeats 2000000 in
-- Rational power normalization in the upper-bound chain needs a larger elaboration budget.
theorem qsc_hope_h_le_1 (N k1 k2 l : ℕ)
    (hN : 1 ≤ N) (hk : 1 ≤ k1 + k2) (hl : l < N) :
    hopeH N k1 k2 l ≤ 1 := by
  have hs : (0 : ℚ) < k1 + k2 := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hNq : (0 : ℚ) < N := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  let x : ℚ := (l : ℚ) / (N : ℚ)
  let y : ℚ := ((l + 1 : ℕ) : ℚ) / (N : ℚ)
  have hx0 : 0 ≤ x := div_nonneg (by positivity) hNq.le
  have hy0 : 0 ≤ y := div_nonneg (by positivity) hNq.le
  have hy1 : y ≤ 1 := (div_le_one hNq).2 (by exact_mod_cast Nat.succ_le_iff.mpr hl)
  have hxy : x ≤ y := by
    apply (div_le_div_iff_of_pos_right hNq).2
    exact_mod_cast Nat.le_succ l
  have hpow : x ^ (k1 + k2) ≤ y ^ (k1 + k2) := pow_le_pow_left₀ hx0 hxy _
  have hyPow : y ^ (k1 + k2) ≤ 1 := pow_le_one₀ hy0 hy1
  have hcoef : (k1 : ℚ) * (1 - y ^ (k1 + k2)) / (k1 + k2 : ℚ) ≤
      1 - y ^ (k1 + k2) := by
    apply (div_le_iff₀ hs).2
    have hkcast : (k1 : ℚ) ≤ (k1 : ℚ) + (k2 : ℚ) :=
      le_add_of_nonneg_right (Nat.cast_nonneg k2)
    calc
      (k1 : ℚ) * (1 - y ^ (k1 + k2)) ≤
          (k1 + k2 : ℚ) * (1 - y ^ (k1 + k2)) :=
        mul_le_mul_of_nonneg_right hkcast (sub_nonneg.mpr hyPow)
      _ = (1 - y ^ (k1 + k2)) * (k1 + k2 : ℚ) := by ring
  unfold hopeH
  calc
    hopeG N k1 k2 l + x ^ (k1 + k2) ≤
        (k1 : ℚ) * (1 - y ^ (k1 + k2)) / (k1 + k2 : ℚ) + x ^ (k1 + k2) :=
      by
        simpa [x, y] using
          add_le_add (qsc_hope_g_upper_bound N k1 k2 l hN hk hl)
            (le_refl (x ^ (k1 + k2)))
    _ ≤ (1 - y ^ (k1 + k2)) + x ^ (k1 + k2) := add_le_add hcoef le_rfl
    _ ≤ 1 := by linarith

theorem qsc_hope_g_zero (N l : ℕ) : hopeG N 0 0 l = 0 := by
  simp [hopeG]

theorem qsc_hope_h_zero (N l : ℕ) : hopeH N 0 0 l = 1 := by
  simp [hopeH, qsc_hope_g_zero]

theorem qsc_hope_g_mono_l (N k1 k2 l l' : ℕ) (hl : l ≤ l') :
    hopeG N k1 k2 l' ≤ hopeG N k1 k2 l := by
  unfold hopeG
  gcongr

theorem qsc_hope_g_mono_k2 (N k1 k2 k2' l : ℕ) (hk2 : k2 ≤ k2') :
    hopeG N k1 k2' l ≤ hopeG N k1 k2 l := by
  unfold hopeG
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun i hi => ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hiN : i < N := (Finset.mem_Ico.mp hi).2
  have hNq : (0 : ℚ) < N := by exact_mod_cast (Nat.zero_lt_of_lt hiN)
  have hx0 : (0 : ℚ) ≤ (i : ℚ) / (N : ℚ) := div_nonneg (by positivity) hNq.le
  have hx1 : ((i : ℚ) / (N : ℚ)) ≤ 1 :=
    (div_le_one hNq).2 (by exact_mod_cast Nat.le_of_lt hiN)
  exact pow_le_pow_of_le_one hx0 hx1 (by omega)

theorem qsc_hope_g_mono_k1 (N k1 k2 k1' k2' l : ℕ)
    (hsum : k1 + k2 = k1' + k2') (hk1 : k1 ≤ k1') :
    hopeG N k1 k2 l ≤ hopeG N k1' k2' l := by
  unfold hopeG
  rw [hsum]
  gcongr

theorem qsc_hope_h_mono_k2 (N k1 k2 k2' l : ℕ)
    (hl : l < N) (hk2 : k2 ≤ k2') :
    hopeH N k1 k2' l ≤ hopeH N k1 k2 l := by
  unfold hopeH
  apply add_le_add (qsc_hope_g_mono_k2 N k1 k2 k2' l hk2)
  have hNq : (0 : ℚ) < N := by exact_mod_cast (Nat.zero_lt_of_lt hl)
  have hx0 : (0 : ℚ) ≤ (l : ℚ) / (N : ℚ) := div_nonneg (by positivity) hNq.le
  have hx1 : ((l : ℚ) / (N : ℚ)) ≤ 1 :=
    (div_le_one hNq).2 (by exact_mod_cast Nat.le_of_lt hl)
  exact pow_le_pow_of_le_one hx0 hx1 (Nat.add_le_add_left hk2 k1)

private theorem sum_tail_add_weight (f : ℕ → ℚ) (a N : ℕ) :
    (∑ i ∈ Finset.Ico a N, ∑ j ∈ Finset.Ico (i + 1) N, f j) +
        (a : ℚ) * ∑ j ∈ Finset.Ico a N, f j =
      ∑ j ∈ Finset.Ico a N, (j : ℚ) * f j := by
  rw [Finset.sum_Ico_Ico_comm' a N (fun _ j => f j)]
  simp_rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have haj : a ≤ j := (Finset.mem_Ico.mp hj).1
  rw [Nat.cast_sub haj]
  ring

private theorem tail_average_identity (N a p : ℕ) (hN : (0 : ℚ) < N) :
    (∑ i ∈ Finset.Ico a N,
        ∑ j ∈ Finset.Ico (i + 1) N,
          (1 / (N : ℚ)) * ((j : ℚ) / (N : ℚ)) ^ p) / (N : ℚ) +
      (∑ j ∈ Finset.Ico a N,
        (1 / (N : ℚ)) * ((j : ℚ) / (N : ℚ)) ^ p) * (a : ℚ) / (N : ℚ) =
    ∑ j ∈ Finset.Ico a N,
      (1 / (N : ℚ)) * ((j : ℚ) / (N : ℚ)) ^ (p + 1) := by
  let f : ℕ → ℚ := fun j => (1 / (N : ℚ)) * ((j : ℚ) / (N : ℚ)) ^ p
  have hsum := sum_tail_add_weight f a N
  calc
    (∑ i ∈ Finset.Ico a N, ∑ j ∈ Finset.Ico (i + 1) N, f j) / (N : ℚ) +
        (∑ j ∈ Finset.Ico a N, f j) * (a : ℚ) / (N : ℚ) =
        ((∑ i ∈ Finset.Ico a N, ∑ j ∈ Finset.Ico (i + 1) N, f j) +
          (a : ℚ) * ∑ j ∈ Finset.Ico a N, f j) / (N : ℚ) := by ring
    _ = (∑ j ∈ Finset.Ico a N, (j : ℚ) * f j) / (N : ℚ) := by rw [hsum]
    _ = ∑ j ∈ Finset.Ico a N, ((j : ℚ) * f j) / (N : ℚ) := by rw [Finset.sum_div]
    _ = ∑ j ∈ Finset.Ico a N,
        (1 / (N : ℚ)) * ((j : ℚ) / (N : ℚ)) ^ (p + 1) := by
      apply Finset.sum_congr rfl
      intro j hj
      dsimp [f]
      rw [pow_succ]
      field_simp

private theorem tail_average_succ_coeff (N a p : ℕ) (c : ℚ) (hN : (0 : ℚ) < N) :
    (c + 1) * ∑ j ∈ Finset.Ico a N,
        (1 / (N : ℚ)) * ((j : ℚ) / (N : ℚ)) ^ (p + 1) =
      (∑ i ∈ Finset.Ico a N,
          ((c * (∑ j ∈ Finset.Ico (i + 1) N,
              (1 / (N : ℚ)) * ((j : ℚ) / (N : ℚ)) ^ p)) +
            ((i : ℚ) / (N : ℚ)) ^ (p + 1))) / (N : ℚ) +
        (c * (∑ j ∈ Finset.Ico a N,
          (1 / (N : ℚ)) * ((j : ℚ) / (N : ℚ)) ^ p)) * (a : ℚ) / (N : ℚ) := by
  have hid := tail_average_identity N a p hN
  have hpow :
      (∑ i ∈ Finset.Ico a N, ((i : ℚ) / (N : ℚ)) ^ (p + 1)) / (N : ℚ) =
        ∑ i ∈ Finset.Ico a N,
          (1 / (N : ℚ)) * ((i : ℚ) / (N : ℚ)) ^ (p + 1) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hmul :
      (∑ i ∈ Finset.Ico a N,
          c * (∑ j ∈ Finset.Ico (i + 1) N,
            (1 / (N : ℚ)) * ((j : ℚ) / (N : ℚ)) ^ p)) =
        c * (∑ i ∈ Finset.Ico a N,
          ∑ j ∈ Finset.Ico (i + 1) N,
            (1 / (N : ℚ)) * ((j : ℚ) / (N : ℚ)) ^ p) := by
    rw [Finset.mul_sum]
  simp_rw [Finset.sum_add_distrib]
  rw [add_div, hmul, hpow, ← hid]
  ring

theorem qsc_hope_g_expand_1 (N k1 k2 l : ℕ)
    (hN : 1 ≤ N) (hk1 : 1 ≤ k1) (hl : l < N) :
    hopeG N k1 k2 l =
      (∑ i ∈ Finset.Ico (l + 1) N, hopeH N (k1 - 1) k2 i) / (N : ℚ) +
        hopeG N (k1 - 1) k2 l * (l + 1 : ℕ) / (N : ℚ) := by
  have _hl_bound : l + 1 ≤ N := Nat.succ_le_iff.mpr hl
  by_cases hbase : k1 = 1 ∧ k2 = 0
  · rcases hbase with ⟨rfl, rfl⟩
    simp [hopeG, hopeH, Nat.card_Ico]
    ring
  have hNq : (0 : ℚ) < N := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hc : (k1 : ℚ) = ((k1 - 1 : ℕ) : ℚ) + 1 := by
    rw [Nat.cast_sub hk1]
    push_cast
    ring
  have heG : k1 + k2 - 1 = ((k1 - 1) + k2 - 1) + 1 := by omega
  have heH : (k1 - 1) + k2 = ((k1 - 1) + k2 - 1) + 1 := by omega
  have hid := tail_average_succ_coeff N (l + 1) ((k1 - 1) + k2 - 1)
    (((k1 - 1 : ℕ) : ℚ)) hNq
  simp only [hopeG, hopeH]
  rw [hc, heG, heH]
  exact hid

theorem qsc_hope_g_expand_2 (N k1 k2 l : ℕ)
    (hN : 1 ≤ N) (hk2 : 1 ≤ k2) (hl : l < N) :
    hopeG N k1 k2 l =
      (∑ i ∈ Finset.Ico (l + 1) N, hopeG N k1 (k2 - 1) i) / (N : ℚ) +
        hopeG N k1 (k2 - 1) l * (l + 1 : ℕ) / (N : ℚ) := by
  have _hl_bound : l + 1 ≤ N := Nat.succ_le_iff.mpr hl
  by_cases hk10 : k1 = 0
  · subst k1
    simp [hopeG]
  have hNq : (0 : ℚ) < N := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have he : k1 + k2 - 1 = (k1 + (k2 - 1) - 1) + 1 := by omega
  have hid := tail_average_identity N (l + 1) (k1 + (k2 - 1) - 1) hNq
  unfold hopeG
  rw [he]
  calc
    (k1 : ℚ) * ∑ j ∈ Finset.Ico (l + 1) N,
        (1 / (N : ℚ)) * ((j : ℚ) / (N : ℚ)) ^ (k1 + (k2 - 1) - 1 + 1) =
      (k1 : ℚ) *
        (((∑ i ∈ Finset.Ico (l + 1) N,
            ∑ j ∈ Finset.Ico (i + 1) N,
              (1 / (N : ℚ)) * ((j : ℚ) / (N : ℚ)) ^ (k1 + (k2 - 1) - 1)) /
            (N : ℚ)) +
          (∑ j ∈ Finset.Ico (l + 1) N,
            (1 / (N : ℚ)) * ((j : ℚ) / (N : ℚ)) ^ (k1 + (k2 - 1) - 1)) *
            (l + 1 : ℕ) / (N : ℚ)) := by rw [hid]
    _ =
      (∑ i ∈ Finset.Ico (l + 1) N,
          (k1 : ℚ) * ∑ j ∈ Finset.Ico (i + 1) N,
            (1 / (N : ℚ)) * ((j : ℚ) / (N : ℚ)) ^ (k1 + (k2 - 1) - 1)) /
          (N : ℚ) +
        ((k1 : ℚ) * ∑ j ∈ Finset.Ico (l + 1) N,
          (1 / (N : ℚ)) * ((j : ℚ) / (N : ℚ)) ^ (k1 + (k2 - 1) - 1)) *
          (l + 1 : ℕ) / (N : ℚ) := by
      rw [mul_add]
      congr 1
      · rw [← Finset.mul_sum]
        ring
      · ring

theorem qsc_hope_h_expand_1 (N k1 k2 l : ℕ)
    (hN : 1 ≤ N) (hk1 : 1 ≤ k1) (hl : l < N) :
    hopeH N k1 k2 l =
      (∑ i ∈ Finset.Ico (l + 1) N, hopeH N (k1 - 1) k2 i) / (N : ℚ) +
        hopeG N (k1 - 1) k2 l / (N : ℚ) +
        hopeH N (k1 - 1) k2 l * (l : ℚ) / (N : ℚ) := by
  have hg := qsc_hope_g_expand_1 N k1 k2 l hN hk1 hl
  have he : k1 + k2 = ((k1 - 1) + k2) + 1 := by omega
  change hopeG N k1 k2 l + ((l : ℚ) / (N : ℚ)) ^ (k1 + k2) =
    (∑ i ∈ Finset.Ico (l + 1) N, hopeH N (k1 - 1) k2 i) / (N : ℚ) +
      hopeG N (k1 - 1) k2 l / (N : ℚ) +
      (hopeG N (k1 - 1) k2 l +
        ((l : ℚ) / (N : ℚ)) ^ ((k1 - 1) + k2)) * (l : ℚ) / (N : ℚ)
  rw [hg, he, pow_succ]
  push_cast
  ring

theorem qsc_hope_h_expand_2 (N k1 k2 l : ℕ)
    (hN : 1 ≤ N) (hk2 : 1 ≤ k2) (hl : l < N) :
    hopeH N k1 k2 l =
      (∑ i ∈ Finset.Ico l N, hopeG N k1 (k2 - 1) i) / (N : ℚ) +
        hopeH N k1 (k2 - 1) l * (l : ℚ) / (N : ℚ) := by
  have hg := qsc_hope_g_expand_2 N k1 k2 l hN hk2 hl
  have hsplit := Finset.sum_eq_sum_Ico_succ_bot hl
    (fun i => hopeG N k1 (k2 - 1) i)
  have he : k1 + k2 = (k1 + (k2 - 1)) + 1 := by omega
  change hopeG N k1 k2 l + ((l : ℚ) / (N : ℚ)) ^ (k1 + k2) =
    (∑ i ∈ Finset.Ico l N, hopeG N k1 (k2 - 1) i) / (N : ℚ) +
      (hopeG N k1 (k2 - 1) l +
        ((l : ℚ) / (N : ℚ)) ^ (k1 + (k2 - 1))) * (l : ℚ) / (N : ℚ)
  rw [hg, hsplit, he, pow_succ]
  push_cast
  ring

theorem hope_g_pos (N k1 k2 : ℕ) (hN : 2 ≤ N) (hk1 : 0 < k1) :
    0 < hopeG N k1 k2 0 := by
  unfold hopeG
  apply mul_pos
  · exact_mod_cast hk1
  · refine Finset.sum_pos' (fun i hi => by positivity) ⟨1, ?_, ?_⟩
    · exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · have hNq : (0 : ℚ) < N := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 2) hN)
      exact mul_pos (one_div_pos.mpr hNq) (pow_pos (div_pos zero_lt_one hNq) _)
