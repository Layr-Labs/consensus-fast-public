import Mathlib.Data.List.Range
import Mathlib.Order.Monotone.Defs

/-!
# Sublists

Partial port of `lib/Sublist.v`, containing only what is needed so far.

* Rocq's `sublist` is `List.Sublist` (`<+`); its basic lemmas (`sublist_refl`, `sublist_trans`,
  `sublist_app`, `sublist_incl`, `map_sublist_inv`, ...) are `List.Sublist.refl`,
  `List.Sublist.trans`, `List.Sublist.append`, `List.Sublist.subset`, `List.sublist_map_iff`, ...
* `contiguous_sublist_by_start_end l start tail` is `l.extract start tail`, which unfolds to
  `(l.drop start).take (tail - start)`.
* `contiguous_index_list start len` is `List.range' start len`.
-/

namespace List

variable {α : Type*}

theorem mem_of_mem_extract {l : List α} {i j : ℕ} {x : α} (h : x ∈ l.extract i j) : x ∈ l := by
  simp only [extract_eq_take_drop] at h
  exact mem_of_mem_drop (mem_of_mem_take h)

theorem extract_succ_eq_singleton {l : List α} {i : ℕ} (h : i < l.length) :
    l.extract i (i + 1) = [l[i]] := by
  rw [extract_eq_take_drop, Nat.add_sub_cancel_left, drop_eq_getElem_cons h]
  rfl

/-- Rocq: `contiguous_sublist_len_1_nil`. -/
theorem extract_succ_eq_nil_iff {l : List α} {i : ℕ} : l.extract i (i + 1) = [] ↔ l.length ≤ i := by
  simp

theorem lt_length_of_extract_succ_eq_singleton {l : List α} {i : ℕ} {x : α}
    (h : l.extract i (i + 1) = [x]) : i < l.length := by
  by_contra hi
  rw [extract_succ_eq_nil_iff.2 (Nat.le_of_not_lt hi)] at h
  cases h

/-- Rocq: `contiguous_sublist_len_1`. -/
theorem extract_succ_eq_nil_or_singleton (l : List α) (i : ℕ) :
    l.extract i (i + 1) = [] ∨ ∃ x ∈ l, l.extract i (i + 1) = [x] := by
  by_cases hi : i < l.length
  · exact Or.inr ⟨l[i], getElem_mem hi, extract_succ_eq_singleton hi⟩
  · exact Or.inl (extract_succ_eq_nil_iff.2 (Nat.le_of_not_lt hi))

/-- Splitting a contiguous sublist at a middle index (Rocq: `contiguous_index_list_merge`). -/
theorem extract_append_extract (l : List α) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    l.extract i j ++ l.extract j k = l.extract i k := by
  have hk : k - i = (j - i) + (k - j) := by omega
  simp only [extract_eq_take_drop, hk, take_add, drop_drop]
  congr 3
  omega

/-- A contiguous sublist delimited by a monotone index function `f` splits into the pieces between
consecutive indices (Rocq: `segment_trace_contiguous_sublist`). -/
theorem extract_eq_flatten_range' (l : List α) {f : ℕ → ℕ} (hf : Monotone f) (a n : ℕ) :
    l.extract (f a) (f (a + n)) =
      ((range' a n).map fun w => l.extract (f w) (f (w + 1))).flatten := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [range'_concat, map_append, flatten_append, ← ih, map_singleton, flatten_singleton,
      Nat.one_mul, ← Nat.add_assoc,
      extract_append_extract _ (hf (Nat.le_add_right _ _)) (hf (Nat.le_succ _))]

/-- The contiguous sublist `l.extract a (a + n)`, with the index of each of its elements in `l`. -/
theorem exists_extract_indexed (l : List α) (a n : ℕ) (h : a + n ≤ l.length) :
    ∃ R : List (ℕ × α), R.map Prod.fst = range' a n ∧ R.map Prod.snd = l.extract a (a + n) ∧
      ∀ r ∈ R, l.extract r.1 (r.1 + 1) = [r.2] := by
  induction n with
  | zero => exact ⟨[], by simp, by simp, by simp⟩
  | succ n ih =>
    have hlt : a + n < l.length := by omega
    obtain ⟨R, h1, h2, h3⟩ := ih (by omega)
    refine ⟨R ++ [(a + n, l[a + n])], by simp [h1, range'_concat], ?_, ?_⟩
    · rw [map_append, h2, ← Nat.add_assoc, ← extract_append_extract l (Nat.le_add_right a n)
        (Nat.le_succ _), extract_succ_eq_singleton hlt]
      rfl
    · intro r hr
      rcases mem_append.1 hr with hr | hr
      · exact h3 r hr
      · rw [mem_singleton.1 hr]
        exact extract_succ_eq_singleton hlt

end List
