import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.Sublists

/-!
# Combinatorics on lists

Partial port of `lib/Combinatorics.v`, containing only the lemmas needed so far.
Many Rocq lemmas are replaced by existing results:

* `list_up_to_n n` is `List.range n` (`List.length_range`, `List.mem_range`, `List.nodup_range`).
* `subsets l n` is `List.sublistsLen n l` (`List.mem_sublistsLen`); `subsets_incl`,
  `subsets_nodup` and `subsets_len` follow from it.
* `incl_length_ge` is `List.Nodup.length_le_of_subset`.
* `filter_subset` follows from `List.mem_filter`.
* `firstn_incl`, `firstn_nodup` are `List.take_subset`, `List.Nodup.sublist (List.take_sublist ..)`.
* `dedup` and its lemmas are `List.dedup`, `List.nodup_dedup`, `List.mem_dedup`.
* Rocq's `sublist` (`lib/Sublist.v`) is `List.Sublist` (`<+`).
-/

namespace List

variable {T : Type*}

/-- A duplicate-free list `s` contained in a duplicate-free list `l` with at least `n` elements
contains some `n`-element sublist of `l` (Rocq: `subsets_mem_subset`). -/
theorem exists_mem_sublistsLen_subset {l s : List T} {n : ℕ} (hl : l.Nodup) (hs : s.Nodup)
    (hlen : n ≤ s.length) (hsub : s ⊆ l) : ∃ s' ∈ l.sublistsLen n, s' ⊆ s := by
  classical
  -- `t` consists of the elements of `s`, in the order they appear in `l`.
  set t := l.filter (· ∈ s) with ht
  have htl : t <+ l := filter_sublist
  have htlen : t.length = s.length := by
    rw [← toFinset_card_of_nodup (hl.sublist htl), ← toFinset_card_of_nodup hs]
    congr 1
    ext x
    simp only [ht, mem_toFinset, mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hx => hsub hx
  refine ⟨t.take n, mem_sublistsLen.2 ⟨(take_sublist _ _).trans htl, ?_⟩, ?_⟩
  · simp [htlen, hlen]
  · intro x hx
    exact (mem_filter.1 (take_subset _ _ hx)).2 |> of_decide_eq_true

/-- Two duplicate-free subsets of `l` whose total size exceeds the size of `l` intersect
(Rocq: `pigeonhole`). -/
theorem exists_mem_mem_of_length_lt {l s1 s2 : List T} (hs1 : s1.Nodup) (hs2 : s2.Nodup)
    (h1 : s1 ⊆ l) (h2 : s2 ⊆ l) (hlen : l.length < s1.length + s2.length) :
    ∃ x ∈ s1, x ∈ s2 := by
  classical
  have := Finset.inter_nonempty_of_card_lt_card_add_card (s := l.toFinset)
    (t := s1.toFinset) (u := s2.toFinset) (by intro x; simpa using @h1 x)
    (by intro x; simpa using @h2 x)
    (by rw [toFinset_card_of_nodup hs1, toFinset_card_of_nodup hs2]
        exact (toFinset_card_le l).trans_lt hlen)
  obtain ⟨x, hx⟩ := this
  simp only [Finset.mem_inter, mem_toFinset] at hx
  exact ⟨x, hx⟩

/-- Double counting: the total size of a family of duplicate-free subsets of `l` equals the sum,
over the elements `x` of `l`, of the number of members of the family containing `x`. -/
theorem sum_length_eq_sum_count [DecidableEq T] (l : List T) (S : List (List T))
    (hnd : ∀ s ∈ S, s.Nodup)
    (hsub : ∀ s ∈ S, s ⊆ l) :
    (S.map length).sum = ∑ x ∈ l.toFinset, (S.filter (x ∈ ·)).length := by
  induction S with
  | nil => simp
  | cons s S ih =>
    have hs : (l.toFinset.filter (· ∈ s)) = s.toFinset := by
      ext x
      simp only [Finset.mem_filter, mem_toFinset, and_iff_right_iff_imp]
      exact fun hx => hsub s (by simp) hx
    have hcount : ∀ x, ((s :: S).filter (x ∈ ·)).length
        = (if x ∈ s then 1 else 0) + (S.filter (x ∈ ·)).length := by
      intro x
      by_cases hx : x ∈ s <;> simp [hx, Nat.add_comm]
    rw [Finset.sum_congr rfl fun x _ => hcount x, Finset.sum_add_distrib, Finset.sum_boole, hs,
      toFinset_card_of_nodup (hnd s (by simp)),
      ← ih (fun s' hs' => hnd s' (by simp [hs'])) (fun s' hs' => hsub s' (by simp [hs']))]
    simp

/-- If a family of duplicate-free subsets of `l` has total size greater than `|l| * k`, then some
element `x` is contained in at least `k + 1` members of the family (Rocq: `extended_pigeonhole`). -/
theorem extended_pigeonhole (l : List T) (S : List (List T)) (k : ℕ) (hnd : ∀ s ∈ S, s.Nodup)
    (hsub : ∀ s ∈ S, s ⊆ l) (hlen : l.length * k < (S.map length).sum) :
    ∃ x, ∃ S', k + 1 ≤ S'.length ∧ S' <+ S ∧ ∀ s ∈ S', x ∈ s := by
  classical
  rw [sum_length_eq_sum_count l S hnd hsub] at hlen
  have : ∑ _x ∈ l.toFinset, k < ∑ x ∈ l.toFinset, (S.filter (x ∈ ·)).length := by
    rw [Finset.sum_const, Nat.nsmul_eq_mul]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (toFinset_card_le l)) hlen
  obtain ⟨x, -, hx⟩ := Finset.exists_lt_of_sum_lt this
  exact ⟨x, S.filter (x ∈ ·), hx, filter_sublist, fun s hs => by simpa using (mem_filter.1 hs).2⟩

end List
