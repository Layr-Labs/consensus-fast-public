import Consensus.Model.Distributions
import Consensus.Support.Sublist
import Mathlib.Data.List.Forall2
import Mathlib.Tactic.Linarith

/-!
# Segmented traces and a liveness logic

Port of `specs/SegmentTrace.v`.

A *segmented trace* of a probabilistic transition system is a sequence `m 0, m 1, …` of lists of
distributions, where each element of `(m k).flatten` evolves into the corresponding distribution
of `m (k + 1)` (a *time step*). Liveness properties are then stated as safety properties of
segmented traces: `BoundedEventual` and `BoundedProbEventual`.

Differences from the Rocq development:
* `contiguous_sublist_by_start_end l i j` is `l.extract i j`.
* `valid_time_step` is `List.Forall₂`, and `time_step_concat_range_start i d'` is defined directly
  as the total length of the first `i` distributions of `d'`.
* The segment trace record and the functions on it are parametrized by the map `m`
  (`segment_trace_map`); the proof `sgt : SegmentTrace P m` is only passed to lemmas.
* We introduce `segmentTraceSubtree m k i t`, the part of `(m (k + t)).flatten` grown from the
  `i`-th element of `(m k).flatten`, and use it to state `BoundedEventual` and
  `BoundedProbEventual`. The proofs about composing liveness properties are restructured around
  `segment_trace_subtree_split`, replacing the index-list machinery of the Rocq proofs
  (`valid_index_list`, `time_step_sublist`, `segment_trace_sublist`, ...), which is not ported.
* `sgt_refinement` is stated with `List.Forall₂` instead of explicit lists of pairs.
* Predicates are named `A`, `B`, `C` (instead of `P`, `Q`, `R`), since `P` is the probabilistic
  semantics. The setoid instances for `Qeq` are not needed.
-/

open Semantics ProbSemantics

/-! ### Satisfaction probabilities -/

section SatisfyProb

variable {T : Type*}

/-- `q` is a lower bound on the satisfaction probability of `A` over the distribution `d`. -/
def SatisfyProbLowerBound (A : T → Prop) (d : Dist T) (q : ℚ) : Prop :=
  ∃ d' : Dist T, d'.Sublist d ∧ (∀ e ∈ d', A e.1) ∧ q ≤ (d'.map Prod.snd).sum

/-- `q` is an upper bound on the satisfaction probability of `A` over the distribution `d`. -/
def SatisfyProbUpperBound (A : T → Prop) (d : Dist T) (q : ℚ) : Prop :=
  ∃ d' : Dist T, d'.Sublist d ∧ (∀ e ∈ d', ¬ A e.1) ∧
    (d.map Prod.snd).sum - q ≤ (d'.map Prod.snd).sum

variable {A B : T → Prop} {d : Dist T} {q q' : ℚ}

theorem satisfy_prob_lower_bound_weaken :
    SatisfyProbLowerBound A d q → q' ≤ q → SatisfyProbLowerBound A d q' := by
  rintro ⟨d', h1, h2, h3⟩ hq
  exact ⟨d', h1, h2, hq.trans h3⟩

theorem satisfy_prob_upper_bound_weaken :
    SatisfyProbUpperBound A d q → q ≤ q' → SatisfyProbUpperBound A d q' := by
  rintro ⟨d', h1, h2, h3⟩ hq
  exact ⟨d', h1, h2, by linarith⟩

theorem satisfy_prob_lower_bound_imp :
    (∀ e ∈ d, A e.1 → B e.1) → SatisfyProbLowerBound A d q → SatisfyProbLowerBound B d q := by
  rintro himp ⟨d', h1, h2, h3⟩
  exact ⟨d', h1, fun e he => himp e (h1.subset he) (h2 e he), h3⟩

private theorem sum_add_sum_le_of_sublist {d d1 d2 : Dist T} (hpos : ∀ e ∈ d, 0 ≤ e.2)
    (h1 : d1.Sublist d) (h2 : d2.Sublist d) (hA1 : ∀ e ∈ d1, A e.1) (hA2 : ∀ e ∈ d2, ¬ A e.1) :
    (d1.map Prod.snd).sum + (d2.map Prod.snd).sum ≤ (d.map Prod.snd).sum := by
  induction d generalizing d1 d2 with
  | nil => simp [List.sublist_nil.1 h1, List.sublist_nil.1 h2]
  | cons a d ih =>
    have ha : 0 ≤ a.2 := hpos a (by simp)
    have hpos' : ∀ e ∈ d, 0 ≤ e.2 := fun e he => hpos e (by simp [he])
    rw [List.sublist_cons_iff] at h1 h2
    rcases h1 with h1 | ⟨r1, rfl, h1⟩ <;> rcases h2 with h2 | ⟨r2, rfl, h2⟩
    · have := ih hpos' h1 h2 hA1 hA2
      simp only [List.map_cons, List.sum_cons]
      linarith
    · have := ih hpos' h1 h2 hA1 (fun e he => hA2 e (by simp [he]))
      simp only [List.map_cons, List.sum_cons]
      linarith
    · have := ih hpos' h1 h2 (fun e he => hA1 e (by simp [he])) hA2
      simp only [List.map_cons, List.sum_cons]
      linarith
    · exact absurd (hA1 a (by simp)) (hA2 a (by simp))

theorem satisfy_unsatisfy_lower_bound_sum (hpos : ∀ e ∈ d, 0 ≤ e.2) :
    SatisfyProbLowerBound A d q → SatisfyProbLowerBound (fun s => ¬ A s) d q' →
    q + q' ≤ (d.map Prod.snd).sum := by
  rintro ⟨d1, h11, h12, h13⟩ ⟨d2, h21, h22, h23⟩
  have := sum_add_sum_le_of_sublist hpos h11 h21 h12 h22
  linarith

theorem satisfy_lower_bound_unsatisfy_upper_bound :
    SatisfyProbLowerBound A d q →
    SatisfyProbUpperBound (fun s => ¬ A s) d ((d.map Prod.snd).sum - q) := by
  rintro ⟨d', h1, h2, h3⟩
  exact ⟨d', h1, fun e he => not_not.2 (h2 e he), by linarith⟩

theorem satisfy_upper_bound_unsatisfy_lower_bound :
    SatisfyProbUpperBound A d q →
    SatisfyProbLowerBound (fun s => ¬ A s) d ((d.map Prod.snd).sum - q) := by
  rintro ⟨d', h1, h2, h3⟩
  exact ⟨d', h1, h2, h3⟩

theorem satisfy_prob_lower_bound_forall :
    (∀ e ∈ d, A e.1) → SatisfyProbLowerBound A d (d.map Prod.snd).sum :=
  fun h => ⟨d, List.Sublist.refl _, h, le_rfl⟩

theorem satisfy_prob_upper_bound_forall :
    (∀ e ∈ d, A e.1) → SatisfyProbUpperBound A d (d.map Prod.snd).sum :=
  fun _ => ⟨[], List.nil_sublist _, by simp, by simp⟩

private theorem sum_filter_add_sum_filter_not [DecidablePred A] (d : Dist T) :
    ((d.filter fun e => A e.1).map Prod.snd).sum + ((d.filter fun e => ¬ A e.1).map Prod.snd).sum
      = (d.map Prod.snd).sum := by
  induction d with
  | nil => simp
  | cons a d ih =>
    by_cases h : A a.1 <;> simp [h, ← ih] <;> ring

/-- If `A` is decidable, then the satisfaction probability can be calculated via `filter`. -/
theorem decidable_satisfy_prob_lower_bound [DecidablePred A] (d : Dist T) :
    SatisfyProbLowerBound A d ((d.filter fun e => A e.1).map Prod.snd).sum :=
  ⟨_, List.filter_sublist, fun e he => by simpa using (List.mem_filter.1 he).2, le_rfl⟩

theorem decidable_satisfy_prob_upper_bound [DecidablePred A] (d : Dist T) :
    SatisfyProbUpperBound A d ((d.filter fun e => A e.1).map Prod.snd).sum :=
  ⟨d.filter fun e => ¬ A e.1, List.filter_sublist,
    fun e he => by simpa using (List.mem_filter.1 he).2,
    by rw [← sum_filter_add_sum_filter_not (A := A) d]; simp⟩

/-- Lower bounds on the pieces of a flattened list of distributions combine. -/
theorem satisfy_prob_lower_bound_flatten {ι : Type*} {R S : List ι} (hS : S.Sublist R)
    (sub : ι → Dist T) (c : ι → ℚ) (h : ∀ r ∈ S, SatisfyProbLowerBound A (sub r) (c r)) :
    SatisfyProbLowerBound A (R.map sub).flatten (S.map c).sum := by
  induction hS with
  | slnil => exact ⟨[], List.nil_sublist _, by simp, by simp⟩
  | cons a _ ih =>
    obtain ⟨d', h1, h2, h3⟩ := ih h
    exact ⟨d', h1.trans (List.sublist_append_right _ _), h2, h3⟩
  | cons_cons a _ ih =>
    obtain ⟨d', h1, h2, h3⟩ := ih fun r hr => h r (by simp [hr])
    obtain ⟨d'', h1', h2', h3'⟩ := h a (by simp)
    refine ⟨d'' ++ d', h1'.append h1, ?_, ?_⟩
    · intro e he
      rcases List.mem_append.1 he with he | he
      · exact h2' e he
      · exact h2 e he
    · simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append]
      linarith

end SatisfyProb

/-! ### Time steps -/

section SegmentTrace

variable {State : Type*} {sem : Semantics State} (P : ProbSemantics sem)

/-- A time step from `d` to `d'.flatten`: each element of `d` evolves into the corresponding
distribution in `d'`. -/
def ValidTimeStep (d : Dist State) (d' : List (Dist State)) : Prop :=
  List.Forall₂ (fun e x => P.Reachable [e] x) d d'

variable {P}

theorem valid_time_step_len_eq {d : Dist State} {d' : List (Dist State)}
    (h : ValidTimeStep P d d') : d.length = d'.length :=
  h.length_eq

theorem valid_time_step_reachable {d : Dist State} {d' : List (Dist State)}
    (h : ValidTimeStep P d d') : P.Reachable d d'.flatten := by
  induction h with
  | nil => exact .refl
  | cons he _ ih => exact reachable_dist_app (D1 := [_]) he ih

theorem valid_time_step_prob_valid {d : Dist State} {d' : List (Dist State)}
    (h : ValidTimeStep P d d') : (∀ e ∈ d, 0 ≤ e.2) → ∀ e ∈ d'.flatten, 0 ≤ e.2 :=
  fun hpos => reachable_dist_nonneg hpos (valid_time_step_reachable h)

theorem valid_time_step_prob_sum {d : Dist State} {d' : List (Dist State)}
    (h : ValidTimeStep P d d') : (d'.flatten.map Prod.snd).sum = (d.map Prod.snd).sum :=
  reachable_dist_prob_sum_eq (valid_time_step_reachable h)

theorem valid_time_step_state_valid {d : Dist State} {d' : List (Dist State)}
    (h : ValidTimeStep P d d') :
    (∀ e ∈ d, sem.ValidState e.1) → ∀ e ∈ d'.flatten, sem.ValidState e.1 :=
  fun hval => reachable_dist_state_valid hval (valid_time_step_reachable h)

theorem valid_time_step_split {d1 d2 : Dist State} {d' : List (Dist State)} :
    ValidTimeStep P (d1 ++ d2) d' →
    ∃ d'1 d'2, d' = d'1 ++ d'2 ∧ ValidTimeStep P d1 d'1 ∧ ValidTimeStep P d2 d'2 := by
  induction d1 generalizing d' with
  | nil => exact fun h => ⟨[], d', rfl, .nil, h⟩
  | cons a d1 ih =>
    intro h
    cases h with
    | cons ha h =>
      obtain ⟨d'1, d'2, rfl, h1, h2⟩ := ih h
      exact ⟨_ :: d'1, d'2, rfl, .cons ha h1, h2⟩

theorem valid_time_step_app {d1 d2 : Dist State} {d'1 d'2 : List (Dist State)} :
    ValidTimeStep P d1 d'1 → ValidTimeStep P d2 d'2 → ValidTimeStep P (d1 ++ d2) (d'1 ++ d'2) :=
  fun h1 h2 => List.rel_append h1 h2

/-- Given the index `i` of an element of `d'`, the starting index of the corresponding block in
`d'.flatten`. -/
def timeStepConcatRangeStart (i : ℕ) (d' : List (Dist State)) : ℕ :=
  ((d'.take i).map List.length).sum

theorem time_step_concat_range_le (i : ℕ) (d' : List (Dist State)) :
    timeStepConcatRangeStart i d' ≤ d'.flatten.length := by
  conv_rhs => rw [← List.take_append_drop i d']
  rw [List.flatten_append, List.length_append, List.length_flatten]
  exact Nat.le_add_right _ _

theorem time_step_concat_range_mono (d' : List (Dist State)) :
    Monotone fun i => timeStepConcatRangeStart i d' := by
  intro i i' hii
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hii
  simp only [timeStepConcatRangeStart, List.take_add, List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

/-- The block of `d'.flatten` between the starting indices of the `i`-th and `i'`-th elements of
`d'` consists of the elements `i, …, i' - 1` of `d'`. -/
theorem flatten_extract_concat_range_start (d' : List (Dist State)) (i i' : ℕ) :
    d'.flatten.extract (timeStepConcatRangeStart i d') (timeStepConcatRangeStart i' d') =
      (d'.extract i i').flatten := by
  rcases le_or_gt i i' with hii | hii
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hii
    have e1 : d'.flatten = (d'.take i).flatten ++ (d'.drop i).flatten := by
      rw [← List.flatten_append, List.take_append_drop]
    have e2 : (d'.drop i).flatten =
        ((d'.drop i).take n).flatten ++ ((d'.drop i).drop n).flatten := by
      rw [← List.flatten_append, List.take_append_drop]
    simp only [timeStepConcatRangeStart, List.extract_eq_take_drop, List.take_add, List.map_append,
      List.sum_append, Nat.add_sub_cancel_left]
    rw [e1, List.drop_left' List.length_flatten, e2, List.take_left' List.length_flatten]
  · have := time_step_concat_range_mono d' hii.le
    simp [Nat.sub_eq_zero_of_le this, Nat.sub_eq_zero_of_le hii.le]

/-- Given a time step `d → d'.flatten` and a range `[i, i')` in `d`, the corresponding range in
`d'.flatten` is reachable from it. -/
theorem time_step_concat_range_reachable {d : Dist State} {d' : List (Dist State)}
    (h : ValidTimeStep P d d') (i i' : ℕ) :
    P.Reachable (d.extract i i')
      (d'.flatten.extract (timeStepConcatRangeStart i d') (timeStepConcatRangeStart i' d')) := by
  rw [flatten_extract_concat_range_start]
  exact valid_time_step_reachable (List.forall₂_take _ (List.forall₂_drop _ h))

/-! ### Segmented traces -/

variable (P) in
/-- A segmented trace: a sequence of time steps `(m k).flatten → (m (k + 1)).flatten`, starting
from a valid distribution. -/
structure SegmentTrace (m : ℕ → List (Dist State)) : Prop where
  init_prob_valid : ∀ e ∈ (m 0).flatten, 0 ≤ e.2
  init_state_valid : ∀ e ∈ (m 0).flatten, sem.ValidState e.1
  step_valid : ∀ k, ValidTimeStep P (m k).flatten (m (k + 1))

variable {m : ℕ → List (Dist State)}

theorem segment_trace_prob_valid (sgt : SegmentTrace P m) (k : ℕ) :
    ∀ e ∈ (m k).flatten, 0 ≤ e.2 := by
  induction k with
  | zero => exact sgt.init_prob_valid
  | succ k ih => exact valid_time_step_prob_valid (sgt.step_valid k) ih

theorem segment_trace_prob_sum (sgt : SegmentTrace P m) (k : ℕ) :
    ((m k).flatten.map Prod.snd).sum = ((m 0).flatten.map Prod.snd).sum := by
  induction k with
  | zero => rfl
  | succ k ih => rw [valid_time_step_prob_sum (sgt.step_valid k), ih]

theorem segment_trace_state_valid (sgt : SegmentTrace P m) (k : ℕ) :
    ∀ e ∈ (m k).flatten, sem.ValidState e.1 := by
  induction k with
  | zero => exact sgt.init_state_valid
  | succ k ih => exact valid_time_step_state_valid (sgt.step_valid k) ih

variable (m) in
/-- Given an index `i` in `(m k).flatten`, the corresponding starting index in
`(m (k + t)).flatten`. -/
def segmentTraceConcatRangeStart (k i : ℕ) : ℕ → ℕ
  | 0 => i
  | t + 1 => timeStepConcatRangeStart (segmentTraceConcatRangeStart k i t) (m (k + (t + 1)))

variable (m) in
/-- The part of `(m (k + t)).flatten` grown from the `i`-th element of `(m k).flatten`. -/
def segmentTraceSubtree (k i t : ℕ) : Dist State :=
  (m (k + t)).flatten.extract (segmentTraceConcatRangeStart m k i t)
    (segmentTraceConcatRangeStart m k (i + 1) t)

variable (m) in
theorem segment_trace_concat_range_le (k i t : ℕ) (h : i ≤ (m k).flatten.length) :
    segmentTraceConcatRangeStart m k i t ≤ (m (k + t)).flatten.length := by
  cases t with
  | zero => exact h
  | succ t => exact time_step_concat_range_le _ _

variable (m) in
theorem segment_trace_concat_range_mono (k t : ℕ) :
    Monotone fun i => segmentTraceConcatRangeStart m k i t := by
  induction t with
  | zero => exact fun _ _ h => h
  | succ t ih => exact fun _ _ h => time_step_concat_range_mono _ (ih h)

/-- Given an index range `[i, i')` in `(m k).flatten`, the corresponding range in
`(m (k + t)).flatten` is reachable from it. -/
theorem segment_trace_concat_range_reachable (sgt : SegmentTrace P m) (k i i' t : ℕ) :
    P.Reachable ((m k).flatten.extract i i')
      ((m (k + t)).flatten.extract (segmentTraceConcatRangeStart m k i t)
        (segmentTraceConcatRangeStart m k i' t)) := by
  induction t with
  | zero => exact .refl
  | succ t ih => exact ih.trans (time_step_concat_range_reachable (sgt.step_valid (k + t)) _ _)

variable (m) in
/-- Going from step `k` to step `k + t1 + t2` directly, or through step `k + t1`, gives the same
index (Rocq: `segment_trace_concat_range_trans'`). -/
theorem segment_trace_concat_range_trans (k i t1 t2 : ℕ) :
    segmentTraceConcatRangeStart m (k + t1) (segmentTraceConcatRangeStart m k i t1) t2 =
      segmentTraceConcatRangeStart m k i (t1 + t2) := by
  induction t2 with
  | zero => rfl
  | succ t2 ih =>
    rw [← Nat.add_assoc t1 t2 1]
    simp only [segmentTraceConcatRangeStart, ih, Nat.add_assoc]

/-- The subtree after `t1 + t2` steps is obtained by first taking the subtree after `t1` steps,
and then the subtrees after `t2` more steps of each of its elements. Each element `r.2` of the
intermediate subtree is given together with its index `r.1` in `(m (k + t1)).flatten`. -/
theorem segment_trace_subtree_split (m : ℕ → List (Dist State)) (k i t1 t2 : ℕ)
    (hi : i < (m k).flatten.length) :
    ∃ R : List (ℕ × (State × ℚ)),
      segmentTraceSubtree m k i t1 = R.map Prod.snd ∧
      (∀ r ∈ R, (m (k + t1)).flatten.extract r.1 (r.1 + 1) = [r.2]) ∧
      segmentTraceSubtree m k i (t1 + t2) =
        (R.map fun r => segmentTraceSubtree m (k + t1) r.1 t2).flatten := by
  have hab := segment_trace_concat_range_mono m k t1 (Nat.le_add_right i 1)
  have hb := segment_trace_concat_range_le m k (i + 1) t1 hi
  obtain ⟨R, h1, h2, h3⟩ := List.exists_extract_indexed (m (k + t1)).flatten
    (segmentTraceConcatRangeStart m k i t1)
    (segmentTraceConcatRangeStart m k (i + 1) t1 - segmentTraceConcatRangeStart m k i t1)
    (by simp only at hab; omega)
  rw [Nat.add_sub_cancel' hab] at h2
  refine ⟨R, h2.symm, h3, ?_⟩
  have := List.extract_eq_flatten_range' (m (k + t1 + t2)).flatten
    (segment_trace_concat_range_mono m (k + t1) t2) (segmentTraceConcatRangeStart m k i t1)
    (segmentTraceConcatRangeStart m k (i + 1) t1 - segmentTraceConcatRangeStart m k i t1)
  rw [Nat.add_sub_cancel' hab, segment_trace_concat_range_trans,
    segment_trace_concat_range_trans, ← h1, List.map_map] at this
  rw [segmentTraceSubtree, ← Nat.add_assoc, this]
  rfl

section Subtree

variable (sgt : SegmentTrace P m) {k i t : ℕ} {e : State × ℚ}
  (he : (m k).flatten.extract i (i + 1) = [e])
include sgt he

theorem segment_trace_subtree_reachable : P.Reachable [e] (segmentTraceSubtree m k i t) :=
  he ▸ segment_trace_concat_range_reachable sgt k i (i + 1) t

theorem segment_trace_subtree_single_root :
    ∀ e' ∈ segmentTraceSubtree m k i t, sem.Reachable e.1 e'.1 :=
  reachable_dist_single_root (segment_trace_subtree_reachable sgt he)

theorem segment_trace_subtree_prob_sum :
    ((segmentTraceSubtree m k i t).map Prod.snd).sum = e.2 := by
  rw [reachable_dist_prob_sum_eq (segment_trace_subtree_reachable sgt he)]
  simp

omit he in
theorem segment_trace_elem_valid (he : (m k).flatten.extract i (i + 1) = [e]) :
    sem.ValidState e.1 ∧ 0 ≤ e.2 := by
  have hmem : e ∈ (m k).flatten := List.mem_of_mem_extract (he ▸ List.mem_singleton_self e)
  exact ⟨segment_trace_state_valid sgt k e hmem, segment_trace_prob_valid sgt k e hmem⟩

end Subtree

/-! ### Liveness logic -/

variable (m) in
/-- Non-probabilistic liveness: for every element `e` of the trace, and every state `e'` evolved
from `e` in `t` time steps, `A e.1 e'.1` holds. -/
def BoundedEventual (A : State → State → Prop) (t : ℕ) : Prop :=
  ∀ k i e, (m k).flatten.extract i (i + 1) = [e] →
    ∀ e' ∈ segmentTraceSubtree m k i t, A e.1 e'.1

variable (m) in
/-- Probabilistic liveness: for every element `e` of the trace, among the states `e'` evolved from
`e` in `t` time steps, `A e.1 e'.1` holds with probability at least `p` (relative to `e.2`). -/
def BoundedProbEventual (A : State → State → Prop) (p : ℚ) (t : ℕ) : Prop :=
  ∀ k i e, (m k).flatten.extract i (i + 1) = [e] →
    SatisfyProbLowerBound (A e.1) (segmentTraceSubtree m k i t) (p * e.2)

variable (m) in
/-- `A` holds for every element of the segmented trace. -/
def Always (A : State → Prop) : Prop :=
  BoundedEventual m (fun s s' => s = s' ∧ A s) 0

variable (sgt : SegmentTrace P m)
include sgt

theorem bounded_prob_eventual_weaken {A : State → State → Prop} {p p' : ℚ} {t : ℕ} (hle : p ≤ p') :
    BoundedProbEventual m A p' t → BoundedProbEventual m A p t := by
  intro h k i e he
  exact satisfy_prob_lower_bound_weaken (h k i e he)
    (mul_le_mul_of_nonneg_right hle (segment_trace_elem_valid sgt he).2)

/-- Non-probabilistic liveness implies probabilistic liveness with probability `1`. -/
theorem bounded_eventual_implies_bounded_prob_eventual {A : State → State → Prop} {t : ℕ} :
    BoundedEventual m A t → BoundedProbEventual m A 1 t := by
  intro h k i e he
  refine satisfy_prob_lower_bound_weaken (satisfy_prob_lower_bound_forall (h k i e he)) ?_
  rw [segment_trace_subtree_prob_sum sgt he, one_mul]

theorem bounded_eventual_bounded_eventual {A B C : State → State → Prop} {t1 t2 : ℕ}
    (himp : ∀ s s' s'', sem.ValidState s → sem.Reachable s s' → sem.Reachable s' s'' →
      A s s' → B s' s'' → C s s'') :
    BoundedEventual m A t1 → BoundedEventual m B t2 → BoundedEventual m C (t1 + t2) := by
  intro h1 h2 k i e he e'' he''
  obtain ⟨R, hR1, hR2, hR3⟩ :=
    segment_trace_subtree_split m k i t1 t2 (List.lt_length_of_extract_succ_eq_singleton he)
  rw [hR3] at he''
  obtain ⟨l, hl, he''⟩ := List.mem_flatten.1 he''
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hl
  have hmid : r.2 ∈ segmentTraceSubtree m k i t1 := hR1 ▸ List.mem_map_of_mem hr
  exact himp _ _ _ (segment_trace_elem_valid sgt he).1
    (segment_trace_subtree_single_root sgt he _ hmid)
    (segment_trace_subtree_single_root sgt (hR2 r hr) _ he'')
    (h1 k i e he _ hmid) (h2 _ _ _ (hR2 r hr) _ he'')

theorem bounded_prob_eventual_bounded_prob_eventual {A B C : State → State → Prop} {t1 t2 : ℕ}
    {p1 p2 : ℚ} (hp2 : 0 ≤ p2)
    (himp : ∀ s s' s'', sem.ValidState s → sem.Reachable s s' → sem.Reachable s' s'' →
      A s s' → B s' s'' → C s s'') :
    BoundedProbEventual m A p1 t1 → BoundedProbEventual m B p2 t2 →
    BoundedProbEventual m C (p1 * p2) (t1 + t2) := by
  intro h1 h2 k i e he
  obtain ⟨R, hR1, hR2, hR3⟩ :=
    segment_trace_subtree_split m k i t1 t2 (List.lt_length_of_extract_succ_eq_singleton he)
  -- the intermediate states satisfying `A`
  obtain ⟨mid, hmid1, hmid2, hmid3⟩ := h1 k i e he
  rw [hR1, List.sublist_map_iff] at hmid1
  obtain ⟨S, hS, rfl⟩ := hmid1
  rw [hR3]
  refine satisfy_prob_lower_bound_weaken
    (satisfy_prob_lower_bound_flatten hS _ (fun r => p2 * r.2.2) fun r hr => ?_) ?_
  · -- from each intermediate state satisfying `A`, `B` holds with probability `p2`
    have hrR := hS.subset hr
    have hmid : r.2 ∈ segmentTraceSubtree m k i t1 := hR1 ▸ List.mem_map_of_mem hrR
    refine satisfy_prob_lower_bound_imp (fun e'' he'' hB => ?_) (h2 _ _ _ (hR2 r hrR))
    exact himp _ _ _ (segment_trace_elem_valid sgt he).1
      (segment_trace_subtree_single_root sgt he _ hmid)
      (segment_trace_subtree_single_root sgt (hR2 r hrR) _ he'')
      (hmid2 _ (List.mem_map_of_mem hr)) hB
  · rw [List.sum_map_mul_left]
    have : p1 * e.2 ≤ (S.map fun r => r.2.2).sum := by
      simpa [List.map_map, Function.comp_def] using hmid3
    calc p1 * p2 * e.2 = p2 * (p1 * e.2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this hp2

theorem bounded_eventual_bounded_prob_eventual {A B C : State → State → Prop} {t1 t2 : ℕ} {p : ℚ}
    (himp : ∀ s s' s'', sem.ValidState s → sem.Reachable s s' → sem.Reachable s' s'' →
      A s s' → B s' s'' → C s s'') :
    BoundedEventual m A t1 → BoundedProbEventual m B p t2 →
    BoundedProbEventual m C p (t1 + t2) := by
  intro h1 h2
  rcases le_or_gt 0 p with hp | hp
  · have := bounded_prob_eventual_bounded_prob_eventual sgt hp himp
      (bounded_eventual_implies_bounded_prob_eventual sgt h1) h2
    rwa [one_mul] at this
  · -- a negative lower bound holds trivially
    intro k i e he
    refine ⟨[], List.nil_sublist _, by simp, ?_⟩
    simpa using mul_nonpos_of_nonpos_of_nonneg hp.le (segment_trace_elem_valid sgt he).2

theorem bounded_prob_eventual_bounded_eventual {A B C : State → State → Prop} {t1 t2 : ℕ} {p : ℚ}
    (himp : ∀ s s' s'', sem.ValidState s → sem.Reachable s s' → sem.Reachable s' s'' →
      A s s' → B s' s'' → C s s'') :
    BoundedProbEventual m A p t1 → BoundedEventual m B t2 →
    BoundedProbEventual m C p (t1 + t2) := by
  intro h1 h2
  have := bounded_prob_eventual_bounded_prob_eventual sgt zero_le_one himp h1
    (bounded_eventual_implies_bounded_prob_eventual sgt h2)
  rwa [mul_one] at this

theorem bounded_eventual_imp {A B : State → State → Prop} {t : ℕ}
    (himp : ∀ s s', sem.ValidState s → sem.Reachable s s' → A s s' → B s s') :
    BoundedEventual m A t → BoundedEventual m B t := by
  intro h k i e he e' he'
  exact himp _ _ (segment_trace_elem_valid sgt he).1
    (segment_trace_subtree_single_root sgt he _ he') (h k i e he e' he')

theorem bounded_prob_eventual_imp {A B : State → State → Prop} {p : ℚ} {t : ℕ}
    (himp : ∀ s s', sem.ValidState s → sem.Reachable s s' → A s s' → B s s') :
    BoundedProbEventual m A p t → BoundedProbEventual m B p t := by
  intro h k i e he
  exact satisfy_prob_lower_bound_imp (fun e' he' hA => himp _ _ (segment_trace_elem_valid sgt he).1
    (segment_trace_subtree_single_root sgt he _ he') hA) (h k i e he)

omit sgt in
theorem bounded_eventual_true (t : ℕ) : BoundedEventual m (fun _ _ => True) t :=
  fun _ _ _ _ _ _ => trivial

omit sgt in
theorem always_true : Always m fun _ => True := by
  intro k i e he e' he'
  rw [segmentTraceSubtree, segmentTraceConcatRangeStart, segmentTraceConcatRangeStart,
    Nat.add_zero, he, List.mem_singleton] at he'
  exact ⟨congrArg Prod.fst he'.symm, trivial⟩

/-- If an eventual guarantee is stable (once it becomes true, it stays true), then the time bound
can be extended. -/
theorem bounded_eventual_extension {A : State → State → Prop} {t t' : ℕ}
    (himp : ∀ s s' s'', sem.ValidState s → sem.Reachable s s' → sem.Reachable s' s'' →
      A s s' → A s s'') :
    BoundedEventual m A t → t ≤ t' → BoundedEventual m A t' := by
  intro h hle
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact bounded_eventual_bounded_eventual sgt
    (fun s s' s'' hs h1 h2 hA _ => himp s s' s'' hs h1 h2 hA)
    h (bounded_eventual_true n)

theorem bounded_prob_eventual_extension {A : State → State → Prop} {p : ℚ} {t t' : ℕ}
    (himp : ∀ s s' s'', sem.ValidState s → sem.Reachable s s' → sem.Reachable s' s'' →
      A s s' → A s s'') :
    BoundedProbEventual m A p t → t ≤ t' → BoundedProbEventual m A p t' := by
  intro h hle
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact bounded_prob_eventual_bounded_eventual sgt
    (fun s s' s'' hs h1 h2 hA _ => himp s s' s'' hs h1 h2 hA) h (bounded_eventual_true n)

omit sgt in
theorem bounded_eventual_conjunction {A B : State → State → Prop} {t : ℕ} :
    BoundedEventual m A t → BoundedEventual m B t →
    BoundedEventual m (fun s s' => A s s' ∧ B s s') t :=
  fun h1 h2 k i e he e' he' => ⟨h1 k i e he e' he', h2 k i e he e' he'⟩

omit sgt in
theorem bounded_eventual_forall {ι : Type*} {A : ι → State → State → Prop} {t : ℕ} :
    (∀ x, BoundedEventual m (A x) t) ↔ BoundedEventual m (fun s s' => ∀ x, A x s s') t :=
  ⟨fun h k i e he e' he' x => h x k i e he e' he', fun h x k i e he e' he' => h k i e he e' he' x⟩

omit sgt in
theorem bounded_eventual_forall_with_cond {ι : Type*} {A : ι → State → State → Prop}
    {F : ι → Prop} {t : ℕ} :
    (∀ x, F x → BoundedEventual m (A x) t) ↔
      BoundedEventual m (fun s s' => ∀ x, F x → A x s s') t :=
  ⟨fun h k i e he e' he' x hx => h x hx k i e he e' he',
    fun h x hx k i e he e' he' => h k i e he e' he' x hx⟩

omit sgt in
private theorem sublist_inter_sum {L l1 l2 : Dist State} {A B : State → Prop}
    (hpos : ∀ e ∈ L, 0 ≤ e.2) (h1 : l1.Sublist L) (h2 : l2.Sublist L)
    (hA : ∀ e ∈ l1, A e.1) (hB : ∀ e ∈ l2, B e.1) :
    ∃ l3 : Dist State, l3.Sublist L ∧ (∀ e ∈ l3, A e.1 ∧ B e.1) ∧
      (l1.map Prod.snd).sum + (l2.map Prod.snd).sum - (L.map Prod.snd).sum ≤
        (l3.map Prod.snd).sum := by
  induction L generalizing l1 l2 with
  | nil => exact ⟨[], List.nil_sublist _, by simp,
      by simp [List.sublist_nil.1 h1, List.sublist_nil.1 h2]⟩
  | cons a L ih =>
    have ha : 0 ≤ a.2 := hpos a (by simp)
    have hpos' : ∀ e ∈ L, 0 ≤ e.2 := fun e he => hpos e (by simp [he])
    rw [List.sublist_cons_iff] at h1 h2
    rcases h1 with h1 | ⟨r1, rfl, h1⟩ <;> rcases h2 with h2 | ⟨r2, rfl, h2⟩
    · obtain ⟨l3, h31, h32, h33⟩ := ih hpos' h1 h2 hA hB
      refine ⟨l3, h31.cons _, h32, ?_⟩
      simp only [List.map_cons, List.sum_cons] at h33 ⊢
      linarith
    · obtain ⟨l3, h31, h32, h33⟩ := ih hpos' h1 h2 hA (fun e he => hB e (by simp [he]))
      refine ⟨l3, h31.cons _, h32, ?_⟩
      simp only [List.map_cons, List.sum_cons] at h33 ⊢
      linarith
    · obtain ⟨l3, h31, h32, h33⟩ := ih hpos' h1 h2 (fun e he => hA e (by simp [he])) hB
      refine ⟨l3, h31.cons _, h32, ?_⟩
      simp only [List.map_cons, List.sum_cons] at h33 ⊢
      linarith
    · obtain ⟨l3, h31, h32, h33⟩ := ih hpos' h1 h2 (fun e he => hA e (by simp [he]))
        (fun e he => hB e (by simp [he]))
      refine ⟨a :: l3, h31.cons_cons _, ?_, ?_⟩
      · intro e he
        rcases List.mem_cons.1 he with rfl | he
        · exact ⟨hA _ (by simp), hB _ (by simp)⟩
        · exact h32 e he
      · simp only [List.map_cons, List.sum_cons] at h33 ⊢
        linarith

theorem bounded_prob_eventual_conjunction {A B : State → State → Prop} {p1 p2 : ℚ} {t : ℕ} :
    BoundedProbEventual m A p1 t → BoundedProbEventual m B p2 t →
    BoundedProbEventual m (fun s s' => A s s' ∧ B s s') (p1 + p2 - 1) t := by
  intro h1 h2 k i e he
  obtain ⟨l1, h11, h12, h13⟩ := h1 k i e he
  obtain ⟨l2, h21, h22, h23⟩ := h2 k i e he
  have hpos : ∀ e' ∈ segmentTraceSubtree m k i t, 0 ≤ e'.2 := fun e' he' =>
    segment_trace_prob_valid sgt (k + t) e' (List.mem_of_mem_extract he')
  obtain ⟨l3, h31, h32, h33⟩ := sublist_inter_sum hpos h11 h21 h12 h22
  rw [segment_trace_subtree_prob_sum sgt he] at h33
  exact ⟨l3, h31, h32, by linarith⟩

end SegmentTrace

/-! ### Refinement between segmented traces -/

section Refinement

variable {State State' State'' : Type*}
  {sem : Semantics State} {P : ProbSemantics sem}
  {sem' : Semantics State'} {P' : ProbSemantics sem'}
  {sem'' : Semantics State''} {P'' : ProbSemantics sem''}

/-- The segmented traces `m1` and `m2` have the same shape, with corresponding states related by
`refine` and corresponding probabilities equal. -/
def SgtRefinement (m1 : ℕ → List (Dist State)) (m2 : ℕ → List (Dist State'))
    (refine : State → State' → Prop) : Prop :=
  ∀ k, List.Forall₂ (List.Forall₂ fun e1 e2 => refine e1.1 e2.1 ∧ e1.2 = e2.2) (m1 k) (m2 k)

private theorem forall₂_exists_of_mem {α β : Type*} {R : α → β → Prop} {l1 : List α}
    {l2 : List β} (h : List.Forall₂ R l1 l2) {b : β} (hb : b ∈ l2) : ∃ a ∈ l1, R a b := by
  induction h with
  | nil => cases hb
  | cons hr _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨a, ha, hab⟩ := ih hb
      exact ⟨a, List.mem_cons_of_mem _ ha, hab⟩

private theorem forall₂_comp_mem {α β γ : Type*} {R : α → β → Prop} {S : β → γ → Prop}
    {T : α → γ → Prop} {l1 : List α} {l2 : List β} {l3 : List γ}
    (h12 : List.Forall₂ R l1 l2) (h23 : List.Forall₂ S l2 l3)
    (himp : ∀ a ∈ l1, ∀ b ∈ l2, ∀ c ∈ l3, R a b → S b c → T a c) : List.Forall₂ T l1 l3 := by
  induction h12 generalizing l3 with
  | nil => cases h23; exact .nil
  | cons hr _ ih =>
    cases h23 with
    | cons hs h23 =>
      exact .cons (himp _ List.mem_cons_self _ List.mem_cons_self _ List.mem_cons_self hr hs)
        (ih h23 fun a ha b hb c hc => himp a (List.mem_cons_of_mem _ ha) b
          (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc))

/-- Related distributions have the same total probability. -/
private theorem forall₂_prob_sum_eq {refine : State → State' → Prop} {l1 : Dist State}
    {l2 : Dist State'} (h : List.Forall₂ (fun e1 e2 => refine e1.1 e2.1 ∧ e1.2 = e2.2) l1 l2) :
    (l1.map Prod.snd).sum = (l2.map Prod.snd).sum := by
  induction h with
  | nil => rfl
  | cons hr _ ih => simp [hr.2, ih]

/-- A sublist of one side of a `Forall₂` relation has a related sublist on the other side. -/
private theorem forall₂_sublist {α β : Type*} {R : α → β → Prop} {L1 : List α} {L2 : List β}
    (h : List.Forall₂ R L1 L2) {l1 : List α} (hl1 : l1.Sublist L1) :
    ∃ l2 : List β, l2.Sublist L2 ∧ List.Forall₂ R l1 l2 := by
  induction h generalizing l1 with
  | nil => exact ⟨[], .slnil, List.sublist_nil.1 hl1 ▸ .nil⟩
  | cons hr _ ih =>
    rcases List.sublist_cons_iff.1 hl1 with hl1 | ⟨r, rfl, hl1'⟩
    · obtain ⟨l2, h1, h2⟩ := ih hl1
      exact ⟨l2, h1.cons _, h2⟩
    · obtain ⟨l2, h1, h2⟩ := ih hl1'
      exact ⟨_ :: l2, h1.cons_cons _, .cons hr h2⟩

private theorem forall₂_map_length_eq {α β : Type*} {R : α → β → Prop} {l1 : List (List α)}
    {l2 : List (List β)} (h : List.Forall₂ (List.Forall₂ R) l1 l2) :
    l1.map List.length = l2.map List.length := by
  induction h with
  | nil => rfl
  | cons hr _ ih => simp [hr.length_eq, ih]

private theorem sgt_refinement_sym' {S1 S2 : Type*} {n1 : ℕ → List (Dist S1)}
    {n2 : ℕ → List (Dist S2)} {A : S1 → S2 → Prop} (h : SgtRefinement n1 n2 A) :
    SgtRefinement n2 n1 fun st st' => A st' st := fun k =>
  List.Forall₂.flip ((h k).imp fun _ _ hx =>
    List.Forall₂.flip (hx.imp fun _ _ hab => ⟨hab.1, hab.2.symm⟩))

variable {m1 : ℕ → List (Dist State)} {m2 : ℕ → List (Dist State')}
  {refine : State → State' → Prop}

theorem sgt_refine_concat_range_start_eq' (href : SgtRefinement m1 m2 refine) (k i : ℕ) :
    timeStepConcatRangeStart i (m1 k) = timeStepConcatRangeStart i (m2 k) := by
  have hlen : (m1 k).map List.length = (m2 k).map List.length := forall₂_map_length_eq (href k)
  simp only [timeStepConcatRangeStart, List.map_take, hlen]

theorem sgt_refine_concat_range_start_eq (href : SgtRefinement m1 m2 refine) (k i t : ℕ) :
    segmentTraceConcatRangeStart m1 k i t = segmentTraceConcatRangeStart m2 k i t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [segmentTraceConcatRangeStart, ih, sgt_refine_concat_range_start_eq' href]

theorem sgt_refine_concat (href : SgtRefinement m1 m2 refine) (k : ℕ) :
    List.Forall₂ (fun e1 e2 => refine e1.1 e2.1 ∧ e1.2 = e2.2) (m1 k).flatten (m2 k).flatten :=
  List.rel_flatten (href k)

/-- Rocq: `sgt_refine_contiguous_sublist`. -/
theorem sgt_refine_extract (href : SgtRefinement m1 m2 refine) (k i j : ℕ) :
    List.Forall₂ (fun e1 e2 => refine e1.1 e2.1 ∧ e1.2 = e2.2)
      ((m1 k).flatten.extract i j) ((m2 k).flatten.extract i j) :=
  List.forall₂_take _ (List.forall₂_drop _ (sgt_refine_concat href k))

theorem sgt_refine_subtree (href : SgtRefinement m1 m2 refine) (k i t : ℕ) :
    List.Forall₂ (fun e1 e2 => refine e1.1 e2.1 ∧ e1.2 = e2.2)
      (segmentTraceSubtree m1 k i t) (segmentTraceSubtree m2 k i t) := by
  unfold segmentTraceSubtree
  rw [sgt_refine_concat_range_start_eq href, sgt_refine_concat_range_start_eq href]
  exact sgt_refine_extract href _ _ _

/-- The element of `m1` corresponding to an element `e` of `m2`. -/
private theorem sgt_refine_elem (href : SgtRefinement m1 m2 refine) {k i : ℕ} {e : State' × ℚ}
    (he : (m2 k).flatten.extract i (i + 1) = [e]) :
    ∃ e1, (m1 k).flatten.extract i (i + 1) = [e1] ∧ refine e1.1 e.1 ∧ e1.2 = e.2 := by
  have h := sgt_refine_extract href k i (i + 1)
  rw [he, List.forall₂_cons_right_iff] at h
  obtain ⟨e1, u, hr, hu, heq⟩ := h
  rw [List.forall₂_nil_right_iff] at hu
  subst hu
  exact ⟨e1, heq, hr⟩

theorem bounded_eventual_refine (sgt1 : SegmentTrace P m1) (sgt2 : SegmentTrace P' m2)
    (href : SgtRefinement m1 m2 refine) {A : State → State → Prop} {B : State' → State' → Prop}
    {t : ℕ}
    (himp : ∀ s1 s1' s2 s2', sem.ValidState s1 → sem.Reachable s1 s1' → A s1 s1' →
      sem'.ValidState s2 → sem'.Reachable s2 s2' → refine s1 s2 → refine s1' s2' → B s2 s2') :
    BoundedEventual m1 A t → BoundedEventual m2 B t := by
  intro h k i e he e' he'
  obtain ⟨e1, he1, hr, -⟩ := sgt_refine_elem href he
  obtain ⟨e1', he1', hr'⟩ := forall₂_exists_of_mem (sgt_refine_subtree href k i t) he'
  exact himp _ _ _ _ (segment_trace_elem_valid sgt1 he1).1
    (segment_trace_subtree_single_root sgt1 he1 _ he1') (h k i e1 he1 e1' he1')
    (segment_trace_elem_valid sgt2 he).1 (segment_trace_subtree_single_root sgt2 he _ he')
    hr hr'.1

theorem bounded_prob_eventual_refine (sgt1 : SegmentTrace P m1) (sgt2 : SegmentTrace P' m2)
    (href : SgtRefinement m1 m2 refine) {A : State → State → Prop} {B : State' → State' → Prop}
    {p : ℚ} {t : ℕ}
    (himp : ∀ s1 s1' s2 s2', sem.ValidState s1 → sem.Reachable s1 s1' → A s1 s1' →
      sem'.ValidState s2 → sem'.Reachable s2 s2' → refine s1 s2 → refine s1' s2' → B s2 s2') :
    BoundedProbEventual m1 A p t → BoundedProbEventual m2 B p t := by
  intro h k i e he
  obtain ⟨e1, he1, hr, hp⟩ := sgt_refine_elem href he
  obtain ⟨l1, h11, h12, h13⟩ := h k i e1 he1
  obtain ⟨l2, h21, h22⟩ := forall₂_sublist (sgt_refine_subtree href k i t) h11
  refine ⟨l2, h21, fun e' he' => ?_, by rw [← hp, ← forall₂_prob_sum_eq h22]; exact h13⟩
  obtain ⟨e1', he1', hr'⟩ := forall₂_exists_of_mem h22 he'
  exact himp _ _ _ _ (segment_trace_elem_valid sgt1 he1).1
    (segment_trace_subtree_single_root sgt1 he1 _ (h11.subset he1')) (h12 e1' he1')
    (segment_trace_elem_valid sgt2 he).1
    (segment_trace_subtree_single_root sgt2 he _ (h21.subset he')) hr hr'.1

theorem sgt_refinement_sym {A : State → State' → Prop} :
    SgtRefinement m1 m2 A ↔ SgtRefinement m2 m1 fun st st' => A st' st :=
  ⟨sgt_refinement_sym', sgt_refinement_sym'⟩

theorem sgt_refinement_trans {m3 : ℕ → List (Dist State'')} (sgt1 : SegmentTrace P m1)
    (sgt2 : SegmentTrace P' m2) (sgt3 : SegmentTrace P'' m3) {A : State → State' → Prop}
    {B : State' → State'' → Prop} {C : State → State'' → Prop} :
    SgtRefinement m1 m2 A → SgtRefinement m2 m3 B →
    (∀ st st' st'', sem.ValidState st → sem'.ValidState st' → sem''.ValidState st'' →
      A st st' → B st' st'' → C st st'') →
    SgtRefinement m1 m3 C := by
  intro h12 h23 himp k
  refine forall₂_comp_mem (h12 k) (h23 k) fun x1 hx1 x2 hx2 x3 hx3 hx12 hx23 => ?_
  refine forall₂_comp_mem hx12 hx23 fun a ha b hb c hc hab hbc => ⟨?_, hab.2.trans hbc.2⟩
  exact himp _ _ _ (segment_trace_state_valid sgt1 k a (List.mem_flatten.2 ⟨x1, hx1, ha⟩))
    (segment_trace_state_valid sgt2 k b (List.mem_flatten.2 ⟨x2, hx2, hb⟩))
    (segment_trace_state_valid sgt3 k c (List.mem_flatten.2 ⟨x3, hx3, hc⟩)) hab.1 hbc.1

end Refinement

/-! ### Subsystems

A special case of refinement is embedding one transition system into another. -/

section Subsystem

variable {State State' : Type*} {sem : Semantics State} {P : ProbSemantics sem}
  {sem' : Semantics State'} {P' : ProbSemantics sem'} (f : State → State')

/-- The image of a segmented trace under `f`. -/
def sgtSubsysMap (m : ℕ → List (Dist State)) : ℕ → List (Dist State') :=
  fun k => (m k).map fun l => l.map fun e => (f e.1, e.2)

variable {f} {m : ℕ → List (Dist State)}

private theorem sgt_subsys_flatten (k : ℕ) :
    (sgtSubsysMap f m k).flatten = (m k).flatten.map fun e => (f e.1, e.2) := by
  simp [sgtSubsysMap, List.map_flatten]

theorem sgt_subsys (subsys_valid : ∀ st, sem.ValidState st → sem'.ValidState (f st))
    (subsys_reachable : ∀ st st', sem.ValidState st → P.transition st st' →
      P'.Reachable [(f st, 1)] (st'.map fun s => (f s.1, s.2)))
    (sgt : SegmentTrace P m) : SegmentTrace P' (sgtSubsysMap f m) where
  init_prob_valid e he := by
    rw [sgt_subsys_flatten] at he
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
    exact sgt.init_prob_valid e0 he0
  init_state_valid e he := by
    rw [sgt_subsys_flatten] at he
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
    exact subsys_valid _ (sgt.init_state_valid e0 he0)
  step_valid k := by
    rw [sgt_subsys_flatten]
    refine List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
      (forall₂_imp_mem (sgt.step_valid k) fun e he x _ hreach => ?_))
    simpa using reachable_dist_subsystem' (P := P) (P' := P') f subsys_reachable
      (d := [e]) (by simpa using segment_trace_state_valid sgt k e he) hreach

theorem sgt_subsys_refinement : SgtRefinement m (sgtSubsysMap f m) fun st st' => st' = f st := by
  intro k
  refine List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun l _ => ?_)
  exact List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun _ _ => ⟨rfl, rfl⟩)

end Subsystem
