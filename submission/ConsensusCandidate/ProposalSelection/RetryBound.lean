import Consensus.Model.SegmentTrace

namespace ConsensusCandidate.ProposalSelection

open Semantics

section

variable {S : Type} {sem : Semantics S} {P : ProbSemantics sem} {m : ℕ → List (Dist S)}

private theorem weighted_sublist {α : Type} {weight : α → ℚ} {l r : List α}
    (h : l.Sublist r) (positive : ∀ x ∈ r, 0 ≤ weight x) :
    (l.map weight).sum ≤ (r.map weight).sum := by
  induction h with
  | slnil => simp
  | cons a h ih =>
    have ha := positive a List.mem_cons_self
    have ht := ih (fun x hx => positive x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons]
    linarith
  | cons_cons a h ih =>
    have ht := ih (fun x hx => positive x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (le_refl (weight a)) ht

/-- Repeat a uniformly positive progress attempt. Each attempt may have a
different adversarial schedule. Successful attempts are preserved by reachability. -/
theorem retry_bound (sgt : SegmentTrace P m) {enabled done : S → Prop} {p : ℚ} {delay : ℕ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (enable_mono : ∀ {s t}, sem.Reachable s t → enabled s → enabled t)
    (done_mono : ∀ {s t}, sem.Reachable s t → done s → done t)
    (attempt : BoundedProbEventual m (fun s t => enabled s → done t) p delay)
    (count : ℕ) :
    BoundedProbEventual m (fun s t => enabled s → done t) (1 - (1 - p) ^ count)
      (count * delay) := by
  classical
  induction count with
  | zero =>
    intro k i e he
    exact ⟨[], List.nil_sublist _, by simp, by simp⟩
  | succ count ih =>
    rw [Nat.succ_mul]
    intro k i e he
    by_cases henabled : enabled e.1
    · obtain ⟨M, hM, hCut, hEnd⟩ := segment_trace_subtree_split m k i (count * delay) delay
        (List.lt_length_of_extract_succ_eq_singleton he)
      let success := M.filter fun x => decide (done x.2.1)
      let chance := fun x : ℕ × (S × ℚ) => p * x.2.2 +
        (if done x.2.1 then (1 - p) * x.2.2 else 0)
      have hprev : (1 - (1 - p) ^ count) * e.2 ≤ (success.map fun x => x.2.2).sum := by
        obtain ⟨prior, hsub, hdone, hpast⟩ := ih k i e he
        rw [hM, List.sublist_map_iff] at hsub
        obtain ⟨L, hL, rfl⟩ := hsub
        have hgood : ∀ x ∈ L, done x.2.1 := fun x hx =>
          hdone x.2 (List.mem_map_of_mem hx) henabled
        have hSubGood : L.Sublist success := by
          have hEq : L.filter (fun x => decide (done x.2.1)) = L :=
            List.filter_eq_self.2 fun x hx => decide_eq_true (hgood x hx)
          simpa [success, hEq] using hL.filter (fun x => decide (done x.2.1))
        have hnonneg : ∀ x ∈ success, 0 ≤ x.2.2 := by
          intro x hx
          have hmembership : x.2 ∈ segmentTraceSubtree m k i (count * delay) :=
            hM ▸ List.mem_map_of_mem ((List.mem_filter.1 hx).1)
          exact segment_trace_prob_valid sgt _ _ (List.mem_of_mem_extract hmembership)
        exact (by simpa [List.map_map, Function.comp_def] using hpast : _ ≤ _).trans
          (weighted_sublist hSubGood hnonneg)
      have htotal : (M.map fun x => x.2.2).sum = e.2 := by
        simpa [hM, List.map_map, Function.comp_def] using
          segment_trace_subtree_prob_sum (t := count * delay) sgt he
      have sum_chances (L : List (ℕ × (S × ℚ))) : (L.map chance).sum =
          p * (L.map fun x => x.2.2).sum +
            (1 - p) * ((L.filter fun x => decide (done x.2.1)).map fun x => x.2.2).sum := by
        induction L with
        | nil => simp
        | cons x L ih =>
          by_cases hd : done x.2.1 <;> simp [chance, hd] at ih ⊢ <;> rw [ih] <;> ring
      have hsum := sum_chances M
      rw [hEnd]
      refine satisfy_prob_lower_bound_weaken
        (satisfy_prob_lower_bound_flatten (List.Sublist.refl M) _ chance ?_) ?_
      · intro x hx
        have hx' : x.2 ∈ segmentTraceSubtree m k i (count * delay) :=
          hM ▸ List.mem_map_of_mem hx
        have hr := segment_trace_subtree_single_root sgt he _ hx'
        by_cases hd : done x.2.1
        · apply satisfy_prob_lower_bound_weaken
            (satisfy_prob_lower_bound_forall (fun e' he' _ =>
              done_mono (segment_trace_subtree_single_root sgt (hCut x hx) _ he') hd))
          rw [segment_trace_subtree_prob_sum sgt (hCut x hx)]
          simp only [chance, if_pos hd]
          linarith
        · have ha := attempt _ _ _ (hCut x hx)
          have hb := satisfy_prob_lower_bound_imp (B := fun t => enabled e.1 → done t)
            (fun _ _ success _ => success (enable_mono hr henabled)) ha
          simpa [chance, hd] using hb
      · rw [hsum, htotal, pow_succ]
        have h := mul_le_mul_of_nonneg_left hprev (show 0 ≤ 1 - p by linarith)
        nlinarith
    · have hall := satisfy_prob_lower_bound_forall (A := fun t => enabled e.1 → done t)
        (d := segmentTraceSubtree m k i (count * delay + delay)) (by simp [henabled])
      rw [segment_trace_subtree_prob_sum sgt he] at hall
      apply satisfy_prob_lower_bound_weaken hall
      have hn : 0 ≤ (1 - p) ^ (count + 1) := pow_nonneg (by linarith) _
      nlinarith [(segment_trace_elem_valid sgt he).2]

end

end ConsensusCandidate.ProposalSelection
