import Consensus.Model.SegmentTrace

namespace ConsensusCandidate.ProposalSelection

open Semantics

section

variable {S : Type} {sem : Semantics S} {P : ProbSemantics sem}

open Classical in
/-- Weight good branches by the probability of the remaining designated coin outcomes. -/
noncomputable def coinPotential (good : S → Prop) (remaining : S → ℕ) (s : S) : ℚ :=
  if good s then (1 / 2 : ℚ) ^ remaining s else 0

theorem coinPotential_nonneg (good : S → Prop) (remaining : S → ℕ) (s : S) :
    0 ≤ coinPotential good remaining s := by
  classical
  unfold coinPotential
  split <;> positivity

theorem coinPotential_mono (good : S → Prop) (remaining : S → ℕ) {s t : S}
    (hs : good s) (ht : good t) (h : remaining t ≤ remaining s) :
    coinPotential good remaining s ≤ coinPotential good remaining t := by
  classical
  simp only [coinPotential, if_pos hs, if_pos ht]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem coinPotential_coin (good : S → Prop) (remaining : S → ℕ) {s t u : S}
    (ht : good t) (progress : remaining t < remaining s) :
    coinPotential good remaining s ≤
      coinPotential good remaining t * (1 / 2) + coinPotential good remaining u * (1 / 2) := by
  classical
  have hu := coinPotential_nonneg good remaining u
  by_cases hs : good s
  · have hpower : (1 / 2 : ℚ) ^ remaining s ≤ (1 / 2 : ℚ) ^ (remaining t + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hmain : coinPotential good remaining s ≤ coinPotential good remaining t * (1 / 2) := by
      simpa only [coinPotential, if_pos hs, if_pos ht, pow_succ] using hpower
    exact hmain.trans (le_add_of_nonneg_right (mul_nonneg hu (by norm_num)))
  · have hz : coinPotential good remaining s = 0 := by simp [coinPotential, hs]
    rw [hz]
    have ht' := coinPotential_nonneg good remaining t
    positivity

/-- A submartingale with bounded coin potential gives a probability lower bound
over a finite scheduler execution, without a bound on its number of steps. -/
theorem coin_budget_reachable (good : S → Prop) (remaining : S → ℕ)
    (steps : ∀ s D, sem.ValidState s → P.transition s D →
      coinPotential good remaining s ≤ (D.map fun e => coinPotential good remaining e.1 * e.2).sum)
    {s : S} {q : ℚ} {D : Dist S} (hs : sem.ValidState s) (hq : 0 ≤ q)
    (hg : good s) (hr : P.Reachable [(s, q)] D) :
    SatisfyProbLowerBound good D ((1 / 2 : ℚ) ^ remaining s * q) := by
  classical
  have h := ProbSemantics.reachable_dist_submartingale_mono' (P := P) (coinPotential good remaining)
    steps (by simpa using hq) (by simpa using hs) hr
  let kept := D.filter fun e => decide (good e.1)
  refine ⟨kept, List.filter_sublist, ?_, ?_⟩
  · intro e he
    exact of_decide_eq_true (List.mem_filter.1 he).2
  · have nonneg := ProbSemantics.reachable_dist_nonneg (P := P) (by simpa using hq) hr
    have bound : ∀ L : Dist S, (∀ e ∈ L, 0 ≤ e.2) →
        (L.map fun e => coinPotential good remaining e.1 * e.2).sum ≤
          ((L.filter fun e => decide (good e.1)).map Prod.snd).sum := by
      intro L
      induction L with
      | nil => simp
      | cons e L ih =>
        intro hnn
        have ht := ih (fun x hx => hnn x (List.mem_cons_of_mem _ hx))
        by_cases he : good e.1
        · have hpow : (1 / 2 : ℚ) ^ remaining e.1 ≤ 1 :=
            pow_le_one₀ (by norm_num) (by norm_num)
          have hhead := mul_le_mul_of_nonneg_right hpow (hnn e List.mem_cons_self)
          simp [coinPotential, he] at hhead ht ⊢
          exact add_le_add hhead ht
        · simpa [coinPotential, he] using ht
    have start : (1 / 2 : ℚ) ^ remaining s * q ≤
        (D.map fun e => coinPotential good remaining e.1 * e.2).sum := by
      simpa [coinPotential, hg] using h
    exact start.trans (bound D nonneg)

end

end ConsensusCandidate.ProposalSelection
