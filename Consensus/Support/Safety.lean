import Consensus.Requirements.Safety
import Consensus.Support.Refinement
import Consensus.Support.TraceLifting

/-! Generic safety and trace-existence consequences of the frozen refinement obligations. -/
open Semantics
variable [ConsensusInputConfig] [ConsensusParticipant] [ConsensusParticipantIsByz] [AsksConfig]

namespace MvaRefinement
variable {I : MvaImpl} (R : MvaRefinement I)

theorem local_steps_prob (st : MvaState) (D : Dist MvaState)
    (h : mvaProbLSem.Reachable [(st, 1)] D) :
    mvaProbSem.Reachable [(st, 1)] D := by
  have hsub : ∀ s d, mvaProbLSem.transition s d →
      mvaProbSem.Reachable [(s, 1)] (d.map fun e => (id e.1, e.2)) := by
    intro s d hs
    cases hs with
    | setValue h1 h2 => simpa using single_reach mvaProbSem (.setValue h1 h2)
    | byzPropose h1 h2 =>
      simpa using single_reach mvaProbSem (.propose h1 (by
        intro hh
        simp [hh] at h2))
  simpa using ProbSemantics.reachable_dist_subsystem id hsub h

theorem prob_sim {st : I.State} {stM : MvaState} {D : Dist I.State}
    (hv : I.sem.ValidState st) (hm : mvaSem.ValidState stM) (hr : R.refine st stM)
    (hs : I.probSem.transition st D) :
    ∃ DM, mvaProbSem.Reachable [(stM, 1)] DM ∧
      List.Forall₂ (fun e e' => R.refine e.1 e'.1 ∧ e.2 = e'.2) D DM := by
  cases hs with
  | addValidVote hn hh =>
    exact ⟨[(_, 1)], single_reach mvaProbSem (.addValidVote hn),
      .cons ⟨R.refine_add_valid_vote _ _ _ _ hv hm hr hn hh, rfl⟩ .nil⟩
  | @propose nid v _ hn hh =>
    by_cases hp : nid ∈ stM.proposals.map Prod.fst
    · refine ⟨[(stM, 1)], .refl, .cons ⟨?_, rfl⟩ .nil⟩
      simpa [hp] using R.refine_propose _ _ _ _ hv hm hr hn hh
    · refine ⟨[(stM.propose nid v, 1)], single_reach mvaProbSem (.propose hn (fun _ => hp)),
        .cons ⟨?_, rfl⟩ .nil⟩
      simpa [hp] using R.refine_propose _ _ _ _ hv hm hr hn hh
  | «return» hn hh hret =>
    obtain ⟨hvM, hvote, href⟩ := R.refine_try_return _ _ _ _ hv hm hr hn hh hret
    exact ⟨[(_, 1)], single_reach mvaProbSem (.addReturn hvM hvote),
      .cons ⟨href, rfl⟩ .nil⟩
  | ofLocal hs =>
    obtain ⟨DM, hreach, hrel⟩ := R.refine_local _ _ _ hv hm hr hs
    exact ⟨DM, local_steps_prob _ _ hreach, hrel⟩

theorem step_sim {st st' : I.State} {stM : MvaState}
    (hv : I.sem.ValidState st) (hm : mvaSem.ValidState stM) (hr : R.refine st stM)
    (hs : I.sem.step st st') :
    ∃ stM', mvaSem.Reachable stM stM' ∧ R.refine st' stM' := by
  have hstep : ∃ D, I.probSem.transition st D ∧ ∃ e ∈ D, e.1 = st' := by
    cases hs with
    | addValidVote hn hh => exact ⟨_, .addValidVote hn hh, _, List.mem_singleton_self _, rfl⟩
    | propose hn hh => exact ⟨_, .propose hn hh, _, List.mem_singleton_self _, rfl⟩
    | «return» hn hh hret =>
      exact ⟨_, .return hn hh hret, _, List.mem_singleton_self _, rfl⟩
    | ofLocal hs he => exact ⟨_, .ofLocal hs, _, he, rfl⟩
  obtain ⟨D, hD, e, he, rfl⟩ := hstep
  obtain ⟨DM, hreach, hrel⟩ := R.prob_sim hv hm hr hD
  obtain ⟨eM, heM, hrM⟩ := forall₂_mem_left hrel he
  exact ⟨eM.1, ProbSemantics.reachable_dist_single_root hreach _ heM, hrM.1⟩

theorem reach_sim {st st' : I.State} {stM : MvaState}
    (hv : I.sem.ValidState st) (hm : mvaSem.ValidState stM) (hr : R.refine st stM)
    (hs : I.sem.Reachable st st') :
    ∃ stM', mvaSem.Reachable stM stM' ∧ R.refine st' stM' := by
  induction hs with
  | refl => exact ⟨stM, .refl, hr⟩
  | tail hreach hstep ih =>
    obtain ⟨sM, hM, hR⟩ := ih
    obtain ⟨sM', hM', hR'⟩ :=
      R.step_sim (valid_reach_valid hv hreach) (valid_reach_valid hm hM) hR hstep
    exact ⟨sM', hM.trans hM', hR'⟩

theorem state_exists (st : I.State) (hv : I.sem.ValidState st) :
    ∃ stM, mvaSem.ValidState stM ∧ R.refine st stM := by
  obtain ⟨stM, hM, hR⟩ :=
    R.reach_sim .init .init R.refine_init (valid_init_reachable.mp hv)
  exact ⟨stM, valid_reach_valid .init hM, hR⟩

/-- Liveness cannot be satisfied merely by choosing a refinement with no related traces. -/
theorem trace_exists {m : ℕ → List (Dist I.State)} (sgt : SegmentTrace I.probSem m) :
    ∃ mM, SegmentTrace mvaProbSem mM ∧ SgtRefinement m mM R.refine := by
  obtain ⟨mM, hM, hr⟩ := sgt_lift sgt R.refine R.state_exists
    (fun _ _ _ hv hm hr hs => R.prob_sim hv hm hr hs)
  exact ⟨mM, hM, sgt_refinement_imp hr (fun _ _ h => h.1)⟩

include R in
theorem agreement : Consensus.Agreement I := by
  intro st st' hv hreach n n' v v' hn hh hn' hh' hret hret'
  obtain ⟨sM, hM, hr⟩ := R.state_exists st hv
  have hval := (R.refine_try_return n v st sM hv hM hr hn hh hret).1
  obtain ⟨sM', hreachM, hr'⟩ := R.reach_sim hv hM hr hreach
  have hval' := (R.refine_try_return n' v' st' sM'
    (valid_reach_valid hv hreach) (valid_reach_valid hM hreachM) hr' hn' hh' hret').1
  exact Option.some.inj ((mva_value_mono hreachM v hval).symm.trans hval')

theorem validity : Consensus.Validity I R := by
  intro st stM hv hm hr n v hn hh hret
  obtain ⟨hval, hvote, _⟩ := R.refine_try_return n v st stM hv hm hr hn hh hret
  exact ⟨mva_value_proposed hm v hval, hvote⟩

end MvaRefinement
