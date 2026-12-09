import ConsensusCandidate.ProposalSelection.FairOutputs
import ConsensusCandidate.ProposalSelection.FairBroadcasts
import ConsensusCandidate.ProposalSelection.ValidationEvidence
import Consensus.Requirements.Liveness
import ConsensusCandidate.ProposalSelection.RetryBound
import Mathlib.Algebra.Order.Archimedean.Basic

namespace ConsensusCandidate.ProposalSelection

open Semantics Byzantine MvaImplWithRBC

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig]

private abbrev J (f : ℕ) := withReliableBroadcast f
private abbrev Net (f : ℕ) := (J f).withBracha

attribute [local instance_reducible] withReliableBroadcast

def AllSelected (f : ℕ) (s : (Net f).State) : Prop :=
  ∀ n ∈ participants, nodeIsByz n = false →
    ∃ v, ((Net f).node s n).1.selected (List.range (3 * f + 1)) = some v

def InputsSupplied (f : ℕ) (s : (Net f).State) : Prop :=
  ∀ n ∈ participants, nodeIsByz n = false → ∃ v, ((Net f).node s n).1.ownProposal = some v

theorem choice_after_reach {f : ℕ} {s t : (Net f).State} (hvalid : (Net f).sem.ValidState s)
    (h : (Net f).sem.Reachable s t) (n : ℕ) :
    ChoicesGrow ((Net f).node s n).1 ((Net f).node t n).1 ∧
      ((Net f).node s n).1.validVotes ⊆ ((Net f).node t n).1.validVotes := by
  obtain ⟨u, hu, simS⟩ := sim_reach (J := J f) sim_init (valid_init_reachable.1 hvalid)
  obtain ⟨v, huv, simT⟩ := sim_reach simS h
  rw [simS.node, simT.node]
  exact reach_preserves_choices huv n

theorem AllSelected.reach {f : ℕ} {s t : (Net f).State} (hvalid : (Net f).sem.ValidState s)
    (h : (Net f).sem.Reachable s t) (hs : AllSelected f s) : AllSelected f t := by
  intro n hn hh
  obtain ⟨v, hv⟩ := hs n hn hh
  exact ⟨v, (choice_after_reach hvalid h n).1.selected hv⟩

private theorem concrete_selected_validated {f : ℕ} [StandardConfig f]
    {s : (Net f).State} (hvalid : (Net f).sem.ValidState s) (n : ℕ) {v : ConsensusVal}
    (hs : ((Net f).node s n).1.selected (List.range (3 * f + 1)) = some v) :
    ∃ source ∈ participants, nodeIsByz source = false ∧ v ∈ ((Net f).node s source).1.validVotes := by
  obtain ⟨t, ht, sim⟩ := sim_reach (J := J f) sim_init (valid_init_reachable.1 hvalid)
  rw [sim.node] at hs
  obtain ⟨source, hp, hh, hv⟩ := selected_has_honest_validation (valid_init_reachable.2 ht) hs
  exact ⟨source, hp, hh, (congrArg Node.validVotes (sim.node source)).symm ▸ hv⟩

/-- Once all honest nodes have selected a proposal, validation propagation and
fair return polling complete the operation within their stated delays. -/
theorem fair_return_after_selection {f : ℕ} [StandardConfig f]
    {m : ℕ → List (Dist (Net f).State)} {bigStep smallStep : ℕ}
    (fair : FairNetworkTrace (Net f) m bigStep smallStep)
    {mM : ℕ → List (Dist MvaState)} (sgtM : SegmentTrace mvaProbSem mM)
    (linked : SgtRefinement m mM (networkRefinement f).refine)
    {voteDelay : ℕ} (spread : BoundedEventual mM Consensus.ValidationSpread voteDelay) :
    BoundedEventual m (fun s t => AllSelected f s →
      ∀ n ∈ participants, nodeIsByz n = false → Returned f t n) (voteDelay + smallStep) := by
  have networkSpread : BoundedEventual m (fun s t => ∀ n ∈ participants,
      nodeIsByz n = false → ∀ h ∈ participants, nodeIsByz h = false → ∀ v,
      v ∈ ((Net f).node s h).1.validVotes → v ∈ ((Net f).node t n).1.validVotes) voteDelay := by
    refine bounded_eventual_refine sgtM fair.sgt (sgt_refinement_sym.1 linked) ?_ spread
    intro sM tM s t _ _ hspread _ _ hs ht n hn hh h hp hhon v hvote
    exact (link_input ht n v hn hh).2.2
      (hspread h n v hp hhon hn hh (.inl ((link_input hs h v hp hhon).2.1 hvote)))
  refine bounded_eventual_bounded_eventual fair.sgt ?_ networkSpread (fair_poll_return fair)
  intro s mid t hv hreach _ hspread hreturns selected
  apply hreturns
  intro u hu n hn hh
  obtain ⟨v, hsel⟩ := selected n hn hh
  obtain ⟨source, hp, hhon, hvalid⟩ := concrete_selected_validated hv n hsel
  have hmid := valid_reach_valid hv hreach
  have votemid := hspread n hn hh source hp hhon v hvalid
  have vote := (choice_after_reach hmid hu n).2 votemid
  have output := (choice_after_reach hv (hreach.trans hu) n).1.selected hsel
  refine ⟨v, ?_⟩
  change ((Net f).node u n).1.result (List.range (3 * f + 1)) = some v
  exact Option.filter_eq_some_iff.2 ⟨output, decide_eq_true vote⟩

/-- A complete progress bound for proposal selection suffices for the frozen
MVA termination contract. -/
theorem termination_from_selection_bound (f : ℕ) [StandardConfig f]
    (progress : ∀ (m : ℕ → List (Dist (Net f).State)) (bigStep smallStep : ℕ),
      FairNetworkTrace (Net f) m bigStep smallStep →
      ∀ (mM : ℕ → List (Dist MvaState)), SegmentTrace mvaProbSem mM →
        SgtRefinement m mM (networkRefinement f).refine →
        ∀ voteDelay, BoundedEventual mM Consensus.ValidationSpread voteDelay →
          ∀ ε : ℚ, 0 < ε → ∃ t, BoundedProbEventual m
            (fun s t => InputsSupplied f s → AllSelected f t) (1 - ε) t) :
    Consensus.Termination (Net f) (networkRefinement f) := by
  intro m bigStep smallStep fair mM sgtM linked voteDelay spread ε hε
  obtain ⟨t, ht⟩ := progress m bigStep smallStep fair mM sgtM linked voteDelay spread ε hε
  have final := bounded_prob_eventual_bounded_eventual fair.sgt
    (C := fun s t => InputsSupplied f s →
      ∀ n ∈ participants, nodeIsByz n = false → Returned f t n)
    (fun _ _ _ _ _ _ h1 h2 hs => h2 (h1 hs))
    ht (fair_return_after_selection fair sgtM linked spread)
  refine ⟨t + (voteDelay + smallStep), ?_⟩
  refine bounded_prob_eventual_refine fair.sgt sgtM linked ?_ final
  intro st endSt sM tM _ _ result _ _ hs ht all n hn hh
  apply (link_returned ht n hn hh).1
  apply result _ n hn hh
  intro k hk hkh
  obtain ⟨v, hv⟩ := all k hk hkh
  exact ⟨v, (link_input hs k v hk hkh).1.2 hv⟩

theorem own_proposal_persists {f : ℕ} [StandardConfig f] {s t : (Net f).State} {n : ℕ}
    (hvalid : (Net f).sem.ValidState s) (hr : (Net f).sem.Reachable s t)
    (hn : n ∈ participants) (hh : nodeIsByz n = false) {v : ConsensusVal}
    (hs : ((Net f).node s n).1.ownProposal = some v) :
    ((Net f).node t n).1.ownProposal = some v := by
  let R := networkRefinement f
  obtain ⟨a, ha, hra⟩ := R.state_exists s hvalid
  obtain ⟨b, hrb, hb⟩ := R.reach_sim hvalid ha hra hr
  exact (link_input hb n v hn hh).1.2 (mva_proposal_mono hrb ((link_input hra n v hn hh).1.1 hs))

/-- A single bounded trial with a uniform nonzero chance of selecting a
proposal suffices. Retrying gives the required bound for every tolerance. -/
theorem termination_from_selection_trial (f : ℕ) [StandardConfig f]
    (progress : ∀ (m : ℕ → List (Dist (Net f).State)) (bigStep smallStep : ℕ),
      FairNetworkTrace (Net f) m bigStep smallStep →
      ∀ (mM : ℕ → List (Dist MvaState)), SegmentTrace mvaProbSem mM →
        SgtRefinement m mM (networkRefinement f).refine →
        ∀ voteDelay, BoundedEventual mM Consensus.ValidationSpread voteDelay →
          ∃ p : ℚ, 0 < p ∧ p ≤ 1 ∧ ∃ delay,
            BoundedProbEventual m (fun s t => InputsSupplied f s → AllSelected f t) p delay) :
    Consensus.Termination (Net f) (networkRefinement f) := by
  apply termination_from_selection_bound f
  intro m bigStep smallStep fair mM sgtM linked voteDelay spread ε hε
  obtain ⟨p, hp, hp1, delay, trial⟩ := progress m bigStep smallStep fair mM sgtM linked voteDelay spread
  let enabled := fun s : (Net f).State => (Net f).sem.ValidState s ∧ InputsSupplied f s
  let done := fun s : (Net f).State => (Net f).sem.ValidState s ∧ AllSelected f s
  have stableEnabled {s t : (Net f).State} (hr : (Net f).sem.Reachable s t) (hs : enabled s) :
      enabled t := by
    refine ⟨valid_reach_valid hs.1 hr, ?_⟩
    intro n hn hh
    obtain ⟨v, hv⟩ := hs.2 n hn hh
    exact ⟨v, own_proposal_persists hs.1 hr hn hh hv⟩
  have stableDone {s t : (Net f).State} (hr : (Net f).sem.Reachable s t) (hs : done s) :
      done t := ⟨valid_reach_valid hs.1 hr, hs.2.reach hs.1 hr⟩
  have trial' : BoundedProbEventual m (fun s t => enabled s → done t) p delay := by
    refine bounded_prob_eventual_imp fair.sgt ?_ trial
    intro s t _ hr hprogress hs
    exact ⟨valid_reach_valid hs.1 hr, hprogress hs.2⟩
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (show 1 - p < 1 by linarith)
  refine ⟨k * delay, bounded_prob_eventual_weaken fair.sgt (p' := 1 - (1 - p) ^ k) (by linarith) ?_⟩
  refine bounded_prob_eventual_imp fair.sgt ?_
    (retry_bound fair.sgt hp.le hp1 stableEnabled stableDone trial' k)
  intro s t hsv _ htrial hinput
  exact (htrial ⟨hsv, hinput⟩).2

end ConsensusCandidate.ProposalSelection
