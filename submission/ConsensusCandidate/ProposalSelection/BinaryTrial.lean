import ConsensusCandidate.ProposalSelection.UniformFinish

namespace ConsensusCandidate.ProposalSelection

open Semantics Byzantine MvaImplWithRBC

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig]

private abbrev J (f : ℕ) := withReliableBroadcast f
private abbrev Net (f : ℕ) := (J f).withBracha

attribute [local instance_reducible] withReliableBroadcast

def ActiveOwner (f : ℕ) (s : (Net f).State) (owner : ℕ) : Prop :=
  ∀ n ∈ participants, nodeIsByz n = false →
    ∃ i, ((Net f).node s n).1.instances.lookup owner = some i

def SomeVerdict (f : ℕ) (s : (Net f).State) (owner : ℕ) : Prop :=
  ∃ n ∈ participants, nodeIsByz n = false ∧
    ∃ verdict, ((Net f).node s n).1.decisionFor owner = some verdict

theorem SomeVerdict.reach {f owner : ℕ} {s t : (Net f).State}
    (valid : (Net f).sem.ValidState s) (move : (Net f).sem.Reachable s t)
    (someVerdict : SomeVerdict f s owner) : SomeVerdict f t owner := by
  obtain ⟨n, hn, hh, verdict, has⟩ := someVerdict
  exact ⟨n, hn, hh, verdict, (choice_after_reach valid move n).1.verdict owner verdict has⟩

private theorem progress_or_verdict {f : ℕ} [StandardConfig f]
    {m : ℕ → List (Dist (Net f).State)} {bigStep smallStep : ℕ}
    (fair : FairNetworkTrace (Net f) m bigStep smallStep) :
    BoundedEventual m (fun s t => ∀ owner ∈ participants, ∀ round,
      SomeVerdict f s owner ∨ CurrentAtLeast f s owner round →
      SomeVerdict f t owner ∨ CurrentAtLeast f t owner (round + 1))
      (threePhaseWindow f bigStep smallStep + catchUpWindow f bigStep smallStep) := by
  refine bounded_eventual_imp fair.sgt ?_ (fair_advance_one_round fair)
  intro s t valid reach advance owner ho round h
  rcases h with done | levels
  · exact .inl (done.reach valid reach)
  · by_cases verdict : SomeVerdict f t owner
    · exact .inl verdict
    · refine .inr ?_
      intro n hn hh
      rcases advance owner ho round levels n hn hh with done | ahead
      · exact (verdict ⟨n, hn, hh, done⟩).elim
      · exact ahead

private abbrev trialWindow (f bigStep smallStep : ℕ) :=
  catchUpWindow f bigStep smallStep +
    ((threePhaseWindow f bigStep smallStep + catchUpWindow f bigStep smallStep) +
      (threePhaseWindow f bigStep smallStep + catchUpWindow f bigStep smallStep))

private theorem trial_progress {f : ℕ} [StandardConfig f]
    {m : ℕ → List (Dist (Net f).State)} {bigStep smallStep : ℕ}
    (fair : FairNetworkTrace (Net f) m bigStep smallStep) :
    BoundedEventual m (fun s t => ∀ owner ∈ participants, ActiveOwner f s owner →
      SomeVerdict f t owner ∨ CurrentAtLeast f t owner (frontier f s owner + 1 + 1))
      (trialWindow f bigStep smallStep) := by
  have further := bounded_eventual_bounded_eventual fair.sgt
    (C := fun s t => ∀ owner ∈ participants, ∀ round, SomeVerdict f s owner ∨ CurrentAtLeast f s owner round →
      SomeVerdict f t owner ∨ CurrentAtLeast f t owner (round + 1 + 1))
    (fun _ _ _ _ _ _ a b owner ho round h => b owner ho _ (a owner ho round h))
    (progress_or_verdict fair) (progress_or_verdict fair)
  refine bounded_eventual_bounded_eventual fair.sgt ?_ (fair_reach_frontier fair) further
  intro s u t _ _ _ catchUp advance owner ho started
  apply advance owner ho (frontier f s owner)
  by_cases verdict : SomeVerdict f u owner
  · exact .inl verdict
  · refine .inr ?_
    intro n hn hh
    rcases catchUp owner ho started n hn hh with done | ahead
    · exact (verdict ⟨n, hn, hh, done⟩).elim
    · exact ahead

private theorem trial_probability {f : ℕ} [StandardConfig f]
    {m : ℕ → List (Dist (Net f).State)} (sgt : SegmentTrace (Net f).probSem m)
    (owner delay : ℕ) :
    BoundedProbEventual m (fun s t => ∃ u : (J f).State, (J f).sem.ValidState u ∧
      Sim t u ∧ TrialGood f owner (frontier f s owner) u) ((1 / 2 : ℚ) ^ (3 * f + 1)) delay := by
  obtain ⟨mJ, sgtJ, linked⟩ := abstract_broadcast_trace sgt
  have success : BoundedProbEventual mJ (fun s t =>
      TrialGood f owner (nodeFrontier ((J f).node s) owner) t)
      ((1 / 2 : ℚ) ^ (3 * f + 1)) delay := by
    intro k i entry he
    apply good_trial_mass_at_frontier (segment_trace_elem_valid sgtJ he).1
      (segment_trace_elem_valid sgtJ he).2
    · intro n hn hh j hj
      exact node_frontier_bounds hn hh hj
    · exact segment_trace_subtree_reachable sgtJ he
  refine bounded_prob_eventual_refine sgtJ sgt (sgt_refinement_sym.1 linked) ?_ success
  intro sJ tJ s t valid reach good _ _ start finish
  have eq : frontier f s owner = nodeFrontier ((J f).node sJ) owner :=
    congrArg (fun node => nodeFrontier node owner) (funext start.node)
  exact ⟨tJ, valid_reach_valid valid reach, finish, eq ▸ good⟩

/-- In a fixed fair interval, a quiet frontier has a positive chance of
yielding at least one honest binary decision. -/
theorem fair_first_verdict_trial {f : ℕ} [StandardConfig f]
    {m : ℕ → List (Dist (Net f).State)} {bigStep smallStep : ℕ}
    (fair : FairNetworkTrace (Net f) m bigStep smallStep) {owner : ℕ} (ho : owner ∈ participants) :
    BoundedProbEventual m (fun s t => ActiveOwner f s owner → SomeVerdict f t owner)
      ((1 / 2 : ℚ) ^ (3 * f + 1)) (trialWindow f bigStep smallStep) := by
  intro k i entry he
  refine satisfy_prob_lower_bound_imp ?_ (trial_probability fair.sgt owner _ k i entry he)
  intro outcome hm good started
  rcases trial_progress fair k i entry he outcome hm owner ho started with done | ahead
  · exact done
  · obtain ⟨u, hu, sim, good⟩ := good
    obtain ⟨bit, uniform⟩ := good.uniform hu
    obtain ⟨n, hn⟩ := honest_set_nonempty
    obtain ⟨hp, honest⟩ := (honest_set_correct n).1 hn
    have hh := (node_is_byz_false n).2 honest
    obtain ⟨i', hi, hr⟩ := ahead n hp hh
    rw [sim.node] at hi
    obtain ⟨verdict, decided⟩ := verdict_after_uniform hu uniform (.inr ⟨i', hi, hr⟩)
    exact ⟨n, hp, hh, verdict, (congrArg (fun node => node.decisionFor owner) (sim.node n)).symm ▸ decided⟩

end ConsensusCandidate.ProposalSelection
