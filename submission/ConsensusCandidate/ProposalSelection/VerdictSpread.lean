import ConsensusCandidate.ProposalSelection.BinaryTrial

namespace ConsensusCandidate.ProposalSelection

open Semantics Byzantine MvaImplWithRBC

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig]

private abbrev J (f : ℕ) := withReliableBroadcast f
private abbrev Net (f : ℕ) := (J f).withBracha

attribute [local instance_reducible] withReliableBroadcast

def AllVerdicts (f : ℕ) (s : (Net f).State) (owner : ℕ) : Prop :=
  ∀ n ∈ participants, nodeIsByz n = false → ∃ verdict,
    ((Net f).node s n).1.decisionFor owner = some verdict

theorem AllVerdicts.reach {f owner : ℕ} {s t : (Net f).State}
    (valid : (Net f).sem.ValidState s) (step : (Net f).sem.Reachable s t)
    (all : AllVerdicts f s owner) : AllVerdicts f t owner := by
  intro n hn hh
  obtain ⟨verdict, hv⟩ := all n hn hh
  exact ⟨verdict, (choice_after_reach valid step n).1.verdict owner verdict hv⟩

theorem ActiveOwner.reach {f owner : ℕ} {s t : (Net f).State}
    (valid : (Net f).sem.ValidState s) (step : (Net f).sem.Reachable s t)
    (active : ActiveOwner f s owner) : ActiveOwner f t owner := by
  intro n hn hh
  obtain ⟨i, hi⟩ := active n hn hh
  obtain ⟨j, hj, _⟩ := network_rounds_stable valid step n owner i hi
  exact ⟨j, hj⟩

private def certifiedRound (f : ℕ) (s : (Net f).State) (owner round : ℕ) : Prop :=
  ∃ n ∈ participants, nodeIsByz n = false ∧ ∃ b,
    ((Net f).node s n).1.recordedVerdict owner = some (round, b)

private theorem some_certifiedRound {f owner : ℕ} {s : (Net f).State}
    (done : SomeVerdict f s owner) : ∃ r, certifiedRound f s owner r := by
  obtain ⟨n, hn, hh, v, hv⟩ := done
  obtain ⟨r, b, hb, _⟩ := Node.record_of_decisionFor hv
  exact ⟨r, n, hn, hh, b, hb⟩

private theorem decision_observation {f owner round : ℕ} [StandardConfig f] {s : (Net f).State}
    (valid : (Net f).sem.ValidState s) (ready : certifiedRound f s owner round) :
    ∃ view, NetworkObservation f s owner round view ∧ RoundFinishingQuorum f view ∧
      ∃ bit, ∀ t, (Net f).sem.Reachable s t → ∃ u : (J f).State, (J f).sem.ValidState u ∧
        Sim t u ∧ UniformEstimates u.2.valueOf owner (round + 1) bit := by
  obtain ⟨n, _, _, bit, record⟩ := ready
  obtain ⟨u, hu, sim⟩ := sim_reach (J := J f) sim_init (valid_init_reachable.1 valid)
  have uv := valid_init_reachable.2 hu
  rw [sim.node] at record
  obtain ⟨i, hi, hd⟩ := Option.bind_eq_some_iff.1 record
  obtain ⟨view, obs, cert⟩ := reachable_delivered_decisions_justified f uv n owner i round bit hi hd
  refine ⟨view, ⟨u, uv, sim, obs⟩, ?_, bit, ?_⟩
  · apply quorum_by_subset (voters_nodup _ _ _ List.nodup_range) _ cert
    intro sender h
    obtain ⟨hs, value, hv, _⟩ := mem_voters_iff.1 h
    exact mem_voters_iff.2 ⟨hs, value, hv, rfl⟩
  · intro t hr
    obtain ⟨z, huz, sz⟩ := sim_reach sim hr
    have hz := valid_reach_valid uv huz
    have recordAgain : ((J f).node z n).recordedVerdict owner = some (round, bit) :=
      (reach_preserves_choices huz n).1.record owner (round, bit) record
    obtain ⟨j, hj, hjd⟩ := Option.bind_eq_some_iff.1 recordAgain
    have witness := reachable_decisions_justified f hz n owner j round bit hj hjd
    exact ⟨z, hz, sz, witness.later_honest_estimate (reachable_honest_estimate_history f hz)
      (round + 1) (Nat.lt_succ_self _)⟩

private noncomputable def decidingSet (f : ℕ) (s : (Net f).State) (owner : ℕ) : Finset ℕ :=
  honestSet.toFinset.filter fun n => (((Net f).node s n).1.recordedVerdict owner).isSome

private theorem in_decidingSet {f owner n : ℕ} {s : (Net f).State} :
    n ∈ decidingSet f s owner ↔ n ∈ participants ∧ nodeIsByz n = false ∧
      ∃ verdict, ((Net f).node s n).1.recordedVerdict owner = some verdict := by
  classical
  simp only [decidingSet, Finset.mem_filter, List.mem_toFinset, honest_set_correct, node_is_byz_false]
  constructor
  · rintro ⟨⟨hp, hh⟩, hs⟩
    exact ⟨hp, hh, Option.isSome_iff_exists.1 hs⟩
  · rintro ⟨hp, hh, hs⟩
    exact ⟨⟨hp, hh⟩, Option.isSome_iff_exists.2 hs⟩

private theorem decidingSet_grows {f owner : ℕ} {s t : (Net f).State}
    (valid : (Net f).sem.ValidState s) (step : (Net f).sem.Reachable s t) :
    decidingSet f s owner ⊆ decidingSet f t owner := by
  intro n hn
  obtain ⟨hp, hh, verdict, hv⟩ := in_decidingSet.1 hn
  exact in_decidingSet.2 ⟨hp, hh, verdict, (choice_after_reach valid step n).1.record owner verdict hv⟩

private theorem decidingSet_bound {f owner : ℕ} [StandardConfig f] {s : (Net f).State} :
    (decidingSet f s owner).card ≤ 3 * f + 1 := by
  classical
  have hs : decidingSet f s owner ⊆ participants.toFinset := by
    intro n hn
    exact List.mem_toFinset.2 (in_decidingSet.1 hn).1
  exact (Finset.card_le_card hs).trans
    ((List.toFinset_card_le _).trans (by rw [byzantine_participant_len f]))

private theorem recorded_round_level {f owner n round : ℕ} {s : (Net f).State} {b : Bool}
    (valid : (Net f).sem.ValidState s) (record : ((Net f).node s n).1.recordedVerdict owner = some (round, b)) :
    ∃ i, ((Net f).node s n).1.instances.lookup owner = some i ∧ round < i.round := by
  obtain ⟨u, hu, sim⟩ := sim_reach (J := J f) sim_init (valid_init_reachable.1 valid)
  obtain ⟨i, hi, hb⟩ := Option.bind_eq_some_iff.1 record
  refine ⟨i, hi, ?_⟩
  rw [sim.node] at hi
  exact (reachable_delivered_decision_levels f (valid_init_reachable.2 hu) n owner i round b hi hb).1

abbrev spreadWindow (f bigStep smallStep : ℕ) :=
  catchUpWindow f bigStep smallStep + (threePhaseWindow f bigStep smallStep + catchUpWindow f bigStep smallStep)

/-- A known verdict yields all verdicts or grows the set of decided replicas.
The growth case covers replicas that decide a lower round during catch-up. -/
private theorem fair_spread_step {f : ℕ} [StandardConfig f]
    {m : ℕ → List (Dist (Net f).State)} {bigStep smallStep : ℕ}
    (fair : FairNetworkTrace (Net f) m bigStep smallStep) :
    BoundedEventual m (fun s t => ∀ owner ∈ participants, ActiveOwner f s owner → SomeVerdict f s owner →
      AllVerdicts f t owner ∨ (decidingSet f s owner).card < (decidingSet f t owner).card)
      (spreadWindow f bigStep smallStep) := by
  classical
  refine bounded_eventual_bounded_eventual fair.sgt ?_ (fair_catch_up fair) (fair_advance_one_round fair)
  intro s mid t valid first second catchUp advance owner ho active anyVerdict
  by_cases growth : (decidingSet f s owner).card < (decidingSet f t owner).card
  · exact .inr growth
  have same : decidingSet f s owner = decidingSet f t owner :=
    Finset.eq_of_subset_of_card_le (decidingSet_grows valid (first.trans second)) (Nat.le_of_not_gt growth)
  have middleValid := valid_reach_valid valid first
  have existsRound := some_certifiedRound anyVerdict
  let r := Nat.find existsRound
  obtain ⟨view, obs, ready, bit, uniformAfter⟩ := decision_observation valid (Nat.find_spec existsRound)
  have levels : CurrentAtLeast f mid owner (r + 1) := by
    intro n hn hh
    rcases catchUp owner ho r view obs ready active n hn hh with done | ahead
    · obtain ⟨v, hv⟩ := done
      obtain ⟨earlier, b, hr, _⟩ := Node.record_of_decisionFor hv
      have hm := in_decidingSet.2 ⟨hn, hh, (earlier, b), hr⟩
      have hm' := decidingSet_grows middleValid second hm
      rw [← same] at hm'
      obtain ⟨_, _, ⟨stored, bb⟩, hs⟩ := in_decidingSet.1 hm'
      have hlater := (choice_after_reach valid first n).1.record owner (stored, bb) hs
      rw [hr] at hlater
      cases hlater
      have minimum : r ≤ earlier := Nat.find_min' existsRound ⟨n, hn, hh, b, hs⟩
      obtain ⟨i, hi, hlevel⟩ := recorded_round_level middleValid hr
      exact ⟨i, hi, by omega⟩
    · exact ahead
  obtain ⟨u, uv, sim, uniform⟩ := uniformAfter t (first.trans second)
  refine .inl ?_
  intro n hn hh
  have past := advance owner ho (r + 1) levels n hn hh
  rw [sim.node] at past ⊢
  exact verdict_after_uniform uv uniform past

private theorem fair_spread_retries {f : ℕ} [StandardConfig f]
    {m : ℕ → List (Dist (Net f).State)} {bigStep smallStep : ℕ}
    (fair : FairNetworkTrace (Net f) m bigStep smallStep) (k : ℕ) :
    BoundedEventual m (fun s t => ∀ owner ∈ participants, ActiveOwner f s owner → SomeVerdict f s owner →
      AllVerdicts f t owner ∨ (decidingSet f s owner).card + k ≤ (decidingSet f t owner).card)
      (k * spreadWindow f bigStep smallStep) := by
  induction k with
  | zero =>
    simp only [Nat.zero_mul]
    refine bounded_eventual_imp fair.sgt ?_ (bounded_eventual_true 0)
    intro s t valid move _ owner _ _ _
    exact .inr (by simpa using Finset.card_le_card (decidingSet_grows (owner := owner) valid move))
  | succ k ih =>
    rw [Nat.succ_mul]
    refine bounded_eventual_bounded_eventual fair.sgt ?_ ih (fair_spread_step fair)
    intro s mid t valid first second before after owner ho active someVerdict
    rcases before owner ho active someVerdict with done | count
    · exact .inl (done.reach (valid_reach_valid valid first) second)
    · rcases after owner ho (active.reach valid first) (someVerdict.reach valid first) with done | grew
      · exact .inl done
      · exact .inr (by omega)

/-- A known binary decision propagates to all active owners in time bounded
by the committee size and the fair delivery intervals. -/
theorem fair_all_verdicts {f : ℕ} [StandardConfig f]
    {m : ℕ → List (Dist (Net f).State)} {bigStep smallStep : ℕ}
    (fair : FairNetworkTrace (Net f) m bigStep smallStep) :
    BoundedEventual m (fun s t => ∀ owner ∈ participants, ActiveOwner f s owner → SomeVerdict f s owner →
      AllVerdicts f t owner)
      ((3 * f + 2) * spreadWindow f bigStep smallStep) := by
  refine bounded_eventual_imp fair.sgt ?_ (fair_spread_retries fair (3 * f + 2))
  intro s t _ _ progress owner ho active begun
  rcases progress owner ho active begun with done | impossible
  · exact done
  · have bound := decidingSet_bound (s := t) (owner := owner)
    omega

end ConsensusCandidate.ProposalSelection
