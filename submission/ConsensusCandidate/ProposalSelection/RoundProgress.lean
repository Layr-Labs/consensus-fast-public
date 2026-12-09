import ConsensusCandidate.ProposalSelection.FairPhaseVisits
import ConsensusCandidate.ProposalSelection.Frontier

namespace ConsensusCandidate.ProposalSelection

open Semantics Byzantine MvaImplWithRBC

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig]

private abbrev J (f : ℕ) := withReliableBroadcast f
private abbrev Net (f : ℕ) := (J f).withBracha

attribute [local instance_reducible] withReliableBroadcast

theorem AllAtRound.intermediate {f owner round : ℕ} {s u t : (Net f).State}
    (valid : (Net f).sem.ValidState s) (left : (Net f).sem.Reachable s u)
    (right : (Net f).sem.Reachable u t) (begin : CurrentAtLeast f s owner round)
    (finish : AllAtRound f t owner round) : AllAtRound f u owner round :=
  fun n hn hh => AtRound.intermediate valid left right (begin n hn hh) (finish n hn hh)

private theorem at_round_authored {f owner round : ℕ} {s : (Net f).State}
    (valid : (Net f).sem.ValidState s) (n : ℕ) (here : AtRound f s n owner round) :
    ∃ vote, (ballotTag owner round .estimate, ballotPayload vote) ∈ ((Net f).node s n).1.outgoing := by
  obtain ⟨i, hi, rfl⟩ := here
  obtain ⟨u, hu, sim⟩ := sim_reach (J := J f) sim_init (valid_init_reachable.1 valid)
  rw [sim.node] at hi ⊢
  obtain ⟨b, hb⟩ := reachable_round_authors f (valid_init_reachable.2 hu) n owner i hi
  exact ⟨some b, hb⟩

private def PastEstimates (f : ℕ) (s : (Net f).State) (owner round : ℕ) : Prop :=
  ∀ n ∈ participants, nodeIsByz n = false → ∃ i,
    ((Net f).node s n).1.instances.lookup owner = some i ∧ i.round = round ∧
    i.stage ≠ .collectEstimates

private def PhaseAuthored (f : ℕ) (s : (Net f).State) (owner round : ℕ) (phase : Phase) : Prop :=
  ∀ n ∈ participants, nodeIsByz n = false →
    ∃ vote, (ballotTag owner round phase, ballotPayload vote) ∈ ((Net f).node s n).1.outgoing

private theorem fair_pass_estimates {f : ℕ} [StandardConfig f]
    {m : ℕ → List (Dist (Net f).State)} {bigStep smallStep : ℕ}
    (fair : FairNetworkTrace (Net f) m bigStep smallStep) :
    BoundedEventual m (fun s t => ∀ owner ∈ participants, ∀ round,
      CurrentAtLeast f s owner round → AllAtRound f t owner round →
      PastEstimates f t owner round)
      ((smallStep + 3 * (bigStep + smallStep)) + (3 * f + 1) * smallStep) := by
  refine bounded_eventual_bounded_eventual fair.sgt ?_
    (fair_deliver_honest_phase fair) (fair_preference_visit fair)
  intro s u t hsv hsu hut delivery visits owner ho round levels exactEnd
  have exactStart := AllAtRound.intermediate hsv .refl (hsu.trans hut) levels exactEnd
  have ballots := delivery owner ho round .estimate levels
    (fun n hn hh => at_round_authored hsv n (exactStart n hn hh))
  intro n hn hh
  exact visits owner ho round (levels.reach hsv hsu)
    (fun n hn hh => honest_estimates_quorum (ballots n hn hh)) n hn hh (exactEnd n hn hh)

private theorem fair_author_finals {f : ℕ} [StandardConfig f]
    {m : ℕ → List (Dist (Net f).State)} {bigStep smallStep : ℕ}
    (fair : FairNetworkTrace (Net f) m bigStep smallStep) :
    BoundedEventual m (fun s t => ∀ owner ∈ participants, ∀ round,
      PastEstimates f s owner round → AllAtRound f t owner round →
      PhaseAuthored f t owner round .finalVote)
      ((smallStep + 3 * (bigStep + smallStep)) + (3 * f + 1) * smallStep) := by
  refine bounded_eventual_bounded_eventual fair.sgt ?_
    (fair_deliver_honest_phase fair) (fair_final_visit fair)
  intro s u t hsv hsu hut delivery visits owner ho round past exactEnd
  have levels : CurrentAtLeast f s owner round := by
    intro n hn hh
    obtain ⟨i, hi, hj, _⟩ := past n hn hh
    exact ⟨i, hi, hj.ge⟩
  have pref : PhaseAuthored f s owner round .preference := by
    intro n hn hh
    obtain ⟨i, hi, rfl, hstage⟩ := past n hn hh
    obtain ⟨b, hb⟩ := (network_authors hsv n owner i hi).1 hstage
    exact ⟨some b, hb⟩
  have ballots := delivery owner ho round .preference levels pref
  have exactMid := AllAtRound.intermediate hsv hsu hut levels exactEnd
  have pastMid : PastEstimates f u owner round := by
    intro n hn hh
    obtain ⟨i, hi, hri, hstage⟩ := past n hn hh
    obtain ⟨j, hj, hrj⟩ := exactMid n hn hh
    exact ⟨j, hj, hrj, network_stage_stable hsv hsu n owner hi hj (hrj.trans hri.symm) hstage⟩
  intro n hn hh
  exact visits owner ho round pastMid
    (fun n hn hh => honest_preferences_quorum (ballots n hn hh)) n hn hh (exactEnd n hn hh)

private abbrev phaseWindow (f bigStep smallStep : ℕ) :=
  (smallStep + 3 * (bigStep + smallStep)) + (3 * f + 1) * smallStep

abbrev threePhaseWindow (f bigStep smallStep : ℕ) :=
  (phaseWindow f bigStep smallStep + phaseWindow f bigStep smallStep) +
    (smallStep + 3 * (bigStep + smallStep))

abbrev catchUpWindow (f bigStep smallStep : ℕ) :=
  (((smallStep + (bigStep + smallStep)) + 3 * (bigStep + smallStep)) + (3 * f + 1) * smallStep)

private theorem fair_finish_if_exact {f : ℕ} [StandardConfig f]
    {m : ℕ → List (Dist (Net f).State)} {bigStep smallStep : ℕ}
    (fair : FairNetworkTrace (Net f) m bigStep smallStep) :
    BoundedEventual m (fun s t => ∀ owner ∈ participants, ∀ round,
      CurrentAtLeast f s owner round → AllAtRound f t owner round →
      ∀ n ∈ participants, nodeIsByz n = false →
      RoundFinishingQuorum f (((Net f).node t n).1.roundInbox owner round))
      (threePhaseWindow f bigStep smallStep) := by
  have finals := bounded_eventual_bounded_eventual fair.sgt
    (C := fun s t => ∀ owner ∈ participants, ∀ round,
      CurrentAtLeast f s owner round → AllAtRound f t owner round → PhaseAuthored f t owner round .finalVote)
    (fun s u t valid hsu hut a b owner ho round levels exactEnd =>
      b owner ho round (a owner ho round levels
        (AllAtRound.intermediate valid hsu hut levels exactEnd)) exactEnd)
    (fair_pass_estimates fair) (fair_author_finals fair)
  refine bounded_eventual_bounded_eventual fair.sgt ?_ finals (fair_deliver_honest_phase fair)
  intro s u t valid hsu hut authored delivery owner ho round levels exactEnd n hn hh
  have all := authored owner ho round levels (AllAtRound.intermediate valid hsu hut levels exactEnd)
  exact honest_finals_quorum (delivery owner ho round .finalVote (levels.reach valid hsu) all n hn hh)

/-- Once all honest replicas enter a round or a later one, the whole committee
passes that round or decides in a finite interval independent of its number. -/
theorem fair_advance_one_round {f : ℕ} [StandardConfig f]
    {m : ℕ → List (Dist (Net f).State)} {bigStep smallStep : ℕ}
    (fair : FairNetworkTrace (Net f) m bigStep smallStep) :
    BoundedEventual m (fun s t => ∀ owner ∈ participants, ∀ round,
      CurrentAtLeast f s owner round → ∀ n ∈ participants, nodeIsByz n = false →
      PastRound ((Net f).node t n).1 owner round)
      (threePhaseWindow f bigStep smallStep + catchUpWindow f bigStep smallStep) := by
  have finish := bounded_eventual_extension fair.sgt
    (t' := catchUpWindow f bigStep smallStep)
    (fun s u t hsv hsu hut advance owner ho round ready n hn hh =>
      past_round_monotone (network_rounds_stable (valid_reach_valid hsv hsu) hut n)
        (choice_after_reach (valid_reach_valid hsv hsu) hut n).1
        (advance owner ho round ready n hn hh))
    (fair_finish_available_round fair) (by dsimp [catchUpWindow]; omega)
  refine bounded_eventual_bounded_eventual fair.sgt ?_
    (fair_finish_if_exact fair) (bounded_eventual_conjunction finish (fair_catch_up fair))
  intro s u t valid hsu _ ballots ⟨finish, catchUp⟩ owner ho round levels n hn hh
  have reached := levels.reach valid hsu
  have active : ∀ n ∈ participants, nodeIsByz n = false →
      ∃ i, ((Net f).node u n).1.instances.lookup owner = some i :=
    fun n hn hh => ⟨_, (reached n hn hh).choose_spec.1⟩
  by_cases exactMid : AllAtRound f u owner round
  · exact finish owner ho round (fun n hn hh =>
      ⟨active n hn hh, ballots owner ho round levels exactMid n hn hh⟩) n hn hh
  · have greater : round < frontier f u owner := by
      by_contra! h
      apply exactMid
      intro n hn hh
      obtain ⟨i, hi, hlevel⟩ := reached n hn hh
      exact ⟨i, hi, Nat.le_antisymm ((frontier_bounds hn hh hi).trans h) hlevel⟩
    obtain ⟨previous, hp⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : frontier f u owner ≠ 0)
    obtain ⟨view, obs, q⟩ := frontier_has_finishing_view (valid_reach_valid valid hsu) (by omega : frontier f u owner = previous + 1)
    exact (catchUp owner ho previous view obs q active n hn hh).imp id
      (fun ⟨i, hi, h⟩ => ⟨i, hi, by omega⟩)

end ConsensusCandidate.ProposalSelection
