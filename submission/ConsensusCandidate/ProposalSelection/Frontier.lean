import ConsensusCandidate.ProposalSelection.FairCatchUp

namespace ConsensusCandidate.ProposalSelection

open Semantics Byzantine MvaImplWithRBC

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig]

private abbrev J (f : ℕ) := withReliableBroadcast f
private abbrev Net (f : ℕ) := (J f).withBracha

attribute [local instance_reducible] withReliableBroadcast

def AtLeastRound (s : Node) (owner round : ℕ) : Prop :=
  (∃ v, s.decisionFor owner = some v) ∨ ∃ i, s.instances.lookup owner = some i ∧ round ≤ i.round

theorem pastRound_to_atLeast {s : Node} {owner round : ℕ} (h : PastRound s owner round) :
    AtLeastRound s owner (round + 1) := h.imp id (fun ⟨i, hi, hr⟩ => ⟨i, hi, hr⟩)

private def roundOf (node : ℕ → Node) (owner n : ℕ) : ℕ :=
  ((node n).instances.lookup owner).getD {} |>.round

private def knownRounds (node : ℕ → Node) (owner : ℕ) : List ℕ :=
  0 :: honestSet.map (roundOf node owner)

def nodeFrontier (node : ℕ → Node) (owner : ℕ) : ℕ :=
  (knownRounds node owner).max (by simp [knownRounds])

def frontier (f : ℕ) (s : (Net f).State) (owner : ℕ) : ℕ :=
  nodeFrontier (fun n => ((Net f).node s n).1) owner

theorem node_frontier_bounds {node : ℕ → Node} {owner n : ℕ} {i : BinaryInstance}
    (hn : n ∈ participants) (hh : nodeIsByz n = false)
    (hi : (node n).instances.lookup owner = some i) :
    i.round ≤ nodeFrontier node owner := by
  have hm : n ∈ honestSet := List.mem_filter.2 ⟨hn, decide_eq_true ((node_is_byz_false n).1 hh)⟩
  have hround : roundOf node owner n = i.round := by simp [roundOf, hi]
  rw [← hround]
  exact List.le_max_of_mem (List.mem_cons_of_mem _ (List.mem_map_of_mem hm))

theorem frontier_bounds {f owner n : ℕ} {s : (Net f).State} {i : BinaryInstance}
    (hn : n ∈ participants) (hh : nodeIsByz n = false)
    (hi : ((Net f).node s n).1.instances.lookup owner = some i) :
    i.round ≤ frontier f s owner := node_frontier_bounds hn hh hi

theorem frontier_attained {f owner : ℕ} {s : (Net f).State}
    (positive : 0 < frontier f s owner) :
    ∃ n ∈ participants, nodeIsByz n = false ∧ ∃ i,
      ((Net f).node s n).1.instances.lookup owner = some i ∧ i.round = frontier f s owner := by
  have hm : frontier f s owner ∈ knownRounds (fun n => ((Net f).node s n).1) owner := List.max_mem (by simp [knownRounds])
  rcases List.mem_cons.1 hm with hz | hm
  · omega
  · obtain ⟨n, hn, hround⟩ := List.mem_map.1 hm
    have honest := (node_is_byz_false n).2 (of_decide_eq_true (List.mem_filter.1 hn).2)
    refine ⟨n, (List.mem_filter.1 hn).1, honest, ?_⟩
    cases hi : ((Net f).node s n).1.instances.lookup owner with
    | none => simp [roundOf, hi] at hround; omega
    | some i => exact ⟨i, rfl, by simpa [roundOf, hi] using hround⟩

/-- A positive honest frontier has a finishing view in its preceding round.
The view can be shared even if the selected node has already moved on. -/
theorem frontier_has_finishing_view {f owner round : ℕ} {s : (Net f).State}
    (valid : (Net f).sem.ValidState s) (front : frontier f s owner = round + 1) :
    ∃ votes, NetworkObservation f s owner round votes ∧ RoundFinishingQuorum f votes := by
  obtain ⟨n, hn, hh, i, hi, hround⟩ := frontier_attained (by omega : 0 < frontier f s owner)
  obtain ⟨abstract, hreach, sim⟩ := sim_reach (J := J f) sim_init (valid_init_reachable.1 valid)
  have hv := valid_init_reachable.2 hreach
  rw [sim.node] at hi
  obtain ⟨b, hb⟩ := reachable_round_authors f hv n owner i hi
  rw [hround, front] at hb
  obtain ⟨votes, obs, carry⟩ := reachable_delivered_estimates_justified f hv n owner round b hb
  exact ⟨votes, ⟨abstract, hv, sim, obs⟩, finishing_has_quorum carry⟩

/-- All active honest nodes reach the starting frontier in one catch-up
interval. The bound is independent of the numeric distance from that round. -/
theorem fair_reach_frontier {f : ℕ} [StandardConfig f]
    {m : ℕ → List (Dist (Net f).State)} {bigStep smallStep : ℕ}
    (fair : FairNetworkTrace (Net f) m bigStep smallStep) :
    BoundedEventual m (fun s t => ∀ owner ∈ participants,
      (∀ n ∈ participants, nodeIsByz n = false → ∃ i, ((Net f).node s n).1.instances.lookup owner = some i) →
      ∀ n ∈ participants, nodeIsByz n = false → AtLeastRound ((Net f).node t n).1 owner (frontier f s owner))
      (((smallStep + (bigStep + smallStep)) + 3 * (bigStep + smallStep)) + (3 * f + 1) * smallStep) := by
  refine bounded_eventual_imp fair.sgt ?_ (fair_catch_up fair)
  intro s t hsv hr catchUp owner ho active n hn hh
  cases front : frontier f s owner with
  | zero =>
    obtain ⟨i, hi⟩ := active n hn hh
    obtain ⟨j, hj, _⟩ := network_rounds_stable hsv hr n owner i hi
    exact .inr ⟨j, hj, Nat.zero_le _⟩
  | succ round =>
    obtain ⟨votes, obs, quorum⟩ := frontier_has_finishing_view hsv front
    exact pastRound_to_atLeast (catchUp owner ho round votes obs quorum active n hn hh)

end ConsensusCandidate.ProposalSelection
