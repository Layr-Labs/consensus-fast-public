import ConsensusCandidate.ProposalSelection.StageStability
import ConsensusCandidate.ProposalSelection.PhaseQuorums

namespace ConsensusCandidate.ProposalSelection

open Semantics Byzantine MvaImplWithRBC

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig]

private abbrev J (f : ℕ) := withReliableBroadcast f
private abbrev Net (f : ℕ) := (J f).withBracha

attribute [local instance_reducible] withReliableBroadcast

def AtRound (f : ℕ) (st : (Net f).State) (n owner round : ℕ) : Prop :=
  ∃ i, ((Net f).node st n).1.instances.lookup owner = some i ∧ i.round = round

def CurrentAtLeast (f : ℕ) (st : (Net f).State) (owner round : ℕ) : Prop :=
  ∀ n ∈ participants, nodeIsByz n = false → ∃ i,
    ((Net f).node st n).1.instances.lookup owner = some i ∧ round ≤ i.round

def AllAtRound (f : ℕ) (st : (Net f).State) (owner round : ℕ) : Prop :=
  ∀ n ∈ participants, nodeIsByz n = false → AtRound f st n owner round

theorem CurrentAtLeast.reach {f owner round : ℕ} {s t : (Net f).State}
    (h : CurrentAtLeast f s owner round) (hv : (Net f).sem.ValidState s)
    (hr : (Net f).sem.Reachable s t) : CurrentAtLeast f t owner round := by
  intro n hn hh
  obtain ⟨i, hi, hr₁⟩ := h n hn hh
  obtain ⟨j, hj, hr₂⟩ := network_rounds_stable hv hr n owner i hi
  exact ⟨j, hj, hr₁.trans hr₂⟩

theorem AtRound.intermediate {f n owner round : ℕ} {s u t : (Net f).State}
    (hvalid : (Net f).sem.ValidState s) (hr : (Net f).sem.Reachable s u)
    (hru : (Net f).sem.Reachable u t)
    (hs : ∃ i, ((Net f).node s n).1.instances.lookup owner = some i ∧ round ≤ i.round)
    (ht : AtRound f t n owner round) : AtRound f u n owner round := by
  obtain ⟨i, hi, hiRound⟩ := hs
  obtain ⟨j, hj, hjRound⟩ := ht
  obtain ⟨k, hk, hkLo⟩ := network_rounds_stable hvalid hr n owner i hi
  obtain ⟨l, hl, hkHi⟩ := network_rounds_stable (valid_reach_valid hvalid hr) hru n owner k hk
  rw [hj] at hl
  cases hl
  exact ⟨k, hk, by omega⟩

theorem network_authors {f : ℕ} {s : (Net f).State}
    (hvalid : (Net f).sem.ValidState s) (n : ℕ) : PhaseAuthors ((Net f).node s n).1 := by
  obtain ⟨v, hv, sim⟩ := sim_reach (J := J f) sim_init (valid_init_reachable.1 hvalid)
  rw [sim.node]
  exact reachable_phase_authors f (valid_init_reachable.2 hv) n

private theorem classify_visit {f n owner round : ℕ} [StandardConfig f] {s u t : (Net f).State}
    (hsv : (Net f).sem.ValidState s) (hu : (Net f).sem.Reachable s u)
    (hn : n ∈ participants) (hh : nodeIsByz n = false) (ho : owner ∈ participants)
    (hc : ((Net f).node u n).1.cursor % (3 * f + 1) = owner)
    {e : (Net f).NodeState × ℚ} (he : e ∈ (Net f).localStep n ((Net f).node u n))
    (ht : (Net f).sem.Reachable ((Net f).doLocalStep n e.1 u) t)
    (begin : ∃ i, ((Net f).node s n).1.instances.lookup owner = some i ∧ round ≤ i.round)
    (endRound : AtRound f t n owner round) :
    ∃ item : Node × ℚ, ∃ i j : BinaryInstance,
      e.1.1 = item.1 ∧
      ((Net f).node u n).1.instances.lookup owner = some i ∧ i.round = round ∧
      item.1.instances.lookup owner = some j ∧ j.round = round ∧
      item ∈ (({ ((Net f).node u n).1 with cursor := ((Net f).node u n).1.cursor + 1 } : Node).recoverOrAdvance
        (List.range (3 * f + 1)) f owner).outcomes ∧
      (Net f).sem.ValidState ((Net f).doLocalStep n e.1 u) := by
  let mid := (Net f).doLocalStep n e.1 u
  have ls : (Net f).LocalProbStep u ((Net f).localStepDist n u) := .localStep hn hh
  have hx : ((Net f).doLocalStep n e.1 u, e.2) ∈ (Net f).localStepDist n u := List.mem_map_of_mem he
  have hstep := MvaImpl.Step.ofLocal ls hx
  have rlocal : (Net f).sem.Reachable u mid := .single hstep
  have middle : (Net f).sem.ValidState mid := .step (valid_reach_valid hsv hu) hstep
  obtain ⟨i, hi, hir⟩ := AtRound.intermediate hsv hu (rlocal.trans ht) begin endRound
  obtain ⟨j, hj, hjr⟩ := AtRound.intermediate hsv (hu.trans rlocal) ht begin endRound
  have lj : e.1.1.instances.lookup owner = some j := by
    change ((Net f).node ((Net f).doLocalStep n e.1 u) n).1.instances.lookup owner = some j at hj
    rw [MvaImpl.node_doLocalStep] at hj
    split at hj
    · exact hj
    · contradiction
  obtain ⟨item, hm, rfl⟩ := List.mem_map.1 he
  let node := ((Net f).node u n).1
  have hrange : (List.range (3 * f + 1)).length = 3 * f + 1 := List.length_range
  have hlo := List.mem_range.1 (StandardConfig.participants_eq (f := f) ▸ ho)
  have chosen : (List.range (3 * f + 1))[node.cursor % (List.range (3 * f + 1)).length]? =
      some owner := by
    rw [hrange, hc, List.getElem?_eq_getElem (by rwa [hrange])]
    simp
  refine ⟨item, i, j, rfl, hi, hir, lj, hjr, ?_, middle⟩
  change item ∈ (node.advance (List.range (3 * f + 1)) f).outcomes at hm
  unfold Node.advance at hm
  rw [chosen] at hm
  exact hm

theorem fair_preference_visit {f : ℕ} [StandardConfig f]
    {m : ℕ → List (Dist (Net f).State)} {bigStep smallStep : ℕ}
    (fair : FairNetworkTrace (Net f) m bigStep smallStep) :
    BoundedEventual m (fun s t => ∀ owner ∈ participants, ∀ round,
      CurrentAtLeast f s owner round →
      (∀ n ∈ participants, nodeIsByz n = false →
        hasQuorum f (voters (List.range (3 * f + 1)) (((Net f).node s n).1.roundInbox owner round).estimates
          fun _ => true) = true) →
      ∀ n ∈ participants, nodeIsByz n = false → AtRound f t n owner round →
      ∃ i, ((Net f).node t n).1.instances.lookup owner = some i ∧ i.round = round ∧
        i.stage ≠ .collectEstimates)
      ((3 * f + 1) * smallStep) := by
  refine bounded_eventual_imp fair.sgt ?_ (fair_owner_visit fair)
  intro s t hsv _ visited owner ho round hstarted hready n hn hh halt
  obtain ⟨u, e, he, hu, hcursor, ht⟩ := visited n hn hh owner ho
  obtain ⟨item, i, j, heq, hi, hir, hj, hjr, hmove, hvalid⟩ :=
    classify_visit hsv hu hn hh ho hcursor he ht (hstarted n hn hh) halt
  have replicated := round_replication_persists hsv hu n owner round
  have quorum := replicated.estimate_quorum List.nodup_range (hready n hn hh)
  let cursorNode := { ((Net f).node u n).1 with cursor := ((Net f).node u n).1.cursor + 1 }
  have past := Node.preference_visit (s := cursorNode) hi hmove hj (hjr.trans hir.symm) (by
    rw [hir]
    exact quorum)
  obtain ⟨i', hi', hir'⟩ := halt
  have hj' : ((Net f).node ((Net f).doLocalStep n e.1 u) n).1.instances.lookup owner = some j := by
    rw [MvaImpl.node_doLocalStep]
    split
    · change e.1.1.instances.lookup owner = _
      rw [heq]
      exact hj
    · contradiction
  exact ⟨i', hi', hir', network_stage_stable hvalid ht n owner hj' hi' (hir'.trans hjr.symm) past⟩

theorem fair_final_visit {f : ℕ} [StandardConfig f]
    {m : ℕ → List (Dist (Net f).State)} {bigStep smallStep : ℕ}
    (fair : FairNetworkTrace (Net f) m bigStep smallStep) :
    BoundedEventual m (fun s t => ∀ owner ∈ participants, ∀ round,
      (∀ n ∈ participants, nodeIsByz n = false →
        ∃ i, ((Net f).node s n).1.instances.lookup owner = some i ∧ i.round = round ∧
          i.stage ≠ .collectEstimates) →
      (∀ n ∈ participants, nodeIsByz n = false →
        hasQuorum f (voters (List.range (3 * f + 1))
          ((((Net f).node s n).1.roundInbox owner round).eligiblePreferences (List.range (3 * f + 1)) f)
          fun _ => true) = true) →
      ∀ n ∈ participants, nodeIsByz n = false → AtRound f t n owner round →
      ∃ vote, (ballotTag owner round .finalVote, ballotPayload vote) ∈ ((Net f).node t n).1.outgoing)
      ((3 * f + 1) * smallStep) := by
  refine bounded_eventual_imp fair.sgt ?_ (fair_owner_visit fair)
  intro s t hsv _ visited owner ho round already hready n hn hh halt
  obtain ⟨u, e, he, hu, hcursor, ht⟩ := visited n hn hh owner ho
  obtain ⟨before, hb, hbr, hstage⟩ := already n hn hh
  obtain ⟨item, i, j, heq, hi, hir, hj, hjr, hmove, hvalid⟩ :=
    classify_visit hsv hu hn hh ho hcursor he ht ⟨before, hb, hbr.ge⟩ halt
  have passed := network_stage_stable hsv hu n owner hb hi (hir.trans hbr.symm) hstage
  have quorum := (round_replication_persists hsv hu n owner round).preference_quorum List.nodup_range
    (hready n hn hh)
  let cursorNode := { ((Net f).node u n).1 with cursor := ((Net f).node u n).1.cursor + 1 }
  have past := Node.final_visit (s := cursorNode) hi passed hmove hj (hjr.trans hir.symm) (by
    rw [hir]
    exact quorum)
  let mid := (Net f).doLocalStep n e.1 u
  have hj' : ((Net f).node mid n).1.instances.lookup owner = some j := by
    dsimp [mid]
    rw [MvaImpl.node_doLocalStep]
    split
    · change e.1.1.instances.lookup owner = _
      rw [heq]
      exact hj
    · contradiction
  obtain ⟨vote, hballot⟩ := (network_authors hvalid n owner j hj').2 past
  refine ⟨vote, network_outbox_grows hvalid ht n ?_⟩
  simpa [hjr] using hballot

end ConsensusCandidate.ProposalSelection
