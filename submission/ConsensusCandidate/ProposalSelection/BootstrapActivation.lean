import ConsensusCandidate.ProposalSelection.Bootstrap
import ConsensusCandidate.ProposalSelection.FairVisits
import ConsensusCandidate.ProposalSelection.FairBroadcasts
import ConsensusCandidate.ProposalSelection.DecisionEvidence

namespace ConsensusCandidate.ProposalSelection

open Semantics Byzantine MvaImplWithRBC

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig]

private abbrev J (f : ℕ) := withReliableBroadcast f
private abbrev Net (f : ℕ) := (J f).withBracha

attribute [local instance_reducible] withReliableBroadcast

private theorem self_rounds (s : Node) : RoundsGrow s s :=
  fun _ i hi => ⟨i, hi, Nat.le_refl _⟩

private theorem rounds_by_eq {s t : Node} (he : t.instances = s.instances) : RoundsGrow s t := by
  intro owner i hi
  refine ⟨i, ?_, Nat.le_refl _⟩
  rwa [he]

private theorem base_rounds {f : ℕ} {s : (J f).base.State} {D : Dist (J f).base.State}
    {e : (J f).base.State × ℚ} (h : (J f).base.LocalProbStep s D) (he : e ∈ D) (n : ℕ) :
    RoundsGrow ((J f).base.node s n) ((J f).base.node e.1 n) := by
  cases h with
  | @deliver actor msg _ _ _ _ =>
    rw [List.mem_singleton.1 he, MvaImpl.node_doDeliver]
    split
    · subst n
      exact rounds_by_eq (receiveProgress_instances _ _ _)
    · exact self_rounds _
  | localStep =>
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
    rw [MvaImpl.node_doLocalStep]
    split
    · subst n
      exact Node.advance_rounds hu
    · exact self_rounds _
  | asksAdversary =>
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 he
    exact self_rounds _
  | _ =>
    rw [List.mem_singleton.1 he]
    first
    | exact self_rounds _
    | simp only [MvaImpl.node_doSend, MvaImpl.node_doAsksActivate, MvaImpl.node_doAsksDeal,
        MvaImpl.node_doAsksReconstruct, MvaImpl.node_doAsksCallEval, MvaImpl.node_doCrhCallEval,
        MvaImpl.node_doAsksDelivDeal, MvaImpl.node_doAsksDelivEval, MvaImpl.node_doCrhDelivEval]
      split <;> (first | subst n | skip) <;> exact rounds_by_eq rfl

private theorem step_rounds {f : ℕ} {s t : (J f).State} (h : (J f).sem.step s t) (n : ℕ) :
    RoundsGrow ((J f).node s n) ((J f).node t n) := by
  cases h with
  | addValidVote =>
    rw [MvaImplWithRBC.doAddValidVote]
    change RoundsGrow ((J f).node s n) ((J f).base.node ((J f).base.doAddValidVote _ _ s.1) n)
    rw [MvaImpl.node_doAddValidVote]
    split <;> (first | subst n | skip) <;> exact rounds_by_eq rfl
  | propose =>
    rw [MvaImplWithRBC.doPropose]
    change RoundsGrow ((J f).node s n) ((J f).base.node ((J f).base.doPropose _ _ s.1) n)
    rw [MvaImpl.node_doPropose]
    split <;> (first | subst n | skip) <;> exact rounds_by_eq rfl
  | «return» =>
    rw [MvaImplWithRBC.doReturn]
    change RoundsGrow ((J f).node s n) ((J f).base.node ((J f).base.doReturn _ s.1) n)
    rw [MvaImpl.node_doReturn]
    split <;> (first | subst n | skip) <;> exact rounds_by_eq rfl
  | ofLocal hl he =>
    cases hl with
    | base hb =>
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
      exact base_rounds hb hu n
    | rbcDeliver _ _ _ _ =>
      rw [List.mem_singleton.1 he, MvaImplWithRBC.node_doRbcDeliver]
      split
      · subst n
        exact rounds_by_eq (deliver_instances _ _ _ _)
      · exact self_rounds _
    | rbcActivate _ _ =>
      rw [List.mem_singleton.1 he, MvaImplWithRBC.node_doRbcActivate]
      split <;> (first | subst n | skip) <;> exact self_rounds _
    | rbcBroadcast _ _ =>
      rw [List.mem_singleton.1 he, MvaImplWithRBC.node_doRbcBroadcast]
      split <;> (first | subst n | skip) <;> exact self_rounds _
    | rbcAdversary _ =>
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
      exact self_rounds _

theorem rounds_stable {f : ℕ} {s t : (J f).State} (h : (J f).sem.Reachable s t) (n : ℕ) :
    RoundsGrow ((J f).node s n) ((J f).node t n) := by
  induction h with
  | refl => exact self_rounds _
  | tail _ step ih =>
    intro owner i hi
    obtain ⟨j, hj, hij⟩ := ih owner i hi
    obtain ⟨k, hk, hjk⟩ := step_rounds step n owner j hj
    exact ⟨k, hk, hij.trans hjk⟩

theorem network_rounds_stable {f : ℕ} {s t : (Net f).State}
    (hs : (Net f).sem.ValidState s) (h : (Net f).sem.Reachable s t) (n : ℕ) :
    RoundsGrow ((Net f).node s n).1 ((Net f).node t n).1 := by
  obtain ⟨u, _, hu⟩ := sim_reach (J := J f) sim_init (valid_init_reachable.1 hs)
  obtain ⟨v, hv, hsim⟩ := sim_reach hu h
  rw [hu.node, hsim.node]
  exact rounds_stable hv n

theorem Node.visit_starts {committee : List ℕ} {f owner : ℕ} {s : Node} {e : Node × ℚ}
    (next : committee[s.cursor % committee.length]? = some owner)
    (support : ∃ bit, s.initialEstimate owner = some bit)
    (he : e ∈ (s.advance committee f).outcomes) :
    ∃ i, e.1.instances.lookup owner = some i := by
  cases hi : s.instances.lookup owner with
  | some i =>
    obtain ⟨j, hj, _⟩ := Node.advance_rounds he owner i hi
    exact ⟨j, hj⟩
  | none =>
    obtain ⟨bit, hb⟩ := support
    have hb' : ({ s with cursor := s.cursor + 1 }).initialEstimate owner = some bit := by
      unfold Node.initialEstimate Node.hasAccepted Node.decisionFor at hb ⊢
      exact hb
    unfold Node.advance at he
    simp only [next] at he
    unfold Node.recoverOrAdvance at he
    simp only [hi] at he
    unfold Node.advanceOwner at he
    simp only [hi, hb', LocalAction.outcomes, List.mem_singleton] at he
    cases he
    exact ⟨{}, by simp [Node.emit, Node.putInstance]⟩

/-- When the application can supply an estimate for an owner at each honest
node, the fair rotation starts the binary instance everywhere. -/
theorem fair_start_instance {f : ℕ} [StandardConfig f] {m : ℕ → List (Dist (Net f).State)}
    {bigStep smallStep : ℕ} (fair : FairNetworkTrace (Net f) m bigStep smallStep) :
    BoundedEventual m (fun s t => ∀ owner ∈ participants,
      (∀ u, (Net f).sem.Reachable s u → ∀ n ∈ participants, nodeIsByz n = false →
        ∃ b, (((Net f).node u n).1 : Node).initialEstimate owner = some b) →
      ∀ n ∈ participants, nodeIsByz n = false →
        ∃ i, (((Net f).node t n).1 : Node).instances.lookup owner = some i)
      ((3 * f + 1) * smallStep) := by
  refine bounded_eventual_imp fair.sgt ?_ (fair_owner_visit fair)
  intro s t hsv _ visits owner ho canStart n hn hh
  obtain ⟨u, e, he, hu, hcursor, ht⟩ := visits n hn hh owner ho
  obtain ⟨item, hm, rfl⟩ := List.mem_map.1 he
  let nd := ((Net f).node u n).1
  have hlen : (List.range (3 * f + 1)).length = 3 * f + 1 := List.length_range
  have hlt : owner < 3 * f + 1 := List.mem_range.1 (StandardConfig.participants_eq (f := f) ▸ ho)
  have selected : (List.range (3 * f + 1))[nd.cursor % (List.range (3 * f + 1)).length]? = some owner := by
    rw [hlen, hcursor, List.getElem?_eq_getElem (by rwa [hlen])]
    simp
  obtain ⟨i, hi⟩ := Node.visit_starts selected (canStart u hu n hn hh) hm
  have huvalid := valid_reach_valid hsv hu
  let e : (Net f).NodeState × ℚ := ((item.1, ((Net f).node u n).2), item.2)
  have hemem : e ∈ (Net f).localStep n ((Net f).node u n) := List.mem_map_of_mem hm
  have hstep : (Net f).LocalProbStep u ((Net f).localStepDist n u) := .localStep hn hh
  have hmem : ((Net f).doLocalStep n e.1 u, e.2) ∈ (Net f).localStepDist n u :=
    List.mem_map_of_mem hemem
  have hv : (Net f).sem.ValidState ((Net f).doLocalStep n e.1 u) :=
    .step huvalid (.ofLocal hstep hmem)
  have hfind := network_rounds_stable hv ht n
  have hi' : ((Net f).node ((Net f).doLocalStep n (item.1, ((Net f).node u n).2) u) n).1.instances.lookup
      owner = some i := by
    rw [MvaImpl.node_doLocalStep]
    split
    · exact hi
    · contradiction
  obtain ⟨j, hj, _⟩ := hfind owner i hi'
  exact ⟨j, hj⟩

/-- Honest nodes at or above a round activate its ballots on their next send. -/
theorem fair_current_round_activation {f : ℕ} [StandardConfig f] {m : ℕ → List (Dist (Net f).State)}
    {bigStep smallStep : ℕ} (fair : FairNetworkTrace (Net f) m bigStep smallStep) :
    BoundedEventual m (fun s t => ∀ owner ∈ participants, ∀ round,
      (∀ n ∈ participants, nodeIsByz n = false →
        ∃ i, (((Net f).node s n).1 : Node).instances.lookup owner = some i ∧ round ≤ i.round) →
      ∀ sender ∈ participants, ∀ phase, Activated t (sender, ballotTag owner round phase))
      smallStep := by
  refine bounded_eventual_imp fair.sgt ?_ (fair_requested_activation fair)
  intro s t hsv _ hactivate owner ho round hlevels sender hs phase
  apply hactivate
  intro u hr n hn hh
  obtain ⟨i, hi, hround⟩ := hlevels n hn hh
  obtain ⟨j, hj, hmono⟩ := network_rounds_stable hsv hr n owner i hi
  let nd := ((Net f).node u n).1
  have h := Node.activationRound_atLeast_local nd (List.range (3 * f + 1)) f owner
  rw [hj] at h
  exact Node.activation_ballot nd _ _ _ _ _ _
    (StandardConfig.participants_eq (f := f) ▸ hs)
    (StandardConfig.participants_eq (f := f) ▸ ho)
    (hround.trans (hmono.trans h))

end ConsensusCandidate.ProposalSelection
