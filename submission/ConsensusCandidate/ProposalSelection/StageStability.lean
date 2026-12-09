import ConsensusCandidate.ProposalSelection.StageVisits
import ConsensusCandidate.ProposalSelection.BootstrapActivation

namespace ConsensusCandidate.ProposalSelection

open Semantics Byzantine MvaImplWithRBC

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig]

private abbrev J (f : ℕ) := withReliableBroadcast f
private abbrev Net (f : ℕ) := (J f).withBracha

attribute [local instance_reducible] withReliableBroadcast

private def KeepsStage (s t : Node) : Prop :=
  ∀ owner i j, s.instances.lookup owner = some i → t.instances.lookup owner = some j →
    j.round = i.round → i.stage ≠ .collectEstimates → j.stage ≠ .collectEstimates

private theorem unchanged_stage {s t : Node} (same : t.instances = s.instances) : KeepsStage s t := by
  intro owner i j hi hj _ h
  rw [same, hi] at hj
  cases hj
  exact h

private theorem base_stage {f : ℕ} {s : (J f).base.State} {D : Dist (J f).base.State}
    {e : (J f).base.State × ℚ} (h : (J f).base.LocalProbStep s D) (he : e ∈ D) (n : ℕ) :
    KeepsStage ((J f).base.node s n) ((J f).base.node e.1 n) := by
  cases h with
  | @deliver actor msg _ _ _ _ =>
    rw [List.mem_singleton.1 he, MvaImpl.node_doDeliver]
    split
    · subst n
      exact unchanged_stage (receiveProgress_instances _ _ _)
    · exact unchanged_stage rfl
  | localStep =>
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
    rw [MvaImpl.node_doLocalStep]
    split
    · subst n
      exact fun owner i j hi hj hr hs => Node.past_estimates_persists_visit hi hs hu hj hr
    · exact unchanged_stage rfl
  | asksAdversary =>
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 he
    exact unchanged_stage rfl
  | _ =>
    rw [List.mem_singleton.1 he]
    first
    | exact unchanged_stage rfl
    | simp only [MvaImpl.node_doSend, MvaImpl.node_doAsksActivate, MvaImpl.node_doAsksDeal,
        MvaImpl.node_doAsksReconstruct, MvaImpl.node_doAsksCallEval, MvaImpl.node_doCrhCallEval,
        MvaImpl.node_doAsksDelivDeal, MvaImpl.node_doAsksDelivEval, MvaImpl.node_doCrhDelivEval]
      split <;> (first | subst n | skip) <;> exact unchanged_stage rfl

private theorem step_stage {f : ℕ} {s t : (J f).State} (h : (J f).sem.step s t) (n : ℕ) :
    KeepsStage ((J f).node s n) ((J f).node t n) := by
  cases h with
  | addValidVote =>
    rw [MvaImplWithRBC.doAddValidVote]
    change KeepsStage ((J f).node s n) ((J f).base.node ((J f).base.doAddValidVote _ _ s.1) n)
    rw [MvaImpl.node_doAddValidVote]
    split <;> (first | subst n | skip) <;> exact unchanged_stage rfl
  | propose =>
    rw [MvaImplWithRBC.doPropose]
    change KeepsStage ((J f).node s n) ((J f).base.node ((J f).base.doPropose _ _ s.1) n)
    rw [MvaImpl.node_doPropose]
    split <;> (first | subst n | skip) <;> exact unchanged_stage rfl
  | «return» =>
    rw [MvaImplWithRBC.doReturn]
    change KeepsStage ((J f).node s n) ((J f).base.node ((J f).base.doReturn _ s.1) n)
    rw [MvaImpl.node_doReturn]
    split <;> (first | subst n | skip) <;> exact unchanged_stage rfl
  | ofLocal hl he =>
    cases hl with
    | base hb =>
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
      exact base_stage hb hu n
    | rbcDeliver _ _ _ _ =>
      rw [List.mem_singleton.1 he, MvaImplWithRBC.node_doRbcDeliver]
      split
      · subst n
        exact unchanged_stage (deliver_instances _ _ _ _)
      · exact unchanged_stage rfl
    | rbcActivate _ _ =>
      rw [List.mem_singleton.1 he, MvaImplWithRBC.node_doRbcActivate]
      split <;> (first | subst n | skip) <;> exact unchanged_stage rfl
    | rbcBroadcast _ _ =>
      rw [List.mem_singleton.1 he, MvaImplWithRBC.node_doRbcBroadcast]
      split <;> (first | subst n | skip) <;> exact unchanged_stage rfl
    | rbcAdversary _ =>
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
      exact unchanged_stage rfl

private theorem reach_stage {f : ℕ} {s t : (J f).State} (h : (J f).sem.Reachable s t) (n : ℕ) :
    KeepsStage ((J f).node s n) ((J f).node t n) := by
  induction h with
  | refl => exact unchanged_stage rfl
  | @tail mid next hreach hstep ih =>
    intro owner i j hi hj hround hp
    obtain ⟨k, hk, hik⟩ := rounds_stable hreach n owner i hi
    obtain ⟨j', hj', hkj⟩ := rounds_stable (Relation.ReflTransGen.single hstep) n owner k hk
    rw [hj] at hj'
    cases hj'
    have heq : k.round = i.round := by omega
    exact step_stage hstep n owner k j hk hj (by omega) (ih owner i k hi hk heq hp)

theorem network_stage_stable {f : ℕ} {s t : (Net f).State}
    (hvs : (Net f).sem.ValidState s) (hr : (Net f).sem.Reachable s t) (n owner : ℕ)
    {i j : BinaryInstance} (hi : ((Net f).node s n).1.instances.lookup owner = some i)
    (hj : ((Net f).node t n).1.instances.lookup owner = some j) (hround : j.round = i.round)
    (hp : i.stage ≠ .collectEstimates) : j.stage ≠ .collectEstimates := by
  obtain ⟨u, _, simU⟩ := sim_reach (J := J f) sim_init (valid_init_reachable.1 hvs)
  obtain ⟨v, huv, simV⟩ := sim_reach simU hr
  rw [simU.node] at hi
  rw [simV.node] at hj
  exact reach_stage huv n owner i j hi hj hround hp

end ConsensusCandidate.ProposalSelection
