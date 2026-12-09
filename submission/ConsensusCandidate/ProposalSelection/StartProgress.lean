import ConsensusCandidate.ProposalSelection.ProposalProgress

namespace ConsensusCandidate.ProposalSelection

open Semantics Byzantine MvaImplWithRBC

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig]

private abbrev J (f : ℕ) := withReliableBroadcast f
private abbrev Net (f : ℕ) := (J f).withBracha

attribute [local instance_reducible] withReliableBroadcast

def AnyAccepted (f : ℕ) (s : (Net f).State) : Prop :=
  ∃ owner n, n ∈ participants ∧ nodeIsByz n = false ∧
    ((Net f).node s n).1.decisionFor owner = some (owner, true)

def ActiveAll (f : ℕ) (s : (Net f).State) : Prop :=
  ∀ owner ∈ participants, ActiveOwner f s owner

private theorem accepted_owner_participates {f owner n : ℕ} [StandardConfig f] {s : (Net f).State}
    (valid : (Net f).sem.ValidState s) (accept : ((Net f).node s n).1.decisionFor owner = some (owner, true)) :
    owner ∈ participants := by
  obtain ⟨source, value, _, _, _, u, uv, sim, bytes, ⟨wire, _⟩, _⟩ := accepted_inputs valid accept
  exact (rbc_input_valid (reachable_rbc_valid uv) (owner, [0]) (by simp [wire])).1

theorem fair_network_validation {f : ℕ} [StandardConfig f]
    {m : ℕ → List (Dist (Net f).State)} (sgt : SegmentTrace (Net f).probSem m)
    {mM : ℕ → List (Dist MvaState)} (sgtM : SegmentTrace mvaProbSem mM)
    (linked : SgtRefinement m mM (networkRefinement f).refine)
    {voteDelay : ℕ} (spread : BoundedEventual mM Consensus.ValidationSpread voteDelay) :
    BoundedEventual m (fun s t => ∀ source ∈ participants, nodeIsByz source = false → ∀ v,
      v ∈ ((Net f).node s source).1.validVotes ∨ ((Net f).node s source).1.ownProposal = some v →
      ∀ n ∈ participants, nodeIsByz n = false → v ∈ ((Net f).node t n).1.validVotes)
      voteDelay := by
  refine bounded_eventual_refine sgtM sgt (sgt_refinement_sym.1 linked) ?_ spread
  intro sM tM s t _ _ propagated _ _ hs ht source hsrc hsh v hv n hn hh
  have link := link_input hs source v hsrc hsh
  exact (link_input ht n v hn hh).2.2
    (propagated source n v hsrc hsh hn hh (hv.imp link.2.1 link.1.1))

private def Informed (f : ℕ) (s : (Net f).State) (owner : ℕ) : Prop :=
  ∃ v, ∀ n ∈ participants, nodeIsByz n = false →
    ((Net f).node s n).1.proposals.lookup owner = some v ∧ v ∈ ((Net f).node s n).1.validVotes

private theorem start_informed {f : ℕ} [StandardConfig f] {m : ℕ → List (Dist (Net f).State)}
    {bigStep smallStep : ℕ} (fair : FairNetworkTrace (Net f) m bigStep smallStep) :
    BoundedEventual m (fun s t => ∀ owner ∈ participants, Informed f s owner → ActiveOwner f t owner)
      ((3 * f + 1) * smallStep) := by
  refine bounded_eventual_imp fair.sgt ?_ (fair_start_instance fair)
  intro s t valid reach start owner ho known
  obtain ⟨v, informed⟩ := known
  apply start owner ho
  intro u hu n hn hh
  obtain ⟨proposal, vote⟩ := informed n hn hh
  have persisted := choice_after_reach valid hu n
  exact ⟨true, Node.init_true_of_proposal _ (persisted.1.proposal owner v proposal) (persisted.2 vote)⟩

private theorem honest_owner_informed {f : ℕ} [StandardConfig f]
    {m : ℕ → List (Dist (Net f).State)} {bigStep smallStep voteDelay : ℕ}
    (fair : FairNetworkTrace (Net f) m bigStep smallStep)
    {mM : ℕ → List (Dist MvaState)} (sgtM : SegmentTrace mvaProbSem mM)
    (linked : SgtRefinement m mM (networkRefinement f).refine)
    (spread : BoundedEventual mM Consensus.ValidationSpread voteDelay) :
    BoundedEventual m (fun s t => ∀ owner ∈ participants, nodeIsByz owner = false →
      (∃ v, ((Net f).node s owner).1.ownProposal = some v) → Informed f t owner)
      ((smallStep + 3 * (bigStep + smallStep)) + voteDelay) := by
  refine bounded_eventual_bounded_eventual fair.sgt ?_ (fair_honest_proposal fair)
    (fair_network_validation fair.sgt sgtM linked spread)
  intro s mid t valid first second publish validate owner ho hh proposed
  obtain ⟨v, hv⟩ := proposed
  refine ⟨v, ?_⟩
  intro n hn nh
  have atMid := publish owner ho hh v hv n hn nh
  exact ⟨(choice_after_reach (valid_reach_valid valid first) second n).1.proposal owner v atMid,
    validate owner ho hh v (.inr (own_proposal_persists valid first ho hh hv)) n hn nh⟩

private theorem accepted_owner_informed {f : ℕ} [StandardConfig f]
    {m : ℕ → List (Dist (Net f).State)} {bigStep smallStep voteDelay : ℕ}
    (fair : FairNetworkTrace (Net f) m bigStep smallStep)
    {mM : ℕ → List (Dist MvaState)} (sgtM : SegmentTrace mvaProbSem mM)
    (linked : SgtRefinement m mM (networkRefinement f).refine)
    (spread : BoundedEventual mM Consensus.ValidationSpread voteDelay) :
    BoundedEventual m (fun s t => ∀ owner ∈ participants, ∀ n,
      ((Net f).node s n).1.decisionFor owner = some (owner, true) → Informed f t owner)
      ((smallStep + 3 * (bigStep + smallStep)) + voteDelay) := by
  refine bounded_eventual_bounded_eventual fair.sgt ?_ (fair_known_proposal fair)
    (fair_network_validation fair.sgt sgtM linked spread)
  intro s mid t valid first second publish validate owner ho n accept
  obtain ⟨v, known, sender, hs, hh, hv⟩ := publish owner ho n accept
  refine ⟨v, ?_⟩
  intro k hk kh
  exact ⟨(choice_after_reach (valid_reach_valid valid first) second k).1.proposal owner v (known k hk kh),
    validate sender hs hh v (.inl ((choice_after_reach valid first sender).2 hv)) k hk kh⟩

private theorem first_accept_from_active {f : ℕ} [StandardConfig f]
    {m : ℕ → List (Dist (Net f).State)} {bigStep smallStep : ℕ}
    (fair : FairNetworkTrace (Net f) m bigStep smallStep) :
    BoundedEventual m (fun s t => (∃ owner ∈ participants, ActiveOwner f s owner) → AnyAccepted f t)
      (threePhaseWindow f bigStep smallStep + catchUpWindow f bigStep smallStep) := by
  classical
  refine bounded_eventual_imp fair.sgt ?_ (fair_advance_one_round fair)
  intro s t valid reach advance active
  by_contra noAccept
  obtain ⟨owner, ho, started⟩ := active
  have levels : CurrentAtLeast f s owner 0 := fun n hn hh =>
    ⟨_, (started n hn hh).choose_spec, Nat.zero_le _⟩
  obtain ⟨u, ur, sim⟩ := sim_reach (J := J f) sim_init (valid_init_reachable.1 (valid_reach_valid valid reach))
  have uv := valid_init_reachable.2 ur
  have uniform : UniformEstimates u.2.valueOf owner 0 true := by
    intro n honest wire
    have hh := (node_is_byz_false n).2 honest
    have hn := (rbc_input_valid (reachable_rbc_valid uv) (n, ballotTag owner 0 .estimate) (by simp [wire])).1
    have accept := (reachable_broadcast_initial f uv n owner false hh wire).2 rfl
    obtain ⟨o, result⟩ := (((J f).node u n).hasAccepted_iff).1 accept
    rw [← sim.node n] at result
    exact noAccept ⟨o, n, hn, hh, result⟩
  obtain ⟨n, hn⟩ := honest_set_nonempty
  obtain ⟨hp, honest⟩ := (honest_set_correct n).1 hn
  have hh := (node_is_byz_false n).2 honest
  have past := advance owner ho 0 levels n hp hh
  rw [sim.node] at past
  obtain ⟨v, hv⟩ := verdict_after_uniform uv uniform past
  obtain ⟨r, b, record, _⟩ := Node.record_of_decisionFor hv
  have verdict : ((J f).node u n).decisionFor owner = some (owner, b) :=
    Node.decisionFor_of_record record
  cases b
  · obtain ⟨i, hi, hd⟩ := Option.bind_eq_some_iff.1 record
    have w := reachable_decisions_justified f uv n owner i r false hi hd
    obtain ⟨sender, hs, wire⟩ := w.valid_initial (reachable_honest_estimate_history f uv)
    exact uniform sender hs wire
  · rw [← sim.node n] at verdict
    exact noAccept ⟨owner, n, hp, hh, verdict⟩

private theorem decided_same_bit {f owner n k : ℕ} [StandardConfig f] {s : (Net f).State}
    (valid : (Net f).sem.ValidState s) {v w : ℕ × Bool}
    (left : ((Net f).node s n).1.decisionFor owner = some v)
    (right : ((Net f).node s k).1.decisionFor owner = some w) : v = w := by
  obtain ⟨u, ur, sim⟩ := sim_reach (J := J f) sim_init (valid_init_reachable.1 valid)
  rw [sim.node] at left right
  exact reachable_binary_agreement (valid_init_reachable.2 ur) left right

def AcceptedEverywhere (f : ℕ) (s : (Net f).State) : Prop :=
  ∃ owner ∈ participants, ∀ n ∈ participants, nodeIsByz n = false →
    ((Net f).node s n).1.decisionFor owner = some (owner, true)

private theorem fair_start_accepted {f : ℕ} [StandardConfig f]
    {m : ℕ → List (Dist (Net f).State)} {bigStep smallStep voteDelay : ℕ}
    (fair : FairNetworkTrace (Net f) m bigStep smallStep)
    {mM : ℕ → List (Dist MvaState)} (sgtM : SegmentTrace mvaProbSem mM)
    (linked : SgtRefinement m mM (networkRefinement f).refine)
    (spread : BoundedEventual mM Consensus.ValidationSpread voteDelay) :
    BoundedEventual m (fun s t => AnyAccepted f s → AcceptedEverywhere f t)
      ((((smallStep + 3 * (bigStep + smallStep)) + voteDelay) + (3 * f + 1) * smallStep) +
        (3 * f + 2) * spreadWindow f bigStep smallStep) := by
  have enabled := bounded_eventual_bounded_eventual fair.sgt
    (C := fun s t => ∀ owner ∈ participants, ∀ n,
      ((Net f).node s n).1.decisionFor owner = some (owner, true) → ActiveOwner f t owner)
    (fun _ _ _ _ _ _ a b owner ho n h => b owner ho (a owner ho n h))
    (accepted_owner_informed fair sgtM linked spread) (start_informed fair)
  refine bounded_eventual_bounded_eventual fair.sgt ?_ enabled (fair_all_verdicts fair)
  intro s u t valid first second start finish accepted
  obtain ⟨owner, n, hn, hh, ha⟩ := accepted
  have ho := accepted_owner_participates valid ha
  have uv := valid_reach_valid valid first
  have tv := valid_reach_valid uv second
  have persists := (choice_after_reach valid first n).1.verdict owner (owner, true) ha
  have all := finish owner ho (start owner ho n ha) ⟨n, hn, hh, _, persists⟩
  refine ⟨owner, ho, ?_⟩
  intro k hk kh
  obtain ⟨v, hv⟩ := all k hk kh
  rw [← decided_same_bit tv ((choice_after_reach uv second n).1.verdict owner (owner, true) persists) hv] at hv
  exact hv

private theorem fair_start_remaining {f : ℕ} [StandardConfig f]
    {m : ℕ → List (Dist (Net f).State)} {bigStep smallStep : ℕ}
    (fair : FairNetworkTrace (Net f) m bigStep smallStep) :
    BoundedEventual m (fun s t => AcceptedEverywhere f s → ActiveAll f t ∧ AcceptedEverywhere f t)
      ((3 * f + 1) * smallStep) := by
  refine bounded_eventual_imp fair.sgt ?_ (fair_start_instance fair)
  intro s t valid reach activate accepted
  obtain ⟨owner, ho, yes⟩ := accepted
  have remains (u : (Net f).State) (hu : (Net f).sem.Reachable s u) (n : ℕ)
      (hn : n ∈ participants) (hh : nodeIsByz n = false) :
      ((Net f).node u n).1.decisionFor owner = some (owner, true) :=
    (choice_after_reach valid hu n).1.verdict owner (owner, true) (yes n hn hh)
  refine ⟨?_, owner, ho, fun n hn hh => remains t reach n hn hh⟩
  intro k hk
  refine activate k hk ?_
  intro u hu n hn hh
  let nd := ((Net f).node u n).1
  exact nd.can_init_of_accepted k (nd.hasAccepted_iff.2 ⟨owner, remains u hu n hn hh⟩)

theorem fair_start_all {f : ℕ} [StandardConfig f]
    {m : ℕ → List (Dist (Net f).State)} {bigStep smallStep voteDelay : ℕ}
    (fair : FairNetworkTrace (Net f) m bigStep smallStep)
    {mM : ℕ → List (Dist MvaState)} (sgtM : SegmentTrace mvaProbSem mM)
    (linked : SgtRefinement m mM (networkRefinement f).refine)
    (spread : BoundedEventual mM Consensus.ValidationSpread voteDelay) :
    ∃ delay, BoundedEventual m (fun s t => InputsSupplied f s → ActiveAll f t ∧ AcceptedEverywhere f t) delay := by
  have active := bounded_eventual_bounded_eventual fair.sgt
    (C := fun s t => InputsSupplied f s → ∃ owner ∈ participants, ActiveOwner f t owner)
    (fun _ _ _ _ _ _ informed start supplied => by
      obtain ⟨owner, hp⟩ := honest_set_nonempty
      obtain ⟨ho, honest⟩ := (honest_set_correct owner).1 hp
      have hh := (node_is_byz_false owner).2 honest
      exact ⟨owner, ho, start owner ho (informed owner ho hh (supplied owner ho hh))⟩)
    (honest_owner_informed fair sgtM linked spread) (start_informed fair)
  have first := bounded_eventual_bounded_eventual fair.sgt
    (fun _ _ _ _ _ _ start accept supplied => accept (start supplied)) active (first_accept_from_active fair)
  have all := bounded_eventual_bounded_eventual fair.sgt
    (fun _ _ _ _ _ _ one together supplied => together (one supplied))
    first (fair_start_accepted fair sgtM linked spread)
  exact ⟨_, bounded_eventual_bounded_eventual fair.sgt
    (fun _ _ _ _ _ _ ready all supplied => all (ready supplied)) all (fair_start_remaining fair)⟩

end ConsensusCandidate.ProposalSelection
