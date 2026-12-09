import ConsensusCandidate.ProposalSelection.StartProgress
import Consensus.Statements

namespace ConsensusCandidate.ProposalSelection

open Semantics Byzantine MvaImplWithRBC

section

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig]

private abbrev J (f : ℕ) := withReliableBroadcast f
private abbrev Net (f : ℕ) := (J f).withBracha

attribute [local instance_reducible] withReliableBroadcast

private def chance (f : ℕ) : ℚ := (1 / 2 : ℚ) ^ (3 * f + 1)

private theorem chance_positive (f : ℕ) : 0 < chance f := pow_pos (by norm_num) _

private theorem chance_le_one (f : ℕ) : chance f ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

private theorem fair_verdict_trial {f : ℕ} [StandardConfig f]
    {m : ℕ → List (Dist (Net f).State)} {bigStep smallStep : ℕ}
    (fair : FairNetworkTrace (Net f) m bigStep smallStep) {owner : ℕ} (ho : owner ∈ participants) :
    ∃ delay, BoundedProbEventual m (fun s t => ActiveOwner f s owner → AllVerdicts f t owner)
      (chance f) delay := by
  refine ⟨_, bounded_prob_eventual_bounded_eventual fair.sgt ?_
    (fair_first_verdict_trial fair ho) (fair_all_verdicts fair)⟩
  intro s u t valid first _ decision all started
  exact all owner ho (started.reach valid first) (decision started)

private def IncludesVerdicts (f : ℕ) (s : (Net f).State) (owners : List ℕ) : Prop :=
  ∀ owner ∈ owners, AllVerdicts f s owner

private theorem fair_verdict_list {f : ℕ} [StandardConfig f]
    {m : ℕ → List (Dist (Net f).State)} {bigStep smallStep : ℕ}
    (fair : FairNetworkTrace (Net f) m bigStep smallStep) (owners : List ℕ) (sub : owners ⊆ participants) :
    ∃ delay, BoundedProbEventual m (fun s t => ActiveAll f s → IncludesVerdicts f t owners)
      ((chance f) ^ owners.length) delay := by
  induction owners with
  | nil =>
    refine ⟨0, ?_⟩
    rw [List.length_nil, pow_zero]
    refine bounded_eventual_implies_bounded_prob_eventual fair.sgt ?_
    refine bounded_eventual_imp fair.sgt ?_ (bounded_eventual_true 0)
    intro s t _ _ _ _ owner no
    cases no
  | cons owner others ih =>
    have ho := sub List.mem_cons_self
    have hsub : others ⊆ participants := fun n hn => sub (List.mem_cons_of_mem _ hn)
    obtain ⟨first, hfirst⟩ := ih hsub
    obtain ⟨second, hsecond⟩ := fair_verdict_trial fair ho
    rw [List.length_cons, pow_succ]
    refine ⟨first + second, bounded_prob_eventual_bounded_prob_eventual fair.sgt (chance_positive f).le
      ?_ hfirst hsecond⟩
    intro s u t valid move₁ move₂ previous newest active n hn
    rcases List.mem_cons.1 hn with heq | hn
    · subst n
      exact newest ((active owner ho).reach valid move₁)
    · exact (previous active n hn).reach (valid_reach_valid valid move₁) move₂

private theorem AcceptedEverywhere.reach {f : ℕ} {s t : (Net f).State}
    (valid : (Net f).sem.ValidState s) (step : (Net f).sem.Reachable s t)
    (h : AcceptedEverywhere f s) : AcceptedEverywhere f t := by
  obtain ⟨owner, ho, decided⟩ := h
  exact ⟨owner, ho, fun n hn hh =>
    (choice_after_reach valid step n).1.verdict owner (owner, true) (decided n hn hh)⟩

private theorem map_verdicts {s : Node} {owners : List ℕ}
    (existsVerdict : ∀ owner ∈ owners, ∃ v, s.decisionFor owner = some v) :
    ∃ verdicts, owners.mapM s.decisionFor = some verdicts ∧
      ∀ owner ∈ owners, ∀ v, s.decisionFor owner = some v → v ∈ verdicts := by
  induction owners with
  | nil => exact ⟨[], rfl, fun owner impossible => False.elim (List.not_mem_nil impossible)⟩
  | cons owner tail ih =>
    obtain ⟨a, ha⟩ := existsVerdict owner List.mem_cons_self
    obtain ⟨rest, hr, hmem⟩ := ih (fun n hn => existsVerdict n (List.mem_cons_of_mem _ hn))
    refine ⟨a :: rest, by simp [List.mapM_cons, ha, hr], ?_⟩
    intro k hk v hv
    rcases List.mem_cons.1 hk with rfl | ht
    · rw [ha] at hv
      cases hv
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hmem k ht v hv)

private theorem fair_select_after_verdicts {f : ℕ} [StandardConfig f]
    {m : ℕ → List (Dist (Net f).State)} {bigStep smallStep : ℕ}
    (fair : FairNetworkTrace (Net f) m bigStep smallStep) :
    BoundedEventual m (fun s t => IncludesVerdicts f s participants → AcceptedEverywhere f s → AllSelected f t)
      (smallStep + 3 * (bigStep + smallStep)) := by
  refine bounded_eventual_imp fair.sgt ?_ (fair_known_proposal fair)
  intro s t valid reach deliver all accepted n hn hh
  obtain ⟨first, firstPart, firstTrue⟩ := accepted
  obtain ⟨ds, hds, included⟩ := map_verdicts
    (s := ((Net f).node s n).1) (owners := participants) (fun owner ho => all owner ho n hn hh)
  have existsTrue := included first firstPart (first, true) (firstTrue n hn hh)
  have winnerExists : ∃ v, ds.find? Prod.snd = some v := by
    cases h : ds.find? Prod.snd with
    | some v => exact ⟨v, rfl⟩
    | none => exact False.elim (by simpa using List.find?_eq_none.1 h (first, true) existsTrue)
  obtain ⟨winner, hw⟩ := winnerExists
  obtain ⟨owner, ho, verdict⟩ := verdict_in_map hds (List.mem_of_find?_eq_some hw)
  obtain ⟨r, b, record, eq⟩ := Node.record_of_decisionFor verdict
  have hb := List.find?_some hw
  rw [eq] at hb
  change b = true at hb
  subst b
  have decision : ((Net f).node s n).1.decisionFor owner = some (owner, true) :=
    Node.decisionFor_of_record record
  obtain ⟨v, delivered, _⟩ := deliver owner ho n decision
  have growth := (choice_after_reach valid reach n).1
  have preserved : ∀ (ls : List ℕ) (ds : List (ℕ × Bool)), ls.mapM (((Net f).node s n).1.decisionFor) = some ds →
      ls.mapM (((Net f).node t n).1.decisionFor) = some ds := by
    intro ls
    induction ls with
    | nil => intro ds h; exact h
    | cons k ks ih =>
      intro ds h
      rw [List.mapM_cons] at h ⊢
      obtain ⟨first, hf, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨tail, ht, h⟩ := Option.bind_eq_some_iff.1 h
      rw [growth.verdict k first hf, ih tail ht]
      exact h
  have hmap : (List.range (3 * f + 1)).mapM (((Net f).node t n).1.decisionFor) = some ds := by
    rw [← StandardConfig.participants_eq (f := f)]
    exact preserved participants ds hds
  refine ⟨v, ?_⟩
  unfold Node.selected
  rw [hmap]
  change (ds.find? Prod.snd).bind (fun winner => ((Net f).node t n).1.proposals.lookup winner.1) = some v
  rw [hw, eq]
  exact delivered n hn hh

/-- The independent proposal selector implements the frozen termination
contract for every fair scheduler and every validation delay. -/
theorem network_termination (f : ℕ) [StandardConfig f] :
    Consensus.Termination (Net f) (networkRefinement f) := by
  apply termination_from_selection_trial f
  intro m bigStep smallStep fair mM sgtM linked voteDelay spread
  obtain ⟨bootstrap, active⟩ := fair_start_all fair sgtM linked spread
  obtain ⟨binary, verdicts⟩ := fair_verdict_list fair participants (List.Subset.refl _)
  refine ⟨chance f ^ participants.length, pow_pos (chance_positive f) _, pow_le_one₀ (chance_positive f).le
    (chance_le_one f), bootstrap + binary + (smallStep + 3 * (bigStep + smallStep)), ?_⟩
  have ready := bounded_eventual_bounded_prob_eventual fair.sgt
    (C := fun s t => InputsSupplied f s → IncludesVerdicts f t participants ∧ AcceptedEverywhere f t)
    (fun s u t valid first second started complete input =>
      ⟨complete (started input).1, (started input).2.reach (valid_reach_valid valid first) second⟩)
    active verdicts
  exact bounded_prob_eventual_bounded_eventual fair.sgt
    (fun _ _ _ _ _ _ decided select input => select (decided input).1 (decided input).2)
    ready (fair_select_after_verdicts fair)


end

/-- Safety and termination for the same executable and refinement. -/
theorem certificate : Consensus.Certificate protocol := by
  intro p
  letI : ConsensusInputConfig := p.input
  letI : ConsensusValSerial := p.serialization
  letI : ConsensusParticipant := standardParticipant p.f
  letI : ConsensusCommittee := standardCommittee p.f
  letI : AsksConfig := p.asks
  intro faults
  letI : ConsensusNodeAssump := faults.assignment
  letI : ConsensusParticipantIsByz := participantIsByz
  letI : ConsensusAssump := standard_assump p.f faults.honestCount
  exact ⟨networkRefinement p.f, network_agreement p.f, network_validity p.f, network_termination p.f⟩

end ConsensusCandidate.ProposalSelection
