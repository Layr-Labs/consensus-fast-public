import ConsensusCandidate.ProposalSelection.BootstrapHistory
import ConsensusCandidate.ProposalSelection.DeliveryTracking

namespace ConsensusCandidate.ProposalSelection

open Byzantine Semantics

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig]

private abbrev J (f : ℕ) := withReliableBroadcast f

attribute [local instance_reducible] withReliableBroadcast

theorem accepted_proposal_available {f owner n : ℕ} [StandardConfig f]
    {s : (J f).State} (hv : (J f).sem.ValidState s)
    (decision : ((J f).node s n).decisionFor owner = some (owner, true)) :
    ∃ sender v, sender ∈ participants ∧ nodeIsByz sender = false ∧
      ((J f).node s sender).proposals.lookup owner = some v ∧
      v ∈ ((J f).node s sender).validVotes := by
  unfold Node.decisionFor at decision
  obtain ⟨i, hi, h⟩ := Option.bind_eq_some_iff.1 decision
  obtain ⟨⟨round, bit⟩, hbit, h⟩ := Option.bind_eq_some_iff.1 h
  have htrue : bit = true := by simpa using h
  subst bit
  have w := reachable_decisions_justified f hv n owner i round true hi hbit
  obtain ⟨sender, honest, wire⟩ := w.valid_initial (reachable_honest_estimate_history f hv)
  have hh := (node_is_byz_false sender).2 honest
  have hp := (rbc_input_valid (reachable_rbc_valid hv) (sender, ballotTag owner 0 .estimate) (by simp [wire])).1
  obtain ⟨v, hpv, hvote⟩ := (reachable_broadcast_initial f hv sender owner true hh wire).1 rfl
  exact ⟨sender, v, hp, hh, hpv, hvote⟩

theorem verdict_in_map {committee : List ℕ} {s : Node} {verdicts : List (ℕ × Bool)}
    (h : committee.mapM s.decisionFor = some verdicts)
    {v : ℕ × Bool} (hv : v ∈ verdicts) :
    ∃ owner ∈ committee, s.decisionFor owner = some v := by
  induction committee generalizing verdicts with
  | nil =>
    simp at h
    cases h
    cases hv
  | cons owner committee ih =>
    rw [List.mapM_cons] at h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨tail, ht, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    rcases List.mem_cons.1 hv with rfl | hm
    · exact ⟨owner, List.mem_cons_self, ha⟩
    · obtain ⟨n, hn, hit⟩ := ih ht hm
      exact ⟨n, List.mem_cons_of_mem _ hn, hit⟩

/-- A selected proposal was validated by some honest node. Validation spread
therefore applies even when the proposer is Byzantine. -/
theorem selected_has_honest_validation {f n : ℕ} [StandardConfig f] {s : (J f).State}
    (hv : (J f).sem.ValidState s) {v : ConsensusVal}
    (h : ((J f).node s n).selected (List.range (3 * f + 1)) = some v) :
    ∃ sender ∈ participants, nodeIsByz sender = false ∧ v ∈ ((J f).node s sender).validVotes := by
  obtain ⟨verdicts, winner, hd, hw, hlookup⟩ := selected_evidence h
  have hm := List.mem_of_find?_eq_some hw
  have hb := List.find?_some hw
  obtain ⟨owner, ho, hd⟩ := verdict_in_map hd hm
  have howner : owner = winner.1 := by
    unfold Node.decisionFor at hd
    obtain ⟨i, _, hd⟩ := Option.bind_eq_some_iff.1 hd
    obtain ⟨r, _, hd⟩ := Option.bind_eq_some_iff.1 hd
    have same : (owner, r.2) = winner := by simpa using hd
    exact congrArg Prod.fst same
  subst owner
  have pair : winner = (winner.1, true) := Prod.ext rfl hb
  have decision := hd.trans (congrArg some pair)
  obtain ⟨hp, value, hpPart, hpHonest, hlocal, hvalid⟩ :=
    accepted_proposal_available hv decision
  have both {node : ℕ} {value : ConsensusVal}
      (hs : ((J f).node s node).proposals.lookup winner.1 = some value) :
      ∃ bytes, s.2.valueOf (winner.1, [0]) = some bytes ∧ ConsensusValSerial.decode bytes = some value := by
    obtain ⟨before, after, he, _⟩ := List.lookup_eq_some_iff.1 hs
    exact (reachable_node_observation f hv node).proposals _ _ (by simp [he])
  obtain ⟨a, ha, hda⟩ := both hlookup
  obtain ⟨b, hb, hdb⟩ := both hlocal
  have he := Option.some.inj (ha.symm.trans hb)
  subst b
  have hsame := Option.some.inj (hda.symm.trans hdb)
  subst value
  exact ⟨hp, hpPart, hpHonest, hvalid⟩

end ConsensusCandidate.ProposalSelection
