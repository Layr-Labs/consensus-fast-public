import ConsensusCandidate.ProposalSelection.QuorumReplication

namespace ConsensusCandidate.ProposalSelection

open Semantics Byzantine MvaImplWithRBC

private theorem matching_members_lookup {α : Type} {l : List (ℕ × α)} {n : ℕ} {v : α}
    (agrees : ∀ w, (n, w) ∈ l → w = v) (present : (n, v) ∈ l) : l.lookup n = some v := by
  induction l with
  | nil => cases present
  | cons entry tail ih =>
    obtain ⟨sender, value⟩ := entry
    by_cases he : sender = n
    · subst sender
      simp [agrees value List.mem_cons_self]
    · have hb : (n == sender) = false := beq_eq_false_iff_ne.2 (Ne.symm he)
      have ht : (n, v) ∈ tail := by
        rcases List.mem_cons.1 present with h | h
        · exact (he (congrArg Prod.fst h).symm).elim
        · exact h
      have hs := ih (fun w hw => agrees w (List.mem_cons_of_mem _ hw)) ht
      simpa [List.lookup_cons, hb] using hs

private theorem stable_observation {broadcast : RbcId → Option ByteString}
    {committee : List ℕ} {owner round : ℕ} {a b : RoundVotes}
    (observed : RoundObservation broadcast owner round a) (kept : BallotsGrow a b) :
    BallotsReplicated a b committee := by
  have same {x y : Option Bool} {id : RbcId}
      (hx : broadcast id = some (ballotPayload x)) (hy : broadcast id = some (ballotPayload y)) : x = y := by
    have equal := congrArg (fun wire => wire.bind decodeBallotPayload) (hx.symm.trans hy)
    simpa using equal
  constructor
  · intro sender hs bit hm
    apply kept.estimate
    apply matching_members_lookup _ hm
    intro w hw
    exact Option.some.inj (same (observed.estimates sender w hw) (observed.estimates sender bit hm))
  · intro sender hs bit hm
    apply kept.preference
    apply matching_members_lookup _ hm
    intro w hw
    exact Option.some.inj (same (observed.preferences sender w hw) (observed.preferences sender bit hm))
  · intro sender hs vote hm
    apply kept.finalVote
    apply matching_members_lookup _ hm
    intro w hw
    exact same (observed.finalVotes sender w hw) (observed.finalVotes sender vote hm)

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig]

private abbrev J (f : ℕ) := withReliableBroadcast f
private abbrev Net (f : ℕ) := (J f).withBracha

attribute [local instance_reducible] withReliableBroadcast

theorem round_replication_persists {f : ℕ} {s t : (Net f).State}
    (valid : (Net f).sem.ValidState s) (hr : (Net f).sem.Reachable s t) (n owner round : ℕ) :
    BallotsReplicated (((Net f).node s n).1.roundInbox owner round)
      (((Net f).node t n).1.roundInbox owner round) (List.range (3 * f + 1)) := by
  obtain ⟨u, hu, hsim⟩ := sim_reach (J := J f) sim_init (valid_init_reachable.1 valid)
  obtain ⟨v, huv, vsim⟩ := sim_reach hsim hr
  rw [hsim.node, vsim.node]
  exact stable_observation
    (Node.observe_inbox (reachable_node_observation f (valid_init_reachable.2 hu) n) owner round)
    (reach_inbox huv n owner round)

theorem final_quorum_persists {f : ℕ} {s t : (Net f).State}
    (valid : (Net f).sem.ValidState s) (hr : (Net f).sem.Reachable s t) (n owner round : ℕ)
    {p : Option Bool → Bool}
    (h : hasQuorum f (voters (List.range (3 * f + 1))
      ((((Net f).node s n).1.roundInbox owner round).eligibleFinalVotes (List.range (3 * f + 1)) f) p) = true) :
    hasQuorum f (voters (List.range (3 * f + 1))
      ((((Net f).node t n).1.roundInbox owner round).eligibleFinalVotes (List.range (3 * f + 1)) f) p) = true :=
  (round_replication_persists valid hr n owner round).final_quorum List.nodup_range h

end ConsensusCandidate.ProposalSelection
