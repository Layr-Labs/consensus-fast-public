import ConsensusCandidate.ProposalSelection.RoundAgreement

namespace ConsensusCandidate.ProposalSelection

open Semantics Byzantine

theorem broadcastAll_value_origin {st : RbcState} {sender : ℕ}
    {bs : List (ByteString × ByteString)} {id : RbcId} {payload : ByteString}
    (h : (st.broadcastAll sender bs).valueOf id = some payload) :
    st.valueOf id = some payload ∨ (id.1 = sender ∧ (id.2, payload) ∈ bs) := by
  induction bs generalizing st with
  | nil => exact .inl h
  | cons b bs ih =>
    simp only [RbcState.broadcastAll, List.foldl_cons] at ih h
    split_ifs at h
    · rcases ih h with h' | ⟨hs, hm⟩
      · rw [RbcState.valueOf_broadcast] at h'
        split_ifs at h' with hi
        · subst id
          cases h'
          exact .inr ⟨rfl, List.mem_cons_self⟩
        · exact .inl h'
      · exact .inr ⟨hs, List.mem_cons_of_mem _ hm⟩
    · rcases ih h with h' | ⟨hs, hm⟩
      · exact .inl h'
      · exact .inr ⟨hs, List.mem_cons_of_mem _ hm⟩

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusNodeAssump]
  [AsksConfig]

attribute [local instance_reducible] withReliableBroadcast

theorem outgoing_of_wire_broadcast {s : Node} {tag payload : ByteString}
    (notProposal : tag ≠ [0]) (h : (tag, payload) ∈ s.broadcasts) :
    (tag, payload) ∈ s.outgoing := by
  rcases List.mem_append.1 h with hp | hm
  · cases hown : s.ownProposal with
    | none => simp [hown] at hp
    | some value =>
      simp only [hown, Option.map_some, Option.toList_some, List.mem_singleton, Prod.mk.injEq] at hp
      exact (notProposal hp.1).elim
  · exact (List.mem_filter.1 hm).1

theorem ballotTag_ne_proposal (owner round : ℕ) (phase : Phase) : ballotTag owner round phase ≠ [0] := by
  intro h
  have he := congrArg List.head? h
  cases phase <;> cases he

theorem outgoing_of_ballot_broadcast {s : Node} {owner round : ℕ} {phase : Phase} {vote : Option Bool}
    (h : (ballotTag owner round phase, ballotPayload vote) ∈ s.broadcasts) :
    (ballotTag owner round phase, ballotPayload vote) ∈ s.outgoing :=
  outgoing_of_wire_broadcast (ballotTag_ne_proposal _ _ _) h

theorem outgoing_of_estimate_broadcast {s : Node} {owner round : ℕ} {bit : Bool}
    (h : (ballotTag owner round .estimate, ballotPayload (some bit)) ∈ s.broadcasts) :
    (ballotTag owner round .estimate, ballotPayload (some bit)) ∈ s.outgoing :=
  outgoing_of_ballot_broadcast h

/-- Every honest reliable broadcast of a later estimate has an actual earlier
round witness, including estimates from recovery steps. -/
theorem reachable_honest_estimate_history (f : ℕ) {st : (withReliableBroadcast f).State}
    (reachable : (withReliableBroadcast f).sem.ValidState st) :
    HonestEstimateHistory st.2.valueOf f := by
  induction reachable with
  | init =>
    intro sender owner round bit hh h
    change RbcState.init.valueOf _ = _ at h
    simp [RbcState.init, RbcState.valueOf] at h
  | @step prior next hprior step ih =>
    cases step with
    | addValidVote | propose | «return» => exact ih
    | ofLocal hlocal he =>
      cases hlocal with
      | base hb =>
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
        exact ih
      | @rbcActivate actor _ hp hh =>
        rw [List.mem_singleton.1 he]
        intro sender owner round bit hs h
        have heq : ∀ id, ((withReliableBroadcast f).doRbcActivate actor prior).2.valueOf id =
            prior.2.valueOf id := by
          intro id
          simp [MvaImplWithRBC.doRbcActivate, RbcState.valueOf, RbcState.inputs_activateAll]
        rw [heq] at h
        exact (ih sender owner round bit hs h).extend (fun id payload hold => (heq id).trans hold)
      | @rbcBroadcast actor _ hp hh =>
        rw [List.mem_singleton.1 he]
        intro sender owner round bit hs h
        change (prior.2.broadcastAll actor ((withReliableBroadcast f).node prior actor).broadcasts).valueOf _ =
          some (ballotPayload (some bit)) at h
        have mono := rbc_input_mono (RbcState.broadcastAll_reachable hp hh
          (((withReliableBroadcast f).node prior actor).broadcasts) prior.2)
        rcases broadcastAll_value_origin h with hprev | ⟨heq, hm⟩
        · exact (ih sender owner round bit hs hprev).extend mono
        · exact (reachable_estimates_justified f hprior actor owner round bit
            (outgoing_of_estimate_broadcast hm)).extend mono
      | rbcDeliver _ _ _ _ =>
        rw [List.mem_singleton.1 he]
        exact ih
      | rbcAdversary hb =>
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
        cases hb with
        | @broadcastByz actor tag payload _ hp hh hnone =>
          cases List.mem_singleton.1 hu
          intro sender owner round bit hs h
          change (prior.2.broadcast (actor, tag) payload).valueOf _ = _ at h
          rw [RbcState.valueOf_broadcast] at h
          split at h
          · rename_i heq
            have hs' : sender = actor := congrArg Prod.fst heq
            subst actor
            rw [(node_is_byz_false sender).2 hs] at hh
            contradiction
          · exact (ih sender owner round bit hs h).extend
              (rbc_input_mono (Relation.ReflTransGen.single (.broadcastByz hp hh hnone)))

variable [ConsensusCommittee] [ConsensusAssump]

theorem reachable_binary_agreement {f : ℕ} [StandardConfig f] {st : (withReliableBroadcast f).State}
    (reachable : (withReliableBroadcast f).sem.ValidState st) {n m owner : ℕ} {u v : ℕ × Bool}
    (hu : ((withReliableBroadcast f).node st n).decisionFor owner = some u)
    (hv : ((withReliableBroadcast f).node st m).decisionFor owner = some v) : u = v := by
  unfold Node.decisionFor at hu hv
  obtain ⟨left, hl, hu⟩ := Option.bind_eq_some_iff.1 hu
  obtain ⟨right, hr, hv⟩ := Option.bind_eq_some_iff.1 hv
  obtain ⟨⟨r, b⟩, hd, hu⟩ := Option.bind_eq_some_iff.1 hu
  obtain ⟨⟨t, c⟩, he, hv⟩ := Option.bind_eq_some_iff.1 hv
  cases hu
  cases hv
  have wl := reachable_decisions_justified f reachable n owner left r b hl hd
  have wr := reachable_decisions_justified f reachable m owner right t c hr he
  exact congrArg (Prod.mk owner) (wl.agree (reachable_honest_estimate_history f reachable) wr)

/-- All results available at the application interface of a reachable state agree. -/
theorem reachable_selection_agreement {f : ℕ} [StandardConfig f] {st : (withReliableBroadcast f).State}
    (reachable : (withReliableBroadcast f).sem.ValidState st) {n m : ℕ} {v w : ConsensusVal}
    (hleft : ((withReliableBroadcast f).node st n).selected (List.range (3 * f + 1)) = some v)
    (hright : ((withReliableBroadcast f).node st m).selected (List.range (3 * f + 1)) = some w) : v = w := by
  refine (reachable_node_observation f reachable n).selection_agreement
    (reachable_node_observation f reachable m) ?_ hleft hright
  intro owner _ u v hu hv
  exact reachable_binary_agreement reachable hu hv

end ConsensusCandidate.ProposalSelection
