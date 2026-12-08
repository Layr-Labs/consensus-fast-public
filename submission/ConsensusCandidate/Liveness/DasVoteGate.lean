import ConsensusCandidate.Liveness.DasConverge

/-!
# Vote prerequisites of the fallback instances

The round-service gate ensures that activating an RBC or TRO instance requires the
node's round-zero vote. The vote persists, so receiving either functionality's output
also witnesses that the node has already voted.
-/

open Byzantine Semantics

namespace Das

attribute [local instance_reducible] impl

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig] [TroConfig] {f : ℕ} [StandardConfig f]

/-- A serviced round requires a round-zero vote. -/
theorem Node.vote_of_mem_rounds {s : Node} {r : ℕ} (h : r ∈ s.rounds) :
    s.fast.vote ≠ none := by
  intro hv
  simp [Node.rounds, hv] at h

/-- A cast vote remains present after an implementation step. -/
theorem step_vote_ne_none {st st' : (impl f).State} (hstep : (impl f).sem.step st st')
    {n : ℕ} (h : ((impl f).node st n).fast.vote ≠ none) :
    ((impl f).node st' n).fast.vote ≠ none := by
  obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 h
  rw [step_vote_mono hstep ho]
  simp

/-- Every activated TRO instance belongs to a node that has cast its round-zero vote. -/
theorem das_tro_activation_vote {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {n r : ℕ} (h : (n, r) ∈ st.2.activations) :
    ((impl f).node st n).fast.vote ≠ none := by
  induction hval with
  | init => simp [MvaImplWithRbcTro.sem, MvaImplWithRbcTro.init, TroState.init] at h
  | @step st st' _ hstep ih =>
    apply step_vote_ne_none hstep
    cases step_cases hstep with
    | stutter _ _ ht | addValidVote _ _ _ _ _ _ ht | propose _ _ _ _ _ _ ht
    | decide _ _ _ _ _ ht | act _ _ _ _ _ _ _ _ _ ht | @«return» _ _ _ _ _ _ _ _ ht
    | rbcActivate _ _ _ _ ht | rbcBroadcast _ _ _ _ ht | rbcDeliver _ _ _ _ _ _ _ ht
    | rbcByz _ _ _ _ _ ht =>
      rw [ht] at h
      exact ih h
    | @troActivate m _ _ hn _ _ ht =>
      rw [ht, TroState.mem_activateAll] at h
      rcases h with ⟨rfl, hr⟩ | h
      · exact Node.vote_of_mem_rounds hr
      · exact ih h
    | troVote _ _ _ _ ht =>
      rw [ht, TroState.activations_voteAll] at h
      exact ih h
    | troPropose _ _ _ _ ht =>
      rw [ht, TroState.activations_proposeAll] at h
      exact ih h
    | troDeliver _ _ _ _ _ _ _ _ ht =>
      rw [ht, TroState.activations_update] at h
      exact ih h
    | troAdversary _ _ _ ht =>
      rw [ht, TroState.activations_update] at h
      exact ih h

/-- Every activated RBC instance belongs to a node that has cast its round-zero vote. -/
theorem das_rbc_activation_vote {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {n : ℕ} {i : RbcId} (h : (n, i) ∈ st.1.2.activations) :
    ((impl f).node st n).fast.vote ≠ none := by
  induction hval with
  | init => simp [MvaImplWithRbcTro.sem, MvaImplWithRbcTro.init, MvaImplWithRBC.init,
      RbcState.init] at h
  | @step st st' _ hstep ih =>
    apply step_vote_ne_none hstep
    cases step_cases hstep with
    | rbcActivate _ _ _ hr _ =>
      rw [hr, RbcState.mem_activateAll] at h
      rcases h with ⟨rfl, h⟩ | h
      · simp only [impl, List.mem_flatMap] at h
        obtain ⟨r, hr, -⟩ := h
        exact Node.vote_of_mem_rounds hr
      · exact ih h
    | rbcBroadcast _ _ _ hr _ =>
      rw [hr, (RbcState.activations_delivs_broadcastAll _ _ _).1] at h
      exact ih h
    | stutter _ hr _ | rbcByz _ _ _ _ hr _ | troActivate _ _ _ hr _ | troVote _ _ _ hr _
    | troPropose _ _ _ hr _ | troAdversary _ _ hr _ | addValidVote _ _ _ _ _ hr _
    | propose _ _ _ _ _ hr _ | «return» _ _ _ _ _ hr _ | decide _ _ _ _ hr _
    | rbcDeliver _ _ _ _ _ _ hr _ | troDeliver _ _ _ _ _ _ _ hr _ | act _ _ _ _ _ _ _ _ hr _ =>
      rw [hr] at h
      exact ih h

/-- Receiving an RBC1 output implies that the receiver has already voted. -/
theorem das_rbc1_output_vote {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {n r k : ℕ} (h : ((impl f).node st n).rbc1Outputs.lookup (r, k) ≠ none) :
    ((impl f).node st n).fast.vote ≠ none := by
  obtain ⟨hd, -⟩ := (das_node_rbc1_received hval r n k).1 h
  obtain ⟨-, -, ha, -⟩ := rbc_deliv_valid ((impl f).rbc_valid_of_valid hval) n _ hd
  exact das_rbc_activation_vote hval ha

/-- Receiving an RBC2 output implies that the receiver has already voted. -/
theorem das_rbc2_output_vote {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {n r k : ℕ} (h : ((impl f).node st n).rbc2Outputs.lookup (r, k) ≠ none) :
    ((impl f).node st n).fast.vote ≠ none := by
  obtain ⟨hd, -⟩ := (das_node_rbc2_received hval r n k).1 h
  obtain ⟨-, -, ha, -⟩ := rbc_deliv_valid ((impl f).rbc_valid_of_valid hval) n _ hd
  exact das_rbc_activation_vote hval ha

/-- Receiving a TRO output implies that the receiver has already voted. -/
theorem das_tro_output_vote {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {n r : ℕ} (h : ((impl f).node st n).troOutputs.lookup r ≠ none) :
    ((impl f).node st n).fast.vote ≠ none := by
  rw [das_node_tro_outputs_correct hval r n] at h
  exact das_tro_activation_vote hval
    (tro_output_activated ((impl f).tro_valid_of_valid hval) r n h)

end Das
