import ConsensusCandidate.Liveness.DasBootstrapFacts
import ConsensusCandidate.Liveness.DasConverge

/-!
# The gate of the RBC and TRO instances

Activating an RBC or TRO instance requires the vote of the node in round `0` and the votes of a quorum
(`Fast.Gate`). Both persist, so receiving an output of RBC or TRO also witnesses that the gate of the
node is open.
-/

open Byzantine Semantics

namespace Das

attribute [local instance_reducible] impl

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig] [TroConfig] {f : ℕ} [StandardConfig f]

/-- The flags and the vote of a node persist after an implementation step, and what it has received only
grows. -/
theorem das_bootstrap_step {st st' : (impl f).State} (hstep : (impl f).sem.step st st')
    (n : ℕ) :
    (((impl f).node st n).fast.inSent = true → ((impl f).node st' n).fast.inSent = true) ∧
      (((impl f).node st n).fast.pingSent = true → ((impl f).node st' n).fast.pingSent = true) ∧
      (((impl f).node st n).fast.vote ≠ none → ((impl f).node st' n).fast.vote ≠ none) ∧
      ((impl f).node st n).fast.inMsgs ⊆ ((impl f).node st' n).fast.inMsgs ∧
      ((impl f).node st n).fast.pingMsgs ⊆ ((impl f).node st' n).fast.pingMsgs ∧
      ((impl f).node st n).fast.voteMsgs ⊆ ((impl f).node st' n).fast.voteMsgs := by
  rcases step_fast hstep n with e | ⟨-, e | ⟨msg, -, e⟩⟩
  · rw [e]
    exact ⟨id, id, id, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
  · obtain ⟨h1, h2, h3, -⟩ := Node.fastSend_fast n ((impl f).node st n)
    rw [e, h1, h2, h3]
    exact ⟨Node.fastSend_inSent_mono, Node.fastSend_pingSent_mono, Node.fastSend_voted n _,
      List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := Node.handleMsg_fast msg ((impl f).node st n)
    obtain ⟨h5, h6, -⟩ := Node.handleMsg_msgs msg ((impl f).node st n)
    rw [e]
    exact ⟨fun h => h1.trans h, fun h => h2.trans h, fun h => by rwa [h3], h5, h6, h4⟩

theorem step_bootTicks {st st' : (impl f).State} (hstep : (impl f).sem.step st st')
    (n : ℕ) : ((impl f).node st n).fast.bootTicks ≤ ((impl f).node st' n).fast.bootTicks := by
  rcases step_fast hstep n with e | ⟨-, e | ⟨msg, -, e⟩⟩
  · rw [e]
  · rw [e]
    exact Node.fastSend_bootTicks_mono n _
  · rw [e, Node.handleMsg_bootTicks]

theorem step_voteTicks {st st' : (impl f).State} (hstep : (impl f).sem.step st st')
    (n : ℕ) : ((impl f).node st n).fast.voteTicks ≤ ((impl f).node st' n).fast.voteTicks := by
  rcases step_fast hstep n with e | ⟨-, e | ⟨msg, -, e⟩⟩
  · rw [e]
  · rw [e]
    exact Node.fastSend_voteTicks_mono n _
  · rw [e, Node.handleMsg_voteTicks]

theorem step_inStarted {st st' : (impl f).State} (hstep : (impl f).sem.step st st') (n : ℕ)
    (h : ((impl f).node st n).fast.inSent = true ∨ 1 ≤ ((impl f).node st n).fast.crhPhase) :
    ((impl f).node st' n).fast.inSent = true ∨ 1 ≤ ((impl f).node st' n).fast.crhPhase := by
  rcases step_fast hstep n with e | ⟨-, e | ⟨msg, -, e⟩⟩
  · rw [e]; exact h
  · rw [e]; exact Node.fastSend_inStarted_mono h
  · rw [e]
    exact h.imp (fun h1 => (Node.handleMsg_fast msg _).1.1.trans h1)
      (fun h2 => by rw [Node.handleMsg_crhPhase]; exact h2)

/-- An open gate stays open after an implementation step. -/
theorem step_gate {st st' : (impl f).State} (hstep : (impl f).sem.step st st')
    {n : ℕ} (h : ((impl f).node st n).fast.Gate) : ((impl f).node st' n).fast.Gate :=
  have hs := das_bootstrap_step hstep n
  h.mono hs.2.2.1 hs.2.2.2.2.2 (step_bootTicks hstep n)

/-- Every activated TRO instance belongs to a node with an open gate. -/
theorem das_tro_activation_gate {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {n r : ℕ} (h : (n, r) ∈ st.2.activations) :
    ((impl f).node st n).fast.Gate := by
  induction hval with
  | init => simp [MvaImplWithRbcTro.sem, MvaImplWithRbcTro.init, TroState.init] at h
  | @step st st' _ hstep ih =>
    apply step_gate hstep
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
      · exact (Node.mem_rounds.1 hr).1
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

/-- Every activated RBC instance belongs to a node with an open gate. -/
theorem das_rbc_activation_gate {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {n : ℕ} {i : RbcId} (h : (n, i) ∈ st.1.2.activations) :
    ((impl f).node st n).fast.Gate := by
  induction hval with
  | init => simp [MvaImplWithRbcTro.sem, MvaImplWithRbcTro.init, MvaImplWithRBC.init,
      RbcState.init] at h
  | @step st st' _ hstep ih =>
    apply step_gate hstep
    cases step_cases hstep with
    | rbcActivate _ _ _ hr _ =>
      rw [hr, RbcState.mem_activateAll] at h
      rcases h with ⟨rfl, h⟩ | h
      · simp only [impl, List.mem_flatMap] at h
        obtain ⟨r, hr, -⟩ := h
        exact (Node.mem_rounds.1 hr).1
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

/-- Receiving an RBC1 output implies that the gate of the receiver is open. -/
theorem das_rbc1_output_gate {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {n r k : ℕ} (h : ((impl f).node st n).rbc1Outputs.lookup (r, k) ≠ none) :
    ((impl f).node st n).fast.Gate := by
  obtain ⟨hd, -⟩ := (das_node_rbc1_received hval r n k).1 h
  obtain ⟨-, -, ha, -⟩ := rbc_deliv_valid ((impl f).rbc_valid_of_valid hval) n _ hd
  exact das_rbc_activation_gate hval ha

/-- Receiving an RBC2 output implies that the gate of the receiver is open. -/
theorem das_rbc2_output_gate {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {n r k : ℕ} (h : ((impl f).node st n).rbc2Outputs.lookup (r, k) ≠ none) :
    ((impl f).node st n).fast.Gate := by
  obtain ⟨hd, -⟩ := (das_node_rbc2_received hval r n k).1 h
  obtain ⟨-, -, ha, -⟩ := rbc_deliv_valid ((impl f).rbc_valid_of_valid hval) n _ hd
  exact das_rbc_activation_gate hval ha

/-- Receiving a TRO output implies that the gate of the receiver is open. -/
theorem das_tro_output_gate {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {n r : ℕ} (h : ((impl f).node st n).troOutputs.lookup r ≠ none) :
    ((impl f).node st n).fast.Gate := by
  rw [das_node_tro_outputs_correct hval r n] at h
  exact das_tro_activation_gate hval
    (tro_output_activated ((impl f).tro_valid_of_valid hval) r n h)

end Das
