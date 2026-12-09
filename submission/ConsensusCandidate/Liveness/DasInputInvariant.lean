import ConsensusCandidate.Liveness.DasVoteGate

/-! Persistence of the messages sent and received in the bootstrap. -/

open Byzantine Semantics

namespace Das

attribute [local instance_reducible] impl

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig] [TroConfig] {f : ℕ} [StandardConfig f]

/-- Along a reachable execution, the sent messages and the received ones of the bootstrap persist. -/
theorem das_bootstrap_mono {st st' : (impl f).State} (hr : (impl f).sem.Reachable st st') (n : ℕ) :
    (((impl f).node st n).fast.inSent = true → ((impl f).node st' n).fast.inSent = true) ∧
      (((impl f).node st n).fast.pingSent = true → ((impl f).node st' n).fast.pingSent = true) ∧
      (((impl f).node st n).fast.vote ≠ none → ((impl f).node st' n).fast.vote ≠ none) ∧
      ((impl f).node st n).fast.inMsgs ⊆ ((impl f).node st' n).fast.inMsgs ∧
      ((impl f).node st n).fast.pingMsgs ⊆ ((impl f).node st' n).fast.pingMsgs ∧
      ((impl f).node st n).fast.voteMsgs ⊆ ((impl f).node st' n).fast.voteMsgs := by
  induction hr with
  | refl => exact ⟨id, id, id, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
  | @tail mid st' hmid hstep ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := das_bootstrap_step hstep n
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := ih
    exact ⟨fun h => h1 (i1 h), fun h => h2 (i2 h), fun h => h3 (i3 h), List.Subset.trans i4 h4,
      List.Subset.trans i5 h5, List.Subset.trans i6 h6⟩

/-- The row of a node that has voted, or its absence, does not change. -/
theorem das_row_voted {st st' : (impl f).State} (hr : (impl f).sem.Reachable st st') (n : ℕ)
    (hv : ((impl f).node st n).fast.vote ≠ none) :
    ((impl f).node st' n).fast.grp.row = ((impl f).node st n).fast.grp.row := by
  induction hr with
  | refl => rfl
  | @tail mid st' hmid hstep ih =>
    rw [← ih]
    rcases step_fast hstep n with e | ⟨-, e | ⟨msg, -, e⟩⟩
    · rw [e]
    · rw [e]
      exact Node.fastSend_row_voted n _ ((das_bootstrap_mono hmid n).2.2.1 hv)
    · rw [e]
      exact Node.handleMsg_row msg _

/-- Once a node has the valid inputs of a quorum, it keeps them. -/
theorem das_ready_mono {st st' : (impl f).State} (hr : (impl f).sem.Reachable st st') (n : ℕ)
    (h : ((impl f).node st n).fast.ready ((impl f).node st n).validVotes = true) :
    ((impl f).node st' n).fast.ready ((impl f).node st' n).validVotes = true := by
  simp only [Fast.ready, isQuorumB_eq, decide_eq_true_eq] at h ⊢
  apply is_quorum_superset h
  intro j hj
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hj
  obtain ⟨hm, hval⟩ := List.mem_filter.1 hm
  refine List.mem_map.2 ⟨m, List.mem_filter.2 ⟨(das_bootstrap_mono hr n).2.2.2.1 hm, ?_⟩, rfl⟩
  simp only [isValid, List.any_eq_true] at hval ⊢
  obtain ⟨w, hw, he⟩ := hval
  exact ⟨w, das_valid_vote_mono hr n hw, he⟩

/-- Recorded self-proposal votes persist along a reachable execution. -/
theorem das_ownVote_mono {st st' : (impl f).State} (hr : (impl f).sem.Reachable st st') (n : ℕ) :
    ((impl f).node st n).fast.ownVoteMsgs ⊆ ((impl f).node st' n).fast.ownVoteMsgs := by
  induction hr with
  | refl => exact List.Subset.refl _
  | @tail mid st' _ hstep ih =>
    refine List.Subset.trans ih ?_
    rcases step_fast hstep n with e | ⟨-, e | ⟨msg, -, e⟩⟩
    · rw [e]
    · rw [e, Node.fastSend_ownVoteMsgs]
    · rw [e]
      exact Node.handleMsg_ownVote_mono msg _

/-- Recorded chunk-referenced votes persist along a reachable execution. -/
theorem das_chunkVote_mono {st st' : (impl f).State} (hr : (impl f).sem.Reachable st st') (n : ℕ) :
    ((impl f).node st n).fast.chunkVoteMsgs ⊆ ((impl f).node st' n).fast.chunkVoteMsgs := by
  induction hr with
  | refl => exact List.Subset.refl _
  | @tail mid st' _ hstep ih =>
    refine List.Subset.trans ih ?_
    rcases step_fast hstep n with e | ⟨-, e | ⟨msg, -, e⟩⟩
    · rw [e]
    · rw [e, Node.fastSend_chunkVoteMsgs]
    · rw [e]
      exact Node.handleMsg_chunkVote_mono msg _

end Das
