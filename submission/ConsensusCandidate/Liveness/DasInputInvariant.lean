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

/-- Once a node has had the chance to send its row again, this stays so. -/
theorem das_resent_mono {st st' : (impl f).State} (hr : (impl f).sem.Reachable st st') (n : ℕ)
    (h : ((impl f).node st n).fast.rowResent = true) :
    ((impl f).node st' n).fast.rowResent = true := by
  induction hr with
  | refl => exact h
  | @tail mid st' hmid hstep ih =>
    rcases step_fast hstep n with e | ⟨-, e | ⟨msg, -, e⟩⟩
    · rw [e]; exact ih
    · rw [e, (Node.fastSend_resend n _).1, ih]
      rfl
    · rw [e, Node.handleMsg_rowResent]; exact ih

/-- Along a reachable execution, recorded 4-byte input prefixes persist. -/
theorem das_inPrefMsgs_mono {st st' : (impl f).State} (hr : (impl f).sem.Reachable st st') (n : ℕ) :
    ((impl f).node st n).fast.inPrefMsgs ⊆ ((impl f).node st' n).fast.inPrefMsgs := by
  induction hr with
  | refl => exact List.Subset.refl _
  | tail _ hstep ih => exact List.Subset.trans ih (step_inPrefMsgs_mono hstep n)

/-- Once a node has the valid inputs of a quorum, it keeps them. -/
theorem das_ready_mono {st st' : (impl f).State} (hr : (impl f).sem.Reachable st st') (n : ℕ)
    (h : ((impl f).node st n).fast.ready ((impl f).node st n).validVotes = true) :
    ((impl f).node st' n).fast.ready ((impl f).node st' n).validVotes = true := by
  simp only [Fast.ready, isQuorumB_eq, decide_eq_true_eq] at h ⊢
  apply is_quorum_superset h
  intro j hj
  rcases List.mem_append.1 hj with hj | hj
  · apply List.mem_append_left
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hj
    obtain ⟨hm, hval⟩ := List.mem_filter.1 hm
    refine List.mem_map.2 ⟨m, List.mem_filter.2 ⟨(das_bootstrap_mono hr n).2.2.2.1 hm, ?_⟩, rfl⟩
    simp only [isValid, List.any_eq_true] at hval ⊢
    obtain ⟨w, hw, he⟩ := hval
    exact ⟨w, das_valid_vote_mono hr n hw, he⟩
  · apply List.mem_append_right
    split_ifs at hj ⊢
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hj
      obtain ⟨hm, hres⟩ := List.mem_filter.1 hm
      refine List.mem_map.2 ⟨m, List.mem_filter.2 ⟨das_inPrefMsgs_mono hr n hm, ?_⟩, rfl⟩
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hres
      have hmem := List.mem_of_find?_eq_some hw
      have hpred := List.find?_some hw
      exact List.find?_isSome.2 ⟨w, das_valid_vote_mono hr n hmem, hpred⟩
    · exact hj

end Das
