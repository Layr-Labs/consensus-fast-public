import ConsensusCandidate.Liveness.DasBootstrapFacts
import ConsensusCandidate.Liveness.DasVoteGate

/-! Sender uniqueness and committee bounds for the inputs used by the bootstrap. -/

open Byzantine Semantics

namespace Das

attribute [local instance_reducible] impl

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig] [TroConfig] {f : ℕ} [StandardConfig f]

/-- Every authenticated message in a reachable network was sent by a participant. -/
theorem das_sent_participant {st : (impl f).State} (hv : (impl f).sem.ValidState st) :
    ∀ msg ∈ st.1.1.sent, msg.1 ∈ participants := by
  induction hv with
  | init => intro msg hm; cases hm
  | @step st st' _ hstep ih =>
    intro msg hm
    cases hstep with
    | addValidVote | propose | «return» => exact ih msg hm
    | ofLocal h he =>
      cases h with
      | base h =>
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        cases h with
        | base h =>
          obtain ⟨e1, he1, rfl⟩ := List.mem_map.1 he0
          cases h with
          | localStep =>
            obtain ⟨e2, -, rfl⟩ := List.mem_map.1 he1
            exact ih msg hm
          | asksAdversary =>
            obtain ⟨e2, -, rfl⟩ := List.mem_map.1 he1
            exact ih msg hm
          | @send nid _ h1 h2 =>
            rw [List.mem_singleton.1 he1] at hm
            change msg ∈ ((impl f).send nid ((impl f).node st nid)).2.map (nid, ·) ++
              st.1.1.sent at hm
            rcases List.mem_append.1 hm with hm | hm
            · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hm
              exact h1
            · exact ih msg hm
          | @byzSend nid _ _ h1 h2 =>
            rw [List.mem_singleton.1 he1] at hm
            rcases List.mem_cons.1 hm with rfl | hm
            · exact h1
            · exact ih msg hm
          | _ => rw [List.mem_singleton.1 he1] at hm; exact ih msg hm
        | rbcAdversary h =>
          cases h with
          | broadcastByz =>
            obtain ⟨e1, he1, rfl⟩ := List.mem_map.1 he0
            rw [List.mem_singleton.1 he1] at hm
            exact ih msg hm
        | _ => rw [List.mem_singleton.1 he0] at hm; exact ih msg hm
      | troAdversary h =>
        cases h with
        | inst h =>
          obtain ⟨e1, he1, rfl⟩ := List.mem_map.1 he
          obtain ⟨e2, -, rfl⟩ := List.mem_map.1 he1
          exact ih msg hm
      | _ => rw [List.mem_singleton.1 he] at hm; exact ih msg hm

/-- Recording only the first input of each sender keeps all recorded senders distinct. -/
theorem das_input_senders_nodup {st : (impl f).State} (hv : (impl f).sem.ValidState st)
    (n : ℕ) : (((impl f).node st n).fast.inMsgs.map Prod.fst).Nodup := by
  induction hv with
  | init => simp [node_init, Node.init]
  | @step st st' _ hstep ih =>
    rcases step_fast hstep n with e | ⟨-, e | ⟨msg, -, e⟩⟩
    · rw [e]
      exact ih
    · rw [e, (Node.fastSend_fast _ _).1]
      exact Fast.sendInput_unique _ _ _ _ (by rw [Fast.choose_fields]; exact ih)
    · rw [e]
      exact Node.handleMsg_nodup msg _ ih

/-- Every recorded input is attributed to a member of the public committee. -/
theorem das_input_senders_part {st : (impl f).State} (hv : (impl f).sem.ValidState st)
    (n : ℕ) : ((impl f).node st n).fast.inMsgs.map Prod.fst ⊆ participants := by
  induction hv with
  | init => simp [node_init, Node.init]
  | @step st st' hv hstep ih =>
    rcases step_fast hstep n with e | ⟨hn, e | ⟨msg, hm, e⟩⟩
    · rw [e]
      exact ih
    · rw [e, (Node.fastSend_fast _ _).1]
      rcases (Node.sendInput_choose_vote n _).2.1 with hI | ⟨v, -, -, hI⟩ <;> rw [hI]
      · exact ih
      · intro k hk
        rw [List.map_append, List.mem_append] at hk
        rcases hk with hk | hk
        · exact ih hk
        · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hk
          subst hk
          exact hn
    · rw [e]
      intro k hk
      obtain ⟨m, hm', rfl⟩ := List.mem_map.1 hk
      exact Node.handleMsg_input_part msg _
        (fun a ha => ih (List.mem_map.2 ⟨a, ha, rfl⟩))
        (das_sent_participant hv msg hm) m hm'

/-- The first-input table fits within the public support-message decoder bound. -/
theorem das_input_length_le {st : (impl f).State} (hv : (impl f).sem.ValidState st)
    (n : ℕ) : ((impl f).node st n).fast.inMsgs.length ≤ participants.length := by
  have h := List.Nodup.length_le_of_subset (das_input_senders_nodup hv n)
    (das_input_senders_part hv n)
  simpa only [List.length_map] using h

/-- A single implementation step preserves the fields needed by the fast bootstrap. -/
theorem das_bootstrap_step {st st' : (impl f).State} (hstep : (impl f).sem.step st st')
    (n : ℕ) :
    (((impl f).node st n).fast.inSent = true → ((impl f).node st' n).fast.inSent = true) ∧
      ((impl f).node st n).fast.inMsgs ⊆ ((impl f).node st' n).fast.inMsgs ∧
      ((impl f).node st n).fast.supMsgs ⊆ ((impl f).node st' n).fast.supMsgs ∧
      ((impl f).node st n).fast.supSent ⊆ ((impl f).node st' n).fast.supSent := by
  rcases step_fast hstep n with e | ⟨-, e | ⟨msg, -, e⟩⟩
  · rw [e]
    exact ⟨id, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
  · rw [e]
    refine ⟨Node.fastSend_inSent_mono n _, ?_, ?_, Node.fastSend_supSent_mono n _⟩
    · rw [(Node.fastSend_fast _ _).1]
      exact List.Subset.trans (by rw [Fast.choose_fields]; exact List.Subset.refl _)
        (Fast.sendInput_inMsgs_sub _ _ _ _)
    · rw [(Node.fastSend_bootstrap_fields _ _).2.1]
  · rw [e]
    have hb := Node.handleMsg_bootstrap msg ((impl f).node st n)
    exact ⟨fun h => hb.1.trans h, hb.2.2.1, hb.2.2.2, by rw [hb.2.1]⟩

/-- Along a reachable execution, sent inputs and support and the received bootstrap tables persist. -/
theorem das_bootstrap_mono {st st' : (impl f).State} (hv : (impl f).sem.ValidState st)
    (hr : (impl f).sem.Reachable st st') (n : ℕ) :
    (((impl f).node st n).fast.inSent = true → ((impl f).node st' n).fast.inSent = true) ∧
      ((impl f).node st n).fast.inMsgs ⊆ ((impl f).node st' n).fast.inMsgs ∧
      ((impl f).node st n).fast.supMsgs ⊆ ((impl f).node st' n).fast.supMsgs ∧
      ((impl f).node st n).fast.supSent ⊆ ((impl f).node st' n).fast.supSent := by
  induction hr with
  | refl => exact ⟨id, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
  | @tail mid st' hmid hstep ih =>
    have hs := das_bootstrap_step hstep n
    exact ⟨fun h => hs.1 (ih.1 h), List.Subset.trans ih.2.1 hs.2.1,
      List.Subset.trans ih.2.2.1 hs.2.2.1, List.Subset.trans ih.2.2.2 hs.2.2.2⟩

/-- Once a node has the valid inputs of a quorum, it keeps them. -/
theorem das_ready_mono {st st' : (impl f).State} (hv : (impl f).sem.ValidState st)
    (hr : (impl f).sem.Reachable st st') (n : ℕ)
    (h : ((impl f).node st n).fast.ready ((impl f).node st n).validVotes = true) :
    ((impl f).node st' n).fast.ready ((impl f).node st' n).validVotes = true := by
  simp only [Fast.ready, isQuorumB_eq, decide_eq_true_eq] at h ⊢
  apply is_quorum_superset h
  intro j hj
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hj
  obtain ⟨hm, hval⟩ := List.mem_filter.1 hm
  refine List.mem_map.2 ⟨m, List.mem_filter.2 ⟨(das_bootstrap_mono hv hr n).2.1 hm, ?_⟩, rfl⟩
  simp only [isValid, List.any_eq_true] at hval ⊢
  obtain ⟨w, hw, he⟩ := hval
  exact ⟨w, das_valid_vote_mono hr n hw, he⟩

/-- With the valid inputs of a quorum, a step that leaves the vote absent keeps the support fixed. -/
theorem das_supSent_step_stable {st st' : (impl f).State} (hstep : (impl f).sem.step st st')
    (n : ℕ) (hr : ((impl f).node st n).fast.ready ((impl f).node st n).validVotes = true)
    (hs : ((impl f).node st n).fast.supSent ≠ [])
    (hvn : ((impl f).node st' n).fast.vote = none) :
    ((impl f).node st' n).fast.supSent = ((impl f).node st n).fast.supSent := by
  rcases step_fast hstep n with e | ⟨-, e | ⟨msg, -, e⟩⟩
  · rw [e]
  · rw [e] at hvn ⊢
    exact Node.fastSend_supSent_stable n _ hr hs hvn
  · rw [e]
    exact (Node.handleMsg_bootstrap msg _).2.1

/-- With the valid inputs of a quorum, the support of a node remains unchanged until it votes. -/
theorem das_supSent_stable {st st' : (impl f).State} (hv : (impl f).sem.ValidState st)
    (hr : (impl f).sem.Reachable st st') (n : ℕ)
    (hq : ((impl f).node st n).fast.ready ((impl f).node st n).validVotes = true)
    (hs : ((impl f).node st n).fast.supSent ≠ [])
    (hvn : ((impl f).node st' n).fast.vote = none) :
    ((impl f).node st' n).fast.supSent = ((impl f).node st n).fast.supSent := by
  revert hvn
  induction hr with
  | refl => intro _; rfl
  | @tail mid st' hmid hstep ih =>
    intro hvn
    have hmidnone : ((impl f).node mid n).fast.vote = none := by
      by_contra hm
      exact step_vote_ne_none hstep hm hvn
    have he := ih hmidnone
    exact (das_supSent_step_stable hstep n (das_ready_mono hv hmid n hq) (by rwa [he]) hvn).trans he

end Das
