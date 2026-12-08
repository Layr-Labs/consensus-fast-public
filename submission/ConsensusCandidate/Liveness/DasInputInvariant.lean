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
      exact ih
    · rw [e]
      exact Node.handleMsg_nodup msg _ ih

/-- Every recorded input is attributed to a member of the public committee. -/
theorem das_input_senders_part {st : (impl f).State} (hv : (impl f).sem.ValidState st)
    (n : ℕ) : ((impl f).node st n).fast.inMsgs.map Prod.fst ⊆ participants := by
  induction hv with
  | init => simp [node_init, Node.init]
  | @step st st' hv hstep ih =>
    rcases step_fast hstep n with e | ⟨-, e | ⟨msg, hm, e⟩⟩
    · rw [e]
      exact ih
    · rw [e, (Node.fastSend_fast _ _).1]
      exact ih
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

/-- A step that leaves the vote absent keeps an already supported quorum fixed. -/
theorem das_supSent_step_stable {st st' : (impl f).State} (hstep : (impl f).sem.step st st')
    (n : ℕ) (hq : IsQuorum ((impl f).node st n).fast.supSent)
    (hvn : ((impl f).node st' n).fast.vote = none) :
    ((impl f).node st' n).fast.supSent = ((impl f).node st n).fast.supSent := by
  rcases step_fast hstep n with e | ⟨-, e | ⟨msg, -, e⟩⟩
  · rw [e]
  · rw [e] at hvn ⊢
    exact Node.fastSend_supSent_stable n _ hq hvn
  · rw [e]
    exact (Node.handleMsg_bootstrap msg _).2.1

/-- Until a node votes, its first supported quorum remains unchanged. -/
theorem das_supSent_stable {st st' : (impl f).State} (hv : (impl f).sem.ValidState st)
    (hr : (impl f).sem.Reachable st st') (n : ℕ)
    (hq : IsQuorum ((impl f).node st n).fast.supSent)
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
    have hqmid : IsQuorum ((impl f).node mid n).fast.supSent := by rwa [he]
    exact (das_supSent_step_stable hstep n hqmid hvn).trans he

/-- The support set is empty until a quorum is supported, and remains a quorum afterwards. -/
theorem das_supSent_shape {st : (impl f).State} (hv : (impl f).sem.ValidState st)
    (n : ℕ) : ((impl f).node st n).fast.supSent = [] ∨
      IsQuorum ((impl f).node st n).fast.supSent := by
  induction hv with
  | init => exact .inl rfl
  | @step st st' _ hstep ih =>
    rcases step_fast hstep n with e | ⟨-, e | ⟨msg, -, e⟩⟩
    · rw [e]
      exact ih
    · rw [e]
      let s := (impl f).node st n
      let G := ((((s.fast.fix (s.troOutputs.lookup 0).isSome).choose n s.validVotes).sendInput
        s.proposal).1.castVote n
        s.validVotes (s.troOutputs.lookup 0).isSome).1
      have hg : G.supSent = s.fast.supSent := by
        dsimp only [G]
        rw [Fast.castVote_fields]
        exact (Node.fastSend_preCast_fields n s).1
      have hp : (s.fastSend n).1.fast.supSent = (G.sendSupport n s.validVotes).1.supSent :=
        (Node.fastSend_bootstrap_fields n s).2.2
      rcases (Fast.sendSupport_bootstrap G n s.validVotes).2 with he | hq
      · rw [hp, he, hg]
        exact ih
      · rw [hp]
        exact .inr hq
    · rw [e, (Node.handleMsg_bootstrap msg _).2.1]
      exact ih

end Das
