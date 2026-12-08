import ConsensusCandidate.Liveness.DasBootstrapFacts
import ConsensusCandidate.Liveness.DasVoteGate

/-! Sender uniqueness and monotonicity for the fast-path bootstrap. -/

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

/-- The first-input table length is bounded by the committee size. -/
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
      ((impl f).node st n).fast.flushMsgs ⊆ ((impl f).node st' n).fast.flushMsgs ∧
      (((impl f).node st n).fast.flushSent = true → ((impl f).node st' n).fast.flushSent = true) := by
  rcases step_fast hstep n with e | ⟨-, e | ⟨msg, -, e⟩⟩
  · rw [e]
    exact ⟨id, List.Subset.refl _, List.Subset.refl _, id⟩
  · rw [e]
    refine ⟨Node.fastSend_inSent_mono n _, ?_, ?_, Node.fastSend_flushSent_mono n _⟩
    · rw [(Node.fastSend_fast _ _).1]
    · rw [(Node.fastSend_bootstrap_fields _ _).2.1]
  · rw [e]
    have hb := Node.handleMsg_bootstrap msg ((impl f).node st n)
    exact ⟨fun h => hb.1.trans h, hb.2.2.1, hb.2.2.2, fun h => hb.2.1.trans h⟩

/-- Along a reachable execution, sent inputs, flush flags, and received bootstrap tables persist. -/
theorem das_bootstrap_mono {st st' : (impl f).State} (hv : (impl f).sem.ValidState st)
    (hr : (impl f).sem.Reachable st st') (n : ℕ) :
    (((impl f).node st n).fast.inSent = true → ((impl f).node st' n).fast.inSent = true) ∧
      ((impl f).node st n).fast.inMsgs ⊆ ((impl f).node st' n).fast.inMsgs ∧
      ((impl f).node st n).fast.flushMsgs ⊆ ((impl f).node st' n).fast.flushMsgs ∧
      (((impl f).node st n).fast.flushSent = true → ((impl f).node st' n).fast.flushSent = true) := by
  induction hr with
  | refl => exact ⟨id, List.Subset.refl _, List.Subset.refl _, id⟩
  | @tail mid st' hmid hstep ih =>
    have hs := das_bootstrap_step hstep n
    exact ⟨fun h => hs.1 (ih.1 h), List.Subset.trans ih.2.1 hs.2.1,
      List.Subset.trans ih.2.2.1 hs.2.2.1, fun h => hs.2.2.2 (ih.2.2.2 h)⟩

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

/-- Invariant: whenever `src ∈ F.grp.confirmMsgs` and `(src, b) ∈ F.grp.ballotMsgs`, both the
state and candidate from `src` have already been resolved. -/
def ConfirmResolved (F : Fast) : Prop :=
  ∀ src, src ∈ F.grp.confirmMsgs → (∃ b, (src, b) ∈ F.grp.ballotMsgs) →
    (∃ c, (src, c) ∈ F.grp.stateMsgs) ∧ (∃ w, (src, w) ∈ F.lock.candMsgs)

/-- Invariant: whenever `src ∈ L.markSelfMsgs` and `(src, v) ∈ L.candMsgs`, the mark from `src`
has already been resolved. -/
def MarkSelfResolved (L : Lock) : Prop :=
  ∀ src, src ∈ L.markSelfMsgs → (∃ v, (src, v) ∈ L.candMsgs) →
    ∃ w, (src, w) ∈ L.markMsgs

/-- Invariant: whenever `src ∈ F.voteEarlyMsgs` and `(src, v) ∈ F.earlyMsgs`, the vote from `src`
has already been resolved. -/
def VoteEarlyResolved (F : Fast) : Prop :=
  ∀ src, src ∈ F.voteEarlyMsgs → (∃ v, (src, v) ∈ F.earlyMsgs) →
    ∃ o, (src, o) ∈ F.voteMsgs

theorem das_confirmResolved {st : (impl f).State} (hv : (impl f).sem.ValidState st) (n : ℕ) :
    ConfirmResolved ((impl f).node st n).fast := by
  have hRC : ∀ (src : ℕ) (F : Fast),
      (∀ x, x ≠ src → x ∈ F.grp.confirmMsgs → (∃ b, (x, b) ∈ F.grp.ballotMsgs) →
        (∃ c, (x, c) ∈ F.grp.stateMsgs) ∧ (∃ w, (x, w) ∈ F.lock.candMsgs)) →
      ConfirmResolved (F.resolveConfirm src) := by
    intro src F ih x hx hbal
    have hfields : (F.resolveConfirm src).grp.confirmMsgs = F.grp.confirmMsgs ∧
        (F.resolveConfirm src).grp.ballotMsgs = F.grp.ballotMsgs ∧
        F.grp.stateMsgs ⊆ (F.resolveConfirm src).grp.stateMsgs ∧
        F.lock.candMsgs ⊆ (F.resolveConfirm src).lock.candMsgs := by
      unfold Fast.resolveConfirm
      split_ifs
      · split
        · exact ⟨((Group.recv_fields _ _).2.1 _).2.2.2.1, ((Group.recv_fields _ _).2.1 _).2.2.1,
            ((Group.recv_fields _ _).2.1 _).2.2.2.2.1, (Lock.recvCand_fields _ _ _).2.2.2.1⟩
        · exact ⟨rfl, rfl, List.Subset.refl _, List.Subset.refl _⟩
      · split
        · exact ⟨rfl, rfl, List.Subset.refl _, (Lock.recvCand_fields _ _ _).2.2.2.1⟩
        · exact ⟨rfl, rfl, List.Subset.refl _, List.Subset.refl _⟩
      · exact ⟨rfl, rfl, List.Subset.refl _, List.Subset.refl _⟩
    rw [hfields.1] at hx
    rw [hfields.2.1] at hbal
    by_cases hxs : x = src
    · subst hxs
      obtain ⟨b, hb⟩ := hbal
      unfold Fast.resolveConfirm
      rw [ite_eq_left ((inNats_iff _ _).2 hx)]
      cases hf : F.grp.ballotMsgs.find? (fun m => decide (m.1 = x)) with
      | none => exact absurd (List.find?_eq_none.1 hf (x, b) hb) (by simp)
      | some p =>
        refine ⟨?_, ?_⟩
        · unfold Group.recvState
          split_ifs with h
          · obtain ⟨⟨a, w⟩, h1, rfl⟩ := List.mem_map.1 ((inNats_iff _ _).1 h)
            exact ⟨w, h1⟩
          · exact ⟨some p.2, List.mem_append_right _ (List.mem_singleton_self _)⟩
        · unfold Lock.recvCand
          dsimp only
          rw [(Lock.resolveMark_fields x _).2.2.2.1]
          split_ifs with h
          · obtain ⟨⟨a, w⟩, h1, rfl⟩ := List.mem_map.1 ((inNats_iff _ _).1 h)
            exact ⟨w, h1⟩
          · exact ⟨p.2.2, List.mem_append_right _ (List.mem_singleton_self _)⟩
    · obtain ⟨⟨c, hc⟩, ⟨w, hw⟩⟩ := ih x hxs hx hbal
      exact ⟨⟨c, hfields.2.2.1 hc⟩, ⟨w, hfields.2.2.2 hw⟩⟩
  induction hv with
  | init => intro src h; simp [node_init, Node.init] at h
  | @step st st' hv0 hstep ih =>
    rcases step_fast hstep n with e | ⟨-, e | ⟨msg, -, e⟩⟩
    · rw [e]; exact ih
    · intro x hx hbal
      have hgrp := (Node.fastSend_fast n ((impl f).node st n)).2.2.2.2.1
      have hlock := (Node.fastSend_lock n ((impl f).node st n)).1
      rw [e, hgrp] at hx hbal ⊢
      rw [hlock, (Lock.send_fields _ _ _).1]
      exact ih x hx hbal
    · rw [e]
      obtain ⟨src, p⟩ := msg
      unfold Node.handleMsg
      split
      · exact ih
      · simp only [Fast.recv]
        split
        · split
          · unfold Fast.recvInput; split_ifs <;> exact ih
          · exact ih
        · unfold Fast.recvFlush; split_ifs <;> exact ih
        · unfold Fast.recvVote; split_ifs <;> exact ih
        · split
          · unfold Fast.recvVote; split_ifs <;> exact ih
          · exact ih
        · split
          · next b _ =>
            apply hRC src
            intro x hne hx hbal
            have hV : (((impl f).node st n).fast.recvVote src none).lock =
                ((impl f).node st n).fast.lock := by unfold Fast.recvVote; split_ifs <;> rfl
            obtain ⟨-, -, g3, g4, -, g6⟩ := (Group.recv_fields src ((impl f).node st n).fast.grp).1 b
            rw [g4] at hx
            obtain ⟨c, hc⟩ := hbal
            rcases g6 (x, c) hc with hc | hxc
            · obtain ⟨⟨s0, hs0⟩, ⟨w, hw⟩⟩ := ih x hx ⟨c, hc⟩
              exact ⟨⟨s0, g3 ▸ hs0⟩, ⟨w, hV.symm ▸ hw⟩⟩
            · exact absurd (congrArg Prod.fst hxc) hne
          · exact ih
        · intro x hx hbal
          obtain ⟨-, -, g3, g4, g5, -⟩ := (Group.recv_fields src ((impl f).node st n).fast.grp).2.1 none
          rw [g4] at hx; rw [g3] at hbal
          obtain ⟨⟨c, hc⟩, ⟨w, hw⟩⟩ := ih x hx hbal
          exact ⟨⟨c, g5 hc⟩, ⟨w, hw⟩⟩
        · split
          · next b _ =>
            intro x hx hbal
            obtain ⟨-, -, g3, g4, g5, -⟩ := (Group.recv_fields src ((impl f).node st n).fast.grp).2.1 (some b)
            rw [g4] at hx; rw [g3] at hbal
            obtain ⟨⟨c, hc⟩, ⟨w, hw⟩⟩ := ih x hx hbal
            exact ⟨⟨c, g5 hc⟩, ⟨w, hw⟩⟩
          · exact ih
        · apply hRC src
          intro x hne hx hbal
          obtain ⟨-, -, g3, g4, -, g6⟩ := (Group.recv_fields src ((impl f).node st n).fast.grp).2.2
          rw [g3] at hbal
          rcases g6 x hx with hx | rfl
          · obtain ⟨⟨s0, hs0⟩, ⟨w, hw⟩⟩ := ih x hx hbal
            exact ⟨⟨s0, g4 ▸ hs0⟩, ⟨w, hw⟩⟩
          · exact absurd rfl hne
        · split
          · next v _ =>
            intro x hx hbal
            have hf := Fast.recvEarly_fields src v ((impl f).node st n).fast
            rw [hf.2.2.2.2.1] at hx hbal ⊢
            rw [hf.2.2.2.2.2.1]
            exact ih x hx hbal
          · exact ih
        · intro x hx hbal
          have hf := Fast.recvVoteEarly_fields src ((impl f).node st n).fast
          rw [hf.2.2.2.2.2.1] at hx hbal ⊢
          rw [hf.2.2.2.2.2.2.1]
          exact ih x hx hbal
        · apply hRC src
          intro x _ hx hbal
          obtain ⟨-, -, g3, g4, g5, -, -⟩ := Group.recvCandBallot_fields src ((impl f).node st n).fast.grp
          rw [g5] at hx
          rw [g3] at hbal
          obtain ⟨⟨s0, hs0⟩, ⟨w, hw⟩⟩ := ih x hx hbal
          exact ⟨⟨s0, g4 ▸ hs0⟩, ⟨w, hw⟩⟩
        · intro x hx hbal
          obtain ⟨⟨c, hc⟩, ⟨w, hw⟩⟩ := ih x hx hbal
          exact ⟨⟨c, hc⟩, ⟨w, (Lock.recv_fields src p _).2.2.2.1 hw⟩⟩

theorem das_markSelfResolved {st : (impl f).State} (hv : (impl f).sem.ValidState st) (n : ℕ) :
    MarkSelfResolved ((impl f).node st n).fast.lock := by
  have hRM : ∀ (src : ℕ) (L : Lock),
      (∀ x, x ≠ src → x ∈ L.markSelfMsgs → (∃ v, (x, v) ∈ L.candMsgs) → ∃ w, (x, w) ∈ L.markMsgs) →
      MarkSelfResolved (L.resolveMark src) := by
    intro src L ih x hx hcand
    obtain ⟨-, -, -, h4, h5, h6, -⟩ := Lock.resolveMark_fields src L
    rw [h5] at hx
    rw [h4] at hcand
    by_cases hxs : x = src
    · subst hxs
      obtain ⟨v, hv⟩ := hcand
      unfold Lock.resolveMark
      rw [ite_eq_left ((inNats_iff _ _).2 hx)]
      cases hf : L.candMsgs.find? (fun m => decide (m.1 = x)) with
      | none => exact absurd (List.find?_eq_none.1 hf (x, v) hv) (by simp)
      | some p =>
        unfold Lock.recvMark
        split_ifs with h
        · obtain ⟨⟨a, w⟩, h1, rfl⟩ := List.mem_map.1 ((inNats_iff _ _).1 h)
          exact ⟨w, h1⟩
        · exact ⟨some p.2, List.mem_append_right _ (List.mem_singleton_self _)⟩
    · obtain ⟨w, hw⟩ := ih x hxs hx hcand
      exact ⟨w, h6 hw⟩
  have hCand : ∀ (src : ℕ) (v : ConsensusVal) (L : Lock),
      MarkSelfResolved L → MarkSelfResolved (L.recvCand src v) := by
    intro src v L ih
    unfold Lock.recvCand
    dsimp only
    split_ifs
    · exact hRM src L fun x _ hx hc => ih x hx hc
    · apply hRM src
      intro x hne hx ⟨w, hw⟩
      rcases List.mem_append.1 hw with hw | hw
      · exact ih x hx ⟨w, hw⟩
      · exact absurd (congrArg Prod.fst (List.mem_singleton.1 hw)) hne
  have hSelf : ∀ (src : ℕ) (L : Lock),
      MarkSelfResolved L → MarkSelfResolved (L.recvMarkSelf src) := by
    intro src L ih
    unfold Lock.recvMarkSelf
    dsimp only
    split_ifs
    · exact hRM src L fun x _ hx hc => ih x hx hc
    · apply hRM src
      intro x hne hx hc
      rcases List.mem_cons.1 hx with rfl | hx
      · exact absurd rfl hne
      · exact ih x hx hc
  have hMark : ∀ (src : ℕ) (o : Option ConsensusVal) (L : Lock),
      MarkSelfResolved L → MarkSelfResolved (L.recvMark src o) := by
    intro src o L ih x hx hc
    unfold Lock.recvMark at *
    split_ifs at *
    · exact ih x hx hc
    · obtain ⟨w, hw⟩ := ih x hx hc
      exact ⟨w, List.mem_append_left _ hw⟩
  induction hv with
  | init => intro src h; simp [node_init, Node.init] at h
  | @step st st' hv0 hstep ih =>
    rcases step_lock hstep n with e | ⟨-, ⟨-, e⟩ | ⟨msg, -, e⟩ | ⟨msg, -, b, -, -, e⟩⟩
    · rw [e]; exact ih
    · intro x hx hc
      have hms : ((((impl f).node st n).fast.lock.send
          (((impl f).node st n).fastSend n).1.candInput
          (((impl f).node st n).troOutputs.lookup 0).isSome).1).markSelfMsgs =
          ((impl f).node st n).fast.lock.markSelfMsgs := by
        unfold Lock.send; dsimp only; rw [Lock.close_fields, Lock.sendMark_fields, Lock.sendCand_fields]
      rw [e, hms] at hx
      rw [e, (Lock.send_fields _ _ _).1] at hc
      rw [e, (Lock.send_fields _ _ _).2.1]
      exact ih x hx hc
    · rw [e]
      unfold Lock.recv
      split
      · split
        · exact hCand _ _ _ ih
        · exact ih
      · exact hMark _ _ _ ih
      · split
        · exact hMark _ _ _ ih
        · exact ih
      · exact hSelf _ _ ih
      · exact ih
    · rw [e]
      exact hCand _ _ _ ih

theorem das_voteEarlyResolved {st : (impl f).State} (hv : (impl f).sem.ValidState st) (n : ℕ) :
    VoteEarlyResolved ((impl f).node st n).fast := by
  have hRVE : ∀ (src : ℕ) (F : Fast),
      (∀ x, x ≠ src → x ∈ F.voteEarlyMsgs → (∃ v, (x, v) ∈ F.earlyMsgs) →
        ∃ o, (x, o) ∈ F.voteMsgs) →
      VoteEarlyResolved (F.resolveVoteEarly src) := by
    intro src F ih x hx hearly
    have hf := Fast.resolveVoteEarly_fields src F
    rw [hf.2.2.2.2.2.1] at hx
    rw [hf.2.2.2.2.1] at hearly
    by_cases hxs : x = src
    · subst hxs
      obtain ⟨v, hv⟩ := hearly
      unfold Fast.resolveVoteEarly
      rw [ite_eq_left ((inNats_iff _ _).2 hx)]
      cases hfind : F.earlyMsgs.find? (fun m => decide (m.1 = x)) with
      | none => exact absurd (List.find?_eq_none.1 hfind (x, v) hv) (by simp)
      | some p =>
        unfold Fast.recvVote
        split_ifs with h
        · obtain ⟨⟨a, w⟩, h1, rfl⟩ := List.mem_map.1 ((inNats_iff _ _).1 h)
          exact ⟨w, h1⟩
        · exact ⟨some p.2, List.mem_append_right _ (List.mem_singleton_self _)⟩
    · obtain ⟨o, ho⟩ := ih x hxs hx hearly
      exact ⟨o, hf.2.2.2.2.2.2.2.2.1 ho⟩
  induction hv with
  | init => intro src h; simp [node_init, Node.init] at h
  | @step st st' hv0 hstep ih =>
    rcases step_fast hstep n with e | ⟨-, e | ⟨msg, -, e⟩⟩
    · rw [e]; exact ih
    · intro x hx hearly
      have hf := Node.fastSend_fast n ((impl f).node st n)
      rw [e, hf.2.2.2.2.2.2.2] at hx
      rw [e, hf.2.2.2.2.2.2.1] at hearly
      rw [e, hf.2.1]
      exact ih x hx hearly
    · rw [e]
      obtain ⟨src, p⟩ := msg
      unfold Node.handleMsg
      split
      · exact ih
      · simp only [Fast.recv]
        split
        · split
          · unfold Fast.recvInput; split_ifs <;> exact ih
          · exact ih
        · unfold Fast.recvFlush; split_ifs <;> exact ih
        · intro x hx hearly
          unfold Fast.recvVote at hx hearly ⊢
          split_ifs at hx hearly ⊢
          · exact ih x hx hearly
          · obtain ⟨o, ho⟩ := ih x hx hearly
            exact ⟨o, List.mem_append_left _ ho⟩
        · split
          · intro x hx hearly
            unfold Fast.recvVote at hx hearly ⊢
            split_ifs at hx hearly ⊢
            · exact ih x hx hearly
            · obtain ⟨o, ho⟩ := ih x hx hearly
              exact ⟨o, List.mem_append_left _ ho⟩
          · exact ih
        · split
          · next b _ =>
            intro x hx hearly
            have hr := Fast.resolveConfirm_fields src
              { ((impl f).node st n).fast.recvVote src none with
                grp := ((impl f).node st n).fast.grp.recvBallot src b }
            rw [hr.2.2.2.2.2.2.1] at hx
            rw [hr.2.2.2.2.2.1] at hearly
            rw [hr.2.1]
            change x ∈ (Fast.recvVote src none ((impl f).node st n).fast).voteEarlyMsgs at hx
            change (∃ v, (x, v) ∈ (Fast.recvVote src none ((impl f).node st n).fast).earlyMsgs) at hearly
            change ∃ o, (x, o) ∈ (Fast.recvVote src none ((impl f).node st n).fast).voteMsgs
            unfold Fast.recvVote at hx hearly ⊢
            split_ifs at hx hearly ⊢
            · exact ih x hx hearly
            · obtain ⟨o, ho⟩ := ih x hx hearly
              exact ⟨o, List.mem_append_left _ ho⟩
          · exact ih
        · exact ih
        · split <;> exact ih
        · intro x hx hearly
          have hr := Fast.resolveConfirm_fields src
            { ((impl f).node st n).fast with grp := ((impl f).node st n).fast.grp.recvConfirm src }
          rw [hr.2.2.2.2.2.2.1] at hx
          rw [hr.2.2.2.2.2.1] at hearly
          rw [hr.2.1]
          exact ih x hx hearly
        · split
          · next v _ =>
            unfold Fast.recvEarly; dsimp only
            split_ifs
            · apply hRVE src
              intro x _ hx hearly
              rw [(Fast.recvFlush_fields _ _).2.2.2.2.2.2.1] at hx
              rw [(Fast.recvFlush_fields _ _).2.2.2.2.2.1] at hearly
              rw [(Fast.recvFlush_fields _ _).2.1]
              exact ih x hx hearly
            · apply hRVE src
              intro x hne hx ⟨w, hw⟩
              rw [(Fast.recvFlush_fields _ _).2.2.2.2.2.2.1] at hx
              rw [(Fast.recvFlush_fields _ _).2.1]
              rcases List.mem_append.1 hw with hw | hw
              · rw [(Fast.recvFlush_fields _ _).2.2.2.2.2.1] at hw
                exact ih x hx ⟨w, hw⟩
              · exact absurd (congrArg Prod.fst (List.mem_singleton.1 hw)) hne
          · exact ih
        · unfold Fast.recvVoteEarly; dsimp only
          split_ifs
          · apply hRVE src
            intro x _ hx hearly
            exact ih x hx hearly
          · apply hRVE src
            intro x hne hx hearly
            rcases List.mem_cons.1 hx with rfl | hx
            · exact absurd rfl hne
            · exact ih x hx hearly
        · intro x hx hearly
          have hr := Fast.resolveConfirm_fields src
            { ((impl f).node st n).fast with grp := ((impl f).node st n).fast.grp.recvCandBallot src }
          rw [hr.2.2.2.2.2.2.1] at hx
          rw [hr.2.2.2.2.2.1] at hearly
          rw [hr.2.1]
          exact ih x hx hearly
        · exact ih

/-- Invariant: whenever `src ∈ F.grp.candBallotMsgs` and `(src, b) ∈ F.grp.ballotMsgs`, the candidate
from `src` has already been resolved. -/
def CandBallotResolved (F : Fast) : Prop :=
  ∀ src, src ∈ F.grp.candBallotMsgs → (∃ b, (src, b) ∈ F.grp.ballotMsgs) →
    ∃ w, (src, w) ∈ F.lock.candMsgs

theorem das_candBallotResolved {st : (impl f).State} (hv : (impl f).sem.ValidState st) (n : ℕ) :
    CandBallotResolved ((impl f).node st n).fast := by
  have hLC : ∀ (x : ℕ) v (L : Lock), ∃ w, (x, w) ∈ (L.recvCand x v).candMsgs := fun x v L => by
    unfold Lock.recvCand
    dsimp only
    rw [(Lock.resolveMark_fields x _).2.2.2.1]
    split_ifs with h
    · rw [inNats_iff] at h
      obtain ⟨⟨a, w⟩, h1, rfl⟩ := List.mem_map.1 h
      exact ⟨w, h1⟩
    · exact ⟨v, List.mem_append_right _ (List.mem_singleton_self _)⟩
  have hRC : ∀ (src : ℕ) (F : Fast),
      (∀ x, x ≠ src → x ∈ F.grp.candBallotMsgs → (∃ b, (x, b) ∈ F.grp.ballotMsgs) →
        ∃ w, (x, w) ∈ F.lock.candMsgs) →
      CandBallotResolved (F.resolveConfirm src) := by
    intro src F ih x hx hbal
    have hcm : F.lock.candMsgs ⊆ (F.resolveConfirm src).lock.candMsgs := by
      unfold Fast.resolveConfirm
      split_ifs
      · split
        · exact (Lock.recvCand_fields _ _ _).2.2.2.1
        · exact List.Subset.refl _
      · split
        · exact (Lock.recvCand_fields _ _ _).2.2.2.1
        · exact List.Subset.refl _
      · exact List.Subset.refl _
    rw [Fast.resolveConfirm_candBallotMsgs] at hx
    rw [(Fast.resolveConfirm_fields src F).2.2.2.2.2.2.2.2.1] at hbal
    by_cases hxs : x = src
    · subst hxs
      obtain ⟨b, hb⟩ := hbal
      unfold Fast.resolveConfirm
      split_ifs with h1 h2
      · cases hf : F.grp.ballotMsgs.find? (fun m => decide (m.1 = x)) with
        | none => exact absurd (List.find?_eq_none.1 hf (x, b) hb) (by simp)
        | some p => exact hLC x p.2.2 F.lock
      · cases hf : F.grp.ballotMsgs.find? (fun m => decide (m.1 = x)) with
        | none => exact absurd (List.find?_eq_none.1 hf (x, b) hb) (by simp)
        | some p => exact hLC x p.2.2 F.lock
      · exact absurd ((inNats_iff _ _).2 hx) h2
    · obtain ⟨w, hw⟩ := ih x hxs hx hbal
      exact ⟨w, hcm hw⟩
  induction hv with
  | init => intro src h; simp [node_init, Node.init] at h
  | @step st st' hv0 hstep ih =>
    rcases step_fast hstep n with e | ⟨-, e | ⟨msg, -, e⟩⟩
    · rw [e]; exact ih
    · intro x hx hbal
      have hgrp := (Node.fastSend_fast n ((impl f).node st n)).2.2.2.2.1
      have hlock := (Node.fastSend_lock n ((impl f).node st n)).1
      rw [e, hgrp] at hx hbal
      rw [e, hlock, (Lock.send_fields _ _ _).1]
      exact ih x hx hbal
    · rw [e]
      obtain ⟨src, p⟩ := msg
      have hBC : ∀ b (G : Group), (G.recvBallot src b).candBallotMsgs = G.candBallotMsgs :=
        fun b G => by unfold Group.recvBallot; split_ifs <;> rfl
      have hSC : ∀ o (G : Group), (G.recvState src o).candBallotMsgs = G.candBallotMsgs :=
        fun o G => by unfold Group.recvState; split_ifs <;> rfl
      have hCC : ∀ (G : Group), (G.recvConfirm src).candBallotMsgs = G.candBallotMsgs :=
        fun G => by unfold Group.recvConfirm; split_ifs <;> rfl
      unfold Node.handleMsg
      split
      · exact ih
      · simp only [Fast.recv]
        split
        · split
          · unfold Fast.recvInput; split_ifs <;> exact ih
          · exact ih
        · unfold Fast.recvFlush; split_ifs <;> exact ih
        · unfold Fast.recvVote; split_ifs <;> exact ih
        · split
          · unfold Fast.recvVote; split_ifs <;> exact ih
          · exact ih
        · split
          · next b _ =>
            apply hRC src
            intro x hne hx hbal
            have hV : (((impl f).node st n).fast.recvVote src none).lock =
                ((impl f).node st n).fast.lock := by unfold Fast.recvVote; split_ifs <;> rfl
            obtain ⟨-, -, -, -, -, g6⟩ := (Group.recv_fields src ((impl f).node st n).fast.grp).1 b
            rw [hBC] at hx
            obtain ⟨c, hc⟩ := hbal
            rcases g6 (x, c) hc with hc | hxc
            · obtain ⟨w, hw⟩ := ih x hx ⟨c, hc⟩
              exact ⟨w, hV.symm ▸ hw⟩
            · exact absurd (congrArg Prod.fst hxc) hne
          · exact ih
        · intro x hx hbal
          obtain ⟨-, -, g3, -, -, -⟩ := (Group.recv_fields src ((impl f).node st n).fast.grp).2.1 none
          rw [hSC] at hx; rw [g3] at hbal
          exact ih x hx hbal
        · split
          · next b _ =>
            intro x hx hbal
            obtain ⟨-, -, g3, -, -, -⟩ := (Group.recv_fields src ((impl f).node st n).fast.grp).2.1 (some b)
            rw [hSC] at hx; rw [g3] at hbal
            exact ih x hx hbal
          · exact ih
        · apply hRC src
          intro x _ hx hbal
          obtain ⟨-, -, g3, -, -, -⟩ := (Group.recv_fields src ((impl f).node st n).fast.grp).2.2
          rw [hCC] at hx
          rw [g3] at hbal
          exact ih x hx hbal
        · split
          · next v _ =>
            intro x hx hbal
            have hf := Fast.recvEarly_fields src v ((impl f).node st n).fast
            rw [hf.2.2.2.2.1] at hx hbal
            rw [hf.2.2.2.2.2.1]
            exact ih x hx hbal
          · exact ih
        · intro x hx hbal
          have hf := Fast.recvVoteEarly_fields src ((impl f).node st n).fast
          rw [hf.2.2.2.2.2.1] at hx hbal
          rw [hf.2.2.2.2.2.2.1]
          exact ih x hx hbal
        · apply hRC src
          intro x hne hx hbal
          obtain ⟨-, -, g3, -, -, -, g7⟩ := Group.recvCandBallot_fields src ((impl f).node st n).fast.grp
          rw [g3] at hbal
          rcases g7 x hx with hx | rfl
          · exact ih x hx hbal
          · exact absurd rfl hne
        · intro x hx hbal
          obtain ⟨w, hw⟩ := ih x hx hbal
          exact ⟨w, (Lock.recv_fields src p _).2.2.2.1 hw⟩

end Das
