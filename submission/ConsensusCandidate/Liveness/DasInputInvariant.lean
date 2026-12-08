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

/-- Invariant: whenever `src ∈ F.lock.candBallotMsgs` and `(src, b) ∈ F.grp.ballotMsgs`, the
candidate from `src` has already been resolved. -/
def CandBallotResolved (F : Fast) : Prop :=
  ∀ src, src ∈ F.lock.candBallotMsgs → (∃ b, (src, b) ∈ F.grp.ballotMsgs) →
    ∃ w, (src, w) ∈ F.lock.candMsgs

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

/-- Invariant: whenever `src ∈ F.lock.candEarlyMsgs` and `(src, v) ∈ F.earlyMsgs`, the candidate
from `src` has already been resolved. -/
def CandEarlyResolved (F : Fast) : Prop :=
  ∀ src, src ∈ F.lock.candEarlyMsgs → (∃ v, (src, v) ∈ F.earlyMsgs) →
    ∃ w, (src, w) ∈ F.lock.candMsgs

/-- Invariant: whenever `(src, S) ∈ F.grp.castEarlyMsgs` and `(src, v) ∈ F.earlyMsgs`, the ballot
from `src` has already been resolved. -/
def CastEarlyResolved (F : Fast) : Prop :=
  ∀ src S, (src, S) ∈ F.grp.castEarlyMsgs → (∃ v, (src, v) ∈ F.earlyMsgs) →
    ∃ b, (src, b) ∈ F.grp.ballotMsgs

/-- Invariant: whenever `(src, S) ∈ F.grp.castSelfMsgs` and `(src, v) ∈ F.inMsgs`, the ballot
from `src` has already been resolved. -/
def CastSelfResolved (F : Fast) : Prop :=
  ∀ src S, (src, S) ∈ F.grp.castSelfMsgs → (∃ v, (src, v) ∈ F.inMsgs) →
    ∃ b, (src, b) ∈ F.grp.ballotMsgs

/-- Invariant: whenever `src ∈ F.earlySelfMsgs` and `(src, v) ∈ F.inMsgs`, the early vote from `src`
has already been resolved. -/
def EarlySelfResolved (F : Fast) : Prop :=
  ∀ src, src ∈ F.earlySelfMsgs → (∃ v, (src, v) ∈ F.inMsgs) →
    ∃ w, (src, w) ∈ F.earlyMsgs

/-- Invariant: whenever `src ∈ F.lock.candSelfMsgs` and `(src, v) ∈ F.inMsgs`, the candidate from
`src` has already been resolved. -/
def CandSelfResolved (F : Fast) : Prop :=
  ∀ src, src ∈ F.lock.candSelfMsgs → (∃ v, (src, v) ∈ F.inMsgs) →
    ∃ w, (src, w) ∈ F.lock.candMsgs

theorem das_confirm_candBallot_resolved {st : (impl f).State} (hv : (impl f).sem.ValidState st) (n : ℕ) :
    ConfirmResolved ((impl f).node st n).fast ∧ CandBallotResolved ((impl f).node st n).fast := by
  have hRC_state : ∀ (src : ℕ) (o : Option Ballot) (G : Group),
      ∃ c, (src, c) ∈ (G.recvState src o).stateMsgs := fun src o G => by
    unfold Group.recvState
    split_ifs with h
    · obtain ⟨⟨a, w⟩, h1, rfl⟩ := List.mem_map.1 ((inNats_iff _ _).1 h)
      exact ⟨w, h1⟩
    · exact ⟨o, List.mem_append_right _ (List.mem_singleton_self _)⟩
  have hRC_cand : ∀ (src : ℕ) (v : ConsensusVal) (L : Lock),
      ∃ w, (src, w) ∈ (L.recvCand src v).candMsgs := fun src v L => by
    unfold Lock.recvCand; dsimp only
    rw [(Lock.resolveMark_fields src _).2.2.2.1]
    split_ifs with h
    · obtain ⟨⟨a, w⟩, h1, rfl⟩ := List.mem_map.1 ((inNats_iff _ _).1 h)
      exact ⟨w, h1⟩
    · exact ⟨v, List.mem_append_right _ (List.mem_singleton_self _)⟩
  have hRC : ∀ (src : ℕ) (F : Fast),
      (∀ x, x ≠ src → x ∈ F.grp.confirmMsgs → (∃ b, (x, b) ∈ F.grp.ballotMsgs) →
        (∃ c, (x, c) ∈ F.grp.stateMsgs) ∧ (∃ w, (x, w) ∈ F.lock.candMsgs)) →
      (∀ x, x ≠ src → x ∈ F.lock.candBallotMsgs → (∃ b, (x, b) ∈ F.grp.ballotMsgs) →
        ∃ w, (x, w) ∈ F.lock.candMsgs) →
      ConfirmResolved (F.resolveConfirm src) ∧ CandBallotResolved (F.resolveConfirm src) := by
    intro src F ihC ihB
    have hrg := Fast.resolveConfirm_grp src F
    have hrl := Fast.resolveConfirm_lock src F
    refine ⟨fun x hx hbal => ?_, fun x hx hbal => ?_⟩
    · rw [hrg.2.2.2.1] at hx
      rw [hrg.2.2.1] at hbal
      by_cases hxs : x = src
      · subst hxs
        obtain ⟨b, hb⟩ := hbal
        unfold Fast.resolveConfirm
        cases hf : F.grp.ballotMsgs.find? (fun m => decide (m.1 = x)) with
        | none => exact absurd (List.find?_eq_none.1 hf (x, b) hb) (by simp)
        | some p =>
          dsimp only
          have hsc : inNats x F.grp.confirmMsgs = true := (inNats_iff _ _).2 hx
          simp only [hsc, ↓reduceIte, Bool.true_or]
          exact ⟨hRC_state x (some p.2) F.grp, hRC_cand x p.2.2 F.lock⟩
      · obtain ⟨⟨c, hc⟩, ⟨w, hw⟩⟩ := ihC x hxs hx hbal
        exact ⟨⟨c, hrg.2.2.2.2.2.2.1 hc⟩, ⟨w, hrl.2.2.2.2.2.2.2.1 hw⟩⟩
    · rw [hrl.2.2.2.2.2.1] at hx
      rw [hrg.2.2.1] at hbal
      by_cases hxs : x = src
      · subst hxs
        obtain ⟨b, hb⟩ := hbal
        unfold Fast.resolveConfirm
        cases hf : F.grp.ballotMsgs.find? (fun m => decide (m.1 = x)) with
        | none => exact absurd (List.find?_eq_none.1 hf (x, b) hb) (by simp)
        | some p =>
          dsimp only
          have hcb : inNats x F.lock.candBallotMsgs = true := (inNats_iff _ _).2 hx
          simp only [hcb, Bool.or_true, ↓reduceIte]
          exact hRC_cand x p.2.2 F.lock
      · obtain ⟨w, hw⟩ := ihB x hxs hx hbal
        exact ⟨w, hrl.2.2.2.2.2.2.2.1 hw⟩
  have hBallot : ∀ (src : ℕ) (b : Ballot) (F : Fast),
      ConfirmResolved F ∧ CandBallotResolved F →
      ConfirmResolved ({ F with grp := F.grp.recvBallot src b }.resolveConfirm src) ∧
      CandBallotResolved ({ F with grp := F.grp.recvBallot src b }.resolveConfirm src) := by
    intro src b F ⟨ihC, ihB⟩
    obtain ⟨-, -, g3, g4, -, g6⟩ := (Group.recv_fields src F.grp).1 b
    apply hRC src
    · intro x hne hx ⟨c, hc⟩
      rw [g4] at hx
      rcases g6 (x, c) hc with hc | hxc
      · obtain ⟨⟨s0, hs0⟩, ⟨w, hw⟩⟩ := ihC x hx ⟨c, hc⟩
        exact ⟨⟨s0, g3 ▸ hs0⟩, ⟨w, hw⟩⟩
      · exact absurd (congrArg Prod.fst hxc) hne
    · intro x hne hx ⟨c, hc⟩
      rcases g6 (x, c) hc with hc | hxc
      · exact ihB x hx ⟨c, hc⟩
      · exact absurd (congrArg Prod.fst hxc) hne
  have hRVE : ∀ (src : ℕ) (F : Fast),
      ConfirmResolved F ∧ CandBallotResolved F →
      ConfirmResolved (F.resolveVoteEarly src) ∧ CandBallotResolved (F.resolveVoteEarly src) := by
    intro src F ⟨ihC, ihB⟩
    unfold Fast.resolveVoteEarly
    cases F.earlyMsgs.find? (fun m => decide (m.1 = src)) with
    | none => exact ⟨ihC, ihB⟩
    | some p =>
      dsimp only
      set F1 : Fast := if inNats src F.voteEarlyMsgs then F.recvVote src (some p.2) else F
      have hF1 : F1.grp = F.grp ∧ F1.lock = F.lock := by
        dsimp only [F1]; split_ifs
        · unfold Fast.recvVote; split_ifs <;> exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
      set L1 : Lock := if inNats src F1.lock.candEarlyMsgs then F1.lock.recvCand src p.2 else F1.lock
      set F2 : Fast := { F1 with lock := L1 }
      have hF2 : ConfirmResolved F2 ∧ CandBallotResolved F2 := by
        have hL : L1.candBallotMsgs = F.lock.candBallotMsgs ∧ F.lock.candMsgs ⊆ L1.candMsgs := by
          dsimp only [L1]; rw [hF1.2]; split_ifs
          · exact ⟨(Lock.recvCand_compact _ _ _).2.1, (Lock.recvCand_fields _ _ _).2.2.2.1⟩
          · exact ⟨rfl, List.Subset.refl _⟩
        refine ⟨fun x hx hbal => ?_, fun x hx hbal => ?_⟩
        · change x ∈ F1.grp.confirmMsgs at hx
          change ∃ b, (x, b) ∈ F1.grp.ballotMsgs at hbal
          rw [hF1.1] at hx hbal
          obtain ⟨⟨c, hc⟩, ⟨w, hw⟩⟩ := ihC x hx hbal
          exact ⟨⟨c, hF1.1.symm ▸ hc⟩, ⟨w, hL.2 hw⟩⟩
        · change x ∈ L1.candBallotMsgs at hx
          change ∃ b, (x, b) ∈ F1.grp.ballotMsgs at hbal
          rw [hL.1] at hx; rw [hF1.1] at hbal
          obtain ⟨w, hw⟩ := ihB x hx hbal
          exact ⟨w, hL.2 hw⟩
      split
      · exact hBallot src _ F2 hF2
      · exact hF2
  have hRE : ∀ (src : ℕ) (v : ConsensusVal) (F : Fast),
      ConfirmResolved F ∧ CandBallotResolved F →
      ConfirmResolved (F.recvEarly src v) ∧ CandBallotResolved (F.recvEarly src v) := by
    intro src v F ih
    unfold Fast.recvEarly; dsimp only
    split_ifs <;> exact hRVE src _ (by unfold Fast.recvFlush; split_ifs <;> exact ih)
  have hRI : ∀ (src : ℕ) (F : Fast),
      ConfirmResolved F ∧ CandBallotResolved F →
      ConfirmResolved (F.resolveInput src) ∧ CandBallotResolved (F.resolveInput src) := by
    intro src F ih
    unfold Fast.resolveInput
    cases F.inMsgs.find? (fun m => decide (m.1 = src)) with
    | none => exact ih
    | some p =>
      dsimp only
      set F1 : Fast := if inNats src F.earlySelfMsgs then F.recvEarly src p.2 else F
      have hF1 : ConfirmResolved F1 ∧ CandBallotResolved F1 := by
        dsimp only [F1]; split_ifs
        · exact hRE src p.2 F ih
        · exact ih
      set L1 : Lock := if inNats src F1.lock.candSelfMsgs then F1.lock.recvCand src p.2 else F1.lock
      set F2 : Fast := { F1 with lock := L1 }
      have hF2 : ConfirmResolved F2 ∧ CandBallotResolved F2 := by
        have hL : L1.candBallotMsgs = F1.lock.candBallotMsgs ∧ F1.lock.candMsgs ⊆ L1.candMsgs := by
          dsimp only [L1]; split_ifs
          · exact ⟨(Lock.recvCand_compact _ _ _).2.1, (Lock.recvCand_fields _ _ _).2.2.2.1⟩
          · exact ⟨rfl, List.Subset.refl _⟩
        refine ⟨fun x hx hbal => ?_, fun x hx hbal => ?_⟩
        · obtain ⟨⟨c, hc⟩, ⟨w, hw⟩⟩ := hF1.1 x hx hbal
          exact ⟨⟨c, hc⟩, ⟨w, hL.2 hw⟩⟩
        · change x ∈ L1.candBallotMsgs at hx
          rw [hL.1] at hx
          obtain ⟨w, hw⟩ := hF1.2 x hx hbal
          exact ⟨w, hL.2 hw⟩
      split
      · exact hBallot src _ F2 hF2
      · exact hF2
  induction hv with
  | init =>
    exact ⟨fun src h => by simp [node_init, Node.init] at h,
      fun src h => by simp [node_init, Node.init] at h⟩
  | @step st st' hv0 hstep ih =>
    rcases step_fast hstep n with e | ⟨-, e | ⟨msg, -, e⟩⟩
    · rw [e]; exact ih
    · have hgrp := (Node.fastSend_fast n ((impl f).node st n)).2.2.2.2.1
      have hlock := (Node.fastSend_lock n ((impl f).node st n)).1
      have hcb : (((impl f).node st n).fast.lock.send
          (((impl f).node st n).fastSend n).1.candInput
          (((impl f).node st n).troOutputs.lookup 0).isSome).1.candBallotMsgs =
          ((impl f).node st n).fast.lock.candBallotMsgs := by
        unfold Lock.send; dsimp only; rw [Lock.close_fields, Lock.sendMark_fields, Lock.sendCand_fields]
      refine ⟨fun x hx hbal => ?_, fun x hx hbal => ?_⟩
      · rw [e, hgrp] at hx hbal ⊢
        rw [hlock, (Lock.send_fields _ _ _).1]
        exact ih.1 x hx hbal
      · rw [e, hlock, hcb] at hx
        rw [e, hgrp] at hbal
        rw [e, hlock, (Lock.send_fields _ _ _).1]
        exact ih.2 x hx hbal
    · rw [e]
      obtain ⟨src, p⟩ := msg
      have hV_pres : ∀ (o : Option ConsensusVal) (F : Fast),
          ConfirmResolved F ∧ CandBallotResolved F →
          ConfirmResolved (F.recvVote src o) ∧ CandBallotResolved (F.recvVote src o) := fun o F hF => by
        unfold Fast.recvVote; split_ifs <;> exact hF
      unfold Node.handleMsg
      split
      · exact ih
      · simp only [Fast.recv]
        split
        · split
          · exact hRI src _ (by unfold Fast.recvInput; split_ifs <;> exact ih)
          · exact ih
        · unfold Fast.recvFlush; split_ifs <;> exact ih
        · exact hV_pres none _ ih
        · split
          · exact hV_pres (some _) _ ih
          · exact ih
        · split
          · next b _ =>
            have hVg : (((impl f).node st n).fast.recvVote src none).grp =
                ((impl f).node st n).fast.grp := by
              unfold Fast.recvVote; split_ifs <;> rfl
            rw [← hVg]
            exact hBallot src b _ (hV_pres none _ ih)
          · exact ih
        · obtain ⟨-, -, g3, g4, g5, -⟩ := (Group.recv_fields src ((impl f).node st n).fast.grp).2.1 none
          refine ⟨fun x hx hbal => ?_, fun x hx hbal => ?_⟩
          · rw [g4] at hx; rw [g3] at hbal
            obtain ⟨⟨c, hc⟩, ⟨w, hw⟩⟩ := ih.1 x hx hbal
            exact ⟨⟨c, g5 hc⟩, ⟨w, hw⟩⟩
          · rw [g3] at hbal; exact ih.2 x hx hbal
        · split
          · next b _ =>
            obtain ⟨-, -, g3, g4, g5, -⟩ := (Group.recv_fields src ((impl f).node st n).fast.grp).2.1 (some b)
            refine ⟨fun x hx hbal => ?_, fun x hx hbal => ?_⟩
            · rw [g4] at hx; rw [g3] at hbal
              obtain ⟨⟨c, hc⟩, ⟨w, hw⟩⟩ := ih.1 x hx hbal
              exact ⟨⟨c, g5 hc⟩, ⟨w, hw⟩⟩
            · rw [g3] at hbal; exact ih.2 x hx hbal
          · exact ih
        · obtain ⟨-, -, g3, g4, -, g6⟩ := (Group.recv_fields src ((impl f).node st n).fast.grp).2.2
          apply hRC src
          · intro x hne hx hbal
            rw [g3] at hbal
            rcases g6 x hx with hx | rfl
            · obtain ⟨⟨s0, hs0⟩, ⟨w, hw⟩⟩ := ih.1 x hx hbal
              exact ⟨⟨s0, g4 ▸ hs0⟩, ⟨w, hw⟩⟩
            · exact absurd rfl hne
          · intro x _ hx hbal
            rw [g3] at hbal
            exact ih.2 x hx hbal
        · split
          · exact hRE src _ _ ih
          · exact ih
        · unfold Fast.recvVoteEarly; dsimp only
          split_ifs <;> exact hRVE src _ ih
        · apply hRVE src
          obtain ⟨-, -, -, c4, -, -, c7, -, -, -⟩ := Lock.recvCandEarly_fields src ((impl f).node st n).fast.lock
          exact ⟨fun x hx hbal => by
              obtain ⟨⟨c, hc⟩, ⟨w, hw⟩⟩ := ih.1 x hx hbal
              exact ⟨⟨c, hc⟩, ⟨w, c4.symm ▸ hw⟩⟩,
            fun x hx hbal => by
              change x ∈ (((impl f).node st n).fast.lock.recvCandEarly src).candBallotMsgs at hx
              rw [c7] at hx
              obtain ⟨w, hw⟩ := ih.2 x hx hbal
              exact ⟨w, c4.symm ▸ hw⟩⟩
        · obtain ⟨-, -, -, c4, -, -, -, -, -, c10⟩ := Lock.recvCandBallot_fields src ((impl f).node st n).fast.lock
          apply hRC src
          · intro x _ hx hbal
            obtain ⟨⟨s0, hs0⟩, ⟨w, hw⟩⟩ := ih.1 x hx hbal
            exact ⟨⟨s0, hs0⟩, ⟨w, c4.symm ▸ hw⟩⟩
          · intro x hne hx hbal
            rcases c10 x hx with hx | rfl
            · obtain ⟨w, hw⟩ := ih.2 x hx hbal
              exact ⟨w, c4.symm ▸ hw⟩
            · exact absurd rfl hne
        · apply hRI src
          have hfl : ConfirmResolved (((impl f).node st n).fast.recvFlush src) ∧
              CandBallotResolved (((impl f).node st n).fast.recvFlush src) := by
            unfold Fast.recvFlush; split_ifs <;> exact ih
          unfold Fast.recvEarlySelf; split_ifs <;> exact hfl
        · apply hRI src
          obtain ⟨-, -, -, c4, -, -, -, c8, -, -⟩ := Lock.recvCandSelf_fields src ((impl f).node st n).fast.lock
          exact ⟨fun x hx hbal => by
              obtain ⟨⟨c, hc⟩, ⟨w, hw⟩⟩ := ih.1 x hx hbal
              exact ⟨⟨c, hc⟩, ⟨w, c4.symm ▸ hw⟩⟩,
            fun x hx hbal => by
              change x ∈ (((impl f).node st n).fast.lock.recvCandSelf src).candBallotMsgs at hx
              rw [c8] at hx
              obtain ⟨w, hw⟩ := ih.2 x hx hbal
              exact ⟨w, c4.symm ▸ hw⟩⟩
        · apply hRVE src
          obtain ⟨-, -, -, c4, -, -, c7, -, -, -⟩ := Lock.recvCandEarly_fields src ((impl f).node st n).fast.lock
          have hdg : (((impl f).node st n).fast.recvDecEarly src).grp = ((impl f).node st n).fast.grp := by
            unfold Fast.recvDecEarly; split_ifs <;> rfl
          exact ⟨fun x hx hbal => by
              change x ∈ (((impl f).node st n).fast.recvDecEarly src).grp.confirmMsgs at hx
              change ∃ b, (x, b) ∈ (((impl f).node st n).fast.recvDecEarly src).grp.ballotMsgs at hbal
              rw [hdg] at hx hbal
              obtain ⟨⟨c, hc⟩, ⟨w, hw⟩⟩ := ih.1 x hx hbal
              exact ⟨⟨c, hdg.symm ▸ hc⟩, ⟨w, c4.symm ▸ hw⟩⟩,
            fun x hx hbal => by
              change x ∈ (((impl f).node st n).fast.lock.recvCandEarly src).candBallotMsgs at hx
              change ∃ b, (x, b) ∈ (((impl f).node st n).fast.recvDecEarly src).grp.ballotMsgs at hbal
              rw [c7] at hx; rw [hdg] at hbal
              obtain ⟨w, hw⟩ := ih.2 x hx hbal
              exact ⟨w, c4.symm ▸ hw⟩⟩
        · split_ifs
          · apply hRVE src
            obtain ⟨-, -, g3, g4, g5, -, -, -⟩ := Group.recvCastEarly_fields src _ ((impl f).node st n).fast.grp
            have hVl : (((impl f).node st n).fast.recvVote src none).lock = ((impl f).node st n).fast.lock := by
              unfold Fast.recvVote; split_ifs <;> rfl
            exact ⟨fun x hx hbal => by
                rw [g5] at hx; rw [g3] at hbal
                obtain ⟨⟨c, hc⟩, ⟨w, hw⟩⟩ := ih.1 x hx hbal
                exact ⟨⟨c, g4.symm ▸ hc⟩, ⟨w, hVl.symm ▸ hw⟩⟩,
              fun x hx hbal => by
                change x ∈ (((impl f).node st n).fast.recvVote src none).lock.candBallotMsgs at hx
                rw [hVl] at hx; rw [g3] at hbal
                obtain ⟨w, hw⟩ := ih.2 x hx hbal
                exact ⟨w, hVl.symm ▸ hw⟩⟩
          · exact ih
        · split_ifs
          · apply hRI src
            obtain ⟨-, -, g3, g4, g5, -, -, -⟩ := Group.recvCastSelf_fields src _ ((impl f).node st n).fast.grp
            have hVl : (((impl f).node st n).fast.recvVote src none).lock = ((impl f).node st n).fast.lock := by
              unfold Fast.recvVote; split_ifs <;> rfl
            exact ⟨fun x hx hbal => by
                rw [g5] at hx; rw [g3] at hbal
                obtain ⟨⟨c, hc⟩, ⟨w, hw⟩⟩ := ih.1 x hx hbal
                exact ⟨⟨c, g4.symm ▸ hc⟩, ⟨w, hVl.symm ▸ hw⟩⟩,
              fun x hx hbal => by
                change x ∈ (((impl f).node st n).fast.recvVote src none).lock.candBallotMsgs at hx
                rw [hVl] at hx; rw [g3] at hbal
                obtain ⟨w, hw⟩ := ih.2 x hx hbal
                exact ⟨w, hVl.symm ▸ hw⟩⟩
          · exact ih
          · apply hRVE src
            obtain ⟨-, -, g3, g4, g5, -, -, -⟩ := Group.recvCastEarly_fields src _ ((impl f).node st n).fast.grp
            have hVl : (((impl f).node st n).fast.recvVote src none).lock = ((impl f).node st n).fast.lock := by
              unfold Fast.recvVote; split_ifs <;> rfl
            exact ⟨fun x hx hbal => by
                rw [g5] at hx; rw [g3] at hbal
                obtain ⟨⟨c, hc⟩, ⟨w, hw⟩⟩ := ih.1 x hx hbal
                exact ⟨⟨c, g4.symm ▸ hc⟩, ⟨w, hVl.symm ▸ hw⟩⟩,
              fun x hx hbal => by
                change x ∈ (((impl f).node st n).fast.recvVote src none).lock.candBallotMsgs at hx
                rw [hVl] at hx; rw [g3] at hbal
                obtain ⟨w, hw⟩ := ih.2 x hx hbal
                exact ⟨w, hVl.symm ▸ hw⟩⟩
          · exact ih
          · exact ⟨fun x hx hbal => by
                obtain ⟨⟨c, hc⟩, ⟨w, hw⟩⟩ := ih.1 x hx hbal
                exact ⟨⟨c, hc⟩, ⟨w, (Lock.recv_fields _ _ _).2.2.2.1 hw⟩⟩,
              fun x hx hbal => by
                rw [(Lock.recv_compact _ _ _).2.1] at hx
                obtain ⟨w, hw⟩ := ih.2 x hx hbal
                exact ⟨w, (Lock.recv_fields _ _ _).2.2.2.1 hw⟩⟩
        · split_ifs
          · split
            · next v _ =>
              have hVg : (((impl f).node st n).fast.recvVote src none).grp =
                  ((impl f).node st n).fast.grp := by
                unfold Fast.recvVote; split_ifs <;> rfl
              rw [← hVg]
              exact hBallot src _ _ (hV_pres none _ ih)
            · exact ih
          · exact ih
          · exact ⟨fun x hx hbal => by
                obtain ⟨⟨c, hc⟩, ⟨w, hw⟩⟩ := ih.1 x hx hbal
                exact ⟨⟨c, hc⟩, ⟨w, (Lock.recv_fields _ _ _).2.2.2.1 hw⟩⟩,
              fun x hx hbal => by
                rw [(Lock.recv_compact _ _ _).2.1] at hx
                obtain ⟨w, hw⟩ := ih.2 x hx hbal
                exact ⟨w, (Lock.recv_fields _ _ _).2.2.2.1 hw⟩⟩

theorem das_confirmResolved {st : (impl f).State} (hv : (impl f).sem.ValidState st) (n : ℕ) :
    ConfirmResolved ((impl f).node st n).fast :=
  (das_confirm_candBallot_resolved hv n).1

theorem das_candBallotResolved {st : (impl f).State} (hv : (impl f).sem.ValidState st) (n : ℕ) :
    CandBallotResolved ((impl f).node st n).fast :=
  (das_confirm_candBallot_resolved hv n).2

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
  have hRC : ∀ (src : ℕ) (F : Fast),
      MarkSelfResolved F.lock → MarkSelfResolved (F.resolveConfirm src).lock := by
    intro src F ih
    unfold Fast.resolveConfirm
    cases F.grp.ballotMsgs.find? (fun m => decide (m.1 = src)) with
    | none => exact ih
    | some p =>
      dsimp only
      split_ifs
      · exact hCand src p.2.2 F.lock ih
      · exact ih
  have hRVE : ∀ (src : ℕ) (F : Fast),
      MarkSelfResolved F.lock → MarkSelfResolved (F.resolveVoteEarly src).lock := by
    intro src F ih
    unfold Fast.resolveVoteEarly
    cases F.earlyMsgs.find? (fun m => decide (m.1 = src)) with
    | none => exact ih
    | some p =>
      dsimp only
      set F1 : Fast := if inNats src F.voteEarlyMsgs then F.recvVote src (some p.2) else F
      have hF1l : F1.lock = F.lock := by
        dsimp only [F1]; split_ifs
        · unfold Fast.recvVote; split_ifs <;> rfl
        · rfl
      set L1 : Lock := if inNats src F1.lock.candEarlyMsgs then F1.lock.recvCand src p.2 else F1.lock
      have hL1 : MarkSelfResolved L1 := by
        dsimp only [L1]; rw [hF1l]; split_ifs
        · exact hCand src p.2 F.lock ih
        · exact ih
      split
      · exact hRC src _ hL1
      · exact hL1
  have hRE : ∀ (src : ℕ) (v : ConsensusVal) (F : Fast),
      MarkSelfResolved F.lock → MarkSelfResolved (F.recvEarly src v).lock := by
    intro src v F ih
    unfold Fast.recvEarly; dsimp only
    split_ifs <;> exact hRVE src _ (by
      change MarkSelfResolved (Fast.recvFlush src F).lock
      rw [(Fast.recvFlush_fields _ _).2.2.2.2.2.2.2.2.1]; exact ih)
  have hRI : ∀ (src : ℕ) (F : Fast),
      MarkSelfResolved F.lock → MarkSelfResolved (F.resolveInput src).lock := by
    intro src F ih
    unfold Fast.resolveInput
    cases F.inMsgs.find? (fun m => decide (m.1 = src)) with
    | none => exact ih
    | some p =>
      dsimp only
      set F1 : Fast := if inNats src F.earlySelfMsgs then F.recvEarly src p.2 else F
      have hF1 : MarkSelfResolved F1.lock := by
        dsimp only [F1]; split_ifs
        · exact hRE src p.2 F ih
        · exact ih
      set L1 : Lock := if inNats src F1.lock.candSelfMsgs then F1.lock.recvCand src p.2 else F1.lock
      have hL1 : MarkSelfResolved L1 := by
        dsimp only [L1]; split_ifs
        · exact hCand src p.2 F1.lock hF1
        · exact hF1
      split
      · exact hRC src _ hL1
      · exact hL1
  induction hv with
  | init => intro src h; simp [node_init, Node.init] at h
  | @step st st' hv0 hstep ih =>
    rcases step_lock hstep n with e | ⟨-, ⟨-, e⟩ | ⟨msg, -, e⟩⟩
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
      obtain ⟨src, p⟩ := msg
      have hV : ∀ (o : Option ConsensusVal) (F : Fast), (F.recvVote src o).lock = F.lock := fun o F => by
        unfold Fast.recvVote; split_ifs <;> rfl
      unfold Node.handleMsg
      split
      · exact ih
      · simp only [Fast.recv]
        split
        · split
          · exact hRI src _ (by unfold Fast.recvInput; split_ifs <;> exact ih)
          · exact ih
        · rw [(Fast.recvFlush_fields _ _).2.2.2.2.2.2.2.2.1]; exact ih
        · rw [hV]; exact ih
        · split
          · rw [hV]; exact ih
          · exact ih
        · split
          · exact hRC src _ (by change MarkSelfResolved (Fast.recvVote src none _).lock; rw [hV]; exact ih)
          · exact ih
        · exact ih
        · split <;> exact ih
        · exact hRC src _ ih
        · split
          · exact hRE src _ _ ih
          · exact ih
        · unfold Fast.recvVoteEarly; dsimp only
          split_ifs <;> exact hRVE src _ ih
        · apply hRVE src
          obtain ⟨-, -, -, c4, c5, c6, -, -, -, -⟩ := Lock.recvCandEarly_fields src ((impl f).node st n).fast.lock
          intro x hx hc
          change x ∈ (((impl f).node st n).fast.lock.recvCandEarly src).markSelfMsgs at hx
          change ∃ v, (x, v) ∈ (((impl f).node st n).fast.lock.recvCandEarly src).candMsgs at hc
          rw [c6] at hx; rw [c4] at hc
          obtain ⟨w, hw⟩ := ih x hx hc
          exact ⟨w, c5.symm ▸ hw⟩
        · apply hRC src
          obtain ⟨-, -, -, c4, c5, c6, -, -, -, -⟩ := Lock.recvCandBallot_fields src ((impl f).node st n).fast.lock
          intro x hx hc
          change x ∈ (((impl f).node st n).fast.lock.recvCandBallot src).markSelfMsgs at hx
          change ∃ v, (x, v) ∈ (((impl f).node st n).fast.lock.recvCandBallot src).candMsgs at hc
          rw [c6] at hx; rw [c4] at hc
          obtain ⟨w, hw⟩ := ih x hx hc
          exact ⟨w, c5.symm ▸ hw⟩
        · apply hRI src
          have hfl : (((impl f).node st n).fast.recvFlush src).lock = ((impl f).node st n).fast.lock :=
            (Fast.recvFlush_fields _ _).2.2.2.2.2.2.2.2.1
          have hes : ((((impl f).node st n).fast.recvFlush src).recvEarlySelf src).lock =
              (((impl f).node st n).fast.recvFlush src).lock := by
            unfold Fast.recvEarlySelf; split_ifs <;> rfl
          rw [hes, hfl]; exact ih
        · apply hRI src
          obtain ⟨-, -, -, c4, c5, c6, -, -, -, -⟩ := Lock.recvCandSelf_fields src ((impl f).node st n).fast.lock
          intro x hx hc
          change x ∈ (((impl f).node st n).fast.lock.recvCandSelf src).markSelfMsgs at hx
          change ∃ v, (x, v) ∈ (((impl f).node st n).fast.lock.recvCandSelf src).candMsgs at hc
          rw [c6] at hx; rw [c4] at hc
          obtain ⟨w, hw⟩ := ih x hx hc
          exact ⟨w, c5.symm ▸ hw⟩
        · apply hRVE src
          obtain ⟨-, -, -, c4, c5, c6, -, -, -, -⟩ := Lock.recvCandEarly_fields src ((impl f).node st n).fast.lock
          intro x hx hc
          change x ∈ (((impl f).node st n).fast.lock.recvCandEarly src).markSelfMsgs at hx
          change ∃ v, (x, v) ∈ (((impl f).node st n).fast.lock.recvCandEarly src).candMsgs at hc
          rw [c6] at hx; rw [c4] at hc
          obtain ⟨w, hw⟩ := ih x hx hc
          exact ⟨w, c5.symm ▸ hw⟩
        · split_ifs
          · exact hRVE src _ (by change MarkSelfResolved (Fast.recvVote src none _).lock; rw [hV]; exact ih)
          · exact ih
        · split_ifs
          · exact hRI src _ (by change MarkSelfResolved (Fast.recvVote src none _).lock; rw [hV]; exact ih)
          · exact ih
          · exact hRVE src _ (by change MarkSelfResolved (Fast.recvVote src none _).lock; rw [hV]; exact ih)
          · exact ih
          · dsimp only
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
        · split_ifs
          · split
            · exact hRC src _ (by change MarkSelfResolved (Fast.recvVote src none _).lock; rw [hV]; exact ih)
            · exact ih
          · exact ih
          · dsimp only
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

theorem das_earlySelfResolved {st : (impl f).State} (hv : (impl f).sem.ValidState st) (n : ℕ) :
    EarlySelfResolved ((impl f).node st n).fast := by
  have hRE : ∀ (src : ℕ) (v : ConsensusVal) (F : Fast),
      ∃ w, (src, w) ∈ (F.recvEarly src v).earlyMsgs := fun src v F => by
    unfold Fast.recvEarly; dsimp only
    rw [(Fast.resolveVoteEarly_fast src _).2.2.2.2.1]
    split_ifs with h
    · obtain ⟨⟨a, w⟩, h1, rfl⟩ := List.mem_map.1 ((inNats_iff _ _).1 h)
      exact ⟨w, h1⟩
    · exact ⟨v, List.mem_append_right _ (List.mem_singleton_self _)⟩
  have hRI : ∀ (src : ℕ) (F : Fast),
      src ∈ F.earlySelfMsgs → (∃ v, (src, v) ∈ F.inMsgs) →
      ∃ w, (src, w) ∈ (F.resolveInput src).earlyMsgs := by
    intro src F hes ⟨v, hv⟩
    unfold Fast.resolveInput
    cases hi : F.inMsgs.find? (fun m => decide (m.1 = src)) with
    | none => exact absurd (List.find?_eq_none.1 hi (src, v) hv) (by simp)
    | some pv =>
      dsimp only
      have hF1 : ∃ w, (src, w) ∈ (if inNats src F.earlySelfMsgs then F.recvEarly src pv.2 else F).earlyMsgs := by
        rw [if_pos ((inNats_iff _ _).2 hes)]
        exact hRE src pv.2 F
      split
      · rw [(Fast.resolveConfirm_fields src _).2.2.2.2.2.1]
        exact hF1
      · exact hF1
  induction hv with
  | init => intro src h; simp [node_init, Node.init] at h
  | @step st st' hv0 hstep ih =>
    rcases step_fast hstep n with e | ⟨-, e | ⟨msg, -, e⟩⟩
    · rw [e]; exact ih
    · intro x hx hin
      have hf := Node.fastSend_fast n ((impl f).node st n)
      rw [e, hf.2.2.2.2.2.2.2.2.1] at hx
      rw [e, hf.1] at hin
      rw [e, hf.2.2.2.2.2.2.1]
      exact ih x hx hin
    · rw [e]
      intro x hx ⟨v, hv'⟩
      rcases Node.handleMsg_earlySelfMsgs hx with hx0 | rfl
      · rcases Node.handleMsg_inMsgs hv' with hv0' | ⟨q, rfl, hdec⟩
        · obtain ⟨w, hw⟩ := ih x hx0 ⟨v, hv0'⟩
          exact ⟨w, (Node.handleMsg_fast _ _).2.2.2.2.1 hw⟩
        · have heq : (((impl f).node st n).handleMsg (x, 1 :: q)).fast =
              (((impl f).node st n).fast.recvInput x v).resolveInput x := by
            simp [Node.handleMsg, decodeActivated, Fast.recv, hdec]
          rw [heq]
          apply hRI x
          · have hI : (((impl f).node st n).fast.recvInput x v).earlySelfMsgs =
                ((impl f).node st n).fast.earlySelfMsgs := by
              unfold Fast.recvInput; split_ifs <;> rfl
            rw [hI]; exact hx0
          · exact (Fast.recvInput_bootstrap x v _).2
      · rcases Node.handleMsg_inMsgs hv' with hv0' | ⟨q, hq, -⟩
        · have heq : (((impl f).node st n).handleMsg (x, [17])).fast =
              ((((impl f).node st n).fast.recvFlush x).recvEarlySelf x).resolveInput x := by
            simp [Node.handleMsg, decodeActivated, Fast.recv]
          rw [heq]
          apply hRI x
          · unfold Fast.recvEarlySelf
            split_ifs with hm
            · exact (inNats_iff _ _).1 hm
            · exact List.mem_cons_self
          · have h1 : ((((impl f).node st n).fast.recvFlush x).recvEarlySelf x).inMsgs =
                ((impl f).node st n).fast.inMsgs := by
              rw [show ((((impl f).node st n).fast.recvFlush x).recvEarlySelf x).inMsgs =
                (((impl f).node st n).fast.recvFlush x).inMsgs by
                unfold Fast.recvEarlySelf; split_ifs <;> rfl]
              exact (Fast.recvFlush_fields _ _).1
            exact ⟨v, h1.symm ▸ hv0'⟩
        · simp at hq

theorem das_candSelfResolved {st : (impl f).State} (hv : (impl f).sem.ValidState st) (n : ℕ) :
    CandSelfResolved ((impl f).node st n).fast := by
  have hRC_cand : ∀ (src : ℕ) (v : ConsensusVal) (L : Lock),
      ∃ w, (src, w) ∈ (L.recvCand src v).candMsgs := fun src v L => by
    unfold Lock.recvCand; dsimp only
    rw [(Lock.resolveMark_fields src _).2.2.2.1]
    split_ifs with h
    · obtain ⟨⟨a, w⟩, h1, rfl⟩ := List.mem_map.1 ((inNats_iff _ _).1 h)
      exact ⟨w, h1⟩
    · exact ⟨v, List.mem_append_right _ (List.mem_singleton_self _)⟩
  have hRI : ∀ (src : ℕ) (F : Fast),
      src ∈ F.lock.candSelfMsgs → (∃ v, (src, v) ∈ F.inMsgs) →
      ∃ w, (src, w) ∈ (F.resolveInput src).lock.candMsgs := by
    intro src F hcs ⟨v, hv⟩
    unfold Fast.resolveInput
    cases hi : F.inMsgs.find? (fun m => decide (m.1 = src)) with
    | none => exact absurd (List.find?_eq_none.1 hi (src, v) hv) (by simp)
    | some pv =>
      dsimp only
      set F1 : Fast := if inNats src F.earlySelfMsgs then F.recvEarly src pv.2 else F
      have hF1 : F1.lock.candSelfMsgs = F.lock.candSelfMsgs := by
        dsimp only [F1]; split_ifs
        · exact (Fast.recvEarly_lock src pv.2 F).2.2.2.2.2.2.1
        · rfl
      have hL1 : ∃ w, (src, w) ∈ (if inNats src F1.lock.candSelfMsgs then F1.lock.recvCand src pv.2 else F1.lock).candMsgs := by
        rw [hF1, if_pos ((inNats_iff _ _).2 hcs)]
        exact hRC_cand src pv.2 F1.lock
      split
      · obtain ⟨w, hw⟩ := hL1
        exact ⟨w, (Fast.resolveConfirm_lock src _).2.2.2.2.2.2.2.1 hw⟩
      · exact hL1
  induction hv with
  | init => intro src h; simp [node_init, Node.init] at h
  | @step st st' hv0 hstep ih =>
    rcases step_fast hstep n with e | ⟨-, e | ⟨msg, -, e⟩⟩
    · rw [e]; exact ih
    · intro x hx hin
      have hf := Node.fastSend_fast n ((impl f).node st n)
      have hl := (Node.fastSend_lock n ((impl f).node st n)).1
      have hcs : (((impl f).node st n).fast.lock.send
          (((impl f).node st n).fastSend n).1.candInput
          (((impl f).node st n).troOutputs.lookup 0).isSome).1.candSelfMsgs =
          ((impl f).node st n).fast.lock.candSelfMsgs := by
        unfold Lock.send; dsimp only; rw [Lock.close_fields, Lock.sendMark_fields, Lock.sendCand_fields]
      rw [e, hl, hcs] at hx
      rw [e, hf.1] at hin
      rw [e, hl, (Lock.send_fields _ _ _).1]
      exact ih x hx hin
    · rw [e]
      intro x hx ⟨v, hv'⟩
      have hml := Node.handleMsg_lock msg ((impl f).node st n)
      rcases hml.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x hx with hx0 | rfl
      · rcases Node.handleMsg_inMsgs hv' with hv0' | ⟨q, rfl, hdec⟩
        · obtain ⟨w, hw⟩ := ih x hx0 ⟨v, hv0'⟩
          exact ⟨w, hml.2.2.2.1 hw⟩
        · have heq : (((impl f).node st n).handleMsg (x, 1 :: q)).fast =
              (((impl f).node st n).fast.recvInput x v).resolveInput x := by
            simp [Node.handleMsg, decodeActivated, Fast.recv, hdec]
          rw [heq]
          apply hRI x
          · have hIl : (((impl f).node st n).fast.recvInput x v).lock = ((impl f).node st n).fast.lock := by
              unfold Fast.recvInput; split_ifs <;> rfl
            rw [hIl]; exact hx0
          · exact (Fast.recvInput_bootstrap x v _).2
      · rcases Node.handleMsg_inMsgs hv' with hv0' | ⟨q, hq, -⟩
        · have heq : (((impl f).node st n).handleMsg (x, [20])).fast =
              ({ ((impl f).node st n).fast with
                lock := ((impl f).node st n).fast.lock.recvCandSelf x }).resolveInput x := by
            simp [Node.handleMsg, decodeActivated, Fast.recv]
          rw [heq]
          apply hRI x
          · unfold Lock.recvCandSelf
            split_ifs with hm
            · exact (inNats_iff _ _).1 hm
            · exact List.mem_cons_self
          · exact ⟨v, hv0'⟩
        · simp at hq

theorem das_voteEarlyResolved {st : (impl f).State} (hv : (impl f).sem.ValidState st) (n : ℕ) :
    VoteEarlyResolved ((impl f).node st n).fast := by
  have hRVE : ∀ (src : ℕ) (F : Fast),
      src ∈ F.voteEarlyMsgs → (∃ v, (src, v) ∈ F.earlyMsgs) →
      ∃ o, (src, o) ∈ (F.resolveVoteEarly src).voteMsgs := by
    intro src F hve ⟨v, hv⟩
    unfold Fast.resolveVoteEarly
    cases hfind : F.earlyMsgs.find? (fun m => decide (m.1 = src)) with
    | none => exact absurd (List.find?_eq_none.1 hfind (src, v) hv) (by simp)
    | some p =>
      dsimp only
      have hF1 : ∃ o, (src, o) ∈ (if inNats src F.voteEarlyMsgs then F.recvVote src (some p.2) else F).voteMsgs := by
        rw [if_pos ((inNats_iff _ _).2 hve)]
        unfold Fast.recvVote
        split_ifs with h
        · obtain ⟨⟨a, w⟩, h1, rfl⟩ := List.mem_map.1 ((inNats_iff _ _).1 h)
          exact ⟨w, h1⟩
        · exact ⟨some p.2, List.mem_append_right _ (List.mem_singleton_self _)⟩
      split
      · rw [(Fast.resolveConfirm_fields _ _).2.1]
        exact hF1
      · exact hF1
  have hRE : ∀ (src : ℕ) (v : ConsensusVal) (F : Fast),
      src ∈ F.voteEarlyMsgs → ∃ o, (src, o) ∈ (F.recvEarly src v).voteMsgs := by
    intro src v F hve
    unfold Fast.recvEarly; dsimp only
    have hfl := Fast.recvFlush_fields src F
    split_ifs with hm
    · apply hRVE src
      · rw [hfl.2.2.2.2.2.2.1]; exact hve
      · obtain ⟨⟨a, w⟩, h1, h2⟩ := List.mem_map.1 ((inNats_iff _ _).1 hm)
        dsimp only at h2; subst a; exact ⟨w, h1⟩
    · apply hRVE src
      · exact hfl.2.2.2.2.2.2.1.symm ▸ hve
      · exact ⟨v, List.mem_append_right _ (List.mem_singleton_self _)⟩
  have hRI : ∀ (src : ℕ) (F : Fast),
      src ∈ F.voteEarlyMsgs → src ∈ F.earlySelfMsgs → (∃ v, (src, v) ∈ F.inMsgs) →
      ∃ o, (src, o) ∈ (F.resolveInput src).voteMsgs := by
    intro src F hve hes ⟨v, hv⟩
    unfold Fast.resolveInput
    cases hi : F.inMsgs.find? (fun m => decide (m.1 = src)) with
    | none => exact absurd (List.find?_eq_none.1 hi (src, v) hv) (by simp)
    | some pv =>
      dsimp only
      have hF1 : ∃ o, (src, o) ∈ (if inNats src F.earlySelfMsgs then F.recvEarly src pv.2 else F).voteMsgs := by
        rw [if_pos ((inNats_iff _ _).2 hes)]
        exact hRE src pv.2 F hve
      split
      · rw [(Fast.resolveConfirm_fields src _).2.1]
        exact hF1
      · exact hF1
  induction hv with
  | init => intro src h; simp [node_init, Node.init] at h
  | @step st st' hv0 hstep ih =>
    rcases step_fast hstep n with e | ⟨-, e | ⟨msg, -, e⟩⟩
    · rw [e]; exact ih
    · intro x hx hearly
      have hf := Node.fastSend_fast n ((impl f).node st n)
      rw [e, hf.2.2.2.2.2.2.2.1] at hx
      rw [e, hf.2.2.2.2.2.2.1] at hearly
      rw [e, hf.2.1]
      exact ih x hx hearly
    · rw [e]
      intro x hx ⟨v, hv'⟩
      rcases Node.handleMsg_voteEarlyMsgs hx with hx0 | rfl
      · rcases Node.handleMsg_earlyMsgs hv' with hv0' | ⟨q, rfl, hdec⟩ | ⟨hxm, hes, hin⟩
        · obtain ⟨o, ho⟩ := ih x hx0 ⟨v, hv0'⟩
          exact ⟨o, (Node.handleMsg_fast _ _).2.2.1 ho⟩
        · have heq : (((impl f).node st n).handleMsg (x, 13 :: q)).fast =
              ((impl f).node st n).fast.recvEarly x v := by
            simp [Node.handleMsg, decodeActivated, Fast.recv, hdec]
          rw [heq]; exact hRE x v _ hx0
        · rw [← hxm] at hes hin
          rcases Node.handleMsg_earlySelfMsgs hes with hes0 | h17
          · rcases Node.handleMsg_inMsgs hin with hin0 | ⟨q, h1, hdec⟩
            · obtain ⟨w, hw⟩ := das_earlySelfResolved hv0 n x hes0 ⟨v, hin0⟩
              obtain ⟨o, ho⟩ := ih x hx0 ⟨w, hw⟩
              exact ⟨o, (Node.handleMsg_fast _ _).2.2.1 ho⟩
            · rw [h1]
              have heq : (((impl f).node st n).handleMsg (x, 1 :: q)).fast =
                  (((impl f).node st n).fast.recvInput x v).resolveInput x := by
                simp [Node.handleMsg, decodeActivated, Fast.recv, hdec]
              rw [heq]
              apply hRI x
              · unfold Fast.recvInput; split_ifs <;> exact hx0
              · unfold Fast.recvInput; split_ifs <;> exact hes0
              · exact (Fast.recvInput_bootstrap x v _).2
          · rw [h17] at hin ⊢
            rcases Node.handleMsg_inMsgs hin with hin0 | ⟨q, hq, -⟩
            · have heq : (((impl f).node st n).handleMsg (x, [17])).fast =
                  ((((impl f).node st n).fast.recvFlush x).recvEarlySelf x).resolveInput x := by
                simp [Node.handleMsg, decodeActivated, Fast.recv]
              rw [heq]
              apply hRI x
              · rw [show ((((impl f).node st n).fast.recvFlush x).recvEarlySelf x).voteEarlyMsgs =
                  (((impl f).node st n).fast.recvFlush x).voteEarlyMsgs by
                  unfold Fast.recvEarlySelf; split_ifs <;> rfl]
                rw [(Fast.recvFlush_fields _ _).2.2.2.2.2.2.1]; exact hx0
              · unfold Fast.recvEarlySelf; split_ifs with hm
                · exact (inNats_iff _ _).1 hm
                · exact List.mem_cons_self
              · rw [show ((((impl f).node st n).fast.recvFlush x).recvEarlySelf x).inMsgs =
                  (((impl f).node st n).fast.recvFlush x).inMsgs by
                  unfold Fast.recvEarlySelf; split_ifs <;> rfl]
                rw [(Fast.recvFlush_fields _ _).1]; exact ⟨v, hin0⟩
            · simp at hq
      · rcases Node.handleMsg_earlyMsgs hv' with hv0' | ⟨q, hq, -⟩ | ⟨-, hes, hin⟩
        · have heq : (((impl f).node st n).handleMsg (x, [14])).fast =
              ((impl f).node st n).fast.recvVoteEarly x := by
            simp [Node.handleMsg, decodeActivated, Fast.recv]
          rw [heq]
          unfold Fast.recvVoteEarly; dsimp only
          split_ifs with hm
          · exact hRVE x _ ((inNats_iff _ _).1 hm) ⟨v, hv0'⟩
          · exact hRVE x _ List.mem_cons_self ⟨v, hv0'⟩
        · simp at hq
        · rcases Node.handleMsg_earlySelfMsgs hes with hes0 | hq
          · have heq : (((impl f).node st n).handleMsg (x, [14])).fast =
                ((impl f).node st n).fast.recvVoteEarly x := by
              simp [Node.handleMsg, decodeActivated, Fast.recv]
            have hin0 : (x, v) ∈ ((impl f).node st n).fast.inMsgs := by
              rw [heq, (Fast.recvVoteEarly_fast _ _).1] at hin; exact hin
            obtain ⟨w, hw⟩ := das_earlySelfResolved hv0 n x hes0 ⟨v, hin0⟩
            have heq : (((impl f).node st n).handleMsg (x, [14])).fast =
                ((impl f).node st n).fast.recvVoteEarly x := by
              simp [Node.handleMsg, decodeActivated, Fast.recv]
            rw [heq]; unfold Fast.recvVoteEarly; dsimp only
            split_ifs with hm
            · exact hRVE x _ ((inNats_iff _ _).1 hm) ⟨w, hw⟩
            · exact hRVE x _ List.mem_cons_self ⟨w, hw⟩
          · simp at hq

theorem das_candEarlyResolved {st : (impl f).State} (hv : (impl f).sem.ValidState st) (n : ℕ) :
    CandEarlyResolved ((impl f).node st n).fast := by
  have hRC_cand : ∀ (src : ℕ) (v : ConsensusVal) (L : Lock),
      ∃ w, (src, w) ∈ (L.recvCand src v).candMsgs := fun src v L => by
    unfold Lock.recvCand; dsimp only
    rw [(Lock.resolveMark_fields src _).2.2.2.1]
    split_ifs with h
    · obtain ⟨⟨a, w⟩, h1, rfl⟩ := List.mem_map.1 ((inNats_iff _ _).1 h)
      exact ⟨w, h1⟩
    · exact ⟨v, List.mem_append_right _ (List.mem_singleton_self _)⟩
  have hRVE : ∀ (src : ℕ) (F : Fast),
      src ∈ F.lock.candEarlyMsgs → (∃ v, (src, v) ∈ F.earlyMsgs) →
      ∃ w, (src, w) ∈ (F.resolveVoteEarly src).lock.candMsgs := by
    intro src F hce ⟨v, hv⟩
    unfold Fast.resolveVoteEarly
    cases hfind : F.earlyMsgs.find? (fun m => decide (m.1 = src)) with
    | none => exact absurd (List.find?_eq_none.1 hfind (src, v) hv) (by simp)
    | some p =>
      dsimp only
      set F1 : Fast := if inNats src F.voteEarlyMsgs then F.recvVote src (some p.2) else F
      have hF1l : F1.lock = F.lock := by
        dsimp only [F1]; split_ifs
        · unfold Fast.recvVote; split_ifs <;> rfl
        · rfl
      have hL1 : ∃ w, (src, w) ∈ (if inNats src F1.lock.candEarlyMsgs then F1.lock.recvCand src p.2 else F1.lock).candMsgs := by
        rw [hF1l, if_pos ((inNats_iff _ _).2 hce)]
        exact hRC_cand src p.2 F.lock
      split
      · obtain ⟨w, hw⟩ := hL1
        exact ⟨w, (Fast.resolveConfirm_lock src _).2.2.2.2.2.2.2.1 hw⟩
      · exact hL1
  have hRE : ∀ (src : ℕ) (v : ConsensusVal) (F : Fast),
      src ∈ F.lock.candEarlyMsgs → ∃ w, (src, w) ∈ (F.recvEarly src v).lock.candMsgs := by
    intro src v F hce
    unfold Fast.recvEarly; dsimp only
    have hfl := Fast.recvFlush_fields src F
    split_ifs with hm
    · apply hRVE src
      · rw [hfl.2.2.2.2.2.2.2.2.1]; exact hce
      · obtain ⟨⟨a, w⟩, h1, h2⟩ := List.mem_map.1 ((inNats_iff _ _).1 hm)
        dsimp only at h2; subst a; exact ⟨w, h1⟩
    · apply hRVE src
      · exact hfl.2.2.2.2.2.2.2.2.1.symm ▸ hce
      · exact ⟨v, List.mem_append_right _ (List.mem_singleton_self _)⟩
  have hRI : ∀ (src : ℕ) (F : Fast),
      src ∈ F.lock.candEarlyMsgs → src ∈ F.earlySelfMsgs → (∃ v, (src, v) ∈ F.inMsgs) →
      ∃ w, (src, w) ∈ (F.resolveInput src).lock.candMsgs := by
    intro src F hce hes ⟨v, hv⟩
    unfold Fast.resolveInput
    cases hi : F.inMsgs.find? (fun m => decide (m.1 = src)) with
    | none => exact absurd (List.find?_eq_none.1 hi (src, v) hv) (by simp)
    | some pv =>
      dsimp only
      set F1 : Fast := if inNats src F.earlySelfMsgs then F.recvEarly src pv.2 else F
      have hF1 : ∃ w, (src, w) ∈ F1.lock.candMsgs := by
        dsimp only [F1]; rw [if_pos ((inNats_iff _ _).2 hes)]
        exact hRE src pv.2 F hce
      have hL1 : F1.lock.candMsgs ⊆ (if inNats src F1.lock.candSelfMsgs then F1.lock.recvCand src pv.2 else F1.lock).candMsgs := by
        split_ifs
        · exact (Lock.recvCand_fields _ _ _).2.2.2.1
        · exact List.Subset.refl _
      obtain ⟨w, hw⟩ := hF1
      split
      · exact ⟨w, (Fast.resolveConfirm_lock src _).2.2.2.2.2.2.2.1 (hL1 hw)⟩
      · exact ⟨w, hL1 hw⟩
  induction hv with
  | init => intro src h; simp [node_init, Node.init] at h
  | @step st st' hv0 hstep ih =>
    rcases step_fast hstep n with e | ⟨-, e | ⟨msg, -, e⟩⟩
    · rw [e]; exact ih
    · intro x hx hearly
      have hf := Node.fastSend_fast n ((impl f).node st n)
      have hl := (Node.fastSend_lock n ((impl f).node st n)).1
      have hce : (((impl f).node st n).fast.lock.send
          (((impl f).node st n).fastSend n).1.candInput
          (((impl f).node st n).troOutputs.lookup 0).isSome).1.candEarlyMsgs =
          ((impl f).node st n).fast.lock.candEarlyMsgs := by
        unfold Lock.send; dsimp only; rw [Lock.close_fields, Lock.sendMark_fields, Lock.sendCand_fields]
      rw [e, hl, hce] at hx
      rw [e, hf.2.2.2.2.2.2.1] at hearly
      rw [e, hl, (Lock.send_fields _ _ _).1]
      exact ih x hx hearly
    · rw [e]
      intro x hx ⟨v, hv'⟩
      have hml := Node.handleMsg_lock msg ((impl f).node st n)
      rcases hml.2.2.2.2.2.2.2.2.2.2.2.1 x hx with hx0 | rfl | rfl
      · rcases Node.handleMsg_earlyMsgs hv' with hv0' | ⟨q, rfl, hdec⟩ | ⟨hxm, hes, hin⟩
        · obtain ⟨w, hw⟩ := ih x hx0 ⟨v, hv0'⟩
          exact ⟨w, hml.2.2.2.1 hw⟩
        · have heq : (((impl f).node st n).handleMsg (x, 13 :: q)).fast =
              ((impl f).node st n).fast.recvEarly x v := by
            simp [Node.handleMsg, decodeActivated, Fast.recv, hdec]
          rw [heq]; exact hRE x v _ hx0
        · rw [← hxm] at hes hin
          rcases Node.handleMsg_earlySelfMsgs hes with hes0 | h17
          · rcases Node.handleMsg_inMsgs hin with hin0 | ⟨q, h1, hdec⟩
            · obtain ⟨w, hw⟩ := das_earlySelfResolved hv0 n x hes0 ⟨v, hin0⟩
              obtain ⟨u, hu⟩ := ih x hx0 ⟨w, hw⟩
              exact ⟨u, hml.2.2.2.1 hu⟩
            · rw [h1]
              have heq : (((impl f).node st n).handleMsg (x, 1 :: q)).fast =
                  (((impl f).node st n).fast.recvInput x v).resolveInput x := by
                simp [Node.handleMsg, decodeActivated, Fast.recv, hdec]
              rw [heq]
              apply hRI x
              · unfold Fast.recvInput; split_ifs <;> exact hx0
              · unfold Fast.recvInput; split_ifs <;> exact hes0
              · exact (Fast.recvInput_bootstrap x v _).2
          · rw [h17] at hin ⊢
            rcases Node.handleMsg_inMsgs hin with hin0 | ⟨q, hq, -⟩
            · have heq : (((impl f).node st n).handleMsg (x, [17])).fast =
                  ((((impl f).node st n).fast.recvFlush x).recvEarlySelf x).resolveInput x := by
                simp [Node.handleMsg, decodeActivated, Fast.recv]
              rw [heq]
              apply hRI x
              · rw [show ((((impl f).node st n).fast.recvFlush x).recvEarlySelf x).lock =
                  (((impl f).node st n).fast.recvFlush x).lock by
                  unfold Fast.recvEarlySelf; split_ifs <;> rfl]
                rw [(Fast.recvFlush_fields _ _).2.2.2.2.2.2.2.2.1]; exact hx0
              · unfold Fast.recvEarlySelf; split_ifs with hm
                · exact (inNats_iff _ _).1 hm
                · exact List.mem_cons_self
              · rw [show ((((impl f).node st n).fast.recvFlush x).recvEarlySelf x).inMsgs =
                  (((impl f).node st n).fast.recvFlush x).inMsgs by
                  unfold Fast.recvEarlySelf; split_ifs <;> rfl]
                rw [(Fast.recvFlush_fields _ _).1]; exact ⟨v, hin0⟩
            · simp at hq
      · have heq : (((impl f).node st n).handleMsg (x, [15])).fast =
            ({ ((impl f).node st n).fast with
              lock := ((impl f).node st n).fast.lock.recvCandEarly x }).resolveVoteEarly x := by
          simp [Node.handleMsg, decodeActivated, Fast.recv]
        rcases Node.handleMsg_earlyMsgs hv' with hv0' | ⟨q, hq, -⟩ | ⟨-, hes, hin⟩
        · rw [heq]
          apply hRVE x
          · unfold Lock.recvCandEarly; split_ifs with hm
            · exact (inNats_iff _ _).1 hm
            · exact List.mem_cons_self
          · exact ⟨v, hv0'⟩
        · simp at hq
        · rcases Node.handleMsg_earlySelfMsgs hes with hes0 | hq
          · rcases Node.handleMsg_inMsgs hin with hin0 | ⟨q, hq, -⟩
            · obtain ⟨w, hw⟩ := das_earlySelfResolved hv0 n x hes0 ⟨v, hin0⟩
              rw [heq]
              apply hRVE x
              · unfold Lock.recvCandEarly; split_ifs with hm
                · exact (inNats_iff _ _).1 hm
                · exact List.mem_cons_self
              · exact ⟨w, hw⟩
            · simp at hq
          · simp at hq
      · have heq : (((impl f).node st n).handleMsg (x, [21])).fast =
            ({ ((impl f).node st n).fast.recvDecEarly x with
              lock := ((impl f).node st n).fast.lock.recvCandEarly x }).resolveVoteEarly x := by
          simp [Node.handleMsg, decodeActivated, Fast.recv]
        have hde : (((impl f).node st n).fast.recvDecEarly x).earlyMsgs =
            ((impl f).node st n).fast.earlyMsgs := by
          unfold Fast.recvDecEarly; split_ifs <;> rfl
        rcases Node.handleMsg_earlyMsgs hv' with hv0' | ⟨q, hq, -⟩ | ⟨-, hes, hin⟩
        · rw [heq]
          apply hRVE x
          · unfold Lock.recvCandEarly; split_ifs with hm
            · exact (inNats_iff _ _).1 hm
            · exact List.mem_cons_self
          · exact ⟨v, hde.symm ▸ hv0'⟩
        · simp at hq
        · rcases Node.handleMsg_earlySelfMsgs hes with hes0 | hq
          · rcases Node.handleMsg_inMsgs hin with hin0 | ⟨q, hq, -⟩
            · obtain ⟨w, hw⟩ := das_earlySelfResolved hv0 n x hes0 ⟨v, hin0⟩
              rw [heq]
              apply hRVE x
              · unfold Lock.recvCandEarly; split_ifs with hm
                · exact (inNats_iff _ _).1 hm
                · exact List.mem_cons_self
              · exact ⟨w, hde.symm ▸ hw⟩
            · simp at hq
          · simp at hq

theorem das_castEarlyResolved {st : (impl f).State} (hv : (impl f).sem.ValidState st) (n : ℕ) :
    CastEarlyResolved ((impl f).node st n).fast := by
  have hRB : ∀ (src : ℕ) (b : Ballot) (G : Group),
      ∃ c, (src, c) ∈ (G.recvBallot src b).ballotMsgs := fun src b G => by
    unfold Group.recvBallot
    split_ifs with h
    · obtain ⟨⟨a, w⟩, h1, rfl⟩ := List.mem_map.1 ((inNats_iff _ _).1 h)
      exact ⟨w, h1⟩
    · exact ⟨b, List.mem_append_right _ (List.mem_singleton_self _)⟩
  have hRVE : ∀ (src : ℕ) (F : Fast),
      (∃ S, (src, S) ∈ F.grp.castEarlyMsgs) → (∃ v, (src, v) ∈ F.earlyMsgs) →
      ∃ b, (src, b) ∈ (F.resolveVoteEarly src).grp.ballotMsgs := by
    intro src F ⟨S, hS⟩ ⟨v, hv⟩
    unfold Fast.resolveVoteEarly
    cases hfind : F.earlyMsgs.find? (fun m => decide (m.1 = src)) with
    | none => exact absurd (List.find?_eq_none.1 hfind (src, v) hv) (by simp)
    | some p =>
      dsimp only
      set F1 : Fast := if inNats src F.voteEarlyMsgs then F.recvVote src (some p.2) else F
      have hF1g : F1.grp = F.grp := by
        dsimp only [F1]; split_ifs
        · unfold Fast.recvVote; split_ifs <;> rfl
        · rfl
      cases hc : F1.grp.castEarlyMsgs.find? (fun m => decide (m.1 = src)) with
      | none =>
        rw [hF1g] at hc
        exact absurd (List.find?_eq_none.1 hc (src, S) hS) (by simp)
      | some q =>
        rw [(Fast.resolveConfirm_grp src _).2.2.1]
        exact hRB src (q.2, p.2) F1.grp
  have hRE : ∀ (src : ℕ) (v : ConsensusVal) (F : Fast),
      (∃ S, (src, S) ∈ F.grp.castEarlyMsgs) →
      ∃ b, (src, b) ∈ (F.recvEarly src v).grp.ballotMsgs := by
    intro src v F hS
    unfold Fast.recvEarly; dsimp only
    have hfl := Fast.recvFlush_fields src F
    split_ifs with hm
    · apply hRVE src
      · rw [hfl.2.2.2.2.2.2.2.1]; exact hS
      · obtain ⟨⟨a, w⟩, h1, h2⟩ := List.mem_map.1 ((inNats_iff _ _).1 hm)
        dsimp only at h2; subst a; exact ⟨w, h1⟩
    · apply hRVE src
      · rw [hfl.2.2.2.2.2.2.2.1]; exact hS
      · exact ⟨v, List.mem_append_right _ (List.mem_singleton_self _)⟩
  have hRI : ∀ (src : ℕ) (F : Fast),
      (∃ S, (src, S) ∈ F.grp.castEarlyMsgs) → src ∈ F.earlySelfMsgs → (∃ v, (src, v) ∈ F.inMsgs) →
      ∃ b, (src, b) ∈ (F.resolveInput src).grp.ballotMsgs := by
    intro src F hS hes ⟨v, hv⟩
    unfold Fast.resolveInput
    cases hi : F.inMsgs.find? (fun m => decide (m.1 = src)) with
    | none => exact absurd (List.find?_eq_none.1 hi (src, v) hv) (by simp)
    | some pv =>
      dsimp only
      set F1 : Fast := if inNats src F.earlySelfMsgs then F.recvEarly src pv.2 else F
      obtain ⟨b, hb⟩ : ∃ b, (src, b) ∈ F1.grp.ballotMsgs := by
        dsimp only [F1]; rw [if_pos ((inNats_iff _ _).2 hes)]
        exact hRE src pv.2 F hS
      split
      · rw [(Fast.resolveConfirm_grp src _).2.2.1]
        exact ⟨b, (Group.recv_fields src F1.grp).1 _ |>.2.2.2.2.1 hb⟩
      · exact ⟨b, hb⟩
  induction hv with
  | init => intro src S h; simp [node_init, Node.init] at h
  | @step st st' hv0 hstep ih =>
    rcases step_fast hstep n with e | ⟨-, e | ⟨msg, -, e⟩⟩
    · rw [e]; exact ih
    · intro x S hS hearly
      have hf := Node.fastSend_fast n ((impl f).node st n)
      rw [e, hf.2.2.2.2.1] at hS ⊢
      rw [e, hf.2.2.2.2.2.2.1] at hearly
      exact ih x S hS hearly
    · rw [e]
      intro x S hS ⟨v, hv'⟩
      have hmg := Node.handleMsg_grp msg ((impl f).node st n)
      rcases hmg.2.2.2.2.2.2.2.2.2.1 (x, S) hS with hS0 | ⟨b0, rfl, hlt, rfl⟩ | ⟨b0, rfl, hlo, hhi, rfl⟩
      · rcases Node.handleMsg_earlyMsgs hv' with hv0' | ⟨q, rfl, hdec⟩ | ⟨hxm, hes, hin⟩
        · obtain ⟨b, hb⟩ := ih x S hS0 ⟨v, hv0'⟩
          exact ⟨b, hmg.2.2.1 hb⟩
        · have heq : (((impl f).node st n).handleMsg (x, 13 :: q)).fast =
              ((impl f).node st n).fast.recvEarly x v := by
            simp [Node.handleMsg, decodeActivated, Fast.recv, hdec]
          rw [heq]; exact hRE x v _ ⟨S, hS0⟩
        · rw [← hxm] at hes hin
          rcases Node.handleMsg_earlySelfMsgs hes with hes0 | h17
          · rcases Node.handleMsg_inMsgs hin with hin0 | ⟨q, h1, hdec⟩
            · obtain ⟨w, hw⟩ := das_earlySelfResolved hv0 n x hes0 ⟨v, hin0⟩
              obtain ⟨b, hb⟩ := ih x S hS0 ⟨w, hw⟩
              exact ⟨b, hmg.2.2.1 hb⟩
            · rw [h1]
              have heq : (((impl f).node st n).handleMsg (x, 1 :: q)).fast =
                  (((impl f).node st n).fast.recvInput x v).resolveInput x := by
                simp [Node.handleMsg, decodeActivated, Fast.recv, hdec]
              rw [heq]
              apply hRI x
              · have hIg : (((impl f).node st n).fast.recvInput x v).grp = ((impl f).node st n).fast.grp := by
                  unfold Fast.recvInput; split_ifs <;> rfl
                rw [hIg]; exact ⟨S, hS0⟩
              · unfold Fast.recvInput; split_ifs <;> exact hes0
              · exact (Fast.recvInput_bootstrap x v _).2
          · rw [h17] at hin ⊢
            rcases Node.handleMsg_inMsgs hin with hin0 | ⟨q, hq, -⟩
            · have heq : (((impl f).node st n).handleMsg (x, [17])).fast =
                  ((((impl f).node st n).fast.recvFlush x).recvEarlySelf x).resolveInput x := by
                simp [Node.handleMsg, decodeActivated, Fast.recv]
              rw [heq]
              apply hRI x
              · rw [show ((((impl f).node st n).fast.recvFlush x).recvEarlySelf x).grp =
                  (((impl f).node st n).fast.recvFlush x).grp by
                  unfold Fast.recvEarlySelf; split_ifs <;> rfl]
                rw [(Fast.recvFlush_fields _ _).2.2.2.2.2.2.2.1]; exact ⟨S, hS0⟩
              · unfold Fast.recvEarlySelf; split_ifs with hm
                · exact (inNats_iff _ _).1 hm
                · exact List.mem_cons_self
              · rw [show ((((impl f).node st n).fast.recvFlush x).recvEarlySelf x).inMsgs =
                  (((impl f).node st n).fast.recvFlush x).inMsgs by
                  unfold Fast.recvEarlySelf; split_ifs <;> rfl]
                rw [(Fast.recvFlush_fields _ _).1]; exact ⟨v, hin0⟩
            · simp at hq
      · have hVe : (((impl f).node st n).fast.recvVote x none).earlyMsgs =
            ((impl f).node st n).fast.earlyMsgs := by
          unfold Fast.recvVote; split_ifs <;> rfl
        have hce_early : ∃ w, (x, w) ∈ ((impl f).node st n).fast.earlyMsgs := by
          rcases Node.handleMsg_earlyMsgs hv' with hv0' | ⟨q, hq, -⟩ | ⟨-, hes, hin⟩
          · exact ⟨v, hv0'⟩
          · simp at hq
          · rcases Node.handleMsg_earlySelfMsgs hes with hes0 | hq
            · rcases Node.handleMsg_inMsgs hin with hin0 | ⟨q, hq, -⟩
              · exact das_earlySelfResolved hv0 n x hes0 ⟨v, hin0⟩
              · simp at hq
            · simp at hq
        by_cases hlen : (maskToList b0.toNat).length ≤ participants.length
        · have heq : (((impl f).node st n).handleMsg (x, [18, b0])).fast =
              ({ ((impl f).node st n).fast.recvVote x none with
                grp := ((impl f).node st n).fast.grp.recvCastEarly x (maskToList b0.toNat) }).resolveVoteEarly x := by
            simp [Node.handleMsg, decodeActivated, Fast.recv, hlt, hlen]
          rw [heq]
          apply hRVE x
          · unfold Group.recvCastEarly
            split_ifs with hm
            · obtain ⟨⟨a, S'⟩, h1, rfl⟩ := List.mem_map.1 ((inNats_iff _ _).1 hm)
              exact ⟨S', h1⟩
            · exact ⟨maskToList b0.toNat, List.mem_append_right _ (List.mem_singleton_self _)⟩
          · obtain ⟨w, hw⟩ := hce_early; exact ⟨w, hVe.symm ▸ hw⟩
        · have heq : (((impl f).node st n).handleMsg (x, [18, b0])).fast = ((impl f).node st n).fast := by
            simp [Node.handleMsg, decodeActivated, Fast.recv, hlt, hlen]
          rw [heq] at hS ⊢
          exact ih x (maskToList b0.toNat) hS hce_early
      · have hVe : (((impl f).node st n).fast.recvVote x none).earlyMsgs =
            ((impl f).node st n).fast.earlyMsgs := by
          unfold Fast.recvVote; split_ifs <;> rfl
        have hce_early : ∃ w, (x, w) ∈ ((impl f).node st n).fast.earlyMsgs := by
          rcases Node.handleMsg_earlyMsgs hv' with hv0' | ⟨q, hq, -⟩ | ⟨-, hes, hin⟩
          · exact ⟨v, hv0'⟩
          · rw [(List.cons.inj (Prod.mk.inj hq).2).1] at hlo; exact absurd hlo (by decide)
          · rcases Node.handleMsg_earlySelfMsgs hes with hes0 | hq
            · rcases Node.handleMsg_inMsgs hin with hin0 | ⟨q, hq, -⟩
              · exact das_earlySelfResolved hv0 n x hes0 ⟨v, hin0⟩
              · rw [(List.cons.inj (Prod.mk.inj hq).2).1] at hlo; exact absurd hlo (by decide)
            · rw [(List.cons.inj (Prod.mk.inj hq).2).1] at hlo; exact absurd hlo (by decide)
        have hdecA : decodeActivated [b0] = none := decodeActivated_cons_ge26 b0 [] (by omega)
        by_cases hlen : (maskToList (2 * (b0.toNat - 154) + 1)).length ≤ participants.length
        · have heq : (((impl f).node st n).handleMsg (x, [b0])).fast =
              ({ ((impl f).node st n).fast.recvVote x none with
                grp := ((impl f).node st n).fast.grp.recvCastEarly x (maskToList (2 * (b0.toNat - 154) + 1)) }).resolveVoteEarly x := by
            rw [Node.handleMsg, hdecA]; dsimp only
            rw [Fast.recv_singleton_castEarly _ _ _ _ hlo hhi, if_pos hlen]
          rw [heq]
          apply hRVE x
          · unfold Group.recvCastEarly
            split_ifs with hm
            · obtain ⟨⟨a, S'⟩, h1, rfl⟩ := List.mem_map.1 ((inNats_iff _ _).1 hm)
              exact ⟨S', h1⟩
            · exact ⟨maskToList (2 * (b0.toNat - 154) + 1), List.mem_append_right _ (List.mem_singleton_self _)⟩
          · obtain ⟨w, hw⟩ := hce_early; exact ⟨w, hVe.symm ▸ hw⟩
        · have heq : (((impl f).node st n).handleMsg (x, [b0])).fast = ((impl f).node st n).fast := by
            rw [Node.handleMsg, hdecA]; dsimp only
            rw [Fast.recv_singleton_castEarly _ _ _ _ hlo hhi, if_neg hlen]
          rw [heq] at hS ⊢
          exact ih x (maskToList (2 * (b0.toNat - 154) + 1)) hS hce_early

theorem das_castSelfResolved {st : (impl f).State} (hv : (impl f).sem.ValidState st) (n : ℕ) :
    CastSelfResolved ((impl f).node st n).fast := by
  have hRB : ∀ (src : ℕ) (b : Ballot) (G : Group),
      ∃ c, (src, c) ∈ (G.recvBallot src b).ballotMsgs := fun src b G => by
    unfold Group.recvBallot
    split_ifs with h
    · obtain ⟨⟨a, w⟩, h1, rfl⟩ := List.mem_map.1 ((inNats_iff _ _).1 h)
      exact ⟨w, h1⟩
    · exact ⟨b, List.mem_append_right _ (List.mem_singleton_self _)⟩
  have hRI : ∀ (src : ℕ) (F : Fast),
      (∃ S, (src, S) ∈ F.grp.castSelfMsgs) → (∃ v, (src, v) ∈ F.inMsgs) →
      ∃ b, (src, b) ∈ (F.resolveInput src).grp.ballotMsgs := by
    intro src F ⟨S, hS⟩ ⟨v, hv⟩
    unfold Fast.resolveInput
    cases hi : F.inMsgs.find? (fun m => decide (m.1 = src)) with
    | none => exact absurd (List.find?_eq_none.1 hi (src, v) hv) (by simp)
    | some pv =>
      dsimp only
      set F1 : Fast := if inNats src F.earlySelfMsgs then F.recvEarly src pv.2 else F
      have hF1g : F1.grp.castSelfMsgs = F.grp.castSelfMsgs := by
        dsimp only [F1]; split_ifs
        · exact (Fast.recvEarly_grp src pv.2 F).2.2.2.2.1
        · rfl
      cases hs : F1.grp.castSelfMsgs.find? (fun m => decide (m.1 = src)) with
      | none =>
        rw [hF1g] at hs
        exact absurd (List.find?_eq_none.1 hs (src, S) hS) (by simp)
      | some pS =>
        dsimp only
        rw [(Fast.resolveConfirm_grp src _).2.2.1]
        exact hRB src (pS.2, pv.2) F1.grp
  induction hv with
  | init => intro src S h; simp [node_init, Node.init] at h
  | @step st st' hv0 hstep ih =>
    rcases step_fast hstep n with e | ⟨-, e | ⟨msg, -, e⟩⟩
    · rw [e]; exact ih
    · intro x S hS hin
      have hf := Node.fastSend_fast n ((impl f).node st n)
      rw [e, hf.2.2.2.2.1] at hS ⊢
      rw [e, hf.1] at hin
      exact ih x S hS hin
    · rw [e]
      intro x S hS ⟨v, hv'⟩
      have hmg := Node.handleMsg_grp msg ((impl f).node st n)
      rcases hmg.2.2.2.2.2.2.2.2.2.2.1 (x, S) hS with hS0 | ⟨b0, rfl, hlo, hhi, rfl⟩
      · rcases Node.handleMsg_inMsgs hv' with hv0' | ⟨q, rfl, hdec⟩
        · obtain ⟨b, hb⟩ := ih x S hS0 ⟨v, hv0'⟩
          exact ⟨b, hmg.2.2.1 hb⟩
        · have heq : (((impl f).node st n).handleMsg (x, 1 :: q)).fast =
              (((impl f).node st n).fast.recvInput x v).resolveInput x := by
            simp [Node.handleMsg, decodeActivated, Fast.recv, hdec]
          rw [heq]
          apply hRI x
          · have hIg : (((impl f).node st n).fast.recvInput x v).grp = ((impl f).node st n).fast.grp := by
              unfold Fast.recvInput; split_ifs <;> rfl
            rw [hIg]; exact ⟨S, hS0⟩
          · exact (Fast.recvInput_bootstrap x v _).2
      · rcases Node.handleMsg_inMsgs hv' with hv0' | ⟨q, hq, -⟩
        · have hdecA : decodeActivated [b0] = none := decodeActivated_cons_ge26 b0 [] hlo
          by_cases hlen : (maskToList (b0.toNat - 26)).length ≤ participants.length
          · have heq : (((impl f).node st n).handleMsg (x, [b0])).fast =
                ({ ((impl f).node st n).fast.recvVote x none with
                  grp := ((impl f).node st n).fast.grp.recvCastSelf x (maskToList (b0.toNat - 26)) }).resolveInput x := by
              rw [Node.handleMsg, hdecA]; dsimp only
              rw [Fast.recv_singleton_castSelf _ _ _ _ hlo hhi, if_pos hlen]
            rw [heq]
            apply hRI x
            · unfold Group.recvCastSelf
              split_ifs with hm
              · obtain ⟨⟨a, S'⟩, h1, rfl⟩ := List.mem_map.1 ((inNats_iff _ _).1 hm)
                exact ⟨S', h1⟩
              · exact ⟨maskToList (b0.toNat - 26), List.mem_append_right _ (List.mem_singleton_self _)⟩
            · exact ⟨v, (Fast.recvVote_inMsgs x none _).symm ▸ hv0'⟩
          · have heq : (((impl f).node st n).handleMsg (x, [b0])).fast = ((impl f).node st n).fast := by
              rw [Node.handleMsg, hdecA]; dsimp only
              rw [Fast.recv_singleton_castSelf _ _ _ _ hlo hhi, if_neg hlen]
            rw [heq] at hS ⊢
            exact ih x (maskToList (b0.toNat - 26)) hS ⟨v, hv0'⟩
        · rw [(List.cons.inj (Prod.mk.inj hq).2).1] at hlo; exact absurd hlo (by decide)

end Das
