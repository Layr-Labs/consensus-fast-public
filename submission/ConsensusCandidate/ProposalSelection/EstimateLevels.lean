import ConsensusCandidate.ProposalSelection.LocalProgress
import ConsensusCandidate.ProposalSelection.EstimateEvidence
import ConsensusCandidate.ProposalSelection.DecisionEvidence

namespace ConsensusCandidate.ProposalSelection

variable [ConsensusInputConfig] [ConsensusValSerial]

def EstimatesWithin (s : Node) : Prop :=
  ∀ owner round bit, (ballotTag owner round .estimate, ballotPayload (some bit)) ∈ s.outgoing →
    ∃ i, s.instances.lookup owner = some i ∧ round ≤ i.round

/-- Every queued ballot belongs to an instance that has reached its round. -/
def BallotsWithin (s : Node) : Prop :=
  ∀ owner round phase vote, (ballotTag owner round phase, ballotPayload vote) ∈ s.outgoing →
    ∃ i, s.instances.lookup owner = some i ∧ round ≤ i.round

private theorem append_within {t s : Node} {owner round : ℕ} {phase : Phase} {vote : Option Bool}
    (old : BallotsWithin s) (outbox : t.outgoing = s.outgoing) (rounded : RoundsGrow s t)
    (latest : ∃ i, t.instances.lookup owner = some i ∧ round ≤ i.round) :
    BallotsWithin (t.emit owner round phase vote) := by
  intro owner' round' phase' vote' hm
  rcases List.mem_cons.1 hm with he | he
  · have ht := congrArg (fun entry : ByteString × ByteString => decodeBallotTag entry.1) he
    simp only [decodeBallotTag_ballotTag, Option.some.injEq, Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl, _⟩ := ht
    exact latest
  · rw [outbox] at he
    obtain ⟨i, hi, hr⟩ := old owner' round' phase' vote' he
    obtain ⟨j, hj, hlevel⟩ := rounded owner' i hi
    exact ⟨j, hj, hr.trans hlevel⟩

private theorem unchanged_within {s t : Node} (old : BallotsWithin s)
    (outbox : t.outgoing = s.outgoing) (rounded : RoundsGrow s t) :
    BallotsWithin t := by
  intro owner round phase vote hm
  rw [outbox] at hm
  obtain ⟨i, hi, hr⟩ := old owner round phase vote hm
  obtain ⟨j, hj, hlevel⟩ := rounded owner i hi
  exact ⟨j, hj, hr.trans hlevel⟩

private theorem close_within {s : Node} {owner : ℕ} {i : BinaryInstance} {b decided : Bool}
    (old : BallotsWithin s) (grow : RoundsGrow s (s.closeRound owner i b decided)) :
    BallotsWithin (s.closeRound owner i b decided) := by
  let result := if decided then i.decision.or (some (i.round, b)) else i.decision
  let finished := s.putInstance owner { i with stage := .finished }
  let next := s.putInstance owner ⟨i.round + 1, .collectEstimates, result⟩
  change RoundsGrow s
    (if result.any (fun verdict => decide (verdict.1 < i.round)) then finished
      else next.emit owner (i.round + 1) .estimate (some b)) at grow
  change BallotsWithin
    (if result.any (fun verdict => decide (verdict.1 < i.round)) then finished
      else next.emit owner (i.round + 1) .estimate (some b))
  by_cases h : result.any (fun verdict => decide (verdict.1 < i.round)) = true
  · simp only [if_pos h] at grow ⊢
    exact unchanged_within old rfl grow
  · simp only [if_neg h] at grow ⊢
    refine append_within (t := next) old rfl grow ?_
    exact ⟨⟨i.round + 1, .collectEstimates, result⟩, by simp [next, Node.putInstance], Nat.le_refl _⟩

private theorem visit_within {s : Node} {committee : List ℕ} {f owner : ℕ}
    (old : BallotsWithin s) {e : Node × ℚ}
    (he : e ∈ (s.advanceOwner committee f owner).outcomes)
    (grown : RoundsGrow s e.1) : BallotsWithin e.1 := by
  unfold Node.advanceOwner at he
  split at he
  · split at he
    · cases List.mem_singleton.1 he
      refine append_within old rfl grown ?_
      exact ⟨{}, by simp [Node.putInstance], Nat.le_refl _⟩
    · cases List.mem_singleton.1 he
      exact old
  · rename_i i hi
    dsimp only at he
    split at he
    · cases List.mem_singleton.1 he
      exact old
    · rename_i phase vote h
      cases List.mem_singleton.1 he
      let record : BinaryInstance := { i with
        stage := if phase == .preference then .collectPreferences else .collectFinalVotes }
      refine append_within (t := s.putInstance owner record) old rfl grown ?_
      exact ⟨record, by simp [Node.putInstance], Nat.le_refl _⟩
    · cases List.mem_singleton.1 he
      exact close_within old grown
    · cases List.mem_singleton.1 he
      exact close_within old grown
    · rcases List.mem_cons.1 he with h | h
      · cases h
        exact close_within old grown
      · cases List.mem_singleton.1 h
        exact close_within old grown

private theorem recover_within {s : Node} {committee : List ℕ} {f owner : ℕ}
    (old : BallotsWithin s) {e : Node × ℚ}
    (he : e ∈ (s.recoverOrAdvance committee f owner).outcomes)
    (grown : RoundsGrow s e.1) : BallotsWithin e.1 := by
  unfold Node.recoverOrAdvance at he
  dsimp only at he
  split at he
  · exact visit_within old he grown
  · split at he
    · exact visit_within old he grown
    · split at he
      · cases List.mem_singleton.1 he
        exact close_within old grown
      · cases List.mem_singleton.1 he
        exact close_within old grown
      · rcases List.mem_cons.1 he with h | h
        · cases h
          exact close_within old grown
        · cases List.mem_singleton.1 h
          exact close_within old grown
      · exact visit_within old he grown

theorem BallotsWithin.advance {s : Node} {committee : List ℕ} {f : ℕ}
    (old : BallotsWithin s) {e : Node × ℚ}
    (he : e ∈ (s.advance committee f).outcomes) : BallotsWithin e.1 := by
  have grow := Node.advance_rounds he
  unfold Node.advance at he
  dsimp only at he
  split at he
  · exact recover_within (s := { s with cursor := s.cursor + 1 }) old he grow
  · cases List.mem_singleton.1 he
    exact old

section Trace

open Semantics

variable [ConsensusParticipant] [ConsensusParticipantIsByz] [AsksConfig]

attribute [local instance_reducible] withReliableBroadcast

private abbrev J (f : ℕ) := withReliableBroadcast f

private theorem base_levels {f : ℕ} {s : (J f).base.State} {D : Dist (J f).base.State}
    {e : (J f).base.State × ℚ} (h : (J f).base.LocalProbStep s D) (he : e ∈ D)
    (old : ∀ n, BallotsWithin ((J f).base.node s n)) (n : ℕ) :
    BallotsWithin ((J f).base.node e.1 n) := by
  cases h with
  | @deliver actor msg _ _ _ _ =>
    rw [List.mem_singleton.1 he, MvaImpl.node_doDeliver]
    split
    · change BallotsWithin (((J f).base.node s actor).receiveProgress _ msg)
      intro owner round phase vote hm
      rw [receiveProgress_outgoing] at hm
      rw [receiveProgress_instances]
      exact old actor owner round phase vote hm
    · exact old n
  | localStep =>
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
    rw [MvaImpl.node_doLocalStep]
    split
    · exact (old _).advance hu
    · exact old n
  | asksAdversary =>
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 he
    exact old n
  | _ =>
    rw [List.mem_singleton.1 he]
    first
    | exact old n
    | simp only [MvaImpl.node_doSend, MvaImpl.node_doAsksActivate, MvaImpl.node_doAsksDeal,
        MvaImpl.node_doAsksReconstruct, MvaImpl.node_doAsksCallEval, MvaImpl.node_doCrhCallEval,
        MvaImpl.node_doAsksDelivDeal, MvaImpl.node_doAsksDelivEval, MvaImpl.node_doCrhDelivEval]
      split <;> exact old _

theorem reachable_ballot_levels (f : ℕ) {s : (J f).State} (h : (J f).sem.ValidState s) (n : ℕ) :
    BallotsWithin ((J f).node s n) := by
  induction h generalizing n with
  | init => intro owner round phase vote hm; cases hm
  | @step st next _ hs ih =>
    cases hs with
    | addValidVote =>
      rw [MvaImplWithRBC.doAddValidVote]
      change BallotsWithin ((J f).base.node ((J f).base.doAddValidVote _ _ st.1) n)
      rw [MvaImpl.node_doAddValidVote]
      split <;> exact ih _
    | propose =>
      rw [MvaImplWithRBC.doPropose]
      change BallotsWithin ((J f).base.node ((J f).base.doPropose _ _ st.1) n)
      rw [MvaImpl.node_doPropose]
      split <;> exact ih _
    | «return» =>
      rw [MvaImplWithRBC.doReturn]
      change BallotsWithin ((J f).base.node ((J f).base.doReturn _ st.1) n)
      rw [MvaImpl.node_doReturn]
      split <;> exact ih _
    | ofLocal hl he =>
      cases hl with
      | base hb =>
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
        exact base_levels hb hu ih n
      | rbcActivate _ _ =>
        rw [List.mem_singleton.1 he, MvaImplWithRBC.node_doRbcActivate]
        split <;> exact ih _
      | rbcBroadcast _ _ =>
        rw [List.mem_singleton.1 he, MvaImplWithRBC.node_doRbcBroadcast]
        split <;> exact ih _
      | @rbcDeliver actor id payload _ _ _ _ _ =>
        rw [List.mem_singleton.1 he, MvaImplWithRBC.node_doRbcDeliver]
        split
        · change BallotsWithin (((J f).node st actor).deliver _ id payload)
          intro owner round phase vote hm
          rw [deliver_outgoing] at hm
          rw [deliver_instances]
          exact ih actor owner round phase vote hm
        · exact ih n
      | rbcAdversary _ =>
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 he
        exact ih n

theorem reachable_estimate_levels (f : ℕ) {s : (J f).State} (h : (J f).sem.ValidState s) (n : ℕ) :
    EstimatesWithin ((J f).node s n) :=
  fun owner round bit hm => reachable_ballot_levels f h n owner round .estimate (some bit) hm

end Trace

end ConsensusCandidate.ProposalSelection
