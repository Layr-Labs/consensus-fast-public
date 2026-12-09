import ConsensusCandidate.ProposalSelection.RecoveryEvidence
import ConsensusCandidate.ProposalSelection.StickySelection

namespace ConsensusCandidate.ProposalSelection

/-- The only ways to enter a subsequent round are to carry a certified bit or
sample after finishing the previous round. -/
inductive Carries : Action → Bool → Prop
  | decided (bit : Bool) : Carries (.decide bit) bit
  | adopted (bit : Bool) : Carries (.adopt bit) bit
  | sampled (bit : Bool) : Carries .sample bit

/-- A post-initial estimate has a prior finishing view backed by the RBC history. -/
def EstimateWitness (broadcast : RbcId → Option ByteString) (f owner round : ℕ) (bit : Bool) : Prop :=
  let committee := List.range (3 * f + 1)
  ∃ votes, RoundObservation broadcast owner round votes ∧
    Carries (finishAction committee f (votes.eligibleFinalVotes committee f)) bit

variable [ConsensusInputConfig] [ConsensusValSerial]

/-- A finishing estimate can record a decision only if its author has a verdict.
  The verdict is retained as the author progresses through subsequent rounds. -/
def EstimateStepWitness (broadcast : RbcId → Option ByteString) (f owner round : ℕ)
    (bit : Bool) (s : Node) : Prop :=
  let committee := List.range (3 * f + 1)
  ∃ votes, RoundObservation broadcast owner round votes ∧
    Carries (finishAction committee f (votes.eligibleFinalVotes committee f)) bit ∧
    (finishAction committee f (votes.eligibleFinalVotes committee f) = .decide bit →
      ∃ v, s.recordedVerdict owner = some v)

def EstimatesJustified (broadcast : RbcId → Option ByteString) (f : ℕ) (s : Node) : Prop :=
  ∀ owner round bit, (ballotTag owner (round + 1) .estimate, ballotPayload (some bit)) ∈ s.outgoing →
    EstimateStepWitness broadcast f owner round bit s

theorem EstimateStepWitness.witness {broadcast : RbcId → Option ByteString} {f owner round : ℕ}
    {bit : Bool} {s : Node} (h : EstimateStepWitness broadcast f owner round bit s) :
    EstimateWitness broadcast f owner round bit := by
  obtain ⟨votes, obs, carries, _⟩ := h
  exact ⟨votes, obs, carries⟩

theorem EstimateWitness.extend {old new : RbcId → Option ByteString} {f owner round : ℕ}
    {bit : Bool} (h : EstimateWitness old f owner round bit)
    (mono : ∀ i payload, old i = some payload → new i = some payload) :
    EstimateWitness new f owner round bit := by
  obtain ⟨votes, hobs, hcarry⟩ := h
  refine ⟨votes, ⟨?_, ?_, ?_⟩, hcarry⟩
  · exact fun n v hv => mono _ _ (hobs.estimates n v hv)
  · exact fun n v hv => mono _ _ (hobs.preferences n v hv)
  · exact fun n v hv => mono _ _ (hobs.finalVotes n v hv)

private theorem EstimatesJustified.extend {old new : RbcId → Option ByteString} {f : ℕ} {s : Node}
    (h : EstimatesJustified old f s) (mono : ∀ i payload, old i = some payload → new i = some payload) :
    EstimatesJustified new f s := by
  intro owner round bit hm
  obtain ⟨votes, obs, carries, verdict⟩ := h owner round bit hm
  exact ⟨votes, ⟨fun n v hv => mono _ _ (obs.estimates n v hv),
    fun n v hv => mono _ _ (obs.preferences n v hv),
    fun n v hv => mono _ _ (obs.finalVotes n v hv)⟩, carries, verdict⟩

private theorem EstimateStepWitness.preserve {broadcast : RbcId → Option ByteString}
    {f owner round : ℕ} {bit : Bool} {s t : Node}
    (h : EstimateStepWitness broadcast f owner round bit s)
    (move : ChoicesGrow s t) : EstimateStepWitness broadcast f owner round bit t := by
  obtain ⟨votes, obs, carries, verdict⟩ := h
  exact ⟨votes, obs, carries, fun hv => by
    obtain ⟨v, hv'⟩ := verdict hv
    exact ⟨v, move.record owner v hv'⟩⟩

private theorem EstimatesJustified.emit {broadcast : RbcId → Option ByteString} {f : ℕ}
    {s t : Node} {owner round : ℕ} {phase : Phase} {vote : Option Bool}
    (old : EstimatesJustified broadcast f s) (outbox : t.outgoing = s.outgoing)
    (move : ChoicesGrow s (t.emit owner round phase vote))
    (fresh : ∀ r b, round = r + 1 → phase = .estimate → vote = some b →
      EstimateStepWitness broadcast f owner r b (t.emit owner round phase vote)) :
    EstimatesJustified broadcast f (t.emit owner round phase vote) := by
  intro owner' round' bit h
  rcases List.mem_cons.1 h with heq | hp
  · have htag := congrArg (fun e : ByteString × ByteString => decodeBallotTag e.1) heq
    have hbody := congrArg (fun e : ByteString × ByteString => decodeBallotPayload e.2) heq
    simp only [decodeBallotTag_ballotTag, decodeBallotPayload_ballotPayload, Option.some.injEq,
      Prod.mk.injEq] at htag hbody
    obtain ⟨rfl, hr, hp⟩ := htag
    exact fresh round' bit hr.symm hp.symm hbody.symm
  · exact (old owner' round' bit (outbox ▸ hp)).preserve move

private theorem EstimatesJustified.close {broadcast : RbcId → Option ByteString} {f : ℕ}
    {s : Node} {owner : ℕ} {state : BinaryInstance} {bit decided : Bool}
    (old : EstimatesJustified broadcast f s) (move : ChoicesGrow s (s.closeRound owner state bit decided))
    {votes : RoundVotes} (obs : RoundObservation broadcast owner state.round votes)
    (carry : Carries (finishAction (List.range (3 * f + 1)) f
      (votes.eligibleFinalVotes (List.range (3 * f + 1)) f)) bit)
    (decides : finishAction (List.range (3 * f + 1)) f
      (votes.eligibleFinalVotes (List.range (3 * f + 1)) f) = .decide bit → decided = true) :
    EstimatesJustified broadcast f (s.closeRound owner state bit decided) := by
  unfold Node.closeRound at move ⊢
  dsimp only at move ⊢
  let result := if decided then state.decision.or (some (state.round, bit)) else state.decision
  let next := (s.putInstance owner ⟨state.round + 1, .collectEstimates, result⟩).emit
    owner (state.round + 1) .estimate (some bit)
  change ChoicesGrow s (if result.any (fun verdict => decide (verdict.1 < state.round)) then
    s.putInstance owner { state with stage := .finished } else next) at move
  change EstimatesJustified broadcast f
    (if result.any (fun verdict => decide (verdict.1 < state.round)) then
      s.putInstance owner { state with stage := .finished } else next)
  by_cases done : result.any (fun verdict => decide (verdict.1 < state.round)) = true
  · simp only [if_pos done] at move ⊢
    exact fun o r b h => (old o r b h).preserve move
  · simp only [if_neg done] at move ⊢
    apply EstimatesJustified.emit (t := s.putInstance owner ⟨state.round + 1, .collectEstimates, result⟩) old rfl move
    intro r b hr _ hb
    have heq : state.round = r := by omega
    cases heq
    cases hb
    refine ⟨votes, obs, carry, ?_⟩
    intro hdecide
    have h := decides hdecide
    have recorded : next.recordedVerdict owner = result := by
      change ((s.putInstance owner ⟨state.round + 1, .collectEstimates, result⟩).instances.lookup owner).bind
        BinaryInstance.decision = result
      rw [lookup_instance_parts, if_pos rfl]
      rfl
    rw [recorded]
    cases hs : result with
    | none => simp [result, h] at hs
    | some verdict => exact ⟨verdict, rfl⟩

theorem no_estimate_returned {committee : List ℕ} {f : ℕ} {stage : Stage} {votes : RoundVotes}
    {vote : Option Bool} : roundAction committee f stage votes ≠ .broadcast .estimate vote := by
  intro h
  cases stage <;> simp only [roundAction, finishAction] at h
  · split_ifs at h <;> cases h
  · split_ifs at h <;> cases h
  · split_ifs at h <;> cases h
  · contradiction


private theorem round_snapshot {broadcast : RbcId → Option ByteString} {s : Node}
    (obs : NodeObservation broadcast s) (owner round : ℕ) :
    RoundObservation broadcast owner round ((s.inbox.lookup (owner, round)).getD {}) := by
  cases h : s.inbox.lookup (owner, round) with
  | none => simpa [h] using RoundObservation.empty broadcast owner round
  | some votes =>
    obtain ⟨before, after, heq, _⟩ := List.lookup_eq_some_iff.1 h
    have hmem : ((owner, round), votes) ∈ s.inbox := by simp [heq]
    simpa [h] using obs.rounds owner round votes hmem

private theorem round_finish_only {committee : List ℕ} {f : ℕ} {stage : Stage} {votes : RoundVotes}
    {a : Action} {bit : Bool} (h : roundAction committee f stage votes = a) (hc : Carries a bit) :
    Carries (finishAction committee f (votes.eligibleFinalVotes committee f)) bit := by
  cases hc <;> cases stage <;> simp only [roundAction] at h
  all_goals first | contradiction | (split_ifs at h <;> contradiction) | (rw [h]; constructor)

private theorem round_finishing_action {committee : List ℕ} {f : ℕ} {stage : Stage}
    {votes : RoundVotes} {a : Action} (h : roundAction committee f stage votes = a)
    (finish : a ≠ .wait ∧ ∀ phase vote, a ≠ .broadcast phase vote) :
    finishAction committee f (votes.eligibleFinalVotes committee f) = a := by
  cases stage <;> simp only [roundAction] at h
  · split_ifs at h <;> subst a <;> first | exact (finish.1 rfl).elim | exact (finish.2 _ _ rfl).elim
  · split_ifs at h <;> subst a <;> first | exact (finish.1 rfl).elim | exact (finish.2 _ _ rfl).elim
  · exact h
  · exact (finish.1 h.symm).elim

private theorem EstimatesJustified.advanceOwner {broadcast : RbcId → Option ByteString}
    {f owner : ℕ} {s : Node} {e : Node × ℚ} (old : EstimatesJustified broadcast f s)
    (obs : NodeObservation broadcast s)
    (step : e ∈ (s.advanceOwner (List.range (3 * f + 1)) f owner).outcomes) :
    EstimatesJustified broadcast f e.1 := by
  have move := ChoicesGrow.ordinary _ _ _ _ step
  unfold Node.advanceOwner at step
  split at step
  · split at step
    · cases List.mem_singleton.1 step
      exact EstimatesJustified.emit old rfl move (by intro r b hr; omega)
    · cases List.mem_singleton.1 step
      exact old
  · rename_i current hcurrent
    dsimp only at step
    split at step
    · cases List.mem_singleton.1 step
      exact old
    · rename_i phase vote haction
      cases List.mem_singleton.1 step
      refine EstimatesJustified.emit old rfl move ?_
      intro r b _ hp _
      subst phase
      exact (no_estimate_returned haction).elim
    · rename_i bit haction
      cases List.mem_singleton.1 step
      exact old.close move (round_snapshot obs owner current.round)
        (round_finish_only haction (.decided bit)) (fun _ => rfl)
    · rename_i bit haction
      cases List.mem_singleton.1 step
      exact old.close move (round_snapshot obs owner current.round)
        (round_finish_only haction (.adopted bit))
        (by rw [round_finishing_action haction (by constructor <;> simp)]; intro h; cases h)
    · rename_i haction
      rcases List.mem_cons.1 step with hs | hs
      · cases hs
        exact old.close move (round_snapshot obs owner current.round)
          (round_finish_only haction (.sampled false))
          (by rw [round_finishing_action haction (by constructor <;> simp)]; intro h; cases h)
      · cases List.mem_singleton.1 hs
        exact old.close move (round_snapshot obs owner current.round)
          (round_finish_only haction (.sampled true))
          (by rw [round_finishing_action haction (by constructor <;> simp)]; intro h; cases h)

private theorem EstimatesJustified.recoverOrAdvance {broadcast : RbcId → Option ByteString}
    {f owner : ℕ} {s : Node} {e : Node × ℚ} (old : EstimatesJustified broadcast f s)
    (obs : NodeObservation broadcast s)
    (step : e ∈ (s.recoverOrAdvance (List.range (3 * f + 1)) f owner).outcomes) :
    EstimatesJustified broadcast f e.1 := by
  have move := ChoicesGrow.recovering _ _ _ _ step
  unfold Node.recoverOrAdvance at step
  dsimp only at step
  split at step
  · exact old.advanceOwner obs step
  · rename_i current hlookup
    split at step
    · exact old.advanceOwner obs step
    · split at step
      · rename_i round bit hr
        obtain ⟨_, votes, hm, hv⟩ := recovery_evidence hr
        cases List.mem_singleton.1 step
        exact old.close move (obs.rounds owner round votes hm)
          (hv ▸ Carries.decided bit) (fun _ => rfl)
      · rename_i round bit hr
        obtain ⟨_, votes, hm, hv⟩ := recovery_evidence hr
        cases List.mem_singleton.1 step
        exact old.close move (obs.rounds owner round votes hm) (hv ▸ Carries.adopted bit)
          (by rw [hv]; intro h; cases h)
      · rename_i round hr
        obtain ⟨_, votes, hm, hv⟩ := recovery_evidence hr
        rcases List.mem_cons.1 step with hs | hs
        · cases hs
          exact old.close move (obs.rounds owner round votes hm) (hv ▸ Carries.sampled false)
            (by rw [hv]; intro h; cases h)
        · cases List.mem_singleton.1 hs
          exact old.close move (obs.rounds owner round votes hm) (hv ▸ Carries.sampled true)
            (by rw [hv]; intro h; cases h)
      · exact old.advanceOwner obs step

theorem EstimatesJustified.advance {broadcast : RbcId → Option ByteString} {f : ℕ} {s : Node}
    {e : Node × ℚ} (old : EstimatesJustified broadcast f s) (obs : NodeObservation broadcast s)
    (step : e ∈ (s.advance (List.range (3 * f + 1)) f).outcomes) :
    EstimatesJustified broadcast f e.1 := by
  unfold Node.advance at step
  dsimp only at step
  split at step
  · exact EstimatesJustified.recoverOrAdvance (s := { s with cursor := s.cursor + 1 }) old
      ⟨obs.proposals, obs.rounds⟩ step
  · cases List.mem_singleton.1 step
    exact old

section Trace

open Semantics

attribute [local instance_reducible] withReliableBroadcast

variable [ConsensusParticipant] [ConsensusParticipantIsByz] [AsksConfig]

theorem receiveProgress_outgoing (committee : List ℕ) (msg : Message) (s : Node) :
    (s.receiveProgress committee msg).outgoing = s.outgoing := by
  unfold Node.receiveProgress
  split
  · rfl
  · split <;> rfl

theorem deliver_outgoing (committee : List ℕ) (id : RbcId) (payload : ByteString) (s : Node) :
    (s.deliver committee id payload).outgoing = s.outgoing := by
  unfold Node.deliver
  split
  · rfl
  · split
    · split <;> rfl
    · split
      · split <;> rfl
      · rfl

private theorem base_estimates_step {f : ℕ} {broadcast : RbcId → Option ByteString}
    {st : (withReliableBroadcast f).base.State} {d : Dist (withReliableBroadcast f).base.State}
    {e : (withReliableBroadcast f).base.State × ℚ}
    (h : (withReliableBroadcast f).base.LocalProbStep st d) (he : e ∈ d)
    (old : ∀ n, EstimatesJustified broadcast f ((withReliableBroadcast f).base.node st n))
    (observed : ∀ n, NodeObservation broadcast ((withReliableBroadcast f).base.node st n))
    (n : ℕ) : EstimatesJustified broadcast f ((withReliableBroadcast f).base.node e.1 n) := by
  cases h with
  | @deliver nid msg _ _ _ _ =>
    rw [List.mem_singleton.1 he, MvaImpl.node_doDeliver]
    split
    · change EstimatesJustified broadcast f (((withReliableBroadcast f).base.node st nid).receiveProgress _ msg)
      intro owner round bit hm
      rw [receiveProgress_outgoing] at hm
      exact (old nid owner round bit hm).preserve (ChoicesGrow.receiveProgress _ _ _)
    · exact old n
  | localStep =>
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
    rw [MvaImpl.node_doLocalStep]
    split
    · exact (old _).advance (observed _) hu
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

theorem reachable_delivered_estimate_steps (f : ℕ) {st : (withReliableBroadcast f).State}
    (reachable : (withReliableBroadcast f).sem.ValidState st) (n : ℕ) :
    EstimatesJustified (deliveredValue st.2) f ((withReliableBroadcast f).node st n) := by
  induction reachable generalizing n with
  | init =>
    intro owner round bit hm
    cases hm
  | @step prior next hprior step ih =>
    cases step with
    | addValidVote =>
      rw [MvaImplWithRBC.doAddValidVote]
      change EstimatesJustified (deliveredValue prior.2) f
        ((withReliableBroadcast f).base.node ((withReliableBroadcast f).base.doAddValidVote _ _ prior.1) n)
      rw [MvaImpl.node_doAddValidVote]
      split <;> exact ih _
    | propose =>
      rw [MvaImplWithRBC.doPropose]
      change EstimatesJustified (deliveredValue prior.2) f
        ((withReliableBroadcast f).base.node ((withReliableBroadcast f).base.doPropose _ _ prior.1) n)
      rw [MvaImpl.node_doPropose]
      split <;> exact ih _
    | «return» =>
      rw [MvaImplWithRBC.doReturn]
      change EstimatesJustified (deliveredValue prior.2) f
        ((withReliableBroadcast f).base.node ((withReliableBroadcast f).base.doReturn _ prior.1) n)
      rw [MvaImpl.node_doReturn]
      split <;> exact ih _
    | ofLocal hlocal he =>
      cases hlocal with
      | base hb =>
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
        exact base_estimates_step hb hu ih (reachable_delivered_observation f hprior) n
      | rbcActivate hp hh =>
        rw [List.mem_singleton.1 he]
        refine EstimatesJustified.extend ?_ (deliveredValue_mono (RbcState.activateAll_reachable hp hh _ _))
        rw [MvaImplWithRBC.node_doRbcActivate]
        split <;> exact ih _
      | rbcBroadcast hp hh =>
        rw [List.mem_singleton.1 he]
        refine EstimatesJustified.extend ?_ (deliveredValue_mono (RbcState.broadcastAll_reachable hp hh _ _))
        rw [MvaImplWithRBC.node_doRbcBroadcast]
        split <;> exact ih _
      | @rbcDeliver nid id v _ hp hh ha hw =>
        rw [List.mem_singleton.1 he]
        refine EstimatesJustified.extend ?_ (deliveredValue_mono
          (Relation.ReflTransGen.single (.deliver hp hh ha (by simp [hw]))))
        rw [MvaImplWithRBC.node_doRbcDeliver]
        split
        · change EstimatesJustified (deliveredValue prior.2) f
            (((withReliableBroadcast f).node prior nid).deliver (List.range (3 * f + 1)) id v)
          intro owner round bit hm
          rw [deliver_outgoing] at hm
          exact (ih nid owner round bit hm).preserve (ChoicesGrow.deliver _ _ _ _)
        · exact ih n
      | rbcAdversary hb =>
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
        exact (ih n).extend (deliveredValue_mono (rbcProbLSem.transition_reachable _ _ hb _ hu))
theorem reachable_delivered_estimates_justified (f : ℕ) {st : (withReliableBroadcast f).State}
    (reachable : (withReliableBroadcast f).sem.ValidState st) (n owner round : ℕ) (bit : Bool)
    (authored : (ballotTag owner (round + 1) .estimate, ballotPayload (some bit)) ∈
      ((withReliableBroadcast f).node st n).outgoing) :
    EstimateWitness (deliveredValue st.2) f owner round bit :=
  (reachable_delivered_estimate_steps f reachable n owner round bit authored).witness

theorem reachable_estimates_justified (f : ℕ) {st : (withReliableBroadcast f).State}
    (reachable : (withReliableBroadcast f).sem.ValidState st) (n owner round : ℕ) (bit : Bool)
    (authored : (ballotTag owner (round + 1) .estimate, ballotPayload (some bit)) ∈
      ((withReliableBroadcast f).node st n).outgoing) : EstimateWitness st.2.valueOf f owner round bit :=
  (reachable_delivered_estimates_justified f reachable n owner round bit authored).extend
    (fun _ _ h => (deliveredValue_source h).2)

end Trace

end ConsensusCandidate.ProposalSelection
