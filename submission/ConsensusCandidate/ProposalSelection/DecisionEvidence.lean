import ConsensusCandidate.ProposalSelection.BroadcastEvidence
import ConsensusCandidate.ProposalSelection.RecoveryEvidence

namespace ConsensusCandidate.ProposalSelection

open Semantics

/-- A binary decision has a retained logical witness, reconstructed from the
reachable state rather than stored in the executable node. -/
def DecisionWitness (broadcast : RbcId → Option ByteString) (f owner round : ℕ) (bit : Bool) : Prop :=
  let committee := List.range (3 * f + 1)
  ∃ votes : RoundVotes, RoundObservation broadcast owner round votes ∧
    hasQuorum f (voters committee (votes.eligibleFinalVotes committee f) (· == some bit)) = true

variable [ConsensusInputConfig]

def DecisionsJustified (broadcast : RbcId → Option ByteString) (f : ℕ) (s : Node) : Prop :=
  ∀ owner current round bit, s.instances.lookup owner = some current →
    current.decision = some (round, bit) → round < current.round ∧ DecisionWitness broadcast f owner round bit

private theorem lookup_filter_other {α : Type} (entries : List (ℕ × α)) {owner other : ℕ}
    (hne : other ≠ owner) : (entries.filter (·.1 != owner)).lookup other = entries.lookup other := by
  induction entries with
  | nil => rfl
  | cons entry entries ih =>
    obtain ⟨key, value⟩ := entry
    by_cases hk : key = owner
    · subst key
      have hb : (other == owner) = false := beq_eq_false_iff_ne.2 hne
      simp [List.filter_cons, List.lookup_cons, hb, ih]
    · simp [List.filter_cons, List.lookup_cons, hk, ih]

private theorem putInstance_self (s : Node) (owner : ℕ) (state : BinaryInstance) :
    (s.putInstance owner state).instances.lookup owner = some state := by
  simp [Node.putInstance]

private theorem putInstance_other (s : Node) (owner other : ℕ) (state : BinaryInstance)
    (hne : other ≠ owner) :
    (s.putInstance owner state).instances.lookup other = s.instances.lookup other := by
  have hb : (other == owner) = false := beq_eq_false_iff_ne.2 hne
  simp [Node.putInstance, List.lookup_cons, hb, lookup_filter_other _ hne]

private theorem DecisionsJustified.put {broadcast : RbcId → Option ByteString} {f : ℕ}
    {s : Node} (old : DecisionsJustified broadcast f s) {owner : ℕ} {state : BinaryInstance}
    (hnew : ∀ r b, state.decision = some (r, b) → r < state.round ∧ DecisionWitness broadcast f owner r b) :
    DecisionsJustified broadcast f (s.putInstance owner state) := by
  intro other state' round bit hlookup hdecision
  by_cases heq : other = owner
  · subst other
    rw [putInstance_self] at hlookup
    cases hlookup
    exact hnew round bit hdecision
  · rw [putInstance_other _ _ _ _ heq] at hlookup
    exact old other state' round bit hlookup hdecision

private theorem DecisionsJustified.close {broadcast : RbcId → Option ByteString} {f : ℕ}
    {s : Node} {owner round : ℕ} {state : BinaryInstance} {bit decided : Bool}
    (old : DecisionsJustified broadcast f s) (hlookup : s.instances.lookup owner = some state)
    (level : state.round ≤ round)
    (hnew : decided = true → DecisionWitness broadcast f owner round bit) :
    DecisionsJustified broadcast f (s.closeRound owner { state with round } bit decided) := by
  unfold Node.closeRound
  let result := if decided then state.decision.or (some (round, bit)) else state.decision
  have hresult : ∀ r bit', result = some (r, bit') → r < round + 1 ∧ DecisionWitness broadcast f owner r bit' := by
    intro r bit' hs
    cases decided with
    | false =>
      obtain ⟨hr, hw⟩ := old owner state r bit' hlookup hs
      exact ⟨by omega, hw⟩
    | true =>
      cases hold : state.decision with
      | none =>
        have heq : some (round, bit) = some (r, bit') := by simpa [result, hold] using hs
        cases heq
        exact ⟨Nat.lt_succ_self _, hnew rfl⟩
      | some previous =>
        have hd : state.decision = some (r, bit') := by simpa [result, hold] using hs
        obtain ⟨hr, hw⟩ := old owner state r bit' hlookup hd
        exact ⟨by omega, hw⟩
  change DecisionsJustified broadcast f
    (if result.any (fun verdict => decide (verdict.1 < round)) then
      s.putInstance owner { state with round, stage := .finished }
    else (s.putInstance owner ⟨round + 1, .collectEstimates, result⟩).emit
      owner (round + 1) .estimate (some bit))
  split
  · apply old.put
    intro r b hb
    obtain ⟨hr, hw⟩ := old owner state r b hlookup hb
    exact ⟨hr.trans_le level, hw⟩
  · exact old.put hresult

private theorem decision_quorum {committee : List ℕ} {f : ℕ} {votes : RoundVotes}
    {stage : Stage} {bit : Bool} (h : roundAction committee f stage votes = .decide bit) :
    hasQuorum f (voters committee (votes.eligibleFinalVotes committee f) (· == some bit)) = true := by
  cases stage <;> simp only [roundAction, finishAction] at h
  · split_ifs at h <;> contradiction
  · split_ifs at h <;> contradiction
  · split_ifs at h
    all_goals first | contradiction | (cases h; assumption)
  · contradiction

variable [ConsensusValSerial]

private theorem NodeObservation.observedRound {broadcast : RbcId → Option ByteString} {s : Node}
    (old : NodeObservation broadcast s) (owner round : ℕ) :
    RoundObservation broadcast owner round ((s.inbox.lookup (owner, round)).getD {}) := by
  cases h : s.inbox.lookup (owner, round) with
  | none => simpa [h] using RoundObservation.empty broadcast owner round
  | some votes =>
    obtain ⟨before, after, heq, _⟩ := List.lookup_eq_some_iff.1 h
    have hmem : ((owner, round), votes) ∈ s.inbox := by simp [heq]
    simpa [h] using old.rounds owner round votes hmem

private theorem DecisionsJustified.advanceOwner {broadcast : RbcId → Option ByteString}
    {f owner : ℕ} {s : Node} {e : Node × ℚ} (old : DecisionsJustified broadcast f s)
    (observed : NodeObservation broadcast s)
    (step : e ∈ (s.advanceOwner (List.range (3 * f + 1)) f owner).outcomes) :
    DecisionsJustified broadcast f e.1 := by
  unfold Node.advanceOwner at step
  split at step
  · split at step
    · cases List.mem_singleton.1 step
      exact old.put (by intro r b h; cases h)
    · cases List.mem_singleton.1 step
      exact old
  · rename_i current hlookup
    try dsimp only at step
    split at step
    · cases List.mem_singleton.1 step
      exact old
    · cases List.mem_singleton.1 step
      exact old.put (fun r b h => old owner current r b hlookup h)
    · rename_i bit haction
      cases List.mem_singleton.1 step
      exact old.close (decided := true) hlookup (Nat.le_refl _) (fun _ => ⟨_,
        observed.observedRound owner current.round, decision_quorum haction⟩)
    · cases List.mem_singleton.1 step
      exact old.close (decided := false) hlookup (Nat.le_refl _) (by intro h; cases h)
    · rcases List.mem_cons.1 step with hs | hs
      · cases hs
        exact old.close (decided := false) hlookup (Nat.le_refl _) (by intro h; cases h)
      · cases List.mem_singleton.1 hs
        exact old.close (decided := false) hlookup (Nat.le_refl _) (by intro h; cases h)

private theorem DecisionsJustified.recoverOrAdvance {broadcast : RbcId → Option ByteString}
    {f owner : ℕ} {s : Node} {e : Node × ℚ} (old : DecisionsJustified broadcast f s)
    (observed : NodeObservation broadcast s)
    (step : e ∈ (s.recoverOrAdvance (List.range (3 * f + 1)) f owner).outcomes) :
    DecisionsJustified broadcast f e.1 := by
  unfold Node.recoverOrAdvance at step
  dsimp only at step
  split at step
  · exact old.advanceOwner observed step
  · rename_i current hlookup
    split at step
    · exact old.advanceOwner observed step
    · split at step
      · rename_i round bit hrecovery
        obtain ⟨hbound, votes, hmem, haction⟩ := recovery_evidence hrecovery
        cases List.mem_singleton.1 step
        exact old.close (decided := true) hlookup hbound (fun _ => ⟨votes,
          observed.rounds owner round votes hmem, decision_quorum (stage := .collectFinalVotes) haction⟩)
      · rename_i round bit hrecovery
        have hbound := (recovery_evidence hrecovery).1
        cases List.mem_singleton.1 step
        exact old.close (decided := false) hlookup hbound (by intro h; cases h)
      · rename_i round hrecovery
        have hbound := (recovery_evidence hrecovery).1
        rcases List.mem_cons.1 step with hs | hs
        · cases hs
          exact old.close (decided := false) hlookup hbound (by intro h; cases h)
        · cases List.mem_singleton.1 hs
          exact old.close (decided := false) hlookup hbound (by intro h; cases h)
      · exact old.advanceOwner observed step

theorem DecisionsJustified.advance {broadcast : RbcId → Option ByteString} {f : ℕ} {s : Node}
    {e : Node × ℚ} (old : DecisionsJustified broadcast f s) (observed : NodeObservation broadcast s)
    (step : e ∈ (s.advance (List.range (3 * f + 1)) f).outcomes) :
    DecisionsJustified broadcast f e.1 := by
  unfold Node.advance at step
  dsimp only at step
  split at step
  · exact DecisionsJustified.recoverOrAdvance (s := { s with cursor := s.cursor + 1 }) old
      ⟨observed.proposals, observed.rounds⟩ step
  · cases List.mem_singleton.1 step
    exact old

theorem DecisionsJustified.extend {old new : RbcId → Option ByteString} {f : ℕ} {s : Node}
    (h : DecisionsJustified old f s) (mono : ∀ i payload, old i = some payload → new i = some payload) :
    DecisionsJustified new f s := by
  intro owner state round bit hlookup hdecision
  obtain ⟨level, votes, hobs, hq⟩ := h owner state round bit hlookup hdecision
  refine ⟨level, votes, ⟨?_, ?_, ?_⟩, hq⟩
  · exact fun n v hn => mono _ _ (hobs.estimates n v hn)
  · exact fun n v hn => mono _ _ (hobs.preferences n v hn)
  · exact fun n v hn => mono _ _ (hobs.finalVotes n v hn)

theorem receiveProgress_instances (committee : List ℕ) (msg : Message) (s : Node) :
    (s.receiveProgress committee msg).instances = s.instances := by
  unfold Node.receiveProgress
  split
  · rfl
  · split <;> rfl

theorem deliver_instances (committee : List ℕ) (id : RbcId) (payload : ByteString) (s : Node) :
    (s.deliver committee id payload).instances = s.instances := by
  unfold Node.deliver
  split
  · rfl
  · split
    · split <;> rfl
    · split
      · split <;> rfl
      · rfl

section Trace

attribute [local instance_reducible] withReliableBroadcast

variable [ConsensusParticipant] [ConsensusParticipantIsByz] [AsksConfig]

private theorem base_decisions_step {f : ℕ} {broadcast : RbcId → Option ByteString}
    {st : (withReliableBroadcast f).base.State} {d : Dist (withReliableBroadcast f).base.State}
    {e : (withReliableBroadcast f).base.State × ℚ}
    (h : (withReliableBroadcast f).base.LocalProbStep st d) (he : e ∈ d)
    (old : ∀ n, DecisionsJustified broadcast f ((withReliableBroadcast f).base.node st n))
    (observed : ∀ n, NodeObservation broadcast ((withReliableBroadcast f).base.node st n))
    (n : ℕ) : DecisionsJustified broadcast f ((withReliableBroadcast f).base.node e.1 n) := by
  cases h with
  | @deliver nid msg _ _ _ _ =>
    rw [List.mem_singleton.1 he, MvaImpl.node_doDeliver]
    split
    · change DecisionsJustified broadcast f (((withReliableBroadcast f).base.node st nid).receiveProgress _ msg)
      intro owner current round bit hlookup hdecision
      rw [receiveProgress_instances] at hlookup
      exact old nid owner current round bit hlookup hdecision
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

/-- Every decision stored by the executable has an eligible final-vote quorum
in the actual reliable-broadcast history of its recorded round. -/
theorem reachable_delivered_decision_levels (f : ℕ) {st : (withReliableBroadcast f).State}
    (reachable : (withReliableBroadcast f).sem.ValidState st) (n : ℕ) :
    DecisionsJustified (deliveredValue st.2) f ((withReliableBroadcast f).node st n) := by
  induction reachable generalizing n with
  | init =>
    intro owner current round bit hlookup _
    cases hlookup
  | @step prior next hprior step ih =>
    cases step with
    | addValidVote =>
      rw [MvaImplWithRBC.doAddValidVote]
      change DecisionsJustified (deliveredValue prior.2) f
        ((withReliableBroadcast f).base.node ((withReliableBroadcast f).base.doAddValidVote _ _ prior.1) n)
      rw [MvaImpl.node_doAddValidVote]
      split <;> exact ih _
    | propose =>
      rw [MvaImplWithRBC.doPropose]
      change DecisionsJustified (deliveredValue prior.2) f
        ((withReliableBroadcast f).base.node ((withReliableBroadcast f).base.doPropose _ _ prior.1) n)
      rw [MvaImpl.node_doPropose]
      split <;> exact ih _
    | «return» =>
      rw [MvaImplWithRBC.doReturn]
      change DecisionsJustified (deliveredValue prior.2) f
        ((withReliableBroadcast f).base.node ((withReliableBroadcast f).base.doReturn _ prior.1) n)
      rw [MvaImpl.node_doReturn]
      split <;> exact ih _
    | ofLocal hlocal he =>
      cases hlocal with
      | base hb =>
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
        exact base_decisions_step hb hu ih (reachable_delivered_observation f hprior) n
      | rbcActivate hp hh =>
        rw [List.mem_singleton.1 he]
        refine DecisionsJustified.extend ?_ (deliveredValue_mono (RbcState.activateAll_reachable hp hh _ _))
        rw [MvaImplWithRBC.node_doRbcActivate]
        split <;> exact ih _
      | rbcBroadcast hp hh =>
        rw [List.mem_singleton.1 he]
        refine DecisionsJustified.extend ?_ (deliveredValue_mono (RbcState.broadcastAll_reachable hp hh _ _))
        rw [MvaImplWithRBC.node_doRbcBroadcast]
        split <;> exact ih _
      | @rbcDeliver nid id v _ hp hh ha hw =>
        rw [List.mem_singleton.1 he]
        refine DecisionsJustified.extend ?_ (deliveredValue_mono
          (Relation.ReflTransGen.single (.deliver hp hh ha (by simp [hw]))))
        rw [MvaImplWithRBC.node_doRbcDeliver]
        split
        · change DecisionsJustified (deliveredValue prior.2) f
            (((withReliableBroadcast f).node prior nid).deliver (List.range (3 * f + 1)) id v)
          intro owner current round bit hlookup hdecision
          rw [deliver_instances] at hlookup
          exact ih nid owner current round bit hlookup hdecision
        · exact ih n
      | rbcAdversary hb =>
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
        exact (ih n).extend (deliveredValue_mono (rbcProbLSem.transition_reachable _ _ hb _ hu))
theorem reachable_delivered_decisions_justified (f : ℕ) {st : (withReliableBroadcast f).State}
    (reachable : (withReliableBroadcast f).sem.ValidState st) (n owner : ℕ) (current : BinaryInstance)
    (round : ℕ) (bit : Bool) (hi : ((withReliableBroadcast f).node st n).instances.lookup owner = some current)
    (hd : current.decision = some (round, bit)) : DecisionWitness (deliveredValue st.2) f owner round bit :=
  (reachable_delivered_decision_levels f reachable n owner current round bit hi hd).2

theorem reachable_decisions_justified (f : ℕ) {st : (withReliableBroadcast f).State}
    (reachable : (withReliableBroadcast f).sem.ValidState st) (n owner : ℕ) (current : BinaryInstance)
    (round : ℕ) (bit : Bool) (hi : ((withReliableBroadcast f).node st n).instances.lookup owner = some current)
    (hd : current.decision = some (round, bit)) : DecisionWitness st.2.valueOf f owner round bit :=
  ((reachable_delivered_decision_levels f reachable n).extend
    (fun _ _ h => (deliveredValue_source h).2) owner current round bit hi hd).2

end Trace

end ConsensusCandidate.ProposalSelection
