import ConsensusCandidate.ProposalSelection.Inbox
import ConsensusCandidate.ProposalSelection.EstimateEvidence
import ConsensusCandidate.ProposalSelection.QuorumReplication

namespace ConsensusCandidate.ProposalSelection

def PreferenceEligible (committee : List ℕ) (f : ℕ) (votes : RoundVotes) (bit : Bool) : Prop :=
  votes.supports committee f bit = true

def FinalEligible (committee : List ℕ) (f : ℕ) (votes : RoundVotes) (vote : Option Bool) : Prop :=
  let prefs := votes.eligiblePreferences committee f
  match vote with
  | some b => hasQuorum f (voters committee prefs (· == b)) = true
  | none => hasQuorum f (voters committee prefs fun _ => true) = true ∧
      (voters committee prefs (· == false)).isEmpty = false ∧
      (voters committee prefs (· == true)).isEmpty = false

theorem preference_emission_eligible {committee : List ℕ} {f : ℕ} {stage : Stage} {votes : RoundVotes}
    {vote : Option Bool}
    (h : roundAction committee f stage votes = .broadcast .preference vote) :
    ∃ bit, vote = some bit ∧ PreferenceEligible committee f votes bit := by
  cases stage <;> simp only [roundAction, finishAction] at h
  · split_ifs at h
    all_goals first | (cases h; exact ⟨_, rfl, by assumption⟩) | contradiction
  · split_ifs at h <;> cases h
  · split_ifs at h <;> cases h
  · contradiction

theorem final_emission_eligible {committee : List ℕ} {f : ℕ} {stage : Stage} {votes : RoundVotes}
    {vote : Option Bool}
    (h : roundAction committee f stage votes = .broadcast .finalVote vote) :
    FinalEligible committee f votes vote := by
  cases stage <;> simp only [roundAction, finishAction] at h
  · split_ifs at h <;> cases h
  · let prefs := votes.eligiblePreferences committee f
    change (if hasQuorum f (voters committee prefs (· == false)) then
      Action.broadcast .finalVote (some false)
      else if hasQuorum f (voters committee prefs (· == true)) then
        Action.broadcast .finalVote (some true)
      else if hasQuorum f (voters committee prefs fun _ => true) then
        Action.broadcast .finalVote none
      else .wait) = .broadcast .finalVote vote at h
    split_ifs at h with h0 h1 hq
    · cases h
      exact h0
    · cases h
      exact h1
    · cases h
      refine ⟨hq, ?_, ?_⟩
      · have small : (voters committee prefs (· == true)).length < 2 * f + 1 := by
          simpa [hasQuorum] using h1
        have total : 2 * f + 1 ≤ (voters committee prefs fun _ => true).length :=
          of_decide_eq_true hq
        have part := binary_voters_partition committee prefs
        have positive : 0 < (voters committee prefs (· == false)).length := by omega
        cases hl : voters committee prefs (· == false) <;> simp_all
      · have small : (voters committee prefs (· == false)).length < 2 * f + 1 := by
          simpa [hasQuorum] using h0
        have total : 2 * f + 1 ≤ (voters committee prefs fun _ => true).length :=
          of_decide_eq_true hq
        have part := binary_voters_partition committee prefs
        have positive : 0 < (voters committee prefs (· == true)).length := by omega
        cases hl : voters committee prefs (· == true) <;> simp_all
  · split_ifs at h <;> cases h
  · contradiction

/-- Positive and abstaining final ballots retain the first view in which their
eligibility was established. The view is available through reliable broadcast. -/
def PhaseWitness (broadcast : RbcId → Option ByteString) (f owner round : ℕ)
    (phase : Phase) (vote : Option Bool) : Prop :=
  let committee := List.range (3 * f + 1)
  ∃ votes, RoundObservation broadcast owner round votes ∧
    match phase with
    | .estimate => vote.isSome = true
    | .preference => ∃ b, vote = some b ∧ PreferenceEligible committee f votes b
    | .finalVote => FinalEligible committee f votes vote

variable [ConsensusInputConfig] [ConsensusValSerial]

def PhaseEvidence (broadcast : RbcId → Option ByteString) (f : ℕ) (s : Node) : Prop :=
  ∀ tag payload, (tag, payload) ∈ s.outgoing →
    ∃ owner round phase vote, tag = ballotTag owner round phase ∧
      payload = ballotPayload vote ∧ PhaseWitness broadcast f owner round phase vote

private theorem PhaseWitness.extend {old new : RbcId → Option ByteString} {f owner round : ℕ}
    {phase : Phase} {vote : Option Bool} (h : PhaseWitness old f owner round phase vote)
    (mono : ∀ id v, old id = some v → new id = some v) :
    PhaseWitness new f owner round phase vote := by
  obtain ⟨votes, obs, hw⟩ := h
  exact ⟨votes, ⟨fun n b h => mono _ _ (obs.estimates n b h),
    fun n b h => mono _ _ (obs.preferences n b h), fun n b h => mono _ _ (obs.finalVotes n b h)⟩, hw⟩

theorem PhaseEvidence.extend {old new : RbcId → Option ByteString} {f : ℕ} {s : Node}
    (h : PhaseEvidence old f s) (mono : ∀ id v, old id = some v → new id = some v) :
    PhaseEvidence new f s := by
  intro tag payload hm
  obtain ⟨owner, round, phase, vote, ht, hp, hw⟩ := h tag payload hm
  exact ⟨owner, round, phase, vote, ht, hp, hw.extend mono⟩

private theorem add_evidence {broadcast : RbcId → Option ByteString} {f owner round : ℕ}
    {s t : Node} {phase : Phase} {vote : Option Bool}
    (old : PhaseEvidence broadcast f s) (ho : t.outgoing = s.outgoing)
    (added : PhaseWitness broadcast f owner round phase vote) :
    PhaseEvidence broadcast f (t.emit owner round phase vote) := by
  intro tag payload hv
  rcases List.mem_cons.1 hv with heq | hp
  · cases heq
    exact ⟨owner, round, phase, vote, rfl, rfl, added⟩
  · exact old tag payload (ho ▸ hp)

private theorem advance_close_evidence {broadcast : RbcId → Option ByteString} {f owner : ℕ}
    {s : Node} {i : BinaryInstance} {bit decided : Bool} (h : PhaseEvidence broadcast f s) :
    PhaseEvidence broadcast f (s.closeRound owner i bit decided) := by
  unfold Node.closeRound
  split <;> dsimp only <;> split
  all_goals first
  | exact h
  | exact add_evidence h rfl ⟨{}, RoundObservation.empty _ _ _, rfl⟩

private theorem visit_evidence {broadcast : RbcId → Option ByteString} {f owner : ℕ}
    {s : Node} {e : Node × ℚ} (h : PhaseEvidence broadcast f s) (obs : NodeObservation broadcast s)
    (he : e ∈ (s.advanceOwner (List.range (3 * f + 1)) f owner).outcomes) : PhaseEvidence broadcast f e.1 := by
  unfold Node.advanceOwner at he
  split at he
  · split at he
    · cases List.mem_singleton.1 he
      exact add_evidence h rfl ⟨{}, RoundObservation.empty _ _ _, rfl⟩
    · cases List.mem_singleton.1 he
      exact h
  · rename_i i hi
    dsimp only at he
    split at he
    · cases List.mem_singleton.1 he
      exact h
    · rename_i phase vote eq
      cases List.mem_singleton.1 he
      refine add_evidence h rfl ⟨_, Node.observe_inbox obs owner i.round, ?_⟩
      cases phase with
      | estimate => exact (no_estimate_returned eq).elim
      | preference => exact preference_emission_eligible eq
      | finalVote => exact final_emission_eligible eq
    · cases List.mem_singleton.1 he
      exact advance_close_evidence h
    · cases List.mem_singleton.1 he
      exact advance_close_evidence h
    · rcases List.mem_cons.1 he with a | a
      · cases a
        exact advance_close_evidence h
      · cases List.mem_singleton.1 a
        exact advance_close_evidence h

private theorem recover_evidence {broadcast : RbcId → Option ByteString} {f owner : ℕ}
    {s : Node} {e : Node × ℚ} (h : PhaseEvidence broadcast f s) (obs : NodeObservation broadcast s)
    (he : e ∈ (s.recoverOrAdvance (List.range (3 * f + 1)) f owner).outcomes) :
    PhaseEvidence broadcast f e.1 := by
  unfold Node.recoverOrAdvance at he
  dsimp only at he
  split at he
  · exact visit_evidence h obs he
  · split at he
    · exact visit_evidence h obs he
    · split at he
      · cases List.mem_singleton.1 he
        exact advance_close_evidence h
      · cases List.mem_singleton.1 he
        exact advance_close_evidence h
      · rcases List.mem_cons.1 he with a | a
        · cases a
          exact advance_close_evidence h
        · cases List.mem_singleton.1 a
          exact advance_close_evidence h
      · exact visit_evidence h obs he

theorem PhaseEvidence.advance {broadcast : RbcId → Option ByteString} {f : ℕ}
    {s : Node} {e : Node × ℚ} (h : PhaseEvidence broadcast f s) (obs : NodeObservation broadcast s)
    (he : e ∈ (s.advance (List.range (3 * f + 1)) f).outcomes) : PhaseEvidence broadcast f e.1 := by
  unfold Node.advance at he
  dsimp only at he
  split at he
  · exact recover_evidence (s := { s with cursor := s.cursor + 1 }) h ⟨obs.proposals, obs.rounds⟩ he
  · cases List.mem_singleton.1 he
    exact h

section Trace

open Semantics

variable [ConsensusParticipant] [ConsensusParticipantIsByz] [AsksConfig]

attribute [local instance_reducible] withReliableBroadcast

private theorem base_phase_evidence {f : ℕ} {broadcast : RbcId → Option ByteString}
    {st : (withReliableBroadcast f).base.State} {d : Dist (withReliableBroadcast f).base.State}
    {e : (withReliableBroadcast f).base.State × ℚ}
    (h : (withReliableBroadcast f).base.LocalProbStep st d) (he : e ∈ d)
    (old : ∀ n, PhaseEvidence broadcast f ((withReliableBroadcast f).base.node st n))
    (observed : ∀ n, NodeObservation broadcast ((withReliableBroadcast f).base.node st n))
    (n : ℕ) : PhaseEvidence broadcast f ((withReliableBroadcast f).base.node e.1 n) := by
  cases h with
  | @deliver nid msg _ _ _ _ =>
    rw [List.mem_singleton.1 he, MvaImpl.node_doDeliver]
    split
    · change PhaseEvidence broadcast f (((withReliableBroadcast f).base.node st nid).receiveProgress _ msg)
      intro tag payload hm
      rw [receiveProgress_outgoing] at hm
      exact old nid tag payload hm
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

theorem reachable_delivered_phase_evidence (f : ℕ) {st : (withReliableBroadcast f).State}
    (reachable : (withReliableBroadcast f).sem.ValidState st) (n : ℕ) :
    PhaseEvidence (deliveredValue st.2) f ((withReliableBroadcast f).node st n) := by
  induction reachable generalizing n with
  | init =>
    intro tag payload hm
    cases hm
  | @step prior next hprior step ih =>
    cases step with
    | addValidVote =>
      rw [MvaImplWithRBC.doAddValidVote]
      change PhaseEvidence (deliveredValue prior.2) f
        ((withReliableBroadcast f).base.node ((withReliableBroadcast f).base.doAddValidVote _ _ prior.1) n)
      rw [MvaImpl.node_doAddValidVote]
      split <;> exact ih _
    | propose =>
      rw [MvaImplWithRBC.doPropose]
      change PhaseEvidence (deliveredValue prior.2) f
        ((withReliableBroadcast f).base.node ((withReliableBroadcast f).base.doPropose _ _ prior.1) n)
      rw [MvaImpl.node_doPropose]
      split <;> exact ih _
    | «return» =>
      rw [MvaImplWithRBC.doReturn]
      change PhaseEvidence (deliveredValue prior.2) f
        ((withReliableBroadcast f).base.node ((withReliableBroadcast f).base.doReturn _ prior.1) n)
      rw [MvaImpl.node_doReturn]
      split <;> exact ih _
    | ofLocal hlocal he =>
      cases hlocal with
      | base hb =>
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
        exact base_phase_evidence hb hu ih (reachable_delivered_observation f hprior) n
      | rbcActivate hp hh =>
        rw [List.mem_singleton.1 he]
        refine PhaseEvidence.extend ?_ (deliveredValue_mono (RbcState.activateAll_reachable hp hh _ _))
        rw [MvaImplWithRBC.node_doRbcActivate]
        split <;> exact ih _
      | rbcBroadcast hp hh =>
        rw [List.mem_singleton.1 he]
        refine PhaseEvidence.extend ?_ (deliveredValue_mono (RbcState.broadcastAll_reachable hp hh _ _))
        rw [MvaImplWithRBC.node_doRbcBroadcast]
        split <;> exact ih _
      | @rbcDeliver nid id v _ hp hh ha hw =>
        rw [List.mem_singleton.1 he]
        refine PhaseEvidence.extend ?_ (deliveredValue_mono
          (Relation.ReflTransGen.single (.deliver hp hh ha (by simp [hw]))))
        rw [MvaImplWithRBC.node_doRbcDeliver]
        split
        · change PhaseEvidence (deliveredValue prior.2) f
            (((withReliableBroadcast f).node prior nid).deliver (List.range (3 * f + 1)) id v)
          intro tag payload hm
          rw [deliver_outgoing] at hm
          exact ih nid tag payload hm
        · exact ih n
      | rbcAdversary hb =>
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
        exact (ih n).extend (deliveredValue_mono (rbcProbLSem.transition_reachable _ _ hb _ hu))

end Trace

end ConsensusCandidate.ProposalSelection
