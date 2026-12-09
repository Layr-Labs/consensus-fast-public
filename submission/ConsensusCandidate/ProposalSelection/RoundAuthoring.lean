import ConsensusCandidate.ProposalSelection.OutboxGrowth
import ConsensusCandidate.ProposalSelection.DecisionEvidence
import ConsensusCandidate.ProposalSelection.StickySelection

namespace ConsensusCandidate.ProposalSelection

variable [ConsensusInputConfig] [ConsensusValSerial]

/-- The current round of an instance includes a retained estimate from that
node. For a recovered instance this is the estimate sent after catch-up. -/
def RoundsAuthored (s : Node) : Prop :=
  ∀ owner i, s.instances.lookup owner = some i →
    ∃ bit, (ballotTag owner i.round .estimate, ballotPayload (some bit)) ∈ s.outgoing

private theorem update_with_estimate {s t : Node} {owner : ℕ} {i : BinaryInstance}
    (old : RoundsAuthored s)
    (instances : t.instances = (s.putInstance owner i).instances)
    (outbox : s.outgoing ⊆ t.outgoing)
    (emit : ∃ bit, (ballotTag owner i.round .estimate, ballotPayload (some bit)) ∈ t.outgoing) :
    RoundsAuthored t := by
  intro other record hl
  rw [instances, lookup_instance_parts] at hl
  split at hl
  · rename_i heq
    subst other
    cases hl
    exact emit
  · obtain ⟨b, hb⟩ := old other record hl
    exact ⟨b, outbox hb⟩

private theorem update_keeps_estimate {s : Node} {owner : ℕ} {old new : BinaryInstance}
    (history : RoundsAuthored s) (hlookup : s.instances.lookup owner = some old)
    (same : new.round = old.round) : RoundsAuthored (s.putInstance owner new) := by
  refine update_with_estimate history rfl (List.Subset.refl _) ?_
  rw [same]
  exact history owner old hlookup

private theorem close_authored {s : Node} {owner : ℕ} {old i : BinaryInstance} {bit decided : Bool}
    (history : RoundsAuthored s) (hlookup : s.instances.lookup owner = some old)
    (keep : (if decided then i.decision.or (some (i.round, bit)) else i.decision).any
      (fun d => decide (d.1 < i.round)) = true → i.round = old.round) :
    RoundsAuthored (s.closeRound owner i bit decided) := by
  let result := if decided then i.decision.or (some (i.round, bit)) else i.decision
  change RoundsAuthored
    (if result.any (fun d => decide (d.1 < i.round)) then s.putInstance owner { i with stage := .finished }
      else (s.putInstance owner ⟨i.round + 1, .collectEstimates, result⟩).emit owner
        (i.round + 1) .estimate (some bit))
  split
  · rename_i h
    exact update_keeps_estimate history hlookup (keep h)
  · exact update_with_estimate history rfl (List.subset_cons_self _ _) ⟨bit, List.mem_cons_self⟩

private theorem ordinary_authored {s : Node} {committee : List ℕ} {f owner : ℕ} {e : Node × ℚ}
    (history : RoundsAuthored s) (h : e ∈ (s.advanceOwner committee f owner).outcomes) :
    RoundsAuthored e.1 := by
  unfold Node.advanceOwner at h
  split at h
  · split at h
    · rename_i b _
      cases List.mem_singleton.1 h
      exact update_with_estimate history rfl (List.subset_cons_self _ _) ⟨b, List.mem_cons_self⟩
    · cases List.mem_singleton.1 h
      exact history
  · rename_i old hi
    dsimp only at h
    split at h
    · cases List.mem_singleton.1 h
      exact history
    · cases List.mem_singleton.1 h
      refine update_with_estimate history rfl (List.subset_cons_self _ _) ?_
      obtain ⟨b, hb⟩ := history owner old hi
      exact ⟨b, List.mem_cons_of_mem _ hb⟩
    · cases List.mem_singleton.1 h
      exact close_authored history hi (fun _ => rfl)
    · cases List.mem_singleton.1 h
      exact close_authored history hi (fun _ => rfl)
    · rcases List.mem_cons.1 h with h | h
      · cases h
        exact close_authored history hi (fun _ => rfl)
      · cases List.mem_singleton.1 h
        exact close_authored history hi (fun _ => rfl)

private theorem recovered_authored {s : Node} {committee : List ℕ} {f owner : ℕ} {e : Node × ℚ}
    (history : RoundsAuthored s) (h : e ∈ (s.recoverOrAdvance committee f owner).outcomes) :
    RoundsAuthored e.1 := by
  unfold Node.recoverOrAdvance at h
  dsimp only at h
  split at h
  · exact ordinary_authored history h
  · rename_i old hi
    split at h
    · exact ordinary_authored history h
    · rename_i hn
      have noVerdict : old.decision = none := by
        cases he : old.decision <;> simp [he] at hn ⊢
      split at h
      · cases List.mem_singleton.1 h
        exact close_authored history hi (by simp [noVerdict])
      · cases List.mem_singleton.1 h
        exact close_authored history hi (by simp [noVerdict])
      · rcases List.mem_cons.1 h with h | h
        · cases h
          exact close_authored history hi (by simp [noVerdict])
        · cases List.mem_singleton.1 h
          exact close_authored history hi (by simp [noVerdict])
      · exact ordinary_authored history h

theorem RoundsAuthored.advance {s : Node} {committee : List ℕ} {f : ℕ} {e : Node × ℚ}
    (history : RoundsAuthored s) (h : e ∈ (s.advance committee f).outcomes) : RoundsAuthored e.1 := by
  unfold Node.advance at h
  dsimp only at h
  split at h
  · exact recovered_authored (s := { s with cursor := s.cursor + 1 }) history h
  · cases List.mem_singleton.1 h
    exact history

section Trace

open Semantics

variable [ConsensusParticipant] [ConsensusParticipantIsByz] [AsksConfig]

attribute [local instance_reducible] withReliableBroadcast

private abbrev J (f : ℕ) := withReliableBroadcast f

private theorem base_round_authors {f : ℕ} {s : (J f).base.State} {D : Dist (J f).base.State}
    {e : (J f).base.State × ℚ} (h : (J f).base.LocalProbStep s D) (he : e ∈ D)
    (old : ∀ n, RoundsAuthored ((J f).base.node s n)) (n : ℕ) :
    RoundsAuthored ((J f).base.node e.1 n) := by
  cases h with
  | @deliver actor msg _ _ _ _ =>
    rw [List.mem_singleton.1 he, MvaImpl.node_doDeliver]
    split
    · change RoundsAuthored (((J f).base.node s actor).receiveProgress _ msg)
      intro owner i hi
      rw [receiveProgress_instances] at hi
      simp only [receiveProgress_outgoing]
      exact old actor owner i hi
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

theorem reachable_round_authors (f : ℕ) {s : (J f).State} (h : (J f).sem.ValidState s) (n : ℕ) :
    RoundsAuthored ((J f).node s n) := by
  induction h generalizing n with
  | init => intro owner i hi; cases hi
  | @step st next _ hs ih =>
    cases hs with
    | addValidVote =>
      rw [MvaImplWithRBC.doAddValidVote]
      change RoundsAuthored ((J f).base.node ((J f).base.doAddValidVote _ _ st.1) n)
      rw [MvaImpl.node_doAddValidVote]
      split <;> exact ih _
    | propose =>
      rw [MvaImplWithRBC.doPropose]
      change RoundsAuthored ((J f).base.node ((J f).base.doPropose _ _ st.1) n)
      rw [MvaImpl.node_doPropose]
      split <;> exact ih _
    | «return» =>
      rw [MvaImplWithRBC.doReturn]
      change RoundsAuthored ((J f).base.node ((J f).base.doReturn _ st.1) n)
      rw [MvaImpl.node_doReturn]
      split <;> exact ih _
    | ofLocal hl he =>
      cases hl with
      | base hb =>
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
        exact base_round_authors hb hu ih n
      | rbcActivate _ _ =>
        rw [List.mem_singleton.1 he, MvaImplWithRBC.node_doRbcActivate]
        split <;> exact ih _
      | rbcBroadcast _ _ =>
        rw [List.mem_singleton.1 he, MvaImplWithRBC.node_doRbcBroadcast]
        split <;> exact ih _
      | @rbcDeliver actor id payload _ _ _ _ _ =>
        rw [List.mem_singleton.1 he, MvaImplWithRBC.node_doRbcDeliver]
        split
        · change RoundsAuthored (((J f).node st actor).deliver _ id payload)
          intro owner i hi
          rw [deliver_instances] at hi
          simp only [deliver_outgoing]
          exact ih actor owner i hi
        · exact ih n
      | rbcAdversary _ =>
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 he
        exact ih n

end Trace

end ConsensusCandidate.ProposalSelection
