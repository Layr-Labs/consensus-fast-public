import ConsensusCandidate.ProposalSelection.RoundAuthoring

namespace ConsensusCandidate.ProposalSelection

variable [ConsensusInputConfig] [ConsensusValSerial]

private def PreferenceAuthored (s : Node) (owner round : ℕ) : Prop :=
  ∃ b, (ballotTag owner round .preference, ballotPayload (some b)) ∈ s.outgoing

private def FinalAuthored (s : Node) (owner round : ℕ) : Prop :=
  ∃ b, (ballotTag owner round .finalVote, ballotPayload b) ∈ s.outgoing

def PriorBallots (s : Node) (owner : ℕ) (i : BinaryInstance) : Prop :=
  (i.stage ≠ .collectEstimates → PreferenceAuthored s owner i.round) ∧
  ((i.stage = .collectFinalVotes ∨ i.stage = .finished) → FinalAuthored s owner i.round)

/-- A node retains its preference and final ballot as its local stage advances. -/
def PhaseAuthors (s : Node) : Prop :=
  ∀ owner i, s.instances.lookup owner = some i → PriorBallots s owner i

private theorem PriorBallots.extend {s t : Node} {owner : ℕ} {i : BinaryInstance}
    (h : PriorBallots s owner i) (ho : s.outgoing ⊆ t.outgoing) : PriorBallots t owner i := by
  constructor
  · intro hp
    obtain ⟨b, hb⟩ := h.1 hp
    exact ⟨b, ho hb⟩
  · intro hf
    obtain ⟨b, hb⟩ := h.2 hf
    exact ⟨b, ho hb⟩

private theorem update_phase {s t : Node} {owner : ℕ} {i : BinaryInstance}
    (old : PhaseAuthors s)
    (instance_map : t.instances = (s.putInstance owner i).instances)
    (outbox : s.outgoing ⊆ t.outgoing)
    (new : PriorBallots t owner i) : PhaseAuthors t := by
  intro n state hstate
  rw [instance_map, lookup_instance_parts] at hstate
  split at hstate
  · rename_i hn
    subst n
    cases hstate
    exact new
  · exact (old n state hstate).extend outbox

private theorem estimate_phase (s : Node) (owner round : ℕ) (decision : Option (ℕ × Bool)) :
    PriorBallots s owner ⟨round, .collectEstimates, decision⟩ := by
  constructor
  · intro h
    exact (h rfl).elim
  · rintro (h | h) <;> cases h

private theorem close_phase {s : Node} {owner : ℕ} {i : BinaryInstance} {bit decided : Bool}
    (old : PhaseAuthors s) (stopProof : (if decided then i.decision.or (some (i.round, bit)) else i.decision).any
      (fun d => decide (d.1 < i.round)) = true →
      PriorBallots s owner { i with stage := .finished }) :
    PhaseAuthors (s.closeRound owner i bit decided) := by
  let result := if decided then i.decision.or (some (i.round, bit)) else i.decision
  change PhaseAuthors (if result.any (fun d => decide (d.1 < i.round)) then
    s.putInstance owner { i with stage := .finished }
    else (s.putInstance owner ⟨i.round + 1, .collectEstimates, result⟩).emit
      owner (i.round + 1) .estimate (some bit))
  split
  · rename_i h
    exact update_phase old rfl (List.Subset.refl _) (stopProof h)
  · exact update_phase old rfl (List.subset_cons_self _ _) (estimate_phase _ _ _ _)

private theorem broadcast_case {committee : List ℕ} {f : ℕ} {stage : Stage}
    {v : RoundVotes} {phase : Phase} {vote : Option Bool}
    (h : roundAction committee f stage v = .broadcast phase vote) :
    (stage = .collectEstimates ∧ phase = .preference ∧ ∃ b, vote = some b) ∨
      (stage = .collectPreferences ∧ phase = .finalVote) := by
  cases stage <;> simp only [roundAction, finishAction] at h
  · split_ifs at h <;> first | contradiction | (cases h; exact .inl ⟨rfl, rfl, _, rfl⟩)
  · split_ifs at h <;> first | contradiction | (cases h; exact .inr ⟨rfl, rfl⟩)
  · split_ifs at h <;> contradiction
  · contradiction

private theorem finishing_case {committee : List ℕ} {f : ℕ} {stage : Stage}
    {v : RoundVotes} {a : Action} (h : roundAction committee f stage v = a)
    (ha : a ≠ .wait) (hb : ∀ phase vote, a ≠ .broadcast phase vote) :
    stage = .collectFinalVotes := by
  cases stage <;> simp only [roundAction] at h
  · split_ifs at h <;> first | exact (ha h.symm).elim | exact (hb _ _ h.symm).elim
  · split_ifs at h <;> first | exact (ha h.symm).elim | exact (hb _ _ h.symm).elim
  · rfl
  · exact (ha h.symm).elim

private theorem finished_phase {s : Node} {owner : ℕ} {i : BinaryInstance}
    (old : PhaseAuthors s) (hi : s.instances.lookup owner = some i)
    (hs : i.stage = .collectFinalVotes) : PriorBallots s owner { i with stage := .finished } :=
  ⟨fun _ => (old owner i hi).1 (by simp [hs]), fun _ => (old owner i hi).2 (.inl hs)⟩

private theorem visit_authors {committee : List ℕ} {f owner : ℕ} {s : Node} {e : Node × ℚ}
    (old : PhaseAuthors s) (he : e ∈ (s.advanceOwner committee f owner).outcomes) :
    PhaseAuthors e.1 := by
  unfold Node.advanceOwner at he
  split at he
  · split at he
    · cases List.mem_singleton.1 he
      exact update_phase old rfl (List.subset_cons_self _ _) (estimate_phase _ _ _ _)
    · cases List.mem_singleton.1 he
      exact old
  · rename_i i hi
    dsimp only at he
    split at he
    · cases List.mem_singleton.1 he
      exact old
    · rename_i phase vote ha
      cases List.mem_singleton.1 he
      obtain ⟨hstage, rfl, bit, rfl⟩ | ⟨hstage, rfl⟩ := broadcast_case ha
      · refine update_phase old rfl (List.subset_cons_self _ _) ⟨?_, ?_⟩
        · intro _
          exact ⟨bit, List.mem_cons_self⟩
        · rintro (hf | hf) <;> cases hf
      · refine update_phase old rfl (List.subset_cons_self _ _) ⟨?_, ?_⟩
        · intro _
          obtain ⟨b, hb⟩ := (old owner i hi).1 (by simp [hstage])
          exact ⟨b, List.mem_cons_of_mem _ hb⟩
        · intro _
          exact ⟨vote, List.mem_cons_self⟩
    · rename_i bit ha
      cases List.mem_singleton.1 he
      exact close_phase old (fun _ => finished_phase old hi (finishing_case ha (by intro h; cases h)
        (by intro p v h; cases h)))
    · rename_i bit ha
      cases List.mem_singleton.1 he
      exact close_phase old (fun _ => finished_phase old hi (finishing_case ha (by intro h; cases h)
        (by intro p v h; cases h)))
    · rename_i ha
      have hs := finished_phase old hi (finishing_case ha (by intro h; cases h) (by intro p v h; cases h))
      rcases List.mem_cons.1 he with h | h
      · cases h
        exact close_phase old (fun _ => hs)
      · cases List.mem_singleton.1 h
        exact close_phase old (fun _ => hs)

private theorem recover_authors {committee : List ℕ} {f owner : ℕ} {s : Node} {e : Node × ℚ}
    (old : PhaseAuthors s) (he : e ∈ (s.recoverOrAdvance committee f owner).outcomes) :
    PhaseAuthors e.1 := by
  unfold Node.recoverOrAdvance at he
  dsimp only at he
  split at he
  · exact visit_authors old he
  · rename_i i hi
    split at he
    · exact visit_authors old he
    · rename_i hn
      have none : i.decision = none := by cases hi : i.decision <;> simp [hi] at hn ⊢
      split at he
      · cases List.mem_singleton.1 he
        exact close_phase old (by simp [none])
      · cases List.mem_singleton.1 he
        exact close_phase old (by simp [none])
      · rcases List.mem_cons.1 he with h | h
        · cases h
          exact close_phase old (by simp [none])
        · cases List.mem_singleton.1 h
          exact close_phase old (by simp [none])
      · exact visit_authors old he

theorem PhaseAuthors.advance {s : Node} {committee : List ℕ} {f : ℕ} {e : Node × ℚ}
    (old : PhaseAuthors s) (h : e ∈ (s.advance committee f).outcomes) : PhaseAuthors e.1 := by
  unfold Node.advance at h
  dsimp only at h
  split at h
  · exact recover_authors (s := { s with cursor := s.cursor + 1 }) old h
  · cases List.mem_singleton.1 h
    exact old

section Trace

open Semantics

variable [ConsensusParticipant] [ConsensusParticipantIsByz] [AsksConfig]

attribute [local instance_reducible] withReliableBroadcast

private abbrev J (f : ℕ) := withReliableBroadcast f

private theorem base_phase_authors {f : ℕ} {s : (J f).base.State} {D : Dist (J f).base.State}
    {e : (J f).base.State × ℚ} (h : (J f).base.LocalProbStep s D) (he : e ∈ D)
    (old : ∀ n, PhaseAuthors ((J f).base.node s n)) (n : ℕ) :
    PhaseAuthors ((J f).base.node e.1 n) := by
  cases h with
  | @deliver actor msg _ _ _ _ =>
    rw [List.mem_singleton.1 he, MvaImpl.node_doDeliver]
    split
    · change PhaseAuthors (((J f).base.node s actor).receiveProgress _ msg)
      intro owner i hi
      rw [receiveProgress_instances] at hi
      refine (old actor owner i hi).extend ?_
      rw [receiveProgress_outgoing]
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

theorem reachable_phase_authors (f : ℕ) {s : (J f).State} (h : (J f).sem.ValidState s) (n : ℕ) :
    PhaseAuthors ((J f).node s n) := by
  induction h generalizing n with
  | init => intro owner i hi; cases hi
  | @step st next _ hs ih =>
    cases hs with
    | addValidVote =>
      rw [MvaImplWithRBC.doAddValidVote]
      change PhaseAuthors ((J f).base.node ((J f).base.doAddValidVote _ _ st.1) n)
      rw [MvaImpl.node_doAddValidVote]
      split <;> exact ih _
    | propose =>
      rw [MvaImplWithRBC.doPropose]
      change PhaseAuthors ((J f).base.node ((J f).base.doPropose _ _ st.1) n)
      rw [MvaImpl.node_doPropose]
      split <;> exact ih _
    | «return» =>
      rw [MvaImplWithRBC.doReturn]
      change PhaseAuthors ((J f).base.node ((J f).base.doReturn _ st.1) n)
      rw [MvaImpl.node_doReturn]
      split <;> exact ih _
    | ofLocal hl he =>
      cases hl with
      | base hb =>
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
        exact base_phase_authors hb hu ih n
      | rbcActivate _ _ =>
        rw [List.mem_singleton.1 he, MvaImplWithRBC.node_doRbcActivate]
        split <;> exact ih _
      | rbcBroadcast _ _ =>
        rw [List.mem_singleton.1 he, MvaImplWithRBC.node_doRbcBroadcast]
        split <;> exact ih _
      | @rbcDeliver actor id payload _ _ _ _ _ =>
        rw [List.mem_singleton.1 he, MvaImplWithRBC.node_doRbcDeliver]
        split
        · change PhaseAuthors (((J f).node st actor).deliver _ id payload)
          intro owner i hi
          rw [deliver_instances] at hi
          refine (ih actor owner i hi).extend ?_
          rw [deliver_outgoing]
        · exact ih n
      | rbcAdversary _ =>
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 he
        exact ih n

end Trace

end ConsensusCandidate.ProposalSelection
