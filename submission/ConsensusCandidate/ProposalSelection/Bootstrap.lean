import ConsensusCandidate.ProposalSelection.ApplicationState
import ConsensusCandidate.ProposalSelection.HonestBroadcasts

namespace ConsensusCandidate.ProposalSelection

variable [ConsensusInputConfig] [ConsensusValSerial]

theorem Node.hasAccepted_iff (s : Node) :
    s.hasAccepted = true ↔ ∃ owner, s.decisionFor owner = some (owner, true) := by
  unfold Node.hasAccepted
  rw [List.any_eq_true]
  constructor
  · intro ⟨entry, _, hb⟩
    exact ⟨entry.1, beq_iff_eq.1 hb⟩
  · intro ⟨owner, hd⟩
    have hk : ∃ i, s.instances.lookup owner = some i := by
      unfold Node.decisionFor at hd
      obtain ⟨i, hi, _⟩ := Option.bind_eq_some_iff.1 hd
      exact ⟨i, hi⟩
    obtain ⟨i, hi⟩ := hk
    obtain ⟨a, b, heq, _⟩ := List.lookup_eq_some_iff.1 hi
    exact ⟨(owner, i), by simp [heq], beq_iff_eq.2 hd⟩

theorem ChoicesGrow.accepted {s t : Node} (grow : ChoicesGrow s t) (h : s.hasAccepted = true) :
    t.hasAccepted = true := by
  obtain ⟨owner, hd⟩ := s.hasAccepted_iff.1 h
  exact t.hasAccepted_iff.2 ⟨owner, grow.verdict _ _ hd⟩

/-- The initial estimate of an owner is available once that proposal is
locally validated, or once another binary instance accepts a proposal. -/
theorem Node.can_init_of_accepted (s : Node) (owner : ℕ) (h : s.hasAccepted = true) :
    ∃ bit, s.initialEstimate owner = some bit := by
  unfold Node.initialEstimate
  split
  · exact ⟨true, rfl⟩
  · exact ⟨false, by simp [h]⟩

theorem Node.init_true_of_proposal (s : Node) {owner : ℕ} {v : ConsensusVal}
    (hp : s.proposals.lookup owner = some v) (hv : v ∈ s.validVotes) :
    s.initialEstimate owner = some true := by
  simp [Node.initialEstimate, hp, hv]

def InitialEvidence (s : Node) (owner : ℕ) (bit : Bool) : Prop :=
  (bit = true → ∃ v, s.proposals.lookup owner = some v ∧ v ∈ s.validVotes) ∧
  (bit = false → s.hasAccepted = true)

private theorem initial_estimate_evidence {s : Node} {owner : ℕ} {bit : Bool}
    (h : s.initialEstimate owner = some bit) : InitialEvidence s owner bit := by
  constructor
  · rintro rfl
    unfold Node.initialEstimate at h
    split at h
    · rename_i hs
      cases hp : s.proposals.lookup owner with
      | none => simp [hp] at hs
      | some v => exact ⟨v, rfl, by simpa [hp] using hs⟩
    · split at h <;> cases h
  · rintro rfl
    exact initial_false_requires_acceptance h

theorem InitialEvidence.grow {s t : Node} {owner : ℕ} {bit : Bool}
    (h : InitialEvidence s owner bit) (choices : ChoicesGrow s t)
    (votes : ∀ v, v ∈ s.validVotes → v ∈ t.validVotes) : InitialEvidence t owner bit := by
  refine ⟨?_, fun hf => choices.accepted (h.2 hf)⟩
  intro ht
  obtain ⟨v, hp, hv⟩ := h.1 ht
  exact ⟨v, choices.proposal owner v hp, votes v hv⟩

private theorem finish_emits_later (s : Node) (owner : ℕ) (i : BinaryInstance) (next decided target : Bool) :
    ∀ p, (ballotTag p 0 .estimate, ballotPayload (some target)) ∈ (s.closeRound owner i next decided).outgoing →
      (ballotTag p 0 .estimate, ballotPayload (some target)) ∈ s.outgoing := by
  intro p hm
  unfold Node.closeRound at hm
  dsimp only at hm
  split at hm <;> try split at hm <;> try exact hm
  all_goals
    rcases List.mem_cons.1 hm with he | he
    · have htag := congrArg (fun entry : ByteString × ByteString => decodeBallotTag entry.1) he
      simp at htag
    · exact he

private theorem no_initial_from_phase_change {committee : List ℕ} {f : ℕ} {stage : Stage}
    {votes : RoundVotes} {vote : Option Bool} :
    roundAction committee f stage votes ≠ .broadcast .estimate vote := by
  intro h
  cases stage <;> simp only [roundAction, finishAction] at h
  · split_ifs at h <;> cases h
  · split_ifs at h <;> cases h
  · split_ifs at h
  · cases h

private theorem ordinary_initial_origin {committee : List ℕ} {f owner : ℕ} {s : Node}
    {e : Node × ℚ} (hstep : e ∈ (s.advanceOwner committee f owner).outcomes)
    {p : ℕ} {target : Bool} (h : (ballotTag p 0 .estimate, ballotPayload (some target)) ∈ e.1.outgoing) :
    (ballotTag p 0 .estimate, ballotPayload (some target)) ∈ s.outgoing ∨ InitialEvidence s p target := by
  unfold Node.advanceOwner at hstep
  split at hstep
  · split at hstep
    · rename_i bit hinput
      cases List.mem_singleton.1 hstep
      rcases List.mem_cons.1 h with he | he
      · right
        have htag := congrArg (fun entry : ByteString × ByteString => decodeBallotTag entry.1) he
        simp only [decodeBallotTag_ballotTag, Option.some.injEq, Prod.mk.injEq] at htag
        obtain ⟨rfl, _, _⟩ := htag
        have hbit := congrArg (fun entry : ByteString × ByteString => decodeBallotPayload entry.2) he
        simp only [decodeBallotPayload_ballotPayload, Option.some.injEq] at hbit
        subst bit
        exact (initial_estimate_evidence hinput)
      · exact .inl he
    · cases List.mem_singleton.1 hstep
      exact .inl h
  · dsimp only at hstep
    split at hstep
    · cases List.mem_singleton.1 hstep
      exact .inl h
    · rename_i phase vote ha
      cases List.mem_singleton.1 hstep
      rcases List.mem_cons.1 h with he | he
      · have htag := congrArg (fun entry : ByteString × ByteString => decodeBallotTag entry.1) he
        simp only [decodeBallotTag_ballotTag, Option.some.injEq, Prod.mk.injEq] at htag
        obtain ⟨_, _, hphase⟩ := htag
        subst phase
        exact (no_initial_from_phase_change ha).elim
      · exact .inl he
    · cases List.mem_singleton.1 hstep
      exact .inl (finish_emits_later _ _ _ _ _ _ _ h)
    · cases List.mem_singleton.1 hstep
      exact .inl (finish_emits_later _ _ _ _ _ _ _ h)
    · rcases List.mem_cons.1 hstep with He | He
      · cases He
        exact .inl (finish_emits_later _ _ _ _ _ _ _ h)
      · cases List.mem_singleton.1 He
        exact .inl (finish_emits_later _ _ _ _ _ _ _ h)

private theorem recover_initial_origin {committee : List ℕ} {f owner : ℕ} {s : Node}
    {e : Node × ℚ} (hstep : e ∈ (s.recoverOrAdvance committee f owner).outcomes)
    {p : ℕ} {target : Bool} (h : (ballotTag p 0 .estimate, ballotPayload (some target)) ∈ e.1.outgoing) :
    (ballotTag p 0 .estimate, ballotPayload (some target)) ∈ s.outgoing ∨ InitialEvidence s p target := by
  unfold Node.recoverOrAdvance at hstep
  dsimp only at hstep
  split at hstep
  · exact ordinary_initial_origin hstep h
  · split at hstep
    · exact ordinary_initial_origin hstep h
    · split at hstep
      · cases List.mem_singleton.1 hstep
        exact .inl (finish_emits_later _ _ _ _ _ _ _ h)
      · cases List.mem_singleton.1 hstep
        exact .inl (finish_emits_later _ _ _ _ _ _ _ h)
      · rcases List.mem_cons.1 hstep with he | he
        · cases he
          exact .inl (finish_emits_later _ _ _ _ _ _ _ h)
        · cases List.mem_singleton.1 he
          exact .inl (finish_emits_later _ _ _ _ _ _ _ h)
      · exact ordinary_initial_origin hstep h

theorem Node.advance_initial_origin {committee : List ℕ} {f : ℕ} {s : Node} {e : Node × ℚ}
    (hstep : e ∈ (s.advance committee f).outcomes) {p : ℕ} {target : Bool}
    (h : (ballotTag p 0 .estimate, ballotPayload (some target)) ∈ e.1.outgoing) :
    (ballotTag p 0 .estimate, ballotPayload (some target)) ∈ s.outgoing ∨ InitialEvidence s p target := by
  unfold Node.advance at hstep
  dsimp only at hstep
  split at hstep
  · exact recover_initial_origin hstep h
  · cases List.mem_singleton.1 hstep
    exact .inl h

end ConsensusCandidate.ProposalSelection
