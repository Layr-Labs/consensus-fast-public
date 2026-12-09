import ConsensusCandidate.ProposalSelection.Protocol

namespace ConsensusCandidate.ProposalSelection

variable [ConsensusInputConfig] [ConsensusValSerial]

/-- A local computation never discards an unsent announcement. Creating a new
estimate queues its corresponding announcement in the same transition. -/
structure TracksEmission (old new : Node) : Prop where
  pending : old.pendingProgress ⊆ new.pendingProgress
  estimate : ∀ owner round bit, (ballotTag owner round .estimate, ballotPayload (some bit)) ∈ new.outgoing →
    (ballotTag owner round .estimate, ballotPayload (some bit)) ∈ old.outgoing ∨
      (owner, round) ∈ new.pendingProgress

private theorem unchanged_emission {s t : Node} (out : t.outgoing = s.outgoing)
    (pending : t.pendingProgress = s.pendingProgress) : TracksEmission s t := by
  refine ⟨?_, ?_⟩
  · rw [pending]
  · intro owner round bit h
    exact .inl (out ▸ h)

private theorem emitted {s t : Node} (out : t.outgoing = s.outgoing)
    (pending : t.pendingProgress = s.pendingProgress) (owner round : ℕ) (phase : Phase) (b : Option Bool) :
    TracksEmission s (t.emit owner round phase b) := by
  constructor
  · intro p hp
    unfold Node.emit
    dsimp only
    split
    · exact List.mem_cons_of_mem _ (pending.symm ▸ hp)
    · exact pending.symm ▸ hp
  · intro n r bit hm
    rcases List.mem_cons.1 hm with hnew | hold
    · have ht := congrArg (fun p : ByteString × ByteString => decodeBallotTag p.1) hnew
      simp only [decodeBallotTag_ballotTag, Option.some.injEq, Prod.mk.injEq] at ht
      obtain ⟨rfl, rfl, rfl⟩ := ht
      exact .inr List.mem_cons_self
    · exact .inl (out ▸ hold)

private theorem close_emission (s : Node) (owner : ℕ) (i : BinaryInstance) (bit decided : Bool) :
    TracksEmission s (s.closeRound owner i bit decided) := by
  unfold Node.closeRound
  split <;> dsimp only <;> split
  all_goals first | exact unchanged_emission rfl rfl | (apply emitted <;> rfl)

private theorem visit_emission {s : Node} {committee : List ℕ} {f owner : ℕ} {e : Node × ℚ}
    (he : e ∈ (s.advanceOwner committee f owner).outcomes) : TracksEmission s e.1 := by
  unfold Node.advanceOwner at he
  split at he
  · split at he
    · cases List.mem_singleton.1 he
      (apply emitted <;> rfl)
    · cases List.mem_singleton.1 he
      exact unchanged_emission rfl rfl
  · dsimp only at he
    split at he
    · cases List.mem_singleton.1 he
      exact unchanged_emission rfl rfl
    · cases List.mem_singleton.1 he
      (apply emitted <;> rfl)
    · cases List.mem_singleton.1 he
      exact close_emission _ _ _ _ _
    · cases List.mem_singleton.1 he
      exact close_emission _ _ _ _ _
    · rcases List.mem_cons.1 he with h | h
      · cases h
        exact close_emission _ _ _ _ _
      · cases List.mem_singleton.1 h
        exact close_emission _ _ _ _ _

private theorem recover_emission {s : Node} {committee : List ℕ} {f owner : ℕ} {e : Node × ℚ}
    (he : e ∈ (s.recoverOrAdvance committee f owner).outcomes) : TracksEmission s e.1 := by
  unfold Node.recoverOrAdvance at he
  dsimp only at he
  split at he
  · exact visit_emission he
  · split at he
    · exact visit_emission he
    · split at he
      · cases List.mem_singleton.1 he
        exact close_emission _ _ _ _ _
      · cases List.mem_singleton.1 he
        exact close_emission _ _ _ _ _
      · rcases List.mem_cons.1 he with h | h
        · cases h
          exact close_emission _ _ _ _ _
        · cases List.mem_singleton.1 h
          exact close_emission _ _ _ _ _
      · exact visit_emission he

theorem Node.advance_tracks_emission {s : Node} {committee : List ℕ} {f : ℕ} {e : Node × ℚ}
    (he : e ∈ (s.advance committee f).outcomes) : TracksEmission s e.1 := by
  unfold Node.advance at he
  dsimp only at he
  split at he
  · have h := recover_emission (s := { s with cursor := s.cursor + 1 }) he
    exact ⟨h.pending, h.estimate⟩
  · cases List.mem_singleton.1 he
    exact unchanged_emission rfl rfl

theorem Node.deliver_preserves_pending (s : Node) (committee : List ℕ) (id : RbcId) (b : ByteString) :
    (s.deliver committee id b).pendingProgress = s.pendingProgress := by
  unfold Node.deliver
  split
  · rfl
  · split
    · split <;> rfl
    · split
      · split <;> rfl
      · rfl

theorem Node.receive_preserves_pending (s : Node) (committee : List ℕ) (msg : Message) :
    (s.receiveProgress committee msg).pendingProgress = s.pendingProgress := by
  unfold Node.receiveProgress
  split
  · rfl
  · split <;> rfl

end ConsensusCandidate.ProposalSelection
