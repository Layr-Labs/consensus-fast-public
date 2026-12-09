import ConsensusCandidate.ProposalSelection.Activation

namespace ConsensusCandidate.ProposalSelection

variable [ConsensusInputConfig]

def Node.reportedHeight (s : Node) (owner sender : ℕ) : ℕ :=
  (s.reportedRounds.lookup (owner, sender)).getD 0

private theorem report_filter_other (entries : List ((ℕ × ℕ) × ℕ)) {key other : ℕ × ℕ}
    (hne : other ≠ key) :
    (entries.filter (·.1 != key)).lookup other = entries.lookup other := by
  induction entries with
  | nil => rfl
  | cons entry entries ih =>
    obtain ⟨p, v⟩ := entry
    by_cases h : p = key
    · subst p
      simp [List.lookup_cons, beq_eq_false_iff_ne.2 hne, ih]
    · simp [List.lookup_cons, h, ih]

theorem Node.progress_kept (s : Node) (committee : List ℕ) (msg : Message) (owner sender : ℕ) :
    s.reportedHeight owner sender ≤ (s.receiveProgress committee msg).reportedHeight owner sender := by
  unfold Node.receiveProgress
  cases hd : decodeProgress msg.2 with
  | none => exact Nat.le_refl _
  | some report =>
    obtain ⟨otherOwner, height⟩ := report
    simp only [hd]
    split
    · by_cases h : (owner, sender) = (otherOwner, msg.1)
      · have h₁ := congrArg Prod.fst h
        have h₂ := congrArg Prod.snd h
        dsimp only at h₁ h₂
        subst owner
        subst sender
        simp [Node.reportedHeight]
      · simp [Node.reportedHeight, List.lookup_cons, beq_eq_false_iff_ne.2 h, report_filter_other _ h]
    · exact Nat.le_refl _

theorem Node.progress_recorded (s : Node) (committee : List ℕ) {sender owner height : ℕ}
    (hs : sender ∈ committee) (ho : owner ∈ committee) :
    height ≤ (s.receiveProgress committee (sender, progressPayload owner height)).reportedHeight owner sender := by
  simp [Node.receiveProgress, decodeProgress_payload, hs, ho, Node.reportedHeight, Nat.le_max_left]

/-- A set of distinct announced heights activates the corresponding ballot
instances for every sender. -/
theorem Node.activation_of_reports (s : Node) (committee : List ℕ) (f owner height : ℕ)
    {senders : List ℕ} (hd : senders.Nodup) (sub : senders ⊆ committee)
    (count : f + 1 ≤ senders.length) (reports : ∀ n ∈ senders, height ≤ s.reportedHeight owner n) :
    height ≤ s.activationRound committee f owner := by
  apply s.activationRound_atLeast_reported
  apply decide_eq_true
  apply count.trans (hd.length_le_of_subset ?_)
  intro n hn
  exact List.mem_filter.2 ⟨sub hn, decide_eq_true (reports n hn)⟩

end ConsensusCandidate.ProposalSelection
