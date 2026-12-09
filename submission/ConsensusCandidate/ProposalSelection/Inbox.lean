import ConsensusCandidate.ProposalSelection.BroadcastEvidence

namespace ConsensusCandidate.ProposalSelection

variable [ConsensusInputConfig] [ConsensusValSerial]

/-- The local slot for an estimate, preference, or final ballot. -/
def RoundVotes.ballot (votes : RoundVotes) (phase : Phase) (sender : ℕ) : Option (Option Bool) :=
  match phase with
  | .estimate => (votes.estimates.lookup sender).map some
  | .preference => (votes.preferences.lookup sender).map some
  | .finalVote => votes.finalVotes.lookup sender

def Node.roundInbox (s : Node) (owner round : ℕ) : RoundVotes :=
  (s.inbox.lookup (owner, round)).getD {}

private theorem filtered_lookup_other {α β : Type} [BEq α] [LawfulBEq α]
    (entries : List (α × β)) {key other : α} (h : other ≠ key) :
    (entries.filter (·.1 != key)).lookup other = entries.lookup other := by
  induction entries with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨k, value⟩ := head
    by_cases hk : k = key
    · subst k
      simp [List.lookup_cons, beq_eq_false_iff_ne.2 h, ih]
    · simp [List.lookup_cons, hk, ih]

theorem Node.record_inbox_self (s : Node) (owner round sender : ℕ) (phase : Phase)
    (vote : Option Bool) :
    (s.recordRound owner round sender phase vote).roundInbox owner round =
      (s.roundInbox owner round).record phase sender vote := by
  simp [Node.roundInbox, Node.recordRound]

theorem Node.record_inbox_other {s : Node} {owner round other otherRound : ℕ}
    (sender : ℕ) (phase : Phase) (vote : Option Bool) (h : (other, otherRound) ≠ (owner, round)) :
    (s.recordRound owner round sender phase vote).roundInbox other otherRound =
      s.roundInbox other otherRound := by
  simp only [Node.roundInbox, Node.recordRound, List.lookup_cons, beq_eq_false_iff_ne.2 h,
    filtered_lookup_other _ h]

/-- Records already usable by the eligibility checks remain available. -/
structure BallotsGrow (a b : RoundVotes) : Prop where
  estimate : ∀ sender value, a.estimates.lookup sender = some value →
    b.estimates.lookup sender = some value
  preference : ∀ sender value, a.preferences.lookup sender = some value →
    b.preferences.lookup sender = some value
  finalVote : ∀ sender value, a.finalVotes.lookup sender = some value →
    b.finalVotes.lookup sender = some value

theorem BallotsGrow.refl (a : RoundVotes) : BallotsGrow a a :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

theorem BallotsGrow.record (votes : RoundVotes) (phase : Phase) (sender : ℕ) (vote : Option Bool) :
    BallotsGrow votes (votes.record phase sender vote) := by
  cases phase <;> cases vote <;> constructor <;> intro sender' value h
  all_goals first | exact h | exact remember_preserves_lookup _ _ _ _ _ h

theorem Node.record_grows (s : Node) (owner round sender : ℕ) (phase : Phase) (vote : Option Bool) :
    ∀ other otherRound, BallotsGrow (s.roundInbox other otherRound)
      ((s.recordRound owner round sender phase vote).roundInbox other otherRound) := by
  intro other otherRound
  by_cases h : (other, otherRound) = (owner, round)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [Node.record_inbox_self]
    exact BallotsGrow.record _ _ _ _
  · rw [Node.record_inbox_other _ _ _ h]
    exact BallotsGrow.refl _

theorem BallotsGrow.ballot {a b : RoundVotes} (h : BallotsGrow a b) (phase : Phase)
    {sender : ℕ} {vote : Option Bool} (hv : a.ballot phase sender = some vote) :
    b.ballot phase sender = some vote := by
  cases phase with
  | estimate =>
    obtain ⟨bit, hm, hb⟩ := Option.map_eq_some_iff.1 hv
    cases hb
    simp [RoundVotes.ballot, h.estimate _ _ hm]
  | preference =>
    obtain ⟨bit, hm, hb⟩ := Option.map_eq_some_iff.1 hv
    cases hb
    simp [RoundVotes.ballot, h.preference _ _ hm]
  | finalVote => exact h.finalVote _ _ hv

theorem Node.observe_inbox {broadcast : RbcId → Option ByteString} {s : Node}
    (obs : NodeObservation broadcast s) (owner round : ℕ) :
    RoundObservation broadcast owner round (s.roundInbox owner round) := by
  unfold Node.roundInbox
  cases h : s.inbox.lookup (owner, round) with
  | none => exact RoundObservation.empty _ _ _
  | some votes =>
    obtain ⟨before, after, he, _⟩ := List.lookup_eq_some_iff.1 h
    exact obs.rounds owner round votes (by simp [he])

private theorem RoundObservation.wire {broadcast : RbcId → Option ByteString}
    {owner round sender : ℕ} {votes : RoundVotes} {phase : Phase} {vote : Option Bool}
    (obs : RoundObservation broadcast owner round votes)
    (h : votes.ballot phase sender = some vote) :
    broadcast (sender, ballotTag owner round phase) = some (ballotPayload vote) := by
  have in_list {A : Type} {l : List (ℕ × A)} {b : A} (hl : l.lookup sender = some b) :
      (sender, b) ∈ l := by
    obtain ⟨before, after, he, _⟩ := List.lookup_eq_some_iff.1 hl
    simp [he]
  cases phase with
  | estimate =>
    obtain ⟨bit, hm, hb⟩ := Option.map_eq_some_iff.1 h
    cases hb
    exact obs.estimates sender bit (in_list hm)
  | preference =>
    obtain ⟨bit, hm, hb⟩ := Option.map_eq_some_iff.1 h
    cases hb
    exact obs.preferences sender bit (in_list hm)
  | finalVote => exact obs.finalVotes sender vote (in_list h)

private theorem ballot_record_if_empty {votes : RoundVotes} {phase : Phase} {sender : ℕ}
    {vote : Option Bool} (usable : phase = .finalVote ∨ vote.isSome = true)
    (hm : votes.ballot phase sender = none) :
    (votes.record phase sender vote).ballot phase sender = some vote := by
  cases phase with
  | estimate =>
    cases vote with
    | none => simp at usable
    | some bit =>
      have h : votes.estimates.lookup sender = none := Option.map_eq_none_iff.1 hm
      simp [RoundVotes.record, RoundVotes.ballot, lookup_remember_same sender bit _ h]
  | preference =>
    cases vote with
    | none => simp at usable
    | some bit =>
      have h : votes.preferences.lookup sender = none := Option.map_eq_none_iff.1 hm
      simp [RoundVotes.record, RoundVotes.ballot, lookup_remember_same sender bit _ h]
  | finalVote => exact lookup_remember_same sender vote _ hm

/-- An application delivery updates its canonical ballot slot. If that slot
was already occupied, broadcast provenance identifies the same ballot. -/
theorem Node.deliver_ballot {broadcast : RbcId → Option ByteString}
    {committee : List ℕ} {s : Node} {sender owner round : ℕ} {phase : Phase} {vote : Option Bool}
    (obs : NodeObservation broadcast s) (hs : sender ∈ committee) (ho : owner ∈ committee)
    (usable : phase = .finalVote ∨ vote.isSome = true)
    (hw : broadcast (sender, ballotTag owner round phase) = some (ballotPayload vote)) :
    ((s.deliver committee (sender, ballotTag owner round phase) (ballotPayload vote)).roundInbox
      owner round).ballot phase sender = some vote := by
  have ht : ballotTag owner round phase ≠ [0] := by
    intro h
    cases phase <;> cases (congrArg List.head? h)
  have hdeliver :
      s.deliver committee (sender, ballotTag owner round phase) (ballotPayload vote) =
        s.recordRound owner round sender phase vote := by
    simp [Node.deliver, hs, ho, ht, beq_eq_false_iff_ne.2 ht]
  rw [hdeliver, Node.record_inbox_self]
  cases hprior : (s.roundInbox owner round).ballot phase sender with
  | none => exact ballot_record_if_empty usable hprior
  | some existing =>
    have wires := ((Node.observe_inbox obs owner round).wire hprior).symm.trans hw
    have same : existing = vote := by simpa using congrArg (fun p => p.bind decodeBallotPayload) wires
    subst existing
    exact (BallotsGrow.record _ _ _ _).ballot phase hprior

end ConsensusCandidate.ProposalSelection
