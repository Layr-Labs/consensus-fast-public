import ConsensusCandidate.ProposalSelection.TrialState
import ConsensusCandidate.ProposalSelection.EstimateLevels
import ConsensusCandidate.ProposalSelection.Inbox

namespace ConsensusCandidate.ProposalSelection

variable [ConsensusInputConfig] [ConsensusValSerial]

def nodeAuthored (s : Node) (owner round : ℕ) (bit : Bool) : Prop :=
  (ballotTag owner round .estimate, ballotPayload (some bit)) ∈ s.outgoing

def NoNew (s t : Node) (owner round : ℕ) : Prop :=
  ∀ bit, nodeAuthored t owner (round + 1) bit → nodeAuthored s owner (round + 1) bit

def MayAdd (s t : Node) (owner round : ℕ) (bit : Bool) : Prop :=
  ∀ b, nodeAuthored t owner (round + 1) b → nodeAuthored s owner (round + 1) b ∨ b = bit

def FixedFinish (f : ℕ) (votes : RoundVotes) (bit : Bool) : Prop :=
  let action := finishAction (List.range (3 * f + 1)) f (votes.eligibleFinalVotes (List.range (3 * f + 1)) f)
  action = .decide bit ∨ action = .adopt bit

/-- The effects that a local action can have on one fixed trial. A coin that
affects the trial emits its estimate in both branches from the same snapshot. -/
inductive TrialAction (broadcast : RbcId → Option ByteString) (f owner round : ℕ)
    (s : Node) : LocalAction → Prop where
  | quiet {action : LocalAction}
      (unchanged : ∀ e ∈ action.outcomes, NoNew s e.1 owner round) :
      TrialAction broadcast f owner round s action
  | fixed (next : Node) (bit : Bool) (votes : RoundVotes)
      (obs : RoundObservation broadcast owner round votes)
      (carry : FixedFinish f votes bit)
      (added : MayAdd s next owner round bit) :
      TrialAction broadcast f owner round s (.deterministic next)
  | coin (zero one : Node) (votes : RoundVotes)
      (obs : RoundObservation broadcast owner round votes)
      (sample : finishAction (List.range (3 * f + 1)) f
          (votes.eligibleFinalVotes (List.range (3 * f + 1)) f) = .sample)
      (absent : ∀ b, ¬ nodeAuthored s owner (round + 1) b)
      (zeroNew : MayAdd s zero owner round false)
      (oneNew : MayAdd s one owner round true)
      (zeroOut : nodeAuthored zero owner (round + 1) false)
      (oneOut : nodeAuthored one owner (round + 1) true) :
      TrialAction broadcast f owner round s (.uniformBit zero one)

private theorem added_entry {s : Node} {owner round owner' r : ℕ} {phase : Phase}
    {vote : Option Bool} {b : Bool}
    (h : nodeAuthored (s.emit owner' r phase vote) owner (round + 1) b) :
    nodeAuthored s owner (round + 1) b ∨
      (owner = owner' ∧ round + 1 = r ∧ phase = .estimate ∧ vote = some b) := by
  rcases List.mem_cons.1 h with he | he
  · have ht := congrArg (fun a : ByteString × ByteString => decodeBallotTag a.1) he
    have hb := congrArg (fun a : ByteString × ByteString => decodeBallotPayload a.2) he
    simp only [decodeBallotTag_ballotTag, decodeBallotPayload_ballotPayload, Option.some.injEq,
      Prod.mk.injEq] at ht hb
    exact .inr ⟨ht.1, ht.2.1, ht.2.2.symm, hb.symm⟩
  · exact .inl he

private theorem quiet_det {broadcast : RbcId → Option ByteString} {f owner round : ℕ}
    {s t : Node} (h : NoNew s t owner round) : TrialAction broadcast f owner round s (.deterministic t) :=
  .quiet fun _ hm => by
    cases List.mem_singleton.1 hm
    exact h

private theorem closing_adds {s : Node} {owner round owner' : ℕ} {i : BinaryInstance}
    {bit deciding : Bool} {b : Bool} (h : nodeAuthored (s.closeRound owner' i bit deciding) owner (round + 1) b) :
    nodeAuthored s owner (round + 1) b ∨ (owner = owner' ∧ round = i.round ∧ b = bit) := by
  unfold Node.closeRound at h
  dsimp only at h
  split at h <;> try split at h
  all_goals
    first
    | exact .inl h
    | have he := added_entry h
      rcases he with old | ⟨ho, hr, _, hb⟩
      · exact .inl old
      · cases hb
        exact .inr ⟨ho, by omega, rfl⟩

private theorem fixed_close {broadcast : RbcId → Option ByteString} {f owner round owner' : ℕ}
    {s : Node} {i : BinaryInstance} (bit deciding : Bool) {votes : RoundVotes}
    (obs : RoundObservation broadcast owner' i.round votes)
    (carry : FixedFinish f votes bit) :
    TrialAction broadcast f owner round s (.deterministic (s.closeRound owner' i bit deciding)) := by
  by_cases ht : owner = owner' ∧ round = i.round
  · obtain ⟨rfl, rfl⟩ := ht
    exact .fixed _ bit votes obs carry (fun b hb => (closing_adds hb).imp id (fun he => he.2.2))
  · exact quiet_det (fun b hb =>
      (closing_adds hb).elim id (fun he => (ht ⟨he.1, he.2.1⟩).elim))

private theorem randomized_close {broadcast : RbcId → Option ByteString} {f owner round owner' : ℕ}
    {s : Node} {i previous : BinaryInstance} {votes : RoundVotes}
    (hlevel : EstimatesWithin s) (hlookup : s.instances.lookup owner' = some previous)
    (hprev : previous.round ≤ i.round)
    (obs : RoundObservation broadcast owner' i.round votes)
    (sample : finishAction (List.range (3 * f + 1)) f
      (votes.eligibleFinalVotes (List.range (3 * f + 1)) f) = .sample) :
    TrialAction broadcast f owner round s
      (.uniformBit (s.closeRound owner' i false false) (s.closeRound owner' i true false)) := by
  let stop := i.decision.any fun d => decide (d.1 < i.round)
  by_cases hs : stop = true
  · apply TrialAction.quiet
    intro e he b hb
    rcases List.mem_cons.1 he with h0 | h1
    · cases h0
      simpa [Node.closeRound, stop, hs, Node.putInstance, nodeAuthored] using hb
    · cases List.mem_singleton.1 h1
      simpa [Node.closeRound, stop, hs, Node.putInstance, nodeAuthored] using hb
  by_cases ht : owner = owner' ∧ round = i.round
  · obtain ⟨rfl, rfl⟩ := ht
    refine .coin _ _ votes obs sample ?_ ?_ ?_ ?_ ?_
    · intro b hb
      obtain ⟨j, hj, hr⟩ := hlevel owner (i.round + 1) b hb
      rw [hlookup] at hj
      cases hj
      omega
    · intro b hb
      exact (closing_adds hb).imp id (fun he => he.2.2)
    · intro b hb
      exact (closing_adds hb).imp id (fun he => he.2.2)
    · simp [Node.closeRound, stop, hs, Node.putInstance, nodeAuthored, Node.emit]
    · simp [Node.closeRound, stop, hs, Node.putInstance, nodeAuthored, Node.emit]
  · apply TrialAction.quiet
    intro e he b hb
    rcases List.mem_cons.1 he with h0 | h1
    · cases h0
      exact (closing_adds hb).elim id (fun he => (ht ⟨he.1, he.2.1⟩).elim)
    · cases List.mem_singleton.1 h1
      exact (closing_adds hb).elim id (fun he => (ht ⟨he.1, he.2.1⟩).elim)

private theorem finish_uses_final {committee : List ℕ} {f : ℕ} {v : RoundVotes} {stage : Stage}
    {a : Action} (eq : roundAction committee f stage v = a)
    (ha : (∃ bit, a = .adopt bit ∨ a = .decide bit) ∨ a = .sample) :
    finishAction committee f (v.eligibleFinalVotes committee f) = a := by
  rcases ha with ⟨b, rfl | rfl⟩ | rfl
  all_goals
    cases stage <;> simp only [roundAction] at eq
    · split_ifs at eq <;> contradiction
    · split_ifs at eq <;> contradiction
    · exact eq
    · contradiction

private theorem ordinary_trial_action {broadcast : RbcId → Option ByteString} {f owner round actor : ℕ}
    {s : Node} (obs : NodeObservation broadcast s) (levels : EstimatesWithin s) :
    TrialAction broadcast f owner round s (s.advanceOwner (List.range (3 * f + 1)) f actor) := by
  unfold Node.advanceOwner
  split
  · split
    · apply quiet_det
      intro b hb
      rcases added_entry hb with he | ⟨_, hinvalid, _, _⟩
      · exact he
      · omega
    · exact quiet_det (fun _ h => h)
  · rename_i i hi
    dsimp only
    split
    · exact quiet_det (fun _ h => h)
    · rename_i phase vote eq
      apply quiet_det
      intro b hb
      rcases added_entry hb with h | ⟨_, _, hp, _⟩
      · exact h
      · subst phase
        exact (no_estimate_returned eq).elim
    · rename_i bit eq
      exact fixed_close bit true (Node.observe_inbox obs actor i.round)
        (.inl (finish_uses_final eq (.inl ⟨bit, .inr rfl⟩)))
    · rename_i bit eq
      exact fixed_close bit false (Node.observe_inbox obs actor i.round)
        (.inr (finish_uses_final eq (.inl ⟨bit, .inl rfl⟩)))
    · rename_i eq
      exact randomized_close levels hi (Nat.le_refl _) (Node.observe_inbox obs actor i.round)
        (finish_uses_final eq (.inr rfl))

private theorem recovery_trial_action {broadcast : RbcId → Option ByteString} {f owner round actor : ℕ}
    {s : Node} (obs : NodeObservation broadcast s) (levels : EstimatesWithin s) :
    TrialAction broadcast f owner round s (s.recoverOrAdvance (List.range (3 * f + 1)) f actor) := by
  unfold Node.recoverOrAdvance
  dsimp only
  split
  · exact ordinary_trial_action obs levels
  · rename_i i hi
    split
    · exact ordinary_trial_action obs levels
    · split
      · rename_i r bit eq
        obtain ⟨_, votes, hm, hf⟩ := recovery_evidence eq
        exact fixed_close bit true (obs.rounds actor r votes hm) (.inl hf)
      · rename_i r bit eq
        obtain ⟨_, votes, hm, hf⟩ := recovery_evidence eq
        exact fixed_close bit false (obs.rounds actor r votes hm) (.inr hf)
      · rename_i r eq
        obtain ⟨hnew, votes, hm, hf⟩ := recovery_evidence eq
        exact randomized_close levels hi hnew (obs.rounds actor r votes hm) hf
      · exact ordinary_trial_action obs levels

theorem TrialAction.advance {broadcast : RbcId → Option ByteString} {f owner round : ℕ} {s : Node}
    (obs : NodeObservation broadcast s) (levels : EstimatesWithin s) :
    TrialAction broadcast f owner round s (s.advance (List.range (3 * f + 1)) f) := by
  unfold Node.advance
  dsimp only
  split
  · rename_i actor _
    let next := { s with cursor := s.cursor + 1 }
    change TrialAction broadcast f owner round s (next.recoverOrAdvance (List.range (3 * f + 1)) f actor)
    have h := recovery_trial_action (f := f) (actor := actor) (owner := owner) (round := round)
      (s := next) ⟨obs.proposals, obs.rounds⟩ levels
    generalize next.recoverOrAdvance (List.range (3 * f + 1)) f actor = action at h ⊢
    cases h with
    | quiet h => exact .quiet h
    | fixed next bit votes hs hc h => exact .fixed next bit votes hs hc h
    | coin zero one votes hs hfin ha hz ho hz' ho' =>
      exact .coin zero one votes hs hfin ha hz ho hz' ho'
  · exact quiet_det (fun _ h => h)

end ConsensusCandidate.ProposalSelection
