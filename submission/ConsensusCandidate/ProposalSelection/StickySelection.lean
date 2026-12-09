import ConsensusCandidate.ProposalSelection.BroadcastEvidence

namespace ConsensusCandidate.ProposalSelection

variable [ConsensusInputConfig] [ConsensusValSerial]

def Node.recordedVerdict (s : Node) (owner : ℕ) : Option (ℕ × Bool) :=
  (s.instances.lookup owner).bind BinaryInstance.decision

/-- Already delivered proposals and binary verdicts survive every protocol action. -/
structure ChoicesGrow (old new : Node) : Prop where
  proposal : ∀ owner value, old.proposals.lookup owner = some value →
    new.proposals.lookup owner = some value
  record : ∀ owner value, old.recordedVerdict owner = some value → new.recordedVerdict owner = some value

theorem ChoicesGrow.refl (s : Node) : ChoicesGrow s s := ⟨fun _ _ h => h, fun _ _ h => h⟩

theorem Node.decisionFor_of_record {s : Node} {owner round : ℕ} {bit : Bool}
    (h : s.recordedVerdict owner = some (round, bit)) : s.decisionFor owner = some (owner, bit) := by
  obtain ⟨i, hi, hd⟩ := Option.bind_eq_some_iff.1 h
  simp [Node.decisionFor, hi, hd]

theorem Node.record_of_decisionFor {s : Node} {owner : ℕ} {v : ℕ × Bool}
    (h : s.decisionFor owner = some v) : ∃ r b, s.recordedVerdict owner = some (r, b) ∧ v = (owner, b) := by
  obtain ⟨i, hi, hv⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨r, b⟩, hd, hv'⟩ := Option.bind_eq_some_iff.1 hv
  exact ⟨r, b, Option.bind_eq_some_iff.2 ⟨i, hi, hd⟩, Option.some.inj hv'.symm⟩

theorem ChoicesGrow.verdict {s t : Node} (h : ChoicesGrow s t) (owner : ℕ) (v : ℕ × Bool)
    (old : s.decisionFor owner = some v) : t.decisionFor owner = some v := by
  obtain ⟨r, b, hr, rfl⟩ := Node.record_of_decisionFor old
  exact Node.decisionFor_of_record (h.record owner (r, b) hr)

theorem ChoicesGrow.selected {old new : Node} (h : ChoicesGrow old new) {committee : List ℕ}
    {v : ConsensusVal} (hy : old.selected committee = some v) : new.selected committee = some v := by
  obtain ⟨ds, winner, hd, hw, hp⟩ := selected_evidence hy
  have hvec : ∀ (owners : List ℕ) values, owners.mapM old.decisionFor = some values →
      owners.mapM new.decisionFor = some values := by
    intro owners
    induction owners with
    | nil => intro values heq; exact heq
    | cons owner owners ih =>
      intro values heq
      rw [List.mapM_cons] at heq ⊢
      obtain ⟨x, hx, heq⟩ := Option.bind_eq_some_iff.1 heq
      obtain ⟨xs, hxs, heq⟩ := Option.bind_eq_some_iff.1 heq
      rw [h.verdict owner x hx, ih xs hxs]
      exact heq
  simp [Node.selected, hvec committee ds hd, hw, h.proposal _ _ hp]

theorem lookup_instance_parts (s : Node) (owner other : ℕ) (i : BinaryInstance) :
    (s.putInstance owner i).instances.lookup other =
      if other = owner then some i else s.instances.lookup other := by
  by_cases h : other = owner
  · subst other
    simp [Node.putInstance]
  · have hb : (other == owner) = false := beq_eq_false_iff_ne.2 h
    have filtered : ∀ entries : List (ℕ × BinaryInstance),
        (entries.filter (·.1 != owner)).lookup other = entries.lookup other := by
      intro entries
      induction entries with
      | nil => rfl
      | cons hd tl ih =>
        obtain ⟨key, value⟩ := hd
        by_cases hk : key = owner
        · subst key
          simp [List.filter_cons, List.lookup_cons, hb, ih]
        · simp [List.filter_cons, List.lookup_cons, hk, ih]
    simp [Node.putInstance, List.lookup_cons, hb, h, filtered]

private theorem put_preserves_choices {s : Node} {owner : ℕ} {i : BinaryInstance}
    (h : ∀ record round bit, s.instances.lookup owner = some record →
      record.decision = some (round, bit) → i.decision = some (round, bit)) :
    ChoicesGrow s (s.putInstance owner i) := by
  refine ⟨fun _ _ hp => hp, ?_⟩
  intro other value hd
  unfold Node.recordedVerdict at hd ⊢
  rw [lookup_instance_parts]
  split
  · rename_i heq
    subst other
    obtain ⟨record, hr, hd⟩ := Option.bind_eq_some_iff.1 hd
    obtain ⟨round, bit⟩ := value
    exact h record round bit hr hd
  · exact hd

private theorem ChoicesGrow.emit {s t : Node} (h : ChoicesGrow s t) (owner round : ℕ)
    (phase : Phase) (vote : Option Bool) : ChoicesGrow s (t.emit owner round phase vote) :=
  ⟨h.proposal, h.record⟩

private theorem close_preserves_choices {s : Node} {owner round : ℕ} {i : BinaryInstance}
    {bit decided : Bool} (h : s.instances.lookup owner = some i) :
    ChoicesGrow s (s.closeRound owner { i with round } bit decided) := by
  let result := if decided then i.decision.or (some (round, bit)) else i.decision
  change ChoicesGrow s
    (if result.any (fun v => decide (v.1 < round)) then
      s.putInstance owner { i with round, stage := .finished }
    else (s.putInstance owner ⟨round + 1, .collectEstimates, result⟩).emit
      owner (round + 1) .estimate (some bit))
  split
  · apply put_preserves_choices
    intro record r b hrec hd
    rw [h] at hrec
    cases hrec
    exact hd
  · apply ChoicesGrow.emit
    apply put_preserves_choices
    intro record r b hrec hd
    rw [h] at hrec
    cases hrec
    cases decided <;> simp [result, hd]

theorem ChoicesGrow.ordinary (committee : List ℕ) (f owner : ℕ) (s : Node) {e : Node × ℚ}
    (h : e ∈ (s.advanceOwner committee f owner).outcomes) : ChoicesGrow s e.1 := by
  unfold Node.advanceOwner at h
  split at h
  · rename_i hinactive
    split at h
    · cases List.mem_singleton.1 h
      apply ChoicesGrow.emit
      apply put_preserves_choices
      intro record r b hrec _
      rw [hinactive] at hrec
      cases hrec
    · cases List.mem_singleton.1 h
      exact .refl s
  · rename_i i hi
    dsimp only at h
    split at h
    · cases List.mem_singleton.1 h
      exact .refl s
    · rename_i phase vote _
      cases List.mem_singleton.1 h
      apply ChoicesGrow.emit
      apply put_preserves_choices
      intro record r b hrec hd
      rw [hi] at hrec
      cases hrec
      exact hd
    · cases List.mem_singleton.1 h
      exact close_preserves_choices hi
    · cases List.mem_singleton.1 h
      exact close_preserves_choices hi
    · rcases List.mem_cons.1 h with he | he
      · cases he
        exact close_preserves_choices hi
      · cases List.mem_singleton.1 he
        exact close_preserves_choices hi

theorem ChoicesGrow.recovering (committee : List ℕ) (f owner : ℕ) (s : Node) {e : Node × ℚ}
    (h : e ∈ (s.recoverOrAdvance committee f owner).outcomes) : ChoicesGrow s e.1 := by
  unfold Node.recoverOrAdvance at h
  dsimp only at h
  split at h
  · exact ordinary committee f owner s h
  · rename_i i hi
    split at h
    · exact ordinary committee f owner s h
    · split at h
      · cases List.mem_singleton.1 h
        exact close_preserves_choices hi
      · cases List.mem_singleton.1 h
        exact close_preserves_choices hi
      · rcases List.mem_cons.1 h with he | he
        · cases he
          exact close_preserves_choices hi
        · cases List.mem_singleton.1 he
          exact close_preserves_choices hi
      · exact ordinary committee f owner s h

theorem ChoicesGrow.advance (committee : List ℕ) (f : ℕ) (s : Node) {e : Node × ℚ}
    (h : e ∈ (s.advance committee f).outcomes) : ChoicesGrow s e.1 := by
  unfold Node.advance at h
  dsimp only at h
  split at h
  · have hv := recovering committee f _ { s with cursor := s.cursor + 1 } h
    exact ⟨hv.proposal, hv.record⟩
  · cases List.mem_singleton.1 h
    exact ⟨fun _ _ h => h, fun _ _ h => h⟩

theorem ChoicesGrow.deliver (committee : List ℕ) (id : RbcId) (payload : ByteString) (s : Node) :
    ChoicesGrow s (s.deliver committee id payload) := by
  unfold Node.deliver
  split
  · exact .refl s
  · split
    · split
      · exact ⟨fun _ _ h => remember_preserves_lookup _ _ _ _ _ h, fun _ _ h => h⟩
      · exact .refl s
    · split
      · split
        · exact ⟨fun _ _ h => h, fun _ _ h => h⟩
        · exact .refl s
      · exact .refl s

theorem ChoicesGrow.receiveProgress (committee : List ℕ) (msg : Message) (s : Node) :
    ChoicesGrow s (s.receiveProgress committee msg) := by
  unfold Node.receiveProgress
  split
  · exact .refl s
  · split
    · exact ⟨fun _ _ h => h, fun _ _ h => h⟩
    · exact .refl s

end ConsensusCandidate.ProposalSelection
