import ConsensusCandidate.ProposalSelection.Protocol

namespace ConsensusCandidate.ProposalSelection

variable [ConsensusInputConfig]

private def reportHeight (s : Node) (owner sender : ℕ) : ℕ :=
  ((s.reportedRounds.lookup (owner, sender)).getD 0)

private def supportedHeight (s : Node) (committee : List ℕ) (f owner height : ℕ) : Bool :=
  hasBlockingSet f (committee.filter fun sender => reportHeight s owner sender ≥ height)

private theorem supportedHeight_decreasing (s : Node) (committee : List ℕ) (f owner : ℕ)
    {lower upper : ℕ} (hle : lower ≤ upper) (hu : supportedHeight s committee f owner upper = true) :
    supportedHeight s committee f owner lower = true := by
  have hlen : ∀ members : List ℕ,
      (members.filter fun sender => reportHeight s owner sender ≥ upper).length ≤
        (members.filter fun sender => reportHeight s owner sender ≥ lower).length := by
    intro members
    induction members with
    | nil => exact Nat.le_refl _
    | cons n rest ih =>
      by_cases h : upper ≤ reportHeight s owner n
      · have h' := le_trans hle h
        simpa [h, h'] using Nat.succ_le_succ ih
      · by_cases h' : lower ≤ reportHeight s owner n
        · simpa [h, h'] using le_trans ih (Nat.le_succ _)
        · simpa [h, h'] using ih
  exact decide_eq_true ((of_decide_eq_true hu : _ ≤ _).trans (hlen committee))

private def raiseHeight (s : Node) (committee : List ℕ) (f owner best : ℕ)
    (report : (ℕ × ℕ) × ℕ) : ℕ :=
  if report.1.1 != owner || report.2 ≤ best then best
  else if supportedHeight s committee f owner report.2 then report.2 else best

private theorem raiseHeight_le (s : Node) (committee : List ℕ) (f owner best : ℕ)
    (report : (ℕ × ℕ) × ℕ) : best ≤ raiseHeight s committee f owner best report := by
  unfold raiseHeight
  split
  · exact Nat.le_refl _
  · rename_i h
    split
    · have hh : ¬report.2 ≤ best := by
        intro he
        simp [he] at h
      omega
    · exact Nat.le_refl _

private theorem fold_raises (s : Node) (committee : List ℕ) (f owner height : ℕ)
    (reports : List ((ℕ × ℕ) × ℕ)) :
    height ≤ reports.foldl (raiseHeight s committee f owner) height := by
  induction reports generalizing height with
  | nil => exact Nat.le_refl _
  | cons report reports ih =>
    exact (raiseHeight_le s committee f owner height report).trans (ih _)

private theorem fold_respects_report (s : Node) (committee : List ℕ) (f owner start height : ℕ)
    {reports : List ((ℕ × ℕ) × ℕ)} {sender : ℕ}
    (hm : ((owner, sender), height) ∈ reports)
    (hs : supportedHeight s committee f owner height = true) :
    height ≤ reports.foldl (raiseHeight s committee f owner) start := by
  induction reports generalizing start with
  | nil => cases hm
  | cons report reports ih =>
    rcases List.mem_cons.1 hm with rfl | hm
    · have hint : height ≤ raiseHeight s committee f owner start ((owner, sender), height) := by
        by_cases h : height ≤ start
        · simpa [raiseHeight, h]
        · simp [raiseHeight, h, hs]
      exact hint.trans (fold_raises s committee f owner _ reports)
    · exact ih _ hm

theorem Node.activationRound_atLeast_local (s : Node) (committee : List ℕ) (f owner : ℕ) :
    ((s.instances.lookup owner).getD {}).round ≤ s.activationRound committee f owner :=
  fold_raises s committee f owner _ _

/-- If a blocking set has reported a height at least this large, all reliable
broadcast instances through that height are requested in the next activation. -/
theorem Node.activationRound_atLeast_reported (s : Node) (committee : List ℕ) (f owner height : ℕ)
    (hs : hasBlockingSet f (committee.filter fun sender =>
      ((s.reportedRounds.lookup (owner, sender)).getD 0) ≥ height) = true) :
    height ≤ s.activationRound committee f owner := by
  by_cases hh : height = 0
  · omega
  · let supporters := committee.filter fun sender => reportHeight s owner sender ≥ height
    have hlen : f + 1 ≤ supporters.length := of_decide_eq_true hs
    have nonempty : supporters ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    have hExists : ∃ sender ∈ supporters, ∀ member ∈ supporters,
        reportHeight s owner sender ≤ reportHeight s owner member := by
      let ranks := supporters.map (reportHeight s owner)
      have hranks : ranks ≠ [] := by simpa [ranks] using nonempty
      let smallest := ranks.min hranks
      have hmem : smallest ∈ ranks := List.min_mem _
      obtain ⟨n, hn, hr⟩ := List.mem_map.1 hmem
      refine ⟨n, hn, fun m hm => ?_⟩
      rw [hr]
      exact List.min_le_of_mem (List.mem_map_of_mem hm)
    obtain ⟨least, hleast, hmin⟩ := hExists
    let target := reportHeight s owner least
    have htarget : height ≤ target := of_decide_eq_true (List.mem_filter.1 hleast).2
    have same : (committee.filter fun sender => reportHeight s owner sender ≥ target) =
        supporters := by
      apply List.filter_congr
      intro sender hm
      apply Bool.eq_iff_iff.2
      constructor
      · intro h
        exact decide_eq_true (htarget.trans (of_decide_eq_true h))
      · intro h
        exact decide_eq_true (hmin sender (List.mem_filter.2 ⟨hm, h⟩))
    have hsupport : supportedHeight s committee f owner target = true := by
      unfold supportedHeight
      rw [same]
      exact hs
    have hm : ((owner, least), target) ∈ s.reportedRounds := by
      cases h : s.reportedRounds.lookup (owner, least) with
      | none =>
        have zero : target = 0 := by simp [target, reportHeight, h]
        omega
      | some value =>
        have heq : target = value := by simp [target, reportHeight, h]
        obtain ⟨before, after, he, _⟩ := List.lookup_eq_some_iff.1 h
        simp [he, heq]
    exact htarget.trans (fold_respects_report s committee f owner _ target hm hsupport)

theorem Node.activation_ballot (s : Node) (committee : List ℕ) (f sender owner round : ℕ)
    (phase : Phase) (hs : sender ∈ committee) (ho : owner ∈ committee)
    (hr : round ≤ s.activationRound committee f owner) :
    (sender, ballotTag owner round phase) ∈ s.activations committee f := by
  unfold Node.activations
  apply List.mem_flatMap.2
  refine ⟨sender, hs, List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, ?_, rfl⟩)⟩
  apply List.mem_flatMap.2
  refine ⟨owner, ho, List.mem_flatMap.2 ⟨round, List.mem_range.2 (by omega), ?_⟩⟩
  cases phase <;> simp

theorem Node.activation_proposal (s : Node) (committee : List ℕ) (f sender : ℕ)
    (hs : sender ∈ committee) : (sender, [0]) ∈ s.activations committee f := by
  unfold Node.activations
  exact List.mem_flatMap.2 ⟨sender, hs, List.mem_cons_self⟩

end ConsensusCandidate.ProposalSelection
