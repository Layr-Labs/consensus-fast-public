import Consensus.Model.Config

/-!
# Byzantine-fault configurations

Port of `specs/ConfigByzantine.v`.

Nodes are classified into "honest" and "byzantine" ones. Byzantine nodes can send *any* message.
Two quorums intersect on at least one honest node. A "weak quorum" (called a core set in the
SureDistrib paper) has at least one honest node. Each quorum has a weak quorum subset consisting
fully of honest nodes.

Although not formalized here, we may consider more general configurations where there are `e`
byzantine nodes and `f` honest but faulty nodes. Then in general we need `3e + 2f + 1` total nodes.
In that case, we need three notions of quorums:
* A full quorum is a set of `2e + f + 1` nodes.
* A weak quorum is a set of `e + f + 1` nodes.
* A blocking set is a set of `e + 1` nodes.
A full quorum and a weak quorum always intersect on at least one honest node. A full quorum always
has a weak quorum subset having only honest nodes, and also a blocking subset having only
non-faulty nodes.

Everything lives in the namespace `Byzantine` (the benign counterpart is in `Benign`).
The instance `Byzantine.participantIsByz` is scoped, so it is only active after `open Byzantine`.
-/

namespace Byzantine

inductive NodeType
  | honest
  | byzantine
  deriving DecidableEq, Repr

class ConsensusNodeAssump where
  nodeAssump : ℕ → NodeType

export ConsensusNodeAssump (nodeAssump)

class ConsensusCommittee where
  quorums : List (List ℕ)
  weakQuorums : List (List ℕ)

export ConsensusCommittee (quorums weakQuorums)

section NodeType

variable [ConsensusNodeAssump]

scoped instance participantIsByz : ConsensusParticipantIsByz :=
  ⟨fun nid => decide (nodeAssump nid = .byzantine)⟩

theorem node_is_byz_true (nid : ℕ) : nodeIsByz nid = true ↔ nodeAssump nid = .byzantine := by
  simp [nodeIsByz]

theorem node_is_byz_false (nid : ℕ) : nodeIsByz nid = false ↔ nodeAssump nid = .honest := by
  cases h : nodeAssump nid <;> simp [nodeIsByz, h]

end NodeType

section Quorum

variable [ConsensusCommittee]

/-- A set of voters is a quorum if it contains one of the committee quorums. -/
def IsQuorum (voters : List ℕ) : Prop := ∃ q ∈ quorums, q ⊆ voters

instance (voters : List ℕ) : Decidable (IsQuorum voters) :=
  decidable_of_iff (quorums.any fun q => q.all (· ∈ voters)) (by simp [IsQuorum, List.subset_def])

theorem is_quorum_superset {voters voters' : List ℕ} :
    IsQuorum voters → voters ⊆ voters' → IsQuorum voters' := by
  rintro ⟨q, hq, hsub⟩ hincl
  exact ⟨q, hq, hsub.trans hincl⟩

/-- A set of voters is a weak quorum if it contains one of the committee weak quorums. -/
def IsWeakQuorum (voters : List ℕ) : Prop := ∃ q ∈ weakQuorums, q ⊆ voters

instance (voters : List ℕ) : Decidable (IsWeakQuorum voters) :=
  decidable_of_iff (weakQuorums.any fun q => q.all (· ∈ voters))
    (by simp [IsWeakQuorum, List.subset_def])

theorem is_weak_quorum_superset {voters voters' : List ℕ} :
    IsWeakQuorum voters → voters ⊆ voters' → IsWeakQuorum voters' := by
  rintro ⟨q, hq, hsub⟩ hincl
  exact ⟨q, hq, hsub.trans hincl⟩

variable [ConsensusParticipant] [ConsensusNodeAssump]

/-- The honest participants. -/
def honestSet : List ℕ := participants.filter (nodeAssump · = .honest)

omit [ConsensusCommittee] in
theorem honest_set_correct (nid : ℕ) :
    nid ∈ honestSet ↔ nid ∈ participants ∧ nodeAssump nid = .honest := by
  simp [honestSet]

class ConsensusAssump : Prop where
  committee_valid : ∀ q ∈ quorums, ∀ nid ∈ q, nid ∈ participants
  committee_safe : ∀ q ∈ quorums,
    ∃ wq ∈ weakQuorums, wq ⊆ q ∧ ∀ nid ∈ wq, nodeAssump nid = .honest
  committee_live : ∃ q ∈ quorums, ∀ nid ∈ q, nodeAssump nid = .honest
  committee_weak_valid : ∀ wq ∈ weakQuorums, ∀ nid ∈ wq, nid ∈ participants
  committee_weak_safe : ∀ q ∈ quorums, ∀ wq ∈ weakQuorums, ∃ nid ∈ q, nid ∈ wq

variable [ConsensusAssump]

theorem quorum_overlap_exists_honest {q q' : List ℕ} :
    IsQuorum q → IsQuorum q' → ∃ nid ∈ q, nid ∈ q' ∧ nodeAssump nid = .honest := by
  rintro ⟨qm1, hqm1, hsub1⟩ ⟨qm2, hqm2, hsub2⟩
  obtain ⟨wq, hwq, hwsub, hhonest⟩ := ConsensusAssump.committee_safe qm1 hqm1
  obtain ⟨nid, h1, h2⟩ := ConsensusAssump.committee_weak_safe qm2 hqm2 wq hwq
  exact ⟨nid, hsub1 (hwsub h2), hsub2 h1, hhonest nid h2⟩

theorem quorum_exists_honest {q : List ℕ} :
    IsQuorum q → ∃ nid ∈ q, nodeAssump nid = .honest := by
  intro hq
  obtain ⟨nid, h1, -, h2⟩ := quorum_overlap_exists_honest hq hq
  exact ⟨nid, h1, h2⟩

theorem weak_quorum_exists_honest {wq : List ℕ} :
    IsWeakQuorum wq → ∃ nid ∈ wq, nodeAssump nid = .honest := by
  rintro ⟨wqm, hwqm, hsub⟩
  obtain ⟨q, hq, hhonest⟩ := ConsensusAssump.committee_live (self := ‹_›)
  obtain ⟨nid, h1, h2⟩ := ConsensusAssump.committee_weak_safe q hq wqm hwqm
  exact ⟨nid, hsub h2, hhonest nid h1⟩

theorem quorum_exists_honest_weak_quorum {q : List ℕ} :
    IsQuorum q → ∃ wq, IsWeakQuorum wq ∧ wq ⊆ q ∧
      ∀ nid ∈ wq, nid ∈ participants ∧ nodeAssump nid = .honest := by
  rintro ⟨qm, hqm, hsub⟩
  obtain ⟨wq, hwq, hwsub, hhonest⟩ := ConsensusAssump.committee_safe qm hqm
  exact ⟨wq, ⟨wq, hwq, List.Subset.refl _⟩, hwsub.trans hsub, fun nid hnid =>
    ⟨ConsensusAssump.committee_valid qm hqm nid (hwsub hnid), hhonest nid hnid⟩⟩

theorem quorum_is_weak_quorum {q : List ℕ} : IsQuorum q → IsWeakQuorum q := by
  intro hq
  obtain ⟨wq, hwq, hsub, -⟩ := quorum_exists_honest_weak_quorum hq
  exact is_weak_quorum_superset hwq hsub

theorem quorum_weak_quorum_overlap {q wq : List ℕ} :
    IsQuorum q → IsWeakQuorum wq → ∃ nid ∈ q, nid ∈ wq := by
  rintro ⟨qm, hqm, hsub⟩ ⟨wqm, hwqm, hwsub⟩
  obtain ⟨nid, h1, h2⟩ := ConsensusAssump.committee_weak_safe qm hqm wqm hwqm
  exact ⟨nid, hsub h1, hwsub h2⟩

theorem honest_set_quorum : IsQuorum honestSet := by
  obtain ⟨q, hq, hhonest⟩ := ConsensusAssump.committee_live (self := ‹_›)
  refine ⟨q, hq, fun x hx => ?_⟩
  exact (honest_set_correct x).2 ⟨ConsensusAssump.committee_valid q hq x hx, hhonest x hx⟩

theorem honest_set_nonempty : ∃ nid, nid ∈ honestSet := by
  obtain ⟨nid, hnid, -⟩ := quorum_exists_honest honest_set_quorum
  exact ⟨nid, hnid⟩

end Quorum

end Byzantine
