import Consensus.Model.Config

/-!
# Benign-fault configurations

Port of `specs/ConfigBenign.v`.

Nodes are classified into "normal" and "faulty" ones. Normal nodes are guaranteed to respond to
messages upon receiving them. Faulty nodes still follow the protocol honestly, but are not
guaranteed to respond to messages, although they can still do so.

Everything lives in the namespace `Benign` (the byzantine counterpart is in `Byzantine`).
The instance `Benign.participantIsByz` is scoped, so it is only active after `open Benign`.
-/

namespace Benign

inductive NodeType
  | normal
  | faulty
  deriving DecidableEq, Repr

class ConsensusNodeAssump where
  nodeAssump : ℕ → NodeType

export ConsensusNodeAssump (nodeAssump)

/-- In a benign configuration, no node is byzantine. -/
scoped instance participantIsByz : ConsensusParticipantIsByz := ⟨fun _ => false⟩

class ConsensusCommittee where
  quorums : List (List ℕ)

export ConsensusCommittee (quorums)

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

variable [ConsensusParticipant] [ConsensusNodeAssump]

/-- The normal participants. -/
def normalSet : List ℕ := participants.filter (nodeAssump · = .normal)

omit [ConsensusCommittee] in
theorem normal_set_correct (nid : ℕ) :
    nid ∈ normalSet ↔ nid ∈ participants ∧ nodeAssump nid = .normal := by
  simp [normalSet]

class ConsensusAssump : Prop where
  committee_valid : ∀ q ∈ quorums, ∀ nid ∈ q, nid ∈ participants
  committee_safe : ∀ q ∈ quorums, ∃ nid ∈ q, nodeAssump nid = .normal
  committee_live : ∃ q ∈ quorums, ∀ nid ∈ q, nodeAssump nid = .normal
  committee_overlap : ∀ q ∈ quorums, ∀ q' ∈ quorums, ∃ nid ∈ q, nid ∈ q'

variable [ConsensusAssump]

theorem quorum_overlap_exists_honest {q q' : List ℕ} :
    IsQuorum q → IsQuorum q' → ∃ nid ∈ q, nid ∈ q' := by
  rintro ⟨qm1, hqm1, hsub1⟩ ⟨qm2, hqm2, hsub2⟩
  obtain ⟨nid, h1, h2⟩ := ConsensusAssump.committee_overlap qm1 hqm1 qm2 hqm2
  exact ⟨nid, hsub1 h1, hsub2 h2⟩

theorem quorum_exists_normal {q : List ℕ} :
    IsQuorum q → ∃ nid ∈ q, nodeAssump nid = .normal := by
  rintro ⟨qm, hqm, hsub⟩
  obtain ⟨nid, h1, h2⟩ := ConsensusAssump.committee_safe qm hqm
  exact ⟨nid, hsub h1, h2⟩

theorem normal_set_quorum : IsQuorum normalSet := by
  obtain ⟨q, hq, hnormal⟩ := ConsensusAssump.committee_live (self := ‹_›)
  refine ⟨q, hq, fun x hx => ?_⟩
  exact (normal_set_correct x).2 ⟨ConsensusAssump.committee_valid q hq x hx, hnormal x hx⟩

theorem normal_set_nonempty : ∃ nid, nid ∈ normalSet := by
  obtain ⟨nid, hnid, -⟩ := quorum_exists_normal normal_set_quorum
  exact ⟨nid, hnid⟩

end Quorum

end Benign
