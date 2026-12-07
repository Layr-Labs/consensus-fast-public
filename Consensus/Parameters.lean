import Consensus.Model.ConfigByzantineStandard
import Consensus.Model.Serialization
import Consensus.Crypto.SecretSharing

/-! Public parameters and the frozen static fault model. Protocols never receive the faulty set. -/
namespace Consensus

structure Parameters where
  f : ℕ
  input : ConsensusInputConfig
  serialization : @ConsensusValSerial input
  asks : AsksConfig
  /-- Needed for strictly positive success probability in the imported baseline. -/
  randomRange : 2 ≤ asks.asksIntMax
  reconstructionWeak : ∀ q, asks.IsReconsQuorum q →
    @Byzantine.IsWeakQuorum (Byzantine.standardCommittee f) q
  quorumReconstruction : ∀ q,
    @Byzantine.IsQuorum (Byzantine.standardCommittee f) q → asks.IsReconsQuorum q

/-- Any static assignment with exactly the upstream number of honest participants. -/
structure Faults (p : Parameters) where
  assignment : Byzantine.ConsensusNodeAssump
  honestCount :
    ((List.range (3 * p.f + 1)).filter
      (assignment.nodeAssump · = .honest)).length = 2 * p.f + 1

end Consensus
