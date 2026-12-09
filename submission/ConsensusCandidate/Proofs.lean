import ConsensusCandidate.Protocol
import ConsensusCandidate.ProposalSelection.Termination

namespace ConsensusCandidate

/-- The executable and the certified protocol share the same definition. -/
theorem certificate : Consensus.Certificate protocol := by
  change Consensus.Certificate ProposalSelection.protocol
  exact ProposalSelection.certificate

end ConsensusCandidate
