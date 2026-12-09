import ConsensusCandidate.ProposalSelection.Protocol

namespace ConsensusCandidate

/-- The submitted executable uses proposal broadcast and local-coin binary agreement. -/
def protocol (p : Consensus.Parameters) : @MvaImpl p.input :=
  ProposalSelection.protocol p

end ConsensusCandidate
