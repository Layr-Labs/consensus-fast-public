import Consensus.Protocol
import ConsensusCandidate.Bundle

namespace ConsensusCandidate

/-- The full upstream protocol, with the payloads of each `send` step bundled
into a single datagram (`Bundle.impl`). Its handlers receive only public
parameters. -/
def protocol (p : Consensus.Parameters) : @MvaImpl p.input :=
  letI : ConsensusInputConfig := p.input
  letI : ConsensusValSerial := p.serialization
  letI : ConsensusParticipant := Byzantine.standardParticipant p.f
  letI : Byzantine.ConsensusCommittee := Byzantine.standardCommittee p.f
  letI : Byzantine.ConsensusNodeAssump := ⟨fun _ => .honest⟩
  letI : AsksConfig := p.asks
  Bundle.impl (Das.fullImpl p.f)

end ConsensusCandidate
