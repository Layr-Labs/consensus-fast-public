import Consensus
import Consensus.Support.Safety
import ConsensusCandidate.Protocol
import ConsensusCandidate.Liveness.Termination

namespace ConsensusCandidate

/-- The bundled protocol satisfies the organizer-owned contract for every
permitted environment: refinement and termination transfer from the upstream
protocol by expansion of bundles into their components. -/
theorem certificate : Consensus.Certificate protocol := by
  intro p
  letI : ConsensusInputConfig := p.input
  letI : ConsensusValSerial := p.serialization
  letI : ConsensusParticipant := Byzantine.standardParticipant p.f
  letI : Byzantine.ConsensusCommittee := Byzantine.standardCommittee p.f
  letI : AsksConfig := p.asks
  intro faults
  letI : Byzantine.ConsensusNodeAssump := faults.assignment
  letI : ConsensusParticipantIsByz := Byzantine.participantIsByz
  let R := Bundle.refinement
    (Das.fullRefinement p.f faults.honestCount p.reconstructionWeak)
  refine ⟨R, R.agreement, R.validity, ?_⟩
  exact Bundle.termination _
    (Das.full_termination p.f faults.honestCount p.reconstructionWeak
      p.quorumReconstruction p.randomRange)

end ConsensusCandidate
