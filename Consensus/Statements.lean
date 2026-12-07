import Consensus.Protocol
import Consensus.Correctness

namespace Consensus
/-- Every public configuration and every faulty set of the fixed size must have one
refinement witness establishing safety and termination for this protocol. The same
witness is used by validity and liveness. No additional premises may be supplied. -/
def Certificate (submission : Submission) : Prop :=
  ∀ p : Parameters,
    letI : ConsensusInputConfig := p.input
    letI : ConsensusParticipant := Byzantine.standardParticipant p.f
    letI : Byzantine.ConsensusCommittee := Byzantine.standardCommittee p.f
    letI : AsksConfig := p.asks
    ∀ faults : Faults p,
      letI : Byzantine.ConsensusNodeAssump := faults.assignment
      letI : ConsensusParticipantIsByz := Byzantine.participantIsByz
      ∃ R : MvaRefinement (submission p),
        Agreement (submission p) ∧ Validity (submission p) R ∧ Termination (submission p) R
end Consensus
