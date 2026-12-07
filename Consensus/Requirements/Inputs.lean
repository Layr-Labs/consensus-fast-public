import Consensus.Spec.MVA
import Consensus.Requirements.Fairness

namespace Consensus
open Byzantine
variable [ConsensusInputConfig] [ConsensusParticipant] [ConsensusNodeAssump]

/-- The propagation of valid votes in MVA: a value validated or proposed by an honest node is
validated by every honest node. -/
def ValidationSpread (sM sM' : MvaState) : Prop :=
  ∀ h n v, h ∈ participants → nodeIsByz h = false → n ∈ participants → nodeIsByz n = false →
    ((h, v) ∈ sM.validVotes ∨ (h, v) ∈ sM.proposals) → (n, v) ∈ sM'.validVotes


/-- All honest parties have supplied their proposal. -/
def AllProposed (st : MvaState) : Prop :=
  ∀ n, n ∈ participants → nodeIsByz n = false → ∃ v, (n, v) ∈ st.proposals

/-- All honest parties have returned the consensus value. -/
def AllReturned (st : MvaState) : Prop :=
  ∀ n, n ∈ participants → nodeIsByz n = false → n ∈ st.returns

end Consensus
