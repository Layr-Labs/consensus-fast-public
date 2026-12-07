import Consensus.Spec.Refinement

/-! Fixed safety requirements, independent of every candidate proof. -/
namespace Consensus
open Semantics
variable [ConsensusInputConfig] [ConsensusParticipant] [ConsensusParticipantIsByz] [AsksConfig]

/-- Honest outputs agree, including outputs observed at different points in an execution. -/
def Agreement (I : MvaImpl) : Prop :=
  ∀ st st', I.sem.ValidState st → I.sem.Reachable st st' →
    ∀ n n' v v', n ∈ participants → nodeIsByz n = false →
      n' ∈ participants → nodeIsByz n' = false →
      I.tryReturn n (I.node st n) = some v →
      I.tryReturn n' (I.node st' n') = some v' → v = v'

/-- A returned value was proposed and was validated by the returning honest node.
The refinement obligations fix how input and return events update the abstract history. -/
def Validity (I : MvaImpl) (R : MvaRefinement I) : Prop :=
  ∀ st stM, I.sem.ValidState st → mvaSem.ValidState stM → R.refine st stM →
    ∀ n v, n ∈ participants → nodeIsByz n = false →
      I.tryReturn n (I.node st n) = some v →
      v ∈ stM.proposals.map Prod.snd ∧ (n, v) ∈ stM.validVotes

end Consensus
