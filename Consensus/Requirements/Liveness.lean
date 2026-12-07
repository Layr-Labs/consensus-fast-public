import Consensus.Spec.Refinement
import Consensus.Requirements.Inputs

/-! Probability-one termination in the upstream finite-distribution trace model.
Every positive rational error tolerance has a finite horizon with failure probability
at most that error. No candidate-specific success rate or delay formula is fixed here. -/
namespace Consensus
open Byzantine
variable [ConsensusInputConfig] [ConsensusParticipant] [ConsensusNodeAssump] [AsksConfig]

def Termination (I : MvaImpl) (R : MvaRefinement I) : Prop :=
  ∀ (m : ℕ → List (Dist I.State)) (bigStep smallStep : ℕ),
    FairNetworkTrace I m bigStep smallStep →
    ∀ (mM : ℕ → List (Dist MvaState)), SegmentTrace mvaProbSem mM →
      SgtRefinement m mM R.refine →
      ∀ voteDelay, BoundedEventual mM ValidationSpread voteDelay →
        ∀ ε : ℚ, 0 < ε → ∃ t,
          BoundedProbEventual mM (fun st st' => AllProposed st → AllReturned st')
            (1 - ε) t

end Consensus
