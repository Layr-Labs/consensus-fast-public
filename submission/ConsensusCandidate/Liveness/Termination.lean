import Consensus.Requirements.Liveness
import ConsensusCandidate.Liveness.DasLivenessLink
import Mathlib.Algebra.Order.Archimedean.Basic

namespace Das
open Byzantine
variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant]
  [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig]

/-- The finite geometric tail bound proves the fixed epsilon/horizon termination requirement. -/
theorem full_termination (f : ℕ) [StandardConfig f]
    (h2f : (participants.filter (nodeAssump · = .honest)).length = 2 * f + 1)
    (hquorums : DasRound.ReconstructionQuorumsAreWeak)
    (hrecons : ∀ q, IsQuorum q → IsReconsQuorum q) (hN : 2 ≤ asksIntMax) :
    Consensus.Termination (fullImpl f) (fullRefinement f h2f hquorums) := by
  intro m bigStep smallStep hfair mM sgtM hrefM voteDelay hspread ε hε
  let g : ℚ := hopeG asksIntMax (2 * f + 1) f 0
  have hg : 0 < g := hope_g_pos asksIntMax (2 * f + 1) f hN (by omega)
  have hg1 : g ≤ 1 := qsc_hope_g_le_1 asksIntMax (2 * f + 1) f 0
    (by omega) (by omega) (by omega)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (show 1 - g < 1 by linarith)
  refine ⟨dasProbDelay bigStep smallStep voteDelay k, ?_⟩
  exact bounded_prob_eventual_weaken sgtM (by dsimp [g] at hk; linarith)
    (das_mva_prob_return f h2f hquorums hrecons hfair sgtM hrefM hspread k)

end Das
