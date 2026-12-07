import Lake
open Lake DSL

package «consensus-fast» where
  leanOptions := #[⟨`relaxedAutoImplicit, false⟩, ⟨`maxSynthPendingDepth, 3⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "56a005855ea17e0b0958f73ec801ae140b0a1679"

lean_lib Consensus
lean_lib ConsensusTests
lean_lib ConsensusCandidate where
  srcDir := "submission"
lean_lib Solution where
  srcDir := "submission"

-- Fixed organizer export module; imports the candidate only for extraction.
lean_lib ConsensusSim where
  srcDir := "simulator/adapter"
