import ConsensusCandidate.Specs.DasProtocol
import ConsensusCandidate.Specs.DasRefinement
import ConsensusCandidate.Specs.DasRoundRefinement
import ConsensusCandidate.Specs.IndexCoverGatherRefinement

/-!
# The complete Das protocol

Composition of the refinement links of the Das protocol into a refinement of multi-valued agreement
by an implementation that only uses authenticated communication, the secret sharing functionality
(`Consensus.Crypto.SecretSharing`) and the hash functionality (`Consensus.Crypto.CRH`):

1. `Das.impl f` (`ConsensusCandidate.Specs.Das`) implements MVA using reliable broadcast and TRO
   (`Das.dasRefinement`);
2. TRO is implemented by one Das round per instance, `DasRound.impl f`, which uses ICG
   (`DasRound.dasRoundRefinement`, `MvaWithRbcTroRefinement.toIcgRefinement`);
3. ICG is implemented by `IndexCoverGather.impl` over authenticated communication
   (`IndexCoverGather.refinement`, `MvaWithRbcIcgRefinement.toRbcRefinement`);
4. reliable broadcast is implemented by Bracha's protocol (`MvaWithRBCRefinement.toMvaRefinement`).

The configuration is the standard one (`3f + 1` participants, exactly `2f + 1` of them honest), and
every reconstruction quorum of secret sharing is a weak quorum.
-/

open Byzantine

namespace Das

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [AsksConfig]

/-- The complete Das protocol refines multi-valued agreement. -/
def fullRefinement (f : ℕ) [StandardConfig f]
    (honest_node_2f_plus_1 :
      (participants.filter (nodeAssump · = .honest)).length = 2 * f + 1)
    (hquorums : DasRound.ReconstructionQuorumsAreWeak) :
    MvaRefinement (fullImpl f) :=
  letI : TroConfig := Das.troConfig f
  letI : ConsensusAssump := standard_assump f honest_node_2f_plus_1
  (((dasRefinement f honest_node_2f_plus_1).toIcgRefinement
    (DasRound.dasRoundRefinement f honest_node_2f_plus_1 hquorums)).toRbcRefinement
      IndexCoverGather.refinement).toMvaRefinement

end Das
