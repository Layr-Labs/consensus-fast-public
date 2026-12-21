import ConsensusCandidate.Specs.Das
import ConsensusCandidate.Specs.DasRound
import ConsensusCandidate.Specs.IndexCoverGather

open Byzantine

namespace Das
variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [AsksConfig]

/-- The complete Das protocol: `Das.impl f` with TRO implemented by `DasRound.impl f`, ICG by
`IndexCoverGather.impl` and reliable broadcast by Bracha's protocol. -/
@[reducible] def fullImpl (f : ℕ) [StandardConfig f] : MvaImpl :=
  letI : TroConfig := Das.troConfig f
  (((Das.impl f).withTro (DasRound.impl f)).withIcg IndexCoverGather.impl).withBracha

end Das
