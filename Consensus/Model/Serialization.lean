import Consensus.Model.Config
import Consensus.Model.Network

/-- Serialization of consensus values, used to broadcast them through reliable broadcast. -/
class ConsensusValSerial [ConsensusInputConfig] where
  encode : ConsensusVal → ByteString
  decode : ByteString → Option ConsensusVal
  decode_encode : ∀ v, decode (encode v) = some v
