import Mathlib.Data.Nat.Notation

/-!
# Consensus configurations

Port of `specs/Config.v`.
-/

/-- The type of values agreed upon by a consensus protocol. -/
class ConsensusInputConfig where
  ConsensusVal : Type
  consensusValDecEq : DecidableEq ConsensusVal

export ConsensusInputConfig (ConsensusVal)

attribute [instance_reducible, instance] ConsensusInputConfig.consensusValDecEq

/-- The (identifiers of the) nodes participating in the protocol. -/
class ConsensusParticipant where
  participants : List ℕ

export ConsensusParticipant (participants)

/-- We don't want to define two versions of MVA and TRO based on benign/byzantine, but we do need
to know which participants are byzantine to define the local moves. Therefore, this class tells
which participants are byzantine. -/
class ConsensusParticipantIsByz where
  nodeIsByz : ℕ → Bool

export ConsensusParticipantIsByz (nodeIsByz)
