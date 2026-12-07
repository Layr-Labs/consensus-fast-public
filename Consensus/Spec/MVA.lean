import Consensus.Model.Distributions
import Consensus.Model.Config
import Consensus.Model.Network
import Consensus.Crypto.SecretSharing
import Consensus.Crypto.CRH

/-!
# Multi-valued agreement

Port of `specs/MVA.v`.

The specification keeps track of the valid votes, the proposals, the agreed value (once set),
and the nodes that have returned.

The last part (`MvaImpl`, `MvaRefinement`) defines what an implementation of MVA is. Unlike the
`MVAImpl` section of the Rocq development, an implementation is structured as a message-passing
system: it consists of per-node state and handlers, and its global state (`ImplState`) consists of
a `NetState` (see `Consensus.Model.Network`) and the states of the secret sharing
(`Consensus.Crypto.SecretSharing`) and hash (`Consensus.Crypto.CRH`) functionalities.
-/

open Semantics

section MVA

variable [ConsensusInputConfig]

structure MvaState where
  validVotes : List (ℕ × ConsensusVal)
  proposals : List (ℕ × ConsensusVal)
  value : Option ConsensusVal
  returns : List ℕ

namespace MvaState

def init : MvaState where
  validVotes := []
  proposals := []
  value := none
  returns := []

def addValidVote (nid : ℕ) (v : ConsensusVal) (st : MvaState) : MvaState :=
  { st with validVotes := (nid, v) :: st.validVotes }

def propose (nid : ℕ) (v : ConsensusVal) (st : MvaState) : MvaState :=
  { st with proposals := (nid, v) :: st.proposals }

def setValue (v : ConsensusVal) (st : MvaState) : MvaState :=
  { st with value := some v }

/-- Node `nid` returns (Rocq: `mva_return`). -/
def addReturn (nid : ℕ) (st : MvaState) : MvaState :=
  { st with returns := nid :: st.returns }

end MvaState

variable [ConsensusParticipant] [ConsensusParticipantIsByz]

inductive MvaStep : MvaState → MvaState → Prop
  | addValidVote {nid v st} : nid ∈ participants → MvaStep st (st.addValidVote nid v)
  | propose {nid v st} : nid ∈ participants →
      (nodeIsByz nid = false → nid ∉ st.proposals.map Prod.fst) → MvaStep st (st.propose nid v)
  | setValue {v st} : st.value = none → v ∈ st.proposals.map Prod.snd →
      MvaStep st (st.setValue v)
  | addReturn {nid v st} : st.value = some v → (nid, v) ∈ st.validVotes →
      MvaStep st (st.addReturn nid)

def mvaSem : Semantics MvaState := ⟨MvaState.init, MvaStep⟩

/-- The local (adversary-controlled) probabilistic steps of MVA. -/
inductive MvaProbLStep : MvaState → Dist MvaState → Prop
  | setValue {v st} : st.value = none → v ∈ st.proposals.map Prod.snd →
      MvaProbLStep st [(st.setValue v, 1)]
  | byzPropose {nid v st} : nid ∈ participants → nodeIsByz nid = true →
      MvaProbLStep st [(st.propose nid v, 1)]

def mvaProbLSem : ProbSemantics mvaSem where
  transition := MvaProbLStep
  transition_valid st d h := by
    cases h with
    | setValue h1 h2 => exact (single_transition_valid (sem := mvaSem) (MvaStep.setValue h1 h2)).1
    | byzPropose h1 h2 => exact (single_transition_valid (sem := mvaSem)
        (MvaStep.propose h1 fun h => by simp [h] at h2)).1
  transition_reachable st d h := by
    cases h with
    | setValue h1 h2 => exact (single_transition_valid (sem := mvaSem) (MvaStep.setValue h1 h2)).2
    | byzPropose h1 h2 => exact (single_transition_valid (sem := mvaSem)
        (MvaStep.propose h1 fun h => by simp [h] at h2)).2

/-- All probabilistic steps of MVA. -/
inductive MvaProbStep : MvaState → Dist MvaState → Prop
  | addValidVote {nid v st} : nid ∈ participants → MvaProbStep st [(st.addValidVote nid v, 1)]
  | propose {nid v st} : nid ∈ participants →
      (nodeIsByz nid = false → nid ∉ st.proposals.map Prod.fst) →
      MvaProbStep st [(st.propose nid v, 1)]
  | setValue {v st} : st.value = none → v ∈ st.proposals.map Prod.snd →
      MvaProbStep st [(st.setValue v, 1)]
  | addReturn {nid v st} : st.value = some v → (nid, v) ∈ st.validVotes →
      MvaProbStep st [(st.addReturn nid, 1)]

private theorem mva_prob_step_single {st : MvaState} {d : Dist MvaState} (h : MvaProbStep st d) :
    ∃ st', d = [(st', 1)] ∧ MvaStep st st' := by
  cases h with
  | addValidVote h1 => exact ⟨_, rfl, .addValidVote h1⟩
  | propose h1 h2 => exact ⟨_, rfl, .propose h1 h2⟩
  | setValue h1 h2 => exact ⟨_, rfl, .setValue h1 h2⟩
  | addReturn h1 h2 => exact ⟨_, rfl, .addReturn h1 h2⟩

def mvaProbSem : ProbSemantics mvaSem where
  transition := MvaProbStep
  transition_valid st d h := by
    obtain ⟨st', rfl, hstep⟩ := mva_prob_step_single h
    exact (single_transition_valid (sem := mvaSem) hstep).1
  transition_reachable st d h := by
    obtain ⟨st', rfl, hstep⟩ := mva_prob_step_single h
    exact (single_transition_valid (sem := mvaSem) hstep).2

end MVA
