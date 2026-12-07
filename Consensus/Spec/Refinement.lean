import Consensus.Protocol.Interface

open Semantics

section
variable [ConsensusInputConfig]
variable [ConsensusParticipant] [ConsensusParticipantIsByz] [AsksConfig]

/-- The distribution `D` of implementation states refines zero or more local steps of MVA from
`st_mva`: there is a distribution `D'` reachable from `st_mva` by local MVA steps, whose elements
correspond one-to-one to those of `D`, with refined states and equal probabilities. -/
abbrev RefinesLocalSteps {S : Type*} :=
  RefinesLocalSteps' mvaProbLSem (S := S)

/-- A refinement relation from the implementation `I` to the MVA specification. Starting from
related valid states:
* `addValidVote` and `propose` by an honest node must refine the corresponding MVA step (a
  stuttering step if the node has already proposed);
* every local step (`MvaImpl.LocalProbStep`) must refine zero or more local MVA steps;
* if `tryReturn` returns `some v` for an honest node, then the MVA step in which the node returns
  `v` is allowed, and refined by the implementation state in which the node has been informed of
  its return (`MvaImpl.doReturn`). -/
structure MvaRefinement (I : MvaImpl) where
  refine : I.State → MvaState → Prop
  refine_init : refine I.init MvaState.init
  refine_add_valid_vote : ∀ nid v st st_mva,
    I.sem.ValidState st → mvaSem.ValidState st_mva → refine st st_mva →
    nid ∈ participants → nodeIsByz nid = false →
    refine (I.doAddValidVote nid v st) (st_mva.addValidVote nid v)
  refine_propose : ∀ nid v st st_mva,
    I.sem.ValidState st → mvaSem.ValidState st_mva → refine st st_mva →
    nid ∈ participants → nodeIsByz nid = false →
    refine (I.doPropose nid v st)
      (if nid ∈ st_mva.proposals.map Prod.fst then st_mva else st_mva.propose nid v)
  refine_local : ∀ st st_mva D,
    I.sem.ValidState st → mvaSem.ValidState st_mva → refine st st_mva →
    I.LocalProbStep st D → RefinesLocalSteps refine st_mva D
  refine_try_return : ∀ nid v st st_mva,
    I.sem.ValidState st → mvaSem.ValidState st_mva → refine st st_mva →
    nid ∈ participants → nodeIsByz nid = false → I.tryReturn nid (I.node st nid) = some v →
    st_mva.value = some v ∧ (nid, v) ∈ st_mva.validVotes ∧
      refine (I.doReturn nid st) (st_mva.addReturn nid)

end
