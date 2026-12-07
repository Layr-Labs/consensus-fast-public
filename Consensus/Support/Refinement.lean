import Consensus.Spec.Refinement
import Consensus.Support.MVAProperties

open Semantics

section
variable [ConsensusInputConfig] [ConsensusParticipant] [ConsensusParticipantIsByz] [AsksConfig]
namespace MvaRefinement

variable {I : MvaImpl} (R : MvaRefinement I)

/-- A proposal by an honest node refines zero or one `propose` steps of the MVA specification. -/
theorem mva_step_of_propose {nid : ℕ} {v : ConsensusVal} {st : I.State} {st_mva : MvaState}
    (hval : I.sem.ValidState st) (hval_mva : mvaSem.ValidState st_mva)
    (hrefine : R.refine st st_mva) (hnid : nid ∈ participants) (hbyz : nodeIsByz nid = false) :
    ∃ st_mva', mvaSem.Reachable st_mva st_mva' ∧ R.refine (I.doPropose nid v st) st_mva' := by
  refine ⟨_, ?_, R.refine_propose nid v st st_mva hval hval_mva hrefine hnid hbyz⟩
  split_ifs with h
  · exact .refl
  · exact Relation.ReflTransGen.single (MvaStep.propose hnid fun _ => h)

/-- If `tryReturn` returns `some v`, then returning is a valid MVA step. -/
theorem mva_step_of_try_return {nid : ℕ} {v : ConsensusVal} {st : I.State} {st_mva : MvaState}
    (hval : I.sem.ValidState st) (hval_mva : mvaSem.ValidState st_mva)
    (hrefine : R.refine st st_mva) (hnid : nid ∈ participants) (hbyz : nodeIsByz nid = false)
    (hret : I.tryReturn nid (I.node st nid) = some v) :
    mvaSem.step st_mva (st_mva.addReturn nid) ∧
      R.refine (I.doReturn nid st) (st_mva.addReturn nid) := by
  obtain ⟨h1, h2, h3⟩ := R.refine_try_return nid v st st_mva hval hval_mva hrefine hnid hbyz hret
  exact ⟨MvaStep.addReturn h1 h2, h3⟩

end MvaRefinement

end
