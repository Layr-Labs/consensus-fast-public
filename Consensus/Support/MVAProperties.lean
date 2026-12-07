import Consensus.Spec.MVA

open Semantics

/-! ### Properties of MVA -/

section MVAProps

variable [ConsensusInputConfig] [ConsensusParticipant] [ConsensusParticipantIsByz]

theorem mva_vote_valid {st : MvaState} (hval : mvaSem.ValidState st) :
    ∀ nid v, (nid, v) ∈ st.validVotes → nid ∈ participants := by
  induction hval with
  | init => simp [mvaSem, MvaState.init]
  | step _ hstep ih =>
    cases hstep with
    | addValidVote h =>
      intro nid v hv
      rcases List.mem_cons.1 hv with hv | hv
      · cases hv; exact h
      · exact ih nid v hv
    | propose => exact ih
    | setValue => exact ih
    | addReturn => exact ih

theorem mva_vote_mono {st st' : MvaState} (hreach : mvaSem.Reachable st st') :
    st.validVotes ⊆ st'.validVotes := by
  induction hreach with
  | refl => exact List.Subset.refl _
  | tail _ hstep ih =>
    refine List.Subset.trans ih ?_
    cases hstep with
    | addValidVote => exact List.subset_cons_self _ _
    | _ => exact List.Subset.refl _

theorem mva_proposal_valid {st : MvaState} (hval : mvaSem.ValidState st) :
    ∀ nid v, (nid, v) ∈ st.proposals → nid ∈ participants := by
  induction hval with
  | init => simp [mvaSem, MvaState.init]
  | step _ hstep ih =>
    cases hstep with
    | propose h =>
      intro nid v hv
      rcases List.mem_cons.1 hv with hv | hv
      · cases hv; exact h
      · exact ih nid v hv
    | addValidVote => exact ih
    | setValue => exact ih
    | addReturn => exact ih

theorem mva_proposal_mono {st st' : MvaState} (hreach : mvaSem.Reachable st st') :
    st.proposals ⊆ st'.proposals := by
  induction hreach with
  | refl => exact List.Subset.refl _
  | tail _ hstep ih =>
    refine List.Subset.trans ih ?_
    cases hstep with
    | propose => exact List.subset_cons_self _ _
    | _ => exact List.Subset.refl _

theorem mva_value_proposed {st : MvaState} (hval : mvaSem.ValidState st) :
    ∀ v, st.value = some v → v ∈ st.proposals.map Prod.snd := by
  induction hval with
  | init => simp [mvaSem, MvaState.init]
  | step _ hstep ih =>
    cases hstep with
    | propose =>
      intro v hv
      exact List.mem_cons_of_mem _ (ih v hv)
    | setValue _ h2 =>
      intro v hv
      cases hv
      exact h2
    | addValidVote => exact ih
    | addReturn => exact ih

theorem mva_value_mono {st st' : MvaState} (hreach : mvaSem.Reachable st st') :
    ∀ v, st.value = some v → st'.value = some v := by
  induction hreach with
  | refl => exact fun _ h => h
  | tail _ hstep ih =>
    intro v hv
    have := ih v hv
    cases hstep with
    | setValue h1 => rw [this] at h1; cases h1
    | _ => exact this

theorem mva_return_has_value {st : MvaState} (hval : mvaSem.ValidState st) :
    ∀ nid, nid ∈ st.returns → st.value ≠ none := by
  induction hval with
  | init => simp [mvaSem, MvaState.init]
  | step _ hstep ih =>
    cases hstep with
    | setValue => intro _ _; simp [MvaState.setValue]
    | addReturn h1 =>
      intro _ _
      simp [MvaState.addReturn, h1]
    | addValidVote => exact ih
    | propose => exact ih

theorem mva_return_voted {st : MvaState} (hval : mvaSem.ValidState st) :
    ∀ nid v, st.value = some v → nid ∈ st.returns → (nid, v) ∈ st.validVotes := by
  induction hval with
  | init => simp [mvaSem, MvaState.init]
  | @step st _ hval hstep ih =>
    cases hstep with
    | addValidVote =>
      intro nid v hv hr
      exact List.mem_cons_of_mem _ (ih nid v hv hr)
    | propose => exact ih
    | setValue h1 =>
      intro nid _ _ hr
      exact absurd h1 (mva_return_has_value hval nid hr)
    | addReturn h1 h2 =>
      intro nid v hv hr
      simp only [MvaState.addReturn] at hv hr ⊢
      rw [h1] at hv
      cases hv
      rcases List.mem_cons.1 hr with rfl | hr
      · exact h2
      · exact ih nid _ h1 hr

theorem mva_return_mono {st st' : MvaState} (hreach : mvaSem.Reachable st st') :
    st.returns ⊆ st'.returns := by
  induction hreach with
  | refl => exact List.Subset.refl _
  | tail _ hstep ih =>
    refine List.Subset.trans ih ?_
    cases hstep with
    | addReturn => exact List.subset_cons_self _ _
    | _ => exact List.Subset.refl _

end MVAProps
