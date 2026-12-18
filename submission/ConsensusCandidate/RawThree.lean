import Consensus.Model.ConfigByzantineStandard

/- A leader is chosen only from locally usable, authenticated advertisements.
   No timeout or unverified value can supply an identity to this function. -/
namespace RawThree

def pick (pipeline : Bool) (ids : List Nat) : Option Nat :=
  if pipeline && decide (0 ∈ ids) then some 0
  else if 5 ≤ ids.length then ids.min? else none

theorem from_inputs {pipeline : Bool} {ids : List Nat} {i : Nat}
    (h : pick pipeline ids = some i) : i ∈ ids ∧ ∀ j ∈ ids, i ≤ j := by
  unfold pick at h
  split at h
  · next gate =>
    cases h
    simp at gate
    exact ⟨gate.2, fun _ _ => Nat.zero_le _⟩
  · split at h
    · exact List.min?_eq_some_iff.mp h
    · contradiction

theorem ready (pipeline : Bool) {ids : List Nat} (enough : 5 ≤ ids.length) :
    ∃ i, pick pipeline ids = some i := by
  unfold pick
  split
  · exact ⟨_,rfl⟩
  cases h : ids.min? with
  | some j => exact ⟨j,rfl⟩
  | none =>
    rw [List.min?_eq_none_iff.mp h] at enough
    contradiction

theorem five_live {live : List Nat} (size : live.length = 5) :
    ∃ i, ∀ (ids : List Nat) (pipeline : Bool), ids ⊆ live →
      (5 ≤ ids.length → live ⊆ ids) →
      ∀ j, pick pipeline ids = some j → j = i := by
  obtain ⟨i,hi⟩ := ready false (ids := live) size.ge
  obtain ⟨inside,least⟩ := from_inputs hi
  refine ⟨i,?_⟩
  intro ids p sub all j hj
  have a := from_inputs hj
  apply Nat.le_antisymm _ (least _ (sub a.1))
  by_cases h : 5 ≤ ids.length
  · exact a.2 _ (all h inside)
  · unfold pick at hj
    split at hj
    · cases hj; exact Nat.zero_le _
    · contradiction

end RawThree
