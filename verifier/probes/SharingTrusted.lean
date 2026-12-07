import Init

/-! Maintainer-authored analogue of a memoized committee instance. -/
class SharingMemo where
  values : List Nat

@[instance_reducible] def sharingMemo (n : Nat) : SharingMemo :=
  ⟨List.range n⟩
