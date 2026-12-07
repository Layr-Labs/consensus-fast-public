import SharingTrusted

-- Deliberately has no optimization attributes. The replay policy must stand alone.
def sharingRead [SharingMemo] (offset : Nat) : Nat :=
  (SharingMemo.values.drop offset).length

def sharingFactory (n : Nat) : List (Nat → Nat) :=
  letI := sharingMemo n
  [fun offset => sharingRead offset]
