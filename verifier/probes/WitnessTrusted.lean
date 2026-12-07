import Init
structure WitnessMark where
  code : Nat
def azureWitness : WitnessMark := ⟨23⟩
def zenithWitness : WitnessMark := ⟨91⟩
structure WitnessAbsent where
  code : Nat
structure WitnessUnsafe where
  code : Nat
unsafe def unsafeWitness : WitnessUnsafe := ⟨4⟩
abbrev WitnessAlias := WitnessMark
def dependentWord (_ : WitnessMark) : Type := Nat
def discardedWord (_ : WitnessMark) : Nat := 0
structure WitnessPoison where
  code : Nat

structure WitnessNever where
  code : Nat
