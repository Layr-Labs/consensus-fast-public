import WitnessTrusted

-- Names deliberately unrelated to the challenge.
def amber (p : Nat → Bool) : List Nat → List Nat
  | [] => []
  | x :: xs => if p x then x :: amber p xs else amber p xs

theorem amber_spec (_token : WitnessMark) (p : Nat → Bool) (xs : List Nat) : amber p xs = xs.filter p := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [amber, List.filter_cons, ih]

def cobalt : List Nat → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | x :: xs, y :: ys => decide (x = y) && cobalt xs ys

theorem cobalt_spec (xs : List Nat) (_token : WitnessMark) (ys : List Nat) : cobalt xs ys = decide (xs = ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [cobalt]
  | cons x xs ih => cases ys <;> simp [cobalt, ih]

-- These have only nonexact lemmas. None may install a rewrite.
def copper : List Nat → Nat
  | [] => 0
  | _ :: xs => copper xs + 1

theorem copper_conditional (xs : List Nat) (h : xs = []) : copper xs = 0 := by
  subst xs; rfl

theorem copper_fixed : copper [] = 0 := rfl

def silver : List Nat → List Nat → Bool
  | [], ys => ys.isEmpty
  | _ :: xs, ys => silver xs ys

theorem silver_reordered (ys xs : List Nat) : silver xs ys = ys.isEmpty := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa only [silver] using ih

-- A proof whose computational RHS is not wholly trusted is not eligible.
def localPredicate (x : Nat) : Bool := x == 7
def gold : List Nat → List Nat
  | [] => []
  | x :: xs => if localPredicate x then x :: gold xs else gold xs

theorem gold_spec (xs : List Nat) : gold xs = xs.filter localPredicate := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [gold, List.filter_cons, ih]

universe u

def rose {α : Type u} (p : α → Bool) : List α → List α
  | [] => []
  | x :: xs => if p x then x :: rose p xs else rose p xs

theorem rose_spec {α : Type u} (_token : WitnessMark) (p : α → Bool) (xs : List α) : rose p xs = xs.filter p := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [rose, List.filter_cons, ih]

def violet {α : Type u} (p : α → Bool) : List α → List α
  | [] => []
  | x :: xs => if p x then x :: violet p xs else violet p xs

-- A proof at Type 0 cannot authorize a replacement at arbitrary universes.
theorem violet_monomorphic (p : Nat → Bool) (xs : List Nat) : violet p xs = xs.filter p := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [violet, List.filter_cons, ih]

-- Closed-lambda ownership includes this candidate parameter-type alias.
abbrev LocalWord := Nat
def ochre : List LocalWord → Nat
  | [] => 0
  | _ :: xs => ochre xs + 1
theorem ochre_spec (xs : List LocalWord) : ochre xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa only [ochre, List.length_cons] using congrArg (· + 1) ih

-- No trusted safe constant of this type; a candidate constant is insufficient.
def candidateOnlyWitness : WitnessAbsent := ⟨11⟩
def hazel : List Nat → Nat
  | [] => 0
  | _ :: xs => hazel xs + 1
theorem hazel_spec (_ : WitnessAbsent) (xs : List Nat) : hazel xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa only [hazel, List.length_cons] using congrArg (· + 1) ih

-- A closed false premise must never be dropped.
def mint : List Nat → Nat
  | [] => 0
  | _ :: xs => mint xs + 1
theorem mint_conditional (h : False) (xs : List Nat) : mint xs = 917 := False.elim h

-- An extra variable occurs only in the retained parameter type.
def scarlet : List Nat → Nat
  | [] => 0
  | _ :: xs => scarlet xs
theorem scarlet_spec (w : WitnessMark) (xs : List (dependentWord w)) : scarlet xs = 0 := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => exact ih

-- An extra variable occurs in the RHS even though the result reduces to zero.
def slate : List Nat → Nat
  | [] => 0
  | _ :: xs => slate xs
theorem slate_spec (w : WitnessMark) (xs : List Nat) : slate xs = discardedWord w := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => exact ih

-- A type alias is not an exact raw-type witness match.
def peach : List Nat → Nat
  | [] => 0
  | _ :: xs => peach xs + 1
theorem peach_spec (_ : WitnessAlias) (xs : List Nat) : peach xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa only [peach, List.length_cons] using congrArg (· + 1) ih

-- Only an unsafe constant has this exact type.
def lilac : List Nat → Nat
  | [] => 0
  | _ :: xs => lilac xs + 1
theorem lilac_spec (_ : WitnessUnsafe) (xs : List Nat) : lilac xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa only [lilac, List.length_cons] using congrArg (· + 1) ih

-- Universal f must remain universal; a universe-dependent extra is ineligible.
def aqua {α : Type u} (p : α → Bool) : List α → List α
  | [] => []
  | x :: xs => if p x then x :: aqua p xs else aqua p xs
theorem aqua_spec {α : Type u} (_ : ULift.{u} Unit) (p : α → Bool) (xs : List α) :
    aqua p xs = xs.filter p := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [aqua, List.filter_cons, ih]

-- This type has no witness in either environment.
def taupe : List Nat → Nat
  | [] => 0
  | _ :: xs => taupe xs + 1
theorem taupe_spec (_ : WitnessNever) (xs : List Nat) : taupe xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa only [taupe, List.length_cons] using congrArg (· + 1) ih

-- Repeating a parameter cannot authorize a full-function replacement.
def plum : List Nat → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | x :: xs, y :: ys => decide (x = y) && plum xs ys
theorem plum_diagonal (xs : List Nat) : plum xs xs = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [plum, ih]
