import Init

-- Names deliberately unrelated to the challenge.
def amber (p : Nat → Bool) : List Nat → List Nat
  | [] => []
  | x :: xs => if p x then x :: amber p xs else amber p xs

theorem amber_spec (p : Nat → Bool) (xs : List Nat) : amber p xs = xs.filter p := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [amber, List.filter_cons, ih]

def cobalt : List Nat → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | x :: xs, y :: ys => decide (x = y) && cobalt xs ys

theorem cobalt_spec (xs ys : List Nat) : cobalt xs ys = decide (xs = ys) := by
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

theorem rose_spec {α : Type u} (p : α → Bool) (xs : List α) : rose p xs = xs.filter p := by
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
