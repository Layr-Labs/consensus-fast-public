import FixtureTrusted
open FixtureTrusted FixtureWork

def searchPredicate (target x : Nat) : Bool := predicate target x

def amber (target : Nat) : List Nat → Nat
  | [] => defaultWork target
  | x :: xs => if searchPredicate target x then returnWork x
    else if continuationGate x then amber target xs else unusedWork x

def cobalt (xs : List Nat) (target : Nat) : Nat :=
  match xs with
  | [] => defaultWork target
  | x :: rest => if searchPredicate target x then returnWork x
    else if continuationGate x then cobalt rest target else unusedWork x

def indigo (target : Nat) : List Nat → Nat
  | [] => defaultWork target
  | x :: xs => if predicate target x = true then returnWork x
    else if continuationGate x = true then indigo target xs else unusedWork x

def coral (target : Nat) : List Nat → Nat
  | [] => defaultWork target
  | x :: xs => cond (predicate target x) (returnWork x)
    (cond (continuationGate x) (coral target xs) (unusedWork x))

def proofReturn (target x : Nat) (_ : predicate target x = true) : Nat := returnWork x

def jade (target : Nat) : List Nat → Nat
  | [] => defaultWork target
  | x :: xs => if h : predicate target x = true then proofReturn target x h
    else if continuationGate x then jade target xs else unusedWork x

def saffron (target : Nat) : List (Option Nat) → Nat
  | [] => defaultWork target
  | none :: xs => saffron target xs
  | some x :: xs => if searchPredicate target x then returnWork x
    else if continuationGate x then saffron target xs else unusedWork x

def pearl (target : Nat) : List (Nat × Option Nat) → Nat
  | [] => defaultWork target
  | (_, none) :: xs => pearl target xs
  | (_, some x) :: xs => if searchPredicate target x then returnWork x
    else if continuationGate x then pearl target xs else unusedWork x

noncomputable def trailingMajor (target : Nat) : List (Option Nat) → Nat
  | [] => defaultWork target
  | x :: xs => (Option.rec (motive := fun _ => Nat → Nat)
    (fun _ => trailingMajor target xs)
    (fun y t => if predicate t y then returnWork y
      else if continuationGate y then trailingMajor target xs else unusedWork y) x) target

def universal {α : Type u} {ρ : Type v} (test : α → Bool) (hit : α → ρ)
    (done : Unit → ρ) : List α → ρ
  | [] => done ()
  | x :: xs => if test x then hit x else universal test hit done xs

def universeConstructor {α ρ : Type u} (test : α → Bool) (hit : α → ρ)
    (done : Unit → ρ) : List (Option α) → ρ
  | [] => done ()
  | none :: xs => universeConstructor test hit done xs
  | some x :: xs => if test x then hit x else universeConstructor test hit done xs

-- Unsupported shapes remain data and must have no generated rewrite.
def nonzero (target state : Nat) : List Nat → Nat
  | [] => state
  | x :: xs => if searchPredicate target x then state else nonzero target (state + 1) xs

def changedFixed (target : Nat) : List Nat → Nat
  | [] => target
  | x :: xs => if searchPredicate target x then x else changedFixed (target + 1) xs

def tailReturn : List Nat → List Nat
  | [] => []
  | x :: xs => if x = 0 then xs else tailReturn xs

def deeper : List Nat → Nat
  | [] => 0
  | [_] => 1
  | _ :: _ :: xs => deeper xs

def post : List Nat → Nat
  | [] => 0
  | _ :: xs => post xs + 1

def duplicate : List Nat → Nat
  | [] => 0
  | _ :: xs => duplicate xs + duplicate xs

def ihCondition : List Nat → Nat
  | [] => 0
  | _ :: xs => if ihCondition xs = 0 then 1 else ihCondition xs

def escaped : List Nat → Nat × Nat
  | [] => (0, 0)
  | _ :: xs => (escaped xs).swap

def tailCondition : List Nat → Nat
  | [] => 0
  | _ :: xs => if xs.length = 0 then 1 else tailCondition xs

def tailScrutinee : List Nat → Nat
  | [] => 0
  | _ :: xs => match xs.head? with | none => 1 | some _ => tailScrutinee xs

def hiddenCapture : List Nat → Nat
  | [] => 0
  | _ :: xs => let hidden := xs; if hidden.length = 0 then 1 else hiddenCapture xs

inductive Branch where | leaf | fork (child : Branch)
def recursiveMajor : List Branch → Nat
  | [] => 0
  | x :: xs => match x with | .leaf => 1 | .fork _ => recursiveMajor xs

inductive Indexed : Nat → Type where | left : Indexed 0 | right : Indexed 0
def indexedMajor : List (Indexed 0) → Nat
  | [] => 0
  | x :: xs => match x with | .left => 1 | .right => indexedMajor xs

mutual
inductive MutualA where | nil | link (b : MutualB)
inductive MutualB where | link (a : MutualA)
end
def mutualMajor : List MutualA → Nat
  | [] => 0
  | x :: xs => match x with | .nil => 1 | .link _ => mutualMajor xs

inductive Nested where | nil | branch (children : List Nested)
def nestedMajor : List Nested → Nat
  | [] => 0
  | x :: xs => match x with | .nil => 1 | .branch _ => nestedMajor xs

noncomputable def dependentTrailing : List (Option Nat) → Nat
  | [] => 0
  | x :: xs => (Option.rec (motive := fun y => y = x → Nat)
    (fun _ => dependentTrailing xs) (fun n _ => n) x) rfl

noncomputable def derivedTrailing : List (Option Nat) → Nat
  | [] => 0
  | x :: xs => (Option.rec (motive := fun _ => Nat → Nat)
    (fun n => n) (fun _ n => n) x) (derivedTrailing xs)

noncomputable def escapedTrailing : List (Option Nat) → Nat
  | [] => 0
  | x :: xs => (Option.rec (motive := fun _ => (Unit → Nat) → Nat)
    (fun k => k ()) (fun _ k => k ()) x) (fun _ => escapedTrailing xs)

noncomputable def duplicateBelow (list : List (Option Nat)) : Nat :=
  List.brecOn (motive := fun _ => Nat) list
    (fun xs => match xs with
      | [] => fun _ => 0
      | x :: _ => fun below =>
        (Option.rec (motive := fun _ => _ → _ → Nat)
          (fun first _ => first.1)
          (fun n _ _ => n) x) below below)

def sortResult {ρ : Sort u} (done : ρ) : List Nat → ρ
  | [] => done
  | _ :: xs => sortResult done xs

noncomputable def dependentResult (xs : List Nat) : Fin (xs.length + 1) :=
  match xs with
  | [] => ⟨0, by decide⟩
  | _ :: tail => (dependentResult tail).castSucc

inductive Shade where | missing | entry (x : Nat) | two (x y : Nat)
def chartreuse (target : Nat) : List Shade → Nat
  | [] => defaultWork target
  | .missing :: xs => chartreuse target xs
  | .entry x :: xs => if searchPredicate target x then returnWork x
    else if continuationGate x then chartreuse target xs else unusedWork x
  | .two x y :: xs => if searchPredicate target (x+y) then returnWork (x+y)
    else if continuationGate (x+y) then chartreuse target xs else unusedWork (x+y)

-- A fixed proof parameter whose domain depends on the varying list must not leak.
noncomputable def dependentFixed (xs : List Nat) (_h : xs = xs) : Nat :=
  match xs with
  | [] => 0
  | _ :: rest => dependentFixed rest rfl
