import Consensus.Verifier.TailFold

def amber (mask : Nat) (acc : Nat) : List Nat → Nat
  | [] => acc
  | x :: xs => amber mask (if x % 2 = 0 then acc + (x &&& mask) else acc) xs

def cobalt (fixed : Nat) (a b : Nat) : List Nat → Nat × Nat
  | [] => (a, b)
  | x :: xs => cobalt fixed (a + x) (b + fixed) xs

def indigo (fixed : Nat) (acc : Nat) : List Nat → Nat
  | [] => acc
  | x :: xs =>
    if x % 2 = 0 then indigo fixed (acc + x) xs
    else indigo fixed (acc + fixed) xs

def sortState (step : σ → α → σ) (state : σ) : List α → σ
  | [] => state
  | x :: xs => sortState step (step state x) xs

-- Unsupported negative shapes are authored data, never imported into the accepting process.
def post (acc : Nat) : List Nat → Nat
  | [] => acc
  | x :: xs => post (acc + x) xs + 1

def early (acc : Nat) : List Nat → Nat
  | [] => acc
  | x :: xs => if x = 0 then acc else early (acc + x) xs

def tailData (acc : Nat) : List Nat → Nat
  | [] => acc
  | x :: xs => tailData (acc + xs.length + x) xs

def deeper (acc : Nat) : List Nat → Nat
  | [] => acc
  | [_] => acc
  | x :: _ :: xs => deeper (acc + x) xs

def duplicate (acc : Nat) : List Nat → Nat
  | [] => acc
  | x :: xs => duplicate (acc + x) xs + duplicate acc xs

def universal {α : Type u} {σ : Type v} (step : σ → α → σ) (state : σ) : List α → σ
  | [] => state
  | x :: xs => universal step (step state x) xs

def dependent (n : Nat) (state : Fin (n + 1)) : List Nat → Nat
  | [] => n + state.val
  | _ :: xs => dependent (n + 1) state.castSucc xs

def constructorTail (acc : Nat) : List (Option Nat) → Nat
  | [] => acc
  | x :: xs =>
    match x with
    | none => constructorTail acc xs
    | some n => constructorTail (acc + n) xs

def escaped (acc : Nat) : List Nat → (Nat → Nat) × Nat
  | [] => ((· + acc), acc)
  | x :: xs => ((fun n => (escaped (acc + x) xs).1 n), acc)

def nestedIH (acc : Nat) : List Nat → Nat
  | [] => acc
  | x :: xs => nestedIH (nestedIH (acc + x) xs) xs

-- Branch cases are authored independently of maintained protocol names/data.
def coral (fixed acc : Nat) : List Nat → Nat
  | [] => acc
  | x :: xs => cond (x % 2 == 0) (coral fixed (acc + x) xs) (coral fixed (acc + fixed) xs)

def proofStep (x : Nat) (_h : x % 3 = 0) : Nat := x + 1

def jade (fixed acc : Nat) : List Nat → Nat
  | [] => acc
  | x :: xs => if h : x % 3 = 0 then jade fixed (acc + proofStep x h) xs
    else jade fixed (acc + fixed) xs

inductive Hue where
  | clear
  | one (n : Nat)
  | pair (n m : Nat)

def saffron (fixed a b : Nat) : List Hue → Nat × Nat
  | [] => (a, b)
  | x :: xs =>
    match x with
    | .clear => saffron fixed a (b + 1) xs
    | .one n => if n % 2 = 0 then saffron fixed (a + n) b xs else saffron fixed a (b + fixed) xs
    | .pair n m => saffron fixed (a + n) (b + m) xs

-- Both datatype and motive instantiate to the SAME universe parameter.
def universeConstructor {α σ : Type u} (step : σ → α → σ) (state : σ) : List (Option α) → σ
  | [] => state
  | x :: xs => match x with
    | none => universeConstructor step state xs
    | some a => universeConstructor step (step state a) xs

def ihCondition (acc : Nat) : List Nat → Nat
  | [] => acc
  | x :: xs => if ihCondition acc xs = 0 then ihCondition (acc + x) xs else ihCondition acc xs

def constructorEarly (acc : Nat) : List Hue → Nat
  | [] => acc
  | x :: xs => match x with
    | .clear => acc
    | .one n => constructorEarly (acc + n) xs
    | .pair n m => constructorEarly (acc + n + m) xs

inductive Branch where
  | leaf
  | fork (child : Branch)
def recursiveMajor (acc : Nat) : List Branch → Nat
  | [] => acc
  | x :: xs => match x with
    | .leaf => recursiveMajor acc xs
    | .fork _ => recursiveMajor (acc + 1) xs

inductive Indexed : Nat → Type where
  | left : Indexed 0
  | right : Indexed 0
def indexedMajor (acc : Nat) : List (Indexed 0) → Nat
  | [] => acc
  | x :: xs => match x with
    | .left => indexedMajor acc xs
    | .right => indexedMajor (acc + 1) xs

mutual
inductive MutualA where
  | nil
  | link (b : MutualB)
inductive MutualB where
  | link (a : MutualA)
end
def mutualMajor (acc : Nat) : List MutualA → Nat
  | [] => acc
  | x :: xs => match x with
    | .nil => mutualMajor acc xs
    | .link _ => mutualMajor (acc + 1) xs

inductive Nested where
  | nil
  | branch (children : List Nested)
def nestedMajor (acc : Nat) : List Nested → Nat
  | [] => acc
  | x :: xs => match x with
    | .nil => nestedMajor acc xs
    | .branch _ => nestedMajor (acc + 1) xs

-- Explicit nondependent recursor with a trailing result application, unsupported.
noncomputable def trailingMajor (acc : Nat) : List (Option Nat) → Nat
  | [] => acc
  | x :: xs => (Option.rec (motive := fun _ => Nat → Nat)
      (fun n => trailingMajor n xs) (fun v n => trailingMajor (n + v) xs) x) acc


def tailCondition (acc : Nat) : List Nat → Nat
  | [] => acc
  | x :: xs => if xs.length = 0 then tailCondition (acc + x) xs else tailCondition acc xs

def tailScrutinee (acc : Nat) : List Nat → Nat
  | [] => acc
  | _ :: xs => match xs.head? with
    | none => tailScrutinee acc xs
    | some n => tailScrutinee (acc + n) xs

-- Nested tuple/constructor patterns pass the exact original below local through cases.
def pearl (fixed a b : Nat) : List (Nat × Hue) → Nat × Nat
  | [] => (a, b)
  | (src, .clear) :: xs => pearl fixed (a + src) b xs
  | (src, .one n) :: xs => if n % 2 = 0 then pearl fixed (a + n) (b + src) xs
    else pearl fixed a (b + fixed + src) xs
  | (src, .pair n m) :: xs => pearl fixed (a + n + src) (b + m) xs

-- The fixed reflexivity argument is typed only at the original major; no transport is allowed.
noncomputable def dependentTrailing (acc : Nat) : List (Option Nat) → Nat
  | [] => acc
  | x :: xs => (Option.rec (motive := fun y => y = x → Nat)
      (fun _ => dependentTrailing acc xs) (fun n _ => dependentTrailing (acc + n) xs) x) rfl

noncomputable def derivedTrailing (acc : Nat) : List (Option Nat) → Nat
  | [] => acc
  | x :: xs => (Option.rec (motive := fun _ => Nat → Nat)
      (fun n => derivedTrailing n xs) (fun v n => derivedTrailing (n + v) xs) x)
      (derivedTrailing acc xs)

noncomputable def escapedTrailing (acc : Nat) : List (Option Nat) → Nat
  | [] => acc
  | x :: xs => (Option.rec (motive := fun _ => (Nat → Nat) → Nat)
      (fun k => k acc) (fun v k => k (acc + v)) x) (fun n => escapedTrailing n xs)

-- A raw checked recurrence intentionally passes the same below local twice.
noncomputable def duplicateBelow (acc : Nat) (list : List (Option Nat)) : Nat :=
  List.brecOn (motive := fun _ => Nat → Nat) list
    (fun xs => match xs with
      | [] => fun _ s => s
      | x :: _ => fun below s =>
        (Option.rec (motive := fun _ => _ → _ → Nat)
          (fun first _ => first.1 s)
          (fun n first _ => first.1 (s + n)) x) below below) acc
