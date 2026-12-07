import Mathlib.Logic.Relation

/-!
# Deterministic transition systems

Port of `lib/Semantics.v`.

In Rocq, `Semantics s_state s_init s_step` is an empty `Prop`-valued record whose only purpose is
to help type inference recover `s_init` and `s_step`. In Lean we bundle the initial state and the
step relation into a structure instead, and use dot notation (`sem.Reachable`, `sem.ValidState`).
-/

/-- A deterministic transition system: an initial state together with a step relation. -/
structure Semantics (State : Type*) where
  init : State
  step : State → State → Prop

namespace Semantics

variable {State : Type*} (sem : Semantics State)

/-- `sem.Reachable st st'` holds if `st'` can be reached from `st` in zero or more steps.
This is the reflexive-transitive closure of `sem.step`, extended on the right
(constructors `refl` and `tail`), matching `reachable_self` and `reachable_step` in Rocq.
Rocq's `reachable_trans` is `Relation.ReflTransGen.trans`. -/
abbrev Reachable : State → State → Prop := Relation.ReflTransGen sem.step

/-- A state is valid if it is reachable from the initial state. Defined inductively (instead of
as `sem.Reachable sem.init`) because that form is more convenient for induction. -/
inductive ValidState : State → Prop
  | init : ValidState sem.init
  | step {st st' : State} : ValidState st → sem.step st st' → ValidState st'

variable {sem}

theorem valid_reach_valid {st st' : State} :
    sem.ValidState st → sem.Reachable st st' → sem.ValidState st' := by
  intro hval hreach
  induction hreach with
  | refl => exact hval
  | tail _ hstep ih => exact .step ih hstep

theorem valid_init_reachable {st : State} : sem.ValidState st ↔ sem.Reachable sem.init st := by
  constructor
  · intro hval
    induction hval with
    | init => exact .refl
    | step _ hstep ih => exact ih.tail hstep
  · exact valid_reach_valid .init

end Semantics
