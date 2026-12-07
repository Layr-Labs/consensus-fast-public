import Init

/-! Organizer-owned generic identities for proof-producing tail-state compilation.
This module imports only Init and is built before any candidate elaboration. -/
namespace Consensus.Verifier.TailFold

/-- A pure accumulator recurrence is extensionally a left fold. -/
theorem correct {α : Type u} {σ : Type v} {β : Sort w}
    (f : List α → σ → β) (step : σ → α → σ) (finish : σ → β)
    (hnil : ∀ s, f [] s = finish s)
    (hcons : ∀ x xs s, f (x :: xs) s = f xs (step s x)) :
    ∀ xs s, f xs s = finish (List.foldl step s xs) := by
  intro xs
  induction xs with
  | nil => exact hnil
  | cons x xs ih =>
    intro s
    exact (hcons x xs s).trans (ih (step s x))

theorem factorIte {σ : Sort u} {β : Sort v} (k : σ → β) (p : Prop) (d : Decidable p)
    (a b : β) (sa sb : σ) (ha : a = k sa) (hb : b = k sb) :
    @ite β p d a b = k (@ite σ p d sa sb) := by
  rw [ha, hb]
  exact (@apply_ite σ β k p d sa sb).symm

theorem factorDite {σ : Sort u} {β : Sort v} (k : σ → β) (p : Prop) (d : Decidable p)
    (a : p → β) (b : ¬p → β) (sa : p → σ) (sb : ¬p → σ)
    (ha : ∀ h, a h = k (sa h)) (hb : ∀ h, b h = k (sb h)) :
    @dite β p d a b = k (@dite σ p d sa sb) := by
  have hleft : a = fun h => k (sa h) := funext ha
  have hright : b = fun h => k (sb h) := funext hb
  rw [hleft, hright]
  exact (@apply_dite σ β k p d sa sb).symm

theorem factorCond {σ : Sort u} {β : Sort v} (k : σ → β) (c : Bool)
    (a b : β) (sa sb : σ) (ha : a = k sa) (hb : b = k sb) :
    cond c a b = k (cond c sa sb) := by
  rw [ha, hb]
  exact (@Bool.apply_cond σ β k c sa sb).symm

end Consensus.Verifier.TailFold

/-! Separate zero-state early-return identities; no candidate compiler metadata. -/

namespace Consensus.Verifier.EarlyReturn

/-- The discriminator selects a thunk before any result is forced. -/
@[noinline, nospecialize]
def resolve {ρ : Type v} (fallback : Unit → ρ) (choice : Option (Unit → ρ)) : ρ :=
  let action : Unit → ρ :=
    match choice with
    | none => fallback
    | some action => action
  action ()

@[noinline, nospecialize]
def firstOr {α : Type u} {ρ : Type v}
    (step : α → Option (Unit → ρ)) (done : Unit → ρ) (xs : List α) : ρ :=
  resolve done (List.findSome? step xs)

theorem correct {α : Type u} {ρ : Type v}
    (f : List α → ρ) (step : α → Option (Unit → ρ)) (done : Unit → ρ)
    (hnil : f [] = done ())
    (hcons : ∀ x xs, f (x :: xs) = resolve (fun _ => f xs) (step x)) :
    ∀ xs, f xs = firstOr step done xs := by
  intro xs
  induction xs with
  | nil => simpa [firstOr, List.findSome?, resolve] using hnil
  | cons x xs ih =>
    rw [hcons]
    cases h : step x with
    | none => simpa [firstOr, List.findSome?, h, resolve] using ih
    | some action => simp [firstOr, List.findSome?, h, resolve]

end Consensus.Verifier.EarlyReturn
