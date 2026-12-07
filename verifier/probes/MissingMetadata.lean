import Init
inductive Probe where
  | one (value : Nat)
  | two (left right : Nat)
def probe : Probe → Nat
  | .one n => n + 1
  | .two a b => a + b
def loop : Nat → Nat
  | 0 => 7
  | n + 1 => loop n + 1
def sample (n : Nat) : Nat := probe (.two n (loop n))
