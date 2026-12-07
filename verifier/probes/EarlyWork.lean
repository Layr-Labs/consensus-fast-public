import Consensus.Verifier.TailFold
namespace FixtureWork
@[noinline, nospecialize] def predicate (target x : Nat) : Bool := x == target
@[noinline, nospecialize] def continuationGate (x : Nat) : Bool := x % 7 < 7
@[noinline, nospecialize] def defaultGate (x : Nat) : Bool := x == x
@[noinline, nospecialize] def returnGate (x : Nat) : Bool := x == x
@[noinline, nospecialize] def unusedGate (x : Nat) : Bool := x == x
@[noinline, nospecialize] def defaultCalc (seed : Nat) : Nat :=
  (List.range 128).foldl (fun acc i => (acc + seed + i) % 100003) seed
@[noinline, nospecialize] def returnCalc (seed : Nat) : Nat :=
  (List.range 128).foldl (fun acc i => (acc + seed + i) % 100003) (seed + 1000)
@[noinline, nospecialize] def unusedCalc (seed : Nat) : Nat :=
  (List.range 128).foldl (fun acc i => (acc + seed + i) % 100003) (seed + 2000)
end FixtureWork
