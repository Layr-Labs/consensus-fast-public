import FixtureWork
import Consensus.Verifier.TailFold
namespace FixtureTrusted
open FixtureWork
def defaultWork (seed : Nat) : Nat := if defaultGate seed then defaultCalc seed else 17
def returnWork (seed : Nat) : Nat := if returnGate seed then returnCalc seed else 19
def unusedWork (seed : Nat) : Nat := if unusedGate seed then unusedCalc seed else 23
end FixtureTrusted
