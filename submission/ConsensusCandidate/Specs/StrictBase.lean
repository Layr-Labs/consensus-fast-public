import Consensus.Model.ConfigByzantineStandard

/-!
# Certified seven-participant quorum table: types, data, and per-entry checks
-/

namespace Das.Strict

/-- Pattern symbol at one sender column (0..6). -/
inductive Sym where
  | B | M | S | U | N | T
  | R01 | R02 | R03 | R04 | R05 | R06 | R12 | R13 | R14 | R15 | R16 | R23 | R24 | R25 | R26 | R34 | R35 | R36 | R45 | R46 | R56
  deriving DecidableEq

/-- Required honest observer, or `.any` for observer-independent rules. -/
inductive Own where
  | o0 | o1 | o2 | o3 | o4 | o5 | o6 | any
  deriving DecidableEq

/-- Auxiliary row-origin identity when a rule has only two neutral positives. -/
inductive Aux where
  | none | a1 | a2
  deriving DecidableEq

structure Entry where
  own : Own
  hasM : Bool
  aux : Aux
  isSwitch : Bool
  s0 : Sym
  s1 : Sym
  s2 : Sym
  s3 : Sym
  s4 : Sym
  s5 : Sym
  s6 : Sym
  label : List ℕ
  deriving DecidableEq

def Own.toOpt : Own → Option ℕ
  | .o0 => some 0 | .o1 => some 1 | .o2 => some 2 | .o3 => some 3
  | .o4 => some 4 | .o5 => some 5 | .o6 => some 6 | .any => none

def Own.matches (o : Own) (nid : ℕ) : Bool :=
  match o with
  | .o0 => nid == 0 | .o1 => nid == 1 | .o2 => nid == 2 | .o3 => nid == 3
  | .o4 => nid == 4 | .o5 => nid == 5 | .o6 => nid == 6 | .any => true

def Sym.rowQuorum : Sym → List ℕ
  | .R01 => [2, 3, 4, 5, 6]
  | .R02 => [1, 3, 4, 5, 6]
  | .R03 => [1, 2, 4, 5, 6]
  | .R04 => [1, 2, 3, 5, 6]
  | .R05 => [1, 2, 3, 4, 6]
  | .R06 => [1, 2, 3, 4, 5]
  | .R12 => [0, 3, 4, 5, 6]
  | .R13 => [0, 2, 4, 5, 6]
  | .R14 => [0, 2, 3, 5, 6]
  | .R15 => [0, 2, 3, 4, 6]
  | .R16 => [0, 2, 3, 4, 5]
  | .R23 => [0, 1, 4, 5, 6]
  | .R24 => [0, 1, 3, 5, 6]
  | .R25 => [0, 1, 3, 4, 6]
  | .R26 => [0, 1, 3, 4, 5]
  | .R34 => [0, 1, 2, 5, 6]
  | .R35 => [0, 1, 2, 4, 6]
  | .R36 => [0, 1, 2, 4, 5]
  | .R45 => [0, 1, 2, 3, 6]
  | .R46 => [0, 1, 2, 3, 5]
  | .R56 => [0, 1, 2, 3, 4]
  | _ => []

def Sym.ofRow : List ℕ → Option Sym
  | [2, 3, 4, 5, 6] => some .R01
  | [1, 3, 4, 5, 6] => some .R02
  | [1, 2, 4, 5, 6] => some .R03
  | [1, 2, 3, 5, 6] => some .R04
  | [1, 2, 3, 4, 6] => some .R05
  | [1, 2, 3, 4, 5] => some .R06
  | [0, 3, 4, 5, 6] => some .R12
  | [0, 2, 4, 5, 6] => some .R13
  | [0, 2, 3, 5, 6] => some .R14
  | [0, 2, 3, 4, 6] => some .R15
  | [0, 2, 3, 4, 5] => some .R16
  | [0, 1, 4, 5, 6] => some .R23
  | [0, 1, 3, 5, 6] => some .R24
  | [0, 1, 3, 4, 6] => some .R25
  | [0, 1, 3, 4, 5] => some .R26
  | [0, 1, 2, 5, 6] => some .R34
  | [0, 1, 2, 4, 6] => some .R35
  | [0, 1, 2, 4, 5] => some .R36
  | [0, 1, 2, 3, 6] => some .R45
  | [0, 1, 2, 3, 5] => some .R46
  | [0, 1, 2, 3, 4] => some .R56
  | _ => none

def Entry.slot (e : Entry) : Fin 7 → Sym
  | ⟨0, _⟩ => e.s0 | ⟨1, _⟩ => e.s1 | ⟨2, _⟩ => e.s2 | ⟨3, _⟩ => e.s3
  | ⟨4, _⟩ => e.s4 | ⟨5, _⟩ => e.s5 | ⟨6, _⟩ => e.s6

def Entry.slotNat (e : Entry) (p : ℕ) : Sym :=
  match p with
  | 0 => e.s0 | 1 => e.s1 | 2 => e.s2 | 3 => e.s3
  | 4 => e.s4 | 5 => e.s5 | 6 => e.s6 | _ => .B

def sameRow : Sym → Sym → Bool
  | .R01, .R01 => true
  | .R02, .R02 => true
  | .R03, .R03 => true
  | .R04, .R04 => true
  | .R05, .R05 => true
  | .R06, .R06 => true
  | .R12, .R12 => true
  | .R13, .R13 => true
  | .R14, .R14 => true
  | .R15, .R15 => true
  | .R16, .R16 => true
  | .R23, .R23 => true
  | .R24, .R24 => true
  | .R25, .R25 => true
  | .R26, .R26 => true
  | .R34, .R34 => true
  | .R35, .R35 => true
  | .R36, .R36 => true
  | .R45, .R45 => true
  | .R46, .R46 => true
  | .R56, .R56 => true
  | _, _ => false

def isM : Sym → Bool | .M => true | _ => false
def isS : Sym → Bool | .S => true | _ => false
def isN : Sym → Bool | .N => true | _ => false
def isT : Sym → Bool | .T => true | _ => false
def isBM : Sym → Bool | .B | .M => true | _ => false

def isRowSym : Sym → Bool
  | .B | .M | .S | .U | .N | .T => false
  | _ => true

def isBackSym : Sym → Bool
  | .M | .U => true
  | .B | .S | .N | .T => false
  | _ => true

def isPosSym : Sym → Bool
  | .M | .U => true
  | _ => false

theorem sameRow_of_rowQuorum_eq {a b : Sym} (ha : isRowSym a = true) (hb : isRowSym b = true)
    (he : a.rowQuorum = b.rowQuorum) : sameRow a b = true := by
  cases a <;> cases b <;> simp_all [isRowSym, Sym.rowQuorum, sameRow]

theorem ofRow_spec {u : List ℕ} {s : Sym} (h : Sym.ofRow u = some s) :
    s.rowQuorum = u ∧ isRowSym s = true := by
  unfold Sym.ofRow at h
  split at h <;> cases h <;> decide

/-- Pure constructor-dispatch conflict predicate at a single honest sender. -/
def rej (a b : Sym) : Bool :=
  match a, b with
  | .B, _ | _, .B => false
  | .M, .M => true
  | .M, .S | .S, .M | .S, .S => false
  | .M, _ | .S, _ => true
  | .U, .U => true
  | .U, .N | .U, .T | .N, .U | .N, .N | .N, .T | .T, .U | .T, .N | .T, .T => false
  | .U, _ | .N, _ | .T, _ => true
  | _, _ => !sameRow a b

theorem rej_symm (a b : Sym) : rej a b = rej b a := by
  cases a <;> cases b <;> rfl

def hitOwn (o : Own) (c0 c1 c2 c3 c4 c5 c6 : Bool) : Bool :=
  match o with
  | .o0 => c0 | .o1 => c1 | .o2 => c2 | .o3 => c3
  | .o4 => c4 | .o5 => c5 | .o6 => c6 | .any => false

def atLeast3 (c0 c1 c2 c3 c4 c5 c6 : Bool) : Bool :=
  let step : Bool × Bool → Bool → Bool × Bool
    | (false, false), true => (false, true)
    | (false, true),  true => (true, false)
    | (true, false),  true => (true, true)
    | (true, true),   true => (true, true)
    | s, false => s
  let s := step (false, false) c0
  let s := step s c1
  let s := step s c2
  let s := step s c3
  let s := step s c4
  let s := step s c5
  (step s c6).1 && (step s c6).2

def atLeast2O (b1 b2 b3 b5 b6 : Bool) : Bool :=
  (b1 && (b2 || b3 || b5 || b6)) ||
  (b2 && (b3 || b5 || b6)) ||
  (b3 && (b5 || b6)) ||
  (b5 && b6)

def pairSafe (a b : Entry) : Bool :=
  let c0 := rej a.s0 b.s0 || (a.hasM && b.hasM)
  let c1 := rej a.s1 b.s1 || match a.aux, b.aux with | .a1, .a1 => true | _, _ => false
  let c2 := rej a.s2 b.s2 || match a.aux, b.aux with | .a2, .a2 => true | _, _ => false
  let c3 := rej a.s3 b.s3
  let c4 := rej a.s4 b.s4
  let c5 := rej a.s5 b.s5
  let c6 := rej a.s6 b.s6
  hitOwn a.own c0 c1 c2 c3 c4 c5 c6 ||
  hitOwn b.own c0 c1 c2 c3 c4 c5 c6 ||
  atLeast3 c0 c1 c2 c3 c4 c5 c6

theorem pairSafe_symm (a b : Entry) : pairSafe a b = pairSafe b a := by
  unfold pairSafe
  have h0 : (rej a.s0 b.s0 || (a.hasM && b.hasM)) = (rej b.s0 a.s0 || (b.hasM && a.hasM)) := by
    rw [rej_symm, Bool.and_comm]
  have h1 : (rej a.s1 b.s1 || match a.aux, b.aux with | .a1, .a1 => true | _, _ => false) =
      (rej b.s1 a.s1 || match b.aux, a.aux with | .a1, .a1 => true | _, _ => false) := by
    rw [rej_symm]; cases a.aux <;> cases b.aux <;> rfl
  have h2 : (rej a.s2 b.s2 || match a.aux, b.aux with | .a2, .a2 => true | _, _ => false) =
      (rej b.s2 a.s2 || match b.aux, a.aux with | .a2, .a2 => true | _, _ => false) := by
    rw [rej_symm]; cases a.aux <;> cases b.aux <;> rfl
  rw [h0, h1, h2, rej_symm a.s3, rej_symm a.s4, rej_symm a.s5, rej_symm a.s6]
  generalize (rej b.s0 a.s0 || (b.hasM && a.hasM)) = c0
  generalize (rej b.s1 a.s1 || match b.aux, a.aux with | .a1, .a1 => true | _, _ => false) = c1
  generalize (rej b.s2 a.s2 || match b.aux, a.aux with | .a2, .a2 => true | _, _ => false) = c2
  generalize rej b.s3 a.s3 = c3
  generalize rej b.s4 a.s4 = c4
  generalize rej b.s5 a.s5 = c5
  generalize rej b.s6 a.s6 = c6
  dsimp only
  rw [Bool.or_comm (hitOwn a.own c0 c1 c2 c3 c4 c5 c6)]

theorem pairSafe_o0_hasM {a b : Entry} (ho : a.own = .o0) (ha : a.hasM = true)
    (hb : b.hasM = true) : pairSafe a b = true := by
  simp [pairSafe, ho, ha, hb, hitOwn]

def checkPairs (xs ys : List Entry) : Bool :=
  xs.all fun a => ys.all fun b => pairSafe a b

theorem checkPairs_symm {xs ys : List Entry} (h : checkPairs xs ys = true) :
    checkPairs ys xs = true := by
  simp only [checkPairs, List.all_eq_true] at h ⊢
  intro b hb a ha
  rw [pairSafe_symm]
  exact h a ha b hb

theorem checkPairs_append_left {xs ys zs : List Entry}
    (h1 : checkPairs xs zs = true) (h2 : checkPairs ys zs = true) :
    checkPairs (xs ++ ys) zs = true := by
  simp only [checkPairs, List.all_append, Bool.and_eq_true]
  exact ⟨h1, h2⟩

theorem checkPairs_append_right {xs ys zs : List Entry}
    (h1 : checkPairs xs ys = true) (h2 : checkPairs xs zs = true) :
    checkPairs xs (ys ++ zs) = true := by
  simp only [checkPairs, List.all_eq_true] at h1 h2 ⊢
  intro a ha b hb
  rcases List.mem_append.1 hb with hb | hb
  · exact h1 a ha b hb
  · exact h2 a ha b hb

/-! ## Table blocks -/

def o0Blk0 : List Entry := [
  ⟨.o0, true, .none, false, .M, .B, .B, .M, .M, .R01, .M, [0, 3, 4, 5, 6]⟩,
  ⟨.o0, true, .none, false, .M, .M, .B, .M, .B, .R46, .R04, [0, 1, 3, 5, 6]⟩,
  ⟨.o0, true, .none, false, .M, .M, .B, .M, .R56, .B, .R05, [0, 1, 3, 4, 6]⟩,
  ⟨.o0, true, .none, false, .M, .M, .M, .B, .B, .R23, .M, [0, 1, 2, 5, 6]⟩,
  ⟨.o0, true, .none, false, .M, .M, .M, .B, .B, .R46, .R04, [0, 1, 2, 5, 6]⟩,
  ⟨.o0, true, .none, false, .M, .M, .M, .B, .M, .R13, .B, [0, 1, 2, 4, 5]⟩,
  ⟨.o0, true, .none, false, .M, .M, .M, .B, .R56, .B, .R05, [0, 1, 2, 4, 6]⟩,
  ⟨.o0, true, .none, false, .M, .M, .M, .M, .B, .R14, .B, [0, 1, 2, 3, 5]⟩,
  ⟨.o0, true, .none, false, .M, .M, .R03, .B, .B, .M, .M, [0, 1, 2, 5, 6]⟩,
  ⟨.o0, true, .none, false, .M, .M, .R03, .B, .B, .R23, .M, [0, 1, 2, 5, 6]⟩,
  ⟨.o0, true, .none, false, .M, .M, .R03, .B, .M, .B, .M, [0, 1, 2, 4, 6]⟩,
  ⟨.o0, true, .none, false, .M, .M, .R04, .B, .B, .M, .M, [0, 1, 2, 5, 6]⟩,
  ⟨.o0, true, .none, false, .M, .M, .R04, .M, .B, .B, .M, [0, 1, 2, 3, 6]⟩,
  ⟨.o0, true, .none, false, .M, .M, .R05, .B, .M, .B, .M, [0, 1, 2, 4, 6]⟩,
  ⟨.o0, true, .none, false, .M, .M, .R05, .M, .B, .B, .M, [0, 1, 2, 3, 6]⟩,
  ⟨.o0, true, .none, false, .M, .M, .R06, .M, .M, .B, .B, [0, 1, 2, 3, 4]⟩,
  ⟨.o0, true, .none, false, .M, .R03, .M, .B, .B, .R13, .M, [0, 1, 2, 5, 6]⟩,
  ⟨.o0, true, .none, false, .M, .R04, .B, .M, .B, .M, .M, [0, 1, 3, 5, 6]⟩,
  ⟨.o0, true, .none, false, .M, .R04, .M, .B, .B, .M, .M, [0, 1, 2, 5, 6]⟩,
  ⟨.o0, true, .none, false, .M, .R04, .M, .R14, .B, .B, .M, [0, 1, 2, 3, 6]⟩,
  ⟨.o0, true, .none, false, .M, .M, .B, .R06, .M, .R36, .R03, [0, 1, 3, 4, 5]⟩,
  ⟨.o0, true, .none, false, .M, .M, .M, .M, .N, .R14, .B, [0, 1, 2, 3, 5]⟩,
  ⟨.o0, true, .none, false, .M, .M, .M, .N, .M, .R13, .B, [0, 1, 2, 4, 5]⟩,
  ⟨.o0, true, .none, false, .M, .M, .M, .R06, .B, .R36, .R03, [0, 1, 2, 3, 5]⟩,
  ⟨.o0, true, .none, false, .M, .M, .R04, .B, .N, .M, .M, [0, 1, 2, 5, 6]⟩,
  ⟨.o0, true, .none, false, .M, .M, .R05, .M, .B, .R02, .M, [0, 1, 2, 3, 5]⟩,
  ⟨.o0, true, .none, false, .M, .M, .R06, .B, .M, .R26, .R02, [0, 1, 2, 4, 5]⟩,
  ⟨.o0, true, .none, false, .M, .M, .R06, .M, .B, .R26, .R02, [0, 1, 2, 3, 5]⟩,
  ⟨.o0, true, .none, false, .M, .R02, .R01, .B, .M, .R12, .M, [0, 1, 2, 4, 5]⟩,
  ⟨.o0, true, .none, false, .M, .R02, .R01, .M, .B, .R12, .M, [0, 1, 2, 3, 5]⟩
]

def regBlk0 : List Entry := [
  ⟨.any, false, .a2, false, .B, .B, .R01, .U, .U, .R01, .R01, [2, 3, 4, 5, 6]⟩,
  ⟨.any, false, .a2, false, .B, .B, .R01, .U, .U, .R01, .R12, [2, 3, 4, 5, 6]⟩,
  ⟨.any, true, .none, false, .B, .B, .M, .M, .M, .R01, .M, [2, 3, 4, 5, 6]⟩,
  ⟨.any, true, .none, false, .B, .B, .M, .M, .M, .M, .R01, [2, 3, 4, 5, 6]⟩,
  ⟨.o4, true, .none, true, .B, .B, .M, .M, .T, .M, .M, [2, 3, 4, 5, 6]⟩,
  ⟨.o3, true, .none, true, .B, .B, .M, .T, .M, .M, .M, [2, 3, 4, 5, 6]⟩,
  ⟨.o2, true, .none, true, .B, .B, .T, .M, .M, .M, .M, [2, 3, 4, 5, 6]⟩,
  ⟨.any, false, .none, false, .B, .B, .U, .U, .U, .R01, .R01, [2, 3, 4, 5, 6]⟩,
  ⟨.any, false, .none, false, .B, .B, .U, .U, .U, .R01, .R12, [2, 3, 4, 5, 6]⟩,
  ⟨.any, false, .a1, false, .B, .R02, .B, .U, .U, .R02, .R01, [1, 3, 4, 5, 6]⟩,
  ⟨.any, false, .a1, false, .B, .R02, .B, .U, .U, .R02, .R02, [1, 3, 4, 5, 6]⟩,
  ⟨.any, false, .none, false, .B, .R02, .B, .U, .U, .U, .R01, [1, 3, 4, 5, 6]⟩,
  ⟨.any, false, .none, false, .B, .R02, .B, .U, .U, .U, .R02, [1, 3, 4, 5, 6]⟩,
  ⟨.any, false, .a1, false, .B, .R03, .R03, .B, .U, .U, .R01, [1, 2, 4, 5, 6]⟩,
  ⟨.any, false, .a1, false, .B, .R03, .R03, .B, .U, .U, .R03, [1, 2, 4, 5, 6]⟩,
  ⟨.any, false, .none, false, .B, .R03, .U, .B, .U, .U, .R01, [1, 2, 4, 5, 6]⟩,
  ⟨.any, false, .none, false, .B, .R03, .U, .B, .U, .U, .R03, [1, 2, 4, 5, 6]⟩,
  ⟨.any, false, .a1, false, .B, .R04, .R04, .U, .B, .U, .R01, [1, 2, 3, 5, 6]⟩,
  ⟨.any, false, .a1, false, .B, .R04, .R04, .U, .B, .U, .R04, [1, 2, 3, 5, 6]⟩,
  ⟨.any, false, .none, false, .B, .R04, .U, .U, .B, .U, .R01, [1, 2, 3, 5, 6]⟩,
  ⟨.any, false, .none, false, .B, .R04, .U, .U, .B, .U, .R04, [1, 2, 3, 5, 6]⟩,
  ⟨.any, false, .a1, false, .B, .R05, .R05, .U, .U, .B, .R01, [1, 2, 3, 4, 6]⟩,
  ⟨.any, false, .a1, false, .B, .R05, .R05, .U, .U, .B, .R05, [1, 2, 3, 4, 6]⟩,
  ⟨.any, false, .a1, false, .B, .R05, .R06, .R06, .U, .U, .B, [1, 2, 3, 4, 5]⟩,
  ⟨.any, false, .none, false, .B, .R05, .R06, .U, .U, .U, .B, [1, 2, 3, 4, 5]⟩,
  ⟨.any, true, .none, false, .B, .R05, .M, .M, .M, .M, .B, [1, 2, 3, 4, 5]⟩,
  ⟨.any, false, .none, false, .B, .R05, .U, .R06, .U, .U, .B, [1, 2, 3, 4, 5]⟩,
  ⟨.any, false, .none, false, .B, .R05, .U, .U, .U, .B, .R01, [1, 2, 3, 4, 6]⟩,
  ⟨.any, false, .none, false, .B, .R05, .U, .U, .U, .B, .R05, [1, 2, 3, 4, 6]⟩,
  ⟨.any, false, .none, false, .B, .R05, .U, .U, .U, .U, .B, [1, 2, 3, 4, 5]⟩,
  ⟨.any, true, .none, false, .B, .M, .B, .M, .M, .M, .R01, [1, 3, 4, 5, 6]⟩,
  ⟨.o5, true, .none, true, .B, .M, .B, .M, .M, .T, .M, [1, 3, 4, 5, 6]⟩,
  ⟨.o4, true, .none, true, .B, .M, .B, .M, .T, .M, .M, [1, 3, 4, 5, 6]⟩,
  ⟨.o3, true, .none, true, .B, .M, .B, .T, .M, .M, .M, [1, 3, 4, 5, 6]⟩,
  ⟨.any, true, .none, false, .B, .M, .M, .B, .M, .M, .R01, [1, 2, 4, 5, 6]⟩,
  ⟨.o5, true, .none, true, .B, .M, .M, .B, .M, .T, .M, [1, 2, 4, 5, 6]⟩,
  ⟨.o4, true, .none, true, .B, .M, .M, .B, .T, .M, .M, [1, 2, 4, 5, 6]⟩,
  ⟨.any, true, .none, false, .B, .M, .M, .M, .B, .M, .R01, [1, 2, 3, 5, 6]⟩,
  ⟨.o5, true, .none, true, .B, .M, .M, .M, .B, .T, .M, [1, 2, 3, 5, 6]⟩,
  ⟨.any, true, .none, false, .B, .M, .M, .M, .M, .B, .R01, [1, 2, 3, 4, 6]⟩,
  ⟨.o5, true, .none, true, .B, .M, .M, .M, .M, .T, .B, [1, 2, 3, 4, 5]⟩,
  ⟨.o4, true, .none, true, .B, .M, .M, .M, .T, .B, .M, [1, 2, 3, 4, 6]⟩,
  ⟨.o4, true, .none, true, .B, .M, .M, .M, .T, .M, .B, [1, 2, 3, 4, 5]⟩
]

def regBlk1 : List Entry := [
  ⟨.o3, true, .none, true, .B, .M, .M, .T, .B, .M, .M, [1, 2, 3, 5, 6]⟩,
  ⟨.o3, true, .none, true, .B, .M, .M, .T, .M, .B, .M, [1, 2, 3, 4, 6]⟩,
  ⟨.o3, true, .none, true, .B, .M, .M, .T, .M, .M, .B, [1, 2, 3, 4, 5]⟩,
  ⟨.o2, true, .none, true, .B, .M, .T, .B, .M, .M, .M, [1, 2, 4, 5, 6]⟩,
  ⟨.o2, true, .none, true, .B, .M, .T, .M, .B, .M, .M, [1, 2, 3, 5, 6]⟩,
  ⟨.o2, true, .none, true, .B, .M, .T, .M, .M, .B, .M, [1, 2, 3, 4, 6]⟩,
  ⟨.o2, true, .none, true, .B, .M, .T, .M, .M, .M, .B, [1, 2, 3, 4, 5]⟩,
  ⟨.o1, true, .none, true, .B, .T, .B, .M, .M, .M, .M, [1, 3, 4, 5, 6]⟩,
  ⟨.o1, true, .none, true, .B, .T, .M, .B, .M, .M, .M, [1, 2, 4, 5, 6]⟩,
  ⟨.o1, true, .none, true, .B, .T, .M, .M, .B, .M, .M, [1, 2, 3, 5, 6]⟩,
  ⟨.o1, true, .none, true, .B, .T, .M, .M, .M, .B, .M, [1, 2, 3, 4, 6]⟩,
  ⟨.any, false, .none, false, .B, .U, .B, .U, .U, .R02, .R01, [1, 3, 4, 5, 6]⟩,
  ⟨.any, false, .none, false, .B, .U, .B, .U, .U, .R02, .R02, [1, 3, 4, 5, 6]⟩,
  ⟨.any, false, .none, false, .B, .U, .B, .U, .U, .U, .R01, [1, 3, 4, 5, 6]⟩,
  ⟨.any, false, .none, false, .B, .U, .B, .U, .U, .U, .R02, [1, 3, 4, 5, 6]⟩,
  ⟨.any, false, .none, false, .B, .U, .R03, .B, .U, .U, .R01, [1, 2, 4, 5, 6]⟩,
  ⟨.any, false, .none, false, .B, .U, .R03, .B, .U, .U, .R03, [1, 2, 4, 5, 6]⟩,
  ⟨.any, false, .none, false, .B, .U, .R04, .U, .B, .U, .R01, [1, 2, 3, 5, 6]⟩,
  ⟨.any, false, .none, false, .B, .U, .R04, .U, .B, .U, .R04, [1, 2, 3, 5, 6]⟩,
  ⟨.any, false, .none, false, .B, .U, .R05, .U, .U, .B, .R01, [1, 2, 3, 4, 6]⟩,
  ⟨.any, false, .none, false, .B, .U, .R05, .U, .U, .B, .R05, [1, 2, 3, 4, 6]⟩,
  ⟨.any, false, .none, false, .B, .U, .R06, .R06, .U, .U, .B, [1, 2, 3, 4, 5]⟩,
  ⟨.any, false, .none, false, .B, .U, .R06, .U, .U, .U, .B, [1, 2, 3, 4, 5]⟩,
  ⟨.any, false, .none, false, .B, .U, .U, .B, .U, .U, .R01, [1, 2, 4, 5, 6]⟩,
  ⟨.any, false, .none, false, .B, .U, .U, .B, .U, .U, .R03, [1, 2, 4, 5, 6]⟩,
  ⟨.any, false, .none, false, .B, .U, .U, .R06, .U, .U, .B, [1, 2, 3, 4, 5]⟩,
  ⟨.any, false, .none, false, .B, .U, .U, .U, .B, .U, .R01, [1, 2, 3, 5, 6]⟩,
  ⟨.any, false, .none, false, .B, .U, .U, .U, .B, .U, .R04, [1, 2, 3, 5, 6]⟩,
  ⟨.any, false, .none, false, .B, .U, .U, .U, .U, .B, .R01, [1, 2, 3, 4, 6]⟩,
  ⟨.any, false, .none, false, .B, .U, .U, .U, .U, .B, .R05, [1, 2, 3, 4, 6]⟩,
  ⟨.any, false, .none, false, .B, .U, .U, .U, .U, .U, .B, [1, 2, 3, 4, 5]⟩,
  ⟨.any, true, .none, false, .M, .B, .B, .M, .M, .R12, .R02, [0, 3, 4, 5, 6]⟩,
  ⟨.any, true, .none, false, .M, .B, .B, .M, .M, .R12, .R12, [0, 3, 4, 5, 6]⟩,
  ⟨.any, true, .none, false, .M, .B, .B, .M, .M, .R12, .M, [0, 3, 4, 5, 6]⟩,
  ⟨.any, true, .none, false, .M, .B, .B, .M, .M, .M, .R02, [0, 3, 4, 5, 6]⟩,
  ⟨.any, true, .none, false, .M, .B, .B, .M, .M, .M, .R12, [0, 3, 4, 5, 6]⟩,
  ⟨.any, true, .none, false, .M, .B, .B, .M, .M, .M, .M, [0, 3, 4, 5, 6]⟩,
  ⟨.any, true, .none, false, .M, .B, .R01, .B, .M, .R13, .M, [0, 2, 4, 5, 6]⟩,
  ⟨.any, true, .none, false, .M, .B, .R01, .B, .M, .M, .R03, [0, 2, 4, 5, 6]⟩,
  ⟨.any, true, .none, false, .M, .B, .R01, .B, .M, .M, .M, [0, 2, 4, 5, 6]⟩,
  ⟨.any, true, .none, false, .M, .B, .R01, .R14, .B, .M, .M, [0, 2, 3, 5, 6]⟩,
  ⟨.any, true, .none, false, .M, .B, .R01, .M, .B, .R14, .M, [0, 2, 3, 5, 6]⟩,
  ⟨.any, true, .none, false, .M, .B, .R01, .M, .B, .M, .R04, [0, 2, 3, 5, 6]⟩
]

def regBlk2 : List Entry := [
  ⟨.any, true, .none, false, .M, .B, .R01, .M, .B, .M, .M, [0, 2, 3, 5, 6]⟩,
  ⟨.any, true, .none, false, .M, .B, .R01, .M, .M, .R16, .B, [0, 2, 3, 4, 5]⟩,
  ⟨.any, true, .none, false, .M, .B, .R01, .M, .M, .M, .B, [0, 2, 3, 4, 5]⟩,
  ⟨.any, true, .none, false, .M, .B, .R15, .R15, .M, .B, .M, [0, 2, 3, 4, 6]⟩,
  ⟨.any, true, .none, false, .M, .B, .R15, .M, .R15, .B, .M, [0, 2, 3, 4, 6]⟩,
  ⟨.any, true, .none, false, .M, .B, .R15, .M, .M, .B, .R05, [0, 2, 3, 4, 6]⟩,
  ⟨.any, true, .none, false, .M, .B, .R15, .M, .M, .B, .M, [0, 2, 3, 4, 6]⟩,
  ⟨.any, true, .none, false, .M, .B, .M, .B, .M, .R13, .R03, [0, 2, 4, 5, 6]⟩,
  ⟨.any, true, .none, false, .M, .B, .M, .B, .M, .R13, .R12, [0, 2, 4, 5, 6]⟩,
  ⟨.any, true, .none, false, .M, .B, .M, .B, .M, .R13, .M, [0, 2, 4, 5, 6]⟩,
  ⟨.any, true, .none, false, .M, .B, .M, .B, .M, .M, .R03, [0, 2, 4, 5, 6]⟩,
  ⟨.any, true, .none, false, .M, .B, .M, .B, .M, .M, .R12, [0, 2, 4, 5, 6]⟩,
  ⟨.any, true, .none, false, .M, .B, .M, .B, .M, .M, .M, [0, 2, 4, 5, 6]⟩,
  ⟨.any, true, .none, false, .M, .B, .M, .R14, .B, .R14, .M, [0, 2, 3, 5, 6]⟩,
  ⟨.any, true, .none, false, .M, .B, .M, .R14, .B, .M, .R04, [0, 2, 3, 5, 6]⟩,
  ⟨.any, true, .none, false, .M, .B, .M, .R14, .B, .M, .M, [0, 2, 3, 5, 6]⟩,
  ⟨.any, true, .none, false, .M, .B, .M, .M, .B, .R14, .R04, [0, 2, 3, 5, 6]⟩,
  ⟨.any, true, .none, false, .M, .B, .M, .M, .B, .R14, .R12, [0, 2, 3, 5, 6]⟩,
  ⟨.any, true, .none, false, .M, .B, .M, .M, .B, .R14, .M, [0, 2, 3, 5, 6]⟩,
  ⟨.any, true, .none, false, .M, .B, .M, .M, .B, .M, .R04, [0, 2, 3, 5, 6]⟩,
  ⟨.any, true, .none, false, .M, .B, .M, .M, .B, .M, .R12, [0, 2, 3, 5, 6]⟩,
  ⟨.any, true, .none, false, .M, .B, .M, .M, .B, .M, .M, [0, 2, 3, 5, 6]⟩,
  ⟨.any, true, .none, false, .M, .B, .M, .M, .R15, .B, .R05, [0, 2, 3, 4, 6]⟩,
  ⟨.any, true, .none, false, .M, .B, .M, .M, .R15, .B, .M, [0, 2, 3, 4, 6]⟩,
  ⟨.any, true, .none, false, .M, .B, .M, .M, .M, .B, .R05, [0, 2, 3, 4, 6]⟩,
  ⟨.any, true, .none, false, .M, .B, .M, .M, .M, .B, .M, [0, 2, 3, 4, 6]⟩,
  ⟨.any, true, .none, false, .M, .B, .M, .M, .M, .R01, .B, [0, 2, 3, 4, 5]⟩,
  ⟨.any, true, .none, false, .M, .B, .M, .M, .M, .R16, .B, [0, 2, 3, 4, 5]⟩,
  ⟨.any, true, .none, false, .M, .B, .M, .M, .M, .M, .B, [0, 2, 3, 4, 5]⟩,
  ⟨.any, true, .none, false, .M, .R02, .B, .M, .B, .M, .R04, [0, 1, 3, 5, 6]⟩,
  ⟨.any, true, .none, false, .M, .R02, .B, .M, .B, .M, .M, [0, 1, 3, 5, 6]⟩,
  ⟨.any, true, .none, false, .M, .R02, .B, .M, .M, .B, .R05, [0, 1, 3, 4, 6]⟩,
  ⟨.any, true, .none, false, .M, .R02, .B, .M, .M, .B, .M, [0, 1, 3, 4, 6]⟩,
  ⟨.any, true, .none, false, .M, .R02, .B, .M, .M, .R26, .B, [0, 1, 3, 4, 5]⟩,
  ⟨.any, true, .none, false, .M, .R02, .B, .M, .M, .M, .B, [0, 1, 3, 4, 5]⟩,
  ⟨.any, true, .none, false, .M, .R03, .B, .B, .M, .R23, .M, [0, 1, 4, 5, 6]⟩,
  ⟨.any, true, .none, false, .M, .R03, .B, .B, .M, .M, .R02, [0, 1, 4, 5, 6]⟩,
  ⟨.any, true, .none, false, .M, .R03, .B, .B, .M, .M, .M, [0, 1, 4, 5, 6]⟩,
  ⟨.any, true, .none, false, .M, .R03, .R34, .B, .B, .M, .M, [0, 1, 2, 5, 6]⟩,
  ⟨.any, true, .none, false, .M, .R03, .R35, .B, .M, .B, .M, [0, 1, 2, 4, 6]⟩,
  ⟨.any, true, .none, false, .M, .R03, .R36, .B, .M, .M, .B, [0, 1, 2, 4, 5]⟩,
  ⟨.any, true, .none, false, .M, .R03, .M, .B, .B, .M, .R04, [0, 1, 2, 5, 6]⟩,
  ⟨.any, true, .none, false, .M, .R03, .M, .B, .B, .M, .M, [0, 1, 2, 5, 6]⟩
]

def regBlk3 : List Entry := [
  ⟨.any, true, .none, false, .M, .R03, .M, .B, .M, .B, .R05, [0, 1, 2, 4, 6]⟩,
  ⟨.any, true, .none, false, .M, .R03, .M, .B, .M, .B, .M, [0, 1, 2, 4, 6]⟩,
  ⟨.any, true, .none, false, .M, .R03, .M, .B, .M, .R36, .B, [0, 1, 2, 4, 5]⟩,
  ⟨.any, true, .none, false, .M, .R03, .M, .B, .M, .M, .B, [0, 1, 2, 4, 5]⟩,
  ⟨.any, true, .none, false, .M, .R04, .R45, .M, .B, .B, .M, [0, 1, 2, 3, 6]⟩,
  ⟨.any, true, .none, false, .M, .R04, .R46, .M, .B, .M, .B, [0, 1, 2, 3, 5]⟩,
  ⟨.any, true, .none, false, .M, .R04, .M, .R45, .B, .B, .M, [0, 1, 2, 3, 6]⟩,
  ⟨.any, true, .none, false, .M, .R04, .M, .M, .B, .B, .R05, [0, 1, 2, 3, 6]⟩,
  ⟨.any, true, .none, false, .M, .R04, .M, .M, .B, .B, .M, [0, 1, 2, 3, 6]⟩,
  ⟨.any, true, .none, false, .M, .R04, .M, .M, .B, .R46, .B, [0, 1, 2, 3, 5]⟩,
  ⟨.any, true, .none, false, .M, .R04, .M, .M, .B, .M, .B, [0, 1, 2, 3, 5]⟩,
  ⟨.any, true, .none, false, .M, .R05, .R56, .M, .M, .B, .B, [0, 1, 2, 3, 4]⟩,
  ⟨.any, true, .none, false, .M, .R05, .M, .M, .R56, .B, .B, [0, 1, 2, 3, 4]⟩,
  ⟨.any, true, .none, false, .M, .R05, .M, .M, .M, .B, .B, [0, 1, 2, 3, 4]⟩,
  ⟨.any, true, .none, false, .M, .M, .B, .B, .M, .R23, .M, [0, 1, 4, 5, 6]⟩,
  ⟨.any, true, .none, false, .M, .M, .B, .B, .M, .M, .R02, [0, 1, 4, 5, 6]⟩,
  ⟨.any, true, .none, false, .M, .M, .B, .B, .M, .M, .R03, [0, 1, 4, 5, 6]⟩,
  ⟨.any, true, .none, false, .M, .M, .B, .B, .M, .M, .M, [0, 1, 4, 5, 6]⟩,
  ⟨.any, true, .none, false, .M, .M, .B, .M, .B, .M, .R02, [0, 1, 3, 5, 6]⟩,
  ⟨.any, true, .none, false, .M, .M, .B, .M, .B, .M, .R04, [0, 1, 3, 5, 6]⟩,
  ⟨.any, true, .none, false, .M, .M, .B, .M, .B, .M, .M, [0, 1, 3, 5, 6]⟩,
  ⟨.any, true, .none, false, .M, .M, .B, .M, .M, .B, .R02, [0, 1, 3, 4, 6]⟩,
  ⟨.any, true, .none, false, .M, .M, .B, .M, .M, .B, .R05, [0, 1, 3, 4, 6]⟩,
  ⟨.any, true, .none, false, .M, .M, .B, .M, .M, .B, .M, [0, 1, 3, 4, 6]⟩,
  ⟨.any, true, .none, false, .M, .M, .B, .M, .M, .R02, .B, [0, 1, 3, 4, 5]⟩,
  ⟨.any, true, .none, false, .M, .M, .B, .M, .M, .R26, .B, [0, 1, 3, 4, 5]⟩,
  ⟨.any, true, .none, false, .M, .M, .B, .M, .M, .M, .B, [0, 1, 3, 4, 5]⟩,
  ⟨.any, true, .none, false, .M, .M, .M, .B, .B, .M, .R03, [0, 1, 2, 5, 6]⟩,
  ⟨.any, true, .none, false, .M, .M, .M, .B, .B, .M, .R04, [0, 1, 2, 5, 6]⟩,
  ⟨.any, true, .none, false, .M, .M, .M, .B, .B, .M, .M, [0, 1, 2, 5, 6]⟩,
  ⟨.any, true, .none, false, .M, .M, .M, .B, .M, .B, .R03, [0, 1, 2, 4, 6]⟩,
  ⟨.any, true, .none, false, .M, .M, .M, .B, .M, .B, .R05, [0, 1, 2, 4, 6]⟩,
  ⟨.any, true, .none, false, .M, .M, .M, .B, .M, .B, .M, [0, 1, 2, 4, 6]⟩,
  ⟨.any, true, .none, false, .M, .M, .M, .B, .M, .R36, .B, [0, 1, 2, 4, 5]⟩,
  ⟨.any, true, .none, false, .M, .M, .M, .B, .M, .M, .B, [0, 1, 2, 4, 5]⟩,
  ⟨.any, true, .none, false, .M, .M, .M, .R45, .B, .B, .M, [0, 1, 2, 3, 6]⟩,
  ⟨.any, true, .none, false, .M, .M, .M, .M, .B, .B, .R04, [0, 1, 2, 3, 6]⟩,
  ⟨.any, true, .none, false, .M, .M, .M, .M, .B, .B, .R05, [0, 1, 2, 3, 6]⟩,
  ⟨.any, true, .none, false, .M, .M, .M, .M, .B, .B, .M, [0, 1, 2, 3, 6]⟩,
  ⟨.any, true, .none, false, .M, .M, .M, .M, .B, .R46, .B, [0, 1, 2, 3, 5]⟩,
  ⟨.any, true, .none, false, .M, .M, .M, .M, .B, .M, .B, [0, 1, 2, 3, 5]⟩,
  ⟨.any, true, .none, false, .M, .M, .M, .M, .R56, .B, .B, [0, 1, 2, 3, 4]⟩,
  ⟨.any, true, .none, false, .M, .M, .M, .M, .M, .B, .B, [0, 1, 2, 3, 4]⟩
]

def aug1Blk0 : List Entry := [
  ⟨.o1, true, .none, false, .M, .M, .M, .B, .B, .R02, .M, [0, 1, 2, 5, 6]⟩,
  ⟨.o1, true, .none, false, .M, .M, .M, .B, .B, .R23, .M, [0, 1, 2, 5, 6]⟩,
  ⟨.o1, true, .none, false, .M, .M, .M, .B, .M, .R13, .B, [0, 1, 2, 4, 5]⟩,
  ⟨.o1, true, .none, false, .M, .M, .M, .M, .B, .R14, .B, [0, 1, 2, 3, 5]⟩,
  ⟨.o1, true, .none, false, .M, .R03, .M, .B, .B, .R13, .M, [0, 1, 2, 5, 6]⟩,
  ⟨.o1, true, .none, false, .M, .R04, .B, .M, .B, .M, .M, [0, 1, 3, 5, 6]⟩,
  ⟨.o1, true, .none, false, .M, .R04, .B, .R14, .B, .M, .M, [0, 1, 3, 5, 6]⟩,
  ⟨.o1, true, .none, false, .M, .R04, .M, .B, .B, .M, .M, [0, 1, 2, 5, 6]⟩,
  ⟨.o1, true, .none, false, .M, .R04, .M, .B, .B, .R14, .M, [0, 1, 2, 5, 6]⟩,
  ⟨.o1, true, .none, false, .M, .M, .B, .M, .S, .M, .R01, [0, 1, 3, 5, 6]⟩,
  ⟨.o1, true, .none, false, .M, .M, .M, .B, .S, .M, .R01, [0, 1, 2, 5, 6]⟩,
  ⟨.o1, true, .none, false, .M, .M, .M, .M, .N, .R14, .B, [0, 1, 2, 3, 5]⟩,
  ⟨.o1, true, .none, false, .M, .M, .M, .M, .S, .B, .R01, [0, 1, 2, 3, 6]⟩,
  ⟨.o1, true, .none, false, .M, .M, .M, .M, .S, .R01, .B, [0, 1, 2, 3, 5]⟩,
  ⟨.o1, true, .none, false, .M, .M, .M, .N, .M, .R13, .B, [0, 1, 2, 4, 5]⟩,
  ⟨.o1, true, .none, false, .M, .R02, .R01, .M, .B, .R12, .M, [0, 1, 2, 3, 5]⟩,
  ⟨.o1, true, .none, false, .M, .R03, .M, .B, .S, .M, .R03, [0, 1, 2, 5, 6]⟩,
  ⟨.o1, true, .none, false, .M, .R03, .M, .B, .S, .R13, .M, [0, 1, 2, 5, 6]⟩,
  ⟨.o1, true, .none, false, .M, .R03, .M, .N, .B, .R13, .M, [0, 1, 2, 5, 6]⟩,
  ⟨.o1, true, .none, false, .M, .R03, .R03, .B, .S, .M, .M, [0, 1, 2, 5, 6]⟩,
  ⟨.o1, true, .none, false, .M, .R05, .M, .M, .S, .B, .M, [0, 1, 2, 3, 6]⟩,
  ⟨.o1, true, .none, false, .M, .R05, .M, .M, .S, .B, .R05, [0, 1, 2, 3, 6]⟩,
  ⟨.o1, true, .none, false, .M, .R05, .R15, .M, .S, .B, .M, [0, 1, 2, 3, 6]⟩,
  ⟨.o1, true, .none, false, .M, .R02, .R01, .M, .S, .M, .R02, [0, 1, 2, 3, 5]⟩,
  ⟨.o1, true, .none, false, .M, .R02, .R01, .M, .S, .R12, .M, [0, 1, 2, 3, 5]⟩,
  ⟨.o1, true, .none, false, .M, .R02, .R05, .M, .S, .R02, .M, [0, 1, 2, 3, 5]⟩,
  ⟨.o1, true, .none, false, .M, .R02, .R06, .M, .S, .M, .R02, [0, 1, 2, 3, 5]⟩,
  ⟨.o1, true, .none, false, .M, .R03, .M, .R06, .S, .M, .R03, [0, 1, 2, 3, 5]⟩,
  ⟨.o1, true, .none, false, .M, .R03, .R01, .N, .S, .M, .M, [0, 1, 2, 5, 6]⟩,
  ⟨.o1, true, .none, false, .M, .R05, .M, .M, .S, .N, .R05, [0, 1, 2, 3, 6]⟩
]

def aug2Blk0 : List Entry := [
  ⟨.o2, true, .none, false, .M, .M, .M, .B, .B, .R23, .M, [0, 1, 2, 5, 6]⟩,
  ⟨.o2, true, .none, false, .M, .M, .M, .B, .R56, .B, .R05, [0, 1, 2, 4, 6]⟩,
  ⟨.o2, true, .none, false, .M, .M, .M, .M, .B, .R14, .B, [0, 1, 2, 3, 5]⟩,
  ⟨.o2, true, .none, false, .M, .M, .R03, .B, .B, .M, .M, [0, 1, 2, 5, 6]⟩,
  ⟨.o2, true, .none, false, .M, .M, .R03, .B, .B, .R23, .M, [0, 1, 2, 5, 6]⟩,
  ⟨.o2, true, .none, false, .M, .M, .R04, .B, .B, .M, .M, [0, 1, 2, 5, 6]⟩,
  ⟨.o2, true, .none, false, .M, .M, .R04, .M, .B, .B, .M, [0, 1, 2, 3, 6]⟩,
  ⟨.o2, true, .none, false, .M, .M, .R04, .M, .B, .M, .B, [0, 1, 2, 3, 5]⟩,
  ⟨.o2, true, .none, false, .M, .M, .R05, .M, .B, .B, .M, [0, 1, 2, 3, 6]⟩,
  ⟨.o2, true, .none, false, .M, .R03, .M, .B, .B, .M, .R03, [0, 1, 2, 5, 6]⟩,
  ⟨.o2, true, .none, false, .M, .R03, .M, .B, .B, .R13, .M, [0, 1, 2, 5, 6]⟩,
  ⟨.o2, true, .none, false, .M, .R04, .M, .B, .B, .M, .M, [0, 1, 2, 5, 6]⟩,
  ⟨.o2, true, .none, false, .M, .R04, .M, .B, .B, .M, .R04, [0, 1, 2, 5, 6]⟩,
  ⟨.o2, true, .none, false, .M, .R04, .M, .M, .B, .B, .R04, [0, 1, 2, 3, 6]⟩,
  ⟨.o2, true, .none, false, .M, .R05, .M, .B, .R15, .B, .M, [0, 1, 2, 4, 6]⟩,
  ⟨.o2, true, .none, false, .M, .R05, .M, .M, .B, .B, .M, [0, 1, 2, 3, 6]⟩,
  ⟨.o2, true, .none, false, .M, .R05, .M, .M, .B, .B, .R05, [0, 1, 2, 3, 6]⟩,
  ⟨.o2, true, .none, false, .M, .R05, .R15, .M, .B, .B, .M, [0, 1, 2, 3, 6]⟩,
  ⟨.o2, true, .none, false, .M, .B, .M, .M, .S, .M, .R01, [0, 2, 3, 5, 6]⟩,
  ⟨.o2, true, .none, false, .M, .B, .M, .M, .S, .R01, .M, [0, 2, 3, 5, 6]⟩,
  ⟨.o2, true, .none, false, .M, .M, .M, .B, .S, .M, .R01, [0, 1, 2, 5, 6]⟩,
  ⟨.o2, true, .none, false, .M, .M, .M, .B, .S, .N, .M, [0, 1, 2, 4, 6]⟩,
  ⟨.o2, true, .none, false, .M, .M, .M, .B, .S, .R01, .M, [0, 1, 2, 5, 6]⟩,
  ⟨.o2, true, .none, false, .M, .M, .M, .M, .N, .R14, .B, [0, 1, 2, 3, 5]⟩,
  ⟨.o2, true, .none, false, .M, .M, .M, .M, .S, .B, .R01, [0, 1, 2, 3, 6]⟩,
  ⟨.o2, true, .none, false, .M, .M, .M, .M, .S, .R01, .B, [0, 1, 2, 3, 5]⟩,
  ⟨.o2, true, .none, false, .M, .M, .M, .M, .S, .R13, .B, [0, 1, 2, 3, 5]⟩,
  ⟨.o2, true, .none, false, .M, .M, .M, .N, .M, .R13, .B, [0, 1, 2, 4, 5]⟩,
  ⟨.o2, true, .none, false, .M, .M, .M, .N, .S, .B, .M, [0, 1, 2, 4, 6]⟩,
  ⟨.o2, true, .none, false, .M, .M, .M, .R06, .B, .R36, .R03, [0, 1, 2, 3, 5]⟩,
  ⟨.o2, true, .none, false, .M, .M, .R03, .B, .S, .M, .M, [0, 1, 2, 5, 6]⟩,
  ⟨.o2, true, .none, false, .M, .M, .R03, .B, .S, .M, .R03, [0, 1, 2, 5, 6]⟩,
  ⟨.o2, true, .none, false, .M, .M, .R03, .B, .S, .R23, .M, [0, 1, 2, 5, 6]⟩,
  ⟨.o2, true, .none, false, .M, .M, .R04, .B, .N, .M, .M, [0, 1, 2, 5, 6]⟩,
  ⟨.o2, true, .none, false, .M, .M, .R04, .M, .N, .B, .M, [0, 1, 2, 3, 6]⟩,
  ⟨.o2, true, .none, false, .M, .M, .R05, .B, .M, .R02, .M, [0, 1, 2, 4, 5]⟩,
  ⟨.o2, true, .none, false, .M, .M, .R05, .M, .B, .R02, .M, [0, 1, 2, 3, 5]⟩,
  ⟨.o2, true, .none, false, .M, .M, .R05, .M, .S, .B, .M, [0, 1, 2, 3, 6]⟩,
  ⟨.o2, true, .none, false, .M, .M, .R05, .M, .S, .B, .R05, [0, 1, 2, 3, 6]⟩,
  ⟨.o2, true, .none, false, .M, .M, .R06, .M, .B, .R26, .R02, [0, 1, 2, 3, 5]⟩,
  ⟨.o2, true, .none, false, .M, .N, .M, .B, .S, .M, .M, [0, 2, 4, 5, 6]⟩,
  ⟨.o2, true, .none, false, .M, .N, .M, .M, .S, .B, .M, [0, 2, 3, 4, 6]⟩,
  ⟨.o2, true, .none, false, .M, .N, .M, .M, .S, .M, .B, [0, 2, 3, 4, 5]⟩,
  ⟨.o2, true, .none, false, .M, .R02, .R01, .M, .B, .R12, .M, [0, 1, 2, 3, 5]⟩,
  ⟨.o2, true, .none, false, .M, .R03, .M, .B, .S, .M, .R03, [0, 1, 2, 5, 6]⟩
]

def aug2Blk1 : List Entry := [
  ⟨.o2, true, .none, false, .M, .R03, .M, .B, .S, .R13, .M, [0, 1, 2, 5, 6]⟩,
  ⟨.o2, true, .none, false, .M, .R03, .M, .B, .S, .R13, .R03, [0, 1, 2, 5, 6]⟩,
  ⟨.o2, true, .none, false, .M, .R03, .M, .R06, .B, .M, .R03, [0, 1, 2, 3, 5]⟩,
  ⟨.o2, true, .none, false, .M, .R03, .R03, .B, .S, .M, .M, [0, 1, 2, 5, 6]⟩,
  ⟨.o2, true, .none, false, .M, .R05, .M, .B, .S, .M, .M, [0, 1, 2, 5, 6]⟩,
  ⟨.o2, true, .none, false, .M, .R05, .M, .M, .S, .B, .M, [0, 1, 2, 3, 6]⟩,
  ⟨.o2, true, .none, false, .M, .R05, .M, .M, .S, .B, .R05, [0, 1, 2, 3, 6]⟩,
  ⟨.o2, true, .none, false, .M, .R05, .M, .M, .S, .M, .B, [0, 1, 2, 3, 5]⟩,
  ⟨.o2, true, .none, false, .M, .R05, .R15, .M, .S, .B, .M, [0, 1, 2, 3, 6]⟩,
  ⟨.o2, true, .none, false, .M, .M, .M, .R06, .S, .R36, .R03, [0, 1, 2, 3, 5]⟩,
  ⟨.o2, true, .none, false, .M, .M, .R03, .N, .S, .M, .M, [0, 1, 2, 5, 6]⟩,
  ⟨.o2, true, .none, false, .M, .M, .R03, .N, .S, .M, .R02, [0, 1, 2, 5, 6]⟩,
  ⟨.o2, true, .none, false, .M, .M, .R05, .M, .S, .R02, .M, [0, 1, 2, 3, 5]⟩,
  ⟨.o2, true, .none, false, .M, .M, .R05, .M, .S, .R02, .R02, [0, 1, 2, 3, 5]⟩,
  ⟨.o2, true, .none, false, .M, .M, .R05, .M, .S, .R02, .R05, [0, 1, 2, 3, 5]⟩,
  ⟨.o2, true, .none, false, .M, .M, .R06, .M, .S, .R26, .R02, [0, 1, 2, 3, 5]⟩,
  ⟨.o2, true, .none, false, .M, .R02, .R01, .M, .S, .M, .R02, [0, 1, 2, 3, 5]⟩,
  ⟨.o2, true, .none, false, .M, .R02, .R01, .M, .S, .R12, .M, [0, 1, 2, 3, 5]⟩,
  ⟨.o2, true, .none, false, .M, .R02, .R05, .M, .S, .R02, .M, [0, 1, 2, 3, 5]⟩,
  ⟨.o2, true, .none, false, .M, .R02, .R06, .M, .S, .M, .R02, [0, 1, 2, 3, 5]⟩,
  ⟨.o2, true, .none, false, .M, .R03, .M, .R06, .S, .M, .R03, [0, 1, 2, 3, 5]⟩,
  ⟨.o2, true, .none, false, .M, .R03, .M, .R06, .S, .R36, .R03, [0, 1, 2, 3, 5]⟩,
  ⟨.o2, true, .none, false, .M, .R03, .R01, .N, .S, .M, .M, [0, 1, 2, 5, 6]⟩
]

def aug3Blk0 : List Entry := [
  ⟨.o3, true, .none, false, .M, .M, .B, .M, .B, .R46, .R04, [0, 1, 3, 5, 6]⟩,
  ⟨.o3, true, .none, false, .M, .M, .M, .M, .B, .R12, .B, [0, 1, 2, 3, 5]⟩,
  ⟨.o3, true, .none, false, .M, .M, .M, .M, .B, .R14, .B, [0, 1, 2, 3, 5]⟩,
  ⟨.o3, true, .none, false, .M, .M, .R04, .M, .B, .B, .M, [0, 1, 2, 3, 6]⟩,
  ⟨.o3, true, .none, false, .M, .M, .R04, .M, .B, .B, .R04, [0, 1, 2, 3, 6]⟩,
  ⟨.o3, true, .none, false, .M, .M, .R05, .M, .B, .B, .M, [0, 1, 2, 3, 6]⟩,
  ⟨.o3, true, .none, false, .M, .M, .R05, .M, .B, .B, .R05, [0, 1, 2, 3, 6]⟩,
  ⟨.o3, true, .none, false, .M, .R02, .R04, .M, .B, .B, .M, [0, 1, 2, 3, 6]⟩,
  ⟨.o3, true, .none, false, .M, .R02, .R05, .M, .B, .B, .M, [0, 1, 2, 3, 6]⟩,
  ⟨.o3, true, .none, false, .M, .R04, .B, .R14, .B, .M, .M, [0, 1, 3, 5, 6]⟩,
  ⟨.o3, true, .none, false, .M, .R04, .M, .M, .B, .B, .R04, [0, 1, 2, 3, 6]⟩,
  ⟨.o3, true, .none, false, .M, .R05, .M, .M, .B, .B, .M, [0, 1, 2, 3, 6]⟩,
  ⟨.o3, true, .none, false, .M, .R05, .M, .M, .B, .B, .R05, [0, 1, 2, 3, 6]⟩,
  ⟨.o3, true, .none, false, .M, .B, .M, .M, .S, .M, .R01, [0, 2, 3, 5, 6]⟩,
  ⟨.o3, true, .none, false, .M, .B, .M, .M, .S, .R01, .M, [0, 2, 3, 5, 6]⟩,
  ⟨.o3, true, .none, false, .M, .M, .B, .M, .S, .M, .R01, [0, 1, 3, 5, 6]⟩,
  ⟨.o3, true, .none, false, .M, .M, .B, .M, .S, .R01, .M, [0, 1, 3, 5, 6]⟩,
  ⟨.o3, true, .none, false, .M, .M, .M, .M, .S, .B, .R01, [0, 1, 2, 3, 6]⟩,
  ⟨.o3, true, .none, false, .M, .M, .M, .M, .S, .R01, .B, [0, 1, 2, 3, 5]⟩,
  ⟨.o3, true, .none, false, .M, .M, .M, .M, .S, .R12, .B, [0, 1, 2, 3, 5]⟩,
  ⟨.o3, true, .none, false, .M, .M, .M, .R06, .B, .R36, .R03, [0, 1, 2, 3, 5]⟩,
  ⟨.o3, true, .none, false, .M, .M, .R05, .M, .S, .B, .M, [0, 1, 2, 3, 6]⟩,
  ⟨.o3, true, .none, false, .M, .M, .R05, .M, .S, .B, .R05, [0, 1, 2, 3, 6]⟩,
  ⟨.o3, true, .none, false, .M, .M, .R06, .M, .B, .R26, .R02, [0, 1, 2, 3, 5]⟩,
  ⟨.o3, true, .none, false, .M, .N, .M, .M, .S, .B, .M, [0, 2, 3, 4, 6]⟩,
  ⟨.o3, true, .none, false, .M, .N, .M, .M, .S, .M, .B, [0, 2, 3, 4, 5]⟩,
  ⟨.o3, true, .none, false, .M, .R02, .R01, .M, .B, .M, .R02, [0, 1, 2, 3, 5]⟩,
  ⟨.o3, true, .none, false, .M, .R02, .R01, .M, .B, .R12, .M, [0, 1, 2, 3, 5]⟩,
  ⟨.o3, true, .none, false, .M, .R02, .R05, .M, .S, .B, .M, [0, 1, 2, 3, 6]⟩,
  ⟨.o3, true, .none, false, .M, .R02, .R05, .M, .S, .B, .R05, [0, 1, 2, 3, 6]⟩,
  ⟨.o3, true, .none, false, .M, .R02, .R06, .M, .B, .M, .R02, [0, 1, 2, 3, 5]⟩,
  ⟨.o3, true, .none, false, .M, .R05, .B, .M, .S, .M, .M, [0, 1, 3, 5, 6]⟩,
  ⟨.o3, true, .none, false, .M, .R05, .M, .M, .S, .B, .M, [0, 1, 2, 3, 6]⟩,
  ⟨.o3, true, .none, false, .M, .R05, .M, .M, .S, .B, .R05, [0, 1, 2, 3, 6]⟩,
  ⟨.o3, true, .none, false, .M, .R05, .M, .M, .S, .M, .B, [0, 1, 2, 3, 5]⟩,
  ⟨.o3, true, .none, false, .M, .M, .M, .R06, .S, .R36, .R03, [0, 1, 2, 3, 5]⟩,
  ⟨.o3, true, .none, false, .M, .M, .R06, .M, .S, .R26, .R02, [0, 1, 2, 3, 5]⟩,
  ⟨.o3, true, .none, false, .M, .N, .M, .M, .S, .R16, .R12, [0, 2, 3, 5, 6]⟩,
  ⟨.o3, true, .none, false, .M, .R02, .R01, .M, .S, .M, .R02, [0, 1, 2, 3, 5]⟩,
  ⟨.o3, true, .none, false, .M, .R02, .R01, .M, .S, .R12, .M, [0, 1, 2, 3, 5]⟩,
  ⟨.o3, true, .none, false, .M, .R02, .R01, .M, .S, .R12, .R02, [0, 1, 2, 3, 5]⟩,
  ⟨.o3, true, .none, false, .M, .R02, .R06, .M, .S, .M, .R02, [0, 1, 2, 3, 5]⟩,
  ⟨.o3, true, .none, false, .M, .R02, .R06, .M, .S, .R26, .R02, [0, 1, 2, 3, 5]⟩,
  ⟨.o3, true, .none, false, .M, .R03, .M, .R06, .S, .M, .R03, [0, 1, 2, 3, 5]⟩
]

def aug4Blk0 : List Entry := [
  ⟨.o4, true, .none, false, .M, .M, .M, .B, .M, .R12, .B, [0, 1, 2, 4, 5]⟩,
  ⟨.o4, true, .none, false, .M, .M, .M, .B, .M, .R13, .B, [0, 1, 2, 4, 5]⟩,
  ⟨.o4, true, .none, false, .M, .M, .M, .B, .R56, .B, .R05, [0, 1, 2, 4, 6]⟩,
  ⟨.o4, true, .none, false, .M, .M, .R03, .B, .M, .B, .M, [0, 1, 2, 4, 6]⟩,
  ⟨.o4, true, .none, false, .M, .M, .R03, .B, .M, .M, .B, [0, 1, 2, 4, 5]⟩,
  ⟨.o4, true, .none, false, .M, .M, .R05, .B, .M, .B, .M, [0, 1, 2, 4, 6]⟩,
  ⟨.o4, true, .none, false, .M, .R05, .M, .B, .R15, .B, .M, [0, 1, 2, 4, 6]⟩,
  ⟨.o4, true, .none, false, .M, .M, .M, .B, .R56, .N, .R05, [0, 1, 2, 4, 6]⟩
]

def aug5Blk0 : List Entry := [
  ⟨.o5, true, .none, false, .M, .B, .R04, .M, .B, .M, .M, [0, 2, 3, 5, 6]⟩,
  ⟨.o5, true, .none, false, .M, .M, .B, .M, .B, .R02, .M, [0, 1, 3, 5, 6]⟩,
  ⟨.o5, true, .none, false, .M, .M, .B, .M, .B, .R46, .R04, [0, 1, 3, 5, 6]⟩,
  ⟨.o5, true, .none, false, .M, .M, .M, .B, .B, .R23, .M, [0, 1, 2, 5, 6]⟩,
  ⟨.o5, true, .none, false, .M, .M, .M, .B, .M, .R13, .B, [0, 1, 2, 4, 5]⟩,
  ⟨.o5, true, .none, false, .M, .M, .M, .M, .B, .R14, .B, [0, 1, 2, 3, 5]⟩,
  ⟨.o5, true, .none, false, .M, .M, .R03, .B, .B, .R23, .M, [0, 1, 2, 5, 6]⟩,
  ⟨.o5, true, .none, false, .M, .M, .R04, .B, .B, .M, .M, [0, 1, 2, 5, 6]⟩,
  ⟨.o5, true, .none, false, .M, .M, .R04, .M, .B, .M, .B, [0, 1, 2, 3, 5]⟩,
  ⟨.o5, true, .none, false, .M, .R03, .M, .B, .B, .R13, .M, [0, 1, 2, 5, 6]⟩,
  ⟨.o5, true, .none, false, .M, .R04, .M, .B, .B, .R14, .M, [0, 1, 2, 5, 6]⟩,
  ⟨.o5, true, .none, false, .M, .B, .M, .M, .S, .M, .R01, [0, 2, 3, 5, 6]⟩,
  ⟨.o5, true, .none, false, .M, .M, .B, .M, .S, .M, .R01, [0, 1, 3, 5, 6]⟩,
  ⟨.o5, true, .none, false, .M, .M, .B, .M, .S, .R02, .M, [0, 1, 3, 5, 6]⟩,
  ⟨.o5, true, .none, false, .M, .M, .B, .M, .S, .R02, .R02, [0, 1, 3, 5, 6]⟩,
  ⟨.o5, true, .none, false, .M, .M, .M, .B, .S, .M, .R01, [0, 1, 2, 5, 6]⟩,
  ⟨.o5, true, .none, false, .M, .M, .M, .M, .N, .R14, .B, [0, 1, 2, 3, 5]⟩,
  ⟨.o5, true, .none, false, .M, .M, .M, .M, .S, .R01, .B, [0, 1, 2, 3, 5]⟩,
  ⟨.o5, true, .none, false, .M, .M, .M, .M, .S, .R02, .B, [0, 1, 2, 3, 5]⟩,
  ⟨.o5, true, .none, false, .M, .M, .M, .N, .M, .R13, .B, [0, 1, 2, 4, 5]⟩,
  ⟨.o5, true, .none, false, .M, .M, .M, .R06, .B, .R36, .R03, [0, 1, 2, 3, 5]⟩,
  ⟨.o5, true, .none, false, .M, .M, .R03, .B, .S, .M, .M, [0, 1, 2, 5, 6]⟩,
  ⟨.o5, true, .none, false, .M, .M, .R03, .B, .S, .R23, .M, [0, 1, 2, 5, 6]⟩,
  ⟨.o5, true, .none, false, .M, .M, .R03, .N, .B, .M, .R02, [0, 1, 2, 5, 6]⟩,
  ⟨.o5, true, .none, false, .M, .M, .R05, .B, .M, .R02, .M, [0, 1, 2, 4, 5]⟩,
  ⟨.o5, true, .none, false, .M, .M, .R05, .M, .B, .R02, .M, [0, 1, 2, 3, 5]⟩,
  ⟨.o5, true, .none, false, .M, .M, .R06, .M, .B, .R26, .R02, [0, 1, 2, 3, 5]⟩,
  ⟨.o5, true, .none, false, .M, .N, .B, .M, .S, .M, .M, [0, 3, 4, 5, 6]⟩,
  ⟨.o5, true, .none, false, .M, .N, .M, .B, .S, .M, .M, [0, 2, 4, 5, 6]⟩,
  ⟨.o5, true, .none, false, .M, .N, .M, .M, .B, .R16, .R12, [0, 2, 3, 5, 6]⟩,
  ⟨.o5, true, .none, false, .M, .N, .M, .M, .S, .M, .B, [0, 2, 3, 4, 5]⟩,
  ⟨.o5, true, .none, false, .M, .R02, .B, .M, .S, .R02, .M, [0, 1, 3, 5, 6]⟩,
  ⟨.o5, true, .none, false, .M, .R02, .R01, .M, .B, .R12, .M, [0, 1, 2, 3, 5]⟩,
  ⟨.o5, true, .none, false, .M, .R03, .M, .B, .S, .R13, .M, [0, 1, 2, 5, 6]⟩,
  ⟨.o5, true, .none, false, .M, .R03, .M, .N, .B, .R13, .M, [0, 1, 2, 5, 6]⟩,
  ⟨.o5, true, .none, false, .M, .R05, .M, .B, .R15, .R01, .M, [0, 1, 2, 4, 5]⟩,
  ⟨.o5, true, .none, false, .M, .R05, .M, .M, .B, .R01, .M, [0, 1, 2, 3, 5]⟩,
  ⟨.o5, true, .none, false, .M, .R05, .M, .M, .S, .M, .B, [0, 1, 2, 3, 5]⟩,
  ⟨.o5, true, .none, false, .M, .R05, .M, .M, .S, .R01, .B, [0, 1, 2, 3, 5]⟩,
  ⟨.o5, true, .none, false, .M, .M, .M, .R06, .S, .R36, .R03, [0, 1, 2, 3, 5]⟩,
  ⟨.o5, true, .none, false, .M, .M, .R03, .N, .S, .M, .R02, [0, 1, 2, 5, 6]⟩,
  ⟨.o5, true, .none, false, .M, .M, .R05, .M, .S, .R02, .M, [0, 1, 2, 3, 5]⟩,
  ⟨.o5, true, .none, false, .M, .M, .R05, .M, .S, .R02, .R02, [0, 1, 2, 3, 5]⟩,
  ⟨.o5, true, .none, false, .M, .M, .R05, .M, .S, .R02, .R05, [0, 1, 2, 3, 5]⟩,
  ⟨.o5, true, .none, false, .M, .M, .R06, .M, .S, .R26, .R02, [0, 1, 2, 3, 5]⟩
]

def aug5Blk1 : List Entry := [
  ⟨.o5, true, .none, false, .M, .N, .M, .M, .S, .R16, .R12, [0, 2, 3, 5, 6]⟩,
  ⟨.o5, true, .none, false, .M, .R02, .R01, .M, .S, .R12, .M, [0, 1, 2, 3, 5]⟩,
  ⟨.o5, true, .none, false, .M, .R02, .R05, .M, .S, .R02, .M, [0, 1, 2, 3, 5]⟩,
  ⟨.o5, true, .none, false, .M, .R03, .R03, .N, .S, .M, .R02, [0, 1, 2, 5, 6]⟩,
  ⟨.o5, true, .none, false, .M, .R05, .M, .M, .S, .R01, .M, [0, 1, 2, 3, 5]⟩,
  ⟨.o5, true, .none, false, .M, .R05, .M, .M, .S, .R01, .R05, [0, 1, 2, 3, 5]⟩,
  ⟨.o5, true, .none, false, .M, .R05, .R15, .M, .S, .R01, .M, [0, 1, 2, 3, 5]⟩
]

def aug6Blk0 : List Entry := [
  ⟨.o6, true, .none, false, .M, .M, .B, .M, .B, .R46, .R04, [0, 1, 3, 5, 6]⟩,
  ⟨.o6, true, .none, false, .M, .M, .M, .B, .B, .R23, .M, [0, 1, 2, 5, 6]⟩,
  ⟨.o6, true, .none, false, .M, .M, .M, .B, .R56, .B, .R05, [0, 1, 2, 4, 6]⟩,
  ⟨.o6, true, .none, false, .M, .B, .M, .M, .S, .R01, .M, [0, 2, 3, 5, 6]⟩,
  ⟨.o6, true, .none, false, .M, .M, .M, .B, .R56, .N, .R05, [0, 1, 2, 4, 6]⟩,
  ⟨.o6, true, .none, false, .M, .M, .M, .R06, .B, .R36, .R03, [0, 1, 2, 3, 5]⟩,
  ⟨.o6, true, .none, false, .M, .M, .R03, .B, .S, .M, .R03, [0, 1, 2, 5, 6]⟩,
  ⟨.o6, true, .none, false, .M, .M, .R05, .M, .S, .B, .R05, [0, 1, 2, 3, 6]⟩,
  ⟨.o6, true, .none, false, .M, .M, .R06, .M, .B, .R26, .R02, [0, 1, 2, 3, 5]⟩,
  ⟨.o6, true, .none, false, .M, .N, .B, .M, .S, .M, .M, [0, 3, 4, 5, 6]⟩,
  ⟨.o6, true, .none, false, .M, .N, .M, .B, .S, .M, .M, [0, 2, 4, 5, 6]⟩,
  ⟨.o6, true, .none, false, .M, .N, .M, .M, .B, .R16, .R12, [0, 2, 3, 5, 6]⟩,
  ⟨.o6, true, .none, false, .M, .N, .M, .M, .S, .B, .M, [0, 2, 3, 4, 6]⟩,
  ⟨.o6, true, .none, false, .M, .R03, .M, .B, .S, .M, .R03, [0, 1, 2, 5, 6]⟩,
  ⟨.o6, true, .none, false, .M, .R05, .M, .M, .S, .B, .M, [0, 1, 2, 3, 6]⟩,
  ⟨.o6, true, .none, false, .M, .R05, .M, .M, .S, .B, .R05, [0, 1, 2, 3, 6]⟩,
  ⟨.o6, true, .none, false, .M, .M, .M, .M, .S, .R01, .R12, [0, 1, 2, 3, 5]⟩,
  ⟨.o6, true, .none, false, .M, .M, .M, .R06, .S, .R36, .R03, [0, 1, 2, 3, 5]⟩,
  ⟨.o6, true, .none, false, .M, .M, .R03, .N, .S, .M, .R02, [0, 1, 2, 5, 6]⟩,
  ⟨.o6, true, .none, false, .M, .M, .R05, .M, .S, .R02, .R02, [0, 1, 2, 3, 5]⟩,
  ⟨.o6, true, .none, false, .M, .M, .R05, .M, .S, .R02, .R05, [0, 1, 2, 3, 5]⟩,
  ⟨.o6, true, .none, false, .M, .M, .R06, .M, .S, .R26, .R02, [0, 1, 2, 3, 5]⟩,
  ⟨.o6, true, .none, false, .M, .N, .M, .M, .S, .R16, .R12, [0, 2, 3, 5, 6]⟩,
  ⟨.o6, true, .none, false, .M, .N, .R01, .M, .S, .M, .R12, [0, 2, 3, 5, 6]⟩,
  ⟨.o6, true, .none, false, .M, .R02, .R01, .M, .S, .M, .R02, [0, 1, 2, 3, 5]⟩,
  ⟨.o6, true, .none, false, .M, .R02, .R06, .M, .S, .M, .R02, [0, 1, 2, 3, 5]⟩,
  ⟨.o6, true, .none, false, .M, .R03, .M, .R06, .S, .M, .R03, [0, 1, 2, 3, 5]⟩,
  ⟨.o6, true, .none, false, .M, .R05, .M, .M, .S, .N, .R05, [0, 1, 2, 3, 6]⟩,
  ⟨.o6, true, .none, false, .M, .R05, .M, .M, .S, .R01, .R05, [0, 1, 2, 3, 5]⟩
]

def o0Entries : List Entry := o0Blk0
def regEntries : List Entry := regBlk0 ++ regBlk1 ++ regBlk2 ++ regBlk3
def augEntries0 : List Entry := o0Entries
def augEntries1 : List Entry := aug1Blk0
def augEntries2 : List Entry := aug2Blk0 ++ aug2Blk1
def augEntries3 : List Entry := aug3Blk0
def augEntries4 : List Entry := aug4Blk0
def augEntries5 : List Entry := aug5Blk0 ++ aug5Blk1
def augEntries6 : List Entry := aug6Blk0
def restEntries : List Entry := regBlk0 ++ regBlk1 ++ regBlk2 ++ regBlk3 ++ aug1Blk0 ++ aug2Blk0 ++ aug2Blk1 ++ aug3Blk0 ++ aug4Blk0 ++ aug5Blk0 ++ aug5Blk1 ++ aug6Blk0
def allEntries : List Entry := o0Entries ++ restEntries
def restNoM : List Entry := restEntries.filter fun e => !e.hasM

def augFor (nid : ℕ) : List Entry :=
  match nid with
  | 0 => augEntries0 | 1 => augEntries1 | 2 => augEntries2 | 3 => augEntries3
  | 4 => augEntries4 | 5 => augEntries5 | 6 => augEntries6 | _ => []

/-! ## Zero-arithmetic per-entry structural & fault checks (pure kernel `decide`) -/

def isLabel7 (q : List ℕ) : Bool :=
  (Sym.ofRow q).isSome

def entryHasMValid (e : Entry) : Bool :=
  !e.hasM ||
    isM e.s0 ||
    atLeast3 (isM e.s0) (isM e.s1) (isM e.s2) (isM e.s3) (isM e.s4) (isM e.s5) (isM e.s6) ||
    hitOwn e.own (isM e.s0) (isM e.s1) (isM e.s2) (isM e.s3) (isM e.s4) (isM e.s5) (isM e.s6)

def entrySlotsValid (e : Entry) : Bool :=
  isBM e.s0 &&
  !isS e.s1 && !isS e.s2 && !isS e.s3 && !isS e.s5 && !isS e.s6 &&
  (match e.aux with
   | .none => true
   | .a1 => isRowSym e.s1
   | .a2 => isRowSym e.s2) &&
  (if e.isSwitch then
     match e.own with
     | .o1 => isT e.s1 && !isT e.s0 && !isT e.s2 && !isT e.s3 && !isT e.s4 && !isT e.s5 && !isT e.s6
     | .o2 => isT e.s2 && !isT e.s0 && !isT e.s1 && !isT e.s3 && !isT e.s4 && !isT e.s5 && !isT e.s6
     | .o3 => isT e.s3 && !isT e.s0 && !isT e.s1 && !isT e.s2 && !isT e.s4 && !isT e.s5 && !isT e.s6
     | .o4 => isT e.s4 && !isT e.s0 && !isT e.s1 && !isT e.s2 && !isT e.s3 && !isT e.s5 && !isT e.s6
     | .o5 => isT e.s5 && !isT e.s0 && !isT e.s1 && !isT e.s2 && !isT e.s3 && !isT e.s4 && !isT e.s6
     | .o6 => isT e.s6 && !isT e.s0 && !isT e.s1 && !isT e.s2 && !isT e.s3 && !isT e.s4 && !isT e.s5
     | _ => false
   else
     !isT e.s0 && !isT e.s1 && !isT e.s2 && !isT e.s3 && !isT e.s4 && !isT e.s5 && !isT e.s6) &&
  isLabel7 e.label &&
  entryHasMValid e

/-- Zero-arithmetic check of origin and backer/neutral-split for one 5-node honest mask `h0..h6`. -/
def faultCheck (e : Entry) (h0 h1 h2 h3 h4 h5 h6 : Bool) : Bool :=
  if hitOwn e.own (!h0) (!h1) (!h2) (!h3) (!h4) (!h5) (!h6) then true
  else
    let advX := h0 &&
      (isM e.s0 || (h1 && isM e.s1) || (h2 && isM e.s2) || (h3 && isM e.s3) ||
       (h4 && isM e.s4) || (h5 && isM e.s5) || (h6 && isM e.s6))
    let hasOrig :=
      (h0 && isPosSym e.s0) ||
      (h1 && (isPosSym e.s1 || match e.aux with | .a1 => true | _ => false)) ||
      (h2 && (isPosSym e.s2 || match e.aux with | .a2 => true | _ => false)) ||
      (h3 && isPosSym e.s3) ||
      (h4 && (isPosSym e.s4 || (isS e.s4 && advX))) ||
      (h5 && isPosSym e.s5) ||
      (h6 && isPosSym e.s6)
    let bk0 := h0 && isBackSym e.s0
    let bk1 := h1 && (isBackSym e.s1 || isT e.s1)
    let bk2 := h2 && (isBackSym e.s2 || isT e.s2)
    let bk3 := h3 && (isBackSym e.s3 || isT e.s3)
    let bk4 := h4 && (isBackSym e.s4 || (isS e.s4 && advX) || isT e.s4)
    let bk5 := h5 && (isBackSym e.s5 || isT e.s5)
    let bk6 := h6 && (isBackSym e.s6 || isT e.s6)
    let hasBack :=
      atLeast3 bk0 bk1 bk2 bk3 bk4 bk5 bk6 ||
      (atLeast2O (h1 && isBackSym e.s1) (h2 && isBackSym e.s2) (h3 && isBackSym e.s3)
                 (h5 && isBackSym e.s5) (h6 && isBackSym e.s6) &&
       ((h1 && isN e.s1) || (h2 && isN e.s2) || (h3 && isN e.s3) ||
        (h5 && isN e.s5) || (h6 && isN e.s6)))
    hasOrig && hasBack

def entryFaultsOk (e : Entry) : Bool :=
  faultCheck e false false true true true true true &&
  faultCheck e false true false true true true true &&
  faultCheck e false true true false true true true &&
  faultCheck e false true true true false true true &&
  faultCheck e false true true true true false true &&
  faultCheck e false true true true true true false &&
  faultCheck e true false false true true true true &&
  faultCheck e true false true false true true true &&
  faultCheck e true false true true false true true &&
  faultCheck e true false true true true false true &&
  faultCheck e true false true true true true false &&
  faultCheck e true true false false true true true &&
  faultCheck e true true false true false true true &&
  faultCheck e true true false true true false true &&
  faultCheck e true true false true true true false &&
  faultCheck e true true true false false true true &&
  faultCheck e true true true false true false true &&
  faultCheck e true true true false true true false &&
  faultCheck e true true true true false false true &&
  faultCheck e true true true true false true false &&
  faultCheck e true true true true true false false

def entryOk (e : Entry) : Bool :=
  entrySlotsValid e && entryFaultsOk e
private theorem o0Blk0_hasM : o0Blk0.all (fun e => e.own == .o0 && e.hasM) = true := by decide
private theorem o0Blk0_ok : o0Blk0.all entryOk = true := by decide
private theorem regBlk0_ok : regBlk0.all entryOk = true := by decide
private theorem regBlk1_ok : regBlk1.all entryOk = true := by decide
private theorem regBlk2_ok : regBlk2.all entryOk = true := by decide
private theorem regBlk3_ok : regBlk3.all entryOk = true := by decide
private theorem aug1Blk0_ok : aug1Blk0.all entryOk = true := by decide
private theorem aug2Blk0_ok : aug2Blk0.all entryOk = true := by decide
private theorem aug2Blk1_ok : aug2Blk1.all entryOk = true := by decide
private theorem aug3Blk0_ok : aug3Blk0.all entryOk = true := by decide
private theorem aug4Blk0_ok : aug4Blk0.all entryOk = true := by decide
private theorem aug5Blk0_ok : aug5Blk0.all entryOk = true := by decide
private theorem aug5Blk1_ok : aug5Blk1.all entryOk = true := by decide
private theorem aug6Blk0_ok : aug6Blk0.all entryOk = true := by decide

theorem o0_hasM_ok : ∀ e ∈ o0Entries, e.own = .o0 ∧ e.hasM = true := by
  intro e he
  have h : (e.own == .o0 && e.hasM) = true := by
    exact List.all_eq_true.1 o0Blk0_hasM e he
  simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h

theorem entryOk_of_mem {e : Entry} (h : e ∈ allEntries) : entryOk e = true := by
  have hall : allEntries.all entryOk = true := by
    simp [allEntries, o0Entries, restEntries, List.all_append,
      o0Blk0_ok, regBlk0_ok, regBlk1_ok, regBlk2_ok, regBlk3_ok, aug1Blk0_ok, aug2Blk0_ok, aug2Blk1_ok, aug3Blk0_ok, aug4Blk0_ok, aug5Blk0_ok, aug5Blk1_ok, aug6Blk0_ok]
  exact List.all_eq_true.1 hall e h

theorem mem_allEntries_of_reg {e : Entry} (h : e ∈ regEntries) : e ∈ allEntries := by
  simp only [allEntries, restEntries, regEntries, List.mem_append] at h ⊢
  tauto

theorem mem_allEntries_of_augFor {nid : ℕ} {e : Entry} (h : e ∈ augFor nid) : e ∈ allEntries := by
  match nid with
  | 0 => exact List.mem_append_left _ h
  | 1 =>
    simp only [augFor, augEntries1, allEntries, restEntries, List.mem_append] at h ⊢; tauto
  | 2 =>
    simp only [augFor, augEntries2, allEntries, restEntries, List.mem_append] at h ⊢; tauto
  | 3 =>
    simp only [augFor, augEntries3, allEntries, restEntries, List.mem_append] at h ⊢; tauto
  | 4 =>
    simp only [augFor, augEntries4, allEntries, restEntries, List.mem_append] at h ⊢; tauto
  | 5 =>
    simp only [augFor, augEntries5, allEntries, restEntries, List.mem_append] at h ⊢; tauto
  | 6 =>
    simp only [augFor, augEntries6, allEntries, restEntries, List.mem_append] at h ⊢; tauto
  | _ + 7 => cases h

end Das.Strict
