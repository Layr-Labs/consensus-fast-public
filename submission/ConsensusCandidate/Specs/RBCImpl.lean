import Consensus.Model.ConfigByzantine
import Consensus.Support.MVA
import ConsensusCandidate.Specs.RBC

/-!
# Implementing reliable broadcast with Bracha's algorithm

This file contains:
1. Bracha's reliable broadcast algorithm (port of `specs/das/ReliableBroadcast.v`), as per-node
   state and handlers (`BrachaNode`).
2. `MvaImplWithRBC`: an MVA implementation that may use the reliable broadcast functionality
   (`ConsensusCandidate.Specs.RBC`) in addition to the secret sharing and hash functionalities.
3. `MvaWithRBCRefinement`: a refinement from such an implementation to MVA.
4. `MvaImplWithRBC.withBracha`: the MVA implementation obtained by implementing the reliable
   broadcast functionality with Bracha's algorithm. The first byte of each payload tells whether the
   message belongs to Bracha's algorithm (`0x00`, followed by a serialized `BrachaMsg`) or to the
   protocol itself (any other byte, which is stripped).
5. `MvaWithRBCRefinement.toMvaRefinement`: a refinement of `J` to MVA yields a refinement of
   `J.withBracha` to MVA, in byzantine configurations.

As in the Rocq development, every node may act as a sender, and we run all instances together.
Instances are identified by `RbcId` (the sender and a tag), and values are byte strings. In
instance `i`:
* The sender `i.1` sends `Init(i, v)`.
* Upon receiving `Init(i, v)` from `i.1`, an honest node sends `Echo(i, v)`, unless it has already
  echoed in instance `i`.
* Upon receiving `Echo(i, v)` from a quorum, or `Ready(i, v)` from a weak quorum, an honest node
  sends `Ready(i, v)`, unless it has already sent `Ready` in instance `i`.
* Upon receiving `Ready(i, v)` from a quorum, an honest node outputs `v`.

Two quorums of `Echo(i, _)` intersect at an honest node, which echoes at most one value per
instance. Hence all honest `Ready(i, _)` messages carry the same value. Messages are authenticated
by the network: the originator of a message is its sender.

Differences from the Rocq development:
* An honest node only takes part in instances it has activated.
* An honest node sends at most one `Ready` per instance.
* Instead of a separate transition system, the algorithm runs inside the nodes of `withBracha`: all
  of its actions (calling the functionality, echoing, readying, outputting) are taken when the node
  sends messages (`MvaImpl.send`), and received messages are only recorded.
-/

open Semantics

/-! ### Serialization -/

namespace Serialize

/-- Variable-length encoding of natural numbers (LEB128). -/
def encodeNat (n : ℕ) : ByteString :=
  if n < 128 then [n.toUInt8] else (n % 128 + 128).toUInt8 :: encodeNat (n / 128)
termination_by n
decreasing_by omega

def decodeNat : ByteString → Option (ℕ × ByteString)
  | [] => none
  | b :: r =>
    if b.toNat < 128 then some (b.toNat, r)
    else (decodeNat r).map fun p => (b.toNat - 128 + 128 * p.1, p.2)

theorem decodeNat_encodeNat (n : ℕ) (r : ByteString) :
    decodeNat (encodeNat n ++ r) = some (n, r) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [encodeNat]
    split_ifs with h
    · simp [decodeNat, Nat.mod_eq_of_lt (h.trans (by norm_num : 128 < 256)), h]
    · have h1 : (n % 128 + 128) % 256 = n % 128 + 128 := Nat.mod_eq_of_lt (by omega)
      simp only [List.cons_append, decodeNat, UInt8.toNat_ofNat', Nat.toUInt8, h1,
        ih (n / 128) (by omega)]
      split_ifs with h2
      · omega
      · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
        omega

theorem encodeNat_ne_nil (n : ℕ) : encodeNat n ≠ [] := by
  rw [encodeNat]
  split_ifs <;> simp

theorem encodeNat_add_two_head (n : ℕ) :
    ∃ b rest, encodeNat (n + 2) = b :: rest ∧ b ≠ 1 := by
  rw [encodeNat]
  split_ifs with h
  · refine ⟨(n + 2).toUInt8, [], rfl, ?_⟩
    intro heq; have := congrArg UInt8.toNat heq; simp [Nat.toUInt8] at this; omega
  · refine ⟨((n + 2) % 128 + 128).toUInt8, encodeNat ((n + 2) / 128), rfl, ?_⟩
    intro heq; have := congrArg UInt8.toNat heq; simp [Nat.toUInt8] at this; omega

/-- Length-prefixed encoding of byte strings. -/
def encodeBytes (s : ByteString) : ByteString := encodeNat s.length ++ s

def decodeBytes (r : ByteString) : Option (ByteString × ByteString) :=
  (decodeNat r).bind fun p =>
    if p.1 ≤ p.2.length then some (p.2.take p.1, p.2.drop p.1) else none

theorem decodeBytes_encodeBytes (s r : ByteString) :
    decodeBytes (encodeBytes s ++ r) = some (s, r) := by
  simp [decodeBytes, encodeBytes, List.append_assoc, decodeNat_encodeNat]

end Serialize

open Serialize

/-! ### Bracha's algorithm -/

inductive BrachaMsg
  | init (i : RbcId) (v : ByteString)
  | echo (i : RbcId) (v : ByteString)
  | ready (i : RbcId) (v : ByteString)
  deriving DecidableEq

namespace BrachaMsg

def kind : BrachaMsg → ℕ
  | init .. => 0
  | echo .. => 1
  | ready .. => 2

def inst : BrachaMsg → RbcId
  | init i _ | echo i _ | ready i _ => i

def val : BrachaMsg → ByteString
  | init _ v | echo _ v | ready _ v => v

def mk : ℕ → RbcId → ByteString → Option BrachaMsg
  | 0, i, v => some (init i v)
  | 1, i, v => some (echo i v)
  | 2, i, v => some (ready i v)
  | _, _, _ => none

theorem mk_kind (m : BrachaMsg) : mk m.kind m.inst m.val = some m := by
  cases m <;> rfl

/-- Pack sender, phase, and common round-0 instance tags (`[1]`, `[1, 0]`) into a single header
natural `≥ 2` so the leading byte is never `1` (`protoFrame`), leaving `m.val` undelimited at the
end of the datagram. -/
def encode (m : BrachaMsg) : ByteString :=
  if m.inst.2 = [1] then
    encodeNat (12 * m.inst.1 + 3 * m.kind + 1 + 2) ++ m.val
  else if m.inst.2 = [1, 0] then
    encodeNat (12 * m.inst.1 + 3 * m.kind + 2 + 2) ++ m.val
  else
    encodeNat (12 * m.inst.1 + 3 * m.kind + 2) ++ encodeBytes m.inst.2 ++ m.val

def decode (r : ByteString) : Option BrachaMsg :=
  (decodeNat r).bind fun header =>
    if header.1 < 2 then none
    else
      let x := header.1 - 2
      let tc := x % 3
      let q := x / 3
      let k := q % 4
      let s := q / 4
      if tc = 1 then mk k (s, [1]) header.2
      else if tc = 2 then mk k (s, [1, 0]) header.2
      else (decodeBytes header.2).bind fun body => mk k (s, body.1) body.2

theorem encode_head_ne_one (m : BrachaMsg) :
    ∃ b rest, m.encode = b :: rest ∧ b ≠ 1 := by
  unfold encode
  split_ifs
  · obtain ⟨b, rest, he, hb⟩ := encodeNat_add_two_head (12 * m.inst.1 + 3 * m.kind + 1)
    exact ⟨b, rest ++ m.val, by rw [he, List.cons_append], hb⟩
  · obtain ⟨b, rest, he, hb⟩ := encodeNat_add_two_head (12 * m.inst.1 + 3 * m.kind + 2)
    exact ⟨b, rest ++ m.val, by rw [he, List.cons_append], hb⟩
  · obtain ⟨b, rest, he, hb⟩ := encodeNat_add_two_head (12 * m.inst.1 + 3 * m.kind)
    exact ⟨b, rest ++ encodeBytes m.inst.2 ++ m.val,
      by rw [he, List.cons_append, List.cons_append], hb⟩

theorem decode_encode (m : BrachaMsg) : decode m.encode = some m := by
  have hk : m.kind < 4 := by cases m <;> simp [kind]
  unfold encode
  split_ifs with h1 h2
  · have hge : ¬ (12 * m.inst.1 + 3 * m.kind + 1 + 2 < 2) := by omega
    have htc : (12 * m.inst.1 + 3 * m.kind + 1 + 2 - 2) % 3 = 1 := by omega
    have hk' : ((12 * m.inst.1 + 3 * m.kind + 1 + 2 - 2) / 3) % 4 = m.kind := by omega
    have hs' : ((12 * m.inst.1 + 3 * m.kind + 1 + 2 - 2) / 3) / 4 = m.inst.1 := by omega
    have hinst : (m.inst.1, ([1] : ByteString)) = m.inst := Prod.ext rfl h1.symm
    simp only [decode, decodeNat_encodeNat, Option.bind_some, hge, ↓reduceIte, htc, hk', hs',
      hinst, mk_kind]
  · have hge : ¬ (12 * m.inst.1 + 3 * m.kind + 2 + 2 < 2) := by omega
    have htc2 : (12 * m.inst.1 + 3 * m.kind + 2 + 2 - 2) % 3 = 2 := by omega
    have hk' : ((12 * m.inst.1 + 3 * m.kind + 2 + 2 - 2) / 3) % 4 = m.kind := by omega
    have hs' : ((12 * m.inst.1 + 3 * m.kind + 2 + 2 - 2) / 3) / 4 = m.inst.1 := by omega
    have hinst : (m.inst.1, ([1, 0] : ByteString)) = m.inst := Prod.ext rfl h2.symm
    have h21 : ¬ ((2 : ℕ) = 1) := by decide
    simp only [decode, decodeNat_encodeNat, Option.bind_some, hge, ↓reduceIte, htc2, h21, hk', hs',
      hinst, mk_kind]
  · have hge : ¬ (12 * m.inst.1 + 3 * m.kind + 2 < 2) := by omega
    have htc1 : (12 * m.inst.1 + 3 * m.kind + 2 - 2) % 3 ≠ 1 := by omega
    have htc2 : (12 * m.inst.1 + 3 * m.kind + 2 - 2) % 3 ≠ 2 := by omega
    have hk' : ((12 * m.inst.1 + 3 * m.kind + 2 - 2) / 3) % 4 = m.kind := by omega
    have hs' : ((12 * m.inst.1 + 3 * m.kind + 2 - 2) / 3) / 4 = m.inst.1 := by omega
    simp only [decode, List.append_assoc, decodeNat_encodeNat, Option.bind_some, hge, ↓reduceIte,
      htc1, htc2, hk', hs', decodeBytes_encodeBytes, Prod.mk.eta, mk_kind]

end BrachaMsg

/-! Payloads of `withBracha`: `0x01` followed by a payload of the protocol, or any other leading
byte for a serialized `BrachaMsg`. -/

/-- The payload carrying a message of Bracha's algorithm. -/
def rbcFrame (m : BrachaMsg) : ByteString := m.encode

/-- The payload carrying the protocol payload `q`. -/
def protoFrame (q : ByteString) : ByteString := 1 :: q

def rbcPayload : ByteString → Option BrachaMsg
  | [] => none
  | b :: r => if b = 1 then none else BrachaMsg.decode (b :: r)

def protoPayload : ByteString → Option ByteString
  | [] => none
  | b :: q => if b = 1 then some q else none

@[simp] theorem rbcPayload_rbcFrame (m : BrachaMsg) : rbcPayload (rbcFrame m) = some m := by
  obtain ⟨b, rest, he, hb⟩ := BrachaMsg.encode_head_ne_one m
  rw [rbcFrame, he]
  simp only [rbcPayload, hb, ↓reduceIte, ← he, BrachaMsg.decode_encode]

@[simp] theorem protoPayload_rbcFrame (m : BrachaMsg) : protoPayload (rbcFrame m) = none := by
  obtain ⟨b, rest, he, hb⟩ := BrachaMsg.encode_head_ne_one m
  rw [rbcFrame, he]
  simp [protoPayload, hb]

@[simp] theorem rbcPayload_protoFrame (q : ByteString) : rbcPayload (protoFrame q) = none := by
  simp [rbcPayload, protoFrame]

@[simp] theorem protoPayload_protoFrame (q : ByteString) :
    protoPayload (protoFrame q) = some q := by
  simp [protoPayload, protoFrame]

theorem protoPayload_eq_none_of_rbcPayload {p : ByteString} {m : BrachaMsg}
    (h : rbcPayload p = some m) : protoPayload p = none := by
  match p with
  | [] => simp [rbcPayload] at h
  | b :: r =>
    simp only [rbcPayload] at h
    split_ifs at h with hb
    simp [protoPayload, hb]

/-- The state of a node in Bracha's algorithm (for all instances). -/
structure BrachaNode where
  /-- The instances this node has activated. -/
  activated : List RbcId
  /-- The values this node has broadcast (in its own instances). -/
  inputs : Finmap fun _ : RbcId => ByteString
  /-- The messages received so far, with their originators. -/
  received : List (ℕ × BrachaMsg)
  /-- The messages sent so far. -/
  sentMsgs : List BrachaMsg
  /-- The instances in which this node has sent `Echo`. -/
  echoed : List RbcId
  /-- The instances in which this node has sent `Ready`. -/
  readied : List RbcId
  /-- The instances in which this node has output a value. -/
  outputs : List RbcId
  /-- The entries of `received` on which `echoStep` may still act (see `PendOk`). -/
  pendE : List (ℕ × BrachaMsg)
  /-- The entries of `received` on which `readyStep` may still act (see `PendOk`). -/
  pendR : List (ℕ × BrachaMsg)
  /-- The entries of `received` on which `outputStep` may still act (see `PendOk`). -/
  pendO : List (ℕ × BrachaMsg)

namespace BrachaNode

def init : BrachaNode := ⟨[], ∅, [], [], [], [], [], [], [], []⟩

def receive (src : ℕ) (m : BrachaMsg) (b : BrachaNode) : BrachaNode :=
  { b with
    received := (src, m) :: b.received
    pendE := (src, m) :: b.pendE
    pendR := (src, m) :: b.pendR
    pendO := (src, m) :: b.pendO }

/-! First-order tests for the decisions of `CanReady`, `DeliveryEvidence` and `CanOutput` below:
loops that compare natural numbers and bytes directly, each with its characterisation. -/

/-- Equality of byte strings. -/
def bytesEq : ByteString → ByteString → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: as, c :: cs => decide (a = c) && bytesEq as cs

theorem bytesEq_eq (a c : ByteString) : bytesEq a c = decide (a = c) := by
  induction a generalizing c with
  | nil => cases c <;> simp [bytesEq]
  | cons x as ih => cases c <;> simp [bytesEq, ih]

/-- Equality of instance identifiers. -/
def idEq (i j : RbcId) : Bool := decide (i.1 = j.1) && bytesEq i.2 j.2

theorem idEq_eq (i j : RbcId) : idEq i j = decide (i = j) := by
  obtain ⟨a, x⟩ := i
  obtain ⟨c, y⟩ := j
  simp [idEq, bytesEq_eq]

/-- Equality of messages. -/
def msgEq : BrachaMsg → BrachaMsg → Bool
  | .init i v, .init j w => idEq i j && bytesEq v w
  | .echo i v, .echo j w => idEq i j && bytesEq v w
  | .ready i v, .ready j w => idEq i j && bytesEq v w
  | .init .., .echo .. => false
  | .init .., .ready .. => false
  | .echo .., .init .. => false
  | .echo .., .ready .. => false
  | .ready .., .init .. => false
  | .ready .., .echo .. => false

theorem msgEq_eq (m m' : BrachaMsg) : msgEq m m' = decide (m = m') := by
  cases m <;> cases m' <;> simp [msgEq, idEq_eq, bytesEq_eq]

/-- Membership of a natural number. -/
def memNat (n : ℕ) : List ℕ → Bool
  | [] => false
  | k :: l => decide (k = n) || memNat n l

theorem memNat_eq (n : ℕ) (l : List ℕ) : memNat n l = decide (n ∈ l) := by
  induction l with
  | nil => simp [memNat]
  | cons k l ih => simp [memNat, ih, eq_comm]

/-- Membership of an instance identifier. -/
def memId (i : RbcId) : List RbcId → Bool
  | [] => false
  | j :: l => idEq j i || memId i l

theorem memId_eq (i : RbcId) (l : List RbcId) : memId i l = decide (i ∈ l) := by
  induction l with
  | nil => simp [memId]
  | cons j l ih => simp [memId, ih, idEq_eq, eq_comm]

/-- Membership of a message. -/
def memMsg (m : BrachaMsg) : List BrachaMsg → Bool
  | [] => false
  | m' :: l => msgEq m' m || memMsg m l

theorem memMsg_eq (m : BrachaMsg) (l : List BrachaMsg) : memMsg m l = decide (m ∈ l) := by
  induction l with
  | nil => simp [memMsg]
  | cons m' l ih => simp [memMsg, ih, msgEq_eq, eq_comm]

/-- The powers of two below `2 ^ 64`, computed once. -/
def pow2Tab : Array ℕ := Array.ofFn fun i : Fin 64 => 2 ^ i.val

/-- `2 ^ k`, read from the table `pow2Tab` for `k < 64`, with the exact arbitrary-index
fallback established by `pow2_eq`. -/
@[inline] def pow2 (k : ℕ) : ℕ := if h : k < pow2Tab.size then pow2Tab[k] else 2 ^ k

@[simp] theorem pow2_eq (k : ℕ) : pow2 k = 2 ^ k := by
  unfold pow2
  split
  · next h => exact Array.getElem_ofFn (f := fun i : Fin 64 => 2 ^ i.val) h
  · rfl

/-- The originators of the entries `m` of the log `l`, in one pass and as bits: bit `k` of the
result is set for every entry `(k, m)` of `l`, and for every bit set in `acc`. -/
def senderBits (m : BrachaMsg) : ℕ → List (ℕ × BrachaMsg) → ℕ
  | acc, [] => acc
  | acc, e :: l => senderBits m (if msgEq e.2 m then acc ||| pow2 e.1 else acc) l

theorem testBit_senderBits (m : BrachaMsg) (n acc : ℕ) (l : List (ℕ × BrachaMsg)) :
    (senderBits m acc l).testBit n = (acc.testBit n || decide ((n, m) ∈ l)) := by
  induction l generalizing acc with
  | nil => simp [senderBits]
  | cons e l ih =>
    obtain ⟨k, m'⟩ := e
    rw [senderBits, ih, msgEq_eq]
    by_cases h : m' = m
    · subst h
      by_cases hk : k = n
      · subst hk
        simp [Nat.testBit_or]
      · simp [Nat.testBit_or, hk, Ne.symm hk]
    · simp [h, Ne.symm h]

/-- The elements of `ps` whose bit is set in `bits`, in the order of `ps`. -/
def among (bits : ℕ) : List ℕ → List ℕ
  | [] => []
  | n :: ps => if bits.testBit n then n :: among bits ps else among bits ps

theorem among_eq (bits : ℕ) (ps : List ℕ) : among bits ps = ps.filter bits.testBit := by
  induction ps with
  | nil => rfl
  | cons n ps ih => simp only [among, List.filter_cons, ih]

/-- All elements of `q` lie in `E`. -/
def allMem (E : List ℕ) : List ℕ → Bool
  | [] => true
  | x :: q => memNat x E && allMem E q

theorem allMem_eq (E q : List ℕ) : allMem E q = decide (q ⊆ E) := by
  induction q with
  | nil => simp [allMem]
  | cons x q ih => simp [allMem, ih, memNat_eq, List.cons_subset]

/-- Some list of `qs` is included in `E`. -/
def anySub (E : List ℕ) : List (List ℕ) → Bool
  | [] => false
  | q :: qs => allMem E q || anySub E qs

theorem anySub_eq (E : List ℕ) (qs : List (List ℕ)) :
    anySub E qs = decide (∃ q ∈ qs, q ⊆ E) := by
  induction qs with
  | nil => simp [anySub]
  | cons q qs ih => simp [anySub, ih, allMem_eq]

/-- The bits of the list `l`: bit `x` is set for every `x ∈ l` (`testBit_natBits`). -/
def natBits : List ℕ → ℕ
  | [] => 0
  | x :: l => natBits l ||| pow2 x

theorem testBit_natBits (l : List ℕ) (n : ℕ) : (natBits l).testBit n = decide (n ∈ l) := by
  induction l with
  | nil => simp [natBits]
  | cons x l ih =>
    rw [natBits, Nat.testBit_or, ih, pow2_eq]
    by_cases hx : x = n
    · subst hx
      simp
    · simp [hx, Ne.symm hx]

/-- Bit `x` of `bits &&& natBits ps` is set exactly for the elements `x` of `among bits ps`. -/
theorem testBit_and_natBits (bits : ℕ) (ps : List ℕ) (x : ℕ) :
    (bits &&& natBits ps).testBit x = decide (x ∈ among bits ps) := by
  rw [Nat.testBit_and, testBit_natBits, among_eq]
  by_cases h : x ∈ ps <;> simp [h, List.mem_filter]

/-- Every element of `q` is among the bits `bits`. -/
def allBits (bits : ℕ) : List ℕ → Bool
  | [] => true
  | x :: q => bits.testBit x && allBits bits q

/-- Some list of `qs` has all its elements among the bits `bits`. -/
def anyBits (bits : ℕ) : List (List ℕ) → Bool
  | [] => false
  | q :: qs => allBits bits q || anyBits bits qs

theorem allBits_natBits (E q : List ℕ) : allBits (natBits E) q = allMem E q := by
  induction q with
  | nil => rfl
  | cons x q ih => simp only [allBits, allMem, ih, testBit_natBits, memNat_eq]

/-- `anySub` of a list, from the bits of the list. -/
theorem anyBits_natBits (E : List ℕ) (qs : List (List ℕ)) :
    anyBits (natBits E) qs = anySub E qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp only [anyBits, anySub, ih, allBits_natBits]

theorem allBits_among (bits : ℕ) (ps q : List ℕ) :
    allBits (bits &&& natBits ps) q = allMem (among bits ps) q := by
  induction q with
  | nil => rfl
  | cons x q ih => simp only [allBits, allMem, ih, testBit_and_natBits, memNat_eq]

/-- `anySub` of the elements of `ps` whose bit is set, without building the list. -/
theorem anyBits_among (bits : ℕ) (ps : List ℕ) (qs : List (List ℕ)) :
    anyBits (bits &&& natBits ps) qs = anySub (among bits ps) qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp only [anyBits, anySub, ih, allBits_among]

/-- `l` has no repetitions, decided by a first-order loop (`nodupNat_eq`). -/
def nodupNat : List ℕ → Bool
  | [] => true
  | x :: l => !memNat x l && nodupNat l

theorem nodupNat_eq (l : List ℕ) : nodupNat l = decide l.Nodup := by
  induction l with
  | nil => simp [nodupNat]
  | cons x l ih => simp [nodupNat, ih, memNat_eq, List.nodup_cons]

/-- Equality of instance identifiers, decided by `idEq` (`rbcIdDecEq_eq`). The compiled instance
`DecidableEq (ℕ × ByteString)` of the core library calls the instances of the components through
closures. -/
def rbcIdDecEq : DecidableEq RbcId := fun i j =>
  decidable_of_iff (idEq i j = true) (by rw [idEq_eq, decide_eq_true_eq])

theorem rbcIdDecEq_eq : rbcIdDecEq = (inferInstance : DecidableEq RbcId) := by
  funext i j
  exact Subsingleton.elim _ _

/-- `m.lookup i = none`, with the identifiers compared by `idEq` (`inputsNone_iff`). -/
def inputsNone (m : Finmap fun _ : RbcId => ByteString) (i : RbcId) : Bool :=
  (@Finmap.lookup _ _ rbcIdDecEq i m).isNone

theorem inputsNone_iff (m : Finmap fun _ : RbcId => ByteString) (i : RbcId) :
    inputsNone m i = true ↔ m.lookup i = none := by
  unfold inputsNone
  rw [rbcIdDecEq_eq, Option.isNone_iff_eq_none]

/-- The decision of the condition of `broadcastStep`, by first-order loops (`memId`, `idEq`). -/
def broadcastDec (nid : ℕ) (p : BrachaNode × List BrachaMsg) (b : ByteString × ByteString) :
    Decidable ((nid, b.1) ∈ p.1.activated ∧ p.1.inputs.lookup (nid, b.1) = none) :=
  decidable_of_iff ((memId (nid, b.1) p.1.activated && inputsNone p.1.inputs (nid, b.1)) = true)
    (by rw [Bool.and_eq_true, memId_eq, decide_eq_true_eq, inputsNone_iff])

section Steps

variable [ConsensusParticipant] [Byzantine.ConsensusCommittee]

/-- The participants from which `Echo(i, v)` has been received. -/
def echoers (b : BrachaNode) (i : RbcId) (v : ByteString) : List ℕ :=
  participants.filter fun n => (n, BrachaMsg.echo i v) ∈ b.received

/-- The participants from which `Ready(i, v)` has been received. -/
def readiers (b : BrachaNode) (i : RbcId) (v : ByteString) : List ℕ :=
  participants.filter fun n => (n, BrachaMsg.ready i v) ∈ b.received

/-- Node `nid` broadcasts `b.2` in its instance `(nid, b.1)`, if it has activated it and not
broadcast in it yet. The second component accumulates the messages to send. The condition is
decided by `broadcastDec`. -/
def broadcastStep (nid : ℕ) (p : BrachaNode × List BrachaMsg) (b : ByteString × ByteString) :
    BrachaNode × List BrachaMsg :=
  @ite _ ((nid, b.1) ∈ p.1.activated ∧ p.1.inputs.lookup (nid, b.1) = none) (broadcastDec nid p b)
    ({ p.1 with
        inputs := p.1.inputs.insert (nid, b.1) b.2
        sentMsgs := .init (nid, b.1) b.2 :: p.1.sentMsgs },
      .init (nid, b.1) b.2 :: p.2)
    p

/-- Echo the value of a received `Init`, if it comes from the sender of an activated instance in
which the node has not echoed yet. -/
def echoStep (p : BrachaNode × List BrachaMsg) : ℕ × BrachaMsg → BrachaNode × List BrachaMsg
  | (src, .init i v) =>
    if src = i.1 ∧ i ∈ p.1.activated ∧ i ∉ p.1.echoed then
      ({ p.1 with echoed := i :: p.1.echoed, sentMsgs := .echo i v :: p.1.sentMsgs },
        .echo i v :: p.2)
    else p
  | _ => p

/-- `echoers`, with one pass over the log. -/
theorem echoers_eq_bits (b : BrachaNode) (i : RbcId) (v : ByteString) :
    b.echoers i v = among (senderBits (.echo i v) 0 b.received) participants := by
  rw [among_eq]
  unfold echoers
  refine List.filter_congr fun n _ => ?_
  simp [testBit_senderBits]

omit [Byzantine.ConsensusCommittee] in
/-- `readiers`, with one pass over the log. -/
theorem readiers_eq_bits (b : BrachaNode) (i : RbcId) (v : ByteString) :
    b.readiers i v = among (senderBits (.ready i v) 0 b.received) participants := by
  rw [among_eq]
  unfold readiers
  refine List.filter_congr fun n _ => ?_
  simp [testBit_senderBits]

/-- The node may send `Ready(i, v)`. -/
def CanReady (b : BrachaNode) (i : RbcId) (v : ByteString) : Prop :=
  i ∈ b.activated ∧ i ∉ b.readied ∧
    (Byzantine.IsQuorum (b.echoers i v) ∨ Byzantine.IsWeakQuorum (b.readiers i v))

/-- Evaluate the original Echo-quorum / Ready-weak-quorum guard with
one sender scan per message kind and complete supplied committee lists. -/
@[nospecialize] def readyEvidenceOn (L : List (ℕ × BrachaMsg)) (i : RbcId) (v : ByteString) :
    Bool :=
  let pm := natBits participants
  anyBits (senderBits (.echo i v) 0 L &&& pm) Byzantine.quorums ||
    anyBits (senderBits (.ready i v) 0 L &&& pm) Byzantine.weakQuorums

/-- The evidence part of `canReadyB`, over the log. -/
def readyEvidenceB (b : BrachaNode) (i : RbcId) (v : ByteString) : Bool :=
  readyEvidenceOn b.received i v

/-- The decision of `CanReady`: the short list `readied` first, then the evidence
(`readyEvidenceB`), and the long list `activated` last. Like `deliveryB` and `canOutputB`, it is not
specialized: the committee lists are read from the instance argument (the simulator memoizes
`Byzantine.standardCommittee`) instead of being rebuilt inside every decision. -/
@[nospecialize] def canReadyB (b : BrachaNode) (i : RbcId) (v : ByteString) : Bool :=
  !memId i b.readied && b.readyEvidenceB i v && memId i b.activated

theorem canReadyB_iff (b : BrachaNode) (i : RbcId) (v : ByteString) :
    b.canReadyB i v = true ↔ b.CanReady i v := by
  simp only [canReadyB, readyEvidenceB, readyEvidenceOn, CanReady, anyBits_among,
    ← echoers_eq_bits, ← readiers_eq_bits, memId_eq, anySub_eq, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq,
    decide_eq_false_iff_not, Byzantine.IsQuorum, Byzantine.IsWeakQuorum]
  exact ⟨fun ⟨⟨hr, he⟩, ha⟩ => ⟨ha, hr, he⟩, fun ⟨ha, hr, he⟩ => ⟨⟨hr, he⟩, ha⟩⟩

instance (b : BrachaNode) (i : RbcId) (v : ByteString) : Decidable (b.CanReady i v) :=
  decidable_of_iff _ (canReadyB_iff b i v)

def readyFor (p : BrachaNode × List BrachaMsg) (i : RbcId) (v : ByteString) :
    BrachaNode × List BrachaMsg :=
  if p.1.CanReady i v then
    ({ p.1 with readied := i :: p.1.readied, sentMsgs := .ready i v :: p.1.sentMsgs },
      .ready i v :: p.2)
  else p

/-- Send `Ready` for the value of a received `Echo` or `Ready`, if allowed. -/
def readyStep (p : BrachaNode × List BrachaMsg) (r : ℕ × BrachaMsg) :
    BrachaNode × List BrachaMsg :=
  match r.2 with
  | .init .. => p
  | .echo i v | .ready i v => readyFor p i v

/-- Paper Bracha delivers after a quorum of Ready messages; the optimistic fast path also
delivers after `Echo(i, v)` from every participant. -/
abbrev DeliveryEvidence (b : BrachaNode) (i : RbcId) (v : ByteString) : Prop :=
  Byzantine.IsQuorum (b.readiers i v) ∨ ∀ n ∈ participants, (n, BrachaMsg.echo i v) ∈ b.received

omit [ConsensusParticipant] [Byzantine.ConsensusCommittee] in
/-- Every element of `q` has its bit set in `bits`. -/
theorem allBits_iff (bits : ℕ) (q : List ℕ) :
    allBits bits q = true ↔ ∀ x ∈ q, bits.testBit x = true := by
  induction q with
  | nil => simp [allBits]
  | cons x q ih => simp [allBits, ih]

/-- Evaluate the Ready-quorum evidence and the all-Echo fast path from a log, one pass each. -/
@[nospecialize] def deliveryOn (L : List (ℕ × BrachaMsg)) (_b : BrachaNode) (i : RbcId)
    (v : ByteString) : Bool :=
  anyBits (senderBits (.ready i v) 0 L &&& natBits participants) Byzantine.quorums ||
    allBits (senderBits (.echo i v) 0 L) participants

def deliveryB (b : BrachaNode) (i : RbcId) (v : ByteString) : Bool :=
  deliveryOn b.received b i v

theorem deliveryB_iff (b : BrachaNode) (i : RbcId) (v : ByteString) :
    b.deliveryB i v = true ↔ b.DeliveryEvidence i v := by
  simp only [deliveryB, deliveryOn, DeliveryEvidence, anyBits_among,
    ← readiers_eq_bits, anySub_eq, decide_eq_true_eq, Byzantine.IsQuorum, Bool.or_eq_true,
    allBits_iff, testBit_senderBits, Nat.zero_testBit, Bool.false_or]

/-- The node may output `v` in instance `i`. -/
def CanOutput (b : BrachaNode) (i : RbcId) (v : ByteString) : Prop :=
  i ∈ b.activated ∧ i ∉ b.outputs ∧ b.DeliveryEvidence i v

/-- The decision of `CanOutput`: the short list `outputs` first, the long list `activated` last. -/
@[nospecialize] def canOutputB (b : BrachaNode) (i : RbcId) (v : ByteString) : Bool :=
  !memId i b.outputs && b.deliveryB i v && memId i b.activated

theorem canOutputB_iff (b : BrachaNode) (i : RbcId) (v : ByteString) :
    b.canOutputB i v = true ↔ b.CanOutput i v := by
  simp only [canOutputB, CanOutput, deliveryB_iff, memId_eq, Bool.and_eq_true,
    Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq, decide_eq_false_iff_not]
  exact ⟨fun ⟨⟨ho, h⟩, ha⟩ => ⟨ha, ho, h⟩, fun ⟨ha, ho, h⟩ => ⟨⟨ho, h⟩, ha⟩⟩

instance (b : BrachaNode) (i : RbcId) (v : ByteString) : Decidable (b.CanOutput i v) :=
  decidable_of_iff _ (canOutputB_iff b i v)

/-- Output the value of a received `Echo` or `Ready`, if allowed. The second component accumulates
the outputs. -/
def outputStep (p : BrachaNode × List (RbcId × ByteString)) (r : ℕ × BrachaMsg) :
    BrachaNode × List (RbcId × ByteString) :=
  match r.2 with
  | .echo i v | .ready i v =>
    if p.1.CanOutput i v then ({ p.1 with outputs := i :: p.1.outputs }, (i, v) :: p.2) else p
  | _ => p

/-! #### Pending entries

The log only grows, and almost every entry of it belongs to an instance in which the node has
already echoed, sent `Ready` and output: `echoStep`, `readyStep` and `outputStep` act on it no more.
For each of the three steps, the node keeps the entries of the log on which the step may still act
(`pendE`, `pendR`, `pendO`): every entry received is added to the three lists, and `prepare` and
`collectOutputs` run the steps over these lists only, leaving out of them the entries on which the
steps will act no more. The lists are the log with such entries left out (`PendOk`), so the folds
over them and over the log agree (`PendOk.echo_fold`, `PendOk.ready_fold`, `PendOk.output_fold`).
`Echo` is sent for entries of the log only (`echoStepIn`), whatever the lists are.

The scans also test the short lists first, and remember the pairs whose guard has failed: during a
scan a failed guard keeps failing, since the scan only adds to `echoed`, `readied` or `outputs`. -/

/-- `q` is `l` with some entries satisfying `R` left out. -/
inductive Pruned {α : Type} (R : α → Prop) : List α → List α → Prop
  | nil : Pruned R [] []
  | keep (a : α) {l q : List α} : Pruned R l q → Pruned R (a :: l) (a :: q)
  | skip {a : α} {l q : List α} : R a → Pruned R l q → Pruned R (a :: l) q

namespace Pruned

variable {α : Type} {R R' : α → Prop}

omit [ConsensusParticipant] [Byzantine.ConsensusCommittee] in
theorem mono (h : ∀ a, R a → R' a) {l q : List α} (hp : Pruned R l q) : Pruned R' l q := by
  induction hp with
  | nil => exact .nil
  | keep a _ ih => exact .keep a ih
  | skip ha _ ih => exact .skip (h _ ha) ih

omit [ConsensusParticipant] [Byzantine.ConsensusCommittee] in
theorem trans {l q q' : List α} (h1 : Pruned R l q) (h2 : Pruned R q q') : Pruned R l q' := by
  induction h1 generalizing q' with
  | nil => cases h2; exact .nil
  | keep a _ ih =>
    cases h2 with
    | keep _ h2 => exact .keep a (ih h2)
    | skip ha h2 => exact .skip ha (ih h2)
  | skip ha _ ih => exact .skip ha (ih h2)

omit [ConsensusParticipant] [Byzantine.ConsensusCommittee] in
theorem subset {l q : List α} (h : Pruned R l q) : q ⊆ l := by
  induction h with
  | nil => exact List.Subset.refl _
  | keep a _ ih => exact List.cons_subset_cons a ih
  | skip _ _ ih => exact List.subset_cons_of_subset _ ih

omit [ConsensusParticipant] [Byzantine.ConsensusCommittee] in
/-- A fold passes over the entries left out, if they leave the states it goes through unchanged. -/
theorem foldl_eq {β : Type} (f : β → α → β) (G : β → Prop) (hG : ∀ x a, G x → G (f x a))
    (hR : ∀ x a, G x → R a → f x a = x) {l q : List α} (h : Pruned R l q) :
    ∀ x, G x → l.foldl f x = q.foldl f x := by
  induction h with
  | nil => exact fun _ _ => rfl
  | keep a _ ih => exact fun x hx => ih (f x a) (hG x a hx)
  | skip ha _ ih =>
    intro x hx
    rw [List.foldl_cons, hR x _ hx ha]
    exact ih x hx

end Pruned

/-- The entries of the log on which `echoStep` acts no more: entries other than `Init`, `Init` not
from the sender of its instance, and `Init` of an instance in which the node has echoed. -/
def ResE (b : BrachaNode) : ℕ × BrachaMsg → Prop
  | (src, .init i _) => src ≠ i.1 ∨ i ∈ b.echoed
  | (_, .echo _ _) => True
  | (_, .ready _ _) => True

/-- The entries of the log on which `readyStep` acts no more: `Init`, and the entries of an instance
in which the node has sent `Ready`. -/
def ResR (b : BrachaNode) : ℕ × BrachaMsg → Prop
  | (_, .init _ _) => True
  | (_, .echo i _) => i ∈ b.readied
  | (_, .ready i _) => i ∈ b.readied

/-- The entries of the log on which `outputStep` acts no more: `Init`, and the `Echo` and `Ready`
entries of an instance in which the node has output. -/
def ResO (b : BrachaNode) : ℕ × BrachaMsg → Prop
  | (_, .init _ _) => True
  | (_, .echo i _) => i ∈ b.outputs
  | (_, .ready i _) => i ∈ b.outputs

/-- Each pending list is the log, with entries left out on which its step acts no more. -/
structure PendOk (b : BrachaNode) : Prop where
  echo : Pruned b.ResE b.received b.pendE
  ready : Pruned b.ResR b.received b.pendR
  output : Pruned b.ResO b.received b.pendO

omit [ConsensusParticipant] [Byzantine.ConsensusCommittee] in
theorem ResE.mono {b b' : BrachaNode} (h : b.echoed ⊆ b'.echoed) (e : ℕ × BrachaMsg)
    (he : b.ResE e) : b'.ResE e := by
  obtain ⟨src, m⟩ := e
  cases m with
  | init i v =>
    simp only [ResE] at he ⊢
    exact he.imp_right fun hi => h hi
  | echo => exact trivial
  | ready => exact trivial

omit [ConsensusParticipant] [Byzantine.ConsensusCommittee] in
theorem ResR.mono {b b' : BrachaNode} (h : b.readied ⊆ b'.readied) (e : ℕ × BrachaMsg)
    (he : b.ResR e) : b'.ResR e := by
  obtain ⟨src, m⟩ := e
  cases m with
  | init => exact trivial
  | echo i v => exact h he
  | ready i v => exact h he

omit [ConsensusParticipant] [Byzantine.ConsensusCommittee] in
theorem ResO.mono {b b' : BrachaNode} (h : b.outputs ⊆ b'.outputs) (e : ℕ × BrachaMsg)
    (he : b.ResO e) : b'.ResO e := by
  obtain ⟨src, m⟩ := e
  cases m with
  | init => exact trivial
  | echo i v => exact h he
  | ready i v => exact h he

omit [ConsensusParticipant] [Byzantine.ConsensusCommittee] in
theorem pendOk_init : init.PendOk := ⟨.nil, .nil, .nil⟩

omit [ConsensusParticipant] [Byzantine.ConsensusCommittee] in
theorem PendOk.receive {b : BrachaNode} (h : b.PendOk) (src : ℕ) (m : BrachaMsg) :
    (b.receive src m).PendOk :=
  ⟨.keep _ h.echo, .keep _ h.ready, .keep _ h.output⟩

/-- `b'` follows `b` in `prepare` or `collectOutputs`: the log and the pending lists are the same,
and the instances in which the node has echoed, sent `Ready` or output only grow. -/
structure Frame (b b' : BrachaNode) : Prop where
  received : b'.received = b.received
  pendE : b'.pendE = b.pendE
  pendR : b'.pendR = b.pendR
  pendO : b'.pendO = b.pendO
  echoed : b.echoed ⊆ b'.echoed
  readied : b.readied ⊆ b'.readied
  outputs : b.outputs ⊆ b'.outputs

omit [ConsensusParticipant] [Byzantine.ConsensusCommittee] in
theorem Frame.refl (b : BrachaNode) : b.Frame b :=
  ⟨rfl, rfl, rfl, rfl, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩

omit [ConsensusParticipant] [Byzantine.ConsensusCommittee] in
theorem Frame.trans {b b' b'' : BrachaNode} (h : b.Frame b') (h' : b'.Frame b'') : b.Frame b'' :=
  ⟨h'.received.trans h.received, h'.pendE.trans h.pendE, h'.pendR.trans h.pendR,
    h'.pendO.trans h.pendO, List.Subset.trans h.echoed h'.echoed,
    List.Subset.trans h.readied h'.readied, List.Subset.trans h.outputs h'.outputs⟩

omit [ConsensusParticipant] [Byzantine.ConsensusCommittee] in
theorem Frame.foldl {α β : Type} {f : BrachaNode × β → α → BrachaNode × β}
    (hf : ∀ (p : BrachaNode × β) (x : α), p.1.Frame (f p x).1) (l : List α) (p : BrachaNode × β) :
    p.1.Frame (l.foldl f p).1 := by
  induction l generalizing p with
  | nil => exact Frame.refl _
  | cons x l ih => exact (hf p x).trans (ih _)

omit [ConsensusParticipant] [Byzantine.ConsensusCommittee] in
theorem PendOk.frame {b b' : BrachaNode} (h : b.PendOk) (hf : b.Frame b') : b'.PendOk where
  echo := by
    rw [hf.received, hf.pendE]
    exact h.echo.mono fun e he => ResE.mono hf.echoed e he
  ready := by
    rw [hf.received, hf.pendR]
    exact h.ready.mono fun e he => ResR.mono hf.readied e he
  output := by
    rw [hf.received, hf.pendO]
    exact h.output.mono fun e he => ResO.mono hf.outputs e he

omit [ConsensusParticipant] [Byzantine.ConsensusCommittee] in
theorem frame_broadcastStep (nid : ℕ) (p : BrachaNode × List BrachaMsg)
    (b : ByteString × ByteString) : p.1.Frame (broadcastStep nid p b).1 := by
  unfold broadcastStep
  split_ifs
  · exact ⟨rfl, rfl, rfl, rfl, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
  · exact Frame.refl _

omit [ConsensusParticipant] [Byzantine.ConsensusCommittee] in
theorem frame_echoStep (p : BrachaNode × List BrachaMsg) (r : ℕ × BrachaMsg) :
    p.1.Frame (echoStep p r).1 := by
  obtain ⟨src, m⟩ := r
  cases m with
  | init i v =>
    simp only [echoStep]
    split_ifs
    · exact ⟨rfl, rfl, rfl, rfl, List.subset_cons_self _ _, List.Subset.refl _,
        List.Subset.refl _⟩
    · exact Frame.refl _
  | echo => exact Frame.refl _
  | ready => exact Frame.refl _

theorem frame_readyFor (p : BrachaNode × List BrachaMsg) (i : RbcId) (v : ByteString) :
    p.1.Frame (readyFor p i v).1 := by
  unfold readyFor
  split_ifs
  · exact ⟨rfl, rfl, rfl, rfl, List.Subset.refl _, List.subset_cons_self _ _, List.Subset.refl _⟩
  · exact Frame.refl _

theorem frame_readyStep (p : BrachaNode × List BrachaMsg) (r : ℕ × BrachaMsg) :
    p.1.Frame (readyStep p r).1 := by
  obtain ⟨src, m⟩ := r
  cases m with
  | init => exact Frame.refl _
  | echo i v => exact frame_readyFor p i v
  | ready i v => exact frame_readyFor p i v

theorem frame_outputStep (p : BrachaNode × List (RbcId × ByteString)) (r : ℕ × BrachaMsg) :
    p.1.Frame (outputStep p r).1 := by
  obtain ⟨src, m⟩ := r
  cases m with
  | init => exact Frame.refl _
  | echo i v | ready i v =>
    simp only [outputStep]
    split_ifs
    · exact ⟨rfl, rfl, rfl, rfl, List.Subset.refl _, List.Subset.refl _,
        List.subset_cons_self _ _⟩
    · exact Frame.refl _

omit [ConsensusParticipant] [Byzantine.ConsensusCommittee] in
theorem echoStep_of_res {b : BrachaNode} {p : BrachaNode × List BrachaMsg}
    (hp : b.echoed ⊆ p.1.echoed) {e : ℕ × BrachaMsg} (he : b.ResE e) : echoStep p e = p := by
  obtain ⟨src, m⟩ := e
  cases m with
  | init i v =>
    simp only [ResE] at he
    simp only [echoStep]
    refine ite_eq_right ?_
    rintro ⟨h1, -, h3⟩
    rcases he with he | he
    · exact he h1
    · exact h3 (hp he)
  | echo => rfl
  | ready => rfl

theorem readyStep_of_res {b : BrachaNode} {p : BrachaNode × List BrachaMsg}
    (hp : b.readied ⊆ p.1.readied) {e : ℕ × BrachaMsg} (he : b.ResR e) : readyStep p e = p := by
  obtain ⟨src, m⟩ := e
  cases m with
  | init => rfl
  | echo i v => exact ite_eq_right fun hc => hc.2.1 (hp he)
  | ready i v => exact ite_eq_right fun hc => hc.2.1 (hp he)

theorem outputStep_of_res {b : BrachaNode} {p : BrachaNode × List (RbcId × ByteString)}
    (hp : b.outputs ⊆ p.1.outputs) {e : ℕ × BrachaMsg} (he : b.ResO e) : outputStep p e = p := by
  obtain ⟨src, m⟩ := e
  cases m with
  | init => rfl
  | echo i v => exact ite_eq_right fun hc => hc.2.1 (hp he)
  | ready i v => exact ite_eq_right fun hc => hc.2.1 (hp he)

/-- `echoStep`, for the entries of `R` only (the log, in `prepare`). -/
def echoStepIn (R : List (ℕ × BrachaMsg)) (p : BrachaNode × List BrachaMsg) (r : ℕ × BrachaMsg) :
    BrachaNode × List BrachaMsg :=
  if r ∈ R then echoStep p r else p

theorem frame_echoStepIn (R : List (ℕ × BrachaMsg)) (p : BrachaNode × List BrachaMsg)
    (r : ℕ × BrachaMsg) : p.1.Frame (echoStepIn R p r).1 := by
  unfold echoStepIn
  split_ifs
  · exact frame_echoStep p r
  · exact Frame.refl _

omit [ConsensusParticipant] [Byzantine.ConsensusCommittee] in
theorem foldl_echoStepIn {R l : List (ℕ × BrachaMsg)} (hl : l ⊆ R) (p : BrachaNode × List BrachaMsg) :
    l.foldl (echoStepIn R) p = l.foldl echoStep p := by
  induction l generalizing p with
  | nil => rfl
  | cons e l ih =>
    rw [List.foldl_cons, List.foldl_cons, echoStepIn, ite_eq_left (hl List.mem_cons_self)]
    exact ih (fun x hx => hl (List.mem_cons_of_mem _ hx)) _

/-- The echoes sent over the pending list `pendE` are those sent over the log. -/
theorem PendOk.echo_fold {b : BrachaNode} (h : b.PendOk) (p : BrachaNode × List BrachaMsg)
    (hp : b.echoed ⊆ p.1.echoed) :
    b.pendE.foldl (echoStepIn b.received) p = b.received.foldl echoStep p := by
  rw [← foldl_echoStepIn (List.Subset.refl _)]
  refine (Pruned.foldl_eq (echoStepIn b.received) (fun x => b.echoed ⊆ x.1.echoed)
    (fun x a hx => List.Subset.trans hx (frame_echoStepIn _ x a).echoed) (fun x a hx ha => ?_)
    h.echo p hp).symm
  unfold echoStepIn
  split_ifs
  · exact echoStep_of_res hx ha
  · rfl

/-- The `Ready` messages sent over the pending list `pendR` are those sent over the log. -/
theorem PendOk.ready_fold {b : BrachaNode} (h : b.PendOk) (p : BrachaNode × List BrachaMsg)
    (hp : b.readied ⊆ p.1.readied) : b.pendR.foldl readyStep p = b.received.foldl readyStep p :=
  (Pruned.foldl_eq readyStep (fun x => b.readied ⊆ x.1.readied)
    (fun x a hx => List.Subset.trans hx (frame_readyStep x a).readied)
    (fun _ _ hx ha => readyStep_of_res hx ha) h.ready p hp).symm

/-- The outputs over the pending list `pendO` are those over the log. -/
theorem PendOk.output_fold {b : BrachaNode} (h : b.PendOk)
    (p : BrachaNode × List (RbcId × ByteString)) (hp : b.outputs ⊆ p.1.outputs) :
    b.pendO.foldl outputStep p = b.received.foldl outputStep p :=
  (Pruned.foldl_eq outputStep (fun x => b.outputs ⊆ x.1.outputs)
    (fun x a hx => List.Subset.trans hx (frame_outputStep x a).outputs)
    (fun _ _ hx ha => outputStep_of_res hx ha) h.output p hp).symm

omit [ConsensusParticipant] [Byzantine.ConsensusCommittee] in
/-- The senders of `m` in a list and in the list with entries other than `m` left out agree. -/
theorem senderBits_pruned {R : ℕ × BrachaMsg → Prop} {l q : List (ℕ × BrachaMsg)}
    (h : Pruned R l q) (m : BrachaMsg) (hm : ∀ e, R e → e.2 ≠ m) (acc : ℕ) :
    senderBits m acc l = senderBits m acc q := by
  induction h generalizing acc with
  | nil => rfl
  | keep a _ ih =>
    simp only [senderBits]
    exact ih _
  | @skip a l q ha _ ih =>
    have hne : msgEq a.2 m = false := by
      rw [msgEq_eq]
      exact decide_eq_false (hm a ha)
    simp only [senderBits, hne, Bool.false_eq_true, ↓reduceIte]
    exact ih acc

theorem readyEvidenceOn_congr {L L' : List (ℕ × BrachaMsg)} {i : RbcId} {v : ByteString}
    (he : senderBits (.echo i v) 0 L = senderBits (.echo i v) 0 L')
    (hr : senderBits (.ready i v) 0 L = senderBits (.ready i v) 0 L') :
    readyEvidenceOn L i v = readyEvidenceOn L' i v := by
  unfold readyEvidenceOn
  rw [he, hr]

theorem deliveryOn_congr {L L' : List (ℕ × BrachaMsg)} {c : BrachaNode}
    {i : RbcId} {v : ByteString}
    (he : senderBits (.echo i v) 0 L = senderBits (.echo i v) 0 L')
    (hr : senderBits (.ready i v) 0 L = senderBits (.ready i v) 0 L') :
    deliveryOn L c i v = deliveryOn L' c i v := by
  unfold deliveryOn
  rw [he, hr]

/-- The `Ready` evidence found in the pending list `pendR` is the evidence found in the log, in an
instance in which the node has not sent `Ready`: the entries of the log left out of `pendR` are
`Init` messages and messages of instances in which it has. -/
theorem PendOk.readyEvidence {b : BrachaNode} (h : b.PendOk) {i : RbcId} (hi : i ∉ b.readied)
    (v : ByteString) : readyEvidenceOn b.pendR i v = b.readyEvidenceB i v := by
  refine readyEvidenceOn_congr (senderBits_pruned h.ready _ ?_ 0).symm
    (senderBits_pruned h.ready _ ?_ 0).symm
  · intro e hr he
    obtain ⟨src, m⟩ := e
    change m = _ at he
    subst he
    exact hi hr
  · intro e hr he
    obtain ⟨src, m⟩ := e
    change m = _ at he
    subst he
    exact hi hr

/-- The delivery evidence found in the pending list `pendO` is the evidence found in the log, in an
instance in which the node has not output. -/
theorem PendOk.delivery {b : BrachaNode} (h : b.PendOk) {i : RbcId}
    (hi : i ∉ b.outputs) (v : ByteString) (c : BrachaNode) :
    deliveryOn b.pendO c i v = deliveryOn b.received c i v := by
  refine deliveryOn_congr (senderBits_pruned h.output _ ?_ 0).symm
    (senderBits_pruned h.output _ ?_ 0).symm
  · intro e ho he
    obtain ⟨src, m⟩ := e
    change m = _ at he
    subst he
    exact hi ho
  · intro e ho he
    obtain ⟨src, m⟩ := e
    change m = _ at he
    subst he
    exact hi ho

/-! #### Scans of the pending lists -/

/-- Membership of a pair of an instance identifier and a value. -/
def memKey (i : RbcId) (v : ByteString) : List (RbcId × ByteString) → Bool
  | [] => false
  | k :: l => (idEq k.1 i && bytesEq k.2 v) || memKey i v l

omit [ConsensusParticipant] [Byzantine.ConsensusCommittee] in
theorem memKey_eq (i : RbcId) (v : ByteString) (l : List (RbcId × ByteString)) :
    memKey i v l = decide ((i, v) ∈ l) := by
  induction l with
  | nil => simp [memKey]
  | cons k l ih =>
    obtain ⟨j, w⟩ := k
    rw [memKey, ih, idEq_eq, bytesEq_eq]
    by_cases h : (i, v) = (j, w)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp
    · have h' : ¬ (j = i ∧ w = v) := fun h' => h (by rw [h'.1, h'.2])
      simp only [List.mem_cons, h, false_or]
      cases hjw : decide (j = i) <;> cases hw : decide (w = v) <;> simp_all

/-- `echoStepIn R` over the pending entries `l` (`echoScanP_fst`), returning also the entries it
keeps pending, after the reversed list `k` (`echoScanP_snd`). The instance is searched in `echoed`
before `activated`, and the entry in the log `R` only when the node echoes. -/
def echoScanP (R : List (ℕ × BrachaMsg)) :
    BrachaNode × List BrachaMsg → List (ℕ × BrachaMsg) → List (ℕ × BrachaMsg) →
    (BrachaNode × List BrachaMsg) × List (ℕ × BrachaMsg)
  | p, k, [] => (p, k.reverse)
  | p, k, (src, .init i v) :: l =>
    if (decide (src = i.1) && !memId i p.1.echoed) = true then
      if (memId i p.1.activated && decide ((src, BrachaMsg.init i v) ∈ R)) = true then
        echoScanP R ({ p.1 with echoed := i :: p.1.echoed, sentMsgs := .echo i v :: p.1.sentMsgs },
          .echo i v :: p.2) k l
      else echoScanP R p ((src, .init i v) :: k) l
    else echoScanP R p k l
  | p, k, (_, .echo _ _) :: l => echoScanP R p k l
  | p, k, (_, .ready _ _) :: l => echoScanP R p k l

omit [ConsensusParticipant] [Byzantine.ConsensusCommittee] in
theorem echoScanP_fst (R : List (ℕ × BrachaMsg)) (p : BrachaNode × List BrachaMsg)
    (k l : List (ℕ × BrachaMsg)) : (echoScanP R p k l).1 = l.foldl (echoStepIn R) p := by
  induction l generalizing p k with
  | nil => rfl
  | cons r l ih =>
    obtain ⟨src, m⟩ := r
    cases m with
    | init i v =>
      have hc : ((decide (src = i.1) && !memId i p.1.echoed) = true ∧
          (memId i p.1.activated && decide ((src, BrachaMsg.init i v) ∈ R)) = true) ↔
          ((src, BrachaMsg.init i v) ∈ R ∧ (src = i.1 ∧ i ∈ p.1.activated ∧ i ∉ p.1.echoed)) := by
        simp only [memId_eq, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
          decide_eq_true_eq, decide_eq_false_iff_not]
        tauto
      rw [echoScanP, List.foldl_cons, echoStepIn, echoStep]
      by_cases h1 : (decide (src = i.1) && !memId i p.1.echoed) = true
      · by_cases h2 : (memId i p.1.activated && decide ((src, BrachaMsg.init i v) ∈ R)) = true
        · have h3 := hc.1 ⟨h1, h2⟩
          rw [ite_eq_left h1, ite_eq_left h2, ih, ite_eq_left h3.1, ite_eq_left h3.2]
        · rw [ite_eq_left h1, ite_eq_right h2, ih]
          by_cases hR : (src, BrachaMsg.init i v) ∈ R
          · rw [ite_eq_left hR, ite_eq_right fun h => h2 (hc.2 ⟨hR, h⟩).2]
          · rw [ite_eq_right hR]
      · rw [ite_eq_right h1, ih]
        by_cases hR : (src, BrachaMsg.init i v) ∈ R
        · rw [ite_eq_left hR, ite_eq_right fun h => h1 (hc.2 ⟨hR, h⟩).1]
        · rw [ite_eq_right hR]
    | echo i v =>
      rw [echoScanP, List.foldl_cons, ih, echoStepIn]
      split_ifs <;> rfl
    | ready i v =>
      rw [echoScanP, List.foldl_cons, ih, echoStepIn]
      split_ifs <;> rfl

theorem echoScanP_frame (R : List (ℕ × BrachaMsg)) (p : BrachaNode × List BrachaMsg)
    (k l : List (ℕ × BrachaMsg)) : p.1.Frame (echoScanP R p k l).1.1 := by
  rw [echoScanP_fst]
  exact Frame.foldl (frame_echoStepIn R) l p

theorem echoScanP_snd (R : List (ℕ × BrachaMsg)) (p : BrachaNode × List BrachaMsg)
    (k l : List (ℕ × BrachaMsg)) :
    ∃ K, (echoScanP R p k l).2 = k.reverse ++ K ∧ Pruned (echoScanP R p k l).1.1.ResE l K := by
  induction l generalizing p k with
  | nil => exact ⟨[], by simp [echoScanP], .nil⟩
  | cons r l ih =>
    obtain ⟨src, m⟩ := r
    cases m with
    | init i v =>
      rw [echoScanP]
      split_ifs with h1 h2
      · obtain ⟨K, hK, hP⟩ := ih ({ p.1 with
            echoed := i :: p.1.echoed
            sentMsgs := .echo i v :: p.1.sentMsgs }, .echo i v :: p.2) k
        refine ⟨K, hK, .skip (Or.inr ?_) hP⟩
        exact (echoScanP_frame R _ k l).echoed List.mem_cons_self
      · obtain ⟨K, hK, hP⟩ := ih p ((src, .init i v) :: k)
        exact ⟨(src, .init i v) :: K, by simp [hK], .keep _ hP⟩
      · obtain ⟨K, hK, hP⟩ := ih p k
        refine ⟨K, hK, .skip ?_ hP⟩
        simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq,
          memId_eq, decide_eq_false_iff_not, not_and, not_not] at h1
        show src ≠ i.1 ∨ i ∈ _
        by_cases hs : src = i.1
        · exact Or.inr ((echoScanP_frame R p k l).echoed (h1 hs))
        · exact Or.inl hs
    | echo i v =>
      obtain ⟨K, hK, hP⟩ := ih p k
      exact ⟨K, hK, .skip trivial hP⟩
    | ready i v =>
      obtain ⟨K, hK, hP⟩ := ih p k
      exact ⟨K, hK, .skip trivial hP⟩

/-- `readyStep` over the pending entries (`readyScanP_fst`), returning also the entries it keeps
pending, after the reversed list `k` (`readyScanP_snd`). `done` holds instances of `readied` met
earlier in the scan, and `fail` pairs `(i, v)` for which `CanReady` has failed earlier in the scan;
entries of both are passed over. Otherwise the instance is searched in `readied` (and added to
`done` when it is there), and `CanReady` is decided with the senders found in `L` instead of the log
(the pair is added to `fail` when it does not hold). `prepare` passes the pending list `pendR`, which
holds the entries of the log in the instances in which the node has not sent `Ready`
(`PendOk.readyEvidence`). -/
@[nospecialize] def readyScanP (L : List (ℕ × BrachaMsg)) :
    List RbcId → List (RbcId × ByteString) → List (ℕ × BrachaMsg) →
    BrachaNode × List BrachaMsg → List (ℕ × BrachaMsg) →
    (BrachaNode × List BrachaMsg) × List (ℕ × BrachaMsg)
  | _, _, k, p, [] => (p, k.reverse)
  | done, fail, k, p, e :: l =>
    match e.2 with
    | .init _ _ => readyScanP L done fail k p l
    | .echo i v | .ready i v =>
      if memId i done = true then readyScanP L done fail k p l
      else if memId i p.1.readied = true then readyScanP L (i :: done) fail k p l
      else if memKey i v fail = true then readyScanP L done fail (e :: k) p l
      else if (readyEvidenceOn L i v && memId i p.1.activated) = true then
        readyScanP L done fail k ({ p.1 with
            readied := i :: p.1.readied
            sentMsgs := .ready i v :: p.1.sentMsgs }, .ready i v :: p.2) l
      else readyScanP L done ((i, v) :: fail) (e :: k) p l

/-- Once `CanReady` fails, it keeps failing when the node sends `Ready` (in another instance). -/
theorem not_canReady_readied {b : BrachaNode} {i : RbcId} {v : ByteString} (j : RbcId)
    (m : BrachaMsg) (h : ¬ b.CanReady i v) :
    ¬ ({ b with readied := j :: b.readied, sentMsgs := m :: b.sentMsgs } : BrachaNode).CanReady
      i v :=
  fun h' => h ⟨h'.1, fun hr => h'.2.1 (List.mem_cons_of_mem _ hr), h'.2.2⟩

theorem readyScanP_fst (L : List (ℕ × BrachaMsg)) (done : List RbcId)
    (fail : List (RbcId × ByteString)) (acc : List (ℕ × BrachaMsg))
    (p : BrachaNode × List BrachaMsg) (l : List (ℕ × BrachaMsg))
    (hL : ∀ i v, i ∉ p.1.readied → readyEvidenceOn L i v = p.1.readyEvidenceB i v)
    (hd : ∀ j ∈ done, j ∈ p.1.readied) (hf : ∀ k ∈ fail, ¬ p.1.CanReady k.1 k.2) :
    (readyScanP L done fail acc p l).1 = l.foldl readyStep p := by
  induction l generalizing done fail acc p with
  | nil => rfl
  | cons r l ih =>
    have key : ∀ i v, (if memId i done = true then readyScanP L done fail acc p l
        else if memId i p.1.readied = true then readyScanP L (i :: done) fail acc p l
        else if memKey i v fail = true then readyScanP L done fail (r :: acc) p l
        else if (readyEvidenceOn L i v && memId i p.1.activated) = true then
          readyScanP L done fail acc ({ p.1 with
              readied := i :: p.1.readied
              sentMsgs := .ready i v :: p.1.sentMsgs }, .ready i v :: p.2) l
        else readyScanP L done ((i, v) :: fail) (r :: acc) p l).1 =
          l.foldl readyStep (readyFor p i v) := by
      intro i v
      have hcan : p.1.CanReady i v ↔ (memId i p.1.readied = false ∧
          (p.1.readyEvidenceB i v && memId i p.1.activated) = true) := by
        rw [← canReadyB_iff, canReadyB, Bool.and_assoc, Bool.and_eq_true, Bool.not_eq_true']
      have hred : i ∈ p.1.readied → readyFor p i v = p := fun h =>
        ite_eq_right fun hc => hc.2.1 h
      by_cases h0 : memId i done = true
      · rw [ite_eq_left h0, ih done fail acc p hL hd hf,
          hred (hd i (by rwa [memId_eq, decide_eq_true_eq] at h0))]
      rw [ite_eq_right h0]
      by_cases h1 : memId i p.1.readied = true
      · rw [ite_eq_left h1, ih (i :: done) fail acc p hL (fun j hj => ?_) hf,
          hred (by rwa [memId_eq, decide_eq_true_eq] at h1)]
        rcases List.mem_cons.1 hj with rfl | hj
        · rwa [memId_eq, decide_eq_true_eq] at h1
        · exact hd j hj
      have hr : memId i p.1.readied = false := by simpa using h1
      have hi : i ∉ p.1.readied := by simpa [memId_eq] using h1
      rw [ite_eq_right h1, hL i v hi]
      by_cases h2 : memKey i v fail = true
      · rw [memKey_eq, decide_eq_true_eq] at h2
        rw [ite_eq_left (by rw [memKey_eq, decide_eq_true_eq]; exact h2), ih done fail _ p hL hd hf,
          readyFor, ite_eq_right (hf _ h2)]
      rw [ite_eq_right h2]
      by_cases h3 : (p.1.readyEvidenceB i v && memId i p.1.activated) = true
      · rw [ite_eq_left h3, ih done fail acc ({ p.1 with
            readied := i :: p.1.readied
            sentMsgs := .ready i v :: p.1.sentMsgs }, .ready i v :: p.2)
          (fun j w hj => hL j w fun h => hj (List.mem_cons_of_mem _ h))
          (fun j hj => List.mem_cons_of_mem _ (hd j hj))
          (fun k hk => not_canReady_readied i (.ready i v) (hf k hk)), readyFor,
          ite_eq_left (hcan.2 ⟨hr, h3⟩)]
      · have hno : ¬ p.1.CanReady i v := fun hc => h3 (hcan.1 hc).2
        rw [ite_eq_right h3, readyFor, ite_eq_right hno]
        refine ih _ _ _ _ hL hd fun k hk => ?_
        rcases List.mem_cons.1 hk with rfl | hk
        · exact hno
        · exact hf k hk
    obtain ⟨src, m⟩ := r
    cases m with
    | init i v => rw [readyScanP, List.foldl_cons]; exact ih done fail acc p hL hd hf
    | echo i v => rw [readyScanP, List.foldl_cons]; exact key i v
    | ready i v => rw [readyScanP, List.foldl_cons]; exact key i v

theorem readyScanP_frame (L : List (ℕ × BrachaMsg)) (done : List RbcId)
    (fail : List (RbcId × ByteString)) (acc : List (ℕ × BrachaMsg))
    (p : BrachaNode × List BrachaMsg) (l : List (ℕ × BrachaMsg)) :
    p.1.Frame (readyScanP L done fail acc p l).1.1 := by
  induction l generalizing done fail acc p with
  | nil => exact Frame.refl _
  | cons r l ih =>
    obtain ⟨src, m⟩ := r
    cases m with
    | init i v => rw [readyScanP]; exact ih _ _ _ _
    | echo i v | ready i v =>
      rw [readyScanP]
      dsimp only
      split_ifs
      · exact ih _ _ _ _
      · exact ih _ _ _ _
      · exact ih _ _ _ _
      · refine Frame.trans ?_ (ih _ _ _ _)
        exact ⟨rfl, rfl, rfl, rfl, List.Subset.refl _, List.subset_cons_self _ _,
          List.Subset.refl _⟩
      · exact ih _ _ _ _

theorem readyScanP_snd (L : List (ℕ × BrachaMsg)) (done : List RbcId)
    (fail : List (RbcId × ByteString)) (acc : List (ℕ × BrachaMsg))
    (p : BrachaNode × List BrachaMsg) (l : List (ℕ × BrachaMsg))
    (hd : ∀ j ∈ done, j ∈ p.1.readied) :
    ∃ K, (readyScanP L done fail acc p l).2 = acc.reverse ++ K ∧
      Pruned (readyScanP L done fail acc p l).1.1.ResR l K := by
  induction l generalizing done fail acc p with
  | nil => exact ⟨[], by simp [readyScanP], .nil⟩
  | cons r l ih =>
    have keep : ∀ (done : List RbcId) (fail : List (RbcId × ByteString))
        (p : BrachaNode × List BrachaMsg), (∀ j ∈ done, j ∈ p.1.readied) →
        ∃ K, (readyScanP L done fail (r :: acc) p l).2 = acc.reverse ++ K ∧
          Pruned (readyScanP L done fail (r :: acc) p l).1.1.ResR (r :: l) K := by
      intro done fail p hd
      obtain ⟨K, hK, hP⟩ := ih done fail (r :: acc) p hd
      exact ⟨r :: K, by simp [hK], .keep r hP⟩
    have skip : ∀ (done : List RbcId) (fail : List (RbcId × ByteString))
        (p : BrachaNode × List BrachaMsg), (∀ j ∈ done, j ∈ p.1.readied) →
        (readyScanP L done fail acc p l).1.1.ResR r →
        ∃ K, (readyScanP L done fail acc p l).2 = acc.reverse ++ K ∧
          Pruned (readyScanP L done fail acc p l).1.1.ResR (r :: l) K := by
      intro done fail p hd hr
      obtain ⟨K, hK, hP⟩ := ih done fail acc p hd
      exact ⟨K, hK, .skip hr hP⟩
    obtain ⟨src, m⟩ := r
    cases m with
    | init i v => rw [readyScanP]; exact skip done fail p hd trivial
    | echo i v | ready i v =>
      rw [readyScanP]
      dsimp only
      split_ifs with h0 h1 h2 h3
      · exact skip done fail p hd ((readyScanP_frame L done fail acc p l).readied
          (hd i (by rwa [memId_eq, decide_eq_true_eq] at h0)))
      · have hi : i ∈ p.1.readied := by rwa [memId_eq, decide_eq_true_eq] at h1
        refine skip (i :: done) fail p (fun j hj => ?_)
          ((readyScanP_frame L (i :: done) fail acc p l).readied hi)
        rcases List.mem_cons.1 hj with rfl | hj
        · exact hi
        · exact hd j hj
      · exact keep done fail p hd
      · exact skip done fail _ (fun j hj => List.mem_cons_of_mem _ (hd j hj))
          ((readyScanP_frame L done fail acc _ l).readied List.mem_cons_self)
      · exact keep done ((i, v) :: fail) p hd

/-- `readyScanP` changes `readied` and `sentMsgs` only, whatever `L` is. -/
theorem readyScanP_shape (L : List (ℕ × BrachaMsg)) (done : List RbcId)
    (fail : List (RbcId × ByteString)) (acc : List (ℕ × BrachaMsg))
    (p : BrachaNode × List BrachaMsg) (l : List (ℕ × BrachaMsg)) :
    (readyScanP L done fail acc p l).1.1 = { p.1 with
      readied := (readyScanP L done fail acc p l).1.1.readied
      sentMsgs := (readyScanP L done fail acc p l).1.1.sentMsgs } := by
  induction l generalizing done fail acc p with
  | nil => rfl
  | cons r l ih =>
    obtain ⟨src, m⟩ := r
    cases m with
    | init i v => rw [readyScanP]; exact ih _ _ _ _
    | echo i v | ready i v =>
      rw [readyScanP]
      dsimp only
      split_ifs
      · exact ih _ _ _ _
      · exact ih _ _ _ _
      · exact ih _ _ _ _
      · exact ih _ _ _ _
      · exact ih _ _ _ _

theorem readyScanP_activated (L : List (ℕ × BrachaMsg)) (done : List RbcId)
    (fail : List (RbcId × ByteString)) (acc : List (ℕ × BrachaMsg))
    (p : BrachaNode × List BrachaMsg) (l : List (ℕ × BrachaMsg)) :
    (readyScanP L done fail acc p l).1.1.activated = p.1.activated := by
  have h := congrArg BrachaNode.activated (readyScanP_shape L done fail acc p l)
  exact h

theorem readyScanP_inputs (L : List (ℕ × BrachaMsg)) (done : List RbcId)
    (fail : List (RbcId × ByteString)) (acc : List (ℕ × BrachaMsg))
    (p : BrachaNode × List BrachaMsg) (l : List (ℕ × BrachaMsg)) :
    (readyScanP L done fail acc p l).1.1.inputs = p.1.inputs := by
  have h := congrArg BrachaNode.inputs (readyScanP_shape L done fail acc p l)
  exact h

theorem readyScanP_outputs (L : List (ℕ × BrachaMsg)) (done : List RbcId)
    (fail : List (RbcId × ByteString)) (acc : List (ℕ × BrachaMsg))
    (p : BrachaNode × List BrachaMsg) (l : List (ℕ × BrachaMsg)) :
    (readyScanP L done fail acc p l).1.1.outputs = p.1.outputs := by
  have h := congrArg BrachaNode.outputs (readyScanP_shape L done fail acc p l)
  exact h

/-- `outputStep` over the pending entries (`outputScanP_fst`), returning also the entries it keeps
pending, after the reversed list `k` (`outputScanP_snd`). `done` holds instances of `outputs` met
earlier in the scan, and `fail` pairs `(i, v)` for which `CanOutput` has failed earlier in the scan;
entries of both are passed over. Otherwise the instance is searched in `outputs` (and added to
`done` when it is there), and `CanOutput` is decided with the senders found in `L` instead of the log
(the pair is added to `fail` when it does not hold). `collectOutputs` passes the pending list `pendO`,
which holds the entries of the log in the instances in which the node has not output
(`PendOk.delivery`). -/
@[nospecialize] def outputScanP (L : List (ℕ × BrachaMsg)) :
    List RbcId → List (RbcId × ByteString) → List (ℕ × BrachaMsg) →
    BrachaNode × List (RbcId × ByteString) → List (ℕ × BrachaMsg) →
    (BrachaNode × List (RbcId × ByteString)) × List (ℕ × BrachaMsg)
  | _, _, k, p, [] => (p, k.reverse)
  | done, fail, k, p, e :: l =>
    match e.2 with
    | .init _ _ => outputScanP L done fail k p l
    | .echo i v | .ready i v =>
      if memId i done = true then outputScanP L done fail k p l
      else if memId i p.1.outputs = true then outputScanP L (i :: done) fail k p l
      else if memKey i v fail = true then outputScanP L done fail (e :: k) p l
      else if (deliveryOn L p.1 i v && memId i p.1.activated) = true then
        outputScanP L done fail k ({ p.1 with outputs := i :: p.1.outputs }, (i, v) :: p.2) l
      else outputScanP L done ((i, v) :: fail) (e :: k) p l

theorem outputScanP_fst (L : List (ℕ × BrachaMsg)) (done : List RbcId)
    (fail : List (RbcId × ByteString)) (acc : List (ℕ × BrachaMsg))
    (p : BrachaNode × List (RbcId × ByteString)) (l : List (ℕ × BrachaMsg))
    (hL : ∀ i v, i ∉ p.1.outputs → deliveryOn L p.1 i v = p.1.deliveryB i v)
    (hd : ∀ j ∈ done, j ∈ p.1.outputs) (hf : ∀ k ∈ fail, ¬ p.1.CanOutput k.1 k.2) :
    (outputScanP L done fail acc p l).1 = l.foldl outputStep p := by
  induction l generalizing done fail acc p with
  | nil => rfl
  | cons r l ih =>
    have key : ∀ i v, (if memId i done = true then outputScanP L done fail acc p l
        else if memId i p.1.outputs = true then outputScanP L (i :: done) fail acc p l
        else if memKey i v fail = true then outputScanP L done fail (r :: acc) p l
        else if (deliveryOn L p.1 i v && memId i p.1.activated) = true then
          outputScanP L done fail acc ({ p.1 with outputs := i :: p.1.outputs }, (i, v) :: p.2) l
        else outputScanP L done ((i, v) :: fail) (r :: acc) p l).1 =
        l.foldl outputStep (if p.1.CanOutput i v then
          ({ p.1 with outputs := i :: p.1.outputs }, (i, v) :: p.2) else p) := by
      intro i v
      have hcan : p.1.CanOutput i v ↔ (memId i p.1.outputs = false ∧
          (p.1.deliveryB i v && memId i p.1.activated) = true) := by
        rw [← canOutputB_iff, canOutputB, Bool.and_assoc, Bool.and_eq_true, Bool.not_eq_true']
      have hout : i ∈ p.1.outputs → ¬ p.1.CanOutput i v := fun h hc => hc.2.1 h
      by_cases h0 : memId i done = true
      · rw [ite_eq_left h0, ih done fail acc p hL hd hf,
          ite_eq_right (hout (hd i (by rwa [memId_eq, decide_eq_true_eq] at h0)))]
      rw [ite_eq_right h0]
      by_cases h1 : memId i p.1.outputs = true
      · rw [ite_eq_left h1, ih (i :: done) fail acc p hL (fun j hj => ?_) hf,
          ite_eq_right (hout (by rwa [memId_eq, decide_eq_true_eq] at h1))]
        rcases List.mem_cons.1 hj with rfl | hj
        · rwa [memId_eq, decide_eq_true_eq] at h1
        · exact hd j hj
      have hr : memId i p.1.outputs = false := by simpa using h1
      have hi : i ∉ p.1.outputs := by simpa [memId_eq] using h1
      rw [ite_eq_right h1, hL i v hi]
      by_cases h2 : memKey i v fail = true
      · rw [memKey_eq, decide_eq_true_eq] at h2
        rw [ite_eq_left (by rw [memKey_eq, decide_eq_true_eq]; exact h2), ih done fail _ p hL hd hf,
          ite_eq_right (hf _ h2)]
      rw [ite_eq_right h2]
      by_cases h3 : (p.1.deliveryB i v && memId i p.1.activated) = true
      · rw [ite_eq_left h3, ih done fail acc ({ p.1 with outputs := i :: p.1.outputs }, (i, v) :: p.2)
          (fun j w hj => hL j w fun h => hj (List.mem_cons_of_mem _ h))
          (fun j hj => List.mem_cons_of_mem _ (hd j hj))
          (fun k hk h' => hf k hk ⟨h'.1, fun ho => h'.2.1 (List.mem_cons_of_mem _ ho), h'.2.2⟩),
          ite_eq_left (hcan.2 ⟨hr, h3⟩)]
      · have hno : ¬ p.1.CanOutput i v := fun hc => h3 (hcan.1 hc).2
        rw [ite_eq_right h3, ite_eq_right hno]
        refine ih _ _ _ _ hL hd fun k hk => ?_
        rcases List.mem_cons.1 hk with rfl | hk
        · exact hno
        · exact hf k hk
    obtain ⟨src, m⟩ := r
    cases m with
    | init i v => rw [outputScanP, List.foldl_cons]; exact ih done fail acc p hL hd hf
    | echo i v | ready i v => rw [outputScanP, List.foldl_cons]; exact key i v

theorem outputScanP_frame (L : List (ℕ × BrachaMsg)) (done : List RbcId)
    (fail : List (RbcId × ByteString)) (acc : List (ℕ × BrachaMsg))
    (p : BrachaNode × List (RbcId × ByteString)) (l : List (ℕ × BrachaMsg)) :
    p.1.Frame (outputScanP L done fail acc p l).1.1 := by
  induction l generalizing done fail acc p with
  | nil => exact Frame.refl _
  | cons r l ih =>
    obtain ⟨src, m⟩ := r
    cases m with
    | init i v => rw [outputScanP]; exact ih _ _ _ _
    | echo i v | ready i v =>
      rw [outputScanP]
      dsimp only
      split_ifs
      · exact ih _ _ _ _
      · exact ih _ _ _ _
      · exact ih _ _ _ _
      · refine Frame.trans ?_ (ih _ _ _ _)
        exact ⟨rfl, rfl, rfl, rfl, List.Subset.refl _, List.Subset.refl _,
          List.subset_cons_self _ _⟩
      · exact ih _ _ _ _

theorem outputScanP_snd (L : List (ℕ × BrachaMsg)) (done : List RbcId)
    (fail : List (RbcId × ByteString)) (acc : List (ℕ × BrachaMsg))
    (p : BrachaNode × List (RbcId × ByteString)) (l : List (ℕ × BrachaMsg))
    (hd : ∀ j ∈ done, j ∈ p.1.outputs) :
    ∃ K, (outputScanP L done fail acc p l).2 = acc.reverse ++ K ∧
      Pruned (outputScanP L done fail acc p l).1.1.ResO l K := by
  induction l generalizing done fail acc p with
  | nil => exact ⟨[], by simp [outputScanP], .nil⟩
  | cons r l ih =>
    have keep : ∀ (done : List RbcId) (fail : List (RbcId × ByteString))
        (p : BrachaNode × List (RbcId × ByteString)), (∀ j ∈ done, j ∈ p.1.outputs) →
        ∃ K, (outputScanP L done fail (r :: acc) p l).2 = acc.reverse ++ K ∧
          Pruned (outputScanP L done fail (r :: acc) p l).1.1.ResO (r :: l) K := by
      intro done fail p hd
      obtain ⟨K, hK, hP⟩ := ih done fail (r :: acc) p hd
      exact ⟨r :: K, by simp [hK], .keep r hP⟩
    have skip : ∀ (done : List RbcId) (fail : List (RbcId × ByteString))
        (p : BrachaNode × List (RbcId × ByteString)), (∀ j ∈ done, j ∈ p.1.outputs) →
        (outputScanP L done fail acc p l).1.1.ResO r →
        ∃ K, (outputScanP L done fail acc p l).2 = acc.reverse ++ K ∧
          Pruned (outputScanP L done fail acc p l).1.1.ResO (r :: l) K := by
      intro done fail p hd hr
      obtain ⟨K, hK, hP⟩ := ih done fail acc p hd
      exact ⟨K, hK, .skip hr hP⟩
    obtain ⟨src, m⟩ := r
    cases m with
    | init i v => rw [outputScanP]; exact skip done fail p hd trivial
    | echo i v | ready i v =>
      rw [outputScanP]
      dsimp only
      split_ifs with h0 h1 h2 h3
      · exact skip done fail p hd ((outputScanP_frame L done fail acc p l).outputs
          (hd i (by rwa [memId_eq, decide_eq_true_eq] at h0)))
      · have hi : i ∈ p.1.outputs := by rwa [memId_eq, decide_eq_true_eq] at h1
        refine skip (i :: done) fail p (fun j hj => ?_)
          ((outputScanP_frame L (i :: done) fail acc p l).outputs hi)
        rcases List.mem_cons.1 hj with rfl | hj
        · exact hi
        · exact hd j hj
      · exact keep done fail p hd
      · exact skip done fail _ (fun j hj => List.mem_cons_of_mem _ (hd j hj))
          ((outputScanP_frame L done fail acc _ l).outputs List.mem_cons_self)
      · exact keep done ((i, v) :: fail) p hd

/-- What `outputScanP` does, whatever `L` is: it changes `outputs` only, and outputs in activated
instances in which the node has not output, each instance once. -/
theorem outputScanP_spec (b : BrachaNode) (L : List (ℕ × BrachaMsg)) (done : List RbcId)
    (fail : List (RbcId × ByteString)) (acc : List (ℕ × BrachaMsg))
    (p : BrachaNode × List (RbcId × ByteString)) (l : List (ℕ × BrachaMsg))
    (hX : p.1 = { b with outputs := p.2.map Prod.fst ++ b.outputs })
    (hA : ∀ o ∈ p.2, o.1 ∈ b.activated) (hN : (p.2.map Prod.fst).Nodup)
    (hF : ∀ o ∈ p.2, o.1 ∉ b.outputs) :
    (outputScanP L done fail acc p l).1.1 =
        { b with outputs := (outputScanP L done fail acc p l).1.2.map Prod.fst ++ b.outputs } ∧
      (∀ o ∈ (outputScanP L done fail acc p l).1.2, o.1 ∈ b.activated) ∧
      ((outputScanP L done fail acc p l).1.2.map Prod.fst).Nodup ∧
      ∀ o ∈ (outputScanP L done fail acc p l).1.2, o.1 ∉ b.outputs := by
  induction l generalizing done fail acc p with
  | nil => exact ⟨hX, hA, hN, hF⟩
  | cons r l ih =>
    obtain ⟨src, m⟩ := r
    cases m with
    | init i v => rw [outputScanP]; exact ih _ _ _ _ hX hA hN hF
    | echo i v | ready i v =>
      rw [outputScanP]
      dsimp only
      split_ifs with h0 h1 h2 h3
      · exact ih _ _ _ _ hX hA hN hF
      · exact ih _ _ _ _ hX hA hN hF
      · exact ih _ _ _ _ hX hA hN hF
      · have hi : i ∉ p.1.outputs := by simpa [memId_eq] using h1
        have ha : i ∈ p.1.activated := by
          simp only [Bool.and_eq_true, memId_eq, decide_eq_true_eq] at h3
          exact h3.2
        rw [hX] at hi ha
        simp only [List.mem_append, not_or] at hi
        refine ih _ _ _ _ (by rw [hX]; simp) ?_ ?_ ?_
        · intro o ho
          rcases List.mem_cons.1 ho with rfl | ho
          · exact ha
          · exact hA o ho
        · exact List.nodup_cons.2 ⟨hi.1, hN⟩
        · intro o ho
          rcases List.mem_cons.1 ho with rfl | ho
          · exact hi.2
          · exact hF o ho
      · exact ih _ _ _ _ hX hA hN hF

/-- Node `nid` activates the instances `acts`, broadcasts the values `bs` (see `broadcastStep`),
echoes the `Init` messages it has received, and sends `Ready` when allowed. Returns the new state
and the messages to send. The steps run over the pending lists, which are pruned, and the senders of
`Echo` and `Ready` are searched in the pending list `pendR` (`prepare_eq`, `PendOk.prepare`). -/
def prepare (b : BrachaNode) (nid : ℕ) (acts : List RbcId) (bs : List (ByteString × ByteString)) :
    BrachaNode × List BrachaMsg :=
  let p2 := bs.foldl (broadcastStep nid) ({ b with activated := acts ++ b.activated }, [])
  let r3 := echoScanP b.received p2 [] b.pendE
  let r4 := readyScanP b.pendR [] [] [] r3.1 b.pendR
  ({ r4.1.1 with pendE := r3.2, pendR := r4.2 }, r4.1.2)

/-- The node after the broadcasts and the echoes of `prepare` follows `b`. -/
theorem frame_prepare3 (b : BrachaNode) (nid : ℕ) (acts : List RbcId)
    (bs : List (ByteString × ByteString)) :
    b.Frame (b.pendE.foldl (echoStepIn b.received)
      (bs.foldl (broadcastStep nid) ({ b with activated := acts ++ b.activated }, []))).1 := by
  have f1 : b.Frame ({ b with activated := acts ++ b.activated } : BrachaNode) :=
    ⟨rfl, rfl, rfl, rfl, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
  have f2 := Frame.foldl (frame_broadcastStep nid) bs ({ b with activated := acts ++ b.activated }, [])
  have f3 := Frame.foldl (frame_echoStepIn b.received) b.pendE
    (bs.foldl (broadcastStep nid) ({ b with activated := acts ++ b.activated }, []))
  exact f1.trans (f2.trans f3)

/-- In the scan of `prepare`, the senders found in `pendR` are those found in the log. -/
theorem PendOk.prepare_hL {b : BrachaNode} (h : b.PendOk) (nid : ℕ) (acts : List RbcId)
    (bs : List (ByteString × ByteString)) (i : RbcId) (v : ByteString)
    (hi : i ∉ (b.pendE.foldl (echoStepIn b.received)
      (bs.foldl (broadcastStep nid) ({ b with activated := acts ++ b.activated }, []))).1.readied) :
    readyEvidenceOn b.pendR i v = (b.pendE.foldl (echoStepIn b.received)
      (bs.foldl (broadcastStep nid) ({ b with activated := acts ++ b.activated }, []))).1.readyEvidenceB
        i v := by
  have f := frame_prepare3 b nid acts bs
  rw [h.readyEvidence (fun hb => hi (f.readied hb)) v]
  simp only [readyEvidenceB, f.received]

theorem prepare_eq {b : BrachaNode} (h : b.PendOk) (nid : ℕ) (acts : List RbcId)
    (bs : List (ByteString × ByteString)) :
    b.prepare nid acts bs =
      let p2 := bs.foldl (broadcastStep nid) ({ b with activated := acts ++ b.activated }, [])
      let p3 := b.pendE.foldl (echoStepIn b.received) p2
      let p4 := b.pendR.foldl readyStep p3
      ({ p4.1 with
          pendE := (echoScanP b.received p2 [] b.pendE).2
          pendR := (readyScanP b.pendR [] [] [] p3 b.pendR).2 }, p4.2) := by
  simp only [prepare, echoScanP_fst]
  rw [readyScanP_fst _ [] [] [] _ _ (h.prepare_hL nid acts bs) (fun _ h => by simp at h)
    (fun _ h => by simp at h)]

/-- `prepare` keeps the pending lists right. -/
theorem PendOk.prepare {b : BrachaNode} (h : b.PendOk) (nid : ℕ) (acts : List RbcId)
    (bs : List (ByteString × ByteString)) : (b.prepare nid acts bs).1.PendOk := by
  have f4 := Frame.foldl frame_readyStep b.pendR
    (b.pendE.foldl (echoStepIn b.received)
      (bs.foldl (broadcastStep nid) ({ b with activated := acts ++ b.activated }, [])))
  have f := (frame_prepare3 b nid acts bs).trans f4
  have h4 := h.frame f
  obtain ⟨KE, hKE, hPE⟩ := echoScanP_snd b.received
    (bs.foldl (broadcastStep nid) ({ b with activated := acts ++ b.activated }, [])) [] b.pendE
  obtain ⟨KR, hKR, hPR⟩ := readyScanP_snd b.pendR [] [] []
    (b.pendE.foldl (echoStepIn b.received)
      (bs.foldl (broadcastStep nid) ({ b with activated := acts ++ b.activated }, []))) b.pendR
    (fun _ h => by simp at h)
  rw [echoScanP_fst] at hPE
  rw [readyScanP_fst _ [] [] [] _ _ (h.prepare_hL nid acts bs) (fun _ h => by simp at h)
    (fun _ h => by simp at h)] at hPR
  simp only [List.reverse_nil, List.nil_append] at hKE hKR
  rw [prepare_eq h]
  simp only [hKE, hKR]
  refine ⟨?_, ?_, h4.output⟩
  · have he := h4.echo
    rw [f.pendE] at he
    exact he.trans (hPE.mono fun e he => ResE.mono f4.echoed e he)
  · have hr := h4.ready
    rw [f.pendR] at hr
    exact hr.trans hPR

/-- The node outputs the values it can output. Returns the new state and the outputs. The step runs
over the pending list `pendO`, which is pruned, and the senders of `Ready` are searched in
it (`collectOutputs_eq`, `PendOk.collectOutputs`). -/
def collectOutputs (b : BrachaNode) : BrachaNode × List (RbcId × ByteString) :=
  let r := outputScanP b.pendO [] [] [] (b, []) b.pendO
  ({ r.1.1 with pendO := r.2 }, r.1.2)

/-- The pending entries of `pendO` that `collectOutputs` keeps. -/
def keepO (b : BrachaNode) : List (ℕ × BrachaMsg) :=
  (outputScanP b.pendO [] [] [] (b, []) b.pendO).2

theorem collectOutputs_eq {b : BrachaNode} (h : b.PendOk) :
    b.collectOutputs =
      ({ (b.pendO.foldl outputStep (b, [])).1 with pendO := b.keepO },
        (b.pendO.foldl outputStep (b, [])).2) := by
  simp only [collectOutputs, keepO]
  rw [outputScanP_fst b.pendO [] [] [] (b, []) b.pendO (fun i v hi => h.delivery hi v b)
    (fun _ h => by simp at h) (fun _ h => by simp at h)]

/-- `collectOutputs` keeps the pending lists right. -/
theorem PendOk.collectOutputs {b : BrachaNode} (h : b.PendOk) : b.collectOutputs.1.PendOk := by
  have f := Frame.foldl frame_outputStep b.pendO (b, [])
  have h1 := h.frame f
  obtain ⟨K, hK, hP⟩ := outputScanP_snd b.pendO [] [] [] (b, []) b.pendO
    (fun _ h => by simp at h)
  rw [outputScanP_fst b.pendO [] [] [] (b, []) b.pendO (fun i v hi => h.delivery hi v b)
    (fun _ h => by simp at h) (fun _ h => by simp at h)] at hP
  simp only [List.reverse_nil, List.nil_append] at hK
  rw [collectOutputs_eq h, keepO, hK]
  refine ⟨h1.echo, h1.ready, ?_⟩
  have ho := h1.output
  rw [f.pendO] at ho
  exact ho.trans hP

/-- Forget the auxiliary pending-list caches when comparing paper protocol states. -/
def erasePending (b : BrachaNode) : BrachaNode :=
  { b with pendE := [], pendR := [], pendO := [] }

/-- The original full-log prepare operation. -/
def prepareSpec (b : BrachaNode) (nid : ℕ) (acts : List RbcId)
    (bs : List (ByteString × ByteString)) : BrachaNode × List BrachaMsg :=
  let p2 := bs.foldl (broadcastStep nid) ({ b with activated := acts ++ b.activated }, [])
  let p3 := p2.1.received.foldl echoStep p2
  p3.1.received.foldl readyStep p3

/-- Pending scans preserve all paper state fields and the exact ordered outgoing message list. -/
theorem prepare_paper_eq {b : BrachaNode} (h : b.PendOk) (nid : ℕ) (acts : List RbcId)
    (bs : List (ByteString × ByteString)) :
    ((b.prepare nid acts bs).1.erasePending, (b.prepare nid acts bs).2) =
      ((b.prepareSpec nid acts bs).1.erasePending, (b.prepareSpec nid acts bs).2) := by
  have h2 := Frame.foldl (frame_broadcastStep nid) bs
    ({ b with activated := acts ++ b.activated }, [])
  have h3 := Frame.foldl frame_echoStep b.received
    (bs.foldl (broadcastStep nid) ({ b with activated := acts ++ b.activated }, []))
  rw [prepare_eq h]
  dsimp only
  rw [h.echo_fold _ h2.echoed,
    h.ready_fold _ (List.Subset.trans h2.readied h3.readied)]
  simp only [prepareSpec, h2.received, h3.received, erasePending]

/-- Pending scans preserve all paper state fields and the exact ordered Ready-only output list. -/
theorem collectOutputs_paper_eq {b : BrachaNode} (h : b.PendOk) :
    (b.collectOutputs.1.erasePending, b.collectOutputs.2) =
      ((b.received.foldl outputStep (b, [])).1.erasePending,
        (b.received.foldl outputStep (b, [])).2) := by
  rw [collectOutputs_eq h, h.output_fold (b, []) (List.Subset.refl _)]
  rfl

end Steps

end BrachaNode

/-! ### MVA implementations using reliable broadcast -/

section MVAImplWithRBC

variable [ConsensusInputConfig]

/-- An MVA implementation that may also use the reliable broadcast functionality: on top of the
handlers of `MvaImpl`, a node can activate instances, broadcast values in its own instances (each
`(tag, v)` broadcasts `v` in instance `(nid, tag)`), and handle the values delivered by the
functionality. -/
structure MvaImplWithRBC extends base : MvaImpl where
  rbcActivate : ℕ → NodeState → NodeState × List RbcId
  rbcBroadcast : ℕ → NodeState → NodeState × List (ByteString × ByteString)
  rbcHandleDeliver : ℕ → RbcId → ByteString → NodeState → NodeState
  /-- The node learns that the value of instance `i` is `v` (it may never deliver it). -/
  rbcHandlePeek : ℕ → RbcId → ByteString → NodeState → NodeState

namespace MvaImplWithRBC

variable (J : MvaImplWithRBC)

/-- The global state: the global state of the underlying `MvaImpl`, and the state of the reliable
broadcast functionality. -/
abbrev State := J.base.State × RbcState

def init : J.State := (J.base.init, RbcState.init)

/-- The local state of node `nid`. -/
abbrev node (st : J.State) (nid : ℕ) : J.NodeState := J.base.node st.1 nid

/-- Lift a step of the underlying implementation. -/
def lift (st : J.State) (st' : J.base.State) : J.State := (st', st.2)

def doRbcActivate (nid : ℕ) (st : J.State) : J.State :=
  let r := J.rbcActivate nid (J.node st nid)
  (J.base.setNode st.1 nid r.1, st.2.activateAll nid r.2)

def doRbcBroadcast (nid : ℕ) (st : J.State) : J.State :=
  let r := J.rbcBroadcast nid (J.node st nid)
  (J.base.setNode st.1 nid r.1, st.2.broadcastAll nid r.2)

/-- Node `nid` delivers the value `v` of instance `i`. -/
def doRbcDeliver (nid : ℕ) (i : RbcId) (v : ByteString) (st : J.State) : J.State :=
  (J.base.updateNode st.1 nid (J.rbcHandleDeliver nid i v), st.2.deliver nid i)

/-- Node `nid` learns that the value of instance `i` is `v`, without delivering it. -/
def doRbcPeek (nid : ℕ) (i : RbcId) (v : ByteString) (st : J.State) : J.State :=
  (J.base.updateNode st.1 nid (J.rbcHandlePeek nid i v), st.2)

/-- The reliable broadcast functionality takes an adversary-controlled step, with outcomes `D`. -/
def rbcAdversaryDist (D : Dist RbcState) (st : J.State) : Dist J.State :=
  D.map fun e => ((st.1, e.1), e.2)

theorem node_doRbcActivate (nid : ℕ) (st : J.State) (n : ℕ) :
    J.node (J.doRbcActivate nid st) n =
      if n = nid then (J.rbcActivate nid (J.node st nid)).1 else J.node st n :=
  J.base.node_setNode _ _ _ _

theorem node_doRbcBroadcast (nid : ℕ) (st : J.State) (n : ℕ) :
    J.node (J.doRbcBroadcast nid st) n =
      if n = nid then (J.rbcBroadcast nid (J.node st nid)).1 else J.node st n :=
  J.base.node_setNode _ _ _ _

theorem node_doRbcDeliver (nid : ℕ) (i : RbcId) (v : ByteString) (st : J.State) (n : ℕ) :
    J.node (J.doRbcDeliver nid i v st) n =
      if n = nid then J.rbcHandleDeliver nid i v (J.node st nid) else J.node st n :=
  J.base.node_updateNode _ _ _ _

theorem node_doRbcPeek (nid : ℕ) (i : RbcId) (v : ByteString) (st : J.State) (n : ℕ) :
    J.node (J.doRbcPeek nid i v st) n =
      if n = nid then J.rbcHandlePeek nid i v (J.node st nid) else J.node st n :=
  J.base.node_updateNode _ _ _ _

variable [ConsensusParticipant] [ConsensusParticipantIsByz] [AsksConfig]

/-- The local steps: those of the underlying implementation, and those involving the reliable
broadcast functionality. -/
inductive LocalProbStep : J.State → Dist J.State → Prop
  | base {st D} : J.base.LocalProbStep st.1 D →
      LocalProbStep st (D.map fun e => (J.lift st e.1, e.2))
  | rbcActivate {nid st} : nid ∈ participants → nodeIsByz nid = false →
      LocalProbStep st [(J.doRbcActivate nid st, 1)]
  | rbcBroadcast {nid st} : nid ∈ participants → nodeIsByz nid = false →
      LocalProbStep st [(J.doRbcBroadcast nid st, 1)]
  | rbcDeliver {nid i v st} : nid ∈ participants → nodeIsByz nid = false →
      (nid, i) ∈ st.2.activations → st.2.valueOf i = some v →
      LocalProbStep st [(J.doRbcDeliver nid i v st, 1)]
  | rbcPeek {nid i v st} : nid ∈ participants → nodeIsByz nid = false →
      st.2.valueOf i = some v →
      LocalProbStep st [(J.doRbcPeek nid i v st, 1)]
  | rbcAdversary {D st} : RbcProbLStep st.2 D → LocalProbStep st (J.rbcAdversaryDist D st)

def doAddValidVote (nid : ℕ) (v : ConsensusVal) (st : J.State) : J.State :=
  J.lift st (J.base.doAddValidVote nid v st.1)

def doPropose (nid : ℕ) (v : ConsensusVal) (st : J.State) : J.State :=
  J.lift st (J.base.doPropose nid v st.1)

def doReturn (nid : ℕ) (st : J.State) : J.State :=
  J.lift st (J.base.doReturn nid st.1)

inductive Step : J.State → J.State → Prop
  | addValidVote {nid v st} : nid ∈ participants → nodeIsByz nid = false →
      Step st (J.doAddValidVote nid v st)
  | propose {nid v st} : nid ∈ participants → nodeIsByz nid = false →
      Step st (J.doPropose nid v st)
  | «return» {nid v st} : nid ∈ participants → nodeIsByz nid = false →
      J.tryReturn nid (J.node st nid) = some v → Step st (J.doReturn nid st)
  | ofLocal {st D e} : J.LocalProbStep st D → e ∈ D → Step st e.1

def sem : Semantics J.State := ⟨J.init, J.Step⟩

inductive ProbStep : J.State → Dist J.State → Prop
  | addValidVote {nid v st} : nid ∈ participants → nodeIsByz nid = false →
      ProbStep st [(J.doAddValidVote nid v st, 1)]
  | propose {nid v st} : nid ∈ participants → nodeIsByz nid = false →
      ProbStep st [(J.doPropose nid v st, 1)]
  | «return» {nid v st} : nid ∈ participants → nodeIsByz nid = false →
      J.tryReturn nid (J.node st nid) = some v → ProbStep st [(J.doReturn nid st, 1)]
  | ofLocal {st D} : J.LocalProbStep st D → ProbStep st D

theorem localProbStep_valid {st : J.State} {D : Dist J.State} (h : J.LocalProbStep st D) :
    DistProbValid D := by
  cases h with
  | base h => exact dist_prob_valid_map_fst _ (J.base.localProbStep_valid h)
  | rbcAdversary h =>
    exact dist_prob_valid_map_fst (fun r => (st.1, r)) (rbcProbLSem.transition_valid _ _ h)
  | _ => exact dist_prob_valid_single _

def probSem : ProbSemantics J.sem where
  transition := J.ProbStep
  transition_valid st d h := by
    cases h with
    | addValidVote h1 h2 =>
      exact (single_transition_valid (sem := J.sem) (.addValidVote h1 h2)).1
    | propose h1 h2 => exact (single_transition_valid (sem := J.sem) (.propose h1 h2)).1
    | «return» h1 h2 h3 =>
      exact (single_transition_valid (sem := J.sem) (.return h1 h2 h3)).1
    | ofLocal h => exact J.localProbStep_valid h
  transition_reachable st d h := by
    cases h with
    | addValidVote h1 h2 =>
      exact (single_transition_valid (sem := J.sem) (.addValidVote h1 h2)).2
    | propose h1 h2 => exact (single_transition_valid (sem := J.sem) (.propose h1 h2)).2
    | «return» h1 h2 h3 =>
      exact (single_transition_valid (sem := J.sem) (.return h1 h2 h3)).2
    | ofLocal h => exact fun e he => Relation.ReflTransGen.single (Step.ofLocal h he)

end MvaImplWithRBC

variable [ConsensusParticipant] [ConsensusParticipantIsByz] [AsksConfig]

/-- A refinement relation from `J` to the MVA specification, with the same obligations as
`MvaRefinement`. -/
structure MvaWithRBCRefinement (J : MvaImplWithRBC) where
  refine : J.State → MvaState → Prop
  refine_init : refine J.init MvaState.init
  refine_add_valid_vote : ∀ nid v st st_mva,
    J.sem.ValidState st → mvaSem.ValidState st_mva → refine st st_mva →
    nid ∈ participants → nodeIsByz nid = false →
    refine (J.doAddValidVote nid v st) (st_mva.addValidVote nid v)
  refine_propose : ∀ nid v st st_mva,
    J.sem.ValidState st → mvaSem.ValidState st_mva → refine st st_mva →
    nid ∈ participants → nodeIsByz nid = false →
    refine (J.doPropose nid v st)
      (if nid ∈ st_mva.proposals.map Prod.fst then st_mva else st_mva.propose nid v)
  refine_local : ∀ st st_mva D,
    J.sem.ValidState st → mvaSem.ValidState st_mva → refine st st_mva →
    J.LocalProbStep st D → RefinesLocalSteps refine st_mva D
  refine_try_return : ∀ nid v st st_mva,
    J.sem.ValidState st → mvaSem.ValidState st_mva → refine st st_mva →
    nid ∈ participants → nodeIsByz nid = false → J.tryReturn nid (J.node st nid) = some v →
    st_mva.value = some v ∧ (nid, v) ∈ st_mva.validVotes ∧
      refine (J.doReturn nid st) (st_mva.addReturn nid)

end MVAImplWithRBC

/-! ### Implementing reliable broadcast with Bracha's algorithm -/

namespace MvaImplWithRBC

variable [ConsensusInputConfig] [ConsensusParticipant] [Byzantine.ConsensusCommittee]
variable (J : MvaImplWithRBC)

/-- A call of `J` to a functionality, on the combined node state. -/
def liftCall {α : Type} (call : ℕ → J.NodeState → J.NodeState × List α) (nid : ℕ)
    (s : J.NodeState × BrachaNode) : (J.NodeState × BrachaNode) × List α :=
  let r := call nid s.1
  ((r.1, s.2), r.2)

/-- The instances and values of the `Ready` messages among `ms`. -/
def readyPairs : List BrachaMsg → List (RbcId × ByteString)
  | [] => []
  | .ready i v :: ms => (i, v) :: readyPairs ms
  | _ :: ms => readyPairs ms

theorem mem_readyPairs {ms : List BrachaMsg} {o : RbcId × ByteString} (h : o ∈ readyPairs ms) :
    BrachaMsg.ready o.1 o.2 ∈ ms := by
  induction ms with
  | nil => cases h
  | cons m ms ih =>
    cases m with
    | ready i v =>
      rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)
    | init i v => exact List.mem_cons_of_mem _ (ih h)
    | echo i v => exact List.mem_cons_of_mem _ (ih h)

/-- What node `nid` does when it sends messages: it activates the instances that `J` asks to
activate, broadcasts the values that `J` asks to broadcast, runs Bracha's algorithm
(`BrachaNode.prepare`), hands the values it can output to `J` (`BrachaNode.collectOutputs`), and
finally sends the messages of `J` and of Bracha's algorithm. -/
def brachaSend (nid : ℕ) (s : J.NodeState × BrachaNode) :
    (J.NodeState × BrachaNode) × List ByteString :=
  let r1 := J.rbcActivate nid s.1
  let r2 := J.rbcBroadcast nid r1.1
  let p := s.2.prepare nid r1.2 r2.2
  let o := p.1.collectOutputs
  let r3 := J.send nid (o.2.foldl (fun s o => J.rbcHandleDeliver nid o.1 o.2 s)
    ((readyPairs p.2).foldl (fun s o => J.rbcHandlePeek nid o.1 o.2 s) r2.1))
  ((r3.1, o.1), r3.2.map protoFrame ++ p.2.map rbcFrame)

/-- Deliver a message: messages of Bracha's algorithm are recorded, others are passed to `J`. -/
def brachaHandleMsg (nid : ℕ) (msg : Message) (s : J.NodeState × BrachaNode) :
    J.NodeState × BrachaNode :=
  match rbcPayload msg.2, protoPayload msg.2 with
  | some m, _ => (s.1, s.2.receive msg.1 m)
  | none, some q => (J.handleMsg nid (msg.1, q) s.1, s.2)
  | none, none => s

/-- The implementation of MVA obtained by implementing reliable broadcast with Bracha's
algorithm. -/
@[reducible] def withBracha : MvaImpl where
  NodeState := J.NodeState × BrachaNode
  nodeInit nid := (J.nodeInit nid, BrachaNode.init)
  addValidVote nid v s := (J.addValidVote nid v s.1, s.2)
  propose nid v s := (J.propose nid v s.1, s.2)
  handleMsg := J.brachaHandleMsg
  localStep nid s := (J.localStep nid s.1).map fun e => ((e.1, s.2), e.2)
  localStep_valid nid s := dist_prob_valid_map_fst (fun s1 => (s1, s.2)) (J.localStep_valid nid s.1)
  send := J.brachaSend
  asksActivate := J.liftCall J.asksActivate
  asksDeal := J.liftCall J.asksDeal
  asksReconstruct := J.liftCall J.asksReconstruct
  asksCallEval := J.liftCall J.asksCallEval
  crhCallEval := J.liftCall J.crhCallEval
  asksHandleDelivDeal nid d s := (J.asksHandleDelivDeal nid d s.1, s.2)
  asksHandleDelivEval nid e v s := (J.asksHandleDelivEval nid e v s.1, s.2)
  crhHandleDelivEval nid str h s := (J.crhHandleDelivEval nid str h s.1, s.2)
  tryReturn nid s := J.tryReturn nid s.1
  markReturned nid s := (J.markReturned nid s.1, s.2)

end MvaImplWithRBC

/-! ### Correctness of Bracha's algorithm -/

namespace RbcState

theorem mem_activateAll (st : RbcState) (nid : ℕ) (is : List RbcId) (x : ℕ × RbcId) :
    x ∈ (st.activateAll nid is).activations ↔ (x.1 = nid ∧ x.2 ∈ is) ∨ x ∈ st.activations := by
  induction is generalizing st with
  | nil => simp [activateAll]
  | cons i is ih =>
    simp only [activateAll, List.foldl_cons] at ih ⊢
    rw [ih]
    obtain ⟨a, c⟩ := x
    simp only [activate, List.mem_cons, Prod.mk.injEq]
    tauto

theorem inputs_activateAll (st : RbcState) (nid : ℕ) (is : List RbcId) :
    (st.activateAll nid is).inputs = st.inputs := by
  induction is generalizing st with
  | nil => rfl
  | cons i is ih => exact ih _

theorem delivs_activateAll (st : RbcState) (nid : ℕ) (is : List RbcId) :
    (st.activateAll nid is).delivs = st.delivs := by
  induction is generalizing st with
  | nil => rfl
  | cons i is ih => exact ih _

theorem delivs_broadcastAll (st : RbcState) (nid : ℕ) (bs : List (ByteString × ByteString)) :
    (st.broadcastAll nid bs).delivs = st.delivs := by
  induction bs generalizing st with
  | nil => rfl
  | cons b bs ih =>
    simp only [broadcastAll, List.foldl_cons] at ih ⊢
    rw [ih]
    split_ifs <;> rfl

end RbcState

section BrachaProof

open Byzantine

variable [ConsensusParticipant] [ConsensusNodeAssump] [ConsensusCommittee]

private theorem quorum_overlap_honest [ConsensusAssump] {q q' : List ℕ} (h : IsQuorum q)
    (h' : IsQuorum q') :
    ∃ n ∈ q, n ∈ q' ∧ nodeIsByz n = false := by
  obtain ⟨n, h1, h2, h3⟩ := quorum_overlap_exists_honest h h'
  exact ⟨n, h1, h2, (node_is_byz_false n).2 h3⟩

private theorem weak_quorum_honest [ConsensusAssump] {q : List ℕ} (h : IsWeakQuorum q) :
    ∃ n ∈ q, nodeIsByz n = false := by
  obtain ⟨n, h1, h2⟩ := weak_quorum_exists_honest h
  exact ⟨n, h1, (node_is_byz_false n).2 h2⟩

namespace BrachaNode

/-- `b'` extends `b`. -/
structure Le (b b' : BrachaNode) : Prop where
  received : b.received ⊆ b'.received
  sentMsgs : b.sentMsgs ⊆ b'.sentMsgs
  echoed : b.echoed ⊆ b'.echoed
  inputs : ∀ i v, b.inputs.lookup i = some v → b'.inputs.lookup i = some v

omit [ConsensusParticipant] [ConsensusNodeAssump] [ConsensusCommittee] in
theorem Le.refl (b : BrachaNode) : b.Le b :=
  ⟨List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, fun _ _ h => h⟩

/-- Why honest node `n` may have sent `m`, given the node states `B`. -/
def Justified (B : ℕ → BrachaNode) (n : ℕ) : BrachaMsg → Prop
  | .init i v => i.1 = n ∧ (B n).inputs.lookup i = some v
  | .echo i v => (i.1, .init i v) ∈ (B n).received ∧ i ∈ (B n).echoed ∧
      ∀ v', .echo i v' ∈ (B n).sentMsgs → v' = v
  | .ready i v => ∃ q, IsQuorum q ∧ ∀ n' ∈ q, nodeIsByz n' = false → .echo i v ∈ (B n').sentMsgs

/-- The invariant of Bracha's algorithm, on the node states `B`: the messages received by honest
nodes from honest nodes have been sent, and the messages sent by honest nodes are justified. -/
structure Inv (B : ℕ → BrachaNode) : Prop where
  recv : ∀ n s m, nodeIsByz n = false → (s, m) ∈ (B n).received →
    s ∈ participants ∧ (nodeIsByz s = false → m ∈ (B s).sentMsgs)
  sent : ∀ n m, nodeIsByz n = false → m ∈ (B n).sentMsgs → Justified B n m

theorem inv_init : Inv fun _ => init :=
  ⟨fun _ _ _ _ h => by simp [init] at h, fun _ _ _ h => by simp [init] at h⟩

/-- Updating the state of node `n` preserves the invariant, if the new messages received come from
participants and have been sent if their sender is honest, and if the new messages sent are
justified. -/
theorem Inv.update {B : ℕ → BrachaNode} {n : ℕ} {b' : BrachaNode} (hinv : Inv B)
    (hle : (B n).Le b')
    (hrecv : ∀ s m, (s, m) ∈ b'.received → (s, m) ∉ (B n).received →
      s ∈ participants ∧ (nodeIsByz s = false → m ∈ (Function.update B n b' s).sentMsgs))
    (hsent : ∀ m ∈ b'.sentMsgs, m ∉ (B n).sentMsgs → Justified (Function.update B n b') n m) :
    Inv (Function.update B n b') := by
  have hmono : ∀ k, (B k).Le (Function.update B n b' k) := by
    intro k
    by_cases hk : k = n
    · subst hk
      simpa using hle
    · simpa [Function.update_of_ne hk] using Le.refl (B k)
  constructor
  · intro n' s m hn' hm
    have hold : (s, m) ∈ (B n').received → s ∈ participants ∧
        (nodeIsByz s = false → m ∈ (Function.update B n b' s).sentMsgs) := fun hm => by
      obtain ⟨h1, h2⟩ := hinv.recv n' s m hn' hm
      exact ⟨h1, fun hs => (hmono s).sentMsgs (h2 hs)⟩
    by_cases hk : n' = n
    · subst hk
      rw [Function.update_self] at hm
      by_cases h : (s, m) ∈ (B n').received
      · exact hold h
      · exact hrecv s m hm h
    · rw [Function.update_of_ne hk] at hm
      exact hold hm
  · intro n' m hn' hm
    by_cases hk : n' = n
    · subst hk
      have hm' := hm
      rw [Function.update_self] at hm'
      by_cases hold : m ∈ (B n').sentMsgs
      · have hj := hinv.sent n' m hn' hold
        cases m with
        | init i v => exact ⟨hj.1, by simpa using hle.inputs _ _ hj.2⟩
        | echo i v =>
          refine ⟨by simpa using hle.received hj.1, by simpa using hle.echoed hj.2.1, ?_⟩
          intro v' hv'
          rw [Function.update_self] at hv'
          by_cases hv'old : BrachaMsg.echo i v' ∈ (B n').sentMsgs
          · exact hj.2.2 v' hv'old
          · have := (hsent _ hv' hv'old).2.2 v (by simpa using hle.sentMsgs hold)
            exact this.symm
        | ready i v =>
          obtain ⟨q, hq, hecho⟩ := hj
          exact ⟨q, hq, fun k hk hkb => (hmono k).sentMsgs (hecho k hk hkb)⟩
      · exact hsent m hm' hold
    · rw [Function.update_of_ne hk] at hm
      have hj := hinv.sent n' m hn' hm
      cases m with
      | init i v => simpa [Justified, Function.update_of_ne hk] using hj
      | echo i v => simpa [Justified, Function.update_of_ne hk] using hj
      | ready i v =>
        obtain ⟨q, hq, hecho⟩ := hj
        exact ⟨q, hq, fun k hk hkb => (hmono k).sentMsgs (hecho k hk hkb)⟩

/-- Agreement: honest nodes only send `Ready` for a single value per instance. -/
theorem Inv.ready_agree [ConsensusAssump] {B : ℕ → BrachaNode} (hinv : Inv B) {n n' : ℕ} {i : RbcId}
    {v v' : ByteString} (hn : nodeIsByz n = false) (hn' : nodeIsByz n' = false)
    (h : .ready i v ∈ (B n).sentMsgs) (h' : .ready i v' ∈ (B n').sentMsgs) : v = v' := by
  obtain ⟨q, hq, he⟩ := hinv.sent n _ hn h
  obtain ⟨q', hq', he'⟩ := hinv.sent n' _ hn' h'
  obtain ⟨k, hk, hk', hkb⟩ := quorum_overlap_honest hq hq'
  exact ((hinv.sent k _ hkb (he k hk hkb)).2.2 v' (he' k hk' hkb)).symm

/-- Validity: if an honest node sends `Ready(i, v)`, then the sender of `i` is a participant, and
if it is honest, it has broadcast `v`. -/
theorem Inv.ready_valid [ConsensusAssump] {B : ℕ → BrachaNode} (hinv : Inv B) {n : ℕ} {i : RbcId}
    {v : ByteString} (hn : nodeIsByz n = false) (h : .ready i v ∈ (B n).sentMsgs) :
    i.1 ∈ participants ∧ (nodeIsByz i.1 = false → (B i.1).inputs.lookup i = some v) := by
  obtain ⟨q, hq, he⟩ := hinv.sent n _ hn h
  obtain ⟨k, hk, -, hkb⟩ := quorum_overlap_honest hq hq
  have hinit := (hinv.sent k _ hkb (he k hk hkb)).1
  obtain ⟨h1, h2⟩ := hinv.recv k _ _ hkb hinit
  exact ⟨h1, fun hs => (hinv.sent _ _ hs (h2 hs)).2⟩

/-- If an honest node has received `Ready(i, v)` from a weak quorum, then some honest node has sent
`Ready(i, v)`. -/
theorem Inv.ready_of_readiers [ConsensusAssump] {B : ℕ → BrachaNode} (hinv : Inv B) {n : ℕ}
    {i : RbcId} {v : ByteString} (hn : nodeIsByz n = false)
    (h : IsWeakQuorum ((B n).readiers i v)) :
    ∃ k, nodeIsByz k = false ∧ .ready i v ∈ (B k).sentMsgs := by
  obtain ⟨k, hk, hkb⟩ := weak_quorum_honest h
  exact ⟨k, hkb, (hinv.recv n _ _ hn (by simpa using (List.mem_filter.1 hk).2)).2 hkb⟩

/-- The honest members of a quorum have sent `Echo(i, v)`: the justification of `Ready(i, v)`, and
what the all-`Echo` fast path of delivery guarantees. -/
def EchoQ (B : ℕ → BrachaNode) (i : RbcId) (v : ByteString) : Prop :=
  ∃ q, IsQuorum q ∧ ∀ n' ∈ q, nodeIsByz n' = false → .echo i v ∈ (B n').sentMsgs

omit [ConsensusParticipant] in
theorem EchoQ.mono {B B' : ℕ → BrachaNode} {i : RbcId} {v : ByteString}
    (h : EchoQ B i v) (hB : ∀ k, (B k).sentMsgs ⊆ (B' k).sentMsgs) : EchoQ B' i v := by
  obtain ⟨q, hq, he⟩ := h
  exact ⟨q, hq, fun k hk hkb => hB k (he k hk hkb)⟩

theorem Inv.echoQ_of_ready {B : ℕ → BrachaNode} (hinv : Inv B) {n : ℕ} {i : RbcId}
    {v : ByteString} (hn : nodeIsByz n = false) (h : .ready i v ∈ (B n).sentMsgs) :
    EchoQ B i v :=
  hinv.sent n _ hn h

/-- Agreement of `EchoQ`: honest nodes echo a single value per instance. -/
theorem Inv.echoQ_agree [ConsensusAssump] {B : ℕ → BrachaNode} (hinv : Inv B) {i : RbcId}
    {v v' : ByteString} (h : EchoQ B i v) (h' : EchoQ B i v') : v = v' := by
  obtain ⟨q, hq, he⟩ := h
  obtain ⟨q', hq', he'⟩ := h'
  obtain ⟨k, hk, hk', hkb⟩ := quorum_overlap_honest hq hq'
  exact ((hinv.sent k _ hkb (he k hk hkb)).2.2 v' (he' k hk' hkb)).symm

/-- Validity of `EchoQ`: the sender of `i` is a participant, and if it is honest, it has broadcast
`v`. -/
theorem Inv.echoQ_valid [ConsensusAssump] {B : ℕ → BrachaNode} (hinv : Inv B) {i : RbcId}
    {v : ByteString} (h : EchoQ B i v) :
    i.1 ∈ participants ∧ (nodeIsByz i.1 = false → (B i.1).inputs.lookup i = some v) := by
  obtain ⟨q, hq, he⟩ := h
  obtain ⟨k, hk, -, hkb⟩ := quorum_overlap_honest hq hq
  have hinit := (hinv.sent k _ hkb (he k hk hkb)).1
  obtain ⟨h1, h2⟩ := hinv.recv k _ _ hkb hinit
  exact ⟨h1, fun hs => (hinv.sent _ _ hs (h2 hs)).2⟩

/-- The participants form a quorum. -/
theorem participants_isQuorum [ConsensusAssump] : IsQuorum participants := by
  obtain ⟨q, hq, -⟩ := ConsensusAssump.committee_live (self := ‹_›)
  exact ⟨q, hq, fun k hk => ConsensusAssump.committee_valid q hq k hk⟩

/-- The delivery evidence of an honest node (a `Ready` quorum, or `Echo` from every participant)
gives `EchoQ`. -/
theorem Inv.echoQ_of_delivery [ConsensusAssump] {B : ℕ → BrachaNode} (hinv : Inv B) {n : ℕ}
    {i : RbcId} {v : ByteString} (hn : nodeIsByz n = false) (h : (B n).DeliveryEvidence i v) :
    EchoQ B i v := by
  rcases h with hq | he
  · obtain ⟨k, hk, hr⟩ := hinv.ready_of_readiers hn (quorum_is_weak_quorum hq)
    exact hinv.echoQ_of_ready hk hr
  · exact ⟨participants, participants_isQuorum, fun k hk hkb =>
      (hinv.recv n _ _ hn (he k hk)).2 hkb⟩

end BrachaNode

open BrachaNode in
/-- The relation between the Bracha states of the nodes `B`, the messages `sent` sent in
`withBracha`, the messages `sentJ` sent in `J`, and the state `rbc` of the reliable broadcast
functionality:
* the invariant of Bracha's algorithm holds;
* protocol messages have been sent in `J`, and all messages have been sent by participants;
* the Bracha messages sent by honest nodes have been recorded by them;
* activations agree;
* the value of an instance of an honest sender is the value it has broadcast, and the value of an
  instance of a byzantine sender has been echoed by the honest members of a quorum (`EchoQ`). -/
structure BrachaSim (B : ℕ → BrachaNode) (sent sentJ : List Message) (rbc : RbcState) : Prop where
  inv : Inv B
  proto : ∀ s p q, (s, p) ∈ sent → protoPayload p = some q → (s, q) ∈ sentJ
  part : ∀ s p, (s, p) ∈ sent → s ∈ participants
  rbcMsg : ∀ s p m, (s, p) ∈ sent → nodeIsByz s = false → rbcPayload p = some m →
    m ∈ (B s).sentMsgs
  act : ∀ n i, nodeIsByz n = false → ((n, i) ∈ rbc.activations ↔ i ∈ (B n).activated)
  valHonest : ∀ i, nodeIsByz i.1 = false → rbc.valueOf i = (B i.1).inputs.lookup i
  valByz : ∀ i v, nodeIsByz i.1 = true → rbc.valueOf i = some v → EchoQ B i v

namespace BrachaSim

open BrachaNode

variable {B : ℕ → BrachaNode} {sent sentJ : List Message} {rbc : RbcState} {n : ℕ}

theorem init : BrachaSim (fun _ => BrachaNode.init) [] [] RbcState.init where
  inv := inv_init
  proto := by simp
  part := by simp
  rbcMsg := by simp
  act := by simp [RbcState.init, BrachaNode.init]
  valHonest := by simp [RbcState.init, RbcState.valueOf, BrachaNode.init]
  valByz := by simp [RbcState.init, RbcState.valueOf]

omit [ConsensusParticipant] [ConsensusNodeAssump] [ConsensusCommittee] in
theorem le_update {b' : BrachaNode} (hle : (B n).Le b') (k : ℕ) :
    (B k).Le (Function.update B n b' k) := by
  by_cases hk : k = n
  · subst hk
    simpa using hle
  · simpa [Function.update_of_ne hk] using Le.refl (B k)

/-- Extending the state of node `n` without changing its activations and inputs. -/
theorem update {b' : BrachaNode} (h : BrachaSim B sent sentJ rbc)
    (hinv : Inv (Function.update B n b')) (hle : (B n).Le b')
    (hact : b'.activated = (B n).activated)
    (hin : b'.inputs = (B n).inputs) : BrachaSim (Function.update B n b') sent sentJ rbc where
  inv := hinv
  proto := h.proto
  part := h.part
  rbcMsg s p m hs hsb hm := (le_update hle s).sentMsgs (h.rbcMsg s p m hs hsb hm)
  act k i hk := by
    by_cases hkn : k = n
    · subst hkn
      simpa [hact] using h.act k i hk
    · simpa [Function.update_of_ne hkn] using h.act k i hk
  valHonest i hi := by
    by_cases hkn : i.1 = n
    · rw [h.valHonest i hi, hkn]
      simp [hin]
    · simpa [Function.update_of_ne hkn] using h.valHonest i hi
  valByz i v hi hv := by
    exact (h.valByz i v hi hv).mono fun k => (le_update hle k).sentMsgs

/-- Changing only the outputs of node `n`. -/
theorem update_outputs (h : BrachaSim B sent sentJ rbc) (X : List RbcId) :
    BrachaSim (Function.update B n { B n with outputs := X }) sent sentJ rbc := by
  have hle : (B n).Le { B n with outputs := X } :=
    ⟨List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, fun _ _ h => h⟩
  exact h.update (h.inv.update hle (fun _ _ h1 h2 => absurd h1 h2) (fun _ h1 h2 => absurd h1 h2))
    hle rfl rfl

/-- Changing only fields of node `n` that the relation does not read (such as `readied`, `outputs`
and the pending lists). -/
theorem update_rest {b b' : BrachaNode} (h : BrachaSim (Function.update B n b) sent sentJ rbc)
    (hact : b'.activated = b.activated) (hin : b'.inputs = b.inputs)
    (hrec : b'.received = b.received) (hsent : b'.sentMsgs = b.sentMsgs)
    (hecho : b'.echoed = b.echoed) : BrachaSim (Function.update B n b') sent sentJ rbc := by
  have hb : Function.update B n b n = b := by simp
  have hle : (Function.update B n b n).Le b' := by
    rw [hb]
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun i v hv => ?_⟩
    · rw [hrec]; exact hx
    · rw [hsent]; exact hx
    · rw [hecho]; exact hx
    · rw [hin]; exact hv
  have hinv := h.inv.update hle
    (fun s m h1 h2 => absurd (by rw [hb, ← hrec]; exact h1) h2)
    (fun m h1 h2 => absurd (by rw [hb, ← hsent]; exact h1) h2)
  have h' := h.update hinv hle (by rw [hb]; exact hact) (by rw [hb]; exact hin)
  rwa [Function.update_idem] at h'

theorem sentJ_mono {sentJ' : List Message} (h : BrachaSim B sent sentJ rbc) (h' : sentJ ⊆ sentJ') :
    BrachaSim B sent sentJ' rbc :=
  { h with proto := fun s p q hs hq => h' (h.proto s p q hs hq) }

/-- Node `n` receives `m` from `src`. -/
theorem receive {src : ℕ} {p : ByteString} {m : BrachaMsg} (h : BrachaSim B sent sentJ rbc)
    (hsent : (src, p) ∈ sent) (hm : rbcPayload p = some m) :
    BrachaSim (Function.update B n ((B n).receive src m)) sent sentJ rbc := by
  have hle : (B n).Le ((B n).receive src m) :=
    ⟨List.subset_cons_self _ _, List.Subset.refl _, List.Subset.refl _, fun _ _ h => h⟩
  refine h.update (h.inv.update hle ?_ (fun _ h1 h2 => absurd h1 h2)) hle rfl rfl
  intro s m' hr hnr
  rcases List.mem_cons.1 hr with he | hr
  · cases he
    refine ⟨h.part _ _ hsent, fun hs => (le_update hle _).sentMsgs (h.rbcMsg _ _ _ hsent hs hm)⟩
  · exact absurd hr hnr

/-- Node `n` activates the instances `acts`. -/
theorem activate (h : BrachaSim B sent sentJ rbc) (hn : nodeIsByz n = false) (acts : List RbcId) :
    BrachaSim (Function.update B n { B n with activated := acts ++ (B n).activated }) sent sentJ
      (rbc.activateAll n acts) := by
  have hle : (B n).Le { B n with activated := acts ++ (B n).activated } :=
    ⟨List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, fun _ _ h => h⟩
  refine ⟨h.inv.update hle (fun _ _ h1 h2 => absurd h1 h2) (fun _ h1 h2 => absurd h1 h2),
    h.proto, h.part, fun s p m hs hsb hm => (le_update hle s).sentMsgs (h.rbcMsg s p m hs hsb hm),
    ?_, ?_, ?_⟩
  · intro k i hk
    rw [RbcState.mem_activateAll, h.act k i hk]
    by_cases hkn : k = n
    · subst hkn
      simp
    · simp [hkn]
  · intro i hi
    rw [RbcState.valueOf, RbcState.inputs_activateAll, ← RbcState.valueOf, h.valHonest i hi]
    by_cases hkn : i.1 = n
    · rw [hkn]
      simp
    · simp [Function.update_of_ne hkn]
  · intro i v hi hv
    rw [RbcState.valueOf, RbcState.inputs_activateAll, ← RbcState.valueOf] at hv
    exact (h.valByz i v hi hv).mono fun k => (le_update hle k).sentMsgs

/-- Node `n` broadcasts `b.2` in its instance `(n, b.1)`, if allowed. -/
theorem broadcastStep {p : BrachaNode × List BrachaMsg}
    (h : BrachaSim (Function.update B n p.1) sent sentJ rbc) (hn : nodeIsByz n = false)
    (hout : ∀ m ∈ p.2, m ∈ p.1.sentMsgs) (b : ByteString × ByteString) :
    BrachaSim (Function.update B n (BrachaNode.broadcastStep n p b).1) sent sentJ
      (if (n, (n, b.1)) ∈ rbc.activations ∧ rbc.valueOf (n, b.1) = none then
        rbc.broadcast (n, b.1) b.2 else rbc) ∧
    ∀ m ∈ (BrachaNode.broadcastStep n p b).2, m ∈ (BrachaNode.broadcastStep n p b).1.sentMsgs := by
  have hc : ((n, (n, b.1)) ∈ rbc.activations ∧ rbc.valueOf (n, b.1) = none) ↔
      ((n, b.1) ∈ p.1.activated ∧ p.1.inputs.lookup (n, b.1) = none) := by
    rw [h.act n _ hn, h.valHonest _ hn]
    simp
  by_cases hcond : (n, b.1) ∈ p.1.activated ∧ p.1.inputs.lookup (n, b.1) = none
  · rw [ite_eq_left (hc.2 hcond)]
    simp only [BrachaNode.broadcastStep, ite_eq_left hcond]
    set b' : BrachaNode := { p.1 with
      inputs := p.1.inputs.insert (n, b.1) b.2
      sentMsgs := .init (n, b.1) b.2 :: p.1.sentMsgs }
    have hle : (Function.update B n p.1 n).Le b' := by
      rw [Function.update_self]
      refine ⟨List.Subset.refl _, List.subset_cons_self _ _, List.Subset.refl _, fun i v hi => ?_⟩
      have : i ≠ (n, b.1) := by
        rintro rfl
        rw [hcond.2] at hi
        cases hi
      simp [b', Finmap.lookup_insert_of_ne _ this, hi]
    have hinv := h.inv.update hle (fun _ _ h1 h2 => absurd h1 (by simpa using h2)) (by
      intro m hm hold
      rw [Function.update_self] at hold
      rcases List.mem_cons.1 hm with rfl | hm
      · simp [Justified, b']
      · exact absurd hm hold)
    rw [Function.update_idem] at hinv
    have hmono : ∀ k, (Function.update B n p.1 k).Le (Function.update B n b' k) := fun k => by
      have := le_update hle k
      rwa [Function.update_idem] at this
    refine ⟨⟨hinv, h.proto, h.part,
      fun s q m hs hsb hm => (hmono s).sentMsgs (h.rbcMsg s q m hs hsb hm), ?_, ?_, ?_⟩, ?_⟩
    · intro k i hk
      rw [show (rbc.broadcast (n, b.1) b.2).activations = rbc.activations from rfl, h.act k i hk]
      by_cases hkn : k = n
      · subst hkn
        simp [b']
      · simp [Function.update_of_ne hkn]
    · intro i hi
      rw [RbcState.valueOf_broadcast]
      split_ifs with hieq
      · subst hieq
        simp [b']
      · rw [h.valHonest i hi]
        by_cases hkn : i.1 = n
        · rw [hkn]
          simp [b', Finmap.lookup_insert_of_ne _ hieq]
        · simp [Function.update_of_ne hkn]
    · intro i v hi hv
      have hieq : i ≠ (n, b.1) := by
        rintro rfl
        rw [hn] at hi
        cases hi
      rw [RbcState.valueOf_broadcast, ite_eq_right hieq] at hv
      exact (h.valByz i v hi hv).mono fun k => (hmono k).sentMsgs
    · intro m hm
      rcases List.mem_cons.1 hm with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hout m hm)
  · rw [ite_eq_right (mt hc.1 hcond)]
    simp only [BrachaNode.broadcastStep, ite_eq_right hcond]
    exact ⟨h, hout⟩

theorem broadcastFold (hn : nodeIsByz n = false) (bs : List (ByteString × ByteString)) :
    ∀ (p : BrachaNode × List BrachaMsg) (rbc : RbcState),
    BrachaSim (Function.update B n p.1) sent sentJ rbc → (∀ m ∈ p.2, m ∈ p.1.sentMsgs) →
    BrachaSim (Function.update B n (bs.foldl (BrachaNode.broadcastStep n) p).1) sent sentJ
      (rbc.broadcastAll n bs) ∧
    ∀ m ∈ (bs.foldl (BrachaNode.broadcastStep n) p).2,
      m ∈ (bs.foldl (BrachaNode.broadcastStep n) p).1.sentMsgs := by
  induction bs with
  | nil => exact fun p rbc h hout => ⟨h, hout⟩
  | cons b bs ih =>
    intro p rbc h hout
    obtain ⟨h1, h2⟩ := broadcastStep h hn hout b
    exact ih _ _ h1 h2

/-- Node `n` echoes the received `Init` message `r`, if allowed. -/
theorem echoStep {p : BrachaNode × List BrachaMsg}
    (h : BrachaSim (Function.update B n p.1) sent sentJ rbc) (hn : nodeIsByz n = false)
    (hout : ∀ m ∈ p.2, m ∈ p.1.sentMsgs) {r : ℕ × BrachaMsg} (hr : r ∈ p.1.received) :
    BrachaSim (Function.update B n (BrachaNode.echoStep p r).1) sent sentJ rbc ∧
    (∀ m ∈ (BrachaNode.echoStep p r).2, m ∈ (BrachaNode.echoStep p r).1.sentMsgs) ∧
    (BrachaNode.echoStep p r).1.received = p.1.received := by
  obtain ⟨src, m⟩ := r
  cases m with
  | echo => exact ⟨h, hout, rfl⟩
  | ready => exact ⟨h, hout, rfl⟩
  | init i v =>
    by_cases hcond : src = i.1 ∧ i ∈ p.1.activated ∧ i ∉ p.1.echoed
    · rw [show BrachaNode.echoStep p (src, .init i v) =
          ({ p.1 with echoed := i :: p.1.echoed, sentMsgs := .echo i v :: p.1.sentMsgs },
            .echo i v :: p.2) from ite_eq_left hcond]
      set b' : BrachaNode :=
        { p.1 with echoed := i :: p.1.echoed, sentMsgs := .echo i v :: p.1.sentMsgs }
      have hle : (Function.update B n p.1 n).Le b' := by
        rw [Function.update_self]
        exact ⟨List.Subset.refl _, List.subset_cons_self _ _, List.subset_cons_self _ _,
          fun _ _ h => h⟩
      have hinv := h.inv.update hle (fun _ _ h1 h2 => absurd h1 (by simpa using h2)) (by
        intro m hm hold
        rw [Function.update_self] at hold
        rcases List.mem_cons.1 hm with rfl | hm
        · refine ⟨by simpa [b', ← hcond.1] using hr, by simp [b'], fun v' hv' => ?_⟩
          simp only [Function.update_self, b', List.mem_cons, BrachaMsg.echo.injEq,
            true_and] at hv'
          rcases hv' with hv' | hv'
          · exact hv'
          · have := (h.inv.sent n (.echo i v') hn (by simpa using hv')).2.1
            simp only [Function.update_self] at this
            exact absurd this hcond.2.2
        · exact absurd hm hold)
      have h' := h.update hinv hle (by simp [b']) (by simp [b'])
      rw [Function.update_idem] at h'
      refine ⟨h', fun m hm => ?_, by simp [b']⟩
      rcases List.mem_cons.1 hm with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hout m hm)
    · rw [show BrachaNode.echoStep p (src, .init i v) = p from ite_eq_right hcond]
      exact ⟨h, hout, rfl⟩

/-- Node `n` echoes over the entries `l`, those of its log `R` only (`BrachaNode.echoStepIn`). -/
theorem echoFold (hn : nodeIsByz n = false) (R : List (ℕ × BrachaMsg)) (l : List (ℕ × BrachaMsg)) :
    ∀ (p : BrachaNode × List BrachaMsg),
    BrachaSim (Function.update B n p.1) sent sentJ rbc → (∀ m ∈ p.2, m ∈ p.1.sentMsgs) →
    p.1.received = R →
    BrachaSim (Function.update B n (l.foldl (BrachaNode.echoStepIn R) p).1) sent sentJ rbc ∧
    ∀ m ∈ (l.foldl (BrachaNode.echoStepIn R) p).2,
      m ∈ (l.foldl (BrachaNode.echoStepIn R) p).1.sentMsgs := by
  induction l with
  | nil => exact fun p h hout _ => ⟨h, hout⟩
  | cons r l ih =>
    intro p h hout hR
    have hstep : BrachaSim (Function.update B n (BrachaNode.echoStepIn R p r).1) sent sentJ rbc ∧
        (∀ m ∈ (BrachaNode.echoStepIn R p r).2, m ∈ (BrachaNode.echoStepIn R p r).1.sentMsgs) ∧
        (BrachaNode.echoStepIn R p r).1.received = R := by
      unfold BrachaNode.echoStepIn
      split_ifs with hr
      · obtain ⟨h1, h2, h3⟩ := echoStep h hn hout (hR ▸ hr)
        exact ⟨h1, h2, h3.trans hR⟩
      · exact ⟨h, hout, hR⟩
    exact ih _ hstep.1 hstep.2.1 hstep.2.2

/-- Node `n` sends `Ready(i, v)`, if allowed. -/
theorem readyFor [ConsensusAssump] {p : BrachaNode × List BrachaMsg}
    (h : BrachaSim (Function.update B n p.1) sent sentJ rbc) (hn : nodeIsByz n = false)
    (hout : ∀ m ∈ p.2, m ∈ p.1.sentMsgs) (i : RbcId) (v : ByteString) :
    BrachaSim (Function.update B n (BrachaNode.readyFor p i v).1) sent sentJ rbc ∧
    ∀ m ∈ (BrachaNode.readyFor p i v).2, m ∈ (BrachaNode.readyFor p i v).1.sentMsgs := by
  by_cases hcan : p.1.CanReady i v
  · simp only [BrachaNode.readyFor, ite_eq_left hcan]
    set b' : BrachaNode :=
      { p.1 with readied := i :: p.1.readied, sentMsgs := .ready i v :: p.1.sentMsgs }
    have hle : (Function.update B n p.1 n).Le b' := by
      rw [Function.update_self]
      exact ⟨List.Subset.refl _, List.subset_cons_self _ _, List.Subset.refl _, fun _ _ h => h⟩
    have hmono := le_update hle
    have hinv := h.inv.update hle (fun _ _ h1 h2 => absurd h1 (by simpa using h2)) (by
      intro m hm hold
      rw [Function.update_self] at hold
      rcases List.mem_cons.1 hm with rfl | hm
      · rcases hcan.2.2 with hq | hw
        · refine ⟨p.1.echoers i v, hq, fun q hq' hqb => (hmono q).sentMsgs ?_⟩
          refine (h.inv.recv n q _ hn ?_).2 hqb
          simpa [BrachaNode.echoers] using (List.mem_filter.1 hq').2
        · obtain ⟨k, hk, hr⟩ := h.inv.ready_of_readiers hn (by simpa using hw)
          obtain ⟨q, hq, he⟩ := h.inv.sent k _ hk hr
          exact ⟨q, hq, fun k' hk' hkb => (hmono k').sentMsgs (he k' hk' hkb)⟩
      · exact absurd hm hold)
    have h' := h.update hinv hle (by simp [b']) (by simp [b'])
    rw [Function.update_idem] at h'
    refine ⟨h', fun m hm => ?_⟩
    rcases List.mem_cons.1 hm with rfl | hm
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hout m hm)
  · simp only [BrachaNode.readyFor, ite_eq_right hcan]
    exact ⟨h, hout⟩

theorem readyFold [ConsensusAssump] (hn : nodeIsByz n = false) (l : List (ℕ × BrachaMsg)) :
    ∀ (p : BrachaNode × List BrachaMsg),
    BrachaSim (Function.update B n p.1) sent sentJ rbc → (∀ m ∈ p.2, m ∈ p.1.sentMsgs) →
    BrachaSim (Function.update B n (l.foldl BrachaNode.readyStep p).1) sent sentJ rbc ∧
    ∀ m ∈ (l.foldl BrachaNode.readyStep p).2, m ∈ (l.foldl BrachaNode.readyStep p).1.sentMsgs := by
  induction l with
  | nil => exact fun p h hout => ⟨h, hout⟩
  | cons r l ih =>
    intro p h hout
    obtain ⟨src, m⟩ := r
    cases m with
    | init => exact ih p h hout
    | echo i v =>
      obtain ⟨h1, h2⟩ := readyFor h hn hout i v
      exact ih _ h1 h2
    | ready i v =>
      obtain ⟨h1, h2⟩ := readyFor h hn hout i v
      exact ih _ h1 h2

/-- The first stages of sending (`BrachaNode.prepare`): the activations and broadcasts are
mirrored in the reliable broadcast functionality, and the messages to send are recorded. -/
theorem prepare [ConsensusAssump] (h : BrachaSim B sent sentJ rbc) (hn : nodeIsByz n = false)
    (hpend : (B n).PendOk) (acts : List RbcId) (bs : List (ByteString × ByteString)) :
    BrachaSim (Function.update B n ((B n).prepare n acts bs).1) sent sentJ
      ((rbc.activateAll n acts).broadcastAll n bs) ∧
    ∀ m ∈ ((B n).prepare n acts bs).2, m ∈ ((B n).prepare n acts bs).1.sentMsgs := by
  simp only [BrachaNode.prepare_eq hpend]
  obtain ⟨h2, hout2⟩ := broadcastFold hn bs ({ B n with activated := acts ++ (B n).activated }, [])
    _ (h.activate hn acts) (by simp)
  obtain ⟨h3, hout3⟩ := echoFold hn (B n).received (B n).pendE _ h2 hout2
    (BrachaNode.Frame.foldl (BrachaNode.frame_broadcastStep n) bs _).received
  obtain ⟨h4, hout4⟩ := readyFold hn _ _ h3 hout3
  exact ⟨h4.update_rest rfl rfl rfl rfl rfl, hout4⟩

end BrachaSim

namespace BrachaNode

omit [ConsensusNodeAssump] in
/-- What `collectOutputs` does, whatever its pending list: it changes `outputs` and `pendO` only, and
outputs in activated instances. -/
theorem collectOutputs_spec (b : BrachaNode) :
    b.collectOutputs.1 =
      { b with outputs := b.collectOutputs.2.map Prod.fst ++ b.outputs, pendO := b.keepO } ∧
    ∀ o ∈ b.collectOutputs.2, o.1 ∈ b.activated := by
  obtain ⟨h1, h2, -, -⟩ := outputScanP_spec b b.pendO [] [] [] (b, []) b.pendO (by simp)
    (by simp) (by simp) (by simp)
  exact ⟨congrArg (fun x : BrachaNode => { x with pendO := b.keepO }) h1, h2⟩

omit [ConsensusNodeAssump] in
/-- The outputs of `collectOutputs` are justified, when the pending lists are right. -/
theorem collectOutputs_evidence {b : BrachaNode} (h : b.PendOk) :
    ∀ o ∈ b.collectOutputs.2, o.1 ∈ b.activated ∧ b.DeliveryEvidence o.1 o.2 := by
  have key : ∀ (l : List (ℕ × BrachaMsg)) (p : BrachaNode × List (RbcId × ByteString)),
      p.1 = { b with outputs := p.2.map Prod.fst ++ b.outputs } →
      (∀ o ∈ p.2, o.1 ∈ b.activated ∧ b.DeliveryEvidence o.1 o.2) →
      ∀ o ∈ (l.foldl outputStep p).2, o.1 ∈ b.activated ∧ b.DeliveryEvidence o.1 o.2 := by
    intro l
    induction l with
    | nil => exact fun p _ h2 => h2
    | cons r l ih =>
      rintro p hX h2
      obtain ⟨src, m⟩ := r
      cases m with
      | init => exact ih p hX h2
      | echo i v | ready i v =>
        simp only [List.foldl_cons, outputStep]
        split_ifs with hcan
        · rw [hX] at hcan
          refine ih _ (by rw [hX]; simp) ?_
          intro o ho
          rcases List.mem_cons.1 ho with rfl | ho
          · exact ⟨hcan.1, hcan.2.2⟩
          · exact h2 o ho
        · exact ih p hX h2
  rw [collectOutputs_eq h]
  exact key b.pendO (b, []) (by simp) (by simp)

omit [ConsensusParticipant] [ConsensusNodeAssump] [ConsensusCommittee] in
private theorem foldl_outputs {α β : Type} (f : BrachaNode × List β → α → BrachaNode × List β)
    (hf : ∀ p x, (f p x).1.outputs = p.1.outputs) (l : List α) (p : BrachaNode × List β) :
    (l.foldl f p).1.outputs = p.1.outputs := by
  induction l generalizing p with
  | nil => rfl
  | cons x l ih => rw [List.foldl_cons, ih, hf]

omit [ConsensusNodeAssump] in
/-- The first stages of sending do not change the outputs. -/
theorem prepare_outputs (b : BrachaNode) (nid : ℕ) (acts : List RbcId)
    (bs : List (ByteString × ByteString)) : (b.prepare nid acts bs).1.outputs = b.outputs := by
  simp only [prepare, echoScanP_fst]
  rw [readyScanP_outputs, foldl_outputs, foldl_outputs]
  · intro p x
    simp only [broadcastStep]
    split_ifs <;> rfl
  · rintro p ⟨src, m⟩
    simp only [echoStepIn]
    split_ifs
    · cases m with
      | init => simp only [echoStep]; split_ifs <;> rfl
      | _ => rfl
    · rfl

end BrachaNode

end BrachaProof

theorem List.Forall₂.trans_mem {α β γ : Type*} {R : α → β → Prop} {S : β → γ → Prop}
    {T : α → γ → Prop} {l1 : List α} {l2 : List β} {l3 : List γ} (h1 : List.Forall₂ R l1 l2)
    (h2 : List.Forall₂ S l2 l3) (h : ∀ a b c, b ∈ l2 → R a b → S b c → T a c) :
    List.Forall₂ T l1 l3 := by
  induction h1 generalizing l3 with
  | nil => cases h2; exact .nil
  | cons hab _ ih =>
    cases h2 with
    | cons hbc hrest =>
      exact .cons (h _ _ _ List.mem_cons_self hab hbc)
        (ih hrest fun a b c hb => h a b c (List.mem_cons_of_mem _ hb))

section BrachaRefinement

open Byzantine

variable [ConsensusParticipant] [ConsensusNodeAssump] [ConsensusCommittee]

namespace BrachaSim

variable {B : ℕ → BrachaNode} {sent sentJ : List Message} {rbc : RbcState}

/-- Node `s` sends the payloads `ps`. -/
theorem addSent {s : ℕ} {ps : List ByteString} {sentJ' : List Message}
    (h : BrachaSim B sent sentJ rbc) (hs : s ∈ participants)
    (hproto : ∀ p ∈ ps, ∀ q, protoPayload p = some q → (s, q) ∈ sentJ') (hsentJ : sentJ ⊆ sentJ')
    (hrbc : nodeIsByz s = false → ∀ p ∈ ps, ∀ m, rbcPayload p = some m → m ∈ (B s).sentMsgs) :
    BrachaSim B (ps.map (s, ·) ++ sent) sentJ' rbc :=
  { h with
    proto := fun s' p q hp hq => by
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨p', hp', he⟩ := List.mem_map.1 hp
        obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ he
        exact hproto p' hp' q hq
      · exact hsentJ (h.proto s' p q hp hq)
    part := fun s' p hp => by
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨p', -, he⟩ := List.mem_map.1 hp
        cases he
        exact hs
      · exact h.part s' p hp
    rbcMsg := fun s' p m hp hsb hm => by
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨p', hp', he⟩ := List.mem_map.1 hp
        obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ he
        exact hrbc hsb p' hp' m hm
      · exact h.rbcMsg s' p m hp hsb hm }

end BrachaSim

namespace MvaImplWithRBC

variable [ConsensusInputConfig] [AsksConfig] {J : MvaImplWithRBC}

/-- The relation between the states of `J.withBracha` and of `J`: the protocol states of the nodes
agree, the secret sharing and hash functionalities are in the same state, and `BrachaSim` holds. -/
structure Sim (st : J.withBracha.State) (st_J : J.State) : Prop where
  node : ∀ n, (J.withBracha.node st n).1 = J.node st_J n
  asks : st.asks = st_J.1.asks
  crh : st.crh = st_J.1.crh
  bracha : BrachaSim (fun n => (J.withBracha.node st n).2) st.sent st_J.1.sent st_J.2
  /-- Honest nodes have delivered the value of an instance in `J` iff they have output it in
  Bracha's algorithm. -/
  deliv : ∀ n i, nodeIsByz n = false →
    ((n, i) ∈ st_J.2.delivs ↔ i ∈ (J.withBracha.node st n).2.outputs)
  /-- The pending lists of the Bracha state of every node are right. -/
  pend : ∀ n, (J.withBracha.node st n).2.PendOk

omit [AsksConfig] in
theorem sim_init : Sim J.withBracha.init J.init where
  node _ := rfl
  asks := rfl
  crh := rfl
  bracha := BrachaSim.init
  deliv _ _ _ := by simp [MvaImplWithRBC.init, RbcState.init, MvaImpl.node, MvaImpl.init,
    BrachaNode.init]
  pend _ := BrachaNode.pendOk_init

omit [AsksConfig] in
/-- A step changing the state of node `nid` only, without sending messages nor touching the
reliable broadcast functionality. -/
theorem Sim.step_node {st st' : J.withBracha.State} {st_J st_J' : J.State} {nid : ℕ}
    {s : J.NodeState × BrachaNode} {sJ : J.NodeState} (h : Sim st st_J)
    (hW : ∀ n, J.withBracha.node st' n = if n = nid then s else J.withBracha.node st n)
    (hJ : ∀ n, J.node st_J' n = if n = nid then sJ else J.node st_J n)
    (h1 : s.1 = sJ) (h2 : s.2 = (J.withBracha.node st nid).2)
    (hsent : st'.sent = st.sent) (hsentJ : st_J.1.sent ⊆ st_J'.1.sent) (hrbc : st_J'.2 = st_J.2)
    (hasks : st'.asks = st_J'.1.asks) (hcrh : st'.crh = st_J'.1.crh) : Sim st' st_J' where
  node n := by
    rw [hW, hJ]
    by_cases hn : n = nid
    · rw [ite_eq_left hn, ite_eq_left hn]
      exact h1
    · rw [ite_eq_right hn, ite_eq_right hn]
      exact h.node n
  asks := hasks
  crh := hcrh
  bracha := by
    have hB : (fun n => (J.withBracha.node st' n).2) = fun n => (J.withBracha.node st n).2 := by
      funext n
      rw [hW]
      by_cases hn : n = nid
      · rw [ite_eq_left hn, hn, h2]
      · rw [ite_eq_right hn]
    rw [hB, hsent, hrbc]
    exact h.bracha.sentJ_mono hsentJ
  deliv n i hn := by
    rw [hrbc, h.deliv n i hn, hW]
    by_cases hnn : n = nid
    · rw [ite_eq_left hnn, h2, hnn]
    · rw [ite_eq_right hnn]
  pend n := by
    rw [hW]
    by_cases hn : n = nid
    · rw [ite_eq_left hn, h2]
      exact h.pend nid
    · rw [ite_eq_right hn]
      exact h.pend n

/-- Deterministic local steps of `J`. -/
def DetStep (st st' : J.State) : Prop := J.LocalProbStep st [(st', 1)]

omit [ConsensusCommittee] in
theorem DetStep.step {st st' : J.State} (h : J.DetStep st st') : J.sem.step st st' :=
  Step.ofLocal h List.mem_cons_self

/-- If the honest members of a quorum have echoed `v` in instance `i` (`EchoQ`), then the value of
instance `i` is `v`, after possibly letting the byzantine sender of `i` broadcast `v`. -/
theorem ensure_value [ConsensusAssump] {B : ℕ → BrachaNode} {sent : List Message} {i : RbcId}
    {v : ByteString} (hr : BrachaNode.EchoQ B i v)
    (st_J : J.State) (hS : BrachaSim B sent st_J.1.sent st_J.2) :
    ∃ rbc : RbcState, Relation.ReflTransGen J.DetStep st_J (st_J.1, rbc) ∧
      rbc.valueOf i = some v ∧ BrachaSim B sent st_J.1.sent rbc ∧ rbc.delivs = st_J.2.delivs := by
  obtain ⟨hpart, hvalid⟩ := hS.inv.echoQ_valid hr
  cases hb : nodeIsByz i.1
  · exact ⟨st_J.2, .refl, by rw [hS.valHonest i hb, hvalid hb], hS, rfl⟩
  · cases hv : st_J.2.valueOf i with
    | some v' =>
      exact ⟨st_J.2, .refl, by rw [hv, hS.inv.echoQ_agree (hS.valByz i v' hb hv) hr], hS, rfl⟩
    | none =>
      refine ⟨st_J.2.broadcast i v,
        .single (LocalProbStep.rbcAdversary (RbcProbLStep.broadcastByz hpart hb hv)),
        by simp [RbcState.valueOf_broadcast], ?_, rfl⟩
      exact
        { hS with
          act := hS.act
          valHonest := fun i' hi' => by
            have : i' ≠ i := by
              rintro rfl
              rw [hb] at hi'
              cases hi'
            rw [RbcState.valueOf_broadcast, ite_eq_right this]
            exact hS.valHonest i' hi'
          valByz := fun i' v' hi' hv' => by
            rw [RbcState.valueOf_broadcast] at hv'
            split_ifs at hv' with he
            · cases hv'
              subst he
              exact hr
            · exact hS.valByz i' v' hi' hv' }

/-- `J` delivers the outputs `outs` of node `nid`. -/
theorem deliver_chain [ConsensusAssump] {B : ℕ → BrachaNode} {sent : List Message} {nid : ℕ}
    (h1 : nid ∈ participants) (h2 : nodeIsByz nid = false) (outs : List (RbcId × ByteString))
    (hjust : ∀ o ∈ outs, o.1 ∈ (B nid).activated ∧ (B nid).DeliveryEvidence o.1 o.2) :
    ∀ st_J : J.State, BrachaSim B sent st_J.1.sent st_J.2 →
    ∃ st_J', Relation.ReflTransGen J.DetStep st_J st_J' ∧
      (∀ n, J.node st_J' n = if n = nid then
        outs.foldl (fun s o => J.rbcHandleDeliver nid o.1 o.2 s) (J.node st_J nid)
        else J.node st_J n) ∧
      st_J'.1.sent = st_J.1.sent ∧ st_J'.1.asks = st_J.1.asks ∧ st_J'.1.crh = st_J.1.crh ∧
      BrachaSim B sent st_J'.1.sent st_J'.2 ∧
      ∀ x, x ∈ st_J'.2.delivs ↔ x ∈ st_J.2.delivs ∨ (x.1 = nid ∧ x.2 ∈ outs.map Prod.fst) := by
  induction outs with
  | nil =>
    intro st_J hS
    refine ⟨st_J, .refl, fun n => ?_, rfl, rfl, rfl, hS, fun x => by simp⟩
    by_cases hn : n = nid
    · rw [ite_eq_left hn, hn]
      rfl
    · rw [ite_eq_right hn]
  | cons o outs ih =>
    intro st_J hS
    obtain ⟨hact, hq⟩ := hjust o List.mem_cons_self
    obtain ⟨rbc, hc, hval, hS', hdel⟩ := ensure_value (hS.inv.echoQ_of_delivery h2 hq) st_J hS
    have hstep : J.DetStep (st_J.1, rbc) (J.doRbcDeliver nid o.1 o.2 (st_J.1, rbc)) :=
      LocalProbStep.rbcDeliver h1 h2 ((hS'.act nid o.1 h2).2 hact) hval
    obtain ⟨st_J', hc', hnode, hsent, hasks, hcrh, hS'', hdel'⟩ :=
      ih (fun o' ho' => hjust o' (List.mem_cons_of_mem _ ho'))
        (J.doRbcDeliver nid o.1 o.2 (st_J.1, rbc))
        { hS' with act := hS'.act, valHonest := hS'.valHonest, valByz := hS'.valByz }
    refine ⟨st_J', (hc.tail hstep).trans hc', fun n => ?_, hsent, hasks, hcrh, hS'', fun x => ?_⟩
    swap
    · rw [hdel' x]
      change (x ∈ (nid, o.1) :: rbc.delivs ∨ _) ↔ _
      rw [hdel]
      obtain ⟨a, c⟩ := x
      simp only [List.mem_cons, Prod.mk.injEq, List.map_cons]
      tauto
    have hb : ∀ n, J.node (J.doRbcDeliver nid o.1 o.2 (st_J.1, rbc)) n =
        if n = nid then J.rbcHandleDeliver nid o.1 o.2 (J.node st_J nid) else J.node st_J n :=
      J.base.node_eq_of_nodes rfl
    rw [hnode n]
    by_cases hn : n = nid
    · rw [ite_eq_left hn, ite_eq_left hn, hb nid, ite_eq_left rfl, List.foldl_cons]
    · rw [ite_eq_right hn, ite_eq_right hn, hb n, ite_eq_right hn]

/-- `J` learns the values `outs` of node `nid`, for which it has sent `Ready`. -/
theorem peek_chain [ConsensusAssump] {B : ℕ → BrachaNode} {sent : List Message} {nid : ℕ}
    (h1 : nid ∈ participants) (h2 : nodeIsByz nid = false) (outs : List (RbcId × ByteString))
    (hjust : ∀ o ∈ outs, BrachaMsg.ready o.1 o.2 ∈ (B nid).sentMsgs) :
    ∀ st_J : J.State, BrachaSim B sent st_J.1.sent st_J.2 →
    ∃ st_J', Relation.ReflTransGen J.DetStep st_J st_J' ∧
      (∀ n, J.node st_J' n = if n = nid then
        outs.foldl (fun s o => J.rbcHandlePeek nid o.1 o.2 s) (J.node st_J nid)
        else J.node st_J n) ∧
      st_J'.1.sent = st_J.1.sent ∧ st_J'.1.asks = st_J.1.asks ∧ st_J'.1.crh = st_J.1.crh ∧
      BrachaSim B sent st_J'.1.sent st_J'.2 ∧ st_J'.2.delivs = st_J.2.delivs := by
  induction outs with
  | nil =>
    intro st_J hS
    refine ⟨st_J, .refl, fun n => ?_, rfl, rfl, rfl, hS, rfl⟩
    by_cases hn : n = nid
    · rw [ite_eq_left hn, hn]
      rfl
    · rw [ite_eq_right hn]
  | cons o outs ih =>
    intro st_J hS
    obtain ⟨rbc, hc, hval, hS', hdel⟩ :=
      ensure_value (hS.inv.echoQ_of_ready h2 (hjust o List.mem_cons_self)) st_J hS
    have hstep : J.DetStep (st_J.1, rbc) (J.doRbcPeek nid o.1 o.2 (st_J.1, rbc)) :=
      LocalProbStep.rbcPeek h1 h2 hval
    obtain ⟨st_J', hc', hnode, hsent, hasks, hcrh, hS'', hdel'⟩ :=
      ih (fun o' ho' => hjust o' (List.mem_cons_of_mem _ ho'))
        (J.doRbcPeek nid o.1 o.2 (st_J.1, rbc)) hS'
    refine ⟨st_J', (hc.tail hstep).trans hc', fun n => ?_, hsent, hasks, hcrh, hS'',
      hdel'.trans hdel⟩
    have hb : ∀ n, J.node (J.doRbcPeek nid o.1 o.2 (st_J.1, rbc)) n =
        if n = nid then J.rbcHandlePeek nid o.1 o.2 (J.node st_J nid) else J.node st_J n :=
      J.base.node_eq_of_nodes rfl
    rw [hnode n]
    by_cases hn : n = nid
    · rw [ite_eq_left hn, ite_eq_left hn, hb nid, ite_eq_left rfl, List.foldl_cons]
    · rw [ite_eq_right hn, ite_eq_right hn, hb n, ite_eq_right hn]

/-- Simulation of `send`: `J` activates the instances, broadcasts the values, delivers the outputs
(after letting byzantine senders broadcast when needed), and sends its messages. -/
theorem sim_send [ConsensusAssump] {st : J.withBracha.State} {st_J : J.State} {nid : ℕ}
    (h : Sim st st_J) (h1 : nid ∈ participants) (h2 : nodeIsByz nid = false) :
    ∃ st_J', Relation.ReflTransGen J.DetStep st_J st_J' ∧
      Sim (J.withBracha.doSend nid st) st_J' := by
  have hsplit : J.withBracha.node st nid = (J.node st_J nid, (J.withBracha.node st nid).2) :=
    Prod.ext (h.node nid) rfl
  have hWn : ∀ n, J.withBracha.node (J.withBracha.doSend nid st) n =
      if n = nid then (J.brachaSend nid (J.withBracha.node st nid)).1
      else J.withBracha.node st n :=
    J.withBracha.node_eq_of_nodes rfl
  have hWs : (J.withBracha.doSend nid st).sent =
      (J.brachaSend nid (J.withBracha.node st nid)).2.map (nid, ·) ++ st.sent := rfl
  rw [hsplit] at hWn hWs
  set b := (J.withBracha.node st nid).2 with hb
  set sJ := J.node st_J nid with hsJ
  set r1 := J.rbcActivate nid sJ with hr1
  set r2 := J.rbcBroadcast nid r1.1 with hr2
  set p := b.prepare nid r1.2 r2.2 with hp
  set o := p.1.collectOutputs with ho
  set F := fun s (x : RbcId × ByteString) => J.rbcHandleDeliver nid x.1 x.2 s with hF
  set G := fun s (x : RbcId × ByteString) => J.rbcHandlePeek nid x.1 x.2 s with hG
  have hbs : J.brachaSend nid (sJ, b) =
      (((J.send nid (o.2.foldl F ((readyPairs p.2).foldl G r2.1))).1, o.1),
        (J.send nid (o.2.foldl F ((readyPairs p.2).foldl G r2.1))).2.map protoFrame ++
          p.2.map rbcFrame) := rfl
  rw [hbs] at hWn hWs
  -- `J` activates and broadcasts
  set st_J1 := J.doRbcActivate nid st_J with hst_J1
  have hst1 : J.DetStep st_J st_J1 := LocalProbStep.rbcActivate h1 h2
  have hJ1 : ∀ n, J.node st_J1 n = if n = nid then r1.1 else J.node st_J n :=
    J.base.node_eq_of_nodes rfl
  set st_J2 := J.doRbcBroadcast nid st_J1 with hst_J2
  have hst2 : J.DetStep st_J1 st_J2 := LocalProbStep.rbcBroadcast h1 h2
  have hJ1nid : J.node st_J1 nid = r1.1 := by rw [hJ1, ite_eq_left rfl]
  have hJ2 : ∀ n, J.node st_J2 n = if n = nid then r2.1 else J.node st_J1 n := by
    intro n
    have := J.base.node_eq_of_nodes (st := st_J1.1) (st' := st_J2.1)
      (s := (J.rbcBroadcast nid (J.node st_J1 nid)).1) rfl n
    rw [hJ1nid] at this
    exact this
  have hrbc2 : st_J2.2 = (st_J.2.activateAll nid r1.2).broadcastAll nid r2.2 := by
    change st_J1.2.broadcastAll nid (J.rbcBroadcast nid (J.node st_J1 nid)).2 = _
    rw [hJ1nid]
    rfl
  obtain ⟨hP, hPout⟩ := h.bracha.prepare h2 (h.pend nid) r1.2 r2.2
  rw [← hrbc2] at hP
  -- outputs
  obtain ⟨hX, -⟩ := p.1.collectOutputs_spec
  have hpendP : p.1.PendOk := (h.pend nid).prepare _ _ _
  have hjust := BrachaNode.collectOutputs_evidence hpendP
  have hO : BrachaSim (Function.update (fun n => (J.withBracha.node st n).2) nid o.1) st.sent
      st_J2.1.sent st_J2.2 :=
    hP.update_rest ((congrArg BrachaNode.activated hX).trans rfl)
      ((congrArg BrachaNode.inputs hX).trans rfl) ((congrArg BrachaNode.received hX).trans rfl)
      ((congrArg BrachaNode.sentMsgs hX).trans rfl) ((congrArg BrachaNode.echoed hX).trans rfl)
  obtain ⟨st_JP, hcP, hJP, hsentP, haskP, hcrhP, hSP, hdelP⟩ := peek_chain h1 h2 (readyPairs p.2)
    (by
      intro x hx
      rw [Function.update_self, hX]
      exact hPout _ (mem_readyPairs hx)) st_J2 hO
  obtain ⟨st_J3, hc3, hJ3, hsent3, hasks3, hcrh3, hS3, hdel3⟩ := deliver_chain h1 h2 o.2 (by
    intro x hx
    rw [Function.update_self, hX]
    exact hjust x hx) st_JP hSP
  -- `J` sends
  set st_J4 := J.lift st_J3 (J.base.doSend nid st_J3.1) with hst_J4
  have hst4 : J.DetStep st_J3 st_J4 := LocalProbStep.base (MvaImpl.LocalProbStep.send h1 h2)
  have hJ3nid : J.node st_J3 nid = o.2.foldl F ((readyPairs p.2).foldl G r2.1) := by
    rw [hJ3, ite_eq_left rfl, hJP, ite_eq_left rfl, hJ2, ite_eq_left rfl]
  have hJ4 : ∀ n, J.node st_J4 n =
      if n = nid then (J.send nid (J.node st_J3 nid)).1 else J.node st_J3 n :=
    J.base.node_eq_of_nodes rfl
  refine ⟨st_J4, ((((Relation.ReflTransGen.single hst1).tail hst2).trans hcP).trans hc3).tail hst4,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    rw [hWn, hJ4]
    by_cases hn : n = nid
    · rw [ite_eq_left hn, ite_eq_left hn, hJ3nid]
    · rw [ite_eq_right hn, ite_eq_right hn, hJ3, ite_eq_right hn, hJP, ite_eq_right hn, hJ2,
        ite_eq_right hn, hJ1, ite_eq_right hn]
      exact h.node n
  · exact h.asks.trans (haskP.symm.trans hasks3.symm)
  · exact h.crh.trans (hcrhP.symm.trans hcrh3.symm)
  · have hB : (fun n => (J.withBracha.node (J.withBracha.doSend nid st) n).2) =
        Function.update (fun n => (J.withBracha.node st n).2) nid o.1 := by
      funext n
      rw [hWn]
      by_cases hn : n = nid
      · rw [ite_eq_left hn, hn, Function.update_self]
      · rw [ite_eq_right hn, Function.update_of_ne hn]
    rw [hB, hWs]
    refine hS3.addSent h1 ?_ (List.subset_append_right _ _) ?_
    · intro q hq q' hq'
      rcases List.mem_append.1 hq with hq | hq
      · obtain ⟨q'', hq'', rfl⟩ := List.mem_map.1 hq
        simp only [protoPayload_protoFrame, Option.some.injEq] at hq'
        subst hq'
        refine List.mem_append_left _ (List.mem_map.2 ⟨q'', ?_, rfl⟩)
        rwa [show J.base.node st_J3.1 nid = _ from hJ3nid]
      · obtain ⟨m, -, rfl⟩ := List.mem_map.1 hq
        rw [protoPayload_rbcFrame] at hq'
        cases hq'
    · intro _ q hq m hm
      rcases List.mem_append.1 hq with hq | hq
      · obtain ⟨q'', -, rfl⟩ := List.mem_map.1 hq
        rw [rbcPayload_protoFrame] at hm
        cases hm
      · obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hq
        simp only [rbcPayload_rbcFrame, Option.some.injEq] at hm
        subst hm
        rw [Function.update_self, hX]
        exact hPout m' hm'
  · intro n i hn
    change (n, i) ∈ st_J3.2.delivs ↔ _
    rw [hdel3, hdelP, hrbc2, RbcState.delivs_broadcastAll, RbcState.delivs_activateAll, hWn,
      h.deliv n i hn]
    by_cases hnn : n = nid
    · subst hnn
      rw [ite_eq_left rfl]
      change _ ↔ i ∈ o.1.outputs
      rw [hX, hp, BrachaNode.prepare_outputs]
      simp only [List.mem_append, true_and]
      tauto
    · rw [ite_eq_right hnn]
      simp [hnn]
  · intro n
    rw [hWn]
    by_cases hn : n = nid
    · rw [ite_eq_left hn]
      exact hpendP.collectOutputs
    · rw [ite_eq_right hn]
      exact h.pend n

/-- Every local step of `J.withBracha` is simulated by zero or more deterministic local steps of
`J`, followed by at most one local step of `J` with the same outcomes. -/
theorem sim_local [ConsensusAssump] {st : J.withBracha.State} {st_J : J.State}
    {D : Dist J.withBracha.State} (h : Sim st st_J) (hstep : J.withBracha.LocalProbStep st D) :
    ∃ st_J' D_J, Relation.ReflTransGen J.DetStep st_J st_J' ∧
      (D_J = [(st_J', 1)] ∨ J.LocalProbStep st_J' D_J) ∧
      List.Forall₂ (fun e e' => Sim e.1 e'.1 ∧ e.2 = e'.2) D D_J := by
  cases hstep with
  | @deliver nid msg _ h1 h2 hmsg =>
    have hW : ∀ n, J.withBracha.node (J.withBracha.doDeliver nid msg st) n =
        if n = nid then J.brachaHandleMsg nid msg (J.withBracha.node st nid)
        else J.withBracha.node st n :=
      J.withBracha.node_eq_of_nodes rfl
    cases hr : rbcPayload msg.2 with
    | some m =>
      have hh : J.brachaHandleMsg nid msg (J.withBracha.node st nid) =
          ((J.withBracha.node st nid).1, (J.withBracha.node st nid).2.receive msg.1 m) := by
        simp [brachaHandleMsg, hr]
      refine ⟨st_J, _, .refl, .inl rfl, .cons ⟨⟨fun n => ?_, h.asks, h.crh, ?_, fun n i hn => ?_,
        fun n => ?_⟩, rfl⟩ .nil⟩
      · rw [hW, hh]
        by_cases hn : n = nid
        · rw [ite_eq_left hn, hn]
          exact h.node nid
        · rw [ite_eq_right hn]
          exact h.node n
      · have hB : (fun n => (J.withBracha.node (J.withBracha.doDeliver nid msg st) n).2) =
            Function.update (fun n => (J.withBracha.node st n).2) nid
              ((J.withBracha.node st nid).2.receive msg.1 m) := by
          funext n
          rw [hW, hh]
          by_cases hn : n = nid
          · rw [ite_eq_left hn, hn, Function.update_self]
          · rw [ite_eq_right hn, Function.update_of_ne hn]
        rw [hB]
        exact h.bracha.receive hmsg hr
      · rw [h.deliv n i hn, hW, hh]
        by_cases hnn : n = nid
        · rw [ite_eq_left hnn, hnn]
          rfl
        · rw [ite_eq_right hnn]
      · rw [hW, hh]
        by_cases hn : n = nid
        · rw [ite_eq_left hn]
          exact (h.pend nid).receive _ _
        · rw [ite_eq_right hn]
          exact h.pend n
    | none =>
      cases hq : protoPayload msg.2 with
      | some q =>
        refine ⟨st_J, _, .refl, .inr (.base (.deliver (msg := (msg.1, q)) h1 h2
          (h.bracha.proto msg.1 msg.2 q hmsg hq))), .cons ⟨?_, rfl⟩ .nil⟩
        refine h.step_node hW (J.base.node_eq_of_nodes rfl) ?_ ?_ rfl (List.Subset.refl _) rfl
          h.asks h.crh
        · simp [brachaHandleMsg, hr, hq, h.node nid]
        · simp [brachaHandleMsg, hr, hq]
      | none =>
        refine ⟨st_J, _, .refl, .inl rfl, .cons ⟨?_, rfl⟩ .nil⟩
        refine h.step_node hW (sJ := J.node st_J nid) (fun n => ?_) ?_ ?_ rfl
          (List.Subset.refl _) rfl h.asks h.crh
        · by_cases hn : n = nid
          · rw [ite_eq_left hn, hn]
          · rw [ite_eq_right hn]
        · simp [brachaHandleMsg, hr, hq, h.node nid]
        · simp [brachaHandleMsg, hr, hq]
  | @localStep nid _ h1 h2 =>
    refine ⟨st_J, _, .refl, .inr (.base (.localStep h1 h2)), ?_⟩
    have hD : J.withBracha.localStepDist nid st =
        (J.localStep nid (J.node st_J nid)).map fun e =>
          (J.withBracha.doLocalStep nid (e.1, (J.withBracha.node st nid).2) st, e.2) := by
      rw [← h.node nid]
      simp only [MvaImpl.localStepDist, List.map_map]
      rfl
    have hDJ : (J.base.localStepDist nid st_J.1).map (fun e => (J.lift st_J e.1, e.2)) =
        (J.localStep nid (J.node st_J nid)).map fun e =>
          (J.lift st_J (J.base.doLocalStep nid e.1 st_J.1), e.2) := by
      simp only [MvaImpl.localStepDist, List.map_map]
      rfl
    rw [hD, hDJ]
    refine List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
      (List.forall₂_same.2 fun x _ => ⟨?_, rfl⟩))
    exact h.step_node (J.withBracha.node_eq_of_nodes rfl) (J.base.node_eq_of_nodes rfl) rfl rfl
      rfl (List.Subset.refl _) rfl h.asks h.crh
  | @send nid _ h1 h2 =>
    obtain ⟨st_J', hc, hsim⟩ := sim_send h h1 h2
    exact ⟨st_J', _, hc, .inl rfl, .cons ⟨hsim, rfl⟩ .nil⟩
  | @asksActivate nid _ h1 h2 =>
    refine ⟨st_J, _, .refl, .inr (.base (.asksActivate h1 h2)), .cons ⟨?_, rfl⟩ .nil⟩
    refine h.step_node (J.withBracha.node_eq_of_nodes rfl) (J.base.node_eq_of_nodes rfl) ?_ rfl
      rfl (List.Subset.refl _) rfl ?_ h.crh
    · change (J.asksActivate nid (J.withBracha.node st nid).1).1 = _
      rw [h.node]
    · change st.asks.activateAll nid (J.asksActivate nid (J.withBracha.node st nid).1).2 = _
      rw [h.node, h.asks]
      rfl
  | @asksDeal nid _ h1 h2 =>
    refine ⟨st_J, _, .refl, .inr (.base (.asksDeal h1 h2)), .cons ⟨?_, rfl⟩ .nil⟩
    refine h.step_node (J.withBracha.node_eq_of_nodes rfl) (J.base.node_eq_of_nodes rfl) ?_ rfl
      rfl (List.Subset.refl _) rfl ?_ h.crh
    · change (J.asksDeal nid (J.withBracha.node st nid).1).1 = _
      rw [h.node]
    · change st.asks.dealAll nid (J.asksDeal nid (J.withBracha.node st nid).1).2 = _
      rw [h.node, h.asks]
      rfl
  | @asksReconstruct nid _ h1 h2 =>
    refine ⟨st_J, _, .refl, .inr (.base (.asksReconstruct h1 h2)), .cons ⟨?_, rfl⟩ .nil⟩
    refine h.step_node (J.withBracha.node_eq_of_nodes rfl) (J.base.node_eq_of_nodes rfl) ?_ rfl
      rfl (List.Subset.refl _) rfl ?_ h.crh
    · change (J.asksReconstruct nid (J.withBracha.node st nid).1).1 = _
      rw [h.node]
    · change st.asks.reconstructAll nid (J.asksReconstruct nid (J.withBracha.node st nid).1).2 = _
      rw [h.node, h.asks]
      rfl
  | @asksCallEval nid _ h1 h2 =>
    refine ⟨st_J, _, .refl, .inr (.base (.asksCallEval h1 h2)), .cons ⟨?_, rfl⟩ .nil⟩
    refine h.step_node (J.withBracha.node_eq_of_nodes rfl) (J.base.node_eq_of_nodes rfl) ?_ rfl
      rfl (List.Subset.refl _) rfl ?_ h.crh
    · change (J.asksCallEval nid (J.withBracha.node st nid).1).1 = _
      rw [h.node]
    · change st.asks.callEvalAll nid (J.asksCallEval nid (J.withBracha.node st nid).1).2 = _
      rw [h.node, h.asks]
      rfl
  | @crhCallEval nid _ h1 h2 =>
    refine ⟨st_J, _, .refl, .inr (.base (.crhCallEval h1 h2)), .cons ⟨?_, rfl⟩ .nil⟩
    refine h.step_node (J.withBracha.node_eq_of_nodes rfl) (J.base.node_eq_of_nodes rfl) ?_ rfl
      rfl (List.Subset.refl _) rfl h.asks ?_
    · change (J.crhCallEval nid (J.withBracha.node st nid).1).1 = _
      rw [h.node]
    · change st.crh.callEvalAll nid (J.crhCallEval nid (J.withBracha.node st nid).1).2 = _
      rw [h.node, h.crh]
      rfl
  | @asksDelivDeal nid d _ h1 h2 h3 h4 =>
    rw [h.asks] at h3 h4
    refine ⟨st_J, _, .refl, .inr (.base (.asksDelivDeal h1 h2 h3 h4)), .cons ⟨?_, rfl⟩ .nil⟩
    refine h.step_node (J.withBracha.node_eq_of_nodes rfl) (J.base.node_eq_of_nodes rfl) ?_ rfl
      rfl (List.Subset.refl _) rfl ?_ h.crh
    · change J.asksHandleDelivDeal nid d (J.withBracha.node st nid).1 = _
      rw [h.node]
    · change st.asks.delivDeal nid d = _
      rw [h.asks]
      rfl
  | @asksDelivEval nid e v _ h1 h2 h3 h4 =>
    rw [h.asks] at h3 h4
    refine ⟨st_J, _, .refl, .inr (.base (.asksDelivEval h1 h2 h3 h4)), .cons ⟨?_, rfl⟩ .nil⟩
    refine h.step_node (J.withBracha.node_eq_of_nodes rfl) (J.base.node_eq_of_nodes rfl) ?_ rfl
      rfl (List.Subset.refl _) rfl ?_ h.crh
    · change J.asksHandleDelivEval nid e v (J.withBracha.node st nid).1 = _
      rw [h.node]
    · change st.asks.delivEval nid e = _
      rw [h.asks]
      rfl
  | @crhDelivEval nid str hh _ h1 h2 h3 h4 =>
    rw [h.crh] at h3 h4
    refine ⟨st_J, _, .refl, .inr (.base (.crhDelivEval h1 h2 h3 h4)), .cons ⟨?_, rfl⟩ .nil⟩
    refine h.step_node (J.withBracha.node_eq_of_nodes rfl) (J.base.node_eq_of_nodes rfl) ?_ rfl
      rfl (List.Subset.refl _) rfl h.asks ?_
    · change J.crhHandleDelivEval nid str hh (J.withBracha.node st nid).1 = _
      rw [h.node]
    · change st.crh.delivEval nid str = _
      rw [h.crh]
      rfl
  | @byzSend nid payload _ h1 h2 =>
    have hbyz : ∀ sentJ', st_J.1.sent ⊆ sentJ' →
        (∀ q, protoPayload payload = some q → (nid, q) ∈ sentJ') →
        BrachaSim (fun n => (J.withBracha.node st n).2) ((nid, payload) :: st.sent) sentJ' st_J.2 :=
      fun sentJ' hsub hq => h.bracha.addSent (ps := [payload]) h1
        (fun p hp q hpq => by rw [List.mem_singleton.1 hp] at hpq; exact hq q hpq) hsub
        (fun hb => by rw [h2] at hb; cases hb)
    cases hq : protoPayload payload with
    | some q =>
      refine ⟨st_J, _, .refl, .inr (.base (.byzSend (payload := q) h1 h2)),
        .cons ⟨⟨h.node, h.asks, h.crh, ?_, h.deliv, h.pend⟩, rfl⟩ .nil⟩
      exact hbyz _ (List.subset_cons_self _ _) fun q' hq' => by
        rw [hq] at hq'
        cases hq'
        exact List.mem_cons_self
    | none =>
      refine ⟨st_J, _, .refl, .inl rfl,
        .cons ⟨⟨h.node, h.asks, h.crh, ?_, h.deliv, h.pend⟩, rfl⟩ .nil⟩
      exact hbyz _ (List.Subset.refl _) fun q' hq' => by
        rw [hq] at hq'
        cases hq'
  | @asksAdversary D _ hD =>
    rw [h.asks] at hD
    refine ⟨st_J, _, .refl, .inr (.base (.asksAdversary hD)), ?_⟩
    simp only [MvaImpl.asksAdversaryDist, List.map_map]
    exact List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
      (List.forall₂_same.2 fun x _ => ⟨⟨h.node, rfl, h.crh, h.bracha, h.deliv, h.pend⟩, rfl⟩))
  | @crhByzCall nid str _ h1 h2 =>
    refine ⟨st_J, _, .refl, .inr (.base (.crhByzCall (str := str) h1 h2)), .cons ⟨?_, rfl⟩ .nil⟩
    exact ⟨h.node, h.asks, by
      change st.crh.byzCall nid str = st_J.1.crh.byzCall nid str
      rw [h.crh], h.bracha, h.deliv, h.pend⟩
  | @crhFix str hh _ hfix =>
    rw [h.crh] at hfix
    refine ⟨st_J, _, .refl, .inr (.base (.crhFix hfix)), .cons ⟨?_, rfl⟩ .nil⟩
    exact ⟨h.node, h.asks, by
      change st.crh.fix str hh = st_J.1.crh.fix str hh
      rw [h.crh], h.bracha, h.deliv, h.pend⟩
  | @pollReturn nid _ h1 h2 h3 =>
    have h3' : J.tryReturn nid (J.node st_J nid) = none := by
      rw [← h.node]
      exact h3
    exact ⟨st_J, _, .refl, .inr (.base (.pollReturn h1 h2 h3')),
      .cons ⟨⟨h.node, h.asks, h.crh, h.bracha, h.deliv, h.pend⟩, rfl⟩ .nil⟩

end MvaImplWithRBC

namespace MvaWithRBCRefinement

open MvaImplWithRBC

variable [ConsensusInputConfig] [AsksConfig] {J : MvaImplWithRBC} (R : MvaWithRBCRefinement J)

/-- The refinement relation from `J.withBracha` to MVA: some valid related state of `J` refines
the MVA state. -/
def brachaRefine (st : J.withBracha.State) (st_mva : MvaState) : Prop :=
  ∃ st_J, J.sem.ValidState st_J ∧ Sim st st_J ∧ R.refine st_J st_mva

omit [ConsensusCommittee] in
/-- Deterministic local steps of `J` refine zero or more local steps of MVA. -/
theorem refine_chain {st_J st_J' : J.State} {st_mva : MvaState} (hv : J.sem.ValidState st_J)
    (hm : mvaSem.ValidState st_mva) (hr : R.refine st_J st_mva)
    (hc : Relation.ReflTransGen J.DetStep st_J st_J') :
    ∃ st_mva', mvaProbLSem.Reachable [(st_mva, 1)] [(st_mva', 1)] ∧ J.sem.ValidState st_J' ∧
      mvaSem.ValidState st_mva' ∧ R.refine st_J' st_mva' := by
  induction hc with
  | refl => exact ⟨st_mva, .refl, hv, hm, hr⟩
  | @tail st_J' st_J'' _ hs ih =>
    obtain ⟨m', hreach, hv', hm', hr'⟩ := ih
    obtain ⟨D', hD', hF⟩ := R.refine_local _ _ _ hv' hm' hr' hs
    obtain ⟨⟨m'', q⟩, rfl, hr'', rfl⟩ : ∃ e, D' = [e] ∧ R.refine st_J'' e.1 ∧ (1 : ℚ) = e.2 := by
      cases hF with
      | cons hab hrest =>
        cases hrest
        exact ⟨_, rfl, hab⟩
    exact ⟨m'', hreach.trans hD', .step hv' hs.step,
      valid_reach_valid hm' (ProbSemantics.reachable_dist_single_root hD' _ List.mem_cons_self),
      hr''⟩

/-- A local step of `J.withBracha`, simulated as in `MvaImplWithRBC.sim_local`, refines zero or
more local steps of MVA. -/
theorem refines_of_sim {st_J st_J' : J.State} {st_mva : MvaState} {D : Dist J.withBracha.State}
    {D_J : Dist J.State} (hv : J.sem.ValidState st_J) (hm : mvaSem.ValidState st_mva)
    (hr : R.refine st_J st_mva) (hc : Relation.ReflTransGen J.DetStep st_J st_J')
    (hfin : D_J = [(st_J', 1)] ∨ J.LocalProbStep st_J' D_J)
    (hF : List.Forall₂ (fun e e' => Sim e.1 e'.1 ∧ e.2 = e'.2) D D_J) :
    RefinesLocalSteps R.brachaRefine st_mva D := by
  obtain ⟨m', hreach, hv', hm', hr'⟩ := R.refine_chain hv hm hr hc
  obtain ⟨D', hreach', hF', hvalid⟩ : ∃ D', mvaProbLSem.Reachable [(st_mva, 1)] D' ∧
      List.Forall₂ (fun e e' => R.refine e.1 e'.1 ∧ e.2 = e'.2) D_J D' ∧
      ∀ e ∈ D_J, J.sem.ValidState e.1 := by
    rcases hfin with rfl | hstep
    · exact ⟨[(m', 1)], hreach, .cons ⟨hr', rfl⟩ .nil, by simp [hv']⟩
    · obtain ⟨D', hD', hF'⟩ := R.refine_local _ _ _ hv' hm' hr' hstep
      exact ⟨D', hreach.trans hD', hF', fun e he => .step hv' (Step.ofLocal hstep he)⟩
  exact ⟨D', hreach', hF.trans_mem hF' fun _ b _ hb hab hbc =>
    ⟨⟨b.1, hvalid b hb, hab.1, hbc.1⟩, hab.2.trans hbc.2⟩⟩

/-- A refinement of `J` to MVA yields a refinement of `J.withBracha` (where reliable broadcast is
implemented by Bracha's algorithm) to MVA. -/
def toMvaRefinement [ConsensusAssump] : MvaRefinement J.withBracha where
  refine := R.brachaRefine
  refine_init := ⟨J.init, .init, sim_init, R.refine_init⟩
  refine_add_valid_vote nid v st st_mva _ hm := by
    rintro ⟨st_J, hv, h, hr⟩ h1 h2
    refine ⟨J.doAddValidVote nid v st_J, .step hv (.addValidVote h1 h2), ?_,
      R.refine_add_valid_vote nid v st_J st_mva hv hm hr h1 h2⟩
    refine h.step_node (J.withBracha.node_eq_of_nodes rfl) (J.base.node_eq_of_nodes rfl) ?_ rfl
      rfl (List.Subset.refl _) rfl h.asks h.crh
    change J.addValidVote nid v (J.withBracha.node st nid).1 = _
    rw [h.node]
  refine_propose nid v st st_mva _ hm := by
    rintro ⟨st_J, hv, h, hr⟩ h1 h2
    refine ⟨J.doPropose nid v st_J, .step hv (.propose h1 h2), ?_,
      R.refine_propose nid v st_J st_mva hv hm hr h1 h2⟩
    refine h.step_node (J.withBracha.node_eq_of_nodes rfl) (J.base.node_eq_of_nodes rfl) ?_ rfl
      rfl (List.Subset.refl _) rfl h.asks h.crh
    change J.propose nid v (J.withBracha.node st nid).1 = _
    rw [h.node]
  refine_local st st_mva D _ hm := by
    rintro ⟨st_J, hv, h, hr⟩ hstep
    obtain ⟨st_J', D_J, hc, hfin, hF⟩ := sim_local h hstep
    exact R.refines_of_sim hv hm hr hc hfin hF
  refine_try_return nid v st st_mva _ hm := by
    rintro ⟨st_J, hv, h, hr⟩ h1 h2 hret
    have hret' : J.tryReturn nid (J.node st_J nid) = some v := by
      rw [← h.node]
      exact hret
    obtain ⟨h3, h4, h5⟩ := R.refine_try_return nid v st_J st_mva hv hm hr h1 h2 hret'
    refine ⟨h3, h4, J.doReturn nid st_J, .step hv (.return h1 h2 hret'), ?_, h5⟩
    refine h.step_node (J.withBracha.node_eq_of_nodes rfl) (J.base.node_eq_of_nodes rfl) ?_ rfl
      rfl (List.Subset.refl _) rfl h.asks h.crh
    change J.markReturned nid (J.withBracha.node st nid).1 = _
    rw [h.node]

end MvaWithRBCRefinement

end BrachaRefinement
