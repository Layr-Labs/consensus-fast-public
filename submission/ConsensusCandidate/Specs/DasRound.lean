import ConsensusCandidate.Specs.Das
import ConsensusCandidate.Specs.TroImpl

/-!
# One round of Das et al. as a TRO implementation

Port of `specs/das/DasRound.v`, lines 435--636 (section `DasRound`), and
`refine/DasRound.v`, lines 43--68 (the delivery result).

Differences from the Rocq development:
* Rocq reliable broadcast carries typed `ConsensusVal × List ℕ` values. Lean RBC carries byte
  strings, so the serialized consensus value is length-framed and followed by a length-prefixed
  list of naturals; round-trip lemmas make this typed-to-byte adaptation explicit.
* ASKS and RBC identifiers are generalized. A round instance uses the empty tag for its one deal
  and one reliable-broadcast instance per node.
* ASKS activation is explicit in Lean, so every node activates all participants' round deals.
* Delivery is an external `TroImpl.Step`. `tryDeliver` combines Rocq's return precondition,
  not-yet-returned guard, and delivery result; `markDelivered` records the return.
-/

open Semantics Serialize

namespace Serialize

/-- Length-prefixed serialization of a list of natural numbers. -/
def encodeNatList (l : List ℕ) : ByteString :=
  encodeNat l.length ++ l.flatMap encodeNat

/-- Decode exactly `n` serialized naturals, leaving the unconsumed suffix. -/
def decodeNatListAux : ℕ → ByteString → Option (List ℕ × ByteString)
  | 0, r => some ([], r)
  | n + 1, r =>
    (decodeNat r).bind fun p =>
      (decodeNatListAux n p.2).map fun q => (p.1 :: q.1, q.2)

/-- Decode a length-prefixed list of natural numbers. -/
def decodeNatList (r : ByteString) : Option (List ℕ × ByteString) :=
  (decodeNat r).bind fun p => decodeNatListAux p.1 p.2

theorem decodeNatListAux_encode (l : List ℕ) (r : ByteString) :
    decodeNatListAux l.length (l.flatMap encodeNat ++ r) = some (l, r) := by
  induction l with
  | nil => rfl
  | cons n l ih =>
    simp only [List.length_cons, List.flatMap_cons, decodeNatListAux, List.append_assoc,
      decodeNat_encodeNat, Option.bind_some, ih, Option.map_some]

theorem decodeNatList_encodeNatList (l : List ℕ) (r : ByteString) :
    decodeNatList (encodeNatList l ++ r) = some (l, r) := by
  simp [decodeNatList, encodeNatList, List.append_assoc, decodeNat_encodeNat,
    decodeNatListAux_encode]

/-- The dealer list occupies the rest of the broadcast value. Two identifiers below 15
share one byte. A final low nibble of 15 encodes a singleton. The escape byte introduces
a counted list for the remaining identifiers, which can be arbitrary naturals. -/
def encodeDealers : List ℕ → ByteString
  | [] => []
  | [a] => if a < 15 then [(16 * a + 15).toUInt8] else 255 :: encodeNatList [a]
  | a :: b :: rest =>
    if a < 15 ∧ b < 15 then (16 * a + b).toUInt8 :: encodeDealers rest
    else 255 :: encodeNatList (a :: b :: rest)

def decodeDealers : ByteString → Option (List ℕ)
  | [] => some []
  | h :: rest =>
    if h = 255 then
      (decodeNatList rest).bind fun (ids, tail) => if tail.isEmpty then some ids else none
    else if h.toNat / 16 < 15 then
      if h.toNat % 16 = 15 then
        if rest.isEmpty then some [h.toNat / 16] else none
      else (decodeDealers rest).map fun ids => h.toNat / 16 :: h.toNat % 16 :: ids
    else none

private theorem dealerByte (a b : ℕ) (ha : a < 15) (hb : b ≤ 15) :
    (16 * a + b).toUInt8 ≠ 255 ∧ (16 * a + b).toUInt8.toNat / 16 = a ∧
      (16 * a + b).toUInt8.toNat % 16 = b := by
  have h : (16 * a + b).toUInt8.toNat = 16 * a + b := by
    change (16 * a + b) % 256 = _
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro e
    rw [e] at h
    change 255 = _ at h
    omega
  · rw [h]; omega
  · rw [h]; omega

private theorem decodeDealers_escape (ids : List ℕ) :
    decodeDealers (255 :: encodeNatList ids) = some ids := by
  have raw := decodeNatList_encodeNatList ids []
  simp only [List.append_nil] at raw
  simp [decodeDealers, raw]

theorem decodeDealers_encodeDealers : ∀ ids : List ℕ, decodeDealers (encodeDealers ids) = some ids
  | [] => rfl
  | [a] => by
    by_cases ha : a < 15
    · obtain ⟨hn, hh, hl⟩ := dealerByte a 15 ha (by decide)
      simp only [encodeDealers, if_pos ha, decodeDealers, if_neg hn, hh, hl] <;> rfl
    · simpa only [encodeDealers, if_neg ha] using decodeDealers_escape [a]
  | a :: b :: rest => by
    by_cases hab : a < 15 ∧ b < 15
    · obtain ⟨hn, hh, hl⟩ := dealerByte a b hab.1 (by omega)
      have hb : b ≠ 15 := by omega
      simp only [encodeDealers, if_pos hab, decodeDealers, if_neg hn, hh, hl, if_pos hab.1,
        if_neg hb, decodeDealers_encodeDealers rest, Option.map_some]
    · simpa only [encodeDealers, if_neg hab] using decodeDealers_escape (a :: b :: rest)

end Serialize

namespace DasRound

variable [ConsensusInputConfig]

/-- The one ASKS deal belonging to `nid` in this round instance. -/
def dealId (nid : ℕ) : DealId := (nid, [])

/-- The one reliable-broadcast instance belonging to `nid` in this round instance. -/
def rbcId (nid : ℕ) : RbcId := (nid, [])

/-- Per-node state of one round. -/
structure Node where
  validVotes : List ConsensusVal
  proposal : Option ConsensusVal
  /-- Reliably shared dealers learned by this node. -/
  dealSet : List ℕ
  /-- `(dealer, index) ↦ H(s_dealer || index)`. -/
  evalSet : Finmap fun _ : ℕ × ℕ => ℕ
  /-- Proposer-indexed RBC outputs `(value, deal set)`. -/
  rbcOutputs : Finmap fun _ : ℕ => ConsensusVal × List ℕ
  icgOutput : Option (List ℕ)
  returned : Bool

section Enc

variable [ConsensusValSerial]

/-- The encoding of values is injective. -/
theorem encode_injective {x y : ConsensusVal}
    (h : ConsensusValSerial.encode x = ConsensusValSerial.encode y) : x = y := by
  have h1 := ConsensusValSerial.decode_encode x
  rw [h, ConsensusValSerial.decode_encode y] at h1
  exact (Option.some.inj h1).symm

/-- Membership of the value with encoding `e`, by a loop over the bytes of the encodings
(`memEnc_encode`): the instance `DecidableEq ConsensusVal` of the configuration compares two
values with a closure call for each byte. -/
def memEnc (e : ByteString) : List ConsensusVal → Bool
  | [] => false
  | w :: l => BrachaNode.bytesEq (ConsensusValSerial.encode w) e || memEnc e l

theorem memEnc_encode (v : ConsensusVal) (l : List ConsensusVal) :
    memEnc (ConsensusValSerial.encode v) l = decide (v ∈ l) := by
  induction l with
  | nil => simp [memEnc]
  | cons w l ih =>
    rw [memEnc, ih, BrachaNode.bytesEq_eq]
    by_cases h : w = v
    · subst h
      simp
    · have h' : ConsensusValSerial.encode w ≠ ConsensusValSerial.encode v :=
        fun he => h (encode_injective he)
      simp [h', Ne.symm h]

/-- `List.insert` of a value, with the membership decided through the encodings (`memEnc`,
`insertEnc_eq`). -/
def insertEnc (v : ConsensusVal) (l : List ConsensusVal) : List ConsensusVal :=
  if memEnc (ConsensusValSerial.encode v) l then l else v :: l

@[simp] theorem insertEnc_eq (v : ConsensusVal) (l : List ConsensusVal) :
    insertEnc v l = l.insert v := by
  unfold insertEnc List.insert
  rw [memEnc_encode]
  simp

end Enc

namespace Node

def init : Node := ⟨[], none, [], ∅, ∅, none, false⟩

variable [ConsensusValSerial] in
/-- Add `v` to the valid votes unless it is there already. The TRO layer hands every vote of a
round again on each call, and `validVotes` is only read through membership, so a list without
repetitions decides the same while it stays as short as the set of values. The membership is
decided through the encodings of the values (`insertEnc_eq`). -/
def addValidVote (v : ConsensusVal) (s : Node) : Node :=
  { s with validVotes := insertEnc v s.validVotes }

variable [ConsensusValSerial] in
/-- Deduplicating repeated TRO votes preserves their membership exactly. -/
theorem mem_addValidVote (v w : ConsensusVal) (s : Node) :
    w ∈ (s.addValidVote v).validVotes ↔ w = v ∨ w ∈ s.validVotes := by
  simp [addValidVote]

def propose (v : ConsensusVal) (s : Node) : Node :=
  { s with proposal := some v }

def recvDeal (dealer : ℕ) (s : Node) : Node :=
  { s with dealSet := dealer :: s.dealSet }

def recvHash (dealer index value : ℕ) (s : Node) : Node :=
  { s with evalSet := s.evalSet.insert (dealer, index) value }

def recvRbc (proposer : ℕ) (value : ConsensusVal) (deals : List ℕ) (s : Node) : Node :=
  { s with rbcOutputs := s.rbcOutputs.insert proposer (value, deals) }

def recvIcg (out : List ℕ) (s : Node) : Node :=
  { s with icgOutput := some out }

def markReturned (s : Node) : Node := { s with returned := true }

/-- The per-proposer body of `das_round_node_return_pre`. -/
def ReturnItem (s : Node) (proposer : ℕ) : Prop :=
  match s.rbcOutputs.lookup proposer with
  | none => False
  | some (v, deals) =>
      v ∈ s.validVotes ∧ deals.Forall fun dealer => s.evalSet.lookup (dealer, proposer) ≠ none

instance (s : Node) : DecidablePred s.ReturnItem := fun proposer => by
  unfold ReturnItem
  split <;> infer_instance

/-- Literal port of `das_round_node_return_pre`. -/
def ReturnPre (s : Node) : Prop :=
  match s.icgOutput with
  | none => False
  | some out => out.Forall s.ReturnItem

instance (s : Node) : Decidable s.ReturnPre := by
  unfold ReturnPre
  split <;> infer_instance

/-- Rank of proposer `nid'`, computed from the dealers in `l`. -/
def rankOf [AsksConfig] (s : Node) (nid' : ℕ) (l : List ℕ) : ℕ :=
  (l.map fun d => (s.evalSet.lookup (d, nid')).getD 0).sum % asksIntMax

/-- Port of `das_round_node_deliver_result`; missing RBC entries contribute no output. -/
def deliverResult [AsksConfig] (s : Node) : Option TroOutput :=
  s.icgOutput.map fun out => out.filterMap fun proposer =>
    (s.rbcOutputs.lookup proposer).map fun p => (proposer, p.1, s.rankOf proposer p.2)

theorem deliverResult_isSome_iff [AsksConfig] (s : Node) :
    s.deliverResult.isSome ↔ s.icgOutput.isSome := by
  unfold deliverResult
  cases s.icgOutput <;> simp

theorem rankOf_lt [AsksConfig] (s : Node) (nid' : ℕ) (l : List ℕ) :
    s.rankOf nid' l < asksIntMax := by
  exact Nat.mod_lt _ asksIntMax_pos

end Node

section Serialization

variable [ConsensusValSerial]

/-- Byte serialization of the typed Rocq RBC value `(ConsensusVal × List ℕ)`. -/
def encodeRbcValue (p : ConsensusVal × List ℕ) : ByteString :=
  encodeBytes (ConsensusValSerial.encode p.1) ++ encodeDealers p.2

/-- Decode a complete serialized RBC value. -/
def decodeRbcValue (r : ByteString) : Option (ConsensusVal × List ℕ) :=
  (decodeBytes r).bind fun p =>
    (ConsensusValSerial.decode p.1).bind fun v =>
      (decodeDealers p.2).map fun ids => (v, ids)

theorem decodeRbcValue_encodeRbcValue (p : ConsensusVal × List ℕ) :
    decodeRbcValue (encodeRbcValue p) = some p := by
  obtain ⟨v, l⟩ := p
  simp [decodeRbcValue, encodeRbcValue, decodeBytes_encodeBytes,
    ConsensusValSerial.decode_encode, decodeDealers_encodeDealers]

end Serialization

section Impl

variable [ConsensusValSerial] [ConsensusParticipant] [AsksConfig]
  [Byzantine.ConsensusCommittee] [Byzantine.ConsensusNodeAssump]

/-- The decision of an RBC output: the value is searched in `validVotes` through its encoding
(`memEnc`); the dealers are checked by first-order loops, the weak quorum against their bits
(`validRbcOutput_eq`). -/
@[nospecialize] def validRbcOutput (s : Node) (proposer : ℕ) : Bool :=
  match s.rbcOutputs.lookup proposer with
  | none => false
  | some (v, deals) =>
      memEnc (ConsensusValSerial.encode v) s.validVotes &&
        (BrachaNode.nodupNat deals &&
          BrachaNode.anyBits (BrachaNode.natBits deals) Byzantine.weakQuorums &&
          BrachaNode.allMem s.dealSet deals)

omit [ConsensusParticipant] [AsksConfig] [Byzantine.ConsensusNodeAssump] in
theorem validRbcOutput_eq (s : Node) (proposer : ℕ) :
    validRbcOutput s proposer =
      match s.rbcOutputs.lookup proposer with
      | none => false
      | some (v, deals) =>
          decide (v ∈ s.validVotes ∧ deals.Nodup ∧ Byzantine.IsWeakQuorum deals ∧
            deals ⊆ s.dealSet) := by
  unfold validRbcOutput
  cases s.rbcOutputs.lookup proposer with
  | none => rfl
  | some p =>
    obtain ⟨v, deals⟩ := p
    dsimp only
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, memEnc_encode, BrachaNode.nodupNat_eq,
      BrachaNode.anyBits_natBits, BrachaNode.anySub_eq, BrachaNode.allMem_eq, and_assoc]
    exact Iff.rfl

def recvEval (e : EvalId) (value : ℕ) (s : Node) : Node :=
  if e.1.2 = [] then
    match decodeNat e.2 with
    | some (index, []) => s.recvHash e.1.1 index value
    | _ => s
  else s

def recvRbcOutput (i : RbcId) (payload : ByteString) (s : Node) : Node :=
  if i.2 = [] then
    match decodeRbcValue payload with
    | some (v, deals) => s.recvRbc i.1 v deals
    | none => s
  else s

/-- One round of Das et al., as an implementation of one TRO instance. It is not specialized, so
that its steps read the committee from the instance argument instead of rebuilding it. -/
@[nospecialize] def impl (f : ℕ) [Byzantine.StandardConfig f] : TroImpl :=
  letI : TroConfig := Das.troConfig f
  {
    NodeState := Node
    nodeInit := fun _ => Node.init
    addValidVote := fun _ v s => s.addValidVote v
    propose := fun _ v s => s.propose v
    localStep := fun _ s => s
    asksActivate := fun _ s => (s, participants.map dealId)
    asksDeal := fun nid s =>
      (s, if s.proposal.isNone || Das.inNats nid s.dealSet then [] else [[]])
    asksReconstruct := fun _ s =>
      (s, if s.icgOutput.isSome then
        (s.dealSet.filter fun d => !(participants.any fun j => (s.evalSet.lookup (d, j)).isSome)).map
          dealId
      else [])
    asksCallEval := fun _ s =>
      (s, match s.icgOutput with
        | none => []
        | some out => out.flatMap fun proposer =>
            match s.rbcOutputs.lookup proposer with
            | none => []
            | some (_, deals) => (deals.filter fun dealer =>
                (s.evalSet.lookup (dealer, proposer)).isNone).map fun dealer =>
                  (dealId dealer, encodeNat proposer))
    asksHandleDelivDeal := fun _ d s => if d.2 = [] then s.recvDeal d.1 else s
    asksHandleDelivEval := fun _ e value s => recvEval e value s
    rbcActivate := fun _ s => (s, participants.map rbcId)
    rbcBroadcast := fun _ s =>
      (s, match s.proposal with
        | none => []
        | some v =>
            let deals := s.dealSet.dedup
            if Byzantine.IsWeakQuorum deals then [([], encodeRbcValue (v, deals))] else [])
    rbcHandleDeliver := fun _ i payload s => recvRbcOutput i payload s
    icgVote := fun _ s => (s, participants.filter fun proposer => validRbcOutput s proposer)
    icgHandleOutput := fun _ out s => s.recvIcg out
    hasProposed := fun _ s => s.proposal.isSome
    -- the flag first: a round that has returned does not decide `ReturnPre` again on every step
    tryDeliver := fun _ s =>
      if s.returned = false ∧ s.ReturnPre then s.deliverResult else none
    markDelivered := fun _ s => s.markReturned
  }

end Impl

end DasRound
