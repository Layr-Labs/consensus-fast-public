import ConsensusCandidate.Specs.ICGImpl

/-!
# An implementation of index cover gather

Port of `specs/das/IndexCoverGather.v`, together with the implementations it relies on,
`specs/das/IndexGather.v` (index gather, IG) and `specs/das/ReliableAgreement.v` (reliable
agreement, RA), as a single `IcgImpl` (`IndexCoverGather.impl`).

The algorithm, at node `nid`:
* **Reliable agreement.** There is one RA instance per participant `j`.
  * Upon validating `j`, if `nid` has not withdrawn, it sends `RAVote(j)`.
  * Upon receiving `RAVote(j)` from a quorum, or `RAReady(j)` from a weak quorum, it sends
    `RAReady(j)`.
  * Upon receiving `RAReady(j)` from a quorum, instance `j` outputs. The instances that have output
    are the indices validated in index gather (`raOutputs`).
* **Withdrawal.** Once a quorum of RA instances has output, `nid` withdraws (stops voting in RA)
  and sends `Withdraw`.
* **Index gather.**
  * Once a quorum of indices is validated in IG, `nid` sends `Inform(S)`, where `S` is its current
    IG-validated set.
  * Upon receiving `Inform(S)` from `n`, once `S` is IG-validated, it sends `Ack(n)`.
  * Upon receiving `Ack(nid)` from a quorum, it sends `Prepare(S)`, where `S` is its current
    IG-validated set.
  * Once it has received, from a quorum, `Prepare` messages whose sets are IG-validated, IG outputs
    the current IG-validated set.
* **Output.** Once IG has output `out`, `Withdraw` has been received from a quorum, and `nid` has
  validated every index of `out`, `nid` outputs `out`.

Differences from the Rocq development:
* In Rocq, the ICG implementation is an application of the IG and RA specifications (`ig_app`,
  `ra_app`), and IG and RA are implemented separately. Here the three layers run inside the nodes
  of a single message-passing implementation, over authenticated channels: the originator of a
  message is its network sender, so messages do not carry their originator.
* As in `ConsensusCandidate.Specs.RBCImpl`, received messages are only recorded (`received`). All actions
  that send messages are taken in `send`; the other actions (RA outputs, IG output) in `localStep`.
* Each node sends at most one `RAVote` and one `RAReady` per RA instance, and at most one `Ack`
  per originator.
* Rocq restricts the `Inform` and `Prepare` messages of byzantine nodes to carry a quorum of
  participants. Here honest nodes ignore the malformed ones instead.
* Nodes do not record their own `Inform` and `Prepare` messages directly: they receive them through
  the network, as any other message.
-/

open Byzantine Serialize

namespace IndexCoverGather

/-! ### Messages -/

inductive Msg
  /-- Vote in the RA instance of index `j`. -/
  | raVote (j : ℕ)
  /-- Ready in the RA instance of index `j`. -/
  | raReady (j : ℕ)
  | withdraw
  /-- The IG-validated set of the sender, when it became a quorum. -/
  | inform (s : List ℕ)
  /-- Acknowledgement of the `Inform` message of node `dest`. -/
  | ack (dest : ℕ)
  /-- The IG-validated set of the sender, when it received `Ack` from a quorum. -/
  | prepare (s : List ℕ)
  deriving DecidableEq

/-- Length-prefixed encoding of lists of natural numbers. -/
def encodeNats (s : List ℕ) : ByteString := encodeNat s.length ++ s.flatMap encodeNat

def decodeNatsAux : ℕ → ByteString → Option (List ℕ × ByteString)
  | 0, r => some ([], r)
  | n + 1, r => (decodeNat r).bind fun p => (decodeNatsAux n p.2).map fun q => (p.1 :: q.1, q.2)

def decodeNats (r : ByteString) : Option (List ℕ × ByteString) :=
  (decodeNat r).bind fun p => decodeNatsAux p.1 p.2

theorem decodeNatsAux_flatMap (s : List ℕ) (r : ByteString) :
    decodeNatsAux s.length (s.flatMap encodeNat ++ r) = some (s, r) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp [decodeNatsAux, List.flatMap_cons, List.append_assoc, decodeNat_encodeNat, ih]

theorem decodeNats_encodeNats (s : List ℕ) (r : ByteString) :
    decodeNats (encodeNats s ++ r) = some (s, r) := by
  simp [decodeNats, encodeNats, List.append_assoc, decodeNat_encodeNat, decodeNatsAux_flatMap]

namespace Msg

def encode : Msg → ByteString
  | raVote j => 0 :: encodeNat j
  | raReady j => 1 :: encodeNat j
  | withdraw => [2]
  | inform s => 3 :: encodeNats s
  | ack dest => 4 :: encodeNat dest
  | prepare s => 5 :: encodeNats s

def decode : ByteString → Option Msg
  | 0 :: r => (decodeNat r).map fun p => raVote p.1
  | 1 :: r => (decodeNat r).map fun p => raReady p.1
  | 2 :: _ => some withdraw
  | 3 :: r => (decodeNats r).map fun p => inform p.1
  | 4 :: r => (decodeNat r).map fun p => ack p.1
  | 5 :: r => (decodeNats r).map fun p => prepare p.1
  | _ => none

theorem decode_encode (m : Msg) : decode m.encode = some m := by
  have hn := fun n => by simpa using decodeNat_encodeNat n []
  have hs := fun s => by simpa using decodeNats_encodeNats s []
  cases m <;> simp [encode, decode, hn, hs]

end Msg

/-! ### Node states -/

structure Node where
  /-- The indices validated by the node (ICG votes). -/
  validVotes : List ℕ
  /-- The messages received so far, with their originators. -/
  received : List (ℕ × Msg)
  /-- The RA instances in which the node has sent `RAVote`. -/
  raVoted : List ℕ
  /-- The RA instances in which the node has sent `RAReady`. -/
  raReadied : List ℕ
  /-- The RA instances that have output at the node: the indices validated in IG. -/
  raOutputs : List ℕ
  withdrawn : Bool
  informSent : Bool
  /-- The nodes whose `Inform` message the node has acknowledged. -/
  acked : List ℕ
  prepareSent : Bool
  /-- The output of IG, once IG has output. -/
  igOutput : Option (List ℕ)
  /-- Whether the node has output (in ICG). -/
  output : Bool

namespace Node

def init : Node where
  validVotes := []
  received := []
  raVoted := []
  raReadied := []
  raOutputs := []
  withdrawn := false
  informSent := false
  acked := []
  prepareSent := false
  igOutput := none
  output := false

/-- `o` is some list included in `l`. -/
def includedIn (o : Option (List ℕ)) (l : List ℕ) : Bool :=
  match o with
  | some s => s.all (· ∈ l)
  | none => false

/-- The originators of the entries `m` of the log `l`, in one pass and as bits: bit `k` of the
result is set for every entry `(k, m)` of `l`, and for every bit set in `acc`. -/
def msgBits (m : Msg) : ℕ → List (ℕ × Msg) → ℕ
  | acc, [] => acc
  | acc, e :: l => msgBits m (if e.2 = m then acc ||| BrachaNode.pow2 e.1 else acc) l

theorem testBit_msgBits (m : Msg) (n acc : ℕ) (l : List (ℕ × Msg)) :
    (msgBits m acc l).testBit n = (acc.testBit n || decide ((n, m) ∈ l)) := by
  induction l generalizing acc with
  | nil => simp [msgBits]
  | cons e l ih =>
    obtain ⟨k, m'⟩ := e
    rw [msgBits, ih]
    by_cases h : m' = m
    · subst h
      by_cases hk : k = n
      · subst hk
        simp [Nat.testBit_or]
      · simp [Nat.testBit_or, hk, Ne.symm hk]
    · simp [h, Ne.symm h]

/-- The originators of the `RAVote(j)` entries (first component) and of the `RAReady(j)` entries
(second component) of the log `l`, in one pass and as bits, or-ed into `v` and `r`. The message of
each entry is matched by constructor instead of being compared with the instance `DecidableEq Msg`
(`raBits_eq`). -/
def raBits (j : ℕ) : ℕ → ℕ → List (ℕ × Msg) → ℕ × ℕ
  | v, r, [] => (v, r)
  | v, r, (k, .raVote i) :: l => raBits j (if i = j then v ||| BrachaNode.pow2 k else v) r l
  | v, r, (k, .raReady i) :: l => raBits j v (if i = j then r ||| BrachaNode.pow2 k else r) l
  | v, r, (_, .withdraw) :: l => raBits j v r l
  | v, r, (_, .inform _) :: l => raBits j v r l
  | v, r, (_, .ack _) :: l => raBits j v r l
  | v, r, (_, .prepare _) :: l => raBits j v r l

theorem raBits_eq (j v r : ℕ) (l : List (ℕ × Msg)) :
    raBits j v r l = (msgBits (.raVote j) v l, msgBits (.raReady j) r l) := by
  induction l generalizing v r with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨k, m⟩ := e
    cases m <;> simp [raBits, msgBits, ih]

variable [ConsensusParticipant] [ConsensusCommittee]

/-- The participants from which `m` has been received. -/
def senders (b : Node) (m : Msg) : List ℕ := participants.filter fun n => (n, m) ∈ b.received

omit [ConsensusCommittee] in
/-- `senders`, with one pass over the log. -/
theorem senders_eq_bits (b : Node) (m : Msg) :
    b.senders m = BrachaNode.among (msgBits m 0 b.received) participants := by
  rw [BrachaNode.among_eq]
  unfold senders
  refine List.filter_congr fun n _ => ?_
  simp [testBit_msgBits]

/-- A set carried by `Inform` or `Prepare` is well-formed if it is a quorum of participants. -/
def WellFormed (s : List ℕ) : Prop := IsQuorum s ∧ ∀ n ∈ s, n ∈ participants

instance (s : List ℕ) : Decidable (WellFormed s) := by unfold WellFormed; infer_instance

/-- The set of the last well-formed `Inform` message received from `src`. -/
def informOf (b : Node) (src : ℕ) : Option (List ℕ) :=
  b.received.findSome? fun
    | (n, .inform s) => if n = src ∧ WellFormed s then some s else none
    | _ => none

/-- The set of the last well-formed `Prepare` message received from `src`. -/
def prepareOf (b : Node) (src : ℕ) : Option (List ℕ) :=
  b.received.findSome? fun
    | (n, .prepare s) => if n = src ∧ WellFormed s then some s else none
    | _ => none

/-- The participants whose `Prepare` set is IG-validated. -/
def prepared (b : Node) : List ℕ :=
  participants.filter fun n => includedIn (b.prepareOf n) b.raOutputs

/-! #### Local steps -/

/-- Decide the original RA output guard by scanning the Ready senders once and checking the
complete supplied quorum list. -/
@[nospecialize] def raOutputB (b : Node) (j : ℕ) : Bool :=
  !BrachaNode.memNat j b.raOutputs &&
    BrachaNode.anyBits (msgBits (.raReady j) 0 b.received &&& BrachaNode.natBits participants)
      quorums

theorem raOutputB_iff (b : Node) (j : ℕ) :
    b.raOutputB j = true ↔ j ∉ b.raOutputs ∧ IsQuorum (b.senders (.raReady j)) := by
  simp only [raOutputB, BrachaNode.anyBits_among, ← senders_eq_bits,
    BrachaNode.memNat_eq, BrachaNode.anySub_eq, Bool.and_eq_true,
    Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq, decide_eq_false_iff_not, IsQuorum]

/-- RA instance `j` outputs, if `RAReady(j)` has been received from a quorum. -/
def raOutputStep (b : Node) (j : ℕ) : Node :=
  @ite _ (j ∉ b.raOutputs ∧ IsQuorum (b.senders (.raReady j)))
    (decidable_of_iff _ (raOutputB_iff b j))
    { b with raOutputs := b.raOutputs ++ [j] }
    b

/-- IG outputs the IG-validated set, if a quorum of `Prepare` sets are IG-validated. -/
@[nospecialize] def igOutputStep (b : Node) : Node :=
  if b.igOutput = none ∧ IsQuorum b.prepared then { b with igOutput := some b.raOutputs } else b

/-! #### Sending. Each step accumulates the messages to send in the second component. -/

/-- Vote in the RA instance of a validated index `j`, if the node has not withdrawn. -/
def raVoteStep (p : Node × List Msg) (j : ℕ) : Node × List Msg :=
  if j ∈ p.1.validVotes ∧ j ∉ p.1.raVoted ∧ p.1.withdrawn = false then
    ({ p.1 with raVoted := j :: p.1.raVoted }, .raVote j :: p.2)
  else p

/-- Send `RAReady(j)`, if `RAVote(j)` has been received from a quorum or `RAReady(j)` from a weak
quorum. The specification of `raReadyStep` (`raReadyStep_eq`). -/
def raReadyStepSpec (p : Node × List Msg) (j : ℕ) : Node × List Msg :=
  if j ∉ p.1.raReadied ∧
      (IsQuorum (p.1.senders (.raVote j)) ∨ IsWeakQuorum (p.1.senders (.raReady j))) then
    ({ p.1 with raReadied := j :: p.1.raReadied }, .raReady j :: p.2)
  else p

omit [ConsensusParticipant] in
theorem anySub_quorums (E : List ℕ) : BrachaNode.anySub E quorums = decide (IsQuorum E) :=
  (BrachaNode.anySub_eq E quorums).trans (decide_eq_decide.2 Iff.rfl)

omit [ConsensusParticipant] in
theorem anySub_weakQuorums (E : List ℕ) :
    BrachaNode.anySub E weakQuorums = decide (IsWeakQuorum E) :=
  (BrachaNode.anySub_eq E weakQuorums).trans (decide_eq_decide.2 Iff.rfl)

/-- The condition on the senders in `raReadyStepSpec`, from the bits `q` of `raBits`, without
building the sender lists (`BrachaNode.anyBits_among`). -/
def raReadyB (q : ℕ × ℕ) : Bool :=
  BrachaNode.anyBits (q.1 &&& BrachaNode.natBits participants) quorums ||
    BrachaNode.anyBits (q.2 &&& BrachaNode.natBits participants) weakQuorums

/-- `raReadyStepSpec`, with the senders of both messages found in one pass over the log
(`raBits_eq`, `senders_eq_bits`) instead of one search of the log for each participant. It is not
specialized: the committee lists are read from the instance argument instead of being rebuilt. -/
@[nospecialize] def raReadyStep (p : Node × List Msg) (j : ℕ) : Node × List Msg :=
  if j ∉ p.1.raReadied ∧ raReadyB (raBits j 0 0 p.1.received) = true then
    ({ p.1 with raReadied := j :: p.1.raReadied }, .raReady j :: p.2)
  else p

theorem raReadyStep_eq (p : Node × List Msg) (j : ℕ) : raReadyStep p j = raReadyStepSpec p j := by
  unfold raReadyStep raReadyStepSpec
  refine if_congr (and_congr Iff.rfl ?_) rfl rfl
  simp only [raReadyB, BrachaNode.anyBits_among, raBits_eq, ← senders_eq_bits, anySub_quorums,
    anySub_weakQuorums, Bool.or_eq_true, decide_eq_true_eq]

/-- Withdraw, once a quorum of RA instances has output. -/
@[nospecialize] def withdrawStep (p : Node × List Msg) : Node × List Msg :=
  if p.1.withdrawn = false ∧ IsQuorum p.1.raOutputs then
    ({ p.1 with withdrawn := true }, .withdraw :: p.2)
  else p

/-- Send `Inform`, once the IG-validated set is a quorum. -/
@[nospecialize] def informStep (p : Node × List Msg) : Node × List Msg :=
  if p.1.informSent = false ∧ IsQuorum p.1.raOutputs then
    ({ p.1 with informSent := true }, .inform p.1.raOutputs :: p.2)
  else p

/-- Acknowledge the `Inform` message of `src`, once its set is IG-validated. -/
def ackStep (p : Node × List Msg) (src : ℕ) : Node × List Msg :=
  if src ∉ p.1.acked ∧ includedIn (p.1.informOf src) p.1.raOutputs = true then
    ({ p.1 with acked := src :: p.1.acked }, .ack src :: p.2)
  else p

/-- Send `Prepare`, once `Ack(nid)` has been received from a quorum. -/
@[nospecialize] def prepareStep (nid : ℕ) (p : Node × List Msg) : Node × List Msg :=
  if p.1.prepareSent = false ∧ IsQuorum (p.1.senders (.ack nid)) then
    ({ p.1 with prepareSent := true }, .prepare p.1.raOutputs :: p.2)
  else p

/-! #### Handlers -/

/-- Add the index `j` to the valid votes unless it is there already. The enclosing layers hand
every vote again on each call, and `validVotes` is only read through membership, so a list without
repetitions decides the same while it stays as short as the set of indices. -/
def addValidVote (_ : ℕ) (j : ℕ) (b : Node) : Node := { b with validVotes := b.validVotes.insert j }

/-- Deduplicating repeated ICG votes preserves their membership exactly. -/
theorem mem_addValidVote (nid j k : ℕ) (b : Node) :
    k ∈ (addValidVote nid j b).validVotes ↔ k = j ∨ k ∈ b.validVotes := by
  simp [addValidVote]

/-- Record a received message (and discard it if it does not parse). -/
def handleMsg (_ : ℕ) (msg : Message) (b : Node) : Node :=
  match Msg.decode msg.2 with
  | some m => { b with received := (msg.1, m) :: b.received }
  | none => b

/-- The RA instances output when they can, then IG outputs if it can. -/
def localStep (_ : ℕ) (b : Node) : Node := igOutputStep (participants.foldl raOutputStep b)

/-- Node `nid` votes and sends `RAReady` in the RA instances, withdraws, and takes the steps of IG
that send messages. Returns the new state and the messages to send (in reverse order). -/
def sendSteps (nid : ℕ) (b : Node) : Node × List Msg :=
  let p1 := participants.foldl raVoteStep (b, [])
  let p2 := participants.foldl raReadyStep p1
  let p3 := informStep (withdrawStep p2)
  prepareStep nid (participants.foldl ackStep p3)

def send (nid : ℕ) (b : Node) : Node × List ByteString :=
  let p := sendSteps nid b
  (p.1, p.2.reverse.map Msg.encode)

/-- Output the output of IG, once `Withdraw` has been received from a quorum and every index of the
output has been validated. -/
@[nospecialize] def tryOutput (_ : ℕ) (b : Node) : Option (List ℕ) :=
  if b.output = false ∧ IsQuorum (b.senders .withdraw) then
    match b.igOutput with
    | some out => if ∀ n ∈ out, n ∈ b.validVotes then some out else none
    | none => none
  else none

def markOutput (_ : ℕ) (b : Node) : Node := { b with output := true }

end Node

variable [ConsensusParticipant] [ConsensusCommittee]

/-- The implementation of ICG. -/
def impl : IcgImpl where
  NodeState := Node
  nodeInit _ := Node.init
  addValidVote := Node.addValidVote
  handleMsg := Node.handleMsg
  localStep := Node.localStep
  send := Node.send
  tryOutput := Node.tryOutput
  markOutput := Node.markOutput

end IndexCoverGather
