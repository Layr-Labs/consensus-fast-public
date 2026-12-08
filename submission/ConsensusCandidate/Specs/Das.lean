import Consensus.Model.Serialization
import Consensus.Model.ConfigByzantineStandard
import ConsensusCandidate.Specs.MvaImplWithTRO

/-!
# The Das protocol

Port of `specs/das/Das.v` (section `Das`), `specs/das/ASKSSpec.v` (`das_tro_config`) and the
return function of `refine/Das.v` (`das_find_committed`, `das_node_return_result`).

The Das protocol implements MVA (`Consensus.Support.MVA`) on top of reliable broadcast
(`ConsensusCandidate.Specs.RBC`) and the threshold ranking oracle (`ConsensusCandidate.Specs.TRO`), as an
`MvaImplWithRbcTro`. Each round `r` uses two reliable broadcast instances per node (RBC1 and
RBC2) and one TRO instance:
* RBC1 input (`Node.rbc1Input`): in round `0` the node's proposal; in round `r + 1` the value
  committed or maybe committed in round `r`, or the proposal if round `r` is uncommitted.
* TRO votes (`Node.troVotes`): valid values output by some RBC1 instance of round `r`, which in
  round `r + 1` must moreover be compatible with the decision of round `r`.
* TRO proposal (`Node.troProposal`): the value output by the node's own RBC1 instance of round `r`.
* RBC2 input (`Node.rbc2Input`): the value of a maximal-rank entry of the TRO output of round `r`.
* Decisions (`Node.decideRound`): once a quorum of RBC2 outputs of round `r` is known, the round is
  committed (a quorum of equal outputs), maybe committed (the outputs that differ from some value do
  not form a weak quorum) or uncommitted. If round `r` is committed or maybe committed to `x`, then
  in round `r + 1` the node ignores the RBC2 outputs different from `x` (`Node.adopted`), so that
  once TRO converges in some round, the honest nodes commit in the next round instead of being kept
  maybe-committing by byzantine RBC2 inputs.
* A node stops proposing in TRO once it has committed in some round: by the liveness of RBC, the
  other honest nodes will see the same quorum of RBC2 outputs and commit.

A node returns a locally validated value committed in some round (`Node.findCommitted`).

Differences from the Rocq development:
* The Rocq `tro_rbc_app` record, with nondeterministically scheduled `Prop`-valued handler
  preconditions and decision steps (`das_l_transition`), is replaced by handlers: the RBC and TRO
  requests are computed by `rbcActivate`, `rbcBroadcast`, `troActivate`, `troAddValidVote` and
  `troPropose`, and
  `localStep` makes all decisions at once (`Node.decideRound`). The input rules are functional
  forms of the Rocq preconditions (`tro_rbc_app_rbc1_input_pre`, ...), and the handlers fire every
  time they are scheduled, so they must be harmless when repeated: `RbcState.broadcastAll` skips
  instances that already have a value, `TroState.proposeAll` skips rounds where the node has
  already proposed, and repeated TRO votes and RBC and TRO activations only add duplicate entries to
  lists, as repeated Rocq steps do. `Node.decideRound` is idempotent (`decideRound_idem`).
* Rocq quantifies the input rules and decisions over all rounds and has no RBC or TRO
  activations. Here a node acts on its activated rounds `r ≤ actRound` (`Node.rounds`): the
  handlers, the decisions and the return only consider these rounds, and the node activates their
  RBC and TRO instances; broadcasts, deliveries, TRO votes and proposals in rounds that are not
  activated yet are dropped. No action is lost: every input rule of round `r + 1` requires a
  decision in round `r`, and RBC2 inputs of round `r` require the TRO output of round `r`.
* A node may activate round `r + 1` once it has received the TRO output of round `r`, or round
  `r` once it has received `<Activated, r>` from a weak quorum (`f + 1`) of participants
  (`Node.targetRound`). Before activating new rounds, it broadcasts `<Activated, r>` for each of
  them, in the same `send` step (`Node.activate`). A node lagging behind thus catches up in one
  message delay instead of going through the rounds one TRO output at a time. A weak quorum
  contains an honest node, so by induction an honest node activates round `r + 1` only once some
  honest node has received the TRO output of round `r`, which needs a core of `2f + 1` proposers,
  hence the participation of honest nodes that have activated round `r`: byzantine nodes cannot make
  honest nodes act on arbitrarily many rounds. The rounds are not based on the RBC2 outputs (Rocq's
  `das_node_max_round`): a byzantine node can broadcast an RBC2 value in any round.
* Rocq's `tro_rbc_app_rbc2_input_pre` is an existential over the maximal-rank entries of the TRO
  output; `Node.rbc2Input` picks the first such entry in list order.
* Rounds are decided in order: round `r + 1` is decided only once round `r` is decided
  (`Node.prevDecided`), so that the value adopted in round `r + 1` (`Node.adopted`) is known. A
  node lagging behind still decides all its rounds in one `decideAll`, which goes through the rounds
  in increasing order. This makes the decisions of a node a function of its views, which the
  liveness proof needs (`Das.Node.decision_transfer`).
* The decision steps are made in a fixed order: commit, else maybe commit, else uncommitted. The
  values satisfying `CommitPre` / `MaybeCommitPre` are searched among the RBC2 outputs of the
  round (in the standard configuration, they all appear there, and at most one value satisfies
  `MaybeCommitPre`). A maybe-commit of `v` is skipped when the round is already committed to `v`,
  as in `das_step_decide_maybecommit`.
* Rocq does not ignore RBC2 outputs and keeps proposing after a commit. Ignoring the RBC2 outputs
  different from the adopted value `x` restricts the decision steps to committing `x`
  (`Node.decideRound`): every decision made is one of the Rocq decision steps.
* The two RBC instances of round `r` of sender `s` are the `RbcId`s `(s, 1 :: encodeNat r)` (RBC1)
  and `(s, 2 :: encodeNat r)` (RBC2), and values are serialized with `ConsensusValSerial`.
  Deliveries that cannot be decoded are ignored.
* The nested `FastNatMap`s are `Finmap`s: `rbc1Outputs` and `rbc2Outputs` are keyed by
  `(round, sender)`, a missing key being Rocq's `None`; `troOutputs` maps a round to its TRO
  output, and `decisions` defaults to `undecided` (`Node.decision`).
* Proposals go through the `propose` handler, which ignores a second proposal
  (`das_step_propose` requires `das_node_proposal = None`). Returning uses the committed value
  found by `Node.findCommitted` only when that same value is in the node's local `validVotes`,
  followed by the explicit top-level return step, whose `markReturned` handler applies
  `Node.setReturned` as in Rocq's `das_node_return`. This additional guard is required by the MVA
  return contract; the Rocq Das return step and refinement precondition need the corresponding
  local-validation premise.
* `das_tro_config` is the definition `Das.troConfig f` (not a global instance, since `f` cannot be
  inferred). The `tro_info_t` of TRO is dropped, as in `ConsensusCandidate.Specs.TRO`.
* `Node.troProposal` takes the node identifier as an explicit argument, since the node state does
  not record it.
-/

open Semantics Serialize

namespace Das

/-- Port of `das_tro_config`: the core has `2f + 1` proposers, and ranks are in
`[0, asksIntMax)`. -/
@[instance_reducible] def troConfig (f : ℕ) [ConsensusParticipant] [Byzantine.ConsensusCommittee]
    [Byzantine.StandardConfig f] [AsksConfig] : TroConfig where
  coreSize := 2 * f + 1
  coreSize_le := by
    rw [Byzantine.StandardConfig.participants_eq (f := f), List.dedup_eq_self.2 List.nodup_range,
      List.length_range]
    omega
  rankLim := asksIntMax
  rankLim_pos := asksIntMax_pos

/-! ### Instance identifiers -/

/-- The RBC1 instance of round `r` of `sender`. -/
def rbc1Id (sender r : ℕ) : RbcId := (sender, 1 :: encodeNat r)

/-- The RBC2 instance of round `r` of `sender`. -/
def rbc2Id (sender r : ℕ) : RbcId := (sender, 2 :: encodeNat r)

theorem rbc1Id_ne_rbc2Id (s r s' r' : ℕ) : rbc1Id s r ≠ rbc2Id s' r' := by
  simp [rbc1Id, rbc2Id]

theorem encodeNat_injective : Function.Injective encodeNat := by
  intro a b h
  have ha := decodeNat_encodeNat a []
  rw [h, decodeNat_encodeNat] at ha
  exact (Prod.mk.inj (Option.some.inj ha)).1.symm

theorem rbc1Id_injective : Function.Injective (fun p : ℕ × ℕ => rbc1Id p.1 p.2) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [rbc1Id, Prod.mk.injEq, List.cons.injEq, true_and] at h
  rw [h.1, encodeNat_injective h.2]

theorem rbc2Id_injective : Function.Injective (fun p : ℕ × ℕ => rbc2Id p.1 p.2) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [rbc2Id, Prod.mk.injEq, List.cons.injEq, true_and] at h
  rw [h.1, encodeNat_injective h.2]

/-- Parse the tag of an instance: its kind byte and its round. -/
def decodeTag : ByteString → Option (UInt8 × ℕ)
  | [] => none
  | b :: bs =>
    match decodeNat bs with
    | some (r, []) => some (b, r)
    | _ => none

theorem decodeTag_rbc1Id (s r : ℕ) : decodeTag (rbc1Id s r).2 = some (1, r) := by
  have := decodeNat_encodeNat r []
  rw [List.append_nil] at this
  simp [rbc1Id, decodeTag, this]

theorem decodeTag_rbc2Id (s r : ℕ) : decodeTag (rbc2Id s r).2 = some (2, r) := by
  have := decodeNat_encodeNat r []
  rw [List.append_nil] at this
  simp [rbc2Id, decodeTag, this]

/-! ### Lookups and quorum tests -/

/-- Equality of pairs of natural numbers, decided component by component. The compiled instance
`DecidableEq (ℕ × ℕ)` of the core library calls the instances of the components through closures,
allocated for each comparison. It is the same decision (`pairDecEq_eq`). -/
@[inline] def pairDecEq : DecidableEq (ℕ × ℕ) := fun a b =>
  if h1 : a.1 = b.1 then
    if h2 : a.2 = b.2 then isTrue (Prod.ext h1 h2)
    else isFalse fun e => h2 (congrArg Prod.snd e)
  else isFalse fun e => h1 (congrArg Prod.fst e)

theorem pairDecEq_eq : pairDecEq = (inferInstance : DecidableEq (ℕ × ℕ)) := by
  funext a b
  exact Subsingleton.elim _ _

/-- `Finmap.lookup` for keys that are pairs of natural numbers, with the keys compared by
`pairDecEq` (`lookupNN_eq`). -/
def lookupNN {β : Type} (k : ℕ × ℕ) (m : Finmap fun _ : ℕ × ℕ => β) : Option β :=
  @Finmap.lookup _ _ pairDecEq k m

theorem lookupNN_eq {β : Type} (k : ℕ × ℕ) (m : Finmap fun _ : ℕ × ℕ => β) :
    lookupNN k m = m.lookup k := by
  unfold lookupNN
  rw [pairDecEq_eq]
  all_goals rfl

/-- `x ∈ l`, decided by a loop over `l` (`inNats_iff`). -/
def inNats (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: l => decide (x = y) || inNats x l

theorem inNats_iff (x : ℕ) (l : List ℕ) : inNats x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [inNats]
  | cons y l ih => simp [inNats, ih]

/-- `q ⊆ l`, decided by a loop over `q` (`subNats_iff`). -/
def subNats (l : List ℕ) : List ℕ → Bool
  | [] => true
  | x :: q => inNats x l && subNats l q

theorem subNats_iff (l q : List ℕ) : subNats l q = true ↔ q ⊆ l := by
  induction q with
  | nil => simp [subNats]
  | cons x q ih => simp [subNats, inNats_iff, ih]

/-- Some list of `qs` is included in `l`, decided by a loop over `qs` (`anySubNats_iff`). -/
def anySubNats (l : List ℕ) : List (List ℕ) → Bool
  | [] => false
  | q :: qs => subNats l q || anySubNats l qs

theorem anySubNats_iff (l : List ℕ) (qs : List (List ℕ)) :
    anySubNats l qs = true ↔ ∃ q ∈ qs, q ⊆ l := by
  induction qs with
  | nil => simp [anySubNats]
  | cons q qs ih =>
    simp only [anySubNats, Bool.or_eq_true, subNats_iff, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨q', hq', h⟩)
      · exact ⟨q, Or.inl rfl, h⟩
      · exact ⟨q', Or.inr hq', h⟩
    · rintro ⟨q', rfl | hq', h⟩
      · exact Or.inl h
      · exact Or.inr ⟨q', hq', h⟩

/-- `decide (IsQuorum l)`, by loops over the quorums and their members (`isQuorumB_eq`). The
compiled decision of the committee goes through `List.any`, `List.all` and `List.elem` with
closures. -/
def isQuorumB [Byzantine.ConsensusCommittee] (l : List ℕ) : Bool :=
  anySubNats l Byzantine.ConsensusCommittee.quorums

theorem isQuorumB_eq [Byzantine.ConsensusCommittee] (l : List ℕ) :
    isQuorumB l = decide (Byzantine.IsQuorum l) := by
  have h := anySubNats_iff l Byzantine.ConsensusCommittee.quorums
  by_cases hq : Byzantine.IsQuorum l
  · rw [decide_eq_true hq]
    exact h.2 hq
  · rw [decide_eq_false hq]
    exact Bool.eq_false_iff.2 fun h' => hq (h.1 h')

/-- `decide (IsWeakQuorum l)`, by loops over the weak quorums and their members
(`isWeakQuorumB_eq`). -/
def isWeakQuorumB [Byzantine.ConsensusCommittee] (l : List ℕ) : Bool :=
  anySubNats l Byzantine.ConsensusCommittee.weakQuorums

theorem isWeakQuorumB_eq [Byzantine.ConsensusCommittee] (l : List ℕ) :
    isWeakQuorumB l = decide (Byzantine.IsWeakQuorum l) := by
  have h := anySubNats_iff l Byzantine.ConsensusCommittee.weakQuorums
  by_cases hq : Byzantine.IsWeakQuorum l
  · rw [decide_eq_true hq]
    exact h.2 hq
  · rw [decide_eq_false hq]
    exact Bool.eq_false_iff.2 fun h' => hq (h.1 h')

theorem find?_congr_mem {α : Type} {p q : α → Bool} {l : List α}
    (h : ∀ x ∈ l, p x = q x) : l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.find?_cons, List.find?_cons, h a List.mem_cons_self,
      ih fun x hx => h x (List.mem_cons_of_mem a hx)]

/-! ### Node state -/

section Protocol

variable [ConsensusInputConfig]

/-- Port of `das_decision`. Before a quorum of RBC2 outputs is known, a round is undecided. -/
inductive Decision
  | undecided
  | uncommitted
  | maybeCommitted (x : ConsensusVal)
  | committed (x : ConsensusVal)
  deriving DecidableEq

/-- The state of the lock of round `0`. Each node sends a candidate, and then a mark: a value that is
the candidate of a quorum, or none. A value marked by a quorum is decided. Before RBC2 of round `0`,
each node locks a value, and if a value is decided, all honest nodes lock it. -/
structure Lock where
  /-- The candidate of the node, once sent. -/
  cand : Option ConsensusVal
  /-- The first candidate received from each node, as `(sender, value)`. -/
  candMsgs : List (ℕ × ConsensusVal)
  /-- The mark of the node, once sent. -/
  mark : Option (Option ConsensusVal)
  /-- The first mark received from each node, as `(sender, mark)`. -/
  markMsgs : List (ℕ × Option ConsensusVal)
  /-- Senders that have sent a compact `MarkSelf` message (`[12]`). -/
  markSelfMsgs : List ℕ
  /-- Senders that have sent a compact `CandEarly` message (`[15]`). -/
  candEarlyMsgs : List ℕ
  /-- Senders that have sent a compact `CandBallot` message (`[16]`). -/
  candBallotMsgs : List ℕ
  /-- Senders that have sent a compact `CandSelf` message (`[20]`). -/
  candSelfMsgs : List ℕ
  /-- The locked value, broadcast in RBC2 of round `0`. -/
  value : Option ConsensusVal

/-- A ballot `(S, v)`: the node has the valid inputs of the nodes in `S`, and the first is `v`. -/
abbrev Ballot := List ℕ × ConsensusVal

/-- The state of the group decision of round `0`. A node that does not have the inputs of all
participants casts a ballot `(S, v)`. A member of `S` commits to it when all members have cast the same
ballot, and it is decided when all members have committed to it. -/
structure Group where
  /-- The ballot of the node, once cast. -/
  ballot : Option Ballot
  /-- The first ballot received from each node, as `(sender, ballot)`. -/
  ballotMsgs : List (ℕ × Ballot)
  /-- The state of the node, once fixed: the ballot it has committed to, or `none`. -/
  state : Option (Option Ballot)
  /-- The first state received from each node, as `(sender, state)`. -/
  stateMsgs : List (ℕ × Option Ballot)
  /-- Senders that have sent a compact `StateConfirm` (`[]`) committing to their cast ballot. -/
  confirmMsgs : List ℕ
  /-- First compact `CastEarly` (`[18, m]`) received from each sender, as `(sender, members)`. -/
  castEarlyMsgs : List (ℕ × List ℕ)
  /-- First compact `CastSelf` (`[19, m]`) received from each sender, as `(sender, members)`. -/
  castSelfMsgs : List (ℕ × List ℕ)

/-- The state of the fast choice of round `0`. -/
structure Fast where
  /-- The first input received from each node, as `(sender, value)`. -/
  inMsgs : List (ℕ × ConsensusVal)
  /-- Senders whose 1-byte FIFO flush (`[2]`) has been received. -/
  flushMsgs : List ℕ
  /-- Whether the node has sent its input. -/
  inSent : Bool
  /-- Whether the node has sent its 1-byte FIFO flush (`[2]`) or early vote. -/
  flushSent : Bool
  /-- Early vote for the first participant's validated input, once cast. -/
  early : Option ConsensusVal
  /-- The first early vote received from each node, as `(sender, value)`. -/
  earlyMsgs : List (ℕ × ConsensusVal)
  /-- Senders that have sent a compact `EarlySelf` message (`[17]`). -/
  earlySelfMsgs : List ℕ
  /-- Senders that have sent a compact `DecEarly` message (`[21]`). -/
  decEarlyMsgs : List ℕ
  /-- Senders that have sent a compact `VoteEarly` (`[14]`) confirming their early vote. -/
  voteEarlyMsgs : List ℕ
  /-- The value chosen for RBC2 of round `0`, once chosen. -/
  pick : Option ConsensusVal
  /-- The vote of the node, once cast: a value, or `none` for a blank vote. -/
  vote : Option (Option ConsensusVal)
  /-- The first vote received from each node, as `(sender, vote)`. -/
  voteMsgs : List (ℕ × Option ConsensusVal)
  grp : Group
  lock : Lock
  /-- Number of sends after passing vote-quorum before activating fallback rounds. -/
  wait : ℕ

/-- Number of post-vote-quorum sends to give the optimistic fast path before starting fallback rounds. -/
def fallbackTicks : ℕ := 50

/-- Port of `das_node_state`. -/
structure Node where
  validVotes : List ConsensusVal
  proposal : Option ConsensusVal
  /-- The TRO output of each round. -/
  troOutputs : Finmap fun _ : ℕ => TroOutput
  /-- The RBC1 outputs, keyed by `(round, sender)`. -/
  rbc1Outputs : Finmap fun _ : ℕ × ℕ => ConsensusVal
  /-- The RBC2 outputs, keyed by `(round, sender)`. -/
  rbc2Outputs : Finmap fun _ : ℕ × ℕ => ConsensusVal
  decisions : Finmap fun _ : ℕ => Decision
  /-- All received TRO outputs are in rounds below `troMaxRound`. -/
  troMaxRound : ℕ
  /-- The node has activated the rounds `r ≤ actRound`. -/
  actRound : ℕ
  /-- The received `Activated` messages, as `(round, sender)`. -/
  actMsgs : List (ℕ × ℕ)
  returned : Bool
  fast : Fast

/-- Equality of byte strings, by a loop over the bytes. Values are compared through their encodings
(`encode_inj_iff`) where the instance `DecidableEq ConsensusVal` of the configuration is slower. -/
def bytesEqual : ByteString → ByteString → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: as, c :: cs => decide (a = c) && bytesEqual as cs

theorem bytesEqual_eq (a c : ByteString) : bytesEqual a c = decide (a = c) := by
  induction a generalizing c with
  | nil => cases c <;> simp [bytesEqual]
  | cons x as ih => cases c <;> simp [bytesEqual, ih]

/-- The encoding of values is injective. -/
theorem encode_inj_iff [ConsensusValSerial] {x y : ConsensusVal} :
    ConsensusValSerial.encode x = ConsensusValSerial.encode y ↔ x = y := by
  refine ⟨fun h => ?_, fun h => by subst h; rfl⟩
  have h1 := ConsensusValSerial.decode_encode x
  rw [h, ConsensusValSerial.decode_encode y] at h1
  exact (Option.some.inj h1).symm

namespace Node

/-- Port of `das_node_init_state`. -/
def init : Node := ⟨[], none, ∅, ∅, ∅, ∅, 0, 0, [], false, ⟨[], [], false, false, none, [], [], [], [],
  none, none, [], ⟨none, [], none, [], [], [], []⟩, ⟨none, [], none, [], [], [], [], [], none⟩, 0⟩⟩

/-- The decision of round `r`. -/
def decision (s : Node) (r : ℕ) : Decision := (s.decisions.lookup r).getD .undecided

/-- Port of `das_node_add_valid_vote`. -/
def addValidVote (v : ConsensusVal) (s : Node) : Node := { s with validVotes := v :: s.validVotes }

/-- Port of `das_node_propose`. -/
def propose (v : ConsensusVal) (s : Node) : Node := { s with proposal := some v }

/-- Port of `das_node_recv_tro_output`. -/
def recvTroOutput (r : ℕ) (out : TroOutput) (s : Node) : Node :=
  { s with
    troOutputs := s.troOutputs.insert r out
    troMaxRound := if s.troMaxRound ≤ r then r + 1 else s.troMaxRound }

/-- Port of `das_node_recv_rbc1_output`. -/
def recvRbc1Output (r sender : ℕ) (v : ConsensusVal) (s : Node) : Node :=
  { s with rbc1Outputs := s.rbc1Outputs.insert (r, sender) v }

/-- Port of `das_node_recv_rbc2_output`. -/
def recvRbc2Output (r sender : ℕ) (v : ConsensusVal) (s : Node) : Node :=
  { s with rbc2Outputs := s.rbc2Outputs.insert (r, sender) v }

/-- Record the message `<Activated, r>` from `src`. -/
def recvActivated (r src : ℕ) (s : Node) : Node := { s with actMsgs := (r, src) :: s.actMsgs }

/-- Port of `das_node_set_decision`. -/
def setDecision (r : ℕ) (d : Decision) (s : Node) : Node :=
  { s with decisions := s.decisions.insert r d }

/-- Port of `das_node_return`. -/
def setReturned (s : Node) : Node := { s with returned := true }

@[simp] theorem setReturned_returned (s : Node) : s.setReturned.returned = true := rfl

/-- `setReturned` changes only the returned flag. -/
theorem setReturned_fields (s : Node) :
    s.setReturned.validVotes = s.validVotes ∧ s.setReturned.proposal = s.proposal ∧
    s.setReturned.troOutputs = s.troOutputs ∧ s.setReturned.rbc1Outputs = s.rbc1Outputs ∧
    s.setReturned.rbc2Outputs = s.rbc2Outputs ∧ s.setReturned.decisions = s.decisions ∧
    s.setReturned.troMaxRound = s.troMaxRound := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! #### Decision preconditions -/

section Pre

variable [ConsensusParticipant] [Byzantine.ConsensusCommittee]

/-- Port of `das_node_commit_pre`: a quorum of RBC2 outputs of round `r` are `v`. -/
def CommitPre (r : ℕ) (v : ConsensusVal) (s : Node) : Prop :=
  Byzantine.IsQuorum (participants.filter fun nid =>
    match s.rbc2Outputs.lookup (r, nid) with
    | some x => decide (v = x)
    | none => false)

/-- Port of `das_node_maybecommit_pre`: there is a quorum of RBC2 outputs of round `r`, and those
different from `v` do not form a weak quorum. -/
def MaybeCommitPre (r : ℕ) (v : ConsensusVal) (s : Node) : Prop :=
  Byzantine.IsQuorum (participants.filter fun nid =>
    match s.rbc2Outputs.lookup (r, nid) with
    | some _ => true
    | none => false) ∧
  ¬ Byzantine.IsWeakQuorum (participants.filter fun nid =>
    match s.rbc2Outputs.lookup (r, nid) with
    | some x => decide (v ≠ x)
    | none => false)

/-- The body of the `Forall` of `das_node_uncommitted_pre`. -/
def UncommittedAt (r : ℕ) (s : Node) (nid : ℕ) : Prop :=
  match s.rbc2Outputs.lookup (r, nid) with
  | some x => Byzantine.IsWeakQuorum (participants.filter fun nid' =>
      match s.rbc2Outputs.lookup (r, nid') with
      | some y => decide (y ≠ x)
      | none => false)
  | none => True

instance (r : ℕ) (s : Node) (nid : ℕ) : Decidable (s.UncommittedAt r nid) := by
  unfold UncommittedAt
  split <;> infer_instance

/-- Port of `das_node_uncommitted_pre`: there is a quorum of RBC2 outputs of round `r`, and for
every output `x`, the outputs different from `x` form a weak quorum. -/
def UncommittedPre (r : ℕ) (s : Node) : Prop :=
  Byzantine.IsQuorum (participants.filter fun nid =>
    match s.rbc2Outputs.lookup (r, nid) with
    | some _ => true
    | none => false) ∧
  ∀ nid ∈ participants, s.UncommittedAt r nid

/-- The senders and values of the RBC2 outputs of round `r`, in the order of `participants`, the
specification. `rbc2Outs` computes it (`rbc2Outs_eq`). -/
def rbc2OutsSpec (r : ℕ) (s : Node) : List (ℕ × ConsensusVal) :=
  participants.filterMap fun nid => (s.rbc2Outputs.lookup (r, nid)).map fun x => (nid, x)

/-- The senders and values of the RBC2 outputs of round `r`, in the order of `participants`:
`rbc2OutsSpec`, with the keys compared by `pairDecEq` (`rbc2Outs_eq`). -/
def rbc2Outs (r : ℕ) (s : Node) : List (ℕ × ConsensusVal) :=
  participants.filterMap fun nid => (lookupNN (r, nid) s.rbc2Outputs).map fun x => (nid, x)

omit [Byzantine.ConsensusCommittee] in
theorem rbc2Outs_eq (r : ℕ) (s : Node) : s.rbc2Outs r = s.rbc2OutsSpec r := by
  simp only [rbc2Outs, rbc2OutsSpec, lookupNN_eq]

/-- The senders of the outputs of `outs` whose value satisfies `p`. -/
def sendersWith (p : ConsensusVal → Bool) (outs : List (ℕ × ConsensusVal)) : List ℕ :=
  (outs.filter fun e => p e.2).map Prod.fst

omit [Byzantine.ConsensusCommittee] in
theorem mem_rbc2Outs (r : ℕ) (s : Node) (nid : ℕ) (x : ConsensusVal) :
    (nid, x) ∈ s.rbc2Outs r ↔ nid ∈ participants ∧ s.rbc2Outputs.lookup (r, nid) = some x := by
  rw [rbc2Outs_eq]
  simp only [rbc2OutsSpec, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨n, hn, y, hy, rfl, rfl⟩
    exact ⟨hn, hy⟩
  · rintro ⟨hn, hx⟩
    exact ⟨nid, hn, x, hx, rfl, rfl⟩

omit [Byzantine.ConsensusCommittee] in
theorem mem_sendersWith (r : ℕ) (s : Node) (p : ConsensusVal → Bool) (nid : ℕ) :
    nid ∈ sendersWith p (s.rbc2Outs r) ↔
      nid ∈ participants ∧ ∃ x, s.rbc2Outputs.lookup (r, nid) = some x ∧ p x = true := by
  unfold sendersWith
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨n, x⟩, he, rfl⟩
    obtain ⟨he, hp⟩ := List.mem_filter.1 he
    obtain ⟨hn, hx⟩ := (mem_rbc2Outs r s n x).1 he
    exact ⟨hn, x, hx, hp⟩
  · rintro ⟨hn, x, hx, hp⟩
    exact ⟨(nid, x), List.mem_filter.2 ⟨(mem_rbc2Outs r s nid x).2 ⟨hn, hx⟩, hp⟩, rfl⟩

omit [Byzantine.ConsensusCommittee] in
/-- The participants filtered by a test on their RBC2 output of round `r`, as in the decision
preconditions. -/
theorem mem_filter_rbc2 (r : ℕ) (s : Node) (p : ConsensusVal → Bool) (nid : ℕ) :
    nid ∈ participants.filter (fun nid => match s.rbc2Outputs.lookup (r, nid) with
      | some x => p x
      | none => false) ↔
      nid ∈ participants ∧ ∃ x, s.rbc2Outputs.lookup (r, nid) = some x ∧ p x = true := by
  simp only [List.mem_filter]
  rcases s.rbc2Outputs.lookup (r, nid) with _ | x <;> simp

omit [ConsensusInputConfig] [ConsensusParticipant] in
theorem isQuorum_iff_of_mem {l l' : List ℕ} (h : ∀ x, x ∈ l ↔ x ∈ l') :
    Byzantine.IsQuorum l ↔ Byzantine.IsQuorum l' := by
  simp only [Byzantine.IsQuorum, List.subset_def, h]

omit [ConsensusInputConfig] [ConsensusParticipant] in
theorem isWeakQuorum_iff_of_mem {l l' : List ℕ} (h : ∀ x, x ∈ l ↔ x ∈ l') :
    Byzantine.IsWeakQuorum l ↔ Byzantine.IsWeakQuorum l' := by
  simp only [Byzantine.IsWeakQuorum, List.subset_def, h]

/-- The decision of `MaybeCommitPre`, with the RBC2 outputs of round `r` looked up once instead of
once for each of its two sets of senders. It is not specialized, so that the committee is read from
the instance argument. -/
@[nospecialize] def maybeCommitPreB (r : ℕ) (v : ConsensusVal) (s : Node) : Bool :=
  let outs := s.rbc2Outs r
  decide (Byzantine.IsQuorum (sendersWith (fun _ => true) outs)) &&
    !decide (Byzantine.IsWeakQuorum (sendersWith (fun x => decide (v ≠ x)) outs))

theorem maybeCommitPreB_iff (r : ℕ) (v : ConsensusVal) (s : Node) :
    s.maybeCommitPreB r v = true ↔ s.MaybeCommitPre r v := by
  have hA := isQuorum_iff_of_mem fun nid =>
    (mem_sendersWith r s (fun _ => true) nid).trans (mem_filter_rbc2 r s (fun _ => true) nid).symm
  have hB := isWeakQuorum_iff_of_mem fun nid =>
    (mem_sendersWith r s (fun x => decide (v ≠ x)) nid).trans
      (mem_filter_rbc2 r s (fun x => decide (v ≠ x)) nid).symm
  simp only [maybeCommitPreB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, hA, hB]
  rfl

/-- The decision of `UncommittedPre`, with the RBC2 outputs of round `r` looked up once instead of
once for every pair of participants. It is not specialized, so that the committee is read from the
instance argument. -/
@[nospecialize] def uncommittedPreB (r : ℕ) (s : Node) : Bool :=
  let outs := s.rbc2Outs r
  decide (Byzantine.IsQuorum (sendersWith (fun _ => true) outs)) &&
    outs.all fun e => decide (Byzantine.IsWeakQuorum (sendersWith (fun y => decide (y ≠ e.2)) outs))

theorem uncommittedPreB_iff (r : ℕ) (s : Node) :
    s.uncommittedPreB r = true ↔ s.UncommittedPre r := by
  have hA := isQuorum_iff_of_mem fun nid =>
    (mem_sendersWith r s (fun _ => true) nid).trans (mem_filter_rbc2 r s (fun _ => true) nid).symm
  have hB : ∀ x, Byzantine.IsWeakQuorum (sendersWith (fun y => decide (y ≠ x)) (s.rbc2Outs r)) ↔
      Byzantine.IsWeakQuorum (participants.filter fun nid' =>
        match s.rbc2Outputs.lookup (r, nid') with
        | some y => decide (y ≠ x)
        | none => false) := fun x =>
    isWeakQuorum_iff_of_mem fun nid =>
      (mem_sendersWith r s (fun y => decide (y ≠ x)) nid).trans
        (mem_filter_rbc2 r s (fun y => decide (y ≠ x)) nid).symm
  simp only [uncommittedPreB, UncommittedPre, Bool.and_eq_true, decide_eq_true_eq, hA,
    List.all_eq_true]
  refine and_congr Iff.rfl ⟨fun h nid hn => ?_, fun h e he => ?_⟩
  · unfold UncommittedAt
    rcases hx : s.rbc2Outputs.lookup (r, nid) with _ | x
    · trivial
    · exact (hB x).1 (h (nid, x) ((mem_rbc2Outs r s nid x).2 ⟨hn, hx⟩))
  · obtain ⟨n, x⟩ := e
    obtain ⟨hn, hx⟩ := (mem_rbc2Outs r s n x).1 he
    have hu := h n hn
    unfold UncommittedAt at hu
    rw [hx] at hu
    exact (hB x).2 hu

/-- The decision of `CommitPre` (`commitPreB_iff`), with the RBC2 outputs of round `r` looked up by
`rbc2Outs` and the quorum decided by `isQuorumB`. It is not specialized, so that the committee is
read from the instance argument. -/
@[nospecialize] def commitPreB (r : ℕ) (v : ConsensusVal) (s : Node) : Bool :=
  isQuorumB (sendersWith (fun x => decide (v = x)) (s.rbc2Outs r))

theorem commitPreB_iff (r : ℕ) (v : ConsensusVal) (s : Node) :
    s.commitPreB r v = true ↔ s.CommitPre r v := by
  rw [commitPreB, isQuorumB_eq, decide_eq_true_iff]
  exact isQuorum_iff_of_mem fun nid =>
    (mem_sendersWith r s (fun x => decide (v = x)) nid).trans
      (mem_filter_rbc2 r s (fun x => decide (v = x)) nid).symm

instance (r : ℕ) (v : ConsensusVal) (s : Node) : Decidable (s.CommitPre r v) :=
  decidable_of_iff _ (commitPreB_iff r v s)

instance (r : ℕ) (v : ConsensusVal) (s : Node) : Decidable (s.MaybeCommitPre r v) :=
  decidable_of_iff _ (maybeCommitPreB_iff r v s)

instance (r : ℕ) (s : Node) : Decidable (s.UncommittedPre r) :=
  decidable_of_iff _ (uncommittedPreB_iff r s)

/-! #### Input rules -/

/-- Functional form of `tro_rbc_app_rbc1_input_pre`: the value to broadcast in RBC1 of round
`r`. -/
def rbc1Input (r : ℕ) (s : Node) : Option ConsensusVal :=
  match r with
  | 0 => s.proposal
  | r' + 1 =>
    match s.decision r' with
    | .committed v => some v
    | .maybeCommitted v => some v
    | .uncommitted => s.proposal
    | .undecided => none

/-- Port of `tro_rbc_app_add_valid_vote_pre`: the node may vote for `v` in the TRO instance of
round `r`. -/
def AddValidVotePre (r : ℕ) (v : ConsensusVal) (s : Node) : Prop :=
  match r with
  | 0 => v ∈ s.validVotes ∧ ∃ nid' ∈ participants, s.rbc1Outputs.lookup (0, nid') = some v
  | r' + 1 => v ∈ s.validVotes ∧
      (∃ nid' ∈ participants, s.rbc1Outputs.lookup (r' + 1, nid') = some v) ∧
      (s.decision r' = .committed v ∨ s.decision r' = .maybeCommitted v ∨
        s.decision r' = .uncommitted)

/-- The decision `d` of a round allows a vote for `v` in the next round: `d` is `committed v`,
`maybeCommitted v` or `uncommitted`. -/
def allowsVote (v : ConsensusVal) : Decision → Bool
  | .committed x => decide (x = v)
  | .maybeCommitted x => decide (x = v)
  | .uncommitted => true
  | .undecided => false

omit [ConsensusParticipant] [Byzantine.ConsensusCommittee] in
theorem allowsVote_iff (v : ConsensusVal) (d : Decision) :
    allowsVote v d = true ↔ (d = .committed v ∨ d = .maybeCommitted v ∨ d = .uncommitted) := by
  cases d <;> simp [allowsVote]

/-- Some participant's RBC1 instance of round `r` output `v`: one pass over the RBC1 outputs,
instead of one lookup for each participant. The round is compared first, the value only for the
outputs of round `r`. -/
def rbc1Has (r : ℕ) (v : ConsensusVal) (s : Node) : Bool :=
  @decide (∃ e ∈ s.rbc1Outputs.entries, e.1.1 = r ∧ e.2 = v ∧ e.1.2 ∈ participants)
    Multiset.decidableExistsMultiset

omit [Byzantine.ConsensusCommittee] in
theorem rbc1Has_iff (r : ℕ) (v : ConsensusVal) (s : Node) :
    s.rbc1Has r v = true ↔ ∃ nid' ∈ participants, s.rbc1Outputs.lookup (r, nid') = some v := by
  unfold rbc1Has
  rw [@decide_eq_true_iff _ Multiset.decidableExistsMultiset]
  constructor
  · rintro ⟨⟨⟨r', n⟩, x⟩, he, hr, hx, hn⟩
    simp only at hr hx hn
    subst hr hx
    exact ⟨n, hn, Finmap.lookup_eq_some_iff.2 he⟩
  · rintro ⟨n, hn, hl⟩
    exact ⟨⟨(r, n), v⟩, Finmap.lookup_eq_some_iff.1 hl, rfl, rfl, hn⟩

/-- The decision of `AddValidVotePre`: the decision of the previous round first, then the RBC1
outputs of the round (`rbc1Has`), and the membership in the long list `validVotes` last. It is not
specialized, so that the participants are read from the instance argument. -/
@[nospecialize] def addValidVotePreB (r : ℕ) (v : ConsensusVal) (s : Node) : Bool :=
  match r with
  | 0 => s.rbc1Has 0 v && decide (v ∈ s.validVotes)
  | r' + 1 => allowsVote v (s.decision r') && (s.rbc1Has (r' + 1) v && decide (v ∈ s.validVotes))

omit [Byzantine.ConsensusCommittee] in
theorem addValidVotePreB_iff (r : ℕ) (v : ConsensusVal) (s : Node) :
    s.addValidVotePreB r v = true ↔ s.AddValidVotePre r v := by
  cases r with
  | zero =>
    simp only [addValidVotePreB, AddValidVotePre, Bool.and_eq_true, rbc1Has_iff,
      decide_eq_true_eq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
  | succ r' =>
    simp only [addValidVotePreB, AddValidVotePre, Bool.and_eq_true, rbc1Has_iff,
      decide_eq_true_eq, allowsVote_iff]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h3, h2, h1⟩, fun ⟨h1, h2, h3⟩ => ⟨h3, h2, h1⟩⟩

instance (r : ℕ) (v : ConsensusVal) (s : Node) : Decidable (s.AddValidVotePre r v) :=
  decidable_of_iff _ (addValidVotePreB_iff r v s)

/-- `addValidVotePreB` without the membership in `validVotes`: it decides `AddValidVotePre` for the
values of `validVotes` (`troVoteB_iff`). It is not specialized, so that the participants are read
from the instance argument. -/
@[nospecialize] def troVoteB (r : ℕ) (v : ConsensusVal) (s : Node) : Bool :=
  match r with
  | 0 => s.rbc1Has 0 v
  | r' + 1 => allowsVote v (s.decision r') && s.rbc1Has (r' + 1) v

omit [Byzantine.ConsensusCommittee] in
theorem troVoteB_iff {r : ℕ} {v : ConsensusVal} {s : Node} (hv : v ∈ s.validVotes) :
    s.troVoteB r v = true ↔ s.AddValidVotePre r v := by
  rw [← addValidVotePreB_iff]
  cases r <;> simp [troVoteB, addValidVotePreB, hv]

/-- The values satisfying `tro_rbc_app_add_valid_vote_pre` in round `r`, the specification.
`troVotes` computes it (`troVotes_eq`). -/
def troVotesSpec (r : ℕ) (s : Node) : List ConsensusVal :=
  s.validVotes.filter fun v => decide (s.AddValidVotePre r v)

/-- The encodings of the RBC1 outputs of round `r` of the participants, the specification.
`rbc1Encs` computes it (`rbc1Encs_eq`). -/
def rbc1EncsSpec [ConsensusValSerial] (r : ℕ) (s : Node) : List ByteString :=
  participants.filterMap fun nid => (s.rbc1Outputs.lookup (r, nid)).map ConsensusValSerial.encode

/-- The encodings of the RBC1 outputs of round `r` of the participants: `rbc1EncsSpec`, with the
keys compared by `pairDecEq` (`rbc1Encs_eq`). It is not specialized, so that the participants are
read from the instance argument. -/
@[nospecialize] def rbc1Encs [ConsensusValSerial] (r : ℕ) (s : Node) : List ByteString :=
  participants.filterMap fun nid => (lookupNN (r, nid) s.rbc1Outputs).map ConsensusValSerial.encode

omit [Byzantine.ConsensusCommittee] in
theorem rbc1Encs_eq [ConsensusValSerial] (r : ℕ) (s : Node) :
    s.rbc1Encs r = s.rbc1EncsSpec r := by
  simp only [rbc1Encs, rbc1EncsSpec, lookupNN_eq]

omit [Byzantine.ConsensusCommittee] in
/-- Some encoding of `rbc1Encs` is that of `v`: `rbc1Has`. -/
theorem any_rbc1Encs [ConsensusValSerial] (r : ℕ) (v : ConsensusVal) (s : Node) :
    ((s.rbc1Encs r).any fun h => bytesEqual h (ConsensusValSerial.encode v)) =
      s.rbc1Has r v := by
  rw [Bool.eq_iff_iff, rbc1Has_iff, List.any_eq_true]
  constructor
  · rintro ⟨h, hm, he⟩
    rw [rbc1Encs_eq, rbc1EncsSpec, List.mem_filterMap] at hm
    obtain ⟨nid, hn, hl⟩ := hm
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hl
    rw [bytesEqual_eq, decide_eq_true_iff, encode_inj_iff] at he
    exact ⟨nid, hn, he ▸ hx⟩
  · rintro ⟨nid, hn, hx⟩
    refine ⟨ConsensusValSerial.encode v, ?_, ?_⟩
    · rw [rbc1Encs_eq, rbc1EncsSpec, List.mem_filterMap]
      exact ⟨nid, hn, by simp only [hx, Option.map_some]⟩
    · rw [bytesEqual_eq, decide_eq_true_iff]

/-- `allowsVote`, for the value with the encoding `ev`: the value of the decision is compared with
it through its encoding. -/
def allowsVoteE [ConsensusValSerial] (ev : ByteString) : Decision → Bool
  | .committed x => bytesEqual (ConsensusValSerial.encode x) ev
  | .maybeCommitted x => bytesEqual (ConsensusValSerial.encode x) ev
  | .uncommitted => true
  | .undecided => false

omit [ConsensusParticipant] [Byzantine.ConsensusCommittee] in
theorem allowsVoteE_encode [ConsensusValSerial] (v : ConsensusVal) (d : Decision) :
    allowsVoteE (ConsensusValSerial.encode v) d = allowsVote v d := by
  cases d with
  | committed x =>
    show bytesEqual (ConsensusValSerial.encode x) (ConsensusValSerial.encode v) = decide (x = v)
    rw [bytesEqual_eq]
    exact decide_eq_decide.2 encode_inj_iff
  | maybeCommitted x =>
    show bytesEqual (ConsensusValSerial.encode x) (ConsensusValSerial.encode v) = decide (x = v)
    rw [bytesEqual_eq]
    exact decide_eq_decide.2 encode_inj_iff
  | uncommitted => rfl
  | undecided => rfl

/-- `troVoteB`, given the encodings `hs` of the RBC1 outputs of round `r` (`rbc1Encs`): the value
`v` is compared with them, and with the value of the decision of round `r - 1`, through its
encoding (`troVoteE_eq`). -/
def troVoteE [ConsensusValSerial] (r : ℕ) (hs : List ByteString) (v : ConsensusVal) (s : Node) :
    Bool :=
  let ev := ConsensusValSerial.encode v
  match r with
  | 0 => hs.any fun h => bytesEqual h ev
  | r' + 1 => allowsVoteE ev (s.decision r') && hs.any fun h => bytesEqual h ev

omit [Byzantine.ConsensusCommittee] in
theorem troVoteE_eq [ConsensusValSerial] (r : ℕ) (v : ConsensusVal) (s : Node) :
    s.troVoteE r (s.rbc1Encs r) v = s.troVoteB r v := by
  cases r <;> simp only [troVoteE, troVoteB, any_rbc1Encs, allowsVoteE_encode]

/-- The values satisfying `tro_rbc_app_add_valid_vote_pre` in round `r`: `troVotesSpec`, without
searching `validVotes` for each of its own values, and with the RBC1 outputs of round `r` encoded
once and compared with each value through its encoding. -/
def troVotes [ConsensusValSerial] (r : ℕ) (s : Node) : List ConsensusVal :=
  let hs := s.rbc1Encs r
  s.validVotes.filter fun v => s.troVoteE r hs v

omit [Byzantine.ConsensusCommittee] in
theorem troVotes_eq [ConsensusValSerial] (r : ℕ) (s : Node) :
    s.troVotes r = s.troVotesSpec r := by
  unfold troVotes troVotesSpec
  exact List.filter_congr fun v hv => by
    rw [troVoteE_eq]
    exact Bool.eq_iff_iff.2 ((troVoteB_iff hv).trans decide_eq_true_iff.symm)

omit [Byzantine.ConsensusCommittee] in
theorem mem_troVotes [ConsensusValSerial] {r : ℕ} {v : ConsensusVal} {s : Node} :
    v ∈ s.troVotes r ↔ v ∈ s.validVotes ∧ s.AddValidVotePre r v := by
  rw [troVotes_eq, troVotesSpec, List.mem_filter, decide_eq_true_iff]

/-! #### Activation of rounds -/

/-- The participants from which the node has received `<Activated, r>`. -/
def actSenders (r : ℕ) (s : Node) : List ℕ :=
  participants.filter fun n => decide ((r, n) ∈ s.actMsgs)

/-- The rounds that a weak quorum of participants claims to have activated. -/
@[nospecialize] def quorumRounds (s : Node) : List ℕ :=
  (s.actMsgs.map Prod.fst).filter fun r => decide (Byzantine.IsWeakQuorum (s.actSenders r))

/-- The round up to which the node may activate: the round after its last TRO output, or a round
that a weak quorum of participants (hence some honest node) has activated. -/
def targetRound (s : Node) : ℕ := s.quorumRounds.foldr max s.troMaxRound

/-- Activate the rounds up to `targetRound`. Returns the new state and the newly activated rounds,
for which the node broadcasts `<Activated, r>`. -/
def activate (s : Node) : Node × List ℕ :=
  if s.actRound < s.targetRound then
    ({ s with actRound := s.targetRound },
      List.range' (s.actRound + 1) (s.targetRound - s.actRound))
  else (s, [])

end Pre

/-- Functional form of `tro_rbc_app_propose_pre`: node `nid` proposes in the TRO instance of round
`r` the value output by its own RBC1 instance of round `r`. -/
def troProposal (nid r : ℕ) (s : Node) : Option ConsensusVal := s.rbc1Outputs.lookup (r, nid)

/-- Functional form of `tro_rbc_app_rbc2_input_pre`: the value of the first entry of maximal rank
of the TRO output of round `r`. -/
def troInput (r : ℕ) (s : Node) : Option ConsensusVal :=
  (s.troOutputs.lookup r).bind fun out =>
    (out.find? fun e => out.all fun e' => decide (e'.2.2 ≤ e.2.2)).map fun e => e.2.1

/-- The value to broadcast in RBC2 of round `r`: the locked value in round `0`, the value given by
the TRO output in later rounds. -/
def rbc2Input (r : ℕ) (s : Node) : Option ConsensusVal :=
  match r with
  | 0 => s.fast.lock.value
  | r + 1 => s.troInput (r + 1)

/-! #### Decisions -/

section Decide

variable [ConsensusParticipant] [Byzantine.ConsensusCommittee]

/-- The RBC2 outputs of round `r` (the candidates for `CommitPre` and `MaybeCommitPre`). -/
def rbc2Values (r : ℕ) (s : Node) : List ConsensusVal :=
  participants.filterMap fun nid => s.rbc2Outputs.lookup (r, nid)

/-- The decision steps `das_step_decide_*` for round `r`, the specification: commit if possible,
else maybe commit, else declare the round uncommitted. `decideRoundFree` computes it
(`decideRoundFree_eq`). -/
def decideRoundFreeSpec (r : ℕ) (s : Node) : Node :=
  match (s.rbc2Values r).find? fun v => decide (s.CommitPre r v) with
  | some v => s.setDecision r (.committed v)
  | none =>
    match (s.rbc2Values r).find? fun v => decide (s.MaybeCommitPre r v) with
    | some v => if s.decision r = .committed v then s else s.setDecision r (.maybeCommitted v)
    | none => if s.UncommittedPre r then s.setDecision r .uncommitted else s

/-- The values equal to the value with the encoding `ee`, compared through their encodings
(`encEqTo_encode`). -/
def encEqTo [ConsensusValSerial] (ee : ByteString) (x : ConsensusVal) : Bool :=
  bytesEqual ee (ConsensusValSerial.encode x)

/-- The values different from the value with the encoding `ee`, compared through their encodings
(`encNeTo_encode`). -/
def encNeTo [ConsensusValSerial] (ee : ByteString) (x : ConsensusVal) : Bool :=
  !bytesEqual ee (ConsensusValSerial.encode x)

omit [ConsensusParticipant] [Byzantine.ConsensusCommittee] in
theorem encEqTo_encode [ConsensusValSerial] (v : ConsensusVal) :
    encEqTo (ConsensusValSerial.encode v) = fun x => decide (v = x) :=
  funext fun x => by
    show bytesEqual (ConsensusValSerial.encode v) (ConsensusValSerial.encode x) = decide (v = x)
    rw [bytesEqual_eq]
    exact decide_eq_decide.2 encode_inj_iff

omit [ConsensusParticipant] [Byzantine.ConsensusCommittee] in
theorem encNeTo_encode [ConsensusValSerial] (v : ConsensusVal) :
    encNeTo (ConsensusValSerial.encode v) = fun x => decide (v ≠ x) :=
  funext fun x => by
    show (!bytesEqual (ConsensusValSerial.encode v) (ConsensusValSerial.encode x)) =
      decide (v ≠ x)
    rw [bytesEqual_eq]
    by_cases h : v = x
    · subst h
      simp
    · have h' : ConsensusValSerial.encode v ≠ ConsensusValSerial.encode x :=
        fun e => h (encode_inj_iff.1 e)
      simp [h, h']

/-- The test of `decideFrom` for committing the value of the output `e` of `outs`: the outputs
equal to it form a quorum (`commitTest_eq`). The values are compared through their encodings, and
the quorum is decided by `isQuorumB`. -/
def commitTest [ConsensusValSerial] (outs : List (ℕ × ConsensusVal)) (e : ℕ × ConsensusVal) :
    Bool :=
  isQuorumB (sendersWith (encEqTo (ConsensusValSerial.encode e.2)) outs)

/-- The test of `decideFrom` for maybe committing the value of the output `e` of `outs`: the
outputs different from it do not form a weak quorum (`maybeTest_eq`). The values are compared
through their encodings, and the weak quorum is decided by `isWeakQuorumB`. -/
def maybeTest [ConsensusValSerial] (outs : List (ℕ × ConsensusVal)) (e : ℕ × ConsensusVal) :
    Bool :=
  !isWeakQuorumB (sendersWith (encNeTo (ConsensusValSerial.encode e.2)) outs)

omit [ConsensusParticipant] in
theorem commitTest_eq [ConsensusValSerial] (outs : List (ℕ × ConsensusVal))
    (e : ℕ × ConsensusVal) :
    commitTest outs e =
      decide (Byzantine.IsQuorum (sendersWith (fun x => decide (e.2 = x)) outs)) := by
  rw [commitTest, encEqTo_encode, isQuorumB_eq]

omit [ConsensusParticipant] in
theorem maybeTest_eq [ConsensusValSerial] (outs : List (ℕ × ConsensusVal))
    (e : ℕ × ConsensusVal) :
    maybeTest outs e =
      decide (¬ Byzantine.IsWeakQuorum (sendersWith (fun x => decide (e.2 ≠ x)) outs)) := by
  rw [maybeTest, encNeTo_encode, isWeakQuorumB_eq, decide_not]

omit [Byzantine.ConsensusCommittee] in
/-- `rbc2Outs r` has one value for each sender. -/
theorem rbc2Outs_val {r : ℕ} {s : Node} {x e : ℕ × ConsensusVal} (hx : x ∈ s.rbc2Outs r)
    (he : e ∈ s.rbc2Outs r) (h : x.1 = e.1) : x.2 = e.2 := by
  obtain ⟨_, hx'⟩ := (mem_rbc2Outs r s x.1 x.2).1 hx
  obtain ⟨_, he'⟩ := (mem_rbc2Outs r s e.1 e.2).1 he
  rw [h, he'] at hx'
  exact (Option.some.inj hx').symm

/-- `commitTest outs e`, for an output `e` of `outs = rbc2Outs r` (`find?_commitTestS`): the output
of the sender of `e` is `e`, and it is counted without comparing the value of `e` with itself. -/
def commitTestS [ConsensusValSerial] (outs : List (ℕ × ConsensusVal)) (e : ℕ × ConsensusVal) :
    Bool :=
  let ee := ConsensusValSerial.encode e.2
  isQuorumB ((outs.filter fun x => decide (x.1 = e.1) || encEqTo ee x.2).map Prod.fst)

/-- `maybeTest outs e`, for an output `e` of `outs = rbc2Outs r` (`find?_maybeTestS`): the output of
the sender of `e` is `e`, and it is left out without comparing the value of `e` with itself. -/
def maybeTestS [ConsensusValSerial] (outs : List (ℕ × ConsensusVal)) (e : ℕ × ConsensusVal) :
    Bool :=
  let ee := ConsensusValSerial.encode e.2
  !isWeakQuorumB ((outs.filter fun x => !decide (x.1 = e.1) && encNeTo ee x.2).map Prod.fst)

theorem find?_commitTestS [ConsensusValSerial] (r : ℕ) (s : Node) :
    (s.rbc2Outs r).find? (commitTestS (s.rbc2Outs r)) =
      (s.rbc2Outs r).find? (commitTest (s.rbc2Outs r)) := by
  refine find?_congr_mem fun e he => ?_
  simp only [commitTestS, commitTest, sendersWith]
  congr 2
  refine List.filter_congr fun x hx => ?_
  by_cases h : x.1 = e.1
  · simp [h, rbc2Outs_val hx he h, encEqTo_encode]
  · simp [h]

theorem find?_maybeTestS [ConsensusValSerial] (r : ℕ) (s : Node) :
    (s.rbc2Outs r).find? (maybeTestS (s.rbc2Outs r)) =
      (s.rbc2Outs r).find? (maybeTest (s.rbc2Outs r)) := by
  refine find?_congr_mem fun e he => ?_
  simp only [maybeTestS, maybeTest, sendersWith]
  congr 3
  refine List.filter_congr fun x hx => ?_
  by_cases h : x.1 = e.1
  · simp [h, rbc2Outs_val hx he h, encNeTo_encode]
  · simp [h]

/-- `decideRoundFreeSpec`, from the RBC2 outputs `outs` of round `r` (`decideFrom_eq`). Every rule
needs a quorum of outputs. The candidates are the values of the outputs, in the same order. When no
candidate can be committed or maybe committed, the round is uncommitted: for each output `x`, the
outputs different from `x` form a weak quorum. -/
def decideFrom [ConsensusValSerial] (r : ℕ) (outs : List (ℕ × ConsensusVal)) (s : Node) :
    Node :=
  if isQuorumB (sendersWith (fun _ => true) outs) then
    match outs.find? (commitTestS outs) with
    | some e => s.setDecision r (.committed e.2)
    | none =>
      match outs.find? (maybeTestS outs) with
      | some e =>
        if s.decision r = .committed e.2 then s else s.setDecision r (.maybeCommitted e.2)
      | none => s.setDecision r .uncommitted
  else s

/-- The decision steps `das_step_decide_*` for round `r` (`decideRoundFreeSpec`, by
`decideRoundFree_eq`), with the RBC2 outputs of round `r` looked up once. It is not specialized,
so that the committee is read from the instance argument. -/
@[nospecialize] def decideRoundFree [ConsensusValSerial] (r : ℕ) (s : Node) : Node :=
  decideFrom r (s.rbc2Outs r) s

omit [Byzantine.ConsensusCommittee] in
theorem rbc2Values_eq (r : ℕ) (s : Node) : s.rbc2Values r = (s.rbc2Outs r).map Prod.snd := by
  rw [rbc2Outs_eq]
  unfold rbc2Values rbc2OutsSpec
  generalize (participants : List ℕ) = l
  induction l with
  | nil => rfl
  | cons n l ih =>
    simp only [List.filterMap_cons]
    rcases s.rbc2Outputs.lookup (r, n) with _ | x
    · exact ih
    · exact congrArg (List.cons x) ih

omit [ConsensusParticipant] [Byzantine.ConsensusCommittee] in
/-- The values of `outs` searched with `p`: `outs` searched with a test `q` that tests the value
with `p`. -/
theorem find?_map_snd {p : ConsensusVal → Bool} {q : ℕ × ConsensusVal → Bool}
    (outs : List (ℕ × ConsensusVal)) (h : ∀ e, q e = p e.2) :
    (outs.map Prod.snd).find? p = (outs.find? q).map Prod.snd := by
  induction outs with
  | nil => rfl
  | cons e l ih =>
    rw [List.map_cons, List.find?_cons, List.find?_cons, h e]
    cases p e.2
    · exact ih
    · rfl

omit [ConsensusParticipant] [Byzantine.ConsensusCommittee] in
theorem sendersWith_subset (p : ConsensusVal → Bool) (outs : List (ℕ × ConsensusVal)) :
    sendersWith p outs ⊆ sendersWith (fun _ => true) outs := fun n hn => by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hn
  exact List.mem_map.2 ⟨e, List.mem_filter.2 ⟨(List.mem_filter.1 he).1, rfl⟩, rfl⟩

variable [ConsensusValSerial] in
theorem decideFrom_eq (r : ℕ) (s : Node) :
    decideFrom r (s.rbc2Outs r) s = s.decideRoundFreeSpec r := by
  have hQ := isQuorum_iff_of_mem fun nid =>
    (mem_sendersWith r s (fun _ => true) nid).trans (mem_filter_rbc2 r s (fun _ => true) nid).symm
  have hC : ∀ v, s.CommitPre r v ↔
      Byzantine.IsQuorum (sendersWith (fun x => decide (v = x)) (s.rbc2Outs r)) := fun v =>
    (isQuorum_iff_of_mem fun nid => (mem_sendersWith r s (fun x => decide (v = x)) nid).trans
      (mem_filter_rbc2 r s (fun x => decide (v = x)) nid).symm).symm
  have hM : ∀ v, s.MaybeCommitPre r v ↔
      Byzantine.IsQuorum (sendersWith (fun _ => true) (s.rbc2Outs r)) ∧
        ¬ Byzantine.IsWeakQuorum (sendersWith (fun x => decide (v ≠ x)) (s.rbc2Outs r)) := fun v =>
    (and_congr hQ (not_congr (isWeakQuorum_iff_of_mem fun nid =>
      (mem_sendersWith r s (fun x => decide (v ≠ x)) nid).trans
        (mem_filter_rbc2 r s (fun x => decide (v ≠ x)) nid).symm))).symm
  unfold decideFrom decideRoundFreeSpec
  rw [find?_commitTestS, find?_maybeTestS, rbc2Values_eq]
  by_cases hq : Byzantine.IsQuorum (sendersWith (fun _ => true) (s.rbc2Outs r))
  · rw [if_pos (show isQuorumB (sendersWith (fun _ => true) (s.rbc2Outs r)) = true from
        (isQuorumB_eq _).trans (decide_eq_true hq)),
      find?_map_snd (s.rbc2Outs r) (p := fun v => decide (s.CommitPre r v))
        (q := commitTest (s.rbc2Outs r))
        fun e => (commitTest_eq _ e).trans (decide_eq_decide.2 (hC e.2).symm),
      find?_map_snd (s.rbc2Outs r) (p := fun v => decide (s.MaybeCommitPre r v))
        (q := maybeTest (s.rbc2Outs r))
        fun e => (maybeTest_eq _ e).trans
          (decide_eq_decide.2 ((hM e.2).trans (and_iff_right hq)).symm)]
    generalize hF1 : (s.rbc2Outs r).find? (commitTest (s.rbc2Outs r)) = o1
    generalize hF2 : (s.rbc2Outs r).find? (maybeTest (s.rbc2Outs r)) = o2
    rcases o1 with _ | e
    · rcases o2 with _ | e
      · have hU : s.UncommittedPre r := by
          rw [← uncommittedPreB_iff]
          simp only [uncommittedPreB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
          refine ⟨hq, fun e he => ?_⟩
          have hw := List.find?_eq_none.1 hF2 e he
          have hne : (fun y => decide (y ≠ e.2)) = (fun x => decide (e.2 ≠ x)) :=
            funext fun _ => decide_eq_decide.2 ne_comm
          rw [hne]
          rw [maybeTest_eq] at hw
          simpa using hw
        simp only [Option.map_none, Option.map_some]
        rw [if_pos hU]
      · simp only [Option.map_none, Option.map_some]
    · simp only [Option.map_none, Option.map_some]
  · rw [if_neg (show ¬ isQuorumB (sendersWith (fun _ => true) (s.rbc2Outs r)) = true from
        fun h => hq (of_decide_eq_true ((isQuorumB_eq _).symm.trans h)))]
    have n1 : (List.map Prod.snd (s.rbc2Outs r)).find? (fun v => decide (s.CommitPre r v)) =
        none :=
      List.find?_eq_none.2 fun v _ h => hq (Byzantine.is_quorum_superset
        ((hC v).1 (of_decide_eq_true h)) (sendersWith_subset _ _))
    have n2 : (List.map Prod.snd (s.rbc2Outs r)).find? (fun v => decide (s.MaybeCommitPre r v)) =
        none :=
      List.find?_eq_none.2 fun v _ h => hq ((hM v).1 (of_decide_eq_true h)).1
    have n3 : ¬ s.UncommittedPre r := fun h => hq (hQ.2 h.1)
    rw [n1, n2]
    exact (if_neg n3).symm

variable [ConsensusValSerial] in
theorem decideRoundFree_eq (r : ℕ) (s : Node) : s.decideRoundFree r = s.decideRoundFreeSpec r :=
  decideFrom_eq r s

/-- The value adopted in round `r`: if round `r - 1` is committed or maybe committed to `x`, then
`x`. -/
def adopted (r : ℕ) (s : Node) : Option ConsensusVal :=
  match r with
  | 0 => none
  | r' + 1 =>
    match s.decision r' with
    | .committed x => some x
    | .maybeCommitted x => some x
    | _ => none

/-- The decision step for round `r`, once round `r - 1` is decided. If the node has adopted `x` in
round `r` (`adopted`), it ignores the RBC2 outputs of round `r` that differ from `x`: then the
decision rules of `decideRoundFree` reduce to committing `x` once a quorum of RBC2 outputs of round
`r` are `x` (a maybe-commit of `x` would require the same quorum, and the round cannot be
uncommitted). The ignored outputs count again if round `r - 1` becomes uncommitted. -/
@[nospecialize] def decideRoundAdopt [ConsensusValSerial] (r : ℕ) (s : Node) : Node :=
  match s.adopted r with
  | some x => if s.CommitPre r x then s.setDecision r (.committed x) else s
  | none => s.decideRoundFree r

/-- Round `r` may be decided: it is round `0`, or round `r - 1` is decided. -/
def prevDecided (r : ℕ) (s : Node) : Bool :=
  match r with
  | 0 => true
  | r' + 1 => decide (s.decision r' ≠ .undecided)

/-- The decision step for round `r`: rounds are decided in order, so that the value adopted in round
`r` is known when round `r` is decided. -/
def decideRound [ConsensusValSerial] (r : ℕ) (s : Node) : Node :=
  if s.prevDecided r then s.decideRoundAdopt r else s

/-- Make the decisions of all activated rounds `r ≤ actRound`. -/
def decideAll [ConsensusValSerial] (s : Node) : Node :=
  (List.range (s.actRound + 1)).foldl (fun s r => s.decideRound r) s

omit [ConsensusParticipant] [Byzantine.ConsensusCommittee] in
@[simp] theorem decision_setDecision (s : Node) (r : ℕ) (d : Decision) :
    (s.setDecision r d).decision r = d := by
  simp [decision, setDecision]

omit [ConsensusParticipant] [Byzantine.ConsensusCommittee] in
theorem setDecision_setDecision (s : Node) (r : ℕ) (d d' : Decision) :
    (s.setDecision r d).setDecision r d' = s.setDecision r d' := by
  simp [setDecision, Finmap.insert_insert]

variable [ConsensusValSerial] in
theorem decideRoundFree_idem (r : ℕ) (s : Node) :
    (s.decideRoundFree r).decideRoundFree r = s.decideRoundFree r := by
  simp only [decideRoundFree_eq]
  -- the candidates and the preconditions only depend on `rbc2Outputs`
  have key : ∀ d, (s.setDecision r d).decideRoundFreeSpec r =
      match (s.rbc2Values r).find? fun v => decide (s.CommitPre r v) with
      | some v => s.setDecision r (.committed v)
      | none =>
        match (s.rbc2Values r).find? fun v => decide (s.MaybeCommitPre r v) with
        | some v => if d = .committed v then s.setDecision r d
          else s.setDecision r (.maybeCommitted v)
        | none => if s.UncommittedPre r then s.setDecision r .uncommitted
          else s.setDecision r d := by
    intro d
    simp only [decideRoundFreeSpec, decision_setDecision, setDecision_setDecision]
    rfl
  rcases h1 : (s.rbc2Values r).find? (fun v => decide (s.CommitPre r v)) with _ | v
  · rcases h2 : (s.rbc2Values r).find? (fun v => decide (s.MaybeCommitPre r v)) with _ | v
    · by_cases h3 : s.UncommittedPre r
      · have hs : s.decideRoundFreeSpec r = s.setDecision r .uncommitted := by
          simp [decideRoundFreeSpec, h1, h2, h3]
        rw [hs, key, h1, h2]
        simp [h3]
      · have hs : s.decideRoundFreeSpec r = s := by simp [decideRoundFreeSpec, h1, h2, h3]
        rw [hs, hs]
    · by_cases h3 : s.decision r = .committed v
      · have hs : s.decideRoundFreeSpec r = s := by simp [decideRoundFreeSpec, h1, h2, h3]
        rw [hs, hs]
      · have hs : s.decideRoundFreeSpec r = s.setDecision r (.maybeCommitted v) := by
          simp [decideRoundFreeSpec, h1, h2, h3]
        rw [hs, key, h1, h2]
        simp
  · have hs : s.decideRoundFreeSpec r = s.setDecision r (.committed v) := by
      simp [decideRoundFreeSpec, h1]
    rw [hs, key, h1]

omit [ConsensusParticipant] [Byzantine.ConsensusCommittee] in
theorem adopted_setDecision (s : Node) (r : ℕ) (d : Decision) :
    (s.setDecision r d).adopted r = s.adopted r := by
  cases r with
  | zero => rfl
  | succ r =>
    have : (s.setDecision (r + 1) d).decision r = s.decision r := by
      simp [decision, setDecision]
    simp only [adopted, this]

variable [ConsensusValSerial] in
theorem adopted_decideRoundFree (s : Node) (r : ℕ) :
    (s.decideRoundFree r).adopted r = s.adopted r := by
  rw [decideRoundFree_eq]
  unfold decideRoundFreeSpec
  repeat' split
  all_goals first | rfl | exact adopted_setDecision _ _ _

variable [ConsensusValSerial] in
theorem decideRoundAdopt_idem (r : ℕ) (s : Node) :
    (s.decideRoundAdopt r).decideRoundAdopt r = s.decideRoundAdopt r := by
  rcases ha : s.adopted r with _ | x
  · have hs : s.decideRoundAdopt r = s.decideRoundFree r := by simp [decideRoundAdopt, ha]
    rw [hs]
    have ha' : (s.decideRoundFree r).adopted r = none := by rw [adopted_decideRoundFree, ha]
    simp only [decideRoundAdopt, ha']
    exact decideRoundFree_idem r s
  · by_cases hc : s.CommitPre r x
    · have hs : s.decideRoundAdopt r = s.setDecision r (.committed x) := by
        simp [decideRoundAdopt, ha, hc]
      have ha' : (s.setDecision r (.committed x)).adopted r = some x := by
        rw [adopted_setDecision, ha]
      have hc' : (s.setDecision r (.committed x)).CommitPre r x := hc
      rw [hs]
      simp only [decideRoundAdopt, ha', hc', ite_true, setDecision_setDecision]
    · have hs : s.decideRoundAdopt r = s := by simp [decideRoundAdopt, ha, hc]
      rw [hs, hs]

omit [ConsensusParticipant] [Byzantine.ConsensusCommittee] in
theorem prevDecided_setDecision (s : Node) (r : ℕ) (d : Decision) :
    (s.setDecision r d).prevDecided r = s.prevDecided r := by
  cases r with
  | zero => rfl
  | succ r =>
    have : (s.setDecision (r + 1) d).decision r = s.decision r := by
      simp [decision, setDecision]
    simp only [prevDecided, this]

variable [ConsensusValSerial] in
theorem prevDecided_decideRoundAdopt (s : Node) (r : ℕ) :
    (s.decideRoundAdopt r).prevDecided r = s.prevDecided r := by
  unfold decideRoundAdopt
  rw [decideRoundFree_eq]
  unfold decideRoundFreeSpec
  repeat' split
  all_goals first | rfl | exact prevDecided_setDecision _ _ _

variable [ConsensusValSerial] in
theorem decideRound_idem (r : ℕ) (s : Node) :
    (s.decideRound r).decideRound r = s.decideRound r := by
  by_cases hp : s.prevDecided r
  · have hs : s.decideRound r = s.decideRoundAdopt r := by simp [decideRound, hp]
    rw [hs]
    have hp' : (s.decideRoundAdopt r).prevDecided r = true := by
      rw [prevDecided_decideRoundAdopt, hp]
    simp only [decideRound, hp', ite_true]
    exact decideRoundAdopt_idem r s
  · have hs : s.decideRound r = s := by simp [decideRound, hp]
    rw [hs, hs]

end Decide

end Node

/-! ### Returning -/

/-- Port of `das_find_committed`: a value committed in some round below `n`. -/
def findCommitted (decisions : Finmap fun _ : ℕ => Decision) : ℕ → Option ConsensusVal
  | 0 => none
  | n + 1 =>
    match findCommitted decisions n with
    | some x => some x
    | none =>
      match (decisions.lookup n).getD .undecided with
      | .committed x => some x
      | _ => none

/-- Port of `das_node_return_result`: a value committed in some activated round `r ≤ actRound`. -/
def Node.findCommitted (s : Node) : Option ConsensusVal :=
  Das.findCommitted s.decisions (s.actRound + 1)

/-! ### Handlers -/

variable [ConsensusValSerial]

/-- Port of `tro_rbc_app_rbc1_output_handler` and `tro_rbc_app_rbc2_output_handler`: record the
value `p` delivered by instance `i`. Undecodable deliveries are ignored. -/
def Node.recvRbcOutput (i : RbcId) (p : ByteString) (s : Node) : Node :=
  match decodeTag i.2, ConsensusValSerial.decode p with
  | some (b, r), some v =>
    if b = 1 then s.recvRbc1Output r i.1 v
    else if b = 2 then s.recvRbc2Output r i.1 v
    else s
  | _, _ => s

/-- The payload of the message `<Activated, r>`. -/
def encodeActivated (r : ℕ) : ByteString := 0 :: encodeNat r

/-- Parse the payload of a message `<Activated, r>`. -/
def decodeActivated (p : ByteString) : Option ℕ :=
  match p with
  | 0 :: q =>
    match decodeNat q with
    | some (r, []) => some r
    | _ => none
  | _ => none

omit [ConsensusInputConfig] [ConsensusValSerial] in
theorem decodeActivated_encodeActivated (r : ℕ) : decodeActivated (encodeActivated r) = some r := by
  have := decodeNat_encodeNat r []
  rw [List.append_nil] at this
  simp [decodeActivated, encodeActivated, this]

/-- The payload carrying the sender's input. -/
def encodeInput (v : ConsensusVal) : ByteString := 1 :: ConsensusValSerial.encode v

/-- The 1-byte FIFO flush payload sent once before voting. -/
def encodeFlush : ByteString := [2]

/-- The payload carrying the vote `o`. -/
def encodeVote : Option ConsensusVal → ByteString
  | none => [3]
  | some v => 4 :: ConsensusValSerial.encode v

/-- The payload carrying the candidate `v`. -/
def encodeCand (v : ConsensusVal) : ByteString := 5 :: ConsensusValSerial.encode v

/-- The payload carrying the mark `o`. -/
def encodeMark : Option ConsensusVal → ByteString
  | none => [6]
  | some v => 7 :: ConsensusValSerial.encode v

/-- The numbers `l`, one after the other. -/
def encodeNats (l : List ℕ) : ByteString := l.flatMap encodeNat

/-- Parse `k` numbers. -/
def decodeNats : ℕ → ByteString → Option (List ℕ × ByteString)
  | 0, p => some ([], p)
  | k + 1, p =>
    (decodeNat p).bind fun m => (decodeNats k m.2).map fun l => (m.1 :: l.1, l.2)

/-- Decode a 7-bit bitmask into the ascending list of indices `< 7`. -/
def maskToList (m : ℕ) : List ℕ :=
  (List.range 7).filter fun j => decide ((m / 2 ^ j) % 2 = 1)

/-- Encode the indices `< 7` present in `l` as a 7-bit bitmask (`< 128`). -/
def listToMask (l : List ℕ) : ℕ :=
  (List.range 7).foldl (fun a j => if inNats j l then a + 2 ^ j else a) 0

/-- The encoding of a ballot. Uses a 1-byte bitmask for ascending subsets of `0..6`. -/
def encodeBallot (b : Ballot) : ByteString :=
  let m := listToMask b.1
  if decide (b.1 = maskToList m) then
    m.toUInt8 :: ConsensusValSerial.encode b.2
  else
    128 :: (encodeNat b.1.length ++ (encodeNats b.1 ++ ConsensusValSerial.encode b.2))

/-- Parse a ballot of at most `n` nodes. -/
def decodeBallot (n : ℕ) (p : ByteString) : Option Ballot :=
  match p with
  | [] => none
  | b0 :: q =>
    if b0.toNat < 128 then
      let l := maskToList b0.toNat
      if l.length ≤ n then (ConsensusValSerial.decode q).map fun v => (l, v) else none
    else if b0.toNat = 128 then
      (decodeNat q).bind fun m =>
        if m.1 ≤ n then
          (decodeNats m.1 m.2).bind fun l => (ConsensusValSerial.decode l.2).map fun v => (l.1, v)
        else none
    else none

/-- The payload casting the ballot `b`. Folds 7-bit bitmasks into a single leading tag byte `26 + m`
whenever the encoded value is non-empty (`65 B` instead of `66 B`). -/
def encodeCast (b : Ballot) : ByteString :=
  let m := listToMask b.1
  let ev := ConsensusValSerial.encode b.2
  if decide (b.1 = maskToList m) && !ev.isEmpty then
    (26 + m).toUInt8 :: ev
  else
    8 :: encodeBallot b

/-- The payload carrying the state `o`. -/
def encodeState : Option Ballot → ByteString
  | none => [9]
  | some b => 10 :: encodeBallot b

/-- Compact 0-byte payload committing to the sender's cast ballot and announcing its value as candidate. -/
def encodeStateConfirm : ByteString := []

/-- Compact 1-byte payload marking the sender's own candidate. -/
def encodeMarkSelf : ByteString := [12]

/-- The payload carrying an early vote for `v` (the first participant's input). -/
def encodeEarly (v : ConsensusVal) : ByteString := 13 :: ConsensusValSerial.encode v

/-- Compact 1-byte payload confirming the sender's early vote as its ordinary vote. -/
def encodeVoteEarly : ByteString := [14]

/-- Compact 1-byte payload announcing the sender's early vote value as its candidate. -/
def encodeCandEarly : ByteString := [15]

/-- Compact 1-byte payload announcing the sender's cast ballot value as its candidate. -/
def encodeCandBallot : ByteString := [16]

/-- Compact 1-byte payload casting an early vote equal to the sender's own input (and flushing). -/
def encodeEarlySelf : ByteString := [17]

/-- Compact 1-byte payload announcing the sender's own input as its candidate. -/
def encodeCandSelf : ByteString := [20]

/-- Compact 1-byte payload announcing both `earlyUnanimous` decision and `CandEarly` candidate. -/
def encodeDecEarly : ByteString := [21]

/-- Compact 1-byte (for odd 7-bit masks) or 2-byte fallback payload casting a bitmask ballot whose
value equals the sender's early vote. -/
def encodeCastEarly (mask : UInt8) : ByteString :=
  if mask.toNat % 2 = 1 && decide (mask.toNat < 128) then
    [(154 + mask.toNat / 2).toUInt8]
  else
    [18, mask]

/-- Compact 1-byte payload casting a bitmask ballot whose value equals the sender's own input. -/
def encodeCastSelf (mask : UInt8) : ByteString :=
  [(26 + mask.toNat % 128).toUInt8]

/-- Record the ballot of `src`, unless one is recorded already. -/
def Group.recvBallot (src : ℕ) (b : Ballot) (G : Group) : Group :=
  if inNats src (G.ballotMsgs.map Prod.fst) then G else { G with ballotMsgs := G.ballotMsgs ++ [(src, b)] }

/-- Record the state of `src`, unless one is recorded already. -/
def Group.recvState (src : ℕ) (o : Option Ballot) (G : Group) : Group :=
  if inNats src (G.stateMsgs.map Prod.fst) then G else { G with stateMsgs := G.stateMsgs ++ [(src, o)] }

/-- Record a `StateConfirm` from `src`. -/
def Group.recvConfirm (src : ℕ) (G : Group) : Group :=
  if inNats src G.confirmMsgs then G else { G with confirmMsgs := src :: G.confirmMsgs }

/-- Record a compact `CastEarly` from `src`, unless one is recorded already. -/
def Group.recvCastEarly (src : ℕ) (S : List ℕ) (G : Group) : Group :=
  if inNats src (G.castEarlyMsgs.map Prod.fst) then G else { G with castEarlyMsgs := G.castEarlyMsgs ++ [(src, S)] }

/-- Record a compact `CastSelf` from `src`, unless one is recorded already. -/
def Group.recvCastSelf (src : ℕ) (S : List ℕ) (G : Group) : Group :=
  if inNats src (G.castSelfMsgs.map Prod.fst) then G else { G with castSelfMsgs := G.castSelfMsgs ++ [(src, S)] }

/-- Record the mark of `src`, unless one is recorded already. -/
def Lock.recvMark (src : ℕ) (o : Option ConsensusVal) (L : Lock) : Lock :=
  if inNats src (L.markMsgs.map Prod.fst) then L else { L with markMsgs := L.markMsgs ++ [(src, o)] }

/-- If `src` has sent `MarkSelf` and has a recorded candidate, record that candidate as `src`'s mark. -/
def Lock.resolveMark (src : ℕ) (L : Lock) : Lock :=
  if inNats src L.markSelfMsgs then
    match L.candMsgs.find? fun m => decide (m.1 = src) with
    | some (_, v) => L.recvMark src (some v)
    | none => L
  else L

/-- Record the candidate of `src`, unless one is recorded already, and resolve any pending `MarkSelf`. -/
def Lock.recvCand (src : ℕ) (v : ConsensusVal) (L : Lock) : Lock :=
  let L' := if inNats src (L.candMsgs.map Prod.fst) then L else { L with candMsgs := L.candMsgs ++ [(src, v)] }
  L'.resolveMark src

/-- Record a `MarkSelf` from `src` and resolve it if `src`'s candidate is already recorded. -/
def Lock.recvMarkSelf (src : ℕ) (L : Lock) : Lock :=
  let L' := if inNats src L.markSelfMsgs then L else { L with markSelfMsgs := src :: L.markSelfMsgs }
  L'.resolveMark src

/-- Record a compact `CandEarly` from `src`. -/
def Lock.recvCandEarly (src : ℕ) (L : Lock) : Lock :=
  if inNats src L.candEarlyMsgs then L else { L with candEarlyMsgs := src :: L.candEarlyMsgs }

/-- Record a compact `CandBallot` from `src`. -/
def Lock.recvCandBallot (src : ℕ) (L : Lock) : Lock :=
  if inNats src L.candBallotMsgs then L else { L with candBallotMsgs := src :: L.candBallotMsgs }

/-- Record a compact `CandSelf` from `src`. -/
def Lock.recvCandSelf (src : ℕ) (L : Lock) : Lock :=
  if inNats src L.candSelfMsgs then L else { L with candSelfMsgs := src :: L.candSelfMsgs }

/-- Handle the messages of the lock. -/
def Lock.recv (src : ℕ) (p : ByteString) (L : Lock) : Lock :=
  match p with
  | 5 :: q =>
    match ConsensusValSerial.decode q with
    | some v => L.recvCand src v
    | none => L
  | [6] => L.recvMark src none
  | 7 :: q =>
    match ConsensusValSerial.decode q with
    | some v => L.recvMark src (some v)
    | none => L
  | [12] => L.recvMarkSelf src
  | _ => L

/-- Record the input of `src`, unless one is recorded already. -/
def Fast.recvInput (src : ℕ) (v : ConsensusVal) (F : Fast) : Fast :=
  if inNats src (F.inMsgs.map Prod.fst) then F else { F with inMsgs := F.inMsgs ++ [(src, v)] }

/-- Record the FIFO flush of `src`. -/
def Fast.recvFlush (src : ℕ) (F : Fast) : Fast :=
  if inNats src F.flushMsgs then F else { F with flushMsgs := src :: F.flushMsgs }

/-- Record the vote of `src`, unless one is recorded already. -/
def Fast.recvVote (src : ℕ) (o : Option ConsensusVal) (F : Fast) : Fast :=
  if inNats src (F.voteMsgs.map Prod.fst) then F else { F with voteMsgs := F.voteMsgs ++ [(src, o)] }

/-- Resolve pending `StateConfirm` and `CandBallot` references from `src` against its recorded ballot. -/
def Fast.resolveConfirm (src : ℕ) (F : Fast) : Fast :=
  match F.grp.ballotMsgs.find? fun m => decide (m.1 = src) with
  | none => F
  | some (_, b) =>
    let G1 := if inNats src F.grp.confirmMsgs then F.grp.recvState src (some b) else F.grp
    let L1 := if inNats src F.grp.confirmMsgs || inNats src F.lock.candBallotMsgs then
      F.lock.recvCand src b.2 else F.lock
    { F with grp := G1, lock := L1 }

/-- Resolve pending `VoteEarly`, `CandEarly`, and `CastEarly` references from `src` against its recorded early vote. -/
def Fast.resolveVoteEarly (src : ℕ) (F : Fast) : Fast :=
  match F.earlyMsgs.find? fun m => decide (m.1 = src) with
  | none => F
  | some (_, v) =>
    let F1 := if inNats src F.voteEarlyMsgs then F.recvVote src (some v) else F
    let L1 := if inNats src F1.lock.candEarlyMsgs then F1.lock.recvCand src v else F1.lock
    let F2 := { F1 with lock := L1 }
    match F2.grp.castEarlyMsgs.find? fun m => decide (m.1 = src) with
    | some (_, S) => ({ F2 with grp := F2.grp.recvBallot src (S, v) }).resolveConfirm src
    | none => F2

/-- Record the early vote of `src`, also marking `src` as flushed and resolving pending early references. -/
def Fast.recvEarly (src : ℕ) (v : ConsensusVal) (F : Fast) : Fast :=
  let F1 := F.recvFlush src
  let F2 := if inNats src (F1.earlyMsgs.map Prod.fst) then F1 else { F1 with earlyMsgs := F1.earlyMsgs ++ [(src, v)] }
  F2.resolveVoteEarly src

/-- Record a compact `EarlySelf` from `src`. -/
def Fast.recvEarlySelf (src : ℕ) (F : Fast) : Fast :=
  if inNats src F.earlySelfMsgs then F else { F with earlySelfMsgs := src :: F.earlySelfMsgs }

/-- Record a compact `DecEarly` from `src`. -/
def Fast.recvDecEarly (src : ℕ) (F : Fast) : Fast :=
  if inNats src F.decEarlyMsgs then F else { F with decEarlyMsgs := src :: F.decEarlyMsgs }

/-- Resolve pending `EarlySelf`, `CandSelf`, and `CastSelf` references from `src` against its recorded input. -/
def Fast.resolveInput (src : ℕ) (F : Fast) : Fast :=
  match F.inMsgs.find? fun m => decide (m.1 = src) with
  | none => F
  | some (_, v) =>
    let F1 := if inNats src F.earlySelfMsgs then F.recvEarly src v else F
    let L1 := if inNats src F1.lock.candSelfMsgs then F1.lock.recvCand src v else F1.lock
    let F2 := { F1 with lock := L1 }
    match F2.grp.castSelfMsgs.find? fun m => decide (m.1 = src) with
    | some (_, S) => ({ F2 with grp := F2.grp.recvBallot src (S, v) }).resolveConfirm src
    | none => F2

/-- Record a `VoteEarly` from `src` and resolve it if `src`'s early vote is already recorded. -/
def Fast.recvVoteEarly (src : ℕ) (F : Fast) : Fast :=
  let F1 := if inNats src F.voteEarlyMsgs then F else { F with voteEarlyMsgs := src :: F.voteEarlyMsgs }
  F1.resolveVoteEarly src

/-- Handle the messages of the fast choice, among `n` nodes. -/
def Fast.recv (n src : ℕ) (p : ByteString) (F : Fast) : Fast :=
  match p with
  | 1 :: q =>
    match ConsensusValSerial.decode q with
    | some v => (F.recvInput src v).resolveInput src
    | none => F
  | [2] => F.recvFlush src
  | [3] => F.recvVote src none
  | 4 :: q =>
    match ConsensusValSerial.decode q with
    | some v => F.recvVote src (some v)
    | none => F
  | 8 :: q =>
    match decodeBallot n q with
    | some b => ({ F.recvVote src none with grp := F.grp.recvBallot src b }).resolveConfirm src
    | none => F
  | [9] => { F with grp := F.grp.recvState src none }
  | 10 :: q =>
    match decodeBallot n q with
    | some b => { F with grp := F.grp.recvState src (some b) }
    | none => F
  | [] => ({ F with grp := F.grp.recvConfirm src }).resolveConfirm src
  | 13 :: q =>
    match ConsensusValSerial.decode q with
    | some v => F.recvEarly src v
    | none => F
  | [14] => F.recvVoteEarly src
  | [15] => ({ F with lock := F.lock.recvCandEarly src }).resolveVoteEarly src
  | [16] => ({ F with lock := F.lock.recvCandBallot src }).resolveConfirm src
  | [17] => ((F.recvFlush src).recvEarlySelf src).resolveInput src
  | [20] => ({ F with lock := F.lock.recvCandSelf src }).resolveInput src
  | [21] => ({ F.recvDecEarly src with lock := F.lock.recvCandEarly src }).resolveVoteEarly src
  | [18, b0] =>
    if b0.toNat < 128 && decide ((maskToList b0.toNat).length ≤ n) then
      ({ F.recvVote src none with grp := F.grp.recvCastEarly src (maskToList b0.toNat) }).resolveVoteEarly src
    else F
  | [b0] =>
    if 26 ≤ b0.toNat && b0.toNat < 154 then
      let m := b0.toNat - 26
      if (maskToList m).length ≤ n then
        ({ F.recvVote src none with grp := F.grp.recvCastSelf src (maskToList m) }).resolveInput src
      else F
    else if 154 ≤ b0.toNat && b0.toNat < 218 then
      let m := 2 * (b0.toNat - 154) + 1
      if (maskToList m).length ≤ n then
        ({ F.recvVote src none with grp := F.grp.recvCastEarly src (maskToList m) }).resolveVoteEarly src
      else F
    else { F with lock := F.lock.recv src [b0] }
  | b0 :: c :: cs =>
    if 26 ≤ b0.toNat && b0.toNat < 154 then
      let m := b0.toNat - 26
      if (maskToList m).length ≤ n then
        match ConsensusValSerial.decode (c :: cs) with
        | some v => ({ F.recvVote src none with grp := F.grp.recvBallot src (maskToList m, v) }).resolveConfirm src
        | none => F
      else F
    else { F with lock := F.lock.recv src (b0 :: c :: cs) }

variable [ConsensusParticipant] [Byzantine.ConsensusCommittee]

/-- The value with the encoding of `v` is one of the valid votes `votes`. -/
def isValid (votes : List ConsensusVal) (v : ConsensusVal) : Bool :=
  let e := ConsensusValSerial.encode v
  votes.any fun w => bytesEqual (ConsensusValSerial.encode w) e

/-- The valid inputs received, in the order of the participants. -/
def Fast.validInputs (votes : List ConsensusVal) (F : Fast) : List (ℕ × ConsensusVal) :=
  participants.filterMap fun j =>
    (F.inMsgs.find? fun m => decide (m.1 = j)).bind fun m =>
      if isValid votes m.2 then some (j, m.2) else none

/-- The vote `o` is a vote for `v`. -/
def isVoteFor (v : ConsensusVal) : Option ConsensusVal → Bool
  | none => false
  | some w => bytesEqual (ConsensusValSerial.encode w) (ConsensusValSerial.encode v)

/-- The participants whose vote was received and satisfies `p`. -/
def Fast.voters (p : Option ConsensusVal → Bool) (F : Fast) : List ℕ :=
  participants.filter fun n => F.voteMsgs.any fun m => decide (m.1 = n) && p m.2

/-- The node `nid` has received its own 1-byte FIFO flush (`[2]`). -/
def Fast.flushed (nid : ℕ) (F : Fast) : Bool :=
  inNats nid F.flushMsgs

/-- The node has the valid inputs of a quorum. -/
def Fast.ready (votes : List ConsensusVal) (F : Fast) : Bool :=
  isQuorumB ((F.inMsgs.filter fun m => isValid votes m.2).map Prod.fst)

/-- No input of the first participant has been received. -/
def Fast.headless (F : Fast) : Bool :=
  match participants.head? with
  | some leader => !inNats leader (F.inMsgs.map Prod.fst)
  | none => true

/-- Cast the vote: for the first input once `n` (or `n - 1` for `n ≥ 6`) valid inputs are there
(using 1-byte `VoteEarly` if it matches the node's early vote); a blank ballot cast once a quorum
of valid inputs is present and the FIFO flush has returned (or every participant's input has
arrived, or none of the first participant has: `Fast.headless`); or a blank vote if TRO round `0`
has output. -/
def Fast.castVote (nid : ℕ) (votes : List ConsensusVal) (tro : Bool) (F : Fast) : Fast × List ByteString :=
  match F.vote with
  | some _ => (F, [])
  | none =>
    let c := F.validInputs votes
    if tro then ({ F with vote := some none }, [encodeVote none])
    else if decide (c.length = participants.length) ||
        (decide (6 ≤ participants.length) && decide (c.length + 1 = participants.length)) then
      let o := c.head?.map Prod.snd
      let msg :=
        match F.early, o with
        | some e, some v =>
          if bytesEqual (ConsensusValSerial.encode e) (ConsensusValSerial.encode v)
          then encodeVoteEarly else encodeVote (some v)
        | _, _ => encodeVote o
      ({ F with vote := some o }, [msg])
    else if F.ready votes &&
        (decide (F.inMsgs.length = participants.length) ||
          (F.flushSent && (F.flushed nid || F.headless))) then
      match c.head? with
      | some m =>
        let S := c.map Prod.fst
        let mask := listToMask S
        let msg :=
          if decide (S = maskToList mask) then
            if F.early.any (fun e => bytesEqual (ConsensusValSerial.encode e) (ConsensusValSerial.encode m.2)) then
              encodeCastEarly mask.toUInt8
            else if F.inSent && decide (m.1 = nid) then
              encodeCastSelf mask.toUInt8
            else encodeCast (S, m.2)
          else encodeCast (S, m.2)
        ({ F with vote := some none, grp := { F.grp with ballot := some (S, m.2) } }, [msg])
      | none => ({ F with vote := some none }, [encodeVote none])
    else (F, [])

/-- The values of the votes received, in the order of the participants. -/
def Fast.votedValues (F : Fast) : List ConsensusVal :=
  participants.filterMap fun n => (F.voteMsgs.find? fun m => decide (m.1 = n)).bind Prod.snd

/-- Participants whose early vote, positive vote, or cast ballot disagrees with `v`. -/
def Fast.earlyAgainst (v : ConsensusVal) (F : Fast) : List ℕ :=
  participants.filter fun n =>
    F.earlyMsgs.any (fun m => decide (m.1 = n) && !isVoteFor v (some m.2)) ||
    F.voteMsgs.any (fun m => decide (m.1 = n) &&
      match m.2 with | some w => !isVoteFor v (some w) | none => false) ||
    F.grp.ballotMsgs.any (fun m => decide (m.1 = n) && !isVoteFor v (some m.2.2))

/-- The value to choose, given the vote `o` of the node: if the node cast an early vote for `v`
and no weak quorum disagrees, choose `v`; otherwise fall back to the ordinary vote choice. -/
def Fast.choice (votes : List ConsensusVal) (o : Option ConsensusVal) (F : Fast) :
    Option ConsensusVal :=
  match F.early with
  | some v =>
    if !isWeakQuorumB (F.earlyAgainst v) then some v
    else
      match o with
      | some w => if isWeakQuorumB (F.voters fun o' => !isVoteFor w o') then none else some w
      | none =>
        F.votedValues.find? fun w =>
          !isWeakQuorumB (F.voters fun o' => !isVoteFor w o') && isValid votes w
  | none =>
    match o with
    | some v => if isWeakQuorumB (F.voters fun o' => !isVoteFor v o') then none else some v
    | none =>
      F.votedValues.find? fun v =>
        !isWeakQuorumB (F.voters fun o' => !isVoteFor v o') && isValid votes v

/-- The ballots `b` and `c` are equal. -/
def Ballot.same (b c : Ballot) : Bool :=
  decide (b.1 = c.1) && bytesEqual (ConsensusValSerial.encode b.2) (ConsensusValSerial.encode c.2)

/-- The participants whose ballot was received and satisfies `p`. -/
def Group.casters (p : Ballot → Bool) (G : Group) : List ℕ :=
  participants.filter fun n => G.ballotMsgs.any fun m => decide (m.1 = n) && p m.2

/-- The participants whose state was received and satisfies `p`. -/
def Group.states (p : Option Ballot → Bool) (G : Group) : List ℕ :=
  participants.filter fun n => G.stateMsgs.any fun m => decide (m.1 = n) && p m.2

/-- The state `o` is a commit to `b`. -/
def isCommitTo (b : Ballot) : Option Ballot → Bool
  | none => false
  | some c => c.same b

/-- Commit to the ballot of the node, if its members are a quorum, all have cast the same, and the node
has not made its choice. With the TRO output of round `0`, a node that has not committed gives up. -/
def Group.fix (free tro : Bool) (G : Group) : Group × List ByteString :=
  match G.state with
  | some _ => (G, [])
  | none =>
    match (if free then G.ballot else none).filter fun b =>
        isQuorumB b.1 && b.1.all fun j => inNats j (G.casters fun c => c.same b) with
    | some b => ({ G with state := some (some b) }, [encodeState (some b)])
    | none => if tro then ({ G with state := some none }, [encodeState none]) else (G, [])

/-- The ballot to which all its members, a quorum, have committed. -/
def Group.decided (G : Group) : Option Ballot :=
  (G.stateMsgs.filterMap Prod.snd).find? fun b =>
    isQuorumB b.1 && b.1.all fun j => inNats j (G.states (isCommitTo b))

/-- No ballot can be decided without the node `nid`: a quorum of nodes has voted for a value or cast a
ballot, and `nid` is a member of each of these ballots. -/
def Fast.clear (nid : ℕ) (F : Fast) : Bool :=
  isQuorumB (participants.filter fun n =>
    inNats n (F.voters Option.isSome) || inNats n (F.grp.casters fun b => inNats nid b.1)) &&
  match F.grp.state with
  | some (some _) => false
  | _ => true

/-- The participants that have voted for a value or cast a ballot for `v`. -/
def Fast.backers (v : ConsensusVal) (F : Fast) : List ℕ :=
  participants.filter fun n =>
    inNats n (F.voters Option.isSome) || inNats n (F.grp.casters fun b => isVoteFor v (some b.2))

/-- The participants whose early vote for `v` was received. -/
def Fast.earlyVoters (v : ConsensusVal) (F : Fast) : List ℕ :=
  participants.filter fun n => F.earlyMsgs.any fun m => decide (m.1 = n) && isVoteFor v (some m.2)

/-- The node does not wait for its ballot: it has cast none, or a member has voted for a value. The
ballot is then decided only if this member has cast it as well, which no honest node does. -/
def Fast.ballotOff (F : Fast) : Bool :=
  match F.grp.ballot with
  | none => true
  | some b => b.1.any fun j => inNats j (F.voters Option.isSome)

/-- The value with the early votes of a quorum, for a node that does not wait for its ballot. -/
def Fast.earlyQuorum (F : Fast) : Option ConsensusVal :=
  if F.ballotOff then (F.earlyMsgs.map Prod.snd).find? fun v => isQuorumB (F.earlyVoters v) else none

/-- The value of the ballot of the node, once a quorum has voted for a value or cast a ballot for this
value: every ballot that can be decided is then for it. -/
def Fast.ownFollow (F : Fast) : Option ConsensusVal :=
  match F.grp.ballot with
  | some b => if isQuorumB (F.backers b.2) then some b.2 else none
  | none => none

/-- The value `v` of every fast decision that can be made: a quorum has cast an early vote for `v`
(`Fast.earlyQuorum`); or a quorum has voted for a value or cast a ballot for `v`, and the node itself
(`Fast.ownFollow`) or a weak quorum has cast a ballot for `v`. -/
def Fast.follow (F : Fast) : Option ConsensusVal :=
  match F.earlyQuorum with
  | some v => some v
  | none =>
    match F.ownFollow with
    | some v => some v
    | none =>
      (F.grp.ballotMsgs.map fun m => m.2.2).find? fun v =>
        isWeakQuorumB (F.grp.casters fun b => isVoteFor v (some b.2)) && isQuorumB (F.backers v)

/-- The ballots of a quorum with a commit received, except those against which a weak quorum of members
has another state. -/
def Group.open (G : Group) : List Ballot :=
  (G.stateMsgs.filterMap Prod.snd).filter fun b =>
    isQuorumB b.1 && !isWeakQuorumB ((G.states fun o => !isCommitTo b o).filter fun j => inNats j b.1)

/-- Choose once the votes of a quorum are there, and either a quorum matches the node's own
positive vote or all nodes whose flush was received have voted. -/
def Fast.choose (nid : ℕ) (votes : List ConsensusVal) (F : Fast) : Fast :=
  match F.pick, F.vote with
  | none, some o =>
    let w := F.voters fun _ => true
    let fastMatch :=
      match o with
      | some v => isQuorumB (F.voters (isVoteFor v))
      | none => false
    if F.clear nid && isQuorumB w && (fastMatch || F.flushMsgs.all fun j => inNats j w) then
      { F with pick := F.choice votes o }
    else F
  | _, _ => F

/-- Handle a message: record the messages `<Activated, r>` and those of the fast choice, ignore the
others. -/
def Node.handleMsg (msg : Message) (s : Node) : Node :=
  match decodeActivated msg.2 with
  | some r => s.recvActivated r msg.1
  | none => { s with fast := s.fast.recv participants.length msg.1 msg.2 }

/-- The value for which all participants have cast an early vote. -/
def Fast.earlyUnanimous (F : Fast) : Option ConsensusVal :=
  (F.earlyMsgs.map Prod.snd).find? fun v => participants.all fun n =>
    F.earlyMsgs.any fun m => decide (m.1 = n) && isVoteFor v (some m.2)

/-- The value for which all participants have voted. -/
def Fast.unanimous (F : Fast) : Option ConsensusVal :=
  (F.voteMsgs.filterMap Prod.snd).find? fun v => participants.all fun n =>
    F.voteMsgs.any fun m => decide (m.1 = n) && isVoteFor v m.2

/-- The participants whose candidate was received and satisfies `p`. -/
def Lock.cands (p : ConsensusVal → Bool) (L : Lock) : List ℕ :=
  participants.filter fun n => L.candMsgs.any fun m => decide (m.1 = n) && p m.2

/-- The participants whose mark was received and satisfies `p`. -/
def Lock.marks (p : Option ConsensusVal → Bool) (L : Lock) : List ℕ :=
  participants.filter fun n => L.markMsgs.any fun m => decide (m.1 = n) && p m.2

/-- The value marked by a quorum. -/
def Lock.decided (L : Lock) : Option ConsensusVal :=
  (L.markMsgs.filterMap Prod.snd).find? fun v => isQuorumB (L.marks (isVoteFor v))

/-- The value that is the candidate of all participants. -/
def Lock.unanimous (L : Lock) : Option ConsensusVal :=
  (L.candMsgs.map Prod.snd).find? fun v => participants.all fun n =>
    L.candMsgs.any fun m => decide (m.1 = n) && isVoteFor v (some m.2)

/-- Send the candidate `o`, if there is one and none was sent. -/
def Lock.sendCand (o : Option ConsensusVal) (L : Lock) : Lock × List ByteString :=
  match L.cand, o with
  | none, some v => ({ L with cand := some v }, [encodeCand v])
  | _, _ => (L, [])

/-- Send the mark: a value that is the candidate of a quorum (using 1-byte `MarkSelf` if it equals
the node's own candidate); none if the node has the TRO output of round `0` and the candidates of a
quorum, but no such value. -/
def Lock.sendMark (tro : Bool) (L : Lock) : Lock × List ByteString :=
  match L.mark with
  | some _ => (L, [])
  | none =>
    match (L.candMsgs.map Prod.snd).find? fun v => isQuorumB (L.cands fun w => isVoteFor v (some w)) with
    | some v =>
      let msg :=
        match L.cand with
        | some w => if bytesEqual (ConsensusValSerial.encode w) (ConsensusValSerial.encode v)
            then encodeMarkSelf else encodeMark (some v)
        | none => encodeMark (some v)
      ({ L with mark := some (some v) }, [msg])
    | none =>
      if tro && isQuorumB (L.cands fun _ => true) then
        ({ L with mark := some none }, [encodeMark none])
      else (L, [])

/-- The marked values against which there is no quorum of marks. -/
def Lock.open (L : Lock) : List ConsensusVal :=
  (L.markMsgs.filterMap Prod.snd).filter fun v => !isQuorumB (L.marks fun o => !isVoteFor v o)

/-- The value to lock. A node locks the value it has marked. Without one, it waits for the marks of a
quorum, and until there is a quorum of marks against each marked value but one. It locks this one once
a weak quorum has it as candidate, and its own candidate if there is none. -/
def Lock.choice (L : Lock) : Option ConsensusVal :=
  match L.mark with
  | none => none
  | some (some v) => some v
  | some none =>
    if isQuorumB (L.marks fun _ => true) then
      match L.open with
      | [] => L.cand
      | u :: l =>
        if l.all (fun w => isVoteFor u (some w)) &&
            isWeakQuorumB (L.cands fun w => isVoteFor u (some w)) then some u
        else none
    else none

/-- Lock a value, if none is locked and there is one to lock. -/
def Lock.close (L : Lock) : Lock :=
  match L.value with
  | some _ => L
  | none => { L with value := L.choice }

/-- The step of the lock at a send, with the candidate `o`. -/
def Lock.send (o : Option ConsensusVal) (tro : Bool) (L : Lock) : Lock × List ByteString :=
  (((L.sendCand o).1.sendMark tro).1.close, (L.sendCand o).2 ++ ((L.sendCand o).1.sendMark tro).2)

/-- The value for which a weak quorum of participants has forwarded an `earlyUnanimous` decision. -/
def Fast.decidedEarlyFwd (F : Fast) : Option ConsensusVal :=
  (F.earlyMsgs.map Prod.snd).find? fun v =>
    isWeakQuorumB (participants.filter fun n =>
      inNats n F.decEarlyMsgs && F.earlyMsgs.any fun m => decide (m.1 = n) && isVoteFor v (some m.2))

/-- The value known to be decided from early votes, forwarded early decisions, votes, the group
decision, the candidates or the marks. -/
def Fast.decided (F : Fast) : Option ConsensusVal :=
  F.earlyUnanimous <|> (F.decidedEarlyFwd <|>
    (F.unanimous <|> (F.grp.decided.map Prod.snd <|> (F.lock.unanimous <|> F.lock.decided))))

/-- The message carrying the input of the node, if it has one and has not sent it. -/
def Fast.sendInput (proposal : Option ConsensusVal) (F : Fast) : Fast × List ByteString :=
  match F.inSent, proposal with
  | false, some v => ({ F with inSent := true }, [encodeInput v])
  | _, _ => (F, [])

/-- Send an early vote for the first participant's validated input as soon as it arrives
(after the initial validation burst begins). Uses 1-byte `EarlySelf` when voting for the sender's
own already-sent input. Also serves as the node's FIFO flush. -/
def Fast.sendEarly (nid : ℕ) (proposal : Option ConsensusVal) (votes : List ConsensusVal) (F : Fast) : Fast × List ByteString :=
  if F.early.isNone && F.vote.isNone && F.lock.cand.isNone && decide (10 ≤ votes.length) then
    match participants.head? with
    | some leader =>
      match F.inMsgs.find? fun m => decide (m.1 = leader) && isValid votes m.2 with
      | some (_, v) =>
        let msg :=
          if F.inSent && decide (leader = nid) &&
              proposal.any (fun p => bytesEqual (ConsensusValSerial.encode p) (ConsensusValSerial.encode v)) then
            encodeEarlySelf
          else encodeEarly v
        ({ F with early := some v, flushSent := true }, [msg])
      | none => (F, [])
    | none => (F, [])
  else (F, [])

/-- Send the 1-byte FIFO flush (`[2]`) once before voting if no early vote has been sent yet. -/
def Fast.sendFlush (votes : List ConsensusVal) (F : Fast) : Fast × List ByteString :=
  if F.vote.isNone && !F.flushSent &&
      (F.ready votes || (decide (10 ≤ votes.length) && !F.inMsgs.isEmpty)) then
    ({ F with flushSent := true }, [encodeFlush])
  else (F, [])

/-- The value that the node takes from the TRO output of round `0`: the early vote or ordinary vote,
if there is one. -/
def Node.fallback (s : Node) : Option ConsensusVal :=
  match s.fast.early, s.fast.vote with
  | some v, _ => (s.troInput 0).map fun _ => v
  | none, some (some v) => (s.troInput 0).map fun _ => v
  | none, _ => s.troInput 0

/-- The candidate of the node in round `0`. -/
def Node.candInput (s : Node) : Option ConsensusVal :=
  match s.fast.grp.state, s.fast.pick with
  | some (some b), _ => some b.2
  | _, some v => some v
  | o, none =>
    match s.fast.earlyUnanimous with
    | some v => some v
    | none =>
      match s.fast.follow with
      | some v => some v
      | none =>
      if o.isSome && isQuorumB (s.fast.grp.states fun _ => true) then
        match s.fast.grp.open with
        | [] => s.fallback
        | b :: l =>
          if l.all (fun c => c.same b) && isWeakQuorumB (s.fast.grp.casters fun c => c.same b) then
            some b.2
          else none
      else none

/-- The step of the group decision at a send. -/
def Fast.fix (tro : Bool) (F : Fast) : Fast :=
  { F with grp := (F.grp.fix F.pick.isNone tro).1 }

/-- The step of the fast choice at a send: fix the state of the group decision, choose if possible, and
send the new messages. Coalesces a newly committed ballot with the node's first candidate into the
0-byte `StateConfirm` (`[]`) and coalesces `earlyUnanimous` decision forwarding with `CandEarly`
into 1-byte `DecEarly` (`[21]`). -/
def Node.fastSend (nid : ℕ) (s : Node) : Node × List ByteString :=
  let tro := (s.troOutputs.lookup 0).isSome
  let gf := s.fast.grp.fix s.fast.pick.isNone tro
  let p1 := ({ s.fast with grp := gf.1 }.choose nid s.validVotes).sendInput s.proposal
  let pe := p1.1.sendEarly nid s.proposal s.validVotes
  let p2 := pe.1.castVote nid s.validVotes tro
  let p3 := p2.1.sendFlush s.validVotes
  let p4 := p3.1.lock.send (Node.candInput { s with fast := p3.1 }) tro
  let w := if p3.1.vote.isSome && isQuorumB (p3.1.voters fun _ => true) && p3.1.wait < fallbackTicks
    then p3.1.wait + 1 else p3.1.wait
  let candMsg (v : ConsensusVal) : ByteString :=
    if p3.1.early.any (fun e => bytesEqual (ConsensusValSerial.encode e) (ConsensusValSerial.encode v)) then
      if p3.1.earlyUnanimous.any (fun u => bytesEqual (ConsensusValSerial.encode u) (ConsensusValSerial.encode v)) then
        encodeDecEarly
      else encodeCandEarly
    else if p3.1.grp.ballot.any (fun b => bytesEqual (ConsensusValSerial.encode b.2) (ConsensusValSerial.encode v)) then
      encodeCandBallot
    else if p3.1.inSent && s.proposal.any (fun prop => bytesEqual (ConsensusValSerial.encode prop) (ConsensusValSerial.encode v)) then
      encodeCandSelf
    else encodeCand v
  let tail :=
    match s.fast.grp.state, gf.1.state, p3.1.lock.cand with
    | none, some (some b), none =>
      encodeStateConfirm :: ((p3.1.lock.sendCand (some b.2)).1.sendMark tro).2
    | _, _, none =>
      match Node.candInput { s with fast := p3.1 } with
      | some v => gf.2 ++ candMsg v :: ((p3.1.lock.sendCand (some v)).1.sendMark tro).2
      | none => gf.2 ++ p4.2
    | _, _, _ => gf.2 ++ p4.2
  ({ s with fast := { p3.1 with lock := p4.1, wait := w } },
    p1.2 ++ pe.2 ++ p2.2 ++ p3.2 ++ tail)

/-- The round-service gate: the node has cast its round-zero vote, received votes from a quorum,
and completed the optimistic fast-path window (`fallbackTicks`). All hold independently of RBC and TRO. -/
def Node.roundsReady (s : Node) : Bool :=
  s.fast.vote.isSome && isQuorumB (s.fast.voters fun _ => true) && decide (fallbackTicks ≤ s.fast.wait)

/-- Service the activated rounds after passing `roundsReady`. -/
def Node.rounds (s : Node) : List ℕ :=
  if s.roundsReady then List.range (s.actRound + 1) else []

/-- The Das protocol, as an MVA implementation using reliable broadcast and TRO. -/
def impl (f : ℕ) [Byzantine.ConsensusNodeAssump] [Byzantine.StandardConfig f] [AsksConfig] :
    MvaImplWithRbcTro where
  NodeState := Node
  nodeInit _ := Node.init
  addValidVote _ v s := s.addValidVote v
  propose _ v s := if s.proposal = none then s.propose v else s
  handleMsg _ msg s := s.handleMsg msg
  localStep _ s := [(s.decideAll, 1)]
  localStep_valid _ _ := dist_prob_valid_single _
  send nid s :=
    ((s.activate.1.fastSend nid).1, s.activate.2.map encodeActivated ++ (s.activate.1.fastSend nid).2)
  asksActivate _ s := (s, [])
  asksDeal _ s := (s, [])
  asksReconstruct _ s := (s, [])
  asksCallEval _ s := (s, [])
  crhCallEval _ s := (s, [])
  asksHandleDelivDeal _ _ s := s
  asksHandleDelivEval _ _ _ s := s
  crhHandleDelivEval _ _ _ s := s
  tryReturn _ s :=
    match s.findCommitted with
    | none => s.fast.decided.bind fun v => if v ∈ s.validVotes then some v else none
    | some v => if v ∈ s.validVotes then some v else none
  markReturned _ s := s.setReturned
  rbcActivate _ s :=
    (s, s.rounds.flatMap fun r => participants.flatMap fun s' => [rbc1Id s' r, rbc2Id s' r])
  rbcBroadcast nid s :=
    (s, s.rounds.flatMap fun r =>
      ((s.rbc1Input r).map fun v => ((rbc1Id nid r).2, ConsensusValSerial.encode v)).toList ++
      ((s.rbc2Input r).map fun v => ((rbc2Id nid r).2, ConsensusValSerial.encode v)).toList)
  rbcHandleDeliver _ i p s := s.recvRbcOutput i p
  troActivate _ s := (s, s.rounds)
  troAddValidVote _ s := (s, s.rounds.flatMap fun r => (s.troVotes r).map fun v => (r, v))
  troPropose nid s :=
    (s, if s.findCommitted.isSome then []
      else s.rounds.filterMap fun r => (s.troProposal nid r).map fun v => (r, v))
  troHandleDeliver _ r out s := s.recvTroOutput r out

/-! ### Sanity checks -/

attribute [local instance_reducible] impl

section Sanity

variable {f : ℕ} [Byzantine.ConsensusNodeAssump] [Byzantine.StandardConfig f] [AsksConfig]

theorem impl_tryReturn (nid : ℕ) (s : Node) :
    (impl f).tryReturn nid s =
      match s.findCommitted with
      | none => s.fast.decided.bind fun v => if v ∈ s.validVotes then some v else none
      | some v => if v ∈ s.validVotes then some v else none := rfl

theorem tryReturn_eq_some_iff {nid : ℕ} {s : Node} {v : ConsensusVal} :
    (impl f).tryReturn nid s = some v ↔
      (s.findCommitted = some v ∨ (s.findCommitted = none ∧ s.fast.decided = some v)) ∧
        v ∈ s.validVotes := by
  rw [impl_tryReturn]
  rcases hc : s.findCommitted with _ | w
  · rcases hu : s.fast.decided with _ | w
    · simp
    · by_cases hw : w ∈ s.validVotes
      · simp only [Option.bind_some, hw, if_true, Option.some.injEq, reduceCtorEq, true_and,
          false_or]
        exact ⟨fun h => ⟨h, h ▸ hw⟩, fun h => h.1⟩
      · simp only [Option.bind_some, hw, if_false, reduceCtorEq, Option.some.injEq, true_and,
          false_or, false_iff, not_and]
        rintro rfl
        exact hw
  · by_cases hw : w ∈ s.validVotes
    · simp only [hw, if_true, Option.some.injEq, reduceCtorEq, false_and, or_false]
      exact ⟨fun h => ⟨h, h ▸ hw⟩, fun h => h.1⟩
    · simp only [hw, if_false, reduceCtorEq, Option.some.injEq, false_and, or_false, false_iff,
        not_and]
      rintro rfl
      exact hw

/-- A committed value absent from the node's valid votes cannot be returned. -/
theorem tryReturn_committed_unvalidated {nid : ℕ} {s : Node} {v : ConsensusVal}
    (hc : s.findCommitted = some v) (hv : v ∉ s.validVotes) :
    (impl f).tryReturn nid s = none := by
  simp [impl_tryReturn, hc, hv]

/-- Explicitly adding the committed value as a valid vote makes it returnable. -/
theorem tryReturn_committed_addValidVote {nid : ℕ} {s : Node} {v : ConsensusVal}
    (hc : s.findCommitted = some v) :
    (impl f).tryReturn nid (s.addValidVote v) = some v := by
  change Das.findCommitted s.decisions (s.actRound + 1) = some v at hc
  rw [impl_tryReturn]
  simp only [Node.addValidVote, Node.findCommitted]
  rw [hc]
  simp

@[simp] theorem impl_markReturned (nid : ℕ) (s : Node) :
    (impl f).markReturned nid s = s.setReturned := rfl

@[simp] theorem returned_doReturn (st : (impl f).State) (nid : ℕ) :
    ((impl f).node ((impl f).doReturn nid st) nid).returned = true := by
  rw [MvaImplWithRbcTro.node_doReturn_self]
  rfl

theorem impl_localStep (nid : ℕ) (s : Node) :
    (impl f).localStep nid s = [(s.decideAll, 1)] := rfl

theorem rbcHandleDeliver_of_undecodable {nid : ℕ} {i : RbcId} {p : ByteString} {s : Node}
    (h : ConsensusValSerial.decode p = none) : (impl f).rbcHandleDeliver nid i p s = s := by
  change s.recvRbcOutput i p = s
  unfold Node.recvRbcOutput
  rw [h]
  split <;> simp_all

theorem rbc1Outputs_rbcHandleDeliver {nid s' r : ℕ} {i : RbcId} {v : ConsensusVal} {s : Node}
    (h : i = rbc1Id s' r) :
    ((impl f).rbcHandleDeliver nid i (ConsensusValSerial.encode v) s).rbc1Outputs.lookup (r, s')
      = some v := by
  subst h
  change (s.recvRbcOutput (rbc1Id s' r) _).rbc1Outputs.lookup (r, s') = some v
  rw [Node.recvRbcOutput, decodeTag_rbc1Id, ConsensusValSerial.decode_encode]
  simp [Node.recvRbc1Output, rbc1Id]

theorem rbc2Outputs_rbcHandleDeliver {nid s' r : ℕ} {i : RbcId} {v : ConsensusVal} {s : Node}
    (h : i = rbc2Id s' r) :
    ((impl f).rbcHandleDeliver nid i (ConsensusValSerial.encode v) s).rbc2Outputs.lookup (r, s')
      = some v := by
  subst h
  change (s.recvRbcOutput (rbc2Id s' r) _).rbc2Outputs.lookup (r, s') = some v
  rw [Node.recvRbcOutput, decodeTag_rbc2Id, ConsensusValSerial.decode_encode]
  simp [Node.recvRbc2Output, rbc2Id]

end Sanity

end Protocol

end Das
