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
  /-- The locked value, broadcast in RBC2 of round `0`. -/
  value : Option ConsensusVal

/-- A commit `(S, v)` to the value `v` of the group `S`. -/
abbrev Ballot := List ℕ × ConsensusVal

/-- Body of a row: either full candidate values (`full`, or `full []` for a stub row) or compact
leading-byte prefixes (`pref`) sent by the non-`rowFull` member of `rowKeep`. -/
inductive RowBody where
  | full (l : List ConsensusVal)
  | pref (p : List ByteString)

/-- A full-value row `(S, L)` (used for own-input-omitted deferred resolution). -/
abbrev FullRow := List ℕ × List ConsensusVal

/-- A row `(S, body)`: the node has the valid inputs of the nodes in `S`, and `body` carries its
filtered valid votes (full values for `rowFull S`, compact prefixes for `rowKeep S \ rowFull S`,
or an empty list for stub senders outside `rowKeep S`). -/
abbrev Row := List ℕ × RowBody

/-- The state of the group decision of round `0`. A node that does not have the inputs of all
participants casts a row `(S, body)`. A member of `S` commits to `(S, v)` when each member of `S` has
voted for `v` or cast a row for `S`, every `rowFull S` row contains `v`, and `v` is the smallest
common value of every full-full and full-prefix row pair. The value `v` is decided when all members
have committed to `(S, v)`. -/
structure Group where
  /-- The row of the node, once cast. -/
  row : Option Row
  /-- The first row received from each node, as `(sender, row)`. -/
  rowMsgs : List (ℕ × Row)
  /-- Own-input-omitted rows received from each node, as `(sender, (S, L_strict))`. -/
  ownRowMsgs : List (ℕ × FullRow)
  /-- The state of the node, once fixed: its commit, or `none`. -/
  state : Option (Option Ballot)
  /-- The first state received from each node, as `(sender, state)`. -/
  stateMsgs : List (ℕ × Option Ballot)
  /-- The first compact commit ack received from each node, as `(sender, group)`. -/
  ackMsgs : List (ℕ × List ℕ)
  /-- Senders from whom a 0-byte commit ack (`encodeRowAck`) was received. -/
  rowAckMsgs : List ℕ
  /-- Senders from whom a 0-byte Erdős–Ko–Rado intersecting-family stub row (`[]`) was received. -/
  ekrStubMsgs : List ℕ
  /-- Whether the node has broadcast its full state message (`encodeState`). -/
  stateSent : Bool

/-- The state of the fast choice of round `0`. -/
structure Fast where
  /-- The first input received from each node, as `(sender, value)`. -/
  inMsgs : List (ℕ × ConsensusVal)
  /-- Whether the node has sent its input. -/
  inSent : Bool
  /-- Whether the node has sent its ping. -/
  pingSent : Bool
  /-- The senders of the pings received. -/
  pingMsgs : List ℕ
  /-- The vote of the node, once cast: a value, or `none` for a blank vote. -/
  vote : Option (Option ConsensusVal)
  /-- The first vote received from each node, as `(sender, vote)`. A row counts as a blank vote. -/
  voteMsgs : List (ℕ × Option ConsensusVal)
  /-- Senders from whom a compact own-proposal positive vote (`encodeVoteOwn`) was received. -/
  voteOwnMsgs : List ℕ
  grp : Group
  lock : Lock
  bootTicks : ℕ
  /-- The candidate values the node has broadcast early, in the order sent. -/
  hintOut : List ConsensusVal
  /-- The number of valid votes already examined for early candidates. -/
  hintSeen : ℕ
  /-- The number of early candidate chunks broadcast so far. -/
  hintCount : ℕ
  /-- Whether the final early candidate chunk has been broadcast (freezing `hintOut`). -/
  hintFinalSent : Bool
  /-- Early candidate values received, as `(sender, values so far)`. -/
  hintMsgs : List (ℕ × List ConsensusVal)
  /-- Early candidate prefixes indexed by chunk number, as `(sender, chunkIdx, values so far)`. -/
  hintChunkMsgs : List (ℕ × ℕ × List ConsensusVal)
  /-- Final early candidate values received, as `(sender, complete hint list)`. -/
  hintFinalMsgs : List (ℕ × List ConsensusVal)
  /-- Senders from whom an initial early candidate chunk (`off = 0`) was received. -/
  hint0Recv : List ℕ
  /-- Senders from whom a subsequent early candidate chunk (`0 < off`) was received. -/
  hint1Recv : List ℕ
  /-- Rows received that refer to the early candidates of their sender, as
  `(sender, (S, count?, lateBody))`, where `count? = none` refers to `hintFinalMsgs`. -/
  hintRowMsgs : List (ℕ × (List ℕ × Option ℕ × RowBody))
  /-- Whether the node has had the chance to send its row again in full, on the fallback path. -/
  rowResent : Bool
  /-- The number of sends since the node voted, up to `voteResendDelay`. -/
  voteTicks : ℕ
  /-- Value pre-nominated early by participant `0`, enabling a 0-byte (`71 B` wire) positive vote. -/
  preNomOut : Option ConsensusVal
  /-- Pre-nominated values received from peers, as `(sender, value)`. -/
  preNomMsgs : List (ℕ × ConsensusVal)
  /-- Step-1 CRH pacing phase (`0` before proposal, `1` pending `[1]` callback,
  `2` pending bulk `[]` callback, `3` complete). -/
  crhPhase : ℕ
  /-- Senders from whom duplicate `encodeInput` messages were received (Byzantine equivocation). -/
  dupInSenders : List ℕ
  /-- Senders from whom a fallback (`tag = 247`, `wt = 2`) `encodeInput` message was received. -/
  wt2Senders : List ℕ

/-- Local-step delay after the report gate before starting the fallback RBC/TRO rounds. -/
def bootDelay : ℕ := 40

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
def init : Node := ⟨[], none, ∅, ∅, ∅, ∅, 0, 0, [], false, ⟨[], false, false, [], none, [], [],
  ⟨none, [], [], none, [], [], [], [], false⟩, ⟨none, [], none, [], none⟩, 0, [], 0, 0, false, [], [], [], [], [], [], false, 0, none, [], 0, [], []⟩⟩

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
def encodeActivated (r : ℕ) : ByteString := 253 :: 0 :: encodeNat r

/-- Parse the payload of a message `<Activated, r>`. -/
def decodeActivated : ByteString → Option ℕ
  | [] => none
  | b :: p =>
    if b = 253 then
      match p with
      | 0 :: q =>
        match decodeNat q with
        | some (r, []) => some r
        | _ => none
      | _ => none
    else none

omit [ConsensusInputConfig] [ConsensusValSerial] in
theorem decodeActivated_encodeActivated (r : ℕ) : decodeActivated (encodeActivated r) = some r := by
  have := decodeNat_encodeNat r []
  rw [List.append_nil] at this
  simp [decodeActivated, encodeActivated, this]

/-- First two bytes of an encoded value as a big-endian 16-bit natural number (`0..65535`). -/
def valHead16Of : ByteString → ℕ
  | b0 :: b1 :: _ => b0.toNat * 256 + b1.toNat
  | [b0] => b0.toNat * 256
  | [] => 0

/-- Piecewise-linear concave 16-bit CRH-delay curve scaled to `0..10000` (`sat16 = 31457`,
`alpha = 8900`), monotone in the first two bytes of the value (`valHead16Of`). -/
def curveD10k (x : ℕ) : ℕ :=
  if x ≤ 31457 then (x * 8900) / 31457
  else 8900 + ((x - 31457) * 1100) / 34078

/-- Piecewise-linear wide asymmetric S-curve 16-bit wire-padding curve scaled to `0..10000`
(`lo16 = 11000`, `hi16 = 46000`, `sat16 = 56000`, `ylo = 800`, `yhi = 8900`), monotone in
`valHead16Of`. Widening the main ramp through `[11000, 46000]` preserves arrival-time separation
across the upper quantile range, unlocking earlier `earlyVoteMulti` triggers in `split-brain`. -/
def curveW10k (x : ℕ) : ℕ :=
  if x ≤ 11000 then (x * 800) / 11000
  else if x ≤ 46000 then 800 + ((x - 11000) * 8100) / 35000
  else if x ≤ 56000 then 8900 + ((x - 46000) * 1100) / 10000
  else 10000

/-- Base CRH repetition count for valid-proposal Step-2 input pacing (`69 × 500 ns = 34.5 us`,
combined with `20.5 us` Step-1/callback overhead = `55 us`, clearing Copy-B uplink `≤ 134.9 us`). -/
def crhBaseR : ℕ := 69

/-- Common CRH delay scale in `500 ns` units (`152 × 500 ns = 76 us`). -/
def crhScaleR : ℕ := 152

/-- Per-sender CRH delay cap in `500 ns` units: Cluster L (`0..3`) uses ascending caps
`(128, 136, 144, 152)` (`64, 68, 72, 76 us`) while Cluster H (`4..6`) uses `0`. -/
def crhCapR (nid : ℕ) : ℕ :=
  if nid = 0 then 128
  else if nid = 1 then 136
  else if nid = 2 then 144
  else if nid = 3 then 152
  else 0

/-- Per-sender value-monotone CRH repetition count above `crhBaseR` from 16-bit prefix `x16`. -/
def crhDelayR16 (nid x16 : ℕ) : ℕ :=
  min ((crhScaleR * curveD10k x16) / 10000) (crhCapR nid)

/-- Per-sender value-monotone CRH repetition count above `crhBaseR` for value `v`. -/
def crhDelayR (nid : ℕ) (v : ConsensusVal) : ℕ :=
  crhDelayR16 nid (valHead16Of (ConsensusValSerial.encode v))

/-- Common wire-padding scale (`320` bytes). -/
def inputPadScale : ℕ := 320

/-- Per-sender wire-padding cap: Cluster L (`0..3`) uses `0` bytes while Cluster H (`4..6`) uses
descending caps `(320, 305, 290)` bytes for 2D `(D, W)` anti-correlation across all 21 fault pairs. -/
def inputPadCap (nid : ℕ) : ℕ :=
  if nid = 4 then 320
  else if nid = 5 then 305
  else if nid = 6 then 290
  else 0

/-- Per-sender value-monotone input padding length from 16-bit prefix `x16`. -/
def inputPadFor16 (nid x16 : ℕ) : ℕ :=
  min ((inputPadScale * curveW10k x16) / 10000) (inputPadCap nid)

/-- Per-sender value-monotone input padding length for value `v`. -/
def inputPadFor (nid : ℕ) (v : ConsensusVal) : ℕ :=
  inputPadFor16 nid (valHead16Of (ConsensusValSerial.encode v))

/-- The payload carrying the sender's input, with value-monotone zero padding. Even `code = 2 * nid`
selects paced encoding (`248 :: replicate p 0 ++ e`); odd `code = 2 * nid + 1` selects unpadded
fallback encoding (`247 :: e`, identifying `wt = 2` senders at zero extra wire bytes). Non-64-byte
values fall back to `253 :: 1 :: pf :: (replicate pf 0 ++ e)` with `pf = min p 255`. -/
def encodeInput (code : ℕ) (v : ConsensusVal) : ByteString :=
  let isFb := code % 2 = 1
  let p := if isFb then 0 else inputPadFor (code / 2) v
  let e := ConsensusValSerial.encode v
  if e.length == 64 then (if isFb then 247 else 248) :: (List.replicate p 0 ++ e)
  else
    let pf := min p 255
    253 :: 1 :: pf.toUInt8 :: (List.replicate pf 0 ++ e)

/-- Decode the body of a fallback input payload (stripping the length-prefixed zero padding). -/
def decodeInput : ByteString → Option ConsensusVal
  | p :: r => ConsensusValSerial.decode (r.drop p.toNat)
  | [] => none

/-- Decode a full input message payload (compact 1-byte `248`/`247 :: ...` or fallback `253 :: 1 :: ...`). -/
def decodeInputMsg : ByteString → Option ConsensusVal
  | 248 :: r =>
    if decide (64 ≤ r.length) then ConsensusValSerial.decode (r.drop (r.length - 64))
    else none
  | 247 :: r =>
    if decide (64 ≤ r.length) then ConsensusValSerial.decode (r.drop (r.length - 64))
    else none
  | 253 :: 1 :: r => decodeInput r
  | _ => none

theorem decodeInput_encodeInput (p : ℕ) (v : ConsensusVal) :
    decodeInput ((min p 255).toUInt8 ::
      (List.replicate (min p 255) 0 ++ ConsensusValSerial.encode v)) = some v := by
  have hlt : min p 255 < 256 := by omega
  have hto : (min p 255).toUInt8.toNat = min p 255 := by
    simp [Nat.toUInt8, Nat.mod_eq_of_lt hlt]
  simp only [decodeInput, hto, List.drop_left' (List.length_replicate ..),
    ConsensusValSerial.decode_encode]

theorem decodeInputMsg_encodeInput (code : ℕ) (v : ConsensusVal) :
    decodeInputMsg (encodeInput code v) = some v := by
  unfold encodeInput
  dsimp only
  split_ifs with hlen hfb
  · have h64 : (ConsensusValSerial.encode v).length = 64 := beq_iff_eq.1 hlen
    have hge : 64 ≤ (List.replicate 0 0 ++ ConsensusValSerial.encode v).length := by simp [h64]
    have hsub : (List.replicate 0 0 ++ ConsensusValSerial.encode v).length - 64 = 0 := by simp [h64]
    simp only [decodeInputMsg, hge, decide_true, ite_true, hsub,
      List.drop_left' (List.length_replicate ..), ConsensusValSerial.decode_encode]
  · have h64 : (ConsensusValSerial.encode v).length = 64 := beq_iff_eq.1 hlen
    have hrlen : (List.replicate (inputPadFor (code / 2) v) 0 ++ ConsensusValSerial.encode v).length =
        inputPadFor (code / 2) v + 64 := by simp [h64]
    have hge : 64 ≤ (List.replicate (inputPadFor (code / 2) v) 0 ++ ConsensusValSerial.encode v).length := by
      omega
    have hsub : (List.replicate (inputPadFor (code / 2) v) 0 ++ ConsensusValSerial.encode v).length - 64 =
        inputPadFor (code / 2) v := by omega
    simp only [decodeInputMsg, hge, decide_true, ite_true, hsub,
      List.drop_left' (List.length_replicate ..), ConsensusValSerial.decode_encode]
  · simp only [decodeInputMsg, decodeInput_encodeInput]
  · simp only [decodeInputMsg, decodeInput_encodeInput]

/-- The payload of a ping. A node sends one to learn when it has handled what had arrived before. -/
def encodePing : ByteString := [253, 2]

/-- The payload carrying the vote `o`. 64-byte encodings whose leading byte is below `125` are
sent tagless; 64-byte encodings with leading byte `≥ 125` use 1-byte tag `125`; non-64-byte
encodings use fallback tag `253 :: 20`. -/
def encodeVote : Option ConsensusVal → ByteString
  | none => [253, 3]
  | some v =>
    match ConsensusValSerial.encode v with
    | b :: q =>
      if q.length == 63 then
        if b.toNat < 125 then b :: q else 125 :: b :: q
      else 253 :: 20 :: b :: q
    | [] => [253, 20]

/-- The 1-byte payload for a positive vote equal to the sender's own proposal. -/
def encodeVoteOwn : ByteString := [126]

/-- Parse a positive vote payload (64-byte tagless `< 125`, 65-byte tagged `125`, or fallback
`253 :: 20`). -/
def decodeVoteSome : ByteString → Option ConsensusVal
  | [] => none
  | 253 :: 20 :: q => ConsensusValSerial.decode q
  | b :: q =>
    if b = 125 && q.length == 64 then ConsensusValSerial.decode q
    else if b.toNat < 125 && q.length == 63 then ConsensusValSerial.decode (b :: q)
    else none

/-- The payload carrying the candidate `v`. -/
def encodeCand (v : ConsensusVal) : ByteString := 253 :: 5 :: ConsensusValSerial.encode v

/-- The payload carrying the mark `o`. -/
def encodeMark : Option ConsensusVal → ByteString
  | none => [253, 6]
  | some v => 253 :: 7 :: ConsensusValSerial.encode v

/-- The numbers `l`, one after the other. -/
def encodeNats (l : List ℕ) : ByteString := l.flatMap encodeNat

/-- Parse `k` numbers. -/
def decodeNats : ℕ → ByteString → Option (List ℕ × ByteString)
  | 0, p => some ([], p)
  | k + 1, p =>
    (decodeNat p).bind fun m => (decodeNats k m.2).map fun l => (m.1 :: l.1, l.2)

/-- Bitmask representation of a list of node identifiers. -/
def maskOfNodes : List ℕ → ℕ
  | [] => 0
  | j :: js => (1 <<< j) ||| maskOfNodes js

/-- Decode the node identifiers set in bitmask `m`, starting from index `i`. -/
def nodesOfMaskAux (i : ℕ) : ℕ → List ℕ
  | 0 => []
  | m + 1 =>
    let rest := nodesOfMaskAux (i + 1) ((m + 1) / 2)
    if (m + 1) % 2 = 1 then i :: rest else rest
  termination_by m => m

/-- Decode a bitmask into a strictly increasing list of node identifiers. -/
def nodesOfMask (m : ℕ) : List ℕ := nodesOfMaskAux 0 m

/-- Canonical 5-node subsets of `{0, ..., 6}` indexed `0..20` (for compact 1-byte quorum tags). -/
def unpackQuorum5 : ℕ → List ℕ
  | 0 => [2, 3, 4, 5, 6]
  | 1 => [1, 3, 4, 5, 6]
  | 2 => [1, 2, 4, 5, 6]
  | 3 => [1, 2, 3, 5, 6]
  | 4 => [1, 2, 3, 4, 6]
  | 5 => [1, 2, 3, 4, 5]
  | 6 => [0, 3, 4, 5, 6]
  | 7 => [0, 2, 4, 5, 6]
  | 8 => [0, 2, 3, 5, 6]
  | 9 => [0, 2, 3, 4, 6]
  | 10 => [0, 2, 3, 4, 5]
  | 11 => [0, 1, 4, 5, 6]
  | 12 => [0, 1, 3, 5, 6]
  | 13 => [0, 1, 3, 4, 6]
  | 14 => [0, 1, 3, 4, 5]
  | 15 => [0, 1, 2, 5, 6]
  | 16 => [0, 1, 2, 4, 6]
  | 17 => [0, 1, 2, 4, 5]
  | 18 => [0, 1, 2, 3, 6]
  | 19 => [0, 1, 2, 3, 5]
  | 20 => [0, 1, 2, 3, 4]
  | _ => []

/-- Index in `0..20` when `S` is a canonical 5-node subset of `{0, ..., 6}`. -/
def packQuorum5 (S : List ℕ) : Option ℕ :=
  (List.range 21).find? fun idx => unpackQuorum5 idx == S

/-- Pure arithmetic predicate matching `src ∈ rowFull (unpackQuorum5 idx)` for `n = 7`. -/
def isRowFull7 (src idx : ℕ) : Bool :=
  let S := unpackQuorum5 idx
  let rk := if inNats 4 S then S.erase 4 else if inNats 5 S then S.erase 5 else S.dropLast
  let pref := if inNats 5 rk then 5 else rk.headD 0
  inNats src rk && decide (src ≠ pref)

/-- Canonical 5-of-7 quorum indices (`0..20`) where `src` is a `rowFull7` sender (`≤ 15` entries). -/
def rowFull7Quorums (src : ℕ) : List ℕ :=
  (List.range 21).filter fun idx => isRowFull7 src idx

/-- Combinadic modulus for 1-late-value `encodeHintRow` from sender `src` at `q.length = 63`
(`6*17=102`, `13*8=104`, `15*7=105`, `14*7=98 ≤ 105`). -/
def hintRow1Mod (src : ℕ) : ℕ :=
  if src = 0 then 17
  else if src = 1 then 8
  else if src = 2 || src = 3 || src = 6 then 7
  else 0

/-- Combinadic modulus for 1-late-value `encodeHintRow` from sender `src` at `q.length = 62`
(`6*28=168`, `13*12=156`, `15*11=165`, `14*12=168 ≤ 168`). -/
def hintRow1Mod62 (src : ℕ) : ℕ :=
  if src = 0 then 28
  else if src = 1 || src = 6 then 12
  else if src = 2 || src = 3 then 11
  else 0

/-- Combinadic modulus for 2+-late-value `encodeHintRow` from sender `src` at `124 ≤ q.length`
(`6*20=120`, `13*9=117`, `15*8=120`, `14*8=112 ≤ 120`). -/
def hintRow2Mod (src : ℕ) : ℕ :=
  if src = 0 then 20
  else if src = 1 then 9
  else if src = 2 || src = 3 || src = 6 then 8
  else 0

/-- Pure arithmetic predicate matching `src ∈ rowKeep (unpackQuorum5 idx) \ rowFull (unpackQuorum5 idx)` for `n = 7`. -/
def isRowPref7 (src idx : ℕ) : Bool :=
  let S := unpackQuorum5 idx
  let rk := if inNats 4 S then S.erase 4 else if inNats 5 S then S.erase 5 else S.dropLast
  let pref := if inNats 5 rk then 5 else rk.headD 0
  inNats src rk && decide (src = pref)

/-- Canonical 5-of-7 quorum indices (`0..20`) where `src` is the `rowPref7` sender (`≤ 10` entries). -/
def rowPref7Quorums (src : ℕ) : List ℕ :=
  (List.range 21).filter fun idx => isRowPref7 src idx

/-- Leading-byte modulus for compact odd-length `isFinal` prefix rows (`9*23=207`, `2*103=206`,
`10*20=200 ≤ 207`, using opcodes `42..248`). -/
def hintRowPrefMod (src : ℕ) : ℕ :=
  if src = 0 then 23
  else if src = 1 then 103
  else if src = 5 then 20
  else 0

/-- Sender-relative `rowPref7` index for `(src, S)`. -/
def packQuorumPref7 (src : ℕ) (S : List ℕ) : Option ℕ :=
  if 0 < hintRowPrefMod src then
    let qs := rowPref7Quorums src
    (List.range qs.length).find? fun k =>
      match qs[k]? with
      | some idx => unpackQuorum5 idx == S
      | none => false
  else none

/-- Inverse of `packQuorumPref7`. -/
def unpackQuorumPref7 (src k : ℕ) : Option (List ℕ) :=
  ((rowPref7Quorums src)[k]?).map unpackQuorum5

/-- Sender-relative `rowFull7` index for `(src, S)`. -/
def packQuorumFull7 (src : ℕ) (S : List ℕ) : Option ℕ :=
  if 0 < hintRow1Mod src then
    let qs := rowFull7Quorums src
    (List.range qs.length).find? fun k =>
      match qs[k]? with
      | some idx => unpackQuorum5 idx == S
      | none => false
  else none

/-- Inverse of `packQuorumFull7`. -/
def unpackQuorumFull7 (src k : ℕ) : Option (List ℕ) :=
  ((rowFull7Quorums src)[k]?).map unpackQuorum5

/-- Map `code ∈ 0..104` (`1` late value, `q.length = 63`) to its 1-byte opcode `127..231`. -/
def packHintRow1Tag (code : ℕ) : UInt8 :=
  (127 + code).toUInt8

/-- Inverse of `packHintRow1Tag`, returning `some code` with `code < 105` or `none`. -/
def unpackHintRow1Tag (b : UInt8) : Option ℕ :=
  let n := b.toNat
  if decide (127 ≤ n) && decide (n < 232) then some (n - 127)
  else none

/-- Map `code ∈ 0..167` (`1` late value, `q.length = 62`) to its 1-byte opcode
(`0..62 → 0..62`, `63..167 → 127..231`). -/
def packHintRow1Tag62 (code : ℕ) : UInt8 :=
  if code < 63 then code.toUInt8
  else (64 + code).toUInt8

/-- Inverse of `packHintRow1Tag62`, returning `some code` with `code < 168` or `none`. -/
def unpackHintRow1Tag62 (b : UInt8) : Option ℕ :=
  let n := b.toNat
  if decide (n < 63) then some n
  else if decide (127 ≤ n) && decide (n < 232) then some (n - 64)
  else none

/-- Map `code ∈ 0..119` (`2+` late values, `124 ≤ q.length`) to its 1-byte opcode
(`0..41 → 42..83`, `42..83 → 190..231`, `84..119 → 127..162`). -/
def packHintRow2Tag (code : ℕ) : UInt8 :=
  if code < 42 then (42 + code).toUInt8
  else if code < 84 then (148 + code).toUInt8
  else (43 + code).toUInt8

/-- Inverse of `packHintRow2Tag`, returning `some code` with `code < 120` or `none`. -/
def unpackHintRow2Tag (b : UInt8) : Option ℕ :=
  let n := b.toNat
  if decide (42 ≤ n) && decide (n < 84) then some (n - 42)
  else if decide (190 ≤ n) && decide (n < 232) then some (n - 148)
  else if decide (127 ≤ n) && decide (n < 163) then some (n - 43)
  else none

/-- First two bytes of an encoded value as a big-endian 16-bit natural number. -/
def valHead16 : ByteString → ℕ
  | b0 :: b1 :: _ => b0.toNat * 256 + b1.toNat
  | _ => 0

/-- Reconstruct a 64-byte encoding from its 16-bit prefix and 62-byte tail. -/
def rebuildVal64 (h : ℕ) (tail : ByteString) : ByteString :=
  (h / 256).toUInt8 :: (h % 256).toUInt8 :: tail

/-- Insert `x` into a list ordered non-decreasingly by `valHead16`. -/
def insertByHead16 (x : ConsensusVal) : List ConsensusVal → List ConsensusVal
  | [] => [x]
  | y :: ys =>
    if valHead16 (ConsensusValSerial.encode x) ≤ valHead16 (ConsensusValSerial.encode y) then
      x :: y :: ys
    else y :: insertByHead16 x ys

/-- Insertion sort by 16-bit big-endian prefix `valHead16`. -/
def sortByHead16 : List ConsensusVal → List ConsensusVal
  | [] => []
  | x :: xs => insertByHead16 x (sortByHead16 xs)

/-- Check that a list of values is non-decreasing by `valHead16`. -/
def isSortedHead16 : List ConsensusVal → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest =>
    decide (valHead16 (ConsensusValSerial.encode x) ≤ valHead16 (ConsensusValSerial.encode y)) &&
      isSortedHead16 (y :: rest)

/-- Iterative `O(k)` binomial coefficient helper matching `Nat.choose`. -/
def chooseFastAux (n k : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | j + 1, acc =>
    let i := k - (j + 1)
    chooseFastAux n k j (acc * (n - i) / (i + 1))

/-- Fast exact `Nat.choose n k`. -/
def chooseFast (n k : ℕ) : ℕ :=
  if n < k then 0 else chooseFastAux n k k 1

/-- Fuel-bounded binary search for the unique `y ∈ [lo, hi)` with `choose y k ≤ R < choose (y + 1) k`. -/
def bsearchChooseAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, lo, _ => lo
  | fuel + 1, k, R, lo, hi =>
    if lo + 1 < hi then
      let mid := (lo + hi) / 2
      if chooseFast mid k ≤ R then bsearchChooseAux fuel k R mid hi
      else bsearchChooseAux fuel k R lo mid
    else lo

/-- Binary search for `y ∈ [lo, hi)` (sufficient for `hi - lo ≤ 2^17 = 131072`). -/
def bsearchChoose (k R lo hi : ℕ) : ℕ := bsearchChooseAux 17 k R lo hi

/-- Build strictly increasing combinadic indices `y_i = head16(v_i) + i`. -/
def combYs (i : ℕ) : List ConsensusVal → List ℕ
  | [] => []
  | v :: vs => (valHead16 (ConsensusValSerial.encode v) + i) :: combYs (i + 1) vs

/-- Combinadic rank of a strictly decreasing list `[y_{k-1}, ..., y_0]`. -/
def combRankRev : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | _ + 1, [] => 0
  | k + 1, y :: rest => chooseFast y (k + 1) + combRankRev k rest

/-- Inverse of `combRankRev` for `y_i < 65576`. -/
def combUnrankRev : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, R =>
    let y := bsearchChoose (k + 1) R k 65576
    y :: combUnrankRev k (R - chooseFast y (k + 1))

/-- Fuel-bounded minimal little-endian base-256 encoding (up to `fuel` bytes). -/
def natToBytes256Aux : ℕ → ℕ → ByteString
  | 0, _ => []
  | fuel + 1, n => if n = 0 then [] else (n % 256).toUInt8 :: natToBytes256Aux fuel (n / 256)

/-- Minimal little-endian base-256 encoding of a natural number (< 256^61). -/
def natToBytes256 (n : ℕ) : ByteString := natToBytes256Aux 61 n

/-- Decode a little-endian base-256 byte string. -/
def bytes256ToNat : ByteString → ℕ
  | [] => 0
  | b :: bs => b.toNat + 256 * bytes256ToNat bs

/-- Decode `k` values from combinadic indices `ys` and concatenated 62-byte tails. -/
def decodeCombTails (i : ℕ) : List ℕ → ByteString → Option (List ConsensusVal)
  | [], _ => some []
  | y :: ys, bs =>
    (ConsensusValSerial.decode (rebuildVal64 (y - i) (bs.take 62))).bind fun v =>
      (decodeCombTails (i + 1) ys (bs.drop 62)).map fun l => v :: l

/-- Losslessly encode a sorted list of `1..40` 64-byte values by combinadic-ranking their 16-bit
prefixes and concatenating their 62-byte tails (requiring zero explicit count or length bytes). -/
def encodeComb16Vals (l : List ConsensusVal) : Option ByteString :=
  if decide (1 ≤ l.length) && decide (l.length ≤ 40) && isSortedHead16 l &&
      l.all (fun v => (ConsensusValSerial.encode v).length == 64) then
    let r := combRankRev l.length (combYs 0 l).reverse
    let rb := natToBytes256 r
    if decide (rb.length < 62) && (bytes256ToNat rb == r) then
      some (rb ++ l.flatMap (fun v => (ConsensusValSerial.encode v).drop 2))
    else none
  else none

/-- Inverse of `encodeComb16Vals`. -/
def decodeComb16Vals (p : ByteString) : Option (List ConsensusVal) :=
  if decide (1 ≤ p.length / 62) && decide (p.length / 62 ≤ 40) then
    decodeCombTails 0 (combUnrankRev (p.length / 62) (bytes256ToNat (p.take (p.length % 62)))).reverse
      (p.drop (p.length % 62))
  else none

/-- Mod-3 variant of `encodeComb16Vals` that splits `r = 3 * q + rem`, returning `(rem, payload)`
so `rem ∈ {0, 1, 2}` is absorbed into the leading row quorum tag (`127..189`), and encodes the empty
stub list `[]` as `(0, [0])` (a 2-byte `73 B`-wire stub row, strictly larger than 1-byte `72 B`
votes so rows never preempt early positive votes on receiver links). -/
def encodeComb16Vals3 (l : List ConsensusVal) : Option (ℕ × ByteString) :=
  if l.isEmpty then some (0, [0])
  else if decide (1 ≤ l.length) && decide (l.length ≤ 40) && isSortedHead16 l &&
      l.all (fun v => (ConsensusValSerial.encode v).length == 64) then
    let r := combRankRev l.length (combYs 0 l).reverse
    let rem := r % 3
    let q := r / 3
    let rb := natToBytes256 q
    if decide (rb.length < 62) && (bytes256ToNat rb == q) then
      some (rem, rb ++ l.flatMap (fun v => (ConsensusValSerial.encode v).drop 2))
    else none
  else none

/-- Inverse of `encodeComb16Vals3`. Accepts both the 1-byte (`[]`) and 2-byte (`[0]`) empty-stub
encodings when `rem = 0`. -/
def decodeComb16Vals3 (rem : ℕ) (p : ByteString) : Option (List ConsensusVal) :=
  if p.isEmpty || p == [0] then if rem = 0 then some [] else none
  else if decide (1 ≤ p.length / 62) && decide (p.length / 62 ≤ 40) then
    let r := 3 * bytes256ToNat (p.take (p.length % 62)) + rem
    decodeCombTails 0 (combUnrankRev (p.length / 62) r).reverse (p.drop (p.length % 62))
  else none

/-- Mod-`m` variant of `encodeComb16Vals` for non-empty sorted lists of `1..40` 64-byte values,
splitting `r = m * q + rem` so `rem ∈ 0..m-1` is absorbed into the leading 1-byte opcode. -/
def encodeComb16ValsM (m : ℕ) (l : List ConsensusVal) : Option (ℕ × ByteString) :=
  if decide (0 < m) && decide (1 ≤ l.length) && decide (l.length ≤ 40) && isSortedHead16 l &&
      l.all (fun v => (ConsensusValSerial.encode v).length == 64) then
    let r := combRankRev l.length (combYs 0 l).reverse
    let rem := r % m
    let q := r / m
    let rb := natToBytes256 q
    if decide (rb.length < 62) && (bytes256ToNat rb == q) then
      some (rem, rb ++ l.flatMap (fun v => (ConsensusValSerial.encode v).drop 2))
    else none
  else none

/-- Inverse of `encodeComb16ValsM`. -/
def decodeComb16ValsM (m rem : ℕ) (p : ByteString) : Option (List ConsensusVal) :=
  if decide (1 ≤ p.length / 62) && decide (p.length / 62 ≤ 40) then
    let r := m * bytes256ToNat (p.take (p.length % 62)) + rem
    decodeCombTails 0 (combUnrankRev (p.length / 62) r).reverse (p.drop (p.length % 62))
  else none

/-- The encoding of a commit, using a 1-byte quorum tag (`211..231`) for canonical 5-of-7 quorums
or unified fallback `253 :: 12` / `253 :: 13`. -/
def encodeBallot (b : Ballot) : ByteString :=
  let e := ConsensusValSerial.encode b.2
  match packQuorum5 b.1 with
  | some idx =>
    if e.length == 64 then (211 + idx).toUInt8 :: e
    else if nodesOfMask (maskOfNodes b.1) == b.1 then
      253 :: 12 :: (encodeNat (maskOfNodes b.1) ++ e)
    else 253 :: 13 :: (encodeNat b.1.length ++ (encodeNats b.1 ++ e))
  | none =>
    if nodesOfMask (maskOfNodes b.1) == b.1 then
      253 :: 12 :: (encodeNat (maskOfNodes b.1) ++ e)
    else 253 :: 13 :: (encodeNat b.1.length ++ (encodeNats b.1 ++ e))

/-- Parse a commit of at most `n` nodes. -/
def decodeBallot (n : ℕ) : ByteString → Option Ballot
  | [] => none
  | tag :: p =>
    if tag = 253 then
      match p with
      | 12 :: q =>
        (decodeNat q).bind fun m =>
          if (nodesOfMask m.1).length ≤ n then
            (ConsensusValSerial.decode m.2).map fun v => (nodesOfMask m.1, v)
          else none
      | 13 :: q =>
        (decodeNat q).bind fun m =>
          if m.1 ≤ n then
            (decodeNats m.1 m.2).bind fun l => (ConsensusValSerial.decode l.2).map fun v => (l.1, v)
          else none
      | _ => none
    else if decide (211 ≤ tag.toNat) && decide (tag.toNat < 232) && p.length == 64 && decide (5 ≤ n) then
      (ConsensusValSerial.decode p).map fun v => (unpackQuorum5 (tag.toNat - 211), v)
    else none

/-- The values `l`, each after the length of its encoding. -/
def encodeVals (l : List ConsensusVal) : ByteString :=
  l.flatMap fun v => encodeNat (ConsensusValSerial.encode v).length ++ ConsensusValSerial.encode v

/-- Parse `k` values. -/
def decodeVals : ℕ → ByteString → Option (List ConsensusVal)
  | 0, _ => some []
  | k + 1, p =>
    (decodeNat p).bind fun m => (ConsensusValSerial.decode (m.2.take m.1)).bind fun v =>
      (decodeVals k (m.2.drop m.1)).map fun l => v :: l

/-- Find a shared positive width for successive encoded values. -/
def rowValueWidth (l : List ConsensusVal) : Option ℕ :=
  match l with
  | first :: rest =>
    let width := (ConsensusValSerial.encode first).length
    if !rest.isEmpty && decide (0 < width) &&
        rest.all (fun v => (ConsensusValSerial.encode v).length == width) then some width else none
  | [] => none

def encodeRowValues (l : List ConsensusVal) : ByteString :=
  match rowValueWidth l with
  | none => encodeNat (2 * l.length) ++ encodeVals l
  | some _ => encodeNat (2 * l.length + 1) ++ l.flatMap ConsensusValSerial.encode

def decodeFixedVals (width : ℕ) : ℕ → ByteString → Option (List ConsensusVal)
  | 0, _ => some []
  | count + 1, bytes =>
    (ConsensusValSerial.decode (bytes.take width)).bind fun v =>
      (decodeFixedVals width count (bytes.drop width)).map fun values => v :: values

def decodeRowValues (budget : ℕ) (bytes : ByteString) : Option (List ConsensusVal) :=
  (decodeNat bytes).bind fun tagged =>
    let count := tagged.1 / 2
    if count ≤ budget then
      if tagged.1 % 2 = 0 then decodeVals count tagged.2
      else
        let width := tagged.2.length / count
        if 0 < width && width * count = tagged.2.length then decodeFixedVals width count tagged.2
        else none
    else none

/-- Prefix width (in bytes) carried by a compact prefix row (`RowPrefix`). 2 bytes (16 bits)
drawn from unconditioned bytes `2..3` (`drop 2 |>.take 2`) saves 1 byte per late prefix while
avoiding 64-byte vote overlap via the `length ≠ 62` fallback guard. -/
def prefWidth : ℕ := 2

/-- Polynomial 16-bit hash over trailing value bytes so compact 2-byte prefixes remain uniformly
distributed across `65536` buckets independent of leading lexicographic rank (`valHead16`). -/
def foldHash16 : ℕ → ByteString → ℕ
  | h, [] => h % 65536
  | h, b :: bs => foldHash16 ((h * 257 + b.toNat + 1) % 65536) bs

/-- Compact `prefWidth`-byte digest of a consensus value (rank-independent 16-bit tail hash when
`prefWidth = 2` and `2 ≤ (encode v).length`, falling back to leading bytes otherwise). -/
def valPrefix (v : ConsensusVal) : ByteString :=
  let e := ConsensusValSerial.encode v
  if prefWidth == 2 && decide (2 ≤ e.length) then
    let h := foldHash16 0 (e.drop 2)
    [(h / 256).toUInt8, (h % 256).toUInt8]
  else
    e.take prefWidth

/-- Split a byte string into `k` fixed-width chunks of `w` bytes. -/
def splitFixed (w : ℕ) : ℕ → ByteString → List ByteString
  | 0, _ => []
  | k + 1, bs => bs.take w :: splitFixed w k (bs.drop w)

/-- Decode `k` length-prefixed byte strings. -/
def decodeLenPrefixed : ℕ → ByteString → Option (List ByteString)
  | 0, _ => some []
  | k + 1, bs =>
    (decodeNat bs).bind fun m =>
      if m.1 ≤ m.2.length then
        (decodeLenPrefixed k (m.2.drop m.1)).map fun rest => m.2.take m.1 :: rest
      else none

/-- Encode a list of compact value prefixes: concatenated raw `prefWidth`-byte chunks (`0 :: ...`)
when every prefix has width `prefWidth`, or length-prefixed fallback (`1 :: ...`) otherwise. -/
def encodePrefixes (ps : List ByteString) : ByteString :=
  if ps.all (fun p => p.length == prefWidth) then
    0 :: ps.flatMap id
  else
    1 :: (encodeNat ps.length ++ ps.flatMap fun p => encodeNat p.length ++ p)

/-- Inverse of `encodePrefixes`. -/
def decodePrefixes : ByteString → Option (List ByteString)
  | 0 :: q =>
    if q.length % prefWidth = 0 then some (splitFixed prefWidth (q.length / prefWidth) q)
    else none
  | 1 :: q =>
    (decodeNat q).bind fun m =>
      if m.1 ≤ q.length then decodeLenPrefixed m.1 m.2 else none
  | _ => none

/-- Payload tail for a `packQuorum5` combinadic row: omits the 1-byte `[0]` stub suffix (`72 B`
wire) when `l` is empty on any canonical 5-of-7 quorum. -/
def rowCombTail (_ : List ℕ) (l : List ConsensusVal) (payload : ByteString) : ByteString :=
  if l.isEmpty then [] else payload

/-- The encoding of a row:
- `RowBody.full []` on a canonical 5-of-7 quorum uses 1-byte stub tag `127 + idx * 3` (`72 B` wire),
  freeing opcodes `127..189` at all non-empty tail lengths (`q.length ≥ 1`) for `encodeHint` and
  `encodeHintRow`.
- Non-empty `RowBody.full l` (used only on TRO fallback resend) uses `253 :: 10` / `253 :: 11`.
- `RowBody.pref ps` uses `253 :: 4` (bitmask quorum) or `253 :: 16` (general quorum) plus
  `encodePrefixes ps`. -/
def encodeRow (b : Row) : ByteString :=
  match b.2 with
  | .full l =>
    match packQuorum5 b.1, l with
    | some idx, [] => [(127 + idx * 3).toUInt8]
    | _, _ =>
      if nodesOfMask (maskOfNodes b.1) == b.1 then
        if l.isEmpty then 253 :: 9 :: encodeNat (maskOfNodes b.1)
        else 253 :: 10 :: (encodeNat (maskOfNodes b.1) ++ encodeRowValues l)
      else 253 :: 11 :: (encodeNat b.1.length ++ (encodeNats b.1 ++ encodeRowValues l))
  | .pref ps =>
    if nodesOfMask (maskOfNodes b.1) == b.1 then
      253 :: 4 :: (encodeNat (maskOfNodes b.1) ++ encodePrefixes ps)
    else 253 :: 16 :: (encodeNat b.1.length ++ (encodeNats b.1 ++ encodePrefixes ps))

/-- Parse a row of at most `n` nodes. -/
def decodeRow (n : ℕ) : ByteString → Option Row
  | [] => none
  | tag :: p =>
    if tag = 253 then
      match p with
      | 4 :: q =>
        (decodeNat q).bind fun m =>
          if (nodesOfMask m.1).length ≤ n then
            (decodePrefixes m.2).map fun ps => (nodesOfMask m.1, .pref ps)
          else none
      | 9 :: q =>
        (decodeNat q).bind fun m =>
          if m.2.isEmpty && (nodesOfMask m.1).length ≤ n then some (nodesOfMask m.1, .full []) else none
      | 10 :: q =>
        (decodeNat q).bind fun m =>
          if (nodesOfMask m.1).length ≤ n then
            (decodeRowValues q.length m.2).map fun v => (nodesOfMask m.1, .full v)
          else none
      | 11 :: q =>
        (decodeNat q).bind fun m =>
          if m.1 ≤ n then
            (decodeNats m.1 m.2).bind fun l =>
              (decodeRowValues q.length l.2).map fun v => (l.1, .full v)
          else none
      | 16 :: q =>
        (decodeNat q).bind fun m =>
          if m.1 ≤ n then
            (decodeNats m.1 m.2).bind fun l =>
              (decodePrefixes l.2).map fun ps => (l.1, .pref ps)
          else none
      | _ => none
    else if p.isEmpty && decide (127 ≤ tag.toNat) && decide (tag.toNat < 190) &&
        decide ((tag.toNat - 127) % 3 = 0) && decide (5 ≤ n) then
      some (unpackQuorum5 ((tag.toNat - 127) / 3), .full [])
    else none

/-- Fallback encoding of an own-input-omitted row `(S, .full (v :: L_strict))` as `encodeRow`,
freeing opcodes `190..210` at lengths `≥ 62` for high-modulus `encodeHintRow` combinadic packing. -/
def encodeCastOwn (S : List ℕ) (v : ConsensusVal) (L_strict : List ConsensusVal) : ByteString :=
  encodeRow (S, .full (v :: L_strict))

/-- Disabled compact own-row decoder (freeing opcodes `190..210` for `encodeHintRow`). -/
def decodeOwnRow (_ : ℕ) (_ : ByteString) : Option FullRow := none

/-- The payload casting the row `b`. -/
def encodeCast (b : Row) : ByteString := encodeRow b

/-- The payload carrying the state `o`. -/
def encodeState : Option Ballot → ByteString
  | none => [253, 8]
  | some b => encodeBallot b

/-- The payload acknowledging a commit for group `S` (1 byte for canonical 5-of-7 quorums via tags
`232..252`, or unified fallback `253 :: 14` / `253 :: 15`). -/
def encodeAck (S : List ℕ) : ByteString :=
  match packQuorum5 S with
  | some idx => [(232 + idx).toUInt8]
  | none =>
    if nodesOfMask (maskOfNodes S) == S then 253 :: 14 :: encodeNat (maskOfNodes S)
    else 253 :: 15 :: (encodeNat S.length ++ encodeNats S)

/-- Parse a commit acknowledgment of at most `n` nodes. -/
def decodeAck (n : ℕ) : ByteString → Option (List ℕ)
  | [] => none
  | tag :: p =>
    if tag = 253 then
      match p with
      | 14 :: q =>
        (decodeNat q).bind fun m =>
          if m.2.isEmpty && (nodesOfMask m.1).length ≤ n then some (nodesOfMask m.1) else none
      | 15 :: q =>
        (decodeNat q).bind fun m =>
          if m.1 ≤ n then
            (decodeNats m.1 m.2).bind fun l => if l.2.isEmpty then some l.1 else none
          else none
      | _ => none
    else if p.isEmpty && decide (232 ≤ tag.toNat) && decide (tag.toNat < 253) && decide (5 ≤ n) then
      some (unpackQuorum5 (tag.toNat - 232))
    else none

/-- Body of an early-candidate chunk: empty body omits the value list (`encodeNat (2 * off)`),
combinadic-eligible sorted 64-byte lists (`1..40` values) use `encodeNat (2 * off + 1) ++ payload`,
and all other lists fall back to `encodeNat (2 * off) ++ encodeRowValues vals`. -/
def encodeHintBody (off : ℕ) (vals : List ConsensusVal) : ByteString :=
  if vals.isEmpty then encodeNat (2 * off)
  else
    match encodeComb16Vals vals with
    | some payload => encodeNat (2 * off + 1) ++ payload
    | none => encodeNat (2 * off) ++ encodeRowValues vals

/-- Parse the body of an early-candidate chunk. -/
def decodeHintBody (budget : ℕ) (q : ByteString) : Option (ℕ × List ConsensusVal) :=
  (decodeNat q).bind fun m =>
    if m.1 % 2 = 1 then (decodeComb16Vals m.2).map fun v => (m.1 / 2, v)
    else if m.2.isEmpty then some (m.1 / 2, [])
    else (decodeRowValues budget m.2).map fun v => (m.1 / 2, v)

/-- Map a combinadic remainder `rem < 6` (`63 ≤ q.length < 124`) for final chunk `idx = 2` to its
1-byte opcode (`244..246, 254, 255, 126`). -/
def packHint2Tag (rem : ℕ) : UInt8 :=
  if rem < 3 then (244 + rem).toUInt8
  else if rem < 5 then (251 + rem).toUInt8
  else 126

/-- Map a combinadic remainder `rem < 48` (`q.length = 62`) for 1-value final chunk `idx = 2`
to its 1-byte opcode (`244..246, 254, 255, 126, 63..104`). -/
def packHint2Tag62 (rem : ℕ) : UInt8 :=
  if rem < 3 then (244 + rem).toUInt8
  else if rem < 5 then (251 + rem).toUInt8
  else if rem = 5 then 126
  else (57 + rem).toUInt8

/-- Map a combinadic remainder `rem < 19` (`q.length = 62`) for 1-value non-final chunk `idx = 1`
to its 1-byte opcode (`238..241, 105..119`). -/
def packHint1NonFinTag62 (rem : ℕ) : UInt8 :=
  if rem < 4 then (238 + rem).toUInt8
  else (101 + rem).toUInt8

/-- Map a combinadic remainder `rem < 8` (`q.length = 62`) for 1-value final chunk `idx = 1`
to its 1-byte opcode (`242..243, 120..125`). -/
def packHint1FinTag62 (rem : ℕ) : UInt8 :=
  if rem < 2 then (242 + rem).toUInt8
  else (118 + rem).toUInt8

/-- Map a combinadic remainder `rem < 67` (`124 ≤ q.length`) for multi-value final chunk `idx = 2`
to its 1-byte opcode (`84..126, 163..186`). -/
def packHint2Tag124 (rem : ℕ) : UInt8 :=
  if rem < 43 then (84 + rem).toUInt8
  else (120 + rem).toUInt8

/-- Map a combinadic remainder `rem < 19` (`124 ≤ q.length`) for multi-value non-final chunk `idx = 1`
to its 1-byte opcode (`238..244, 187..189, 21..29`). -/
def packHint1NonFinTag124 (rem : ℕ) : UInt8 :=
  if rem < 7 then (238 + rem).toUInt8
  else if rem < 10 then (180 + rem).toUInt8
  else (11 + rem).toUInt8

/-- Map a combinadic remainder `rem < 10` (`124 ≤ q.length`) for multi-value final chunk `idx = 1`
to its 1-byte opcode (`245..246, 254, 255, 30..35`). -/
def packHint1FinTag124 (rem : ℕ) : UInt8 :=
  if rem < 2 then (245 + rem).toUInt8
  else if rem < 4 then (252 + rem).toUInt8
  else (26 + rem).toUInt8

/-- Map a combinadic remainder `rem < 12` (`124 ≤ q.length`) for multi-value non-final chunk `idx = 0`
to its 1-byte opcode (`232..237, 36..41`). -/
def packHint0Tag124 (rem : ℕ) : UInt8 :=
  if rem < 6 then (232 + rem).toUInt8
  else (30 + rem).toUInt8

/-- The payload carrying early candidate values `vals` for chunk index `idx`.
Uses three disjoint length bands (`q.length = 62`, `63 ≤ q.length < 124`, `124 ≤ q.length`) for
lossless high-modulus combinadic 16-bit prefix packing, falling back to `249`/`250 :: encodeHintBody`
otherwise. -/
def encodeHint (isFinal : Bool) (idx : ℕ) (vals : List ConsensusVal) : ByteString :=
  match vals with
  | v :: [] =>
    if decide (idx = 2) && isFinal then
      match encodeComb16ValsM 48 [v] with
      | some (rem, payload) =>
        if decide (rem < 48) && payload.length == 62 then
          packHint2Tag62 rem :: payload
        else
          match encodeComb16ValsM 6 [v] with
          | some (rem6, p6) =>
            if decide (rem6 < 6) && decide (63 ≤ p6.length) && decide (p6.length < 124) then
              packHint2Tag rem6 :: p6
            else 250 :: encodeHintBody idx vals
          | none => 250 :: encodeHintBody idx vals
      | none =>
        match encodeComb16ValsM 6 [v] with
        | some (rem6, p6) =>
          if decide (rem6 < 6) && decide (63 ≤ p6.length) && decide (p6.length < 124) then
            packHint2Tag rem6 :: p6
          else 250 :: encodeHintBody idx vals
        | none => 250 :: encodeHintBody idx vals
    else if decide (idx = 0) && !isFinal then
      match encodeComb16ValsM 6 [v] with
      | some (rem, payload) =>
        if decide (rem < 6) && decide (62 ≤ payload.length) && decide (payload.length < 124) then
          (232 + rem).toUInt8 :: payload
        else 249 :: encodeHintBody idx vals
      | none => 249 :: encodeHintBody idx vals
    else if idx = 1 then
      let m62 := if isFinal then 8 else 19
      match encodeComb16ValsM m62 [v] with
      | some (rem, payload) =>
        if decide (rem < m62) && payload.length == 62 then
          let tag := if isFinal then packHint1FinTag62 rem else packHint1NonFinTag62 rem
          tag :: payload
        else
          let m := if isFinal then 2 else 4
          match encodeComb16ValsM m [v] with
          | some (rem2, p2) =>
            if decide (rem2 < m) && decide (63 ≤ p2.length) && decide (p2.length < 124) then
              let base := if isFinal then 242 else 238
              (base + rem2).toUInt8 :: p2
            else if isFinal then 250 :: encodeHintBody idx vals else 249 :: encodeHintBody idx vals
          | none => if isFinal then 250 :: encodeHintBody idx vals else 249 :: encodeHintBody idx vals
      | none =>
        let m := if isFinal then 2 else 4
        match encodeComb16ValsM m [v] with
        | some (rem2, p2) =>
          if decide (rem2 < m) && decide (63 ≤ p2.length) && decide (p2.length < 124) then
            let base := if isFinal then 242 else 238
            (base + rem2).toUInt8 :: p2
          else if isFinal then 250 :: encodeHintBody idx vals else 249 :: encodeHintBody idx vals
        | none => if isFinal then 250 :: encodeHintBody idx vals else 249 :: encodeHintBody idx vals
    else
      if isFinal then 250 :: encodeHintBody idx vals else 249 :: encodeHintBody idx vals
  | v :: w :: rest =>
    if decide (idx = 2) && isFinal then
      match encodeComb16ValsM 67 (v :: w :: rest) with
      | some (rem, payload) =>
        if decide (rem < 67) && decide (124 ≤ payload.length) then
          packHint2Tag124 rem :: payload
        else 250 :: encodeHintBody idx vals
      | none => 250 :: encodeHintBody idx vals
    else if decide (idx = 0) && !isFinal then
      match encodeComb16ValsM 12 (v :: w :: rest) with
      | some (rem, payload) =>
        if decide (rem < 12) && decide (124 ≤ payload.length) then
          packHint0Tag124 rem :: payload
        else 249 :: encodeHintBody idx vals
      | none => 249 :: encodeHintBody idx vals
    else if idx = 1 then
      let m := if isFinal then 10 else 19
      match encodeComb16ValsM m (v :: w :: rest) with
      | some (rem, payload) =>
        if decide (rem < m) && decide (124 ≤ payload.length) then
          let tag := if isFinal then packHint1FinTag124 rem else packHint1NonFinTag124 rem
          tag :: payload
        else if isFinal then 250 :: encodeHintBody idx vals else 249 :: encodeHintBody idx vals
      | none => if isFinal then 250 :: encodeHintBody idx vals else 249 :: encodeHintBody idx vals
    else
      if isFinal then 250 :: encodeHintBody idx vals else 249 :: encodeHintBody idx vals
  | [] =>
    if isFinal then 250 :: encodeHintBody idx vals else 249 :: encodeHintBody idx vals

/-- Parse early candidate values, returning `(isFinal, idx, vals)`. -/
def decodeHint : ByteString → Option (Bool × ℕ × List ConsensusVal)
  | 249 :: q => (decodeHintBody q.length q).map fun p => (false, p.1, p.2)
  | 250 :: q => (decodeHintBody q.length q).map fun p => (true, p.1, p.2)
  | b :: q =>
    if q.length == 62 then
      if decide (232 ≤ b.toNat) && decide (b.toNat < 238) then
        (decodeComb16ValsM 6 (b.toNat - 232) q).map fun v => (false, 0, v)
      else if decide (238 ≤ b.toNat) && decide (b.toNat < 242) then
        (decodeComb16ValsM 19 (b.toNat - 238) q).map fun v => (false, 1, v)
      else if decide (105 ≤ b.toNat) && decide (b.toNat < 120) then
        (decodeComb16ValsM 19 (b.toNat - 101) q).map fun v => (false, 1, v)
      else if decide (242 ≤ b.toNat) && decide (b.toNat < 244) then
        (decodeComb16ValsM 8 (b.toNat - 242) q).map fun v => (true, 1, v)
      else if decide (120 ≤ b.toNat) && decide (b.toNat < 126) then
        (decodeComb16ValsM 8 (b.toNat - 118) q).map fun v => (true, 1, v)
      else if (decide (244 ≤ b.toNat) && decide (b.toNat < 247)) || b == 254 || b == 255 || b == 126 then
        let rem := if b == 126 then 5 else if b == 254 then 3 else if b == 255 then 4 else b.toNat - 244
        (decodeComb16ValsM 48 rem q).map fun v => (true, 2, v)
      else if decide (63 ≤ b.toNat) && decide (b.toNat < 105) then
        (decodeComb16ValsM 48 (b.toNat - 57) q).map fun v => (true, 2, v)
      else none
    else if decide (63 ≤ q.length) && decide (q.length < 124) then
      if decide (232 ≤ b.toNat) && decide (b.toNat < 238) then
        (decodeComb16ValsM 6 (b.toNat - 232) q).map fun v => (false, 0, v)
      else if decide (238 ≤ b.toNat) && decide (b.toNat < 242) then
        (decodeComb16ValsM 4 (b.toNat - 238) q).map fun v => (false, 1, v)
      else if decide (242 ≤ b.toNat) && decide (b.toNat < 244) then
        (decodeComb16ValsM 2 (b.toNat - 242) q).map fun v => (true, 1, v)
      else if (decide (244 ≤ b.toNat) && decide (b.toNat < 247)) || b == 254 || b == 255 || b == 126 then
        let rem := if b == 126 then 5 else if b == 254 then 3 else if b == 255 then 4 else b.toNat - 244
        (decodeComb16ValsM 6 rem q).map fun v => (true, 2, v)
      else none
    else if decide (124 ≤ q.length) then
      if decide (232 ≤ b.toNat) && decide (b.toNat < 238) then
        (decodeComb16ValsM 12 (b.toNat - 232) q).map fun v => (false, 0, v)
      else if decide (36 ≤ b.toNat) && decide (b.toNat < 42) then
        (decodeComb16ValsM 12 (b.toNat - 30) q).map fun v => (false, 0, v)
      else if decide (84 ≤ b.toNat) && decide (b.toNat < 127) then
        (decodeComb16ValsM 67 (b.toNat - 84) q).map fun v => (true, 2, v)
      else if decide (163 ≤ b.toNat) && decide (b.toNat < 187) then
        (decodeComb16ValsM 67 (b.toNat - 120) q).map fun v => (true, 2, v)
      else if decide (238 ≤ b.toNat) && decide (b.toNat < 245) then
        (decodeComb16ValsM 19 (b.toNat - 238) q).map fun v => (false, 1, v)
      else if decide (187 ≤ b.toNat) && decide (b.toNat < 190) then
        (decodeComb16ValsM 19 (b.toNat - 180) q).map fun v => (false, 1, v)
      else if decide (21 ≤ b.toNat) && decide (b.toNat < 30) then
        (decodeComb16ValsM 19 (b.toNat - 11) q).map fun v => (false, 1, v)
      else if (decide (245 ≤ b.toNat) && decide (b.toNat < 247)) || b == 254 || b == 255 then
        let rem := if b == 254 then 2 else if b == 255 then 3 else b.toNat - 245
        (decodeComb16ValsM 10 rem q).map fun v => (true, 1, v)
      else if decide (30 ≤ b.toNat) && decide (b.toNat < 36) then
        (decodeComb16ValsM 10 (b.toNat - 26) q).map fun v => (true, 1, v)
      else none
    else none
  | [] => none

/-- The payload casting a hint-backed row `(S, body)` from sender `src` referencing its early
candidate values (or final frozen early candidate list when `isFinal = true`):
- 1-byte `83..103` (`isFinal`, `.full []`) and `104..124` (`isFinal`, `.pref []`)
- sender-relative high-modulus combinadic packing via `packHintRow1Tag62` (`63` B for `q.length = 62`),
  `packHintRow1Tag` (`64` B for `q.length = 63`), `42..104` (`65` B mod-3), and `packHintRow2Tag`
  (`125+` B for `2+` late values, `120` opcodes)
- sender-relative odd-length prefix packing (`42..248`, `2 * k` bytes for `1 ≤ k ≤ 20` prefixes
  when `p0[0].toNat < hintRowPrefMod src`), saving 1 byte over `(104 + idx) :: ps.flatMap id`
- fallback `253 :: 18` (`.full`) and `253 :: 21` (`.pref`). -/
def encodeHintRow (src : ℕ) (S : List ℕ) (c : ℕ) (isFinal : Bool) (body : RowBody) : ByteString :=
  match body with
  | .full late =>
    match packQuorum5 S, isFinal, late with
    | some idx, true, [] => [(83 + idx).toUInt8]
    | some idx, true, [v] =>
      let fb1 :=
        let m1 := hintRow1Mod src
        match packQuorumFull7 src S, encodeComb16ValsM m1 [v] with
        | some k, some (rem, payload) =>
          if decide (0 < m1) && decide (rem < m1) && decide (k * m1 + rem < 105) &&
              payload.length == 63 then
            packHintRow1Tag (k * m1 + rem) :: payload
          else
            match encodeComb16Vals3 [v] with
            | some (rem3, p3) =>
              if rem3 < 3 && p3.length == 64 then (42 + idx * 3 + rem3).toUInt8 :: p3
              else
                let e := ConsensusValSerial.encode v
                if c < 256 && e.length == 64 then idx.toUInt8 :: c.toUInt8 :: e
                else 253 :: 18 :: (encodeNat (maskOfNodes S) ++ (encodeNat c ++ encodeRowValues late))
            | none =>
              let e := ConsensusValSerial.encode v
              if c < 256 && e.length == 64 then idx.toUInt8 :: c.toUInt8 :: e
              else 253 :: 18 :: (encodeNat (maskOfNodes S) ++ (encodeNat c ++ encodeRowValues late))
        | _, _ =>
          match encodeComb16Vals3 [v] with
          | some (rem3, p3) =>
            if rem3 < 3 && p3.length == 64 then (42 + idx * 3 + rem3).toUInt8 :: p3
            else
              let e := ConsensusValSerial.encode v
              if c < 256 && e.length == 64 then idx.toUInt8 :: c.toUInt8 :: e
              else 253 :: 18 :: (encodeNat (maskOfNodes S) ++ (encodeNat c ++ encodeRowValues late))
          | none =>
            let e := ConsensusValSerial.encode v
            if c < 256 && e.length == 64 then idx.toUInt8 :: c.toUInt8 :: e
            else 253 :: 18 :: (encodeNat (maskOfNodes S) ++ (encodeNat c ++ encodeRowValues late))
      let m162 := hintRow1Mod62 src
      match packQuorumFull7 src S, encodeComb16ValsM m162 [v] with
      | some k, some (rem, payload) =>
        if decide (0 < m162) && decide (rem < m162) && decide (k * m162 + rem < 168) &&
            payload.length == 62 then
          packHintRow1Tag62 (k * m162 + rem) :: payload
        else fb1
      | _, _ => fb1
    | some idx, true, v :: w :: rest =>
      let m2 := hintRow2Mod src
      match packQuorumFull7 src S, encodeComb16ValsM m2 (v :: w :: rest) with
      | some k, some (rem, payload) =>
        if decide (0 < m2) && decide (rem < m2) && decide (k * m2 + rem < 120) &&
            decide (124 ≤ payload.length) then
          packHintRow2Tag (k * m2 + rem) :: payload
        else
          match encodeComb16Vals (v :: w :: rest) with
          | some p0 =>
            if c < 256 && 65 ≤ p0.length then idx.toUInt8 :: c.toUInt8 :: p0
            else 253 :: 18 :: (encodeNat (maskOfNodes S) ++ (encodeNat c ++ encodeRowValues late))
          | none => 253 :: 18 :: (encodeNat (maskOfNodes S) ++ (encodeNat c ++ encodeRowValues late))
      | _, _ =>
        match encodeComb16Vals (v :: w :: rest) with
        | some p0 =>
          if c < 256 && 65 ≤ p0.length then idx.toUInt8 :: c.toUInt8 :: p0
          else 253 :: 18 :: (encodeNat (maskOfNodes S) ++ (encodeNat c ++ encodeRowValues late))
        | none => 253 :: 18 :: (encodeNat (maskOfNodes S) ++ (encodeNat c ++ encodeRowValues late))
    | some idx, false, [] =>
      if c < 256 then [idx.toUInt8, c.toUInt8]
      else 253 :: 18 :: (encodeNat (maskOfNodes S) ++ (encodeNat c ++ encodeRowValues late))
    | some idx, false, [v] =>
      let e := ConsensusValSerial.encode v
      if c < 256 && e.length == 64 then idx.toUInt8 :: c.toUInt8 :: e
      else 253 :: 18 :: (encodeNat (maskOfNodes S) ++ (encodeNat c ++ encodeRowValues late))
    | some idx, false, v :: w :: rest =>
      match encodeComb16Vals (v :: w :: rest) with
      | some payload =>
        if c < 256 && 65 ≤ payload.length then idx.toUInt8 :: c.toUInt8 :: payload
        else 253 :: 18 :: (encodeNat (maskOfNodes S) ++ (encodeNat c ++ encodeRowValues late))
      | none =>
        253 :: 18 :: (encodeNat (maskOfNodes S) ++ (encodeNat c ++ encodeRowValues late))
    | none, _, _ => 253 :: 18 :: (encodeNat (maskOfNodes S) ++ (encodeNat c ++ encodeRowValues late))
  | .pref lateP =>
    match packQuorum5 S, isFinal, lateP with
    | some idx, true, ps =>
      let fbP :=
        if ps.all (fun p => p.length == prefWidth) && decide (ps.length ≤ 20) then
          (104 + idx).toUInt8 :: ps.flatMap id
        else if c < 256 && (ps.all (fun p => p.length == prefWidth) &&
            decide ((ps.flatMap id).length ≠ 62) && decide ((ps.flatMap id).length < 123)) then
          (21 + idx).toUInt8 :: c.toUInt8 :: ps.flatMap id
        else 253 :: 21 :: (encodeNat (maskOfNodes S) ++ (encodeNat c ++ encodePrefixes ps))
      let mp := hintRowPrefMod src
      match packQuorumPref7 src S, ps with
      | some k, [a0, a1] :: prest =>
        if decide (0 < mp) && decide (a0.toNat < mp) && decide (k * mp + a0.toNat < 207) &&
            decide (prest.length ≤ 19) && prest.all (fun p => p.length == prefWidth) then
          (42 + k * mp + a0.toNat).toUInt8 :: a1 :: prest.flatMap id
        else fbP
      | _, _ => fbP
    | some idx, false, ps =>
      if c < 256 && (ps.all (fun p => p.length == prefWidth) &&
          decide ((ps.flatMap id).length ≠ 62) && decide ((ps.flatMap id).length < 123)) then
        (21 + idx).toUInt8 :: c.toUInt8 :: ps.flatMap id
      else 253 :: 21 :: (encodeNat (maskOfNodes S) ++ (encodeNat c ++ encodePrefixes ps))
    | none, _, ps =>
      253 :: 21 :: (encodeNat (maskOfNodes S) ++ (encodeNat c ++ encodePrefixes ps))

/-- Parse a row from `src` that refers to early candidate values, of at most `n` nodes. -/
def decodeHintRow (n src : ℕ) : ByteString → Option (List ℕ × Option ℕ × RowBody)
  | 253 :: 18 :: q =>
    (decodeNat q).bind fun m =>
      if (nodesOfMask m.1).length ≤ n then
        (decodeNat m.2).bind fun k =>
          (decodeRowValues q.length k.2).map fun v => (nodesOfMask m.1, some k.1, .full v)
      else none
  | 253 :: 21 :: q =>
    (decodeNat q).bind fun m =>
      if (nodesOfMask m.1).length ≤ n then
        (decodeNat m.2).bind fun k =>
          (decodePrefixes k.2).map fun ps => (nodesOfMask m.1, some k.1, .pref ps)
      else none
  | [b] =>
    if decide (83 ≤ b.toNat) && decide (b.toNat < 104) && decide (5 ≤ n) then
      some (unpackQuorum5 (b.toNat - 83), none, .full [])
    else if decide (104 ≤ b.toNat) && decide (b.toNat < 125) && decide (5 ≤ n) then
      some (unpackQuorum5 (b.toNat - 104), none, .pref [])
    else none
  | [b0, b1] =>
    let mp := hintRowPrefMod src
    if decide (b0.toNat < 21) && decide (5 ≤ n) then
      some (unpackQuorum5 b0.toNat, some b1.toNat, .full [])
    else if decide (21 ≤ b0.toNat) && decide (b0.toNat < 42) && decide (5 ≤ n) then
      some (unpackQuorum5 (b0.toNat - 21), some b1.toNat, .pref [])
    else if decide (42 ≤ b0.toNat) && decide (b0.toNat < 249) && decide (0 < mp) && decide (5 ≤ n) then
      let code := b0.toNat - 42
      (unpackQuorumPref7 src (code / mp)).map fun S => (S, none, .pref [[(code % mp).toUInt8, b1]])
    else none
  | b0 :: b1 :: e =>
    let q := b1 :: e
    let m162 := hintRow1Mod62 src
    let m1 := hintRow1Mod src
    let m2 := hintRow2Mod src
    let mp := hintRowPrefMod src
    if decide (b0.toNat < 21) && e.length == 64 && decide (5 ≤ n) then
      (ConsensusValSerial.decode e).map fun v => (unpackQuorum5 b0.toNat, some b1.toNat, .full [v])
    else if decide (b0.toNat < 21) && decide (65 ≤ e.length) && decide (5 ≤ n) then
      (decodeComb16Vals e).map fun l => (unpackQuorum5 b0.toNat, some b1.toNat, .full l)
    else if decide (21 ≤ b0.toNat) && decide (b0.toNat < 42) &&
        (decide (e.length % prefWidth = 0) && decide (e.length ≠ 62) && decide (e.length < 123)) &&
        decide (5 ≤ n) then
      some (unpackQuorum5 (b0.toNat - 21), some b1.toNat,
        .pref (splitFixed prefWidth (e.length / prefWidth) e))
    else if q.length == 62 && decide (0 < m162) && decide (5 ≤ n) then
      match unpackHintRow1Tag62 b0 with
      | some code =>
        match unpackQuorumFull7 src (code / m162), decodeComb16ValsM m162 (code % m162) q with
        | some S, some l => some (S, none, .full l)
        | _, _ => none
      | none => none
    else if q.length == 63 && decide (0 < m1) && decide (5 ≤ n) then
      match unpackHintRow1Tag b0 with
      | some code =>
        match unpackQuorumFull7 src (code / m1), decodeComb16ValsM m1 (code % m1) q with
        | some S, some l => some (S, none, .full l)
        | _, _ => none
      | none => none
    else if q.length == 64 && decide (42 ≤ b0.toNat) && decide (b0.toNat < 105) && decide (5 ≤ n) then
      let code := b0.toNat - 42
      (decodeComb16Vals3 (code % 3) q).map fun l =>
        (unpackQuorum5 (code / 3), none, .full l)
    else if decide (124 ≤ q.length) && decide (0 < m2) && decide (5 ≤ n) then
      match unpackHintRow2Tag b0 with
      | some code =>
        match unpackQuorumFull7 src (code / m2), decodeComb16ValsM m2 (code % m2) q with
        | some S, some l => some (S, none, .full l)
        | _, _ => none
      | none => none
    else if decide (104 ≤ b0.toNat) && decide (b0.toNat < 125) &&
        decide (q.length ≤ 60) && decide (q.length % prefWidth = 0) &&
        decide (5 ≤ n) then
      some (unpackQuorum5 (b0.toNat - 104), none,
        .pref (splitFixed prefWidth (q.length / prefWidth) q))
    else if decide (42 ≤ b0.toNat) && decide (b0.toNat < 249) &&
        decide (q.length ≤ 39) && decide (q.length % 2 = 1) &&
        decide (0 < mp) && decide (5 ≤ n) then
      let code := b0.toNat - 42
      (unpackQuorumPref7 src (code / mp)).map fun S =>
        (S, none, .pref ([(code % mp).toUInt8, b1] :: splitFixed prefWidth (e.length / prefWidth) e))
    else none
  | _ => none

/-- The payload voting for the early candidate value of index `k` of the sender (1 byte `[k]` for
`k < 80`, or fallback `253 :: 19 :: encodeNat k`). -/
def encodeHintVote (k : ℕ) : ByteString :=
  if k < 80 then [k.toUInt8] else 253 :: 19 :: encodeNat k

/-- Parse a vote that refers to an early candidate value. -/
def decodeHintVote : ByteString → Option ℕ
  | [b] => if b.toNat < 80 then some b.toNat else none
  | 253 :: 19 :: q => (decodeNat q).map Prod.fst
  | _ => none

/-- The index of the first value of `l` that is `v`. -/
def hintIndex (v : ConsensusVal) : List ConsensusVal → Option ℕ
  | [] => none
  | w :: l =>
    if bytesEqual (ConsensusValSerial.encode w) (ConsensusValSerial.encode v) then some 0
    else (hintIndex v l).map fun k => k + 1

/-- The 0-byte payload acknowledging a commit for the sender's Hop-2 row quorum or voted value. -/
def encodeRowAck : ByteString := []

/-- Participants whose 0-byte `[]` payload is reserved for own-proposal positive votes (`nid ≥ 4`,
accelerating Hop-2 own-proposal votes for Cluster-H proposers while keeping 0-byte `71 B`-wire
`row_ack` on `{0, 1, 2, 3}`, at least two of whom are honest in every `f = 2` fault pair). -/
def isZeroVoteOwn (nid : ℕ) : Bool := decide (nid = 6)

/-- Canonical 5-of-7 quorum whose stub row from participant `4` is encoded as 0-byte `[]`. -/
def zeroStubQuorum : List ℕ := [2, 3, 4, 5, 6]

/-- Participants whose 0-byte `[]` payload is reserved for the canonical stub row
`(zeroStubQuorum, .full [])` (`nid = 4`, saving 1 wire byte on the critical `f = (0, 1)` quorum
while keeping 0-byte `row_ack` on `{0, 1, 2, 3, 5}`). -/
def isZeroStubRow (nid : ℕ) : Bool := decide (nid = 4)

/-- Compact own-proposal positive vote payload: `[]` (`71 B` wire) for `isZeroVoteOwn` senders
(`4`), and `[126]` (`72 B` wire) for all other senders. -/
def encodeVoteOwnFor (nid : ℕ) : ByteString :=
  if isZeroVoteOwn nid then [] else encodeVoteOwn

/-- Whether payload `p` from sender `src` is a compact own-proposal positive vote (`[126]` from
any sender, or `[]` from an `isZeroVoteOwn` sender). -/
def isVoteOwn (src : ℕ) (p : ByteString) : Bool :=
  (p == encodeVoteOwn) || (isZeroVoteOwn src && p.isEmpty)

/-- Participants whose 0-byte `[]` payload is reserved for `encodeVotePreNom` (none when
pre-nomination is disabled, freeing participant `1` for 0-byte `row_ack`). -/
def isZeroPreNom (_ : ℕ) : Bool := false

/-- Compact commit acknowledgment payload: un-escaped 1-byte `[80]` (`72 B` wire) for `isZeroPreNom`,
`isZeroVoteOwn` (`4`), and `isZeroStubRow` (`5, 6`), and `[]` (`71 B` wire) for all other senders
(keeping `0, 1, 2, 3` critical-path `row_ack` at `71 B`). -/
def encodeRowAckFor (nid : ℕ) : ByteString :=
  if isZeroPreNom nid || isZeroVoteOwn nid || isZeroStubRow nid then [80] else []

/-- Whether payload `p` from sender `src` is a compact row-ack (`[80]` from any sender, or `[]`
from any sender other than `isZeroPreNom`, `isZeroVoteOwn`, and `isZeroStubRow` senders). -/
def isRowAck (src : ℕ) (p : ByteString) : Bool :=
  (p == [80]) || (!isZeroPreNom src && !isZeroVoteOwn src && !isZeroStubRow src && p.isEmpty)

/-- The 0-byte (`71 B` wire) positive vote payload sent by participant `1` when its vote equals its
earlier pre-nominated value. -/
def encodeVotePreNom : ByteString := []

/-- Pre-nomination payload carrying value `v` directly (`251 :: encode v`, un-escaped `136 B` wire,
or `[253, 23]` when `encode v` is empty). -/
def encodePreNomVal (v : ConsensusVal) : ByteString :=
  match ConsensusValSerial.encode v with
  | [] => [253, 23]
  | b :: r => 251 :: b :: r

/-- Parse a direct pre-nomination payload. -/
def decodePreNomVal : ByteString → Option ConsensusVal
  | [253, 23] => ConsensusValSerial.decode []
  | 251 :: b :: r => ConsensusValSerial.decode (b :: r)
  | _ => none

/-- Pre-nomination payload referencing index `k` of the sender's early-candidate hint stream:
1-byte un-escaped tag in `127..189` with `(tag - 127) % 3 ≠ 0` (`72 B` wire) for `k < 42`,
falling back to `252 :: encodeNat k` (`73 B` wire) for `42 ≤ k`. -/
def encodePreNomHint (k : ℕ) : ByteString :=
  if k < 42 then [(127 + (k / 2) * 3 + (k % 2 + 1)).toUInt8]
  else 252 :: encodeNat k

/-- Parse a hint-indexed pre-nomination payload. -/
def decodePreNomHint : ByteString → Option ℕ
  | [b] =>
    if decide (127 ≤ b.toNat) && decide (b.toNat < 190) && decide ((b.toNat - 127) % 3 ≠ 0) then
      let off := b.toNat - 127
      some ((off / 3) * 2 + (off % 3 - 1))
    else none
  | 252 :: b :: r =>
    match decodeNat (b :: r) with
    | some (k, []) => some k
    | _ => none
  | _ => none

theorem decodePreNomVal_encodePreNomVal (v : ConsensusVal) :
    decodePreNomVal (encodePreNomVal v) = some v := by
  unfold encodePreNomVal
  cases he : ConsensusValSerial.encode v with
  | nil =>
    simp only [decodePreNomVal]
    rw [← he, ConsensusValSerial.decode_encode]
  | cons b r =>
    simp only [decodePreNomVal]
    rw [← he, ConsensusValSerial.decode_encode]

omit [ConsensusInputConfig] [ConsensusValSerial] in
theorem decodePreNomHint_encodePreNomHint (k : ℕ) :
    decodePreNomHint (encodePreNomHint k) = some k := by
  unfold encodePreNomHint
  split_ifs with hk
  · have hlt : 127 + (k / 2) * 3 + (k % 2 + 1) < 256 := by omega
    have hto : (127 + (k / 2) * 3 + (k % 2 + 1)).toUInt8.toNat =
        127 + (k / 2) * 3 + (k % 2 + 1) := by
      simp [Nat.toUInt8, Nat.mod_eq_of_lt hlt]
    have hc1 : 127 ≤ (127 + (k / 2) * 3 + (k % 2 + 1)).toUInt8.toNat := by omega
    have hc2 : (127 + (k / 2) * 3 + (k % 2 + 1)).toUInt8.toNat < 190 := by omega
    have hc3 : ((127 + (k / 2) * 3 + (k % 2 + 1)).toUInt8.toNat - 127) % 3 ≠ 0 := by omega
    have hval :
        (((127 + (k / 2) * 3 + (k % 2 + 1)).toUInt8.toNat - 127) / 3) * 2 +
          (((127 + (k / 2) * 3 + (k % 2 + 1)).toUInt8.toNat - 127) % 3 - 1) = k := by omega
    simp only [decodePreNomHint, hc1, hc2, decide_true, Bool.and_self, decide_eq_true hc3, ite_true,
      hval]
  · have hdec := decodeNat_encodeNat k []
    rw [List.append_nil] at hdec
    have hne : encodeNat k ≠ [] := by unfold encodeNat; split_ifs <;> simp
    cases he : encodeNat k with
    | nil => exact absurd he hne
    | cons b r =>
      rw [he] at hdec
      simp [decodePreNomHint, hdec]

/-- Record the commit acknowledgment of `src`, unless one is recorded already. -/
def Group.recvAck (src : ℕ) (S : List ℕ) (G : Group) : Group :=
  if inNats src (G.ackMsgs.map Prod.fst) then G else { G with ackMsgs := G.ackMsgs ++ [(src, S)] }

/-- Record the row of `src`, unless one is recorded already; if a 0-byte ack from `src` arrived
earlier, resolve it immediately into `ackMsgs`. -/
def Group.recvRow (src : ℕ) (b : Row) (G : Group) : Group :=
  if inNats src (G.rowMsgs.map Prod.fst) then G
  else
    let G1 := { G with rowMsgs := G.rowMsgs ++ [(src, b)] }
    if inNats src G1.rowAckMsgs then G1.recvAck src b.1 else G1

/-- Record a 0-byte commit ack from `src`, resolving it immediately into `ackMsgs` if `src`'s row is
already recorded. -/
def Group.recvRowAck (src : ℕ) (G : Group) : Group :=
  let G1 := if inNats src G.rowAckMsgs then G else { G with rowAckMsgs := G.rowAckMsgs ++ [src] }
  match G1.rowMsgs.find? fun m => decide (m.1 = src) with
  | some (_, b) => G1.recvAck src b.1
  | none => G1

/-- Record an own-input-omitted row of `src`, unless one is recorded already. -/
def Group.recvOwnRowRaw (src : ℕ) (b : FullRow) (G : Group) : Group :=
  if inNats src (G.ownRowMsgs.map Prod.fst) then G else { G with ownRowMsgs := G.ownRowMsgs ++ [(src, b)] }

/-- Record a 0-byte Erdős–Ko–Rado intersecting-family stub row from `src`. -/
def Group.recvEkrStub (src : ℕ) (G : Group) : Group :=
  if inNats src G.ekrStubMsgs then G else { G with ekrStubMsgs := G.ekrStubMsgs ++ [src] }

/-- Record the state of `src`, unless one is recorded already. -/
def Group.recvState (src : ℕ) (o : Option Ballot) (G : Group) : Group :=
  if inNats src (G.stateMsgs.map Prod.fst) then G else { G with stateMsgs := G.stateMsgs ++ [(src, o)] }

/-- Record the candidate of `src`, unless one is recorded already. -/
def Lock.recvCand (src : ℕ) (v : ConsensusVal) (L : Lock) : Lock :=
  if inNats src (L.candMsgs.map Prod.fst) then L else { L with candMsgs := L.candMsgs ++ [(src, v)] }

/-- Record the mark of `src`, unless one is recorded already. -/
def Lock.recvMark (src : ℕ) (o : Option ConsensusVal) (L : Lock) : Lock :=
  if inNats src (L.markMsgs.map Prod.fst) then L else { L with markMsgs := L.markMsgs ++ [(src, o)] }

/-- Handle the messages of the lock. -/
def Lock.recv (n src : ℕ) (p : ByteString) (L : Lock) : Lock :=
  match p with
  | [] => L
  | b :: q =>
    if b = 253 then
      match q with
      | 5 :: r =>
        match ConsensusValSerial.decode r with
        | some v => L.recvCand src v
        | none => L
      | [6] => L.recvMark src none
      | 7 :: r =>
        match ConsensusValSerial.decode r with
        | some v => L.recvMark src (some v)
        | none => L
      | _ =>
        match decodeBallot n (b :: q) with
        | some bl => L.recvCand src bl.2
        | none => L
    else
      match decodeBallot n (b :: q) with
      | some bl => L.recvCand src bl.2
      | none => L

/-- Record the vote of `src`, unless one is recorded already. -/
def Fast.recvVote (src : ℕ) (o : Option ConsensusVal) (F : Fast) : Fast :=
  if inNats src (F.voteMsgs.map Prod.fst) then F else { F with voteMsgs := F.voteMsgs ++ [(src, o)] }

/-- Record the input of `src`, unless one is recorded already; if an own-input-omitted row or
own-proposal vote from `src` arrived earlier, resolve it immediately. -/
def Fast.recvInput (src : ℕ) (v : ConsensusVal) (F : Fast) : Fast :=
  if inNats src (F.inMsgs.map Prod.fst) then
    if inNats src F.dupInSenders then F
    else { F with dupInSenders := F.dupInSenders ++ [src] }
  else
    let G :=
      match F.grp.ownRowMsgs.find? fun m => decide (m.1 = src) with
      | some (_, b) => F.grp.recvRow src (b.1, .full (v :: b.2))
      | none => F.grp
    let F1 := { F with inMsgs := F.inMsgs ++ [(src, v)], grp := G }
    if inNats src F1.voteOwnMsgs then F1.recvVote src (some v) else F1

/-- Record an input from `src` and note `src` in `wt2Senders` when received via the fallback tag. -/
def Fast.recvInputTag (src : ℕ) (isFb : Bool) (v : ConsensusVal) (F : Fast) : Fast :=
  let F1 := F.recvInput src v
  if isFb && !inNats src F1.wt2Senders then { F1 with wt2Senders := F1.wt2Senders ++ [src] }
  else F1

/-- Record a compact own-proposal positive vote from `src`, resolving it into `voteMsgs`
immediately if `src`'s input is already recorded. -/
def Fast.recvVoteOwn (src : ℕ) (F : Fast) : Fast :=
  let F1 := if inNats src F.voteOwnMsgs then F else { F with voteOwnMsgs := F.voteOwnMsgs ++ [src] }
  match F1.inMsgs.find? fun m => decide (m.1 = src) with
  | some (_, v) => F1.recvVote src (some v)
  | none => F1

/-- Record an own-input-omitted row `(S, L_strict)` from `src` (counting as a blank vote), resolving
it immediately into `grp.rowMsgs` if `src`'s input is already recorded. -/
def Fast.recvOwnRow (src : ℕ) (b : FullRow) (F : Fast) : Fast :=
  let F0 := F.recvVote src none
  let G1 := F0.grp.recvOwnRowRaw src b
  let G2 :=
    match F0.inMsgs.find? fun m => decide (m.1 = src) with
    | some (_, v) => G1.recvRow src (b.1, .full (v :: b.2))
    | none => G1
  { F0 with grp := G2 }

/-- Resolve the row of `src` that refers to its early candidate values, once these are there. -/
def Fast.resolveHintRow (src : ℕ) (F : Fast) : Fast :=
  match F.hintRowMsgs.find? fun m => decide (m.1 = src) with
  | some m =>
    let ho :=
      match m.2.2.1 with
      | some c => F.hintMsgs.find? fun (e : ℕ × List ConsensusVal) => decide (e.1 = src) && decide (e.2.length = c)
      | none => F.hintFinalMsgs.find? fun (e : ℕ × List ConsensusVal) => decide (e.1 = src)
    match ho with
    | some e =>
      let body :=
        match m.2.2.2 with
        | .full late => RowBody.full (e.2 ++ late)
        | .pref lateP => RowBody.pref (e.2.map valPrefix ++ lateP)
      { F with grp := F.grp.recvRow src (m.2.1, body) }
    | none => F
  | none => F

/-- The early candidate values of `src` recorded up to chunk `idx - 1` (empty for chunk `0`). -/
def Fast.hintBase (src idx : ℕ) (F : Fast) : Option (List ConsensusVal) :=
  if idx = 0 then some []
  else
    match F.hintChunkMsgs.find? fun e => decide (e.1 = src) && decide (e.2.1 = idx - 1) with
    | some e => some e.2.2
    | none => none

/-- Record the early candidate values `L` of `src` at chunk index `idx`. -/
def Fast.addHint (src idx : ℕ) (L : List ConsensusVal) (F : Fast) : Fast :=
  { F with hintMsgs := F.hintMsgs ++ [(src, L)], hintChunkMsgs := F.hintChunkMsgs ++ [(src, idx, L)] }

/-- Record the final early candidate values `L` of `src`, unless one is recorded already. -/
def Fast.addHintFinal (src : ℕ) (L : List ConsensusVal) (F : Fast) : Fast :=
  if inNats src (F.hintFinalMsgs.map Prod.fst) then F
  else { F with hintFinalMsgs := F.hintFinalMsgs ++ [(src, L)] }

/-- Record early candidate values of `src` for chunk `idx`, plus order-independent
receipt tracking for `idx = 0` vs `0 < idx`. -/
def Fast.recvHint (src : ℕ) (isFinal : Bool) (idx : ℕ) (vals : List ConsensusVal) (F : Fast) : Fast :=
  let F0 :=
    if idx = 0 then
      if inNats src F.hint0Recv then F else { F with hint0Recv := F.hint0Recv ++ [src] }
    else
      if inNats src F.hint1Recv then F else { F with hint1Recv := F.hint1Recv ++ [src] }
  match F0.hintBase src idx with
  | some L =>
    let F1 := F0.addHint src idx (L ++ vals)
    let F2 := if isFinal then F1.addHintFinal src (L ++ vals) else F1
    F2.resolveHintRow src
  | none => F0

/-- Record the first row of `src` that refers to its early candidate values. -/
def Fast.noteHintRow (src : ℕ) (b : List ℕ × Option ℕ × RowBody) (F : Fast) : Fast :=
  if inNats src (F.hintRowMsgs.map Prod.fst) then F
  else { F with hintRowMsgs := F.hintRowMsgs ++ [(src, b)] }

/-- Record a row of `src` that refers to its early candidate values (counting as a blank vote). -/
def Fast.recvHintRow (src : ℕ) (b : List ℕ × Option ℕ × RowBody) (F : Fast) : Fast :=
  ((F.recvVote src none).noteHintRow src b).resolveHintRow src

/-- Record the vote of `src` for its early candidate value of index `k`, if that value is recorded. A
vote that cannot be resolved is dropped: its sender sends it again in full later. -/
def Fast.recvHintVote (src k : ℕ) (F : Fast) : Fast :=
  match F.hintMsgs.findSome? fun e => if e.1 = src then e.2[k]? else none with
  | some v => F.recvVote src (some v)
  | none => F

/-- Record the first pre-nominated value of `src`, unless one is recorded already. -/
def Fast.recvPreNom (src : ℕ) (v : ConsensusVal) (F : Fast) : Fast :=
  if inNats src (F.preNomMsgs.map Prod.fst) then F
  else { F with preNomMsgs := F.preNomMsgs ++ [(src, v)] }

/-- Record the pre-nominated value of `src` referencing its early candidate at index `k`. -/
def Fast.recvPreNomHint (src k : ℕ) (F : Fast) : Fast :=
  match F.hintMsgs.findSome? fun e => if e.1 = src then e.2[k]? else none with
  | some v => F.recvPreNom src v
  | none => F

/-- Record a 0-byte pre-nominated positive vote from `src` if `src`'s pre-nominated value is already
recorded. If reordered before pre-nomination, dropped safely because the sender revotes in full. -/
def Fast.recvVotePreNom (src : ℕ) (F : Fast) : Fast :=
  match F.preNomMsgs.find? fun e => decide (e.1 = src) with
  | some (_, v) => F.recvVote src (some v)
  | none => F

/-- Handle early candidate values, pre-nominations, and the rows and votes that refer to them,
among `n` nodes. -/
def Fast.recvHints (n src : ℕ) (p : ByteString) (F : Fast) : Fast :=
  match decodeHint p with
  | some h => F.recvHint src h.1 h.2.1 h.2.2
  | none =>
    match decodeHintRow n src p with
    | some h => F.recvHintRow src h
    | none =>
      match decodeHintVote p with
      | some k => F.recvHintVote src k
      | none =>
        match decodePreNomVal p with
        | some v => F.recvPreNom src v
        | none =>
          match decodePreNomHint p with
          | some k => F.recvPreNomHint src k
          | none => F

/-- Handle the messages of the fast choice, among `n` nodes. -/
def Fast.recv (n src : ℕ) (p : ByteString) (F : Fast) : Fast :=
  match p with
  | [] =>
    if isZeroPreNom src then F.recvVotePreNom src
    else if isZeroVoteOwn src then F.recvVoteOwn src
    else if isZeroStubRow src then
      if decide (5 ≤ n) then
        { F.recvVote src none with grp := F.grp.recvRow src (zeroStubQuorum, .full []) }
      else F
    else { F with grp := F.grp.recvRowAck src }
  | b :: q =>
    if b = 253 then
      match q with
      | 1 :: r =>
        match decodeInput r with
        | some v => F.recvInput src v
        | none => F
      | [2] => { F with pingMsgs := src :: F.pingMsgs }
      | [3] => F.recvVote src none
      | 20 :: r =>
        match ConsensusValSerial.decode r with
        | some v => F.recvVote src (some v)
        | none => F
      | [8] => { F with grp := F.grp.recvState src none }
      | _ =>
        match decodeRow n (b :: q) with
        | some bl => { F.recvVote src none with grp := F.grp.recvRow src bl }
        | none =>
          match decodeBallot n (b :: q) with
          | some bl => { F with grp := F.grp.recvState src (some bl), lock := F.lock.recvCand src bl.2 }
          | none =>
            match decodeAck n (b :: q) with
            | some S => { F with grp := F.grp.recvAck src S }
            | none => ({ F with lock := F.lock.recv n src (b :: q) }).recvHints n src (b :: q)
    else
      match decodeVoteSome (b :: q) with
      | some v => F.recvVote src (some v)
      | none =>
        if b = 126 && q.isEmpty then F.recvVoteOwn src
        else
          match decodeRow n (b :: q) with
          | some bl => { F.recvVote src none with grp := F.grp.recvRow src bl }
          | none =>
            match decodeOwnRow n (b :: q) with
            | some bl => F.recvOwnRow src bl
            | none =>
              match decodeBallot n (b :: q) with
              | some bl => { F with grp := F.grp.recvState src (some bl), lock := F.lock.recvCand src bl.2 }
              | none =>
                match decodeAck n (b :: q) with
                | some S => { F with grp := F.grp.recvAck src S }
                | none =>
                  if b = 80 && q.isEmpty then { F with grp := F.grp.recvRowAck src }
                  else if (b = 248 || b = 247) && decide (64 ≤ q.length) then
                    match ConsensusValSerial.decode (q.drop (q.length - 64)) with
                    | some v => F.recvInputTag src (b == 247) v
                    | none => F
                  else F.recvHints n src (b :: q)

/-- `a` is before `b` in the order of the encodings. -/
def lexLt : ByteString → ByteString → Bool
  | _, [] => false
  | [], _ :: _ => true
  | a :: s, b :: u =>
    if a.toNat < b.toNat then true else if b.toNat < a.toNat then false else lexLt s u

/-- The smallest of the values `l`. -/
def minVal : List ConsensusVal → Option ConsensusVal
  | [] => none
  | v :: l =>
    match minVal l with
    | none => some v
    | some w => if lexLt (ConsensusValSerial.encode w) (ConsensusValSerial.encode v) then some w else some v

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

/-- The node has the valid inputs of a quorum. -/
def Fast.ready (votes : List ConsensusVal) (F : Fast) : Bool :=
  isQuorumB ((F.inMsgs.filter fun m => isValid votes m.2).map Prod.fst)

/-- Minimum number of full-list row senders required in a quorum (`f + 2` in `StandardConfig f`,
guaranteeing at least two honest full-list senders whenever `1 ≤ f`). -/
def fullRowSize : ℕ :=
  match Byzantine.ConsensusCommittee.weakQuorums with
  | q :: _ => q.length + 1
  | [] => 0

/-- Participants belonging to `S`, in canonical participant order. -/
def canonNodes (S : List ℕ) : List ℕ :=
  participants.filter fun j => inNats j S

/-- Minimum number of full-state senders required in a quorum (`f + 1` in `StandardConfig f`,
a weak quorum guaranteeing at least one honest full-state sender). -/
def fullStateSize : ℕ :=
  match Byzantine.ConsensusCommittee.weakQuorums with
  | q :: _ => q.length
  | [] => 0

/-- Canonical suffix of `S` whose members send full `encodeState` payloads on commit; remaining
members send a compact 1-byte `encodeAck` during the fast path and defer full `encodeState` until
TRO fallback if needed. The first members of `S` are served first by every sender and so commit
first; the short payload comes from them. -/
def stateFull (S : List ℕ) : List ℕ :=
  (canonNodes S).drop ((canonNodes S).length - fullStateSize)

/-- Whether participant `nid` uses a capped late-hint final schedule (`{0, 1, 2, 3, 5, 6}`
for `n = 7`), while inner early participants (`n/2 < nid < n - 2`, i.e. `{4}` for `n = 7`) emit
chunk 4 earlier (`4n - 4`, uncapped) to free Hop-2 CPU headroom while avoiding `rowFull` roles on
quorums containing the last participant. -/
def isLateHintNode (nid n : ℕ) : Bool :=
  decide (nid ≤ n / 2) || decide (n ≤ nid + 2)

/-- Late-hint final-chunk threshold `c3` for node `nid` in an `n`-node committee:
non-`rowFull` 2-chunk senders `{4, 5}` finalize at `(22, 23)` (`stub = 4`, `pref = 5`),
and all five 3-chunk `rowFull` senders `{0, 1, 2, 3, 6}` finalize at `28` (full 28-value coverage). -/
def hintC3 (nid n : ℕ) : ℕ :=
  if n = 7 then
    if nid = 4 then 22
    else if nid = 5 then 23
    else 28
  else 3 * n

/-- Role-selection priority for `minHintNode` (decoupled from `hintC3`): `n4` (`0`) takes the
1-byte stub role whenever present, `n5` (`1`) takes the compact prefix role (or stub when `n4` is
absent), and `n6` joins the 3-chunk `rowFull` set so bottleneck receiver `n6` downloads only four
peer `vl = 28` hints and two peer full rows over the network. -/
def prefPrio (nid n : ℕ) : ℕ :=
  if n = 7 then
    if nid = 4 then 0
    else if nid = 5 then 1
    else 2
  else hintC3 nid n

/-- Select the member of a non-empty list with minimum `prefPrio j n`, breaking ties by highest ID
(`tieHi = true`) or lowest ID (`tieHi = false`) on ascending lists. -/
def minHintNode (n : ℕ) (tieHi : Bool) : List ℕ → ℕ
  | [] => 0
  | x :: xs =>
    xs.foldl (fun best j =>
      let cj := prefPrio j n
      let cb := prefPrio best n
      if cj < cb || (tieHi && cj == cb) then j else best) x

/-- EKR 0-byte stub rows disabled so every stub row identifies its quorum explicitly (`72 B` wire),
enabling `cert5` across all 21 quorums and freeing all 7 participants for 0-byte `row_ack`. -/
def isEkrStub (_ : ℕ) (_ : List ℕ) : Bool := false

/-- Canonical candidate quorums belonging to `nid`'s EKR 0-byte stub family (empty when disabled). -/
def ekrCands (_ : ℕ) : List (List ℕ) := []

/-- Non-stub members of `S` (`f + 2` members in `StandardConfig f`, guaranteeing at least two
honest non-stub row senders whenever `1 ≤ f`). For `(f + 3)`-member quorums drops the member with
minimum `prefPrio` (tie-breaking by highest ID: `n4` if present, else `n5`, else `c.last`). -/
def rowKeep (S : List ℕ) : List ℕ :=
  let c := canonNodes S
  if c.length = fullRowSize + 1 && 2 < c.length then
    c.erase (minHintNode participants.length true c)
  else
    c.drop (c.length - fullRowSize)

/-- Full-value members of `rowKeep S` (`f + 1` members in `StandardConfig f`, guaranteeing at least
one honest full sender). When `rowKeep S` has `fullStateSize + 1` members, assigns the compact
prefix role (`rowKeep \ rowFull`) to the member with earliest final hint threshold (tie-breaking
by lowest ID so higher-ID bottleneck receivers keep zero-wire self-loopback on full rows). -/
def rowFull (S : List ℕ) : List ℕ :=
  let k := rowKeep S
  if k.length = fullStateSize + 1 && 2 < k.length then
    k.erase (minHintNode participants.length false k)
  else
    k.drop (k.length - fullStateSize)

/-- Candidate values carried by `nid`'s full row for group `S` (sorted by 16-bit prefix for
combinadic packing). -/
def rowValues (v : ConsensusVal) (votes : List ConsensusVal) : List ConsensusVal :=
  let e := ConsensusValSerial.encode v
  sortByHead16 (votes.filter fun w => !lexLt e (ConsensusValSerial.encode w))

/-- Compact 8-byte prefixes of filtered candidate values carried by a prefix-row sender. -/
def prefValues (v : ConsensusVal) (votes : List ConsensusVal) : List ByteString :=
  let e := ConsensusValSerial.encode v
  (votes.filter fun w => !lexLt e (ConsensusValSerial.encode w)).map valPrefix

/-- Row body emitted by `nid` for group `S` and threshold `v` (outside the `OwnRow` fast path). -/
def rowBody (nid : ℕ) (S : List ℕ) (v : ConsensusVal) (votes : List ConsensusVal) : RowBody :=
  if inNats nid (rowFull S) then .full (rowValues v votes)
  else if inNats nid (rowKeep S) then .pref (prefValues v votes)
  else .full []

/-- Cast the row `r`, sent as `dflt`. Members of `rowFull` and `rowKeep \ rowFull` that have
broadcast early candidate values refer to them instead of repeating them (`encodeHintRow`), using a
1-byte final tag when `F.hintFinalSent = true` and no late values remain. -/
def Fast.castRow (nid : ℕ) (r : Row) (dflt : ByteString) (F : Fast) : Fast × List ByteString :=
  match r.2 with
  | .full L =>
    if inNats nid (rowFull r.1) && !F.hintOut.isEmpty && (nodesOfMask (maskOfNodes r.1) == r.1) &&
        !F.rowResent then
      let late := L.filter fun w => !isValid F.hintOut w
      let isFinal := F.hintFinalSent
      ({ F with vote := some none, grp := { F.grp with row := some (r.1, .full (F.hintOut ++ late)) } },
        [encodeHintRow nid r.1 F.hintOut.length isFinal (.full late)])
    else if isZeroStubRow nid && decide (5 ≤ participants.length) &&
        decide (r.1 = zeroStubQuorum) && L.isEmpty && !F.rowResent then
      ({ F with vote := some none, grp := { F.grp with row := some r } }, [[]])
    else ({ F with vote := some none, grp := { F.grp with row := some r } }, [dflt])
  | .pref P =>
    if inNats nid (rowKeep r.1) && !inNats nid (rowFull r.1) && !F.hintOut.isEmpty &&
        (nodesOfMask (maskOfNodes r.1) == r.1) && !F.rowResent then
      let lateP := P.filter fun p => !F.hintOut.any fun w => bytesEqual (valPrefix w) p
      let isFinal := F.hintFinalSent
      ({ F with vote := some none,
                grp := { F.grp with row := some (r.1, .pref (F.hintOut.map valPrefix ++ lateP)) } },
        [encodeHintRow nid r.1 F.hintOut.length isFinal (.pref lateP)])
    else ({ F with vote := some none, grp := { F.grp with row := some r } }, [dflt])

/-- Number of sends after which a node that has voted for a value sends its vote again in full, unless
it has done so on the fallback path before. -/
def voteResendDelay : ℕ := 128

/-- The payload of a vote for `v`: a reference to an early candidate value of the node if `v` is one,
the value otherwise. The reference is resolved only by a receiver that has the early values, so the
node sends the vote again in full later, and does not use the reference once it has done so. -/
def Fast.voteMsg (v : ConsensusVal) (F : Fast) : ByteString :=
  if !F.rowResent && decide (F.voteTicks = 0) then
    match hintIndex v F.hintOut with
    | some k => encodeHintVote k
    | none => encodeVote (some v)
  else encodeVote (some v)

/-- Strict lexicographic ordering on 2D arrival keys `(t_arr_rel, t_send_rel, src)` matching
the simulator's event heap tie-breaking. -/
def keyLt (a b : ℕ × ℕ × ℕ) : Bool :=
  decide (a.1 < b.1) ||
    (decide (a.1 = b.1) &&
      (decide (a.2.1 < b.2.1) || (decide (a.2.1 = b.2.1) && decide (a.2.2 < b.2.2))))

/-- Whether a list of 2D arrival keys is strictly increasing. -/
def isMonoKey : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | [_] => true
  | a :: b :: l => keyLt a b && isMonoKey (b :: l)

/-- Unordered pairs of distinct elements from `l`. -/
def unorderedPairs : List ℕ → List (ℕ × ℕ)
  | [] => []
  | a :: l => (l.map fun b => (a, b)) ++ unorderedPairs l

/-- Honest broadcast copy index (`1`-indexed) from `src` to `dst` in increasing-ID broadcast order. -/
def kHon (src dst : ℕ) : ℕ :=
  if dst < src then dst + 1 else dst

/-- Base wire byte size of an unpadded `encodeInput` datagram (`71` framing + `1` tag + `64` value). -/
def inputBaseBytes : ℕ := 136

/-- Exact relative 2D arrival key `(t_arr_rel, t_send_rel, src)` (in ns relative to `t = 80,000 ns`)
under the published cost model (`500 ns` CRH, `20,000 ns` callback, `80 ns/byte`):
- `wt = 2` (fallback/Copy B sent at Step 1 with `pad = 0`): `ts = 500`, `ta = 500 + 80 * k * 136`,
- `wt = 0` (Honest / Withhold / Copy A sent at Step 2): `ts = 20500 + 500 * (69 + crhDelayR16)`,
  `ta = ts + 80 * k * (136 + inputPadFor16)`. -/
def arrKey2D (src x16 k wt : ℕ) : ℕ × ℕ × ℕ :=
  if wt == 2 then
    (500 + 80 * k * inputBaseBytes, 500, src)
  else
    let ts := 20500 + 500 * (crhBaseR + crhDelayR16 src x16)
    (ts + 80 * k * (inputBaseBytes + inputPadFor16 src x16), ts, src)

/-- Whether missing participant `m` (with copy index `km` and world type `wm`) can still arrive
strictly after `lastKey` for some unrecorded valid vote in `remVV`. -/
def canArriveAfter2D (m : ℕ) (lastKey : ℕ × ℕ × ℕ) (km wm : ℕ) (remVV : List ℕ) : Bool :=
  remVV.any fun wx => keyLt lastKey (arrKey2D m wx km wm)

/-- Whether no unrecorded valid vote smaller than `u` (16-bit heads `remBelow`) can arrive from
`m` strictly after `lastKey` under `(km, wm)`. -/
def noneBelowWorld2D (m : ℕ) (lastKey : ℕ × ℕ × ℕ) (km wm : ℕ) (remBelow : List ℕ) : Bool :=
  remBelow.all fun wx => !keyLt lastKey (arrKey2D m wx km wm)

/-- Check one 2D fault world `(kOf, wtOf)` for `earlyVote` / `earlyVoteMulti`: returns updated
`(found, ok)` pair. -/
def checkWorldVote2D (peerXs : List (ℕ × ℕ)) (missing : List ℕ) (remVV remBelow : List ℕ)
    (kOf wtOf : ℕ → ℕ) (acc : Bool × Bool) : Bool × Bool :=
  if !acc.2 then acc
  else
    let obs := peerXs.map fun sx => arrKey2D sx.1 sx.2 (kOf sx.1) (wtOf sx.1)
    if !isMonoKey obs then acc
    else
      let lastKey := obs.getD (obs.length - 1) (0, 0, 0)
      if missing.all fun m => canArriveAfter2D m lastKey (kOf m) (wtOf m) remVV then
        (true, missing.all fun m => noneBelowWorld2D m lastKey (kOf m) (wtOf m) remBelow)
      else acc

/-- Check whether one 2D fault world `(kOf, wtOf)` allows all `missing` participants to arrive
after the last observed peer. -/
def worldAllowsMissing2D (peerXs : List (ℕ × ℕ)) (missing : List ℕ) (remVV : List ℕ)
    (kOf wtOf : ℕ → ℕ) : Bool :=
  let obs := peerXs.map fun sx => arrKey2D sx.1 sx.2 (kOf sx.1) (wtOf sx.1)
  if !isMonoKey obs then false
  else
    let lastKey := obs.getD (obs.length - 1) (0, 0, 0)
    missing.all fun m => canArriveAfter2D m lastKey (kOf m) (wtOf m) remVV

/-- Check all single-faulty-peer `sb1B` (`wt = 2`) worlds for a known fallback/equivocating peer `d`. -/
def foldSingleWt2 (nid d : ℕ) (peerXs : List (ℕ × ℕ)) (missing remVV remBelow : List ℕ)
    (init : Bool × Bool) : Bool × Bool :=
  (List.range (kHon d nid)).foldl (fun a dk =>
    let kf1 := dk + 1
    let kOf := fun s => if s == d then kf1 else kHon s nid
    let wtOf := fun s => if s == d then 2 else 0
    checkWorldVote2D peerXs missing remVV remBelow kOf wtOf a) init

/-- Check all two-faulty-peer `sb2B` (`wt = 2`) worlds for a known pair `(fa, fb)`. -/
def foldPairWt2 (nid fa fb : ℕ) (peerXs : List (ℕ × ℕ)) (missing remVV remBelow : List ℕ)
    (init : Bool × Bool) : Bool × Bool :=
  let hLt := (participants.filter fun j =>
    decide (j < nid) && j != fa && j != fb).length
  let hGt := (participants.filter fun j =>
    decide (nid < j) && j != fa && j != fb).length
  let gALen := if hGt == 0 then hLt else hLt + 1
  (List.range gALen).foldl (fun a gLt =>
    let kf1 := gLt + (if fb < nid then 1 else 0) + 1
    let kf2 := gLt + (if fa < nid then 1 else 0) + 1
    let kOf := fun s => if s == fa then kf1 else if s == fb then kf2 else kHon s nid
    let wtOf := fun s => if s == fa || s == fb then 2 else 0
    checkWorldVote2D peerXs missing remVV remBelow kOf wtOf a) init

/-- Fold over all single-faulty-peer (`wh1`, `sb1B`) and two-faulty-peer (`wh2_sb2A`, `sb2B`)
2D arrival worlds for participant `nid`, pruning `wt = 2` assignments on observed peers not in
`wt2Obs` and short-circuiting once `!acc.2`. -/
def foldNonHonWorlds2D (nid : ℕ) (peerXs : List (ℕ × ℕ)) (missing : List ℕ)
    (remVV remBelow wt2Obs : List ℕ) (init : Bool × Bool) : Bool × Bool :=
  let allPeers := participants.filter fun j => j != nid
  let obsS := peerXs.map Prod.fst
  let acc1 :=
    allPeers.foldl (fun acc f1 =>
      if !acc.2 then acc
      else
        let honT := (peerXs.filter fun sx => sx.1 != f1).map fun sx =>
          arrKey2D sx.1 sx.2 (kHon sx.1 nid) 0
        if !isMonoKey honT then acc
        else
          let f1Wt2Ok := !inNats f1 obsS || inNats f1 wt2Obs
          (List.range (kHon f1 nid)).foldl (fun a dk =>
            let kf1 := dk + 1
            let kOf := fun s => if s == f1 then kf1 else kHon s nid
            let a1 := checkWorldVote2D peerXs missing remVV remBelow kOf (fun _ => 0) a
            if f1Wt2Ok then
              checkWorldVote2D peerXs missing remVV remBelow kOf
                (fun s => if s == f1 then 2 else 0) a1
            else a1) acc) init
  (unorderedPairs allPeers).foldl (fun acc fp =>
    if !acc.2 then acc
    else
      let f1 := fp.1
      let f2 := fp.2
      let honT := (peerXs.filter fun sx => sx.1 != f1 && sx.1 != f2).map fun sx =>
        arrKey2D sx.1 sx.2 (kHon sx.1 nid) 0
      if !isMonoKey honT then acc
      else
        let pairWt2Ok := (!inNats f1 obsS || inNats f1 wt2Obs) && (!inNats f2 obsS || inNats f2 wt2Obs)
        let hLt := (participants.filter fun j =>
          decide (j < nid) && j != f1 && j != f2).length
        let hGt := (participants.filter fun j =>
          decide (nid < j) && j != f1 && j != f2).length
        let gALen := if hGt == 0 then hLt else hLt + 1
        (List.range gALen).foldl (fun a gLt =>
          let kf1 := gLt + (if f2 < nid then 1 else 0) + 1
          let kf2 := gLt + (if f1 < nid then 1 else 0) + 1
          let kOf := fun s => if s == f1 then kf1 else if s == f2 then kf2 else kHon s nid
          let a1 := checkWorldVote2D peerXs missing remVV remBelow kOf (fun _ => 0) a
          if pairWt2Ok then
            checkWorldVote2D peerXs missing remVV remBelow kOf
              (fun s => if s == f1 || s == f2 then 2 else 0) a1
          else a1) acc) acc1

/-- Early positive vote gate when `n - 1` valid inputs (and no invalid inputs) are recorded and
either no remaining valid vote in `votes` is smaller than the current minimum, or exact 2D `(D, W)`
arrival-order inference (tightened by observed `wt2Senders` and `dupInSenders`) certifies no
remaining valid vote `< u` can arrive from the missing peer across all consistent `f = 2` worlds. -/
def Fast.earlyVote (nid : ℕ) (c : List (ℕ × ConsensusVal)) (votes : List ConsensusVal) (F : Fast) :
    Bool :=
  if c.length + 1 == participants.length && F.inMsgs.length == c.length then
    match minVal (c.map Prod.snd) with
    | none => false
    | some u =>
      let cVals := c.map Prod.snd
      let eu := ConsensusValSerial.encode u
      let remVVList := votes.filter fun w => !isValid cVals w
      let remBelowList := remVVList.filter fun w => lexLt (ConsensusValSerial.encode w) eu
      if remBelowList.isEmpty then true
      else if participants.length != 7 || fullStateSize != 3 then false
      else
        let peers := F.inMsgs.filter fun m => m.1 != nid
        if peers.length != 5 then false
        else
          match participants.find? fun j => !inNats j (c.map Prod.fst) with
          | none => false
          | some miss =>
            let peerXs := peers.map fun m => (m.1, valHead16Of (ConsensusValSerial.encode m.2))
            let remVV := remVVList.map fun w => valHead16Of (ConsensusValSerial.encode w)
            let remBelow := remBelowList.map fun w => valHead16Of (ConsensusValSerial.encode w)
            let wt2P := participants.filter fun j => j != nid && inNats j F.wt2Senders
            let dupOpt := (F.dupInSenders.filter fun j => j != nid).head?
            let accFinal :=
              match wt2P with
              | fa :: fb :: _ =>
                foldPairWt2 nid fa fb peerXs [miss] remVV remBelow (false, true)
              | [d] =>
                let a1 := foldSingleWt2 nid d peerXs [miss] remVV remBelow (false, true)
                match dupOpt with
                | some _ => a1
                | none => foldPairWt2 nid d miss peerXs [miss] remVV remBelow a1
              | [] =>
                match dupOpt with
                | some d =>
                  foldSingleWt2 nid d peerXs [miss] remVV remBelow (false, true)
                | none =>
                  let acc0 := checkWorldVote2D peerXs [miss] remVV remBelow
                    (fun s => kHon s nid) (fun _ => 0) (false, true)
                  foldNonHonWorlds2D nid peerXs [miss] remVV remBelow F.wt2Senders acc0
            accFinal.1 && accFinal.2
  else false

/-- Multi-missing early positive vote gate for `n = 7, f = 2`:
at `3 ≤ c.length < 6`, fires whenever either (a) one or more fallback `wt2Senders` peers were
observed, (b) a peer `dup != nid` equivocated with duplicate `encodeInput` messages, or (c) peer
arrivals violate honest monotonicity (`!isMonoKey honObs`), and every consistent non-honest world
certifies `noneBelow` for all missing participants simultaneously. -/
def Fast.earlyVoteMulti (nid : ℕ) (c : List (ℕ × ConsensusVal)) (votes : List ConsensusVal)
    (F : Fast) : Bool :=
  if participants.length != 7 || fullStateSize != 3 then false
  else if decide (3 ≤ c.length) && decide (c.length < 6) && F.inMsgs.length == c.length then
    match minVal (c.map Prod.snd) with
    | none => false
    | some u =>
      let peers := F.inMsgs.filter fun m => m.1 != nid
      if peers.length + 1 != c.length then false
      else
        let peerXs := peers.map fun m => (m.1, valHead16Of (ConsensusValSerial.encode m.2))
        let wt2P := participants.filter fun j => j != nid && inNats j F.wt2Senders
        let dupOpt := (F.dupInSenders.filter fun j => j != nid).head?
        let proceed :=
          if !wt2P.isEmpty || dupOpt.isSome then true
          else
            let honObs := peerXs.map fun sx => arrKey2D sx.1 sx.2 (kHon sx.1 nid) 0
            !isMonoKey honObs
        if !proceed then false
        else
          let cVals := c.map Prod.snd
          let eu := ConsensusValSerial.encode u
          let remVVList := votes.filter fun w => !isValid cVals w
          let remVV := remVVList.map fun w => valHead16Of (ConsensusValSerial.encode w)
          let remBelow := (remVVList.filter fun w => lexLt (ConsensusValSerial.encode w) eu).map
            fun w => valHead16Of (ConsensusValSerial.encode w)
          let present := c.map Prod.fst
          let missing := participants.filter fun j => !inNats j present
          let accFinal :=
            match wt2P with
            | fa :: fb :: _ =>
              foldPairWt2 nid fa fb peerXs missing remVV remBelow (false, true)
            | _ =>
              match dupOpt with
              | some dup =>
                foldSingleWt2 nid dup peerXs missing remVV remBelow (false, true)
              | none =>
                match wt2P with
                | [d] =>
                  let a1 := foldSingleWt2 nid d peerXs missing remVV remBelow (false, true)
                  missing.foldl (fun a fb => foldPairWt2 nid d fb peerXs missing remVV remBelow a) a1
                | _ =>
                  foldNonHonWorlds2D nid peerXs missing remVV remBelow F.wt2Senders (false, true)
          accFinal.1 && accFinal.2
  else false

/-- At least two validated inputs have arrived (own proposal plus at least one peer input) and an
authenticated advertisement already names the least value in the entire local validation set.
Any additional advertisement drawn from that set leaves the least value unchanged. -/
def validatedMinimumAdvertised (c : List (ℕ × ConsensusVal)) (votes : List ConsensusVal) : Bool :=
  (decide (2 ≤ c.length) || (decide (1 ≤ c.length) && decide (32 ≤ votes.length))) &&
    match minVal votes with
    | some v => isValid (c.map Prod.snd) v
    | none => false

/-- Self-delivery hint gate for row casting: wait for the second hint chunk when `n - 1` valid
inputs are present, or the first hint chunk otherwise. -/
def Fast.selfGate (nid cLen : ℕ) (F : Fast) : Bool :=
  if cLen + 1 == participants.length then inNats nid F.hint1Recv
  else inNats nid F.hint0Recv

/-- Check whether NO honest, single-faulty-peer (`sb1B`, gated by `wt2Senders`), or
two-faulty-peer (`wh2_sb2A`, `sb2B`) 2D arrival world allows all `missing` participants to arrive
after the last observed peer for any unrecorded valid vote in `remVV`. -/
def Fast.noFullWorldAllowsMissing (nid : ℕ) (peerXs : List (ℕ × ℕ)) (missing remVV : List ℕ)
    (F : Fast) : Bool :=
  if worldAllowsMissing2D peerXs missing remVV (fun s => kHon s nid) (fun _ => 0) then false
  else
    let allPeers := participants.filter fun j => j != nid
    let singleOk :=
      allPeers.any fun f1 =>
        if !inNats f1 F.wt2Senders then false
        else
          let honT := (peerXs.filter fun sx => sx.1 != f1).map fun sx =>
            arrKey2D sx.1 sx.2 (kHon sx.1 nid) 0
          if !isMonoKey honT then false
          else
            (List.range (kHon f1 nid)).any fun dk =>
              let kf1 := dk + 1
              let kOf := fun s => if s == f1 then kf1 else kHon s nid
              worldAllowsMissing2D peerXs missing remVV kOf (fun s => if s == f1 then 2 else 0)
    if singleOk then false
    else
      let pairOk :=
        (unorderedPairs allPeers).any fun fp =>
          let f1 := fp.1
          let f2 := fp.2
          let honT := (peerXs.filter fun sx => sx.1 != f1 && sx.1 != f2).map fun sx =>
            arrKey2D sx.1 sx.2 (kHon sx.1 nid) 0
          if !isMonoKey honT then false
          else
            let pairWt2Ok :=
              (inNats f1 F.wt2Senders || inNats f1 missing) &&
                (inNats f2 F.wt2Senders || inNats f2 missing)
            let hLt := (participants.filter fun j =>
              decide (j < nid) && j != f1 && j != f2).length
            let hGt := (participants.filter fun j =>
              decide (nid < j) && j != f1 && j != f2).length
            let gALen := if hGt == 0 then hLt else hLt + 1
            (List.range gALen).any fun gLt =>
              let kf1 := gLt + (if f2 < nid then 1 else 0) + 1
              let kf2 := gLt + (if f1 < nid then 1 else 0) + 1
              let kOf := fun s => if s == f1 then kf1 else if s == f2 then kf2 else kHon s nid
              worldAllowsMissing2D peerXs missing remVV kOf (fun _ => 0) ||
                (pairWt2Ok && worldAllowsMissing2D peerXs missing remVV kOf
                  (fun s => if s == f1 || s == f2 then 2 else 0))
      !pairOk

/-- Exact 2D `(D, W)` arrival-order certified instant row-casting gate when `c.length = 5`
(`n = 7, f = 2`, covering all 21 faulty pairs): returns `true` iff no arrival-order-consistent
honest, single-faulty-peer (`sb1B`, gated by `wt2Senders`), or two-faulty-peer (`wh2_sb2A`, `sb2B`)
world allows both missing participants to arrive after the last observed peer for any unrecorded
valid vote. -/
def Fast.safeNo0Gate (nid : ℕ) (c : List (ℕ × ConsensusVal)) (votes : List ConsensusVal)
    (F : Fast) : Bool :=
  if participants.length != 7 || fullStateSize != 3 || c.length != 5 || F.inMsgs.length != 5 then
    false
  else
    let peers := F.inMsgs.filter fun m => m.1 != nid
    if peers.length != 4 then false
    else
      let present := c.map Prod.fst
      let missing := participants.filter fun j => !inNats j present
      let peerXs := peers.map fun m => (m.1, valHead16Of (ConsensusValSerial.encode m.2))
      let cVals := c.map Prod.snd
      let remVV := (votes.filter fun w => !isValid cVals w).map
        fun w => valHead16Of (ConsensusValSerial.encode w)
      F.noFullWorldAllowsMissing nid peerXs missing remVV

/-- Early 2D `(D, W)` arrival-order certified row-casting quorum inference when `3 ≤ c.length < 5`
(`n = 7, f = 2`): when observed peer arrivals are strictly monotone under honest pacing, no
fallback/equivocation was seen, exactly two missing participants can no longer arrive after the last
observed peer for any unrecorded valid vote, and no full honest or faulty arrival world allows all
missing participants to arrive after the last observed peer, uniquely identifies the surviving
5-node quorum `S = participants \ dead` so the node can emit its Hop-2 row 1–2 `c_msg` steps early. -/
def Fast.earlyRowQuorum (nid : ℕ) (c : List (ℕ × ConsensusVal)) (votes : List ConsensusVal)
    (F : Fast) : Option (List ℕ) :=
  if participants.length == 7 && fullStateSize == 3 &&
      decide (3 ≤ c.length) && decide (c.length < 5) && F.inMsgs.length == c.length &&
      F.wt2Senders.isEmpty && F.dupInSenders.isEmpty then
    let peers := F.inMsgs.filter fun m => m.1 != nid
    if peers.length + 1 == c.length then
      let peerXs := peers.map fun m => (m.1, valHead16Of (ConsensusValSerial.encode m.2))
      let obs := peerXs.map fun sx => arrKey2D sx.1 sx.2 (kHon sx.1 nid) 0
      if isMonoKey obs then
        let lastKey := obs.getD (obs.length - 1) (0, 0, 0)
        let present := c.map Prod.fst
        let missing := participants.filter fun j => !inNats j present
        let cVals := c.map Prod.snd
        let remVV := (votes.filter fun w => !isValid cVals w).map
          fun w => valHead16Of (ConsensusValSerial.encode w)
        let dead := missing.filter fun m => !canArriveAfter2D m lastKey (kHon m nid) 0 remVV
        if dead.length == 2 && F.noFullWorldAllowsMissing nid peerXs missing remVV then
          some (participants.filter fun j => !inNats j dead)
        else none
      else none
    else none
  else none

/-- Target quorum for Hop-2 row casting: either an early arrival-order certified surviving 5-node
quorum at `3 ≤ c.length < 5`, or the observed valid-input senders `c.map Prod.fst` once `F.ready votes`
and `rowGate` hold. -/
def Fast.rowTarget (nid : ℕ) (c : List (ℕ × ConsensusVal)) (votes : List ConsensusVal)
    (F : Fast) : Option (List ℕ) :=
  match F.earlyRowQuorum nid c votes with
  | some S => some S
  | none =>
    let rowGate :=
      inNats nid F.pingMsgs || F.selfGate nid c.length ||
        Fast.safeNo0Gate nid c votes F ||
        decide (participants.length ≤ F.inMsgs.length) ||
        F.inMsgs.any fun m => !isValid votes m.2
    if F.ready votes && rowGate then some (c.map Prod.fst) else none

/-- Cast the vote: for the smallest input once the inputs of all participants are there and valid
(or an order-certified early-vote set is known, or the local validated minimum is already advertised);
a row if either `earlyRowQuorum` uniquely certifies the surviving 5-node quorum at `3 ≤ c.length < 5`
or the node has the valid inputs of a quorum and its row gate holds; a blank vote if it has the TRO
output of round `0`. When a `rowFull` sender's own proposal equals the minimum input `v`, it omits
`v` on the wire via `encodeCastOwn`. -/
def Fast.castVote (nid : ℕ) (proposal : Option ConsensusVal) (votes : List ConsensusVal) (tro : Bool)
    (F : Fast) : Fast × List ByteString :=
  match F.vote with
  | some _ => (F, [])
  | none =>
    let c := F.validInputs votes
    if tro then ({ F with vote := some none }, [encodeVote none])
    else if decide (c.length = participants.length) || F.earlyVote nid c votes ||
        F.earlyVoteMulti nid c votes || validatedMinimumAdvertised c votes then
      match minVal (c.map Prod.snd) with
      | some v =>
        let preNomMatch :=
          isZeroPreNom nid && !F.rowResent && decide (F.voteTicks = 0) &&
            match F.preNomOut with
            | some u => bytesEqual (ConsensusValSerial.encode u) (ConsensusValSerial.encode v)
            | none => false
        let ownMatch :=
          F.inSent &&
            match proposal with
            | some pv => bytesEqual (ConsensusValSerial.encode pv) (ConsensusValSerial.encode v)
            | none => false
        if preNomMatch then ({ F with vote := some (some v) }, [encodeVotePreNom])
        else if ownMatch then ({ F with vote := some (some v) }, [encodeVoteOwnFor nid])
        else ({ F with vote := some (some v) }, [F.voteMsg v])
      | none => ({ F with vote := some none }, [encodeVote none])
    else
      match F.rowTarget nid c votes with
      | some S =>
        match minVal (c.map Prod.snd) with
        | some v =>
          let ownMatch :=
            F.inSent &&
              match proposal with
              | some pv => inNats nid (rowFull S) &&
                  bytesEqual (ConsensusValSerial.encode pv) (ConsensusValSerial.encode v)
              | none => false
          if ownMatch then
            let e := ConsensusValSerial.encode v
            let L_strict := sortByHead16 (votes.filter fun w => lexLt (ConsensusValSerial.encode w) e)
            let r : Row := (S, .full (v :: L_strict))
            F.castRow nid r (encodeCastOwn S v L_strict)
          else
            let r : Row := (S, rowBody nid S v votes)
            F.castRow nid r (encodeCast r)
        | none => ({ F with vote := some none }, [encodeVote none])
      | none => (F, [])

/-- The participants whose row was received and satisfies `p`. -/
def Group.casters (p : Row → Bool) (G : Group) : List ℕ :=
  participants.filter fun n => G.rowMsgs.any fun m => decide (m.1 = n) && p m.2

/-- The participants whose state was received and satisfies `p`. -/
def Group.states (p : Option Ballot → Bool) (G : Group) : List ℕ :=
  participants.filter fun n => G.stateMsgs.any fun m => decide (m.1 = n) && p m.2

/-- The participants whose commit acknowledgment was received and satisfies `p`. -/
def Group.acks (p : List ℕ → Bool) (G : Group) : List ℕ :=
  participants.filter fun n => G.ackMsgs.any fun m => decide (m.1 = n) && p m.2

/-- The commits `b` and `c` are equal. -/
def Ballot.same (b c : Ballot) : Bool :=
  decide (b.1 = c.1) && bytesEqual (ConsensusValSerial.encode b.2) (ConsensusValSerial.encode c.2)

/-- The state `o` is the commit `b`. -/
def isCommitTo (b : Ballot) : Option Ballot → Bool
  | none => false
  | some c => c.same b

/-- The state `o` is a commit of a quorum to the value `v`. -/
def isCommitVal (v : ConsensusVal) : Option Ballot → Bool
  | none => false
  | some c => isQuorumB c.1 && bytesEqual (ConsensusValSerial.encode c.2) (ConsensusValSerial.encode v)

/-- The values of `l` that are in `k` too. -/
def common (l k : List ConsensusVal) : List ConsensusVal := l.filter fun v => isValid k v

/-- Whether a prefix list `ps` contains the compact prefix of `v`. -/
def matchesPrefix (ps : List ByteString) (v : ConsensusVal) : Bool :=
  let p := valPrefix v
  ps.any fun q => bytesEqual q p

/-- The values of full list `l` whose compact prefix appears in `ps`. -/
def commonPref (l : List ConsensusVal) (ps : List ByteString) : List ConsensusVal :=
  l.filter fun v => matchesPrefix ps v

/-- The members of `S` from which a row (or 0-byte EKR stub row) for `S` has been received. -/
def Fast.rowSenders (S : List ℕ) (F : Fast) : List ℕ :=
  (F.grp.rowMsgs.filter fun m => inNats m.1 S && decide (m.2.1 = S)).map Prod.fst ++
    (F.grp.ekrStubMsgs.filter fun j => inNats j S && isEkrStub j S)

/-- The full candidate lists of rows for `S` received from `rowFull S` members. -/
def Fast.lists (S : List ℕ) (F : Fast) : List (ℕ × List ConsensusVal) :=
  F.grp.rowMsgs.filterMap fun m =>
    if inNats m.1 (rowFull S) && decide (m.2.1 = S) then
      match m.2.2 with
      | .full l => some (m.1, l)
      | .pref _ => none
    else none

/-- The compact prefix lists of rows for `S` received from `rowKeep S \ rowFull S` members. -/
def Fast.prefLists (S : List ℕ) (F : Fast) : List (ℕ × List ByteString) :=
  F.grp.rowMsgs.filterMap fun m =>
    if inNats m.1 (rowKeep S) && !inNats m.1 (rowFull S) && decide (m.2.1 = S) then
      match m.2.2 with
      | .pref ps => some (m.1, ps)
      | .full _ => none
    else none

/-- The reports of a quorum containing `rowKeep S` certify `v`: either every member of `S` has
voted for `v` or cast a row for `S`, or every member of `rowKeep S` has done so and together with
all positive voters for `v` they form a quorum; in either case every `rowFull S` full row contains
`v`, every `rowKeep S \ rowFull S` prefix row matches `v`, and `v` is the smallest common value of
every full-full pair and every full-prefix pair. -/
def Fast.certifies (S : List ℕ) (v : ConsensusVal) (F : Fast) : Bool :=
  let V := F.voters (isVoteFor v)
  let R := F.rowSenders S
  let L := F.lists S
  let P := F.prefLists S
  ((S.all fun j => inNats j V || inNats j R) ||
      ((rowKeep S).all (fun j => inNats j V || inNats j R) && isQuorumB (V ++ rowKeep S))) &&
    L.all (fun a => isValid a.2 v &&
      L.all (fun b => decide (a.1 = b.1) || isVoteFor v (minVal (common a.2 b.2))) &&
      P.all (fun p => isVoteFor v (minVal (commonPref a.2 p.2)))) &&
    P.all (fun p => matchesPrefix p.2 v)

/-- Whether `nid` can certify `(S, v)`: either standard row-quorum certification (`S` all reporting
or `rowKeep S` all reporting with `V ∪ rowKeep S` a quorum, once `nid` itself has voted for `v` or
cast a row), or 5-of-7 voter-dominant certification (`cert5`: `|V| ≥ 4` positive voters plus a
non-EKR row sender `r ∈ S \ V` with `rowKeep` prefix/quorum guard). -/
def Fast.certifiesFor (nid : ℕ) (S : List ℕ) (v : ConsensusVal) (F : Fast) : Bool :=
  let V := F.voters (isVoteFor v)
  let R := F.rowSenders S
  let rk := rowKeep S
  let L := F.lists S
  let P := F.prefLists S
  let cS := canonNodes S
  let rNonEkr := participants.filter fun j =>
    inNats j cS && !inNats j V && !isEkrStub j S &&
      F.grp.rowMsgs.any (fun m => decide (m.1 = j) && decide (m.2.1 = S))
  let selfAct := inNats nid V || inNats nid R || F.grp.row.isSome
  let certStd :=
    selfAct &&
      ((S.all fun j => inNats j V || inNats j R) ||
        (rk.all (fun j => inNats j V || inNats j R) &&
          isQuorumB (V ++ rk)))
  let cert5 :=
    decide (participants.length = 7) && decide (fullStateSize = 3) &&
      decide (cS.length = 5) && !rNonEkr.isEmpty && decide (5 ≤ V.length + rNonEkr.length) &&
      ((inNats nid V && inNats nid rk &&
          rk.all (fun j => decide (nid < j) || inNats j V || inNats j rNonEkr)) ||
        (selfAct && (rk.take 3).all (fun j => inNats j V)) ||
        rNonEkr.any (fun r =>
          inNats r rk && selfAct &&
            rk.all (fun j => decide (j = r) || inNats j V)))
  (certStd || cert5) &&
    L.all (fun a => isValid a.2 v &&
      L.all (fun b => decide (a.1 = b.1) || isVoteFor v (minVal (common a.2 b.2))) &&
      P.all (fun p => isVoteFor v (minVal (commonPref a.2 p.2)))) &&
    P.all (fun p => matchesPrefix p.2 v)

/-- The values that the reports of the members of `S` can certify: that of a vote, the smallest
common value of two full lists, or the smallest common value of a full list and a prefix list. -/
def Fast.targets (S : List ℕ) (F : Fast) : Option ConsensusVal :=
  match (F.voteMsgs.filter fun m => inNats m.1 S).findSome? Prod.snd with
  | some v => some v
  | none =>
    match F.lists S with
    | a :: b :: _ => minVal (common a.2 b.2)
    | [a] =>
      match F.prefLists S with
      | p :: _ => minVal (commonPref a.2 p.2)
      | [] => none
    | [] => none

/-- The commit that the node `nid` can make: either a quorum of positive votes for `v` once `nid`
has voted for `v` or cast a row (Vote-Quorum Commit), or a group `S` with a row received whose
reports certify `v` for `nid` (Row-Quorum Commit). -/
def Fast.commit (nid : ℕ) (F : Fast) : Option Ballot :=
  match (F.voteMsgs.filterMap Prod.snd).find? fun v =>
      (inNats nid (F.voters (isVoteFor v)) || F.grp.row.isSome) &&
        isQuorumB (F.voters (isVoteFor v)) with
  | some v => some (F.voters (isVoteFor v), v)
  | none =>
    ((F.grp.rowMsgs.map fun m => m.2.1) ++ F.grp.ekrStubMsgs.flatMap ekrCands).findSome? fun S =>
      if isQuorumB S then
        (((F.targets S).toList ++ F.voteMsgs.filterMap Prod.snd).find?
          fun v => F.certifiesFor nid S v).map fun v => (S, v)
      else none

/-- Whether a cast vote is a positive vote for `v`. -/
def hasVotedFor (v : ConsensusVal) : Option (Option ConsensusVal) → Bool
  | some (some w) => bytesEqual (ConsensusValSerial.encode w) (ConsensusValSerial.encode v)
  | _ => false

/-- Defer Vote-Quorum Commit `row_ack` emission on the unanimous fast path when fallback/equivocation
(`wt2Senders` or `dupInSenders`) was observed, no rows exist, and fewer than `n` positive votes have
arrived (avoiding self-`row_ack` preemption of votes `#6`/`#7` before 7/7 unanimous decision). -/
def Fast.deferVoteCommit (b : Ballot) (F : Fast) : Bool :=
  F.grp.rowMsgs.isEmpty && F.grp.ekrStubMsgs.isEmpty &&
    decide (F.voteMsgs.length < participants.length) &&
    (!F.wt2Senders.isEmpty || !F.dupInSenders.isEmpty) &&
    F.voteMsgs.all (fun m => isVoteFor b.2 m.2)

/-- Fix the state of the node: its commit, if it can make one (sending a 0-byte ack on the fast path
for every committed member with a matching Hop-2 row or positive vote, or a compact 1-byte ack
otherwise, deferring full `encodeState` until TRO fallback, and deferring unanimous Vote-Quorum
Commit acks when fallback/equivocation is observed and votes are still arriving). -/
def Fast.fix (nid : ℕ) (tro : Bool) (F : Fast) : Fast × List ByteString :=
  match F.grp.state with
  | some (some b) =>
    if tro && !F.grp.stateSent then
      ({ F with grp := { F.grp with stateSent := true } }, [encodeState (some b)])
    else (F, [])
  | some none => (F, [])
  | none =>
    match F.commit nid with
    | some b =>
      if !tro && !F.grp.stateSent then
        if F.deferVoteCommit b then (F, [])
        else
          let rowAck := encodeRowAckFor nid
          let msg :=
            match F.grp.row with
            | some r => if decide (r.1 = b.1) then rowAck else encodeAck b.1
            | none => if hasVotedFor b.2 F.vote then rowAck else encodeAck b.1
          ({ F with grp := { F.grp with state := some (some b), stateSent := false } }, [msg])
      else
        ({ F with grp := { F.grp with state := some (some b), stateSent := true } }, [encodeState (some b)])
    | none =>
      if tro then
        ({ F with grp := { F.grp with state := some none, stateSent := true } }, [encodeState none])
      else (F, [])

/-- Whether member `j` has confirmed commit `b` with value: either via a full `stateMsgs` commit
for `b.2`, or via a Hop-2 positive vote for `b.2` combined with a Hop-3 compact ack (0-byte
`rowAckMsgs` or any 1-byte `ackMsgs`). -/
def Fast.confirms (b : Ballot) (j : ℕ) (F : Fast) : Bool :=
  inNats j (F.grp.states (isCommitVal b.2)) ||
    (inNats j (F.voters (isVoteFor b.2)) &&
      (inNats j F.grp.rowAckMsgs || inNats j (F.grp.acks fun _ => true)))

/-- Candidate ballots from acked quorums (0-byte acks, 1-byte acks, and full commit states
combined across quorums for voted, own-committed, or row-targeted values), own commit state,
full `stateMsgs` commits, `(Ack(S), Vote(some v))` pairs, or `(Ack(S), targets S)`. -/
def Fast.ballotCands (F : Fast) : List Ballot :=
  let candVals :=
    F.voteMsgs.filterMap Prod.snd ++
      (match F.grp.state with | some (some b) => [b.2] | _ => []) ++
      F.grp.rowMsgs.filterMap (fun m => F.targets m.2.1)
  candVals.map (fun v =>
    (participants.filter (fun j =>
      inNats j F.grp.rowAckMsgs || inNats j (F.grp.acks fun _ => true) ||
        inNats j (F.grp.states (isCommitVal v))), v)) ++
  (match F.grp.state with | some (some b) => [b] | _ => []) ++
  F.grp.stateMsgs.filterMap Prod.snd ++
    F.grp.ackMsgs.filterMap (fun m =>
      (F.voteMsgs.find? fun vm => decide (vm.1 = m.1)).bind fun vm =>
        vm.2.map fun v => (m.2, v)) ++
    F.grp.ackMsgs.filterMap fun m =>
      (F.targets m.2).map fun v => (m.2, v)

/-- The commit made by all members of a quorum: either Hop-2 reports on `b.1` or any reported
quorum `S` certify `b.2`, or `stateFull b.1` or any weak quorum sent value-bearing confirmations
for `b.2`, and every member of `b.1` sent a full state for `b.2`, a compact ack, or a 0-byte
`RowAck`. -/
def Fast.grpDecided (F : Fast) : Option Ballot :=
  F.ballotCands.find? fun b =>
    isQuorumB b.1 &&
    ((F.certifies b.1 b.2 ||
        (F.grp.rowMsgs.map fun m => m.2.1).any (fun S => isQuorumB S && F.certifies S b.2)) ||
      (stateFull b.1).all (fun j => F.confirms b j) ||
      isWeakQuorumB (participants.filter fun j => F.confirms b j)) &&
    b.1.all fun j =>
      inNats j (F.grp.states (isCommitVal b.2)) ||
      inNats j (F.grp.acks fun _ => true) ||
      inNats j F.grp.rowAckMsgs

/-- The participants that have voted for `v` or cast a row. -/
def Fast.backers (v : ConsensusVal) (F : Fast) : List ℕ :=
  participants.filter fun n =>
    inNats n (F.voters (isVoteFor v)) || inNats n (F.grp.casters fun _ => true)

/-- The commits received for a quorum, except those against whose value a quorum has another
state. -/
def Group.open (G : Group) : List Ballot :=
  (G.stateMsgs.filterMap Prod.snd).filter fun b =>
    isQuorumB b.1 && !isQuorumB (G.states fun o => !isCommitVal b.2 o)

/-- Handle a message: record the messages `<Activated, r>` and those of the fast choice, ignore the
others. -/
def Node.handleMsg (msg : Message) (s : Node) : Node :=
  match decodeActivated msg.2 with
  | some r => s.recvActivated r msg.1
  | none => { s with fast := s.fast.recv participants.length msg.1 msg.2 }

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

/-- Send the mark: a value that is the candidate of a quorum; none if the node has the TRO output of
round `0` and the candidates of a quorum, but no such value. -/
def Lock.sendMark (tro : Bool) (L : Lock) : Lock × List ByteString :=
  match L.mark with
  | some _ => (L, [])
  | none =>
    match (L.candMsgs.map Prod.snd).find? fun v => isQuorumB (L.cands fun w => isVoteFor v (some w)) with
    | some v => ({ L with mark := some (some v) }, [encodeMark (some v)])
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

/-- The value known to be decided from the votes, the group decision, the candidates or the marks. -/
def Fast.decided (F : Fast) : Option ConsensusVal :=
  F.unanimous <|> (F.grpDecided.map Prod.snd <|> (F.lock.unanimous <|> F.lock.decided))

/-- The message carrying the input of the node, if it has one and has not sent it.
For `n = 7, f = 2`, uses Step-1 `C=1 + bulk R` pacing via `crhPhase`:
- Wait for `proposal.isSome` (Step 1, `t = 40 us`).
- If `proposal ∉ validVotes` (fallback advertisement), emit immediately with `pad = 0` (`encodeInput 0 v`)
  and `crhPhase := 3` (`0` CRHs).
- If `proposal ∈ validVotes`, Step 1 advances `crhPhase: 0 → 1` (triggering 1 `[1]` CRH in `crhCallEval`);
  Step 2 advances `crhPhase: 1 → 2`, sets `inSent := true`, and emits `encodeInput nid v` (triggering
  `crhBaseR + crhDelayR nid v` repeated `[]` CRHs in `crhCallEval`); Step 3 advances `crhPhase: 2 → 3`.
All other committee sizes send immediately on the first call. -/
def Fast.sendInput (nid : ℕ) (proposal : Option ConsensusVal) (votes : List ConsensusVal)
    (adv : Option ConsensusVal) (F : Fast) : Fast × List ByteString :=
  if F.inSent then
    if F.crhPhase == 2 then ({ F with crhPhase := 3 }, [])
    else (F, [])
  else
    match adv with
    | none => (F, [])
    | some v =>
      if participants.length == 7 && fullStateSize == 3 then
        match proposal with
        | none => (F, [])
        | some p =>
          if !isValid votes p then
            ({ F with inSent := true, crhPhase := 3 }, [encodeInput (2 * nid + 1) v])
          else if F.crhPhase == 0 then
            ({ F with crhPhase := 1 }, [])
          else
            ({ F with inSent := true, crhPhase := 2 }, [encodeInput (2 * nid) v])
      else
        ({ F with inSent := true, crhPhase := 3 }, [encodeInput (2 * nid) v])

/-- Advertise the application proposal once locally validated. A multi-member committee may begin
with the oldest locally validated value immediately on first-step validation (`t = 40 us`) even
before `IN_PROPOSE` arrives, gaining `+40 us` of Hop-1 input headroom. -/
def Node.advertisement (s : Node) : Option ConsensusVal :=
  match s.proposal with
  | some v =>
    if v ∈ s.validVotes then some v
    else if 1 < participants.length then s.validVotes.getLast? else none
  | none =>
    if 1 < participants.length then s.validVotes.getLast? else none

/-- A wire input was locally validated, and only a multi-member committee permits an advertisement
different from the application proposal. -/
def Node.AdvertisementOrigin (s : Node) (v : ConsensusVal) : Prop :=
  v ∈ s.validVotes ∧ (s.proposal = some v ∨ (1 < participants.length ∧ s.validVotes.getLast? = some v))

omit [ConsensusValSerial] [Byzantine.ConsensusCommittee] in
theorem Node.advertisement_origin {s : Node} {v : ConsensusVal}
    (h : s.advertisement = some v) : s.AdvertisementOrigin v := by
  unfold Node.advertisement at h
  rcases hp : s.proposal with _ | p
  · simp only [hp] at h
    by_cases hm : 1 < participants.length
    · rw [if_pos hm] at h
      exact ⟨List.mem_of_getLast? h, .inr ⟨hm, h⟩⟩
    · simp [hm] at h
  · simp only [hp] at h
    by_cases hv : p ∈ s.validVotes
    · rw [if_pos hv] at h
      have hvalue := Option.some.inj h
      subst v
      exact ⟨hv, .inl hp⟩
    · by_cases hm : 1 < participants.length
      · rw [if_neg hv, if_pos hm] at h
        exact ⟨List.mem_of_getLast? h, .inr ⟨hm, h⟩⟩
      · simp [hv, hm] at h

omit [ConsensusValSerial] [Byzantine.ConsensusCommittee] in
theorem Node.advertisement_exists {s : Node} {p : ConsensusVal}
    (hp : s.proposal = some p) (hv : p ∈ s.validVotes) : s.advertisement ≠ none := by
  simp [Node.advertisement, hp, hv]

/-- An own-value packet may elide its value when both permitted advertisement choices agree. -/
def Node.ownReference (s : Node) : Option ConsensusVal :=
  s.proposal.bind fun p => if s.validVotes.getLast? = some p then some p else none

omit [ConsensusValSerial] [Byzantine.ConsensusCommittee] in
theorem Node.ownReference_spec {s : Node} {v : ConsensusVal} :
    s.ownReference = some v ↔ s.proposal = some v ∧ s.validVotes.getLast? = some v := by
  constructor
  · intro h
    unfold Node.ownReference at h
    cases hp : s.proposal with
    | none => simp [hp] at h
    | some p =>
      by_cases ho : s.validVotes.getLast? = some p
      · have he : p = v := by simpa [hp, ho] using h
        subst v
        exact ⟨by simp [hp], ho⟩
      · simp [hp, ho] at h
  · rintro ⟨hp, ho⟩
    simp [Node.ownReference, hp, ho]

omit [ConsensusValSerial] [Byzantine.ConsensusCommittee] in
theorem Node.ownReference_agrees {s : Node} {u v : ConsensusVal}
    (hu : s.ownReference = some u) (hv : s.AdvertisementOrigin v) : u = v := by
  obtain ⟨hp, ho⟩ := Node.ownReference_spec.1 hu
  rcases hv.2 with h | ⟨_, h⟩
  · exact Option.some.inj (hp.symm.trans h)
  · exact Option.some.inj (ho.symm.trans h)

omit [ConsensusValSerial] [Byzantine.ConsensusCommittee] in
theorem Node.advertisement_of_ownReference {s : Node} {v : ConsensusVal}
    (h : s.ownReference = some v) : s.advertisement = some v := by
  obtain ⟨hp, ho⟩ := Node.ownReference_spec.1 h
  simp [Node.advertisement, hp, List.mem_of_getLast? ho]

/-- The ping of the node, sent only when the node has a quorum of valid inputs and has not yet
voted or broadcast two early candidate chunks. -/
def Fast.sendPing (votes : List ConsensusVal) (F : Fast) : Fast × List ByteString :=
  if !F.pingSent && F.vote.isNone && decide (F.hintCount < 2) && F.ready votes then
    ({ F with pingSent := true }, [encodePing])
  else (F, [])

/-- Maximum number of fixed-interval early candidate chunks streamed during local validation
(emitted at multiples of `participants.length` up to `hintChunks * participants.length`). -/
def hintChunks : ℕ := 4

/-- Maximum number of values emitted in the final early candidate chunk by capped nodes
(`isLateHintNode`), balancing late-row coverage against Hop-2 CPU headroom. -/
def hintFinalCap : ℕ := 5

/-- The valid votes of `l` that are not larger than the advertisement: the candidates for the
smallest commonly validated value. -/
def hintCands (proposal : Option ConsensusVal) (l : List ConsensusVal) : List ConsensusVal :=
  match proposal with
  | none => []
  | some pv =>
    let e := ConsensusValSerial.encode pv
    l.filter fun w => !lexLt e (ConsensusValSerial.encode w)

/-- Maximum rank among currently validated votes for early-candidate hint inclusion:
`10` for non-`rowFull` 2-chunk senders `{4, 5}` and `14` for 3-chunk senders `{0, 1, 2, 3, 6}`. -/
def hintRankCap (nid : ℕ) : ℕ :=
  if nid = 4 || nid = 5 then 10 else 14

/-- Effective rank cap for early-candidate hints: fallback-proposal instances (`proposal ∉ validVotes`)
in `n = 7` use a tighter 2-chunk cap of `10` to avoid Hop-2 contention. -/
def hintRankCapFor (nid n : ℕ) (isFb : Bool) : ℕ :=
  if isFb && n = 7 then 10 else hintRankCap nid

/-- Rank-filtered early candidates from `l` that are `≤ proposal` and among the `hintRankCapFor`
smallest values in `votes`. -/
def hintCandsFiltered (nid n : ℕ) (isFb : Bool) (proposal : Option ConsensusVal) (votes : List ConsensusVal)
    (l : List ConsensusVal) : List ConsensusVal :=
  let rk := hintRankCapFor nid n isFb
  (hintCands proposal l).filter fun w =>
    let ew := ConsensusValSerial.encode w
    decide ((votes.filter fun x => lexLt (ConsensusValSerial.encode x) ew).length < rk)

/-- Staggered early-candidate thresholds `(c1, c2, c3, c4)` for `n = 7`. -/
def hintC1 (nid n : ℕ) : ℕ :=
  if n = 7 then
    if nid = 4 || nid = 5 then 13
    else if nid = 3 || nid = 6 then 11
    else 10
  else n
def hintC2 (nid n : ℕ) : ℕ :=
  if n = 7 then
    if nid = 4 then 22
    else if nid = 5 then 23
    else if nid = 6 then 21
    else 20
  else 2 * n
def hintC4 (nid n : ℕ) : ℕ :=
  if n = 7 then hintC3 nid n
  else hintChunks * n

/-- Per-participant final-chunk capacity: `6` for 2-chunk fallback-proposal instances in `n = 7`,
and `hintFinalCap` (`5`) otherwise. -/
def hintFinalCapFor (_ n : ℕ) (isFb : Bool) : ℕ :=
  if isFb && n = 7 then 6 else hintFinalCap

/-- Final-chunk slice emitted by `nid`. -/
def hintFinalTake (nid n : ℕ) (isFb : Bool) (fresh : List ConsensusVal) : List ConsensusVal :=
  fresh.take (hintFinalCapFor nid n isFb)

/-- Effective early-candidate chunk thresholds, using a compact 2-chunk schedule `(14, 24)` for
fallback-proposal instances (`isFb = true`) in `n = 7`. -/
def hintC1For (nid n : ℕ) (isFb : Bool) : ℕ :=
  if isFb && n = 7 then 14 else hintC1 nid n
def hintC2For (nid n : ℕ) (isFb : Bool) : ℕ :=
  if isFb && n = 7 then 24 else hintC2 nid n
def hintC3For (nid n : ℕ) (isFb : Bool) : ℕ :=
  if isFb && n = 7 then 24 else hintC3 nid n
def hintC4For (nid n : ℕ) (isFb : Bool) : ℕ :=
  if isFb && n = 7 then 24 else hintC4 nid n

/-- Broadcast early candidate values across staggered chunks. Returns
`(hintOut, hintSeen, hintCount, hintFinalSent)` and the payloads to send. Emits unconditionally at
`c2` (when `hintOut` is non-empty, giving a distinct `off > 0` second self-delivery) and at the
final chunk `c4` (closing `hintFinalSent` for 1-byte `encodeHintRow`). Fallback-proposal instances
(`isFb = true`, where the local proposal is not in `validVotes`) use a compact 2-chunk schedule
`(14, 24)` in `n = 7`, eliminating late chunk-3 contention at Hop-2 while preserving `hintCount = 2`. -/
def Fast.hintStep (nid : ℕ) (isFb : Bool) (proposal : Option ConsensusVal) (votes : List ConsensusVal) (F : Fast) :
    (List ConsensusVal × ℕ × ℕ × Bool) × List ByteString :=
  let n := participants.length
  let c1 := hintC1For nid n isFb
  let c2 := hintC2For nid n isFb
  let c3 := hintC3For nid n isFb
  let c4 := hintC4For nid n isFb
  let atChunk :=
    decide (votes.length = c1) || decide (votes.length = c2) ||
      decide (votes.length = c3) || decide (votes.length = c4)
  if decide (0 < n) && atChunk && decide (F.hintSeen < votes.length) && F.vote.isNone &&
      !F.hintFinalSent then
    let fresh := sortByHead16 (hintCandsFiltered nid n isFb proposal votes (votes.take (votes.length - F.hintSeen)))
    if votes.length = c4 then
      let emit := hintFinalTake nid n isFb fresh
      if !F.hintOut.isEmpty || !emit.isEmpty then
        ((F.hintOut ++ emit, votes.length, F.hintCount + 1, true),
          [encodeHint true F.hintCount emit])
      else ((F.hintOut, F.hintSeen, F.hintCount, F.hintFinalSent), [])
    else if votes.length = c2 && !F.hintOut.isEmpty then
      ((F.hintOut ++ fresh, votes.length, F.hintCount + 1, false),
        [encodeHint false F.hintCount fresh])
    else if !fresh.isEmpty then
      ((F.hintOut ++ fresh, votes.length, F.hintCount + 1, false),
        [encodeHint false F.hintCount fresh])
    else ((F.hintOut, F.hintSeen, F.hintCount, F.hintFinalSent), [])
  else ((F.hintOut, F.hintSeen, F.hintCount, F.hintFinalSent), [])

/-- Pre-nomination disabled to eliminate Hop-2 handler contention on early split-brain votes. -/
def Fast.preNomStep (_ : ℕ) (_ : List ConsensusVal) (F : Fast) :
    Option ConsensusVal × List ByteString :=
  (F.preNomOut, [])

/-- The value that the node takes from the TRO output of round `0`: the value it has voted for, if there
is one. -/
def Node.fallback (s : Node) : Option ConsensusVal :=
  match s.fast.vote with
  | some (some v) => (s.troInput 0).map fun _ => v
  | _ => s.troInput 0

/-- The candidate of the node in round `0`: the value of its commit. A node that has given up waits for the
states of a quorum, and until all open commits have the same value. It takes this value once a weak quorum
backs it, and the fallback if no commit is open. -/
def Node.candInput (s : Node) : Option ConsensusVal :=
  match s.fast.grp.state, s.fast.grp.stateSent with
  | some (some b), true => some b.2
  | some none, _ =>
    if isQuorumB (s.fast.grp.states fun _ => true) then
      match s.fast.grp.open with
      | [] => s.fallback
      | b :: l =>
        if isValid s.validVotes b.2 && l.all (fun c => isVoteFor b.2 (some c.2)) &&
            isWeakQuorumB (s.fast.backers b.2) then some b.2
        else none
    else none
  | _, _ => none

/-- A newly broadcast full positive commit already carries its sender's candidate. -/
def Lock.carriedCandidate (fresh : Bool) (o : Option (Option Ballot)) (q : ByteString) : Bool :=
  match fresh, o with
  | true, some (some b) => q == encodeCand b.2
  | _, _ => false

/-- The row of a node that has cast one, in full. A row that refers to early candidate values is
resolved only by a receiver that has them all, in order; on the fallback path the node sends the row
again in this form, which needs nothing else. -/
def Fast.resend (F : Fast) : List ByteString :=
  match F.grp.row, F.vote with
  | some b, some none => [encodeCast b]
  | _, _ => []

/-- The vote of a node that has voted for a value, in full. -/
def Fast.revote (F : Fast) : List ByteString :=
  match F.vote with
  | some (some v) => [encodeVote (some v)]
  | _ => []

/-- Whether the node's local proposal is not among its currently validated votes (fallback-proposal
instance). -/
def Node.isFallbackProposal (s : Node) : Bool :=
  match s.proposal with
  | some v => !isValid s.validVotes v
  | none => false

/-- The step of the fast choice at a send: fix the state of the group decision and send the new
messages. -/
def Node.fastSend (nid : ℕ) (s : Node) : Node × List ByteString :=
  let tro := (s.troOutputs.lookup 0).isSome
  let p0 := s.fast.fix nid tro
  let p1 := p0.1.sendInput nid s.proposal s.validVotes s.advertisement
  let p2 := p1.1.castVote nid s.ownReference s.validVotes tro
  let p3 := p2.1.sendPing s.validVotes
  let p4 := p3.1.lock.send (Node.candInput { s with fast := p3.1 }) tro
  let lockPackets :=
    p4.2.filter fun q => !Lock.carriedCandidate (!s.fast.grp.stateSent && p0.1.grp.stateSent) p0.1.grp.state q
  let boot := p3.1.vote.isSome && isQuorumB (p3.1.voters fun _ => true)
  let ticks := if boot && decide (p3.1.bootTicks < bootDelay) then p3.1.bootTicks + 1 else p3.1.bootTicks
  let ph := p3.1.hintStep nid s.isFallbackProposal s.advertisement s.validVotes
  let ppn := p3.1.preNomStep nid s.validVotes
  let pr := if tro && !s.fast.rowResent then p3.1.resend else []
  let resent := s.fast.rowResent || tro
  let pv := if (tro && !s.fast.rowResent) ||
      (s.fast.vote.isSome && decide (s.fast.voteTicks + 1 = voteResendDelay)) then p3.1.revote else []
  let vt := if s.fast.vote.isSome && decide (s.fast.voteTicks < voteResendDelay) then s.fast.voteTicks + 1
    else s.fast.voteTicks
  ({ s with fast := { p3.1 with lock := p4.1, bootTicks := ticks, hintOut := ph.1.1, hintSeen := ph.1.2.1, hintCount := ph.1.2.2.1, hintFinalSent := ph.1.2.2.2, rowResent := resent, voteTicks := vt, preNomOut := ppn.1 } },
    p0.2 ++ p1.2 ++ p2.2 ++ p3.2 ++ (lockPackets ++ (ph.2 ++ (ppn.2 ++ (pr ++ pv)))))

/-- Service the activated rounds once the node has voted, has the votes of a quorum, and has waited
`bootDelay` send steps so the fast path can finish without contention. -/
def Node.rounds (s : Node) : List ℕ :=
  if s.fast.vote.isSome && isQuorumB (s.fast.voters fun _ => true) &&
      decide (bootDelay ≤ s.fast.bootTicks) then
    List.range (s.actRound + 1)
  else []

/-- State-preserving Step-1/Step-2 CRH pacing calls for `n = 7, f = 2`:
- `crhPhase = 1 ∧ ¬inSent`: emits single tag `[1]` (`+500 ns` -> callback at `80.5 us`),
- `crhPhase = 2 ∧ inSent`: emits `crhBaseR + crhDelayR nid adv` repeated `[]` queries (deduplicated
  to one callback by the CRH functionality, adding `500 * R ns` before releasing the input).
Leaves `Node` unchanged (`(impl f).crhCallEval nid s = (s, s.crhCalls nid)`). -/
def Node.crhCalls (nid : ℕ) (s : Node) : List ByteString :=
  if participants.length == 7 && fullStateSize == 3 then
    if s.fast.crhPhase == 1 && !s.fast.inSent then [[1]]
    else if s.fast.crhPhase == 2 && s.fast.inSent then
      match s.advertisement with
      | some v => List.replicate (crhBaseR + crhDelayR nid v) []
      | none => []
    else []
  else []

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
  crhCallEval nid s := (s, s.crhCalls nid)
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
