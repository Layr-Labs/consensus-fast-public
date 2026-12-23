import Consensus.Model.Serialization
import Consensus.Model.ConfigByzantineStandard
import ConsensusCandidate.Specs.MvaImplWithTRO
import ConsensusCandidate.Specs.Strict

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
compact fingerprints (`pref`) sent by the non-`rowFull` member of `rowKeep`. -/
inductive RowBody where
  | full (l : List ConsensusVal)
  | pref (p : List ByteString)

/-- A full-value row `(S, L)` (used for own-input-omitted deferred resolution). -/
abbrev FullRow := List ℕ × List ConsensusVal

/-- A row `(S, body)` names a candidate group. Its body carries the sender's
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
  /-- Senders from whom a compact commit ack (`encodeRowAck`) was received. -/
  rowAckMsgs : List ℕ
  /-- Senders from whom a 0-byte Erdős–Ko–Rado intersecting-family stub row (`[]`) was received. -/
  ekrStubMsgs : List ℕ
  /-- Whether the node has broadcast its full state message (`encodeState`). -/
  stateSent : Bool

/-- A terminal report records whether the vote explicitly endorsed
the primary. No report is inferred from a missing message. -/
structure Endorsements where
  /-- The one advertisement sent by this participant. -/
  advertised : Option ConsensusVal
  /-- Whether this is the primary, established at a local send. -/
  primary : Bool
  /-- Frozen at the first vote, including a neutral disposition. -/
  mark : Option ConsensusVal
  /-- Only participant 1 may withhold its positive value on the first send. -/
  symbolic : Bool
  /-- A symbolic vote from 1 arrived. -/
  claim : Bool
  /-- Senders of value-bound endorsements. Ordinary votes remain separate. -/
  marked : List ℕ
  /-- Explicit classifications received for recovery. -/
  reports : List (ℕ × Option ConsensusVal)

  /-- A single offer issued at 3 and preserved through terminal disclosure. -/
  offered : Option ConsensusVal
  /-- Only 6 may use a received offer. -/
  sixth : Bool
  /-- Whether the ordinary state was already fixed before the last send. -/
  hadState : Bool
  /-- An authenticated offer from 3. The positive vote binds its value. -/
  offerSeen : Bool
  /-- Explicit frozen options received from 3. -/
  closures : List (Option ConsensusVal)

  /-- Identity recorded on a local send. -/
  identity : Option ℕ

def Endorsements.init : Endorsements :=
  ⟨none, false, none, false, false, [], [], none, false, false, false, [], none⟩

/-- A symbolic vote binds its sender to a validated vote on the primary.
The primary can resolve the claim using its own unique advertisement. -/
def symbolPacket : ByteString := [253, 23, 0]

/-- A positive vote with a separate assertion of its primary origin. -/
def markedPacket (p : ByteString) : ByteString := 253 :: 23 :: 1 :: p

/-- At recovery a positive report includes the entire validated value. -/
def terminalPacket [ConsensusValSerial] : Option ConsensusVal → ByteString
  | none => [253, 23, 2]
  | some v => 253 :: 23 :: 3 :: ConsensusValSerial.encode v

/-- The offer is usable only in conjunction with the positive from 3. -/
def offerPacket : ByteString := [253, 23, 4]

/-- Report the frozen option separately from ordinary terminal records. -/
def closurePacket [ConsensusValSerial] : Option ConsensusVal → ByteString
  | none => [253, 23, 5]
  | some v => 253 :: 23 :: 6 :: ConsensusValSerial.encode v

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
  /-- The early hints in transmission order, including any packed prefixes. -/
  hintOut : List ConsensusVal
  /-- The number of valid votes already examined for early candidates. -/
  hintSeen : ℕ
  /-- The number of early candidate chunks broadcast so far. -/
  hintCount : ℕ
  /-- Whether the final early candidate chunk has been broadcast (freezing `hintOut`). -/
  hintFinalSent : Bool
  /-- Early hints received, as `(sender, entries so far)`. -/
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
  /-- Value pre-nominated early by a designated participant, enabling a 0-byte (`71 B` wire) positive vote. -/
  preNomOut : Option ConsensusVal
  /-- Pre-nominated values received from peers, as `(sender, value)`. -/
  preNomMsgs : List (ℕ × ConsensusVal)
  /-- Step-1 CRH pacing phase (`0` before proposal, `1` pending `[1]` callback,
  `2` emitting the paced advertisement, `3` complete). -/
  crhPhase : ℕ
  /-- One entry per sender with a repeated advertisement. When an expedited
  input was followed by a regular one, retain the prefix length and second
  payload for timing. Only the first input participates in selection. -/
  dupInputs : List (ℕ × Option (ℕ × ConsensusVal))
  /-- Senders from whom a fallback (`tag = 247`, `wt = 2`) `encodeInput` message was received. -/
  wt2Senders : List ℕ
  endorsements : Endorsements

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
  ⟨none, [], [], none, [], [], [], [], false⟩, ⟨none, [], none, [], none⟩, 0, [], 0, 0, false, [], [], [], [], [], [], false, 0, none, [], 0, [], [], Endorsements.init⟩⟩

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

/-! ## Rank and wire representation

A common header can otherwise give a whole batch the same pacing budget.
Use all aligned 16-bit words, keeping a reversible first word so that the
rank can double as the sortable field of a compressed value. The small
integer calculations are scheduling and encoding tools only. Equality
of ranks never implies equality of values.
-/

/-- The multiplier is odd, with inverse 30599 modulo 65536. -/
def spreadWord (x : ℕ) : ℕ := (40503 * x) % 65536

/-- Polynomial over big-endian words. An odd final byte is right-padded
with zero for this calculation. The byte string itself is unchanged. -/
def foldWords16 : ℕ → ByteString → ℕ
  | h, [] => h % 65536
  | h, [b] => (spreadWord h + b.toNat * 256) % 65536
  | h, a :: b :: rest =>
    foldWords16 ((spreadWord h + (a.toNat * 256 + b.toNat)) % 65536) rest

/-- Move the first word relative to the tail and spread nearby ranks.
Changing just the first or just the last word by one moves the resulting
rank by a fixed odd stride, with opposite signs at the two ends. -/
def rankWord (head tail : ℕ) : ℕ :=
  spreadWord (head + 65536 - tail)

def unrankWord (rank tail : ℕ) : ℕ :=
  ((30599 * rank) % 65536 + tail) % 65536

/-- Primary order key. It is also the leading word of each compact vote. -/
def valHead16Of : ByteString → ℕ
  | a :: b :: tail => rankWord (a.toNat * 256 + b.toNat) (foldWords16 0 tail)
  | [a] => spreadWord (a.toNat * 256)
  | [] => 0

def putWord16 (h : ℕ) (tail : ByteString) : ByteString :=
  (h / 256).toUInt8 :: (h % 256).toUInt8 :: tail

/-- The tail is available verbatim to the receiver of a combinadic row. -/
def rebuildVal64 (r : ℕ) (tail : ByteString) : ByteString :=
  putWord16 (unrankWord r (foldWords16 0 tail)) tail

/-- Put the rank in the leading two bytes of a positive vote. A small
rank then benefits from the short encoding even with a high-valued header. -/
def rankFrame : ByteString → ByteString
  | a :: b :: tail => putWord16 (valHead16Of (a :: b :: tail)) tail
  | xs => xs

def unrankFrame : ByteString → ByteString
  | a :: b :: tail => rebuildVal64 (a.toNat * 256 + b.toNat) tail
  | xs => xs

section
omit [ConsensusInputConfig] [ConsensusValSerial]

theorem spreadWord_cancel (x : ℕ) :
    (30599 * spreadWord x) % 65536 = x % 65536 := by
  unfold spreadWord
  rw [Nat.mul_mod_mod, ← Nat.mul_assoc]
  have inv : 30599 * 40503 = 1 + 18911 * 65536 := by decide
  rw [inv, Nat.add_mul, Nat.one_mul, Nat.mul_right_comm 18911 65536 x,
    Nat.add_mul_mod_self_right]

theorem foldWords16_lt (h : ℕ) (xs : ByteString) : foldWords16 h xs < 65536 := by
  match xs with
  | [] => exact Nat.mod_lt _ (by decide : 0 < 65536)
  | [_] => exact Nat.mod_lt _ (by decide : 0 < 65536)
  | a :: b :: rest =>
    rw [foldWords16]
    exact foldWords16_lt _ rest

theorem rankWord_lt (x y : ℕ) : rankWord x y < 65536 :=
  Nat.mod_lt _ (by decide : 0 < 65536)

theorem unrankWord_rankWord {x y : ℕ} (hx : x < 65536) (hy : y < 65536) :
    unrankWord (rankWord x y) y = x := by
  unfold unrankWord rankWord
  rw [spreadWord_cancel]
  omega

/-- With fixed trailing bytes every leading word has a distinct rank. -/
theorem rankWord_injective {x y t : ℕ} (hx : x < 65536) (hy : y < 65536) (ht : t < 65536)
    (h : rankWord x t = rankWord y t) : x = y := by
  rw [← unrankWord_rankWord hx ht, h, unrankWord_rankWord hy ht]

private theorem spread_add_cancel {x y : ℕ} (hx : x < 65536) (hy : y < 65536) (b : ℕ)
    (he : (spreadWord x + b) % 65536 = (spreadWord y + b) % 65536) : x = y := by
  have sx : spreadWord x < 65536 := Nat.mod_lt _ (by decide : 0 < 65536)
  have sy : spreadWord y < 65536 := Nat.mod_lt _ (by decide : 0 < 65536)
  have same : spreadWord x = spreadWord y := by omega
  have eq := congrArg (fun k => (30599 * k) % 65536) same
  rw [spreadWord_cancel, spreadWord_cancel, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at eq
  exact eq

/-- Appending the same bytes to two different accumulators cannot
collapse them. This includes an incomplete last word. -/
theorem foldWords16_injective (tail : ByteString) {x y : ℕ}
    (hx : x < 65536) (hy : y < 65536)
    (he : foldWords16 x tail = foldWords16 y tail) : x = y := by
  match tail with
  | [] => simpa [foldWords16, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using he
  | [a] => exact spread_add_cancel hx hy (a.toNat * 256) he
  | a :: b :: rest =>
    rw [foldWords16, foldWords16] at he
    have same := foldWords16_injective rest (Nat.mod_lt _ (by decide : 0 < 65536))
      (Nat.mod_lt _ (by decide : 0 < 65536)) he
    exact spread_add_cancel hx hy (a.toNat * 256 + b.toNat) same

/-- Fix the first word, the accumulator just before an aligned word
and every subsequent byte. Even for a common application header, no
two different choices of that word have the same rank. -/
theorem rankWord_slot_injective (a h : ℕ) (rest : ByteString) {x y : ℕ}
    (hx : x < 65536) (hy : y < 65536)
    (he : rankWord a (foldWords16 ((spreadWord h + x) % 65536) rest) =
      rankWord a (foldWords16 ((spreadWord h + y) % 65536) rest)) : x = y := by
  have cancel : ∀ {u v : ℕ}, u < 65536 → v < 65536 →
      rankWord a u = rankWord a v → u = v := by
    intro u v hu hv same
    have eq := congrArg (fun k => (30599 * k) % 65536) same
    dsimp only [rankWord] at eq
    rw [spreadWord_cancel, spreadWord_cancel] at eq
    omega
  have same := cancel (foldWords16_lt _ rest) (foldWords16_lt _ rest) he
  have eq := foldWords16_injective rest (Nat.mod_lt _ (by decide : 0 < 65536))
    (Nat.mod_lt _ (by decide : 0 < 65536)) same
  omega

theorem rebuildVal64_cons (a b : UInt8) (tail : ByteString) :
    rebuildVal64 (valHead16Of (a :: b :: tail)) tail = a :: b :: tail := by
  have ha : a.toNat < 256 := a.toNat_lt
  have hb : b.toNat < 256 := b.toNat_lt
  have hl : a.toNat * 256 + b.toNat < 65536 := by omega
  have hd : (a.toNat * 256 + b.toNat) / 256 = a.toNat := by omega
  have hm : (a.toNat * 256 + b.toNat) % 256 = b.toNat := by omega
  rw [rebuildVal64, valHead16Of, unrankWord_rankWord hl (foldWords16_lt 0 tail)]
  simp [putWord16, hd, hm]

theorem unrankFrame_rankFrame (bs : ByteString) : unrankFrame (rankFrame bs) = bs := by
  match bs with
  | [] | [_] => rfl
  | a :: b :: tail =>
    let r := valHead16Of (a :: b :: tail)
    have hr : r < 65536 := rankWord_lt _ _
    have hd : r / 256 < 256 := by omega
    have hm : r % 256 < 256 := by omega
    have eq : (r / 256).toUInt8.toNat * 256 + (r % 256).toUInt8.toNat = r := by
      have round : ∀ k : ℕ, k < 256 → k.toUInt8.toNat = k := by
        intro k hk
        simp [Nat.toUInt8, Nat.mod_eq_of_lt hk]
      rw [round _ hd, round _ hm]
      omega
    change rebuildVal64 ((r / 256).toUInt8.toNat * 256 + (r % 256).toUInt8.toNat) tail = _
    rw [eq]
    exact rebuildVal64_cons a b tail

end

/-! ## Announcement scheduling

Use a combination of release delay and frame length. Delay affects all
recipients equally. Frame length matters more further down a broadcast
queue. Nominally small values have priority in both dimensions. Near the
bottom of the value range both dimensions increase together. Beyond that
range each sender varies one dimension and caps the other, so different
receivers can observe different gaps in the same senders' progress.
-/

/-- Contribution of a single interval of the rank space to a budget.
It is zero below the interval and constant above it. At an interval boundary all earlier contributions are exact. -/
def paceSlice (start span amount x : ℕ) : ℕ :=
  amount * min (x - start) span / span

/-- Both ramps start steeply to separate small values. At larger ranks
the release delay saturates sooner than the transmission cost. -/
def curveD10k (x : ℕ) : ℕ :=
  paceSlice 0 12288 4400 x + paceSlice 12288 28672 5600 x

def curveW10k (x : ℕ) : ℕ :=
  paceSlice 0 12288 2300 x + paceSlice 12288 48128 7700 x

/-- Leave room for expedited traffic before paced traffic. -/
def crhBaseR : ℕ := 69

/-- A saturated short frame takes 14.4 microseconds. The first three
senders span 30 requests (15 microseconds) at saturation, enough
to retain ordering across the outer limits after one omitted copy.
A shared ramp adds up to 20 requests across the first 13312 ranks.
The long-frame senders use a shorter second ramp. -/
def crhDelayR16 (nid x : ℕ) : ℕ :=
  let shared := paceSlice 0 13312 20 x
  shared + if nid < 3 then min (152 * curveD10k x / 10000) (106 + 15 * nid)
    else paceSlice 0 12288 20 x

def crhDelayR (nid : ℕ) (v : ConsensusVal) : ℕ :=
  crhDelayR16 nid (valHead16Of (ConsensusValSerial.encode v))

/-- Stagger the long-frame caps in steps of 16 bytes, giving the first
stub reporter the smallest cap. -/
def inputPadCap (nid : ℕ) : ℕ :=
  if nid < 3 ∨ 6 < nid then 0
  else
    let rank := if nid = 3 then 4 else if nid = 4 then 3 else nid
    204 + 16 * (rank - 3)

/-- The short-frame group has a small initial wire ramp too. -/
def inputPadFor16 (nid x : ℕ) : ℕ :=
  if nid < 3 then paceSlice 0 12288 44 x
  else min (308 * curveW10k x / 10000) (inputPadCap nid)

section
omit [ConsensusInputConfig] [ConsensusValSerial]

private theorem capped_mono {x y : ℕ} (h : x ≤ y) (cap : ℕ) :
    min x cap ≤ min y cap := by omega

theorem paceSlice_mono {x y : ℕ} (h : x ≤ y) (a b c : ℕ) :
    paceSlice a b c x ≤ paceSlice a b c y :=
  Nat.div_le_div_right (c := b) (Nat.mul_le_mul_left c (capped_mono (Nat.sub_le_sub_right h a) b))

theorem crhDelayR16_mono {x y : ℕ} (h : x ≤ y) (nid : ℕ) :
    crhDelayR16 nid x ≤ crhDelayR16 nid y := by
  unfold crhDelayR16
  apply Nat.add_le_add (paceSlice_mono h 0 13312 20)
  split
  · have hD : curveD10k x ≤ curveD10k y :=
      Nat.add_le_add (paceSlice_mono h _ _ _) (paceSlice_mono h _ _ _)
    exact capped_mono (Nat.div_le_div_right (c := 10000) (Nat.mul_le_mul_left 152 hD)) _
  · exact paceSlice_mono h _ _ _

theorem inputPadFor16_mono {x y : ℕ} (h : x ≤ y) (nid : ℕ) :
    inputPadFor16 nid x ≤ inputPadFor16 nid y := by
  unfold inputPadFor16
  split
  · exact paceSlice_mono h _ _ _
  · have hW : curveW10k x ≤ curveW10k y :=
      Nat.add_le_add (paceSlice_mono h _ _ _) (paceSlice_mono h _ _ _)
    exact capped_mono (Nat.div_le_div_right (c := 10000) (Nat.mul_le_mul_left 308 hW)) _

end

/-- Separate advertisements on a serialized link. The ordinary decoder
drops the extra bytes and fallback proposals use the unpadded encoding. -/
def inputPadFor (nid : ℕ) (_ : ConsensusVal) : ℕ :=
  if nid == 0 then 10 else if nid == 1 then 1 else if nid == 2 then 36
  else if nid == 3 then 46 else if nid == 4 then 25
  else if nid == 5 then 7 else if nid == 6 then 7 else 0

/-- The payload carrying the sender's input, with sender-specific zero padding. Even `code = 2 * nid`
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

/-- Compact positive votes use the high byte of the reversible rank as
their tag when possible. Other value lengths retain explicit framing. -/
def encodeVote : Option ConsensusVal → ByteString
  | none => [253, 3]
  | some v =>
    match rankFrame (ConsensusValSerial.encode v) with
    | b :: q =>
      if q.length == 63 then
        if b.toNat < 125 then b :: q else 125 :: b :: q
      else 253 :: 20 :: ConsensusValSerial.encode v
    | [] => 253 :: 20 :: ConsensusValSerial.encode v

/-- The 1-byte payload for a positive vote equal to the sender's own proposal. -/
def encodeVoteOwn : ByteString := [126]

/-- Parse a positive vote payload (64-byte tagless `< 125`, 65-byte tagged `125`, or fallback
`253 :: 20`). -/
def decodeVoteSome : ByteString → Option ConsensusVal
  | [] => none
  | 253 :: 20 :: q => ConsensusValSerial.decode q
  | b :: q =>
    if b = 125 && q.length == 64 then ConsensusValSerial.decode (unrankFrame q)
    else if b.toNat < 125 && q.length == 63 then ConsensusValSerial.decode (unrankFrame (b :: q))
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

/-- Combinadic modulus for 1-late-value `encodeHintRow` from sender `src` (`6*17=102`, `13*8=104`,
`14*7=98`, `15*7=105 ≤ 106`). -/
def hintRow1Mod (src : ℕ) : ℕ :=
  if src = 0 then 17
  else if src = 1 then 8
  else if src = 2 || src = 3 || src = 6 then 7
  else 0

/-- Combinadic modulus for 2+-late-value `encodeHintRow` from sender `src` (`6*14=84`, `13*6=78`,
`14*6=84`, `15*5=75 ≤ 84`). -/
def hintRow2Mod (src : ℕ) : ℕ :=
  if src = 0 then 14
  else if src = 1 || src = 6 then 6
  else if src = 2 || src = 3 then 5
  else 0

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

/-- Map `code ∈ 0..104` (`1` late value, `62 ≤ q.length ≤ 63`) to its 1-byte opcode `127..231`. -/
def packHintRow1Tag (code : ℕ) : UInt8 :=
  (127 + code).toUInt8

/-- Inverse of `packHintRow1Tag`, returning `some code` with `code < 105` or `none`. -/
def unpackHintRow1Tag (b : UInt8) : Option ℕ :=
  let n := b.toNat
  if decide (127 ≤ n) && decide (n < 232) then some (n - 127)
  else none

/-- Map `code ∈ 0..83` (`2+` late values, `124 ≤ q.length`) to its 1-byte opcode
(`0..41 → 42..83`, `42..83 → 190..231`), keeping `0..41`, `84..126`, and `127..189` untouched. -/
def packHintRow2Tag (code : ℕ) : UInt8 :=
  if code < 42 then (42 + code).toUInt8
  else (148 + code).toUInt8

/-- Inverse of `packHintRow2Tag`, returning `some code` with `code < 84` or `none`. -/
def unpackHintRow2Tag (b : UInt8) : Option ℕ :=
  let n := b.toNat
  if decide (42 ≤ n) && decide (n < 84) then some (n - 42)
  else if decide (190 ≤ n) && decide (n < 232) then some (n - 148)
  else none

/-- The leading word in the representation used for combinadic coding. -/
def valHead16 (e : ByteString) : ℕ := valHead16Of e

/-- Insert `x` into a list ordered non-decreasingly by `valHead16`. -/
def insertByHead16 (x : ConsensusVal) : List ConsensusVal → List ConsensusVal
  | [] => [x]
  | y :: ys =>
    if valHead16 (ConsensusValSerial.encode x) ≤ valHead16 (ConsensusValSerial.encode y) then
      x :: y :: ys
    else y :: insertByHead16 x ys

/-- Insertion sort by the 16-bit rank `valHead16`. -/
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
ranks and concatenating their 62-byte tails (requiring zero explicit count or length bytes). -/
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

/-- Width in bytes of the compact row fingerprint. -/
def prefWidth : ℕ := 2

/-- A two-byte row filter includes the original leading word as well as
the tail. The sum distinguishes changes at either end. The rank uses a
difference. Matching this filter is only useful alongside full reports. -/
def valPrefixOf (e : ByteString) : ByteString :=
  match e with
  | a :: b :: tail =>
    let h := (a.toNat * 256 + b.toNat + foldWords16 0 tail) % 65536
    putWord16 h []
  | _ => e.take prefWidth

/-- Compact `prefWidth`-byte digest of a consensus value. -/
def valPrefix (v : ConsensusVal) : ByteString :=
  valPrefixOf (ConsensusValSerial.encode v)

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
- `RowBody.full l`: uses a 3-way quorum tag (`127..189`) plus mod-3 combinadic 16-bit rank
  packing when `b.1` is a canonical 5-of-7 quorum and `l` is combinadic-eligible (with 1-byte
  `72 B`-wire empty stub when `0 ∉ b.1` and `6 ∈ b.1`), a stub tag `253 :: 9` when `l` is empty,
  or general fallback `253 :: 10` / `253 :: 11`.
- `RowBody.pref ps`: uses `253 :: 4` (bitmask quorum) or `253 :: 16` (general quorum) plus
  `encodePrefixes ps`. -/
def encodeRow (b : Row) : ByteString :=
  match b.2 with
  | .full l =>
    match packQuorum5 b.1, encodeComb16Vals3 l with
    | some idx, some (rem, payload) =>
      let tail := rowCombTail b.1 l payload
      if !(decide (62 ≤ tail.length) && decide (tail.length ≤ 63)) then
        (127 + idx * 3 + rem).toUInt8 :: tail
      else if nodesOfMask (maskOfNodes b.1) == b.1 then
        if l.isEmpty then 253 :: 9 :: encodeNat (maskOfNodes b.1)
        else 253 :: 10 :: (encodeNat (maskOfNodes b.1) ++ encodeRowValues l)
      else 253 :: 11 :: (encodeNat b.1.length ++ (encodeNats b.1 ++ encodeRowValues l))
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
    else if decide (127 ≤ tag.toNat) && decide (tag.toNat < 190) &&
        !(decide (62 ≤ p.length) && decide (p.length ≤ 63)) && decide (5 ≤ n) then
      let off := tag.toNat - 127
      (decodeComb16Vals3 (off % 3) p).map fun v => (unpackQuorum5 (off / 3), .full v)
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

/-- Map a combinadic remainder `rem` (`< 6` for 1-value chunks, `< 27` for multi-value chunks) for
final chunk `idx = 2` to its 1-byte unallocated opcode (`244..246`, `254..255`, `126`, `105..125`). -/
def packHint2Tag (rem : ℕ) : UInt8 :=
  if rem < 3 then (244 + rem).toUInt8
  else if rem < 5 then (251 + rem).toUInt8
  else if rem = 5 then 126
  else (99 + rem).toUInt8

/-- Map a combinadic remainder `rem < 4` for multi-value final chunk `idx = 1` (`124 ≤ q.length`)
to its 1-byte unallocated opcode (`245..246`, `254..255`). -/
def packHint1FinTag (rem : ℕ) : UInt8 :=
  if rem < 2 then (245 + rem).toUInt8
  else (252 + rem).toUInt8

/-- Map a combinadic remainder `rem < 14` for multi-value non-final chunk `idx = 1`
(`124 ≤ q.length`) to its 1-byte opcode (`238..244` for `0..6`, `120..126` for `7..13`). -/
def packHint1Tag (rem : ℕ) : UInt8 :=
  if rem < 7 then (238 + rem).toUInt8
  else (113 + rem).toUInt8

/-- The payload carrying early candidate values `vals` for chunk index `idx`.
Uses length-multiplexed high-modulus combinadic 16-bit rank packing (`62..123` B for 1-value chunks
vs `124+` B for multi-value chunks): mod-6 on non-final chunk `0` (`232..237`), mod-4 (`1` value,
`!isFinal`: `238..241`) / mod-2 (`1` value, `isFinal`: `242..243`) / mod-7 (`2+` values, `!isFinal`:
`238..244`) / mod-4 (`2+` values, `isFinal`: `245..246, 254..255`) on chunk `1`, and mod-6 (`1` value:
`244..246, 254..255, 126`) / mod-43 (`2+` values: `84..126`) on final chunk `2` (`isFinal = true`);
falls back to `249`/`250 :: encodeHintBody idx vals` otherwise. -/
def encodeHint (isFinal : Bool) (idx : ℕ) (vals : List ConsensusVal) : ByteString :=
  match vals with
  | v :: [] =>
    if decide (idx = 2) && isFinal then
      match encodeComb16ValsM 6 [v] with
      | some (rem, payload) =>
        if decide (rem < 6) && decide (62 ≤ payload.length) && decide (payload.length < 124) then
          packHint2Tag rem :: payload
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
      let m := if isFinal then 2 else 4
      match encodeComb16ValsM m [v] with
      | some (rem, payload) =>
        if decide (rem < m) && decide (62 ≤ payload.length) && decide (payload.length < 124) then
          let base := if isFinal then 242 else 238
          (base + rem).toUInt8 :: payload
        else if isFinal then 250 :: encodeHintBody idx vals else 249 :: encodeHintBody idx vals
      | none => if isFinal then 250 :: encodeHintBody idx vals else 249 :: encodeHintBody idx vals
    else
      if isFinal then 250 :: encodeHintBody idx vals else 249 :: encodeHintBody idx vals
  | v :: w :: rest =>
    if decide (idx = 2) && isFinal then
      match encodeComb16ValsM 36 (v :: w :: rest) with
      | some (rem, payload) =>
        if decide (rem < 36) && decide (124 ≤ payload.length) then
          (84 + rem).toUInt8 :: payload
        else 250 :: encodeHintBody idx vals
      | none => 250 :: encodeHintBody idx vals
    else if decide (idx = 0) && !isFinal then
      match encodeComb16ValsM 6 (v :: w :: rest) with
      | some (rem, payload) =>
        if decide (rem < 6) && decide (124 ≤ payload.length) then
          (232 + rem).toUInt8 :: payload
        else 249 :: encodeHintBody idx vals
      | none => 249 :: encodeHintBody idx vals
    else if idx = 1 then
      let m := if isFinal then 4 else 14
      match encodeComb16ValsM m (v :: w :: rest) with
      | some (rem, payload) =>
        if decide (rem < m) && decide (124 ≤ payload.length) then
          let tag := if isFinal then packHint1FinTag rem else packHint1Tag rem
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
    if !q.isEmpty && decide (232 ≤ b.toNat) && decide (b.toNat < 238) then
      (decodeComb16ValsM 6 (b.toNat - 232) q).map fun v => (false, 0, v)
    else if decide (62 ≤ q.length) && decide (q.length < 124) then
      if decide (238 ≤ b.toNat) && decide (b.toNat < 242) then
        (decodeComb16ValsM 4 (b.toNat - 238) q).map fun v => (false, 1, v)
      else if decide (242 ≤ b.toNat) && decide (b.toNat < 244) then
        (decodeComb16ValsM 2 (b.toNat - 242) q).map fun v => (true, 1, v)
      else if (decide (244 ≤ b.toNat) && decide (b.toNat < 247)) || b == 254 || b == 255 || b == 126 then
        let rem := if b == 126 then 5 else if b == 254 then 3 else if b == 255 then 4 else b.toNat - 244
        (decodeComb16ValsM 6 rem q).map fun v => (true, 2, v)
      else none
    else if decide (124 ≤ q.length) then
      if decide (84 ≤ b.toNat) && decide (b.toNat < 120) then
        (decodeComb16ValsM 36 (b.toNat - 84) q).map fun v => (true, 2, v)
      else if (decide (238 ≤ b.toNat) && decide (b.toNat < 245)) ||
          (decide (120 ≤ b.toNat) && decide (b.toNat < 127)) then
        let rem := if b.toNat < 127 then b.toNat - 113 else b.toNat - 238
        (decodeComb16ValsM 14 rem q).map fun v => (false, 1, v)
      else if (decide (245 ≤ b.toNat) && decide (b.toNat < 247)) || b == 254 || b == 255 then
        let rem := if b == 254 then 2 else if b == 255 then 3 else b.toNat - 245
        (decodeComb16ValsM 4 rem q).map fun v => (true, 1, v)
      else none
    else none
  | [] => none

/-- The payload casting a hint-backed row `(S, body)` from sender `src` referencing its early
candidate values (or final frozen early candidate list when `isFinal = true`):
- 1-byte `83..103` (`isFinal`, `.full []`) and `104..124` (`isFinal`, `.pref []`)
- sender-relative high-modulus combinadic packing via `packHintRow1Tag` (`63..64` B for 1 late value
  with `r < 256 * hintRow1Mod src`, falling back to `65` B mod-3 `42..104`) and `packHintRow2Tag`
  (`125+` B for `2+` late values)
- 2-byte `[idx, c]` (`.full []`), 66-byte `idx :: c :: e` (`.full [v]`), and
  `(2 + |comb16|)`-byte `idx :: c :: payload` (`.full late`, `late.length ≥ 2`, `65 ≤ payload.length`)
- `(1 + 2*k)`-byte `(104 + idx) :: ps.flatMap id` (`isFinal`, `.pref ps`, `k ≤ 20`) and
  `(2 + 2*k)`-byte `(21 + idx) :: c :: ps.flatMap id` (`.pref ps`) for `idx < 21`
- fallback `253 :: 18` (`.full`) and `253 :: 21` (`.pref`). -/
def encodeHintRow (src : ℕ) (S : List ℕ) (c : ℕ) (isFinal : Bool) (body : RowBody) : ByteString :=
  match body with
  | .full late =>
    match packQuorum5 S, isFinal, late with
    | some idx, true, [] => [(83 + idx).toUInt8]
    | some idx, true, [v] =>
      let m1 := hintRow1Mod src
      match packQuorumFull7 src S, encodeComb16ValsM m1 [v] with
      | some k, some (rem, payload) =>
        if decide (0 < m1) && decide (rem < m1) && decide (k * m1 + rem < 105) &&
            decide (62 ≤ payload.length) && decide (payload.length ≤ 63) then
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
    | some idx, true, v :: w :: rest =>
      let m2 := hintRow2Mod src
      match packQuorumFull7 src S, encodeComb16ValsM m2 (v :: w :: rest) with
      | some k, some (rem, payload) =>
        if decide (0 < m2) && decide (rem < m2) && decide (k * m2 + rem < 84) &&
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
      if ps.all (fun p => p.length == prefWidth) && decide (ps.length ≤ 20) then
        (104 + idx).toUInt8 :: ps.flatMap id
      else if c < 256 && (ps.all (fun p => p.length == prefWidth) && decide ((ps.flatMap id).length ≠ 62)) then
        (21 + idx).toUInt8 :: c.toUInt8 :: ps.flatMap id
      else 253 :: 21 :: (encodeNat (maskOfNodes S) ++ (encodeNat c ++ encodePrefixes ps))
    | some idx, false, ps =>
      if c < 256 && (ps.all (fun p => p.length == prefWidth) && decide ((ps.flatMap id).length ≠ 62)) then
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
    if decide (b0.toNat < 21) && decide (5 ≤ n) then
      some (unpackQuorum5 b0.toNat, some b1.toNat, .full [])
    else if decide (21 ≤ b0.toNat) && decide (b0.toNat < 42) && decide (5 ≤ n) then
      some (unpackQuorum5 (b0.toNat - 21), some b1.toNat, .pref [])
    else none
  | b0 :: b1 :: e =>
    let q := b1 :: e
    let m1 := hintRow1Mod src
    let m2 := hintRow2Mod src
    if decide (b0.toNat < 21) && e.length == 64 && decide (5 ≤ n) then
      (ConsensusValSerial.decode e).map fun v => (unpackQuorum5 b0.toNat, some b1.toNat, .full [v])
    else if decide (b0.toNat < 21) && decide (65 ≤ e.length) && decide (5 ≤ n) then
      (decodeComb16Vals e).map fun l => (unpackQuorum5 b0.toNat, some b1.toNat, .full l)
    else if decide (21 ≤ b0.toNat) && decide (b0.toNat < 42) && (decide (e.length % prefWidth = 0) && decide (e.length ≠ 62)) &&
        decide (5 ≤ n) then
      some (unpackQuorum5 (b0.toNat - 21), some b1.toNat,
        .pref (splitFixed prefWidth (e.length / prefWidth) e))
    else if decide (62 ≤ q.length) && decide (q.length ≤ 63) && decide (0 < m1) && decide (5 ≤ n) then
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
    else none
  | _ => none

/-- Use a bounded traversal of the key. Partial references occupy at most
17 bytes. Regardless of key length, the sender checks the exact reference
that the recipient will read before sending a vote. -/
def hintKeyBytes (k : ℕ) : ByteString := natToBytes256 k

def transmittedKey (k : ℕ) : ℕ :=
  if k < 80 then k else bytes256ToNat (hintKeyBytes k)

/-- Short votes index an exact hint. Longer votes also carry the
remaining bytes needed to complete a partial hint. -/
def encodeHintVote (k : ℕ) : ByteString :=
  if k < 80 then [k.toUInt8] else 253 :: 19 :: hintKeyBytes k

def decodeHintVote : ByteString → Option ℕ
  | [b] => if b.toNat < 80 then some b.toNat else none
  | 253 :: 19 :: q => some (bytes256ToNat q)
  | _ => none

/-- The suffix has a fixed decoded length even when its trailing bytes
were zero and did not appear in the long key. -/
def hintSuffix : ℕ → ℕ → ByteString
  | 0, _ => []
  | n+1, k => (k % 256).toUInt8 :: hintSuffix n (k / 256)

def hintSlot (k : ℕ) : ℕ :=
  if k < 80 then k else if k % 256 < 160 then k % 256 - 80 else k % 256 - 160

/-- The last 16 bytes of each of three consecutive frames give a
second 48-byte prefix. The order is the order of the authenticated
stream. The transformed head word is inverted after joining the pieces. -/
def joinedPrefix (a b c : ConsensusVal) : ByteString :=
  let part := fun v => ((rankFrame (ConsensusValSerial.encode v)).drop 48).take 16
  part a ++ part b ++ part c

/-- A short key addresses a full value. A partial one names either a
48-byte frame prefix in a single entry or three 16-byte fragments. -/
def hintVoteAt (L : List ConsensusVal) (k : ℕ) : Option ConsensusVal :=
  if k % 256 < 160 then
    (L[hintSlot k]?).bind fun w =>
      if k < 80 then some w
      else
        let part := (rankFrame (ConsensusValSerial.encode w)).take 48
        ConsensusValSerial.decode (unrankFrame (part ++ hintSuffix 16 (k / 256)))
  else
    (L[hintSlot k + 2]?).bind fun c =>
      (L[hintSlot k + 1]?).bind fun b =>
        (L[hintSlot k]?).bind fun a =>
          ConsensusValSerial.decode
            (unrankFrame (joinedPrefix a b c ++ hintSuffix 16 (k / 256)))

/-- The index of the first value of `l` that is `v`. -/
def hintIndex (v : ConsensusVal) : List ConsensusVal → Option ℕ
  | [] => none
  | w :: l =>
    if bytesEqual (ConsensusValSerial.encode w) (ConsensusValSerial.encode v) then some 0
    else (hintIndex v l).map fun k => k + 1

/-- Try both positions in the stream at each slot. A direct prefix
uses low byte 80 through 159. Three fragments use 160 through 239.
The remaining bytes are always the suffix of the original ranked frame. -/
def partialHintKey (front back : ByteString) : ℕ → List ConsensusVal → Option ℕ
  | _, [] => none
  | i, w :: rest =>
    if 80 ≤ i then none
    else if bytesEqual ((rankFrame (ConsensusValSerial.encode w)).take 48) front then
      some (bytes256ToNat ((80 + i).toUInt8 :: back))
    else
      let aligned := match rest with
        | b :: c :: _ => bytesEqual (joinedPrefix w b c) front
        | _ => false
      if aligned then some (bytes256ToNat ((160 + i).toUInt8 :: back))
      else partialHintKey front back (i + 1) rest

def proposedHintKey (v : ConsensusVal) (L : List ConsensusVal) : Option ℕ :=
  match hintIndex v L with
  | some k => if k < 80 then some k else none
  | none =>
    let frame := rankFrame (ConsensusValSerial.encode v)
    if frame.length = 64 then partialHintKey (frame.take 48) (frame.drop 48) 0 L else none

/-- Check the full result at the sender, including on an application
codec that cannot represent an arbitrary combination of two halves. -/
def checkedHintKey (v : ConsensusVal) (L : List ConsensusVal) : Option ℕ :=
  match proposedHintKey v L with
  | none => none
  | some k =>
    match hintVoteAt L (transmittedKey k) with
    | none => none
    | some w =>
      if bytesEqual (ConsensusValSerial.encode w) (ConsensusValSerial.encode v)
      then some k else none

/-- The 0-byte payload acknowledging a commit for the sender's Hop-2 row quorum or voted value. -/
def encodeRowAck : ByteString := []

/-- The first reserve can vote for its own advertisement using the empty payload. -/
def isZeroVoteOwn (nid : ℕ) : Bool := nid == 1

/-- A reserved empty packet from either late reporter carries the
fixed roster omitting the two earliest leaders. Keep the two row shapes
distinct even when they share the same roster. -/
def zeroRow (nid : ℕ) : Row :=
  if nid = 5 then ([2, 3, 4, 5, 6], .pref []) else ([2, 3, 4, 5, 6], .full [])

/-- The authenticated identity selects the shape of the empty report. -/
def isZeroStubRow (nid : ℕ) : Bool := nid == 6

/-- Check the shape before eliding any body. The sender must also have
the separate reservation for an empty packet. -/
def isZeroRow (nid : ℕ) (r : Row) : Bool :=
  match r.2 with
  | .pref ps => decide (nid = 5) && decide (r.1 = [2, 3, 4, 5, 6]) && ps.isEmpty
  | .full vs => decide (nid ≠ 5) && decide (r.1 = [2, 3, 4, 5, 6]) && vs.isEmpty

/-- Use a one-byte tag unless the empty packet is reserved for this own vote. -/
def encodeVoteOwnFor (nid : ℕ) : ByteString :=
  if isZeroVoteOwn nid then [] else encodeVoteOwn

/-- Whether payload `p` from sender `src` is a compact own-proposal positive vote (`[126]` from
any sender, or `[]` from an `isZeroVoteOwn` sender). -/
def isVoteOwn (src : ℕ) (p : ByteString) : Bool :=
  (p == encodeVoteOwn) || (isZeroVoteOwn src && p.isEmpty)

/-- No empty payload is reserved for pre-nominations. -/
def isZeroPreNom (_nid : ℕ) : Bool := false

/-- Keep acknowledgments distinct from every reserved empty packet. -/
def encodeRowAckFor (nid : ℕ) : ByteString :=
  if isZeroPreNom nid || isZeroVoteOwn nid || isZeroStubRow nid then [80] else []

/-- Whether payload `p` from sender `src` is a compact row-ack (`[80]` from any sender, or `[]`
from any sender other than `isZeroPreNom`, `isZeroVoteOwn`, and `isZeroStubRow` senders). -/
def isRowAck (src : ℕ) (p : ByteString) : Bool :=
  (p == [80]) || (!isZeroPreNom src && !isZeroVoteOwn src && !isZeroStubRow src && p.isEmpty)

/-- Payload for the disabled pre-nomination shortcut. -/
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

/-- Record the row of `src`, unless one is recorded already; if a compact ack from `src` arrived
earlier, resolve it immediately into `ackMsgs`. -/
def Group.recvRow (src : ℕ) (b : Row) (G : Group) : Group :=
  if inNats src (G.rowMsgs.map Prod.fst) then G
  else
    let G1 := { G with rowMsgs := G.rowMsgs ++ [(src, b)] }
    if inNats src G1.rowAckMsgs then G1.recvAck src b.1 else G1

/-- Record a compact commit ack from `src`, resolving it immediately into `ackMsgs` if `src`'s row is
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

def Fast.dupInSenders (F : Fast) : List ℕ :=
  F.dupInputs.map Prod.fst

/-- Snapshot the order of distinct advertisements when a previously
expedited sender is heard again. -/
def Fast.repeatStamp (src : ℕ) (v : ConsensusVal) (F : Fast) : Option (ℕ × ConsensusVal) :=
  if inNats src F.wt2Senders then some (F.inMsgs.length, v) else none

/-- Record the input of `src`, unless one is recorded already; if an own-input-omitted row or
own-proposal vote from `src` arrived earlier, resolve it immediately. -/
def Fast.recvInput (src : ℕ) (v : ConsensusVal) (F : Fast) : Fast :=
  if inNats src (F.inMsgs.map Prod.fst) then
    if inNats src F.dupInSenders then F
    else { F with dupInputs := F.dupInputs ++ [(src, F.repeatStamp src v)] }
  else
    let G :=
      match F.grp.ownRowMsgs.find? fun m => decide (m.1 = src) with
      | some (_, b) => F.grp.recvRow src (b.1, .full (v :: b.2))
      | none => F.grp
    let F1 := { F with inMsgs := F.inMsgs ++ [(src, v)], grp := G }
    if inNats src F1.voteOwnMsgs then F1.recvVote src (some v) else F1

/-- Record the fallback tag and discard any timing sample for that
sender on an expedited reception. Repeated expedited inputs cannot
measure the progress of a regular broadcast. -/
def Fast.recvInputTag (src : ℕ) (isFb : Bool) (v : ConsensusVal) (F : Fast) : Fast :=
  let F1 := F.recvInput src v
  if isFb then
    { F1 with
      wt2Senders := if inNats src F1.wt2Senders then F1.wt2Senders else F1.wt2Senders ++ [src]
      dupInputs := F1.dupInputs.map fun m => if m.1 == src then (src, none) else m }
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
        | .pref lateP => RowBody.pref (e.2.map ConsensusValSerial.encode ++ lateP)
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

/-- Resolve the reference `k` using a hint prefix authenticated by `src`. A
vote that cannot be resolved is dropped: its sender sends it again in full later. -/
def Fast.recvHintVote (src k : ℕ) (F : Fast) : Fast :=
  match F.hintMsgs.findSome? fun e => if e.1 = src then hintVoteAt e.2 k else none with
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
        { F.recvVote src none with grp := F.grp.recvRow src (zeroRow src) }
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
def bytesLt : ByteString → ByteString → Bool
  | _, [] => false
  | [], _ :: _ => true
  | a :: s, b :: u =>
    if a.toNat < b.toNat then true else if b.toNat < a.toNat then false else bytesLt s u

/-- Select by rank, breaking ties on the entire original encoding. -/
def rankLt (a b : ByteString) : Bool :=
  let x := valHead16Of a
  let y := valHead16Of b
  if x < y then true else if y < x then false else bytesLt a b

/-- The smallest of the values `l`. -/
def minVal : List ConsensusVal → Option ConsensusVal
  | [] => none
  | v :: l =>
    match minVal l with
    | none => some v
    | some w => if rankLt (ConsensusValSerial.encode w) (ConsensusValSerial.encode v) then some w else some v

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

/-- Give the pre-nominating sender two more validation steps to drain
its last hint before it pre-announces a candidate. The compact reporters
use two chunks. The other full senders finalize at 27 or 28. -/
def hintC3 (nid n : ℕ) : ℕ :=
  if n = 7 then
    if nid = 4 then 20
    else if nid = 5 then 23
    else if nid = 3 then 26
    else if nid = 2 then 27
    else 28
  else 3 * n

/-- Prefer later recipients for compact rows. -/
def prefPrio (nid n : ℕ) : ℕ :=
  if n = 7 then n - nid else hintC3 nid n

/-- In a seven-member roster the final member has first priority
for a short row. If it is absent, participant 2 takes this role
when present. The prefix uses a separate priority below. -/
def reporterPrio (nid n : ℕ) (stub : Bool) : ℕ :=
  if n == 7 && stub && nid == 2 then 1 else prefPrio nid n

/-- When both backup leaders are in the remaining roster, participant
2 sends the compact prefix. Otherwise use the priority order, breaking
ties by highest ID for the short row and lowest ID for the prefix. -/
def minHintNode (n : ℕ) (tieHi : Bool) : List ℕ → ℕ
  | [] => 0
  | x :: xs =>
    if n = 7 ∧ tieHi = false ∧ 1 ∈ x :: xs ∧ 2 ∈ x :: xs then 2
    else
      xs.foldl (fun best j =>
        let cj := reporterPrio j n tieHi
        let cb := reporterPrio best n tieHi
        if cj < cb || (tieHi && cj == cb) then j else best) x

/-- The designated short reporter sends one immutable row. Its named
group identifies the possible alternative groups. -/
def flexibleSender : ℕ := 6

/-- The two reporter roles have disjoint sets of candidate rosters.
The reporter must itself belong to any group it supports. -/
def reporterFor (S : List ℕ) : ℕ :=
  if inNats flexibleSender S then flexibleSender else 1

/-- Enumerate five-member rosters containing the reporter. Compatibility
with the authenticated source row is checked separately. -/
def ekrCands (j : ℕ) : List (List ℕ) :=
  let peers := participants.filter fun k => participants.length == 7 && k != j
  let pairs := peers.flatMap fun a =>
    (peers.filter fun b => decide (a < b)).map fun b => (a, b)
  pairs.map fun p => participants.filter fun k => k != p.1 && k != p.2

/-- Non-stub members of `S` (`f + 2` members in `StandardConfig f`, guaranteeing at least two
honest non-stub row senders whenever `1 ≤ f`). For `(f + 3)`-member quorums drops the member with
minimum `prefPrio` (tie-breaking by highest ID). -/
def rowKeep (S : List ℕ) : List ℕ :=
  let c := canonNodes S
  if c.length = fullRowSize + 1 && 2 < c.length then
    c.erase (minHintNode participants.length true c)
  else
    c.drop (c.length - fullRowSize)

/-- Only the designated reporter can offer another roster. Its
report cannot replace a value or a prefix required by the candidate. -/
def isEkrStub (j : ℕ) (S : List ℕ) : Bool :=
  decide (j = reporterFor S) && decide (j ∉ rowKeep S) &&
    decide (S ∈ ekrCands j) && decide (j ∈ S)

/-- A roster omitting the primary and the backup offers other groups
without the primary. A roster omitting the primary and reserve offers
groups retaining every member beyond the three leading roles. Otherwise
the second omitted member is kept out of every alternative. -/
def rosterFamily (j : ℕ) (U : List ℕ) : List (List ℕ) :=
  let omitted := (participants.filter fun k => k != 0 && !inNats k U).head?
  match omitted with
  | none => []
  | some x =>
    (ekrCands j).filter fun S =>
      if x == 1 then !inNats 0 S
      else if x == 2 then (participants.filter fun k => decide (2 < k)).all fun k => inNats k S
      else !inNats x S

/-- Both the original and candidate roster must belong to the family
selected by the authenticated row. Check the intersection of every
pair after removing the short reporter. -/
def supportsRoster (j : ℕ) (U S : List ℕ) : Bool :=
  let family := rosterFamily j U
  decide (U ∈ family) && decide (S ∈ family) &&
    family.all fun X => family.all fun Y =>
      isWeakQuorumB (((canonNodes X).filter fun k => inNats k (canonNodes Y)).erase j)

/-- Collect potential senders before looking for a commit. -/
def Group.flexibleStubs (G : Group) : List ℕ :=
  (G.rowMsgs.filter fun m => isEkrStub m.1 m.2.1).map Prod.fst

/-- Count a flexible row for S only when the sender's explicitly
named roster admits S in the same checked family. -/
def Group.supportingStubs (G : Group) (S : List ℕ) : List ℕ :=
  (G.rowMsgs.filter fun m =>
    isEkrStub m.1 m.2.1 && supportsRoster m.1 m.2.1 S).map Prod.fst

/-- Full-value members of `rowKeep S` (`f + 1` members in `StandardConfig f`, guaranteeing at least
one honest full sender). When `rowKeep S` has `fullStateSize + 1` members, assigns the compact
prefix role (`rowKeep \ rowFull`) to the member with lowest `prefPrio` (tie-breaking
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
  sortByHead16 (votes.filter fun w => !rankLt e (ConsensusValSerial.encode w))

/-- Encoded filtered candidate values carried by a prefix-row sender (`castRow` filters exact
hint-covered encodings and projects only unhinted late entries via `valPrefixOf`). -/
def prefValues (v : ConsensusVal) (votes : List ConsensusVal) : List ByteString :=
  let e := ConsensusValSerial.encode v
  (votes.filter fun w => !rankLt e (ConsensusValSerial.encode w)).map ConsensusValSerial.encode

/-- These reports can refer to previously checked hints alone.
A report with no values is still subject to the group and origin checks. -/
def reserveReport (nid : ℕ) (S : List ℕ) : Bool :=
  participants.length == 7 &&
    ((nid == 1 && (S == [1, 2, 3, 4, 6] || S == [1, 3, 4, 5, 6] ||
        S == [1, 2, 4, 5, 6] || S == [1, 2, 3, 5, 6])) ||
     (nid == 2 && (S == [2, 3, 4, 5, 6] || S == [0, 2, 4, 5, 6] ||
        S == [0, 2, 3, 5, 6] || S == [0, 2, 3, 4, 6])) ||
     (nid == 3 && (S == [0, 2, 3, 4, 6] || S == [0, 1, 3, 5, 6] ||
        S == [0, 2, 3, 5, 6] || S == [0, 1, 2, 3, 6] ||
        S == [1, 2, 3, 4, 5] || S == [1, 3, 4, 5, 6] ||
        S == [1, 2, 3, 5, 6] || S == [1, 2, 3, 4, 6])))

/-- Row body emitted by `nid` for group `S` and threshold `v` (outside the `OwnRow` fast path). -/
def rowBody (nid : ℕ) (S : List ℕ) (v : ConsensusVal) (votes : List ConsensusVal) : RowBody :=
  if inNats nid (rowFull S) then
    .full (if reserveReport nid S then [] else rowValues v votes)
  else if inNats nid (rowKeep S) then
    -- Use an unrestricted filter at either early prefix reporter
    -- or with the primary present. Other groups include all valid candidates.
    .pref (if participants.length == 7 then
      (if inNats 0 S || nid == 2 || nid == 5 then [] else votes.map ConsensusValSerial.encode)
      else prefValues v votes)
  else .full []

/-- Only these senders can include a packed reference outside their own valid votes. -/
def hint48Sender (nid : ℕ) : Bool :=
  nid == 1 || nid == 5

/-- Cast the row `r`, sent as `dflt`. Members of `rowFull` and `rowKeep \ rowFull` that have
sent early hints may refer to them after checking any full-row values. They can use a
1-byte final tag when `F.hintFinalSent = true` and no late values remain. -/
def Fast.castRow (nid : ℕ) (votes : List ConsensusVal) (r : Row) (dflt : ByteString) (F : Fast) : Fast × List ByteString :=
  if isZeroStubRow nid && decide (5 ≤ participants.length) && isZeroRow nid r && !F.rowResent then
    ({ F with vote := some none, grp := { F.grp with row := some r } }, [[]])
  else
    match r.2 with
    | .full L =>
      if inNats nid (rowFull r.1) && !F.hintOut.isEmpty && (nodesOfMask (maskOfNodes r.1) == r.1) &&
          !F.rowResent && (decide (hint48Sender nid ≠ true) || F.hintOut.all (isValid votes)) then
        let late := L.filter fun w => !isValid F.hintOut w
        let isFinal := F.hintFinalSent
        ({ F with vote := some none, grp := { F.grp with row := some (r.1, .full (F.hintOut ++ late)) } },
          [encodeHintRow nid r.1 F.hintOut.length isFinal (.full late)])
      else ({ F with vote := some none, grp := { F.grp with row := some r } }, [dflt])
    | .pref P =>
      if inNats nid (rowKeep r.1) && !inNats nid (rowFull r.1) && !F.hintOut.isEmpty &&
          (nodesOfMask (maskOfNodes r.1) == r.1) && !F.rowResent then
        let lateP :=
          (P.filter fun ev => !F.hintOut.any fun w => bytesEqual (ConsensusValSerial.encode w) ev).map
            valPrefixOf
        let isFinal := F.hintFinalSent
        ({ F with vote := some none,
                  grp := { F.grp with row := some (r.1, .pref (F.hintOut.map ConsensusValSerial.encode ++ lateP)) } },
          [encodeHintRow nid r.1 F.hintOut.length isFinal (.pref lateP)])
      else ({ F with vote := some none, grp := { F.grp with row := some r } }, [dflt])

/-- Number of sends after which a node that has voted for a value sends its vote again in full, unless
it has done so on the fallback path before. -/
def voteResendDelay : ℕ := 128

/-- The first value-bearing packet can refer to an exact hint, even
if an earlier packet carried only a symbol. After sending the recovery
state, keep using the complete encoding. -/
def Fast.revealVote (v : ConsensusVal) (F : Fast) : ByteString :=
  if F.rowResent then encodeVote (some v)
  else
    match checkedHintKey v F.hintOut with
    | some k => encodeHintVote k
    | none => encodeVote (some v)

/-- Ordinary votes use references only on the first send. The periodic
resend and recovery disclosure are always complete. -/
def Fast.voteMsg (v : ConsensusVal) (F : Fast) : ByteString :=
  if F.voteTicks = 0 then F.revealVote v else encodeVote (some v)

/-! ### Pacing the first vote

A broadcast spends time both at its source and on the uplink. A sender may reach a
given receiver earlier when it omits some recipients. Estimate how far the uplinks
have progressed from the *order* of the advertisements received so far. No clock,
choice of a faulty set or tie-breaking rule is needed. These estimates only schedule
reports. An inaccurate prediction can cost a fast decision, but cannot certify one.
-/

/-- Transmission costs of a paced advertisement in units of 20 ns. The release
offset common to all paced senders cancels. A copy costs 80 ns per byte including
71 bytes of framing, a tag and a 64-byte value. -/
structure InputPace where
  release : ℕ
  width : ℕ
  copies : ℕ

def inputPace (src dst x : ℕ) : InputPace :=
  ⟨25 * crhDelayR16 src x, 4 * (136 + inputPadFor16 src x),
    if src < dst then dst else dst + 1⟩

def InputPace.finish (p : InputPace) (skip : ℕ) : ℕ :=
  p.release + (p.copies - skip) * p.width

omit [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [Byzantine.ConsensusCommittee] in
/-- Replacing an unknown rank by an upper bound gives an upper
bound on its modeled completion, even on a shortened broadcast. This is
about the estimated times alone. The network need not respect them. -/
theorem inputPace_finish_mono {x y : ℕ} (h : x ≤ y) (src dst skip : ℕ) :
    (inputPace src dst x).finish skip ≤ (inputPace src dst y).finish skip := by
  unfold InputPace.finish inputPace
  exact Nat.add_le_add (Nat.mul_le_mul_left 25 (crhDelayR16_mono h src))
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4
      (Nat.add_le_add (Nat.le_refl 136) (inputPadFor16_mono h src))))

/-- A missing bound denotes an infeasible prefix. Equal completion times allow
either order of delivery. -/
def InputPace.extend (p : InputPace) (skip : ℕ) (prev : Option ℕ) : Option ℕ :=
  prev.bind fun t =>
    let finishTime := p.finish skip
    if skip < p.copies ∧ t ≤ finishTime then some finishTime else none

def earlierTime (a b : Option ℕ) : Option ℕ :=
  match a, b with
  | some x, some y => some (min x y)
  | some x, none => some x
  | none, y => y

/-- A repeated paced frame may have skipped earlier recipients. Among
all possible nonempty portions of this broadcast, find the earliest
finish consistent with the preceding regular prefix. -/
def InputPace.align (p : InputPace) (t : ℕ) : Option ℕ :=
  (List.range p.copies).foldr (fun k best => earlierTime (p.extend k (some t)) best) none

section
omit [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [Byzantine.ConsensusCommittee]

private def finishesBy (a : Option ℕ) (u : ℕ) : Prop :=
  ∃ t, a = some t ∧ t ≤ u

private theorem earlierTime_by (a b : Option ℕ) (u : ℕ) :
    finishesBy (earlierTime a b) u ↔ finishesBy a u ∨ finishesBy b u := by
  cases a <;> cases b <;> simp [earlierTime, finishesBy]

private theorem align_list (p : InputPace) (t u : ℕ) (ks : List ℕ) :
    finishesBy (ks.foldr (fun k best => earlierTime (p.extend k (some t)) best) none) u ↔
      ∃ k ∈ ks, finishesBy (p.extend k (some t)) u := by
  induction ks with
  | nil => simp [finishesBy]
  | cons k ks ih =>
    rw [List.foldr_cons, earlierTime_by, ih]
    constructor
    · rintro (h | ⟨j, hj, h⟩)
      · exact ⟨k, List.mem_cons_self, h⟩
      · exact ⟨j, List.mem_cons_of_mem _ hj, h⟩
    · rintro ⟨j, hj, h⟩
      rcases List.mem_cons.mp hj with rfl | hj
      · exact Or.inl h
      · exact Or.inr ⟨j, hj, h⟩

/-- The aligned time is at most a cutoff exactly when some feasible
number of skipped recipients would meet that cutoff. This characterizes
the minimum, including the case of no feasible time. -/
theorem InputPace.align_spec (p : InputPace) (t u : ℕ) :
    (∃ v, p.align t = some v ∧ v ≤ u) ↔
      ∃ k, k < p.copies ∧ t ≤ p.finish k ∧ p.finish k ≤ u := by
  change finishesBy (p.align t) u ↔ _
  rw [InputPace.align, align_list]
  simp only [List.mem_range]
  apply exists_congr
  intro k
  change (k < p.copies ∧ ∃ v,
    (if k < p.copies ∧ t ≤ p.finish k then some (p.finish k) else none) = some v ∧ v ≤ u) ↔ _
  split <;> simp <;> omega

end

/-- Earliest end of a prefix with at most zero, one or two shortened broadcasts.
For a fixed number of skipped recipients, an earlier finish admits every suffix
that a later finish admits. Only the earliest finish in each class matters. -/
structure PaceBounds where
  regular : Option ℕ
  one : Option ℕ
  two : Option ℕ

def PaceBounds.step (gap : ℕ) (b : PaceBounds) (p : InputPace) : PaceBounds :=
  ⟨p.extend 0 b.regular,
   earlierTime (p.extend 0 b.one) (p.extend gap b.regular),
   earlierTime (p.extend 0 b.two) (p.extend gap b.one)⟩

/-- The same recipient subset omits the same number of recipients preceding
this receiver. Minimize over that number, retaining the full broadcast path. -/
def paceProgress (nid : ℕ) (ps : List InputPace) : Option ℕ :=
  (List.range (nid + 1)).foldl (fun best gap =>
    let bounds := ps.foldl (PaceBounds.step gap) ⟨some 0, some 0, some 0⟩
    earlierTime best bounds.two) none

def regularProgress (ps : List InputPace) : Option ℕ :=
  ps.foldl (fun t p => p.extend 0 t) (some 0)

section
omit [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [Byzantine.ConsensusCommittee]

/-- A schedule for a prefix, written most recent first. A regular frame
consumes no exception. A shortened frame uses the common gap and one
exception. All preceding frames must finish by the chosen finish. -/
def fitsPrefix (gap : ℕ) : List InputPace → ℕ → ℕ → Prop
  | [], _, _ => True
  | p :: prev, budget, cutoff =>
    (0 < p.copies ∧ p.finish 0 ≤ cutoff ∧ fitsPrefix gap prev budget (p.finish 0)) ∨
    (0 < budget ∧ gap < p.copies ∧ p.finish gap ≤ cutoff ∧
      fitsPrefix gap prev (budget - 1) (p.finish gap))

private theorem extend_by (p : InputPace) (k u : ℕ) (a : Option ℕ) :
    finishesBy (p.extend k a) u ↔
      k < p.copies ∧ p.finish k ≤ u ∧ finishesBy a (p.finish k) := by
  cases a with
  | none => simp [InputPace.extend, finishesBy]
  | some t =>
    change (∃ v, (if k < p.copies ∧ t ≤ p.finish k then some (p.finish k) else none) =
      some v ∧ v ≤ u) ↔ _
    split <;> simp [finishesBy] <;> omega

/-- Retaining the earliest time in each of the three columns loses no
feasible continuation, including when two frames finish simultaneously. -/
private theorem bounds_by (gap : ℕ) (rev : List InputPace) :
    let b := rev.reverse.foldl (PaceBounds.step gap) ⟨some 0, some 0, some 0⟩
    (∀ u, finishesBy b.regular u ↔ fitsPrefix gap rev 0 u) ∧
    (∀ u, finishesBy b.one u ↔ fitsPrefix gap rev 1 u) ∧
    (∀ u, finishesBy b.two u ↔ fitsPrefix gap rev 2 u) := by
  induction rev with
  | nil => simp [finishesBy, fitsPrefix]
  | cons p prev ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      PaceBounds.step, earlierTime_by, extend_by, h0, h1, h2, fitsPrefix]
    simp

private theorem progress_list (ps : List InputPace) (u : ℕ) (gaps : List ℕ) (a : Option ℕ) :
    finishesBy (gaps.foldl (fun best gap => earlierTime best
      (ps.foldl (PaceBounds.step gap) ⟨some 0, some 0, some 0⟩).two) a) u ↔
      finishesBy a u ∨ ∃ g ∈ gaps, fitsPrefix g ps.reverse 2 u := by
  induction gaps generalizing a with
  | nil => simp
  | cons g gs ih =>
    have hg := (bounds_by g ps.reverse).2.2 u
    rw [List.reverse_reverse] at hg
    rw [List.foldl_cons, ih, earlierTime_by, hg]
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left, or_assoc]

/-- The progress estimate is optimal for the stated ordering model. It
meets a cutoff exactly when there is a gap at most the receiver position
and an ordered schedule with at most two shortened transmissions. This
statement makes no synchrony assumption about the protocol. -/
theorem paceProgress_spec (nid : ℕ) (ps : List InputPace) (u : ℕ) :
    (∃ t, paceProgress nid ps = some t ∧ t ≤ u) ↔
      ∃ g, g ≤ nid ∧ fitsPrefix g ps.reverse 2 u := by
  change finishesBy (paceProgress nid ps) u ↔ _
  rw [paceProgress, progress_list]
  simp [finishesBy, List.mem_range, Nat.lt_succ_iff]

/-- For a fixed number of omitted recipients, record exactly which
kind of shortened senders we have seen. A sender below this receiver
uses one of the earlier positions and cannot itself be skipped by its
partner. The nominal copy count encodes the side of the receiver. -/
structure GroupBounds where
  normal : Option ℕ
  below : Option ℕ
  above : Option ℕ
  pair : Option ℕ

def groupStart : GroupBounds := ⟨some 0, none, none, none⟩

def useSlot (ok : Bool) (t : Option ℕ) : Option ℕ :=
  if ok then t else none

def groupStep (nid gap : ℕ) (b : GroupBounds) (p : InputPace) : GroupBounds :=
  let low := p.copies == nid
  let single := p.extend gap b.normal
  let fromBelow := useSlot (decide (gap + 1 + (if low then 1 else 0) ≤ nid)) b.below
  ⟨p.extend 0 b.normal,
   earlierTime (p.extend 0 b.below) (useSlot low single),
   earlierTime (p.extend 0 b.above) (useSlot (!low) single),
   earlierTime (p.extend 0 b.pair) (p.extend gap (earlierTime fromBelow b.above))⟩

/-- Feasibility of each exact case before a cutoff, checking the
observations backwards. Cases 0, 1, 2 and 3 denote no shortening,
one lower sender, one higher sender, and a completed pair. -/
def fitsGroup (nid gap : ℕ) : List InputPace → ℕ → ℕ → Prop
  | [], k, _ => k = 0
  | p :: prev, k, u =>
    (0 < p.copies ∧ p.finish 0 ≤ u ∧ fitsGroup nid gap prev k (p.finish 0)) ∨
    match k with
    | 1 => (p.copies == nid) = true ∧ gap < p.copies ∧ p.finish gap ≤ u ∧
          fitsGroup nid gap prev 0 (p.finish gap)
    | 2 => (!(p.copies == nid)) = true ∧ gap < p.copies ∧ p.finish gap ≤ u ∧
          fitsGroup nid gap prev 0 (p.finish gap)
    | 3 => gap < p.copies ∧ p.finish gap ≤ u ∧
          ((gap + 1 + (if p.copies == nid then 1 else 0) ≤ nid ∧
            fitsGroup nid gap prev 1 (p.finish gap)) ∨
           fitsGroup nid gap prev 2 (p.finish gap))
    | _ => False

private theorem useSlot_by (ok : Bool) (t : Option ℕ) (u : ℕ) :
    finishesBy (useSlot ok t) u ↔ ok = true ∧ finishesBy t u := by
  cases ok <;> simp [useSlot, finishesBy]

/-- Retaining the earliest feasible completion in each case is exact
for the fixed-gap prefix model, before asking about missing senders. -/
theorem groupBounds_spec (nid gap : ℕ) (rev : List InputPace) :
    let b := rev.reverse.foldl (groupStep nid gap) groupStart
    (∀ u, finishesBy b.normal u ↔ fitsGroup nid gap rev 0 u) ∧
    (∀ u, finishesBy b.below u ↔ fitsGroup nid gap rev 1 u) ∧
    (∀ u, finishesBy b.above u ↔ fitsGroup nid gap rev 2 u) ∧
    (∀ u, finishesBy b.pair u ↔ fitsGroup nid gap rev 3 u) := by
  induction rev with
  | nil => simp [groupStart, finishesBy, fitsGroup]
  | cons p prev ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      groupStep, earlierTime_by, useSlot_by, extend_by, h0, h1, h2, h3,
      decide_eq_true_eq, fitsGroup, or_false]
    simp

/-- At a completed quorum, retain a partial pair only if a missing
participant could still transmit to the same group. Empty continuation
lists disable this extra test for votes and early roster predictions. -/
def groupProgress (nid : ℕ) (ps pending : List InputPace) : Option ℕ :=
  (List.range (nid + 1)).foldl (fun best gap =>
    let b := ps.foldl (groupStep nid gap) groupStart
    let viable := fun (first : ℕ) (o : Option ℕ) =>
      if gap == 0 || pending.isEmpty then o
      else useSlot (pending.any fun p =>
        decide (gap + first + (if p.copies == nid then 1 else 0) ≤ nid) &&
          (p.extend gap o).isSome) o
    earlierTime best (earlierTime (earlierTime b.normal b.pair)
      (earlierTime (viable 1 b.below) (viable 0 b.above)))) none


end

/-- Expedited advertisements have no value-dependent delay. They contribute a
value to the selection but no sample of the paced traffic. -/
def Fast.inputPaces (nid : ℕ) (F : Fast) : List InputPace :=
  F.inMsgs.filterMap fun m =>
    if m.1 == nid || inNats m.1 F.wt2Senders then none
    else some (inputPace m.1 nid (valHead16Of (ConsensusValSerial.encode m.2)))

/-- A paced repeat can advance the timing estimate even though it
does not advance the count of distinct senders. Align each repeat with
the regular prefix that preceded it, allowing for skipped recipients.
An inconsistent sample has no effect. -/
def Fast.repeatProgress (nid current : ℕ) (F : Fast) : ℕ :=
  F.dupInputs.foldl (fun bound m =>
    if m.1 == nid then bound
    else
      match m.2 with
      | none => bound
      | some (k, v) =>
        let prior := { F with inMsgs := F.inMsgs.take k }
        let p := inputPace m.1 nid (valHead16Of (ConsensusValSerial.encode v))
        match (regularProgress (prior.inputPaces nid)).bind p.align with
        | none => bound
        | some t => max bound t) current

def unseenSenders (c : List (ℕ × ConsensusVal)) : List ℕ :=
  let senders := c.map Prod.fst
  participants.filter fun j => !inNats j senders

/-- The delay and the wire size are nondecreasing in the rank. Thus
the largest remaining rank gives a deadline for the entire list. -/
def latestRank (vs : List ConsensusVal) : ℕ :=
  vs.foldl (fun x v => max x (valHead16Of (ConsensusValSerial.encode v))) 0

def pastDeadline (nid x t j : ℕ) : Bool :=
  decide ((inputPace j nid x).finish 0 < t)

/-- At least two senders have reported, and the least value
in the local validation set already has an advertisement. -/
def validatedMinimumAdvertised (c : List (ℕ × ConsensusVal)) (votes : List ConsensusVal) : Bool :=
  decide (2 ≤ c.length) &&
    match minVal votes with
    | some v => isValid (c.map Prod.snd) v
    | none => false

/-- Wait for all but one input in a regular stream. An expedited peer or an
inversion in the regular order permits an earlier attempt. After an expedited
notice, use the ordered paced stream as the reference. Otherwise allow shortened
broadcasts in the progress estimate. Only vote if every unseen sender is past
the deadline for improving the minimum. -/
def Fast.earlyVote (nid : ℕ) (c : List (ℕ × ConsensusVal)) (votes : List ConsensusVal)
    (F : Fast) : Bool :=
  if participants.length != 7 || fullStateSize != 3 || decide (c.length < 3) ||
      c.length != F.inMsgs.length || !inNats nid (c.map Prod.fst) then false
  else
    let ps := F.inputPaces nid
    let regular := regularProgress ps
    let expedited := F.wt2Senders.any (fun j => j != nid) || F.dupInSenders.any (fun j => j != nid)
    if decide (c.length + 1 < participants.length) && !expedited && regular.isSome then false
    else
      let t := if expedited then regular.map (fun t => F.repeatProgress nid t)
        else groupProgress nid ps []
      let vals := c.map Prod.snd
      match t, minVal vals with
      | some bound, some u =>
        let e := ConsensusValSerial.encode u
        let smaller := votes.filter fun w =>
          rankLt (ConsensusValSerial.encode w) e && !isValid vals w
        smaller.isEmpty || (unseenSenders c).all (pastDeadline nid (latestRank smaller) bound)
      | _, _ => false

/-- The local hint stream is an independent trigger for a row. When only one
input is missing, give it until the second local hint. -/
def Fast.selfGate (nid cLen : ℕ) (F : Fast) : Bool :=
  if cLen + 1 == participants.length then inNats nid F.hint1Recv
  else inNats nid F.hint0Recv

/-- Predict absent senders only on a regular prefix, and only when even the
estimate allowing shortened broadcasts puts at least one sender past its
latest possible completion. -/
def Fast.lateSenders (nid : ℕ) (c : List (ℕ × ConsensusVal)) (votes : List ConsensusVal)
    (F : Fast) : List ℕ :=
  if fullStateSize != 3 || decide (c.length < 3) || decide (5 < c.length) ||
      c.length != F.inMsgs.length || !inNats nid (c.map Prod.fst) ||
      !F.wt2Senders.isEmpty || !F.dupInSenders.isEmpty then []
  else
    let ps := F.inputPaces nid
    let vals := c.map Prod.snd
    let remaining := votes.filter fun w => !isValid vals w
    let x := latestRank remaining
    let missing := unseenSenders c
    let pending := if c.length == 5 then missing.map (fun j => inputPace j nid x) else []
    match regularProgress ps, groupProgress nid ps pending with
    | some regular, some bound =>
      if !remaining.isEmpty && missing.any (pastDeadline nid x bound) then
        missing.filter (pastDeadline nid x regular)
      else []
    | _, _ => []

def Fast.rowDeadlinePassed (_nid : ℕ) (_c : List (ℕ × ConsensusVal)) (_votes : List ConsensusVal)
    (_F : Fast) : Bool := false

/-- Preserve reception order among the remote senders whose first
advertisement is locally usable. The input list itself is in committee
order, since it uses the authenticated identity for each lookup. -/
def Fast.remoteOrder (nid : ℕ) (c : List (ℕ × ConsensusVal)) (F : Fast) : List ℕ :=
  let ids := c.map Prod.fst
  (F.inMsgs.map Prod.fst).filter fun j => j != nid && inNats j ids

/-- Participant 6 can report the group omitting the first two
leaders on an early self delivery. Participant 2 can name that group
when 1 leads before the local checkpoint. Participant 5 can name it
when the leaders arrive in reverse order. If the first
remote sender heard by 1 is among 2 through 5, it can name a group
omitting that sender and 0. When 6 leads the order, 2 and 3 can report
the group without 0 and 6 while 5 waits to vote on a longer prefix.
A receiver checks the evidence separately. -/
def Fast.rowExclusions (nid : ℕ) (c : List (ℕ × ConsensusVal)) (F : Fast) : List ℕ :=
  let checkpoint := inNats nid F.hint0Recv
  let order := F.remoteOrder nid c
  -- Give 1 a chance to confirm 0 after seeing 2 then 4. Otherwise
  -- preserve its original report once the brief wait ends.
  if nid == 1 && order.head? == some 2 && F.dupInSenders.isEmpty && F.wt2Senders.isEmpty then
    match order with
    | [2] => if checkpoint then [0, 2] else []
    | [2, 4] | 2 :: 4 :: 0 :: _ => []
    | _ => [0, 2]
  else
    match order with
    | [] => if (nid == 5 || nid == 6) && checkpoint then [0, 1] else []
    | [x] =>
      if nid == 6 && x != 0 then [0, x]
      else if nid == 1 && (x == 2 || x == 3 || x == 4 || x == 5) then [0, x]
      else if (nid == 2 || nid == 3) && x == 6 then [0, 6]
      else if nid == 5 && checkpoint && (x == 2 || x == 4) then [0, 1]
      else []
    | [1, 0] =>
      if (nid == 2 && checkpoint) || nid == 5 then [0, 1] else []
    | [a, b] =>
      -- Retain direct votes when both 1 and 6 may have sent rows.
      let reserve := nid == 2 && a != 1 && b != 1 && a != 6 && b != 6 && decide (b < a)
      let second := nid == 2 && a == 1 && (b == 3 || b == 4)
      let third := nid == 3 && ((a == 1 && (b == 4 || b == 5)) || (a == 5 && b == 4))
      let fourth := nid == 4 && (a == 5 || b == 5) && a != 2 && b != 2
      let fifth := nid == 5 && a != 6 && !(a == 2 && b == 4) &&
        !((a == 3 || a == 4) && b == 2)
      -- After a checkpoint the reserve can finish a pending pair.
      let pending := nid == 2 && (b == 6 || (a == 5 && b == 1))
      let early := reserve || second || third || fourth || fifth
      -- If another advertisement narrowly leads the primary, allow 3
      -- to issue the corresponding reserve report. Leave the other
      -- reporters available as positive voters in these overlaps.
      if nid == 3 && a == 2 && b == 4 then [2, 4]
      else if b == 0 && nid == 3 && (a == 2 || a == 4 || a == 5) then [0, a]
      else if b == 0 && ((nid == 2 && (a == 4 || a == 5)) || (nid == 5 && a == 2)) then []
      else if nid == 2 && a == 1 && !checkpoint then [0, 1]
      else if a != 0 && (if checkpoint then pending else early) then [a, b] else []
    | _ => []

/-- Ordinary evidence checks still apply to each candidate group. -/
def Fast.earlyRowQuorum (nid : ℕ) (c : List (ℕ × ConsensusVal)) (_votes : List ConsensusVal)
    (F : Fast) : Option (List ℕ) :=
  if participants.length = 7 then
    let pair := F.rowExclusions nid c
    let S := participants.filter fun j => !inNats j pair
    if fullStateSize == 3 && pair.length == 2 &&
        inNats nid S && (!inNats nid (rowFull S) || reserveReport nid S) then
      some S
    else none
  else none

/-- Target row quorum `S` for `Fast.castVote`, using `Fast.earlyRowQuorum` when available and
otherwise falling back to the standard ready + gated quorum `c.map Prod.fst`. -/
def Fast.rowTarget (nid : ℕ) (c : List (ℕ × ConsensusVal)) (votes : List ConsensusVal)
    (F : Fast) : Option (List ℕ) :=
  match F.earlyRowQuorum nid c votes with
  | some S => some S
  | none =>
    let rowGate :=
      inNats nid F.pingMsgs || F.selfGate nid c.length ||
        Fast.rowDeadlinePassed nid c votes F ||
        decide (participants.length ≤ F.inMsgs.length) ||
        F.inMsgs.any fun m => !isValid votes m.2
    if F.ready votes && rowGate then some (c.map Prod.fst) else none

/-- Prefer the leading primary advertisement. An early local checkpoint
with an empty prefix also enables the two reserves to use their own inputs.
Participants 3 and 4 can back a leading 1 or 2 at the checkpoint. -/
def Fast.slotPick (nid : ℕ) (c : List (ℕ × ConsensusVal)) (F : Fast) : Option ℕ :=
  let ids := c.map Prod.fst
  let checkpoint := inNats nid F.hint0Recv
  let noEquiv := F.dupInSenders.isEmpty && F.wt2Senders.isEmpty
  let order := F.remoteOrder nid c
  if nid == 0 then some 0
  else if nid == 1 && order.head? == some 2 && noEquiv then
    match order with
    | 2 :: 4 :: 0 :: _ => some 0
    | _ => none
  else
    match order with
    | 0 :: _ => some 0
    | [] => if checkpoint && (nid == 1 || nid == 2) then some nid else none
    | [a] =>
      if nid == 1 && a == 6 then some 1
      else if checkpoint && (nid == 2 || nid == 3 || nid == 4 || nid == 5) && a == 1 then some a
      else if checkpoint && nid == 2 && a == 6 then some 2
      else if checkpoint && (nid == 3 || nid == 4) && a == 2 then some 2
      else none
    | [1, 2] | [1, 3] => if nid == 4 && checkpoint then some 1 else none
    | a :: 0 :: rest =>
      if nid == 1 then some 1
      else if nid == 2 && a == 1 then
        if rest.isEmpty then none else some 0
      else if nid == 5 && a == 1 then
        if rest.isEmpty then none else some 0
      else if nid == 5 && 2 < a then
        match rest with
        | [] => none
        | b :: _ => if b == 1 then some 1 else some 0
      else
        match rest with
        | [] => none
        | b :: _ => if b == 1 || b == 2 then some b else some 0
    | _ :: _ :: _ :: _ => [0, 1, 2].find? fun j => inNats j ids
    | _ => none

def Fast.slotChoices (nid : ℕ) (c : List (ℕ × ConsensusVal)) (F : Fast) : List (ℕ × ConsensusVal) :=
  if participants.length == 7 && fullStateSize == 3 then
    let choice := F.slotPick nid c
    c.filter fun m => choice == some m.1
  else c

def Fast.slotReady (nid : ℕ) (c : List (ℕ × ConsensusVal)) (votes : List ConsensusVal)
    (F : Fast) : Bool :=
  if participants.length == 7 && fullStateSize == 3 then !(F.slotChoices nid c).isEmpty
  else validatedMinimumAdvertised c votes

/-- Prefer a slot candidate when available. Keep the existing reporting
and recovery path for incomplete or inconsistent views. -/
def Fast.castVote (nid : ℕ) (proposal : Option ConsensusVal) (votes : List ConsensusVal) (tro : Bool)
    (F : Fast) : Fast × List ByteString :=
  match F.vote with
  | some _ => (F, [])
  | none =>
    let c := F.validInputs votes
    if tro then ({ F with vote := some none }, [encodeVote none])
    else if decide (c.length = participants.length) || F.slotReady nid c votes then
      match minVal ((F.slotChoices nid c).map Prod.snd) with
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
            F.inSent && !reserveReport nid S &&
              match proposal with
              | some pv => inNats nid (rowFull S) &&
                  bytesEqual (ConsensusValSerial.encode pv) (ConsensusValSerial.encode v)
              | none => false
          if ownMatch then
            let e := ConsensusValSerial.encode v
            let L_strict := sortByHead16 (votes.filter fun w => rankLt (ConsensusValSerial.encode w) e)
            let r : Row := (S, .full (v :: L_strict))
            F.castRow nid votes r (encodeCastOwn S v L_strict)
          else
            let r : Row := (S, rowBody nid S v votes)
            F.castRow nid votes r (encodeCast r)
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

/-- A reporter can omit the short prefixes, in which case the filter accepts
every value. Exact earlier hint encodings do not restrict this case. A
nonempty set of short prefixes filters against those and the exact values. -/
def matchesPrefix (ps : List ByteString) (v : ConsensusVal) : Bool :=
  let ev := ConsensusValSerial.encode v
  let p := valPrefix v
  (ps.all fun q => q.length != prefWidth) ||
    ps.any fun q => if q.length == prefWidth then bytesEqual q p else bytesEqual q ev

/-- The values of full list `l` whose compact prefix appears in `ps`. -/
def commonPref (l : List ConsensusVal) (ps : List ByteString) : List ConsensusVal :=
  l.filter fun v => matchesPrefix ps v

/-- The members of `S` from which a row (or an authenticated flexible row) for `S` has been received. -/
def Fast.rowSenders (S : List ℕ) (F : Fast) : List ℕ :=
  (F.grp.rowMsgs.filter fun m => inNats m.1 S && decide (m.2.1 = S)).map Prod.fst ++
    ((F.grp.supportingStubs S).filter fun j => inNats j S && isEkrStub j S)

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

/-- Bottleneck-lifting total order on `0..6` for `cert5`: swaps `5` and `6` so broadcast-last
receiver `n6` precedes `n5` without demoting `{0, 1, 2, 3, 4}`. -/
def c5Rank (j : ℕ) : ℕ :=
  if j = 5 then 6 else if j = 6 then 5 else j

/-- Top-3 weak-quorum slice of 4-element `rowKeep S` under `c5Rank` order. -/
def c5Top3 (rk : List ℕ) : List ℕ :=
  if inNats 5 rk && inNats 6 rk then rk.filter fun j => j != 5 else rk.take 3

/-- Whether `nid` can certify `(S, v)`: standard row-quorum certification (`certStd`), 5-of-7
voter-dominant certification (`cert5` under bottleneck-lifting `c5Rank`), or 6-of-7 mixed
voter-row certification (`cert6_2rk` and `cert6_3rk`). -/
def Fast.certifiesFor (nid : ℕ) (S : List ℕ) (v : ConsensusVal) (F : Fast) : Bool :=
  let V := F.voters (isVoteFor v)
  let R := F.rowSenders S
  let rk := rowKeep S
  let rf := rowFull S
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
          rk.all (fun j => decide (c5Rank nid < c5Rank j) || inNats j V || inNats j rNonEkr)) ||
        (selfAct && (c5Top3 rk).all (fun j => inNats j V)) ||
        rNonEkr.any (fun r =>
          inNats r rk && selfAct &&
            rk.all (fun j => decide (j = r) || inNats j V)))
  let rkRows := rNonEkr.filter fun r => inNats r rk
  let cert6 :=
    decide (participants.length = 7) && decide (fullStateSize = 3) &&
      decide (cS.length = 5) && selfAct && decide (6 ≤ V.length + rNonEkr.length) &&
      ((decide (4 ≤ V.length) && rNonEkr.any (fun r => inNats r rf) && decide (2 ≤ rkRows.length)) ||
        (decide (3 ≤ V.length) && decide (3 ≤ rkRows.length)))
  (certStd || cert5 || cert6) &&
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

/-- A voter can use a report from a different roster when its own
rank lies in that roster's retained set, all earlier retained peers have
positive votes, and the roster occurs under just one reporter identity.
A substitutable stub never supplies this certificate. -/
def Fast.crossRow (nid : ℕ) (V : List ℕ) (m : ℕ × Row) (F : Fast) : Bool :=
  let S := m.2.1
  !isEkrStub m.1 S && inNats nid (rowKeep S) &&
    (rowKeep S).all (fun k => decide (c5Rank nid < c5Rank k) || inNats k V) &&
    F.grp.rowMsgs.all (fun t => decide (t.2.1 ≠ S) || decide (t.1 = m.1))

/-- Actual support identities, each counted once regardless of the
number of transmissions and of the roster a report happened to name. -/
def Fast.crossSupport (nid : ℕ) (V : List ℕ) (F : Fast) : List ℕ :=
  participants.filter fun j =>
    inNats j V || F.grp.rowMsgs.any (fun m => decide (m.1 = j) && F.crossRow nid V m)

/-- Join the eligible reports to the positive voters for the local
choice. Require both a weak quorum of positives and a quorum of the
combined support. The returned roster lists that combined support. -/
def Fast.crossCommit (nid : ℕ) (F : Fast) : Option Ballot :=
  if participants.length == 7 && fullStateSize == 3 && decide (2 ≤ F.grp.rowMsgs.length) then
    match F.vote with
    | some (some v) =>
      let V := F.voters (isVoteFor v)
      let Q := F.crossSupport nid V
      if inNats nid V && isWeakQuorumB V && isQuorumB Q then some (Q, v)
      else none
    | _ => none
  else none

/-- The commit that the node `nid` can make: either a quorum of positive votes for `v` once `nid`
has voted for `v` or cast a row (Vote-Quorum Commit), or a group `S` with a row received whose
reports certify `v` for `nid` (Row-Quorum Commit). -/
def Fast.directCommit (nid : ℕ) (F : Fast) : Option Ballot :=
  match (F.voteMsgs.filterMap Prod.snd).find? fun v =>
      (inNats nid (F.voters (isVoteFor v)) || F.grp.row.isSome) &&
        isQuorumB (F.voters (isVoteFor v)) with
  | some v => some (F.voters (isVoteFor v), v)
  | none =>
    ((F.grp.rowMsgs.map fun m => m.2.1) ++ F.grp.flexibleStubs.flatMap ekrCands).findSome? fun S =>
      if isQuorumB S then
        (((F.targets S).toList ++ F.voteMsgs.filterMap Prod.snd).find?
          fun v => F.certifiesFor nid S v).map fun v => (S, v)
      else none

/-- The last reporter chooses an excluded identity with its original
roster. The omission of both 0 and 1 names the family excluding 0.
The other two-label reporter keeps the nonzero omission fixed. -/
def strictKey (i : ℕ) (u : List ℕ) : ℕ :=
  if i == 6 && !inNats 0 u && !inNats 1 u then 0
  else ((participants.find? fun j => j != 0 && !inNats j u).getD 0)

/-- A reporter can always use its original roster. Participant 2 can
cover multiple rosters omitting 1. Participant 1 can cover rosters
omitting the first missing member in the order 3, 2, 4. Require an
explicit vote from that participant when two reports could overlap. -/
def strictAllowed (i : ℕ) (u q V : List ℕ) : Bool :=
  if i = 0 then false
  else if q = u then true
  else if i = 1 then
    if Strict.reserveKey u ≠ 0 then
      decide (Strict.reserveKey u ∉ q) && Strict.priority (Strict.reserveKey u) q
    else if u = [1, 2, 3, 4, 6] then
      decide (6 ∉ q) && (decide (0 ∉ q) || decide (5 ∉ q))
    else decide (u = [1, 2, 3, 4, 5]) && decide (6 ∉ u) && decide (6 ∉ q)
  else if i = 2 then
    decide (u = [2, 3, 4, 5, 6]) && decide (1 ∉ u) && decide (1 ∉ q)
  else if i = 6 then
    if u = [0, 3, 4, 5, 6] then
      decide (1 ∉ q) && (decide (0 ∉ q) || decide (2 ∉ q) || inNats 2 V)
    else if Strict.reserveKey u ≠ 0 then
      decide (Strict.reserveKey u ∉ q) &&
        (decide (0 ∉ q) || decide (1 ∉ q) ||
        decide (Strict.priority (Strict.reserveKey u) q ≠ true) || inNats 1 V)
    else
      let k := strictKey i u
      inNats k participants && decide (k ≠ 1) && decide (k ∉ [2, 3, 4]) &&
        decide (k ∉ u) && decide (k ∉ q)
  else if i = 5 then
    if u = [2, 3, 4, 5, 6] then
      decide (1 ∉ q) && decide (6 ∉ q) && inNats 2 V
    else if Strict.reserveKey u ≠ 0 then
      decide (Strict.reserveKey u ∉ q) && decide (6 ∉ q) &&
        (decide (0 ∉ q) || decide (1 ∉ q) ||
        decide (Strict.priority (Strict.reserveKey u) q ≠ true) || inNats 1 V)
    else
      let k := strictKey i u
      inNats k participants && decide (k ≠ 1) && decide (k ∉ [2, 3, 4]) &&
        decide (k ≠ 0) && decide (k ≠ 6) &&
        decide (k ∉ u) && decide (0 ∉ u) && decide (k ∉ q) && decide (6 ∉ q)
  else false

/-- Exactly five positions on this path. Check membership of the roster
even when the proposed label came directly from a peer. -/
def strictRoster (q : List ℕ) : Bool :=
  decide (q.length = 5) && decide (q.length ≤ participants.length) &&
    subNats participants q && isQuorumB q

/-- An ordinary interpretation can use the original rules, or one row
with four explicit votes and a common designated omission. -/
def strictOrdinary (i : ℕ) (u q V : List ℕ) : Bool :=
  strictAllowed i u q V ||
    (let k := Strict.singleKey u
     decide (i ≠ 0) && decide (i ≠ 1) && decide (i ≠ 6) &&
       (decide (i ≠ 2) || decide (0 ∉ u)) && strictRoster u &&
       inNats k participants && decide (k ≠ 0) && decide (k ∉ u) && decide (k ∉ q) &&
       q.all (fun j => decide (j = i) || inNats j V))

/-- A report with a designated voter requires that voter in every
ordinary roster. At the designated node, the node's own explicit vote
allows a direct check instead. -/
def strictPermit (nid i : ℕ) (u q V : List ℕ) : Bool :=
  let l := Strict.localVoter i u
  let active := Strict.designated i u
  (((decide (active ≠ true) || inNats l q) && strictOrdinary i u q V) &&
    decide (i = 6 → q = [0, 1, 3, 5, 6] → u ≠ [1, 2, 3, 5, 6] → 3 ∈ V)) ||
    (active && inNats l V && decide (l = nid)) ||
    (decide (i = 3) && decide (u = [1, 3, 4, 5, 6]) && decide (q = [0, 1, 3, 5, 6]) &&
      q.all (fun j => decide (j = 3 ∨ j = 6) || inNats j V))

/-- The primary participates only with its own matching advertisement. -/
def Fast.strictPrimary (x : ConsensusVal) (F : Fast) : Bool :=
  F.inMsgs.any fun m => decide (m.1 = 0) && isVoteFor x (some m.2)

/-- Only the listed reports can help establish origin. In each case
the sender must also advertise the value being tested. -/
def Fast.originRow (i : ℕ) (F : Fast) : Bool :=
  F.grp.rowMsgs.any fun m => decide (m.1 = i) &&
    ((i == 1 && (decide (m.2.1 = [1, 2, 3, 4, 6]) ||
        decide (m.2.1 = [1, 3, 4, 5, 6]) ||
        decide (m.2.1 = [1, 2, 4, 5, 6]) || decide (m.2.1 = [1, 2, 3, 5, 6]))) ||
      (i == 2 && decide (m.2.1 = [2, 3, 4, 5, 6])))

def Fast.strictAux (i : ℕ) (x : ConsensusVal) (F : Fast) : Bool :=
  F.inMsgs.any fun m => decide (m.1 = i) && isVoteFor x (some m.2)

/-- The symbol can fill position 1 only while 0 is outside the roster.
If the primary is honest, its advertisement binds this claim. Otherwise
the roster excludes a known fault in the intersection argument. The
same reasoning preserves an honest positive among three positions. -/
def Fast.strictSupports (nid : ℕ) (q V : List ℕ) (x : ConsensusVal) (deferred : Bool) (F : Fast) : Bool :=
  q.all (fun j => inNats j V ||
    (F.grp.rowMsgs.any fun m => decide (m.1 = j) && strictPermit nid j m.2.1 q V) ||
    (deferred && decide (j = 1) && decide (0 ∉ q) &&
      F.endorsements.claim && F.strictPrimary x)) &&
  isWeakQuorumB (q.filter fun j => inNats j V ||
    (deferred && decide (j = 1) && decide (0 ∉ q) &&
      F.endorsements.claim && F.strictPrimary x) ||
    (decide (j = if 1 ∈ q then 1 else 2) && decide (0 ∉ q) &&
       F.originRow j && F.strictAux j x))

/-- Prefer the direct positive roster. With exactly five reports only their
union can work. Larger collections may use a row label or another quorum. -/
def Fast.strictRosters (V : List ℕ) (F : Fast) : List (List ℕ) :=
  if F.grp.rowMsgs.isEmpty then [V.take 5]
  else
    let ids := canonNodes (V ++ F.grp.rowMsgs.map Prod.fst)
    if ids.length ≤ 5 then [ids]
    else
      let source := F.grp.rowMsgs.map fun m => m.2.1
      let rest := source ++ Byzantine.ConsensusCommittee.quorums
      if 5 ≤ V.length then V.take 5 :: rest else rest

/-- Try the ordinary rosters first. The second pass covers the five
possible ways to include 1, omit 0, and omit one additional follower.
A row sender only tries the extra path for its own label, retaining
the short acknowledgment. Every choice still passes strictRoster. -/
def Fast.strictChoices (nid : ℕ) (V : List ℕ) (F : Fast) : List (List ℕ × Bool) :=
  let direct := (F.strictRosters V).map fun q => (q, false)
  if nid != 0 && F.endorsements.claim && !inNats 1 V then
    let reserve := (participants.filter fun j => j != 0 && j != 1).reverse
    direct ++ reserve.filterMap fun j =>
      let q := participants.filter fun i => i != 0 && i != j
      if F.grp.row.isNone || F.grp.row.any (fun r => decide (r.1 = q)) then
        some (q, true)
      else none
  else direct

/-- The explicit vote is required even at 1. Its earlier symbolic packet
can replace the marked header on the restored vote. -/
def Fast.strictMark (i : ℕ) (F : Fast) : Bool :=
  inNats i F.endorsements.marked || (decide (i = 1) && F.endorsements.claim)

/-- A switching node needs four other marked supporters outside the primary.
Only the switching node itself may use its local unmarked positive. -/
def Fast.strictAlternative (nid : ℕ) (V : List ℕ) (F : Fast) : List ℕ :=
  let peers := V.filter fun j => j != 0 && j != nid && F.strictMark j
  canonNodes (nid :: peers.take 4)

/-- For one value, compute the senders of matching positive votes once.
A regular committer has sent its own matching ballot or a row. A switch
can only be made by a participant with a frozen unmarked positive. -/
def Fast.strictFor (nid : ℕ) (x : ConsensusVal) (F : Fast) : Option Ballot :=
  let V := F.voters (isVoteFor x)
  if decide (3 ≤ V.length) ||
      (decide (2 ≤ V.length) && (F.endorsements.claim || F.originRow 1 || F.originRow 2)) then
    if inNats nid V || (F.grp.row.isSome && inNats nid (F.grp.rowMsgs.map Prod.fst)) then
      if decide (5 ≤ V.length + F.grp.rowMsgs.length) ||
          (F.endorsements.claim && decide (4 ≤ V.length + F.grp.rowMsgs.length)) then
        ((F.strictChoices nid V).find? fun p =>
          F.strictSupports nid p.1 V x p.2 && (decide (0 ∉ p.1) || F.strictPrimary x) &&
          strictRoster p.1).map fun p => (p.1, x)
      else none
    else if nid != 0 && F.vote.join.isSome && F.endorsements.mark.isNone &&
        decide (4 ≤ V.length) then
      let q := F.strictAlternative nid V
      if inNats nid q && decide (0 ∉ q) &&
          q.all (fun i => decide (i = nid) || (inNats i V && F.strictMark i)) &&
          strictRoster q then some (q, x)
      else none
    else none
  else none

/-- A direct roster without origin substitutions. A voter in V can also
justify a restriction on how the receiver uses a report. -/
def Fast.checkMask (nid : ℕ) (q V : List ℕ) (F : Fast) : Bool :=
  q.all (fun i => inNats i V || F.grp.rowMsgs.any (fun m =>
    decide (m.1 = i) && strictPermit nid i m.2.1 q V))

/-- Exchange the symbolic endorser for a different voter. -/
def replaceOne (q : List ℕ) (d : ℕ) : List ℕ :=
  d :: q.filter fun i => decide (i ≠ 1)


/-- When the final five have all spoken, a different value would
require two genuine reporters in a competing roster. Ask each pair
for an original label that rules out joint membership. -/
def Fast.pairFits (V : List ℕ) (F : Fast) : Bool :=
  Strict.followers.all fun i => inNats i V || F.grp.rowMsgs.any fun m =>
    decide (m.1 = i) && Strict.followers.all fun j =>
      decide (j = i) || inNats j V || F.grp.rowMsgs.any fun r =>
        decide (r.1 = j) && ((Strict.rigidRow i m.2.1 && decide (j ∉ m.2.1)) ||
          (Strict.rigidRow j r.2.1 && decide (i ∉ r.2.1)))

/-- The symbol from 1 describes a vote different from its own advertised
value y. Test a second roster with an explicit voter for y in that place.
Both rosters have three real votes for x apart from the two substitutes.
As an alternative, compare all reports from the five followers. -/
def Fast.doubleFits (nid : ℕ) (x y : ConsensusVal) (q : List ℕ) (F : Fast) : Bool :=
  let V := F.voters (isVoteFor x)
  let raw := q.filter fun i => decide (i ≠ 1) && inNats i V
  decide (nid = 3 → 3 ∈ q) && decide (0 ∈ q) && decide (1 ∈ q) && strictRoster q &&
    inNats 0 V && isWeakQuorumB raw &&
    F.checkMask nid q (1 :: V) &&
    (((F.voters (isVoteFor y)).any fun d =>
      decide (d ∉ q) && strictRoster (replaceOne q d) &&
        F.checkMask nid (replaceOne q d) (d :: V.filter fun i => decide (i ≠ 1))) ||
      F.pairFits V)

def Fast.doubleTry (nid : ℕ) (x y : ConsensusVal) (F : Fast) : Option Ballot :=
  if (!isVoteFor x (some y) && F.strictPrimary x && F.strictAux 1 y &&
      (inNats nid (F.voters (isVoteFor x)) ||
        (F.grp.row.isSome && inNats nid (F.grp.rowMsgs.map Prod.fst)))) then
    (Byzantine.ConsensusCommittee.quorums.find? fun q =>
      F.doubleFits nid x y q).map fun q => (q, x)
  else none

/-- Only attempt this comparison on an unresolved endorsement. The
ordinary rules are still tried first. No progress assumption uses this path. -/
def Fast.doubleCommit (nid : ℕ) (F : Fast) : Option Ballot :=
  if F.endorsements.claim && nid != 0 && nid != 1 &&
      decide (3 ≤ F.voteMsgs.length) && decide (5 ≤ F.voteMsgs.length + F.grp.rowMsgs.length) then
    match F.inMsgs.find? (fun e => e.1 == 0), F.inMsgs.find? (fun e => e.1 == 1) with
    | some (_, x), some (_, y) => F.doubleTry nid x y
    | _, _ => none
  else none

/-- A strict quorum needs at least three origins. Avoid enumerating
candidate values or row interpretations while too few packets are present. -/
def Fast.initialCommit (nid : ℕ) (F : Fast) : Option Ballot :=
  if (decide (3 ≤ F.voteMsgs.length) ||
      (decide (2 ≤ F.voteMsgs.length) && (F.endorsements.claim || F.originRow 1 || F.originRow 2))) &&
      (decide (5 ≤ F.voteMsgs.length + F.grp.rowMsgs.length) ||
        (F.endorsements.claim && decide (4 ≤ F.voteMsgs.length + F.grp.rowMsgs.length)) ||
        (nid != 0 && F.endorsements.mark.isNone && decide (4 ≤ F.voteMsgs.length))) then
    match (F.voteMsgs.filterMap Prod.snd).findSome? fun x => F.strictFor nid x with
    | some b => some b
    | none => F.doubleCommit nid
  else none

/-- Reserve quorums contain the primary and the local positive voter.
The last three include the symbolic endorser, so use a reporter whose
symbolic certificates always include its own identity. -/
def reserveRosters : List (List ℕ) :=
  [[0, 3, 4, 5, 6], [0, 2, 4, 5, 6], [0, 2, 3, 5, 6],
   [0, 1, 3, 5, 6], [0, 1, 3, 4, 6], [0, 1, 3, 4, 5]]

def anchorFor (q : List ℕ) : ℕ := if 1 ∈ q then 3 else 6

/-- Require a labeled acknowledgment whose source is absent from
its own roster. The local voter appears on both rosters. The vote
and mask tests give independent evidence if the source is faulty. -/
def Fast.LateCheck (nid : ℕ) (q : List ℕ) (x : ConsensusVal) (F : Fast) : Prop :=
  nid ∈ q ∧ strictRoster q = true ∧
  (∀ i ∈ q, i = nid ∨ i ∈ F.grp.rowAckMsgs ∨ i ∈ F.grp.ackMsgs.map Prod.fst) ∧
  (nid, some x) ∈ F.voteMsgs ∧ (0, x) ∈ F.inMsgs ∧
  (nid = 1 → anchorFor q = 3) ∧
  (∃ a ∈ F.grp.ackMsgs, a.1 = anchorFor q ∧ 0 ∈ a.2 ∧ nid ∈ a.2 ∧ anchorFor q ∉ a.2) ∧
  isWeakQuorumB (q.filter fun i => inNats i (F.voters (isVoteFor x))) = true ∧
  F.checkMask nid q (anchorFor q :: F.voters (isVoteFor x)) = true

instance (nid : ℕ) (q : List ℕ) (x : ConsensusVal) (F : Fast) :
    Decidable (F.LateCheck nid q x) := by
  unfold Fast.LateCheck
  infer_instance

def Fast.reserveCommit (nid : ℕ) (F : Fast) : Option Ballot :=
  if F.grp.ackMsgs.isEmpty then none
  else
    match F.vote with
    | some (some x) =>
      (reserveRosters.find? fun q => decide (F.LateCheck nid q x)).map fun q => (q, x)
    | _ => none

/-- Prefer every existing certificate before testing reserve evidence. -/
def Fast.strictCommit (nid : ℕ) (F : Fast) : Option Ballot :=
  match F.initialCommit nid with
  | some b => some b
  | none => F.reserveCommit nid

/-- Only the identified receiver's own frozen state can act as its
acknowledgment. This state is persistent and carries the same value. -/
def Fast.LocalWitness (j : ℕ) (x : ConsensusVal) (F : Fast) : Prop :=
  participants.length = 7 ∧ F.endorsements.identity = some j ∧
  ∃ q ∈ reserveRosters, F.grp.state = some (some (q, x))

instance (j : ℕ) (x : ConsensusVal) (F : Fast) : Decidable (F.LocalWitness j x) := by
  unfold Fast.LocalWitness
  infer_instance

/-- In a seven-member committee use the strict roster rules. Keep
the original direct and mixed checks for other committee sizes. -/
def Fast.commit (nid : ℕ) (F : Fast) : Option Ballot :=
  if participants.length = 7 then F.strictCommit nid
  else
    match F.directCommit nid with
    | some b => some b
    | none => F.crossCommit nid

/-- Whether a cast vote is a positive vote for `v`. -/
def hasVotedFor (v : ConsensusVal) : Option (Option ConsensusVal) → Bool
  | some (some w) => bytesEqual (ConsensusValSerial.encode w) (ConsensusValSerial.encode v)
  | _ => false

/-- The acknowledgement also creates a local delivery. On a unanimous
prefix, allow time for more votes after a duplicate or expedited input.
The primary can also wait for a sixth vote after all seven advertisements.
A conflicting vote, a row or the recovery step bypasses this preference. -/
def Fast.deferVoteCommit (_nid : ℕ) (b : Ballot) (F : Fast) : Bool :=
  F.grp.rowMsgs.isEmpty && F.grp.ekrStubMsgs.isEmpty &&
    decide (F.voteMsgs.length < participants.length) &&
    (!F.wt2Senders.isEmpty || !F.dupInSenders.isEmpty) &&
    F.voteMsgs.all (fun m => isVoteFor b.2 m.2)

/-- Compact acknowledgments are always enabled once a positive vote matches the commit. -/
def Fast.RelayReady (_nid : ℕ) (_x : ConsensusVal) (_F : Fast) : Prop :=
  True

/-- Positive voters can always use the compact acknowledgment when committing. -/
def Fast.relayReady (_nid : ℕ) (_x : ConsensusVal) (_F : Fast) : Bool :=
  true

/-- Fix a commit when possible. A matching report or positive vote allows a compact
acknowledgment, with an explicit tag from the two canonical row senders. Send full
`encodeState` on TRO fallback. The unanimous path can defer acknowledgment while
other votes are arriving. -/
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
        if F.deferVoteCommit nid b then (F, [])
        else
          let rowAck := encodeRowAckFor nid
          let msg :=
            match F.grp.row with
            | some r => if decide (r.1 = b.1) then rowAck else encodeAck b.1
            | none => if hasVotedFor b.2 F.vote && F.relayReady nid b.2 then rowAck else encodeAck b.1
          ({ F with grp := { F.grp with state := some (some b), stateSent := false } }, [msg])
      else
        ({ F with grp := { F.grp with state := some (some b), stateSent := true } }, [encodeState (some b)])
    | none =>
      if tro then
        ({ F with grp := { F.grp with state := some none, stateSent := true } }, [encodeState none])
      else (F, [])

/-- Whether member `j` has confirmed commit `b` with value: either via a full `stateMsgs` commit
for `b.2`, or via a positive vote with an acknowledgment that binds it.
A switcher acknowledges a different value with a roster, which never
confirms the original vote in the strict path. -/
def Fast.confirms (b : Ballot) (j : ℕ) (F : Fast) : Bool :=
  inNats j (F.grp.states (isCommitVal b.2)) ||
    (inNats j (F.voters (isVoteFor b.2)) &&
      (inNats j F.grp.rowAckMsgs ||
        (decide (participants.length ≠ 7) && inNats j (F.grp.acks fun _ => true))))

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

/-- On the seven-member path, agreement of all actual commits lets the
receiver check the value against its own frozen commitment. Five acknowledgments
are still required, including the receiver's if it is in the roster. -/
def Fast.localConfirmed (x : ConsensusVal) (F : Fast) : Bool :=
  match F.grp.state with
  | some (some b) => decide (participants.length = 7) && isVoteFor x (some b.2)
  | _ => false

/-- The commit made by all members of a quorum: either Hop-2 reports on `b.1` or any reported
quorum `S` certify `b.2`, or `stateFull b.1` or any weak quorum sent value-bearing confirmations
for `b.2`, and every member of `b.1` sent a full state for `b.2`, a compact ack, or a 0-byte
`RowAck`. -/
def Fast.grpDecided (F : Fast) : Option Ballot :=
  F.ballotCands.find? fun b =>
    isQuorumB b.1 &&
    ((decide (participants.length ≠ 7) && (F.certifies b.1 b.2 ||
        (F.grp.rowMsgs.map fun m => m.2.1).any (fun S => isQuorumB S && F.certifies S b.2))) ||
      (stateFull b.1).all (fun j => F.confirms b j) ||
      isWeakQuorumB (participants.filter fun j => F.confirms b j) ||
      F.localConfirmed b.2) &&
    b.1.all fun j =>
      inNats j (F.grp.states (isCommitVal b.2)) ||
      inNats j (F.grp.acks fun _ => true) ||
      inNats j F.grp.rowAckMsgs || decide (F.LocalWitness j b.2)

/-- An earlier vote or report only counts on its own after its sender
discloses that it cannot commit. A commitment instead supplies its
own value. This distinguishes the original vote from a later switch. -/
def Fast.backers (v : ConsensusVal) (F : Fast) : List ℕ :=
  participants.filter fun n =>
    (inNats n (F.grp.states Option.isNone) &&
      (inNats n (F.voters (isVoteFor v)) || inNats n (F.grp.casters fun _ => true))) ||
      inNats n (F.grp.states (isCommitVal v))

/-- Recovery can rely on two ordinary supporters when another
noncommitting follower d and the endorser 1 reveal different votes.
If none of the supporters is honest, each of 0, 1 and d is honest
by its own augmented weak quorum. -/
def Fast.otherBacks (v : ConsensusVal) (F : Fast) : List ℕ :=
  (F.backers v).filter fun i => decide (i ≠ 0 ∧ i ≠ 1)

def Fast.splitSupport (v : ConsensusVal) (F : Fast) : Bool :=
  let C := F.otherBacks v
  decide (participants.length = 7) && isWeakQuorumB (0 :: C) &&
    isWeakQuorumB (1 :: C) && F.voteMsgs.any fun e =>
      decide (e.1 = 1) && e.2.isSome && F.voteMsgs.any fun r =>
        decide (r.1 ≠ 0 ∧ r.1 ≠ 1) && inNats r.1 (F.grp.states Option.isNone) &&
          isWeakQuorumB (r.1 :: C) &&
          match e.2, r.2 with
          | some y, some z => !isVoteFor y (some z)
          | _, _ => false

def Fast.enoughBacks (v : ConsensusVal) (F : Fast) : Bool :=
  isWeakQuorumB (F.backers v) || F.splitSupport v

/-- The commits received for a quorum, except those against whose value a quorum has another
state. -/
def Group.open (G : Group) : List Ballot :=
  (G.stateMsgs.filterMap Prod.snd).filter fun b =>
    isQuorumB b.1 && !isQuorumB (G.states fun o => !isCommitVal b.2 o)

/-- A recovery quorum may rely on 3 only with an explicit closure.
The ordinary state itself remains independently usable. -/
def Fast.readyStates (F : Fast) : List ℕ :=
  (F.grp.states fun _ => true).filter fun i =>
    decide (participants.length ≠ 7 ∨ i ≠ 3) || !F.endorsements.closures.isEmpty

/-- A frozen empty option or an explicitly different value excludes x. -/
def Fast.released (x : ConsensusVal) (F : Fast) : Bool :=
  F.endorsements.closures.any fun o => !isVoteFor x o

/-- A negative ordinary record from 3 needs either a release for this
value or a negative from its sole permitted consumer, participant 6. -/
def Fast.against (x : ConsensusVal) (F : Fast) : List ℕ :=
  let T := F.grp.states fun o => !isCommitVal x o
  T.filter fun i =>
    decide (participants.length ≠ 7 ∨ i ≠ 3) || F.released x || inNats 6 T

/-- A negative quorum excludes a value even if 3 sent a restricted offer. -/
def Fast.Dead (F : Fast) (b : Ballot) : Prop :=
  Byzantine.IsQuorum (F.against b.2)

/-- The frozen positive offer is a separate source of candidates.
Neither a release nor a state with an empty ballot supplies a value. -/
def Fast.openStates (F : Fast) : List Ballot :=
  let extra := if participants.length = 7 then
      (F.endorsements.closures.filterMap id).map fun x => (Strict.Restricted6.via3, x)
    else []
  ((F.grp.stateMsgs.filterMap Prod.snd) ++ extra).filter fun b =>
    isQuorumB b.1 && !isQuorumB (F.against b.2)

/-- Decode an explicit option. Truncated or malformed positive packets
confer no release. -/
def readClosure (p : ByteString) : Option (Option ConsensusVal) :=
  if p = [253, 23, 5] then some none
  else if p.take 3 = [253, 23, 6] then (ConsensusValSerial.decode (p.drop 3)).map some
  else none

/-- Ordinary delivery resolves the existing input, row, and lock
payloads. The endorsement namespace adds only votes and evidence. -/
def Node.ordinaryMsg (msg : Message) (s : Node) : Node :=
  match decodeActivated msg.2 with
  | some r => s.recvActivated r msg.1
  | none => { s with fast := s.fast.recv participants.length msg.1 msg.2 }

/-- A full recovery classification is unmarked or contains the full
primary value. A malformed report yields no classification. -/
def readTerminal (p : ByteString) : Option (Option ConsensusVal) :=
  if p = [253, 23, 2] then some none
  else if p.take 3 = [253, 23, 3] then (ConsensusValSerial.decode (p.drop 3)).map some
  else none

def readMarked (p : ByteString) : Option ByteString :=
  if p.take 3 = [253, 23, 1] then some (p.drop 3) else none

/-- The marked header is sufficient to remember the sender. Counting a
marked endorsement also requires a matching positive in the vote table. -/
def Endorsements.observe (msg : Message) (e : Endorsements) : Endorsements :=
  { e with
    claim := e.claim || (decide (msg.1 = 1) && decide (msg.2 = symbolPacket))
    marked := if (readMarked msg.2).isSome then msg.1 :: e.marked else e.marked
    reports := ((readTerminal msg.2).map fun o => (msg.1, o)).toList ++ e.reports
    offerSeen := e.offerSeen || (decide (msg.1 = 3) && decide (msg.2 = offerPacket))
    closures := if msg.1 = 3 then (readClosure msg.2).toList ++ e.closures else e.closures }

/-- Only the honest primary interprets a value-free symbol as a
regular vote. A checked reference at another sender needs its hints. -/
def Fast.readPositive (msg : Message) (F : Fast) : Option ConsensusVal :=
  if msg.1 = 1 ∧ msg.2 = symbolPacket ∧ F.endorsements.primary = true then
    F.endorsements.advertised
  else
    match readMarked msg.2 with
    | none => none
    | some q =>
      match decodeVoteSome q with
      | some v => some v
      | none =>
        match decodeHintVote q with
        | none => none
        | some k => F.hintMsgs.findSome? fun e =>
            if e.1 = msg.1 then hintVoteAt e.2 k else none

/-- Insert at most one additional vote and never discard an earlier
entry, even if a faulty sender supplies incompatible reports. -/
def Fast.additional (msg : Message) (F : Fast) : List (ℕ × Option ConsensusVal) :=
  match F.readPositive msg with
  | none => []
  | some v =>
    if inNats msg.1 (F.voteMsgs.map Prod.fst) then [] else [(msg.1, some v)]

/-- Maintain the ordinary decoding rules and the extra evidence in
separate projections of the fast state. -/
def Node.handleMsg (msg : Message) (s : Node) : Node :=
  let b := s.ordinaryMsg msg
  { b with fast := { b.fast with
      voteMsgs := s.fast.additional msg ++ b.fast.voteMsgs
      endorsements := s.fast.endorsements.observe msg } }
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

/-- Conditions for a return from an unresolved endorsement. Only sender
one may omit its value. Every other follower needs both a positive vote
and a primary endorsement, and the primary must advertise and vote for v. -/
def Fast.Shortcut (v : ConsensusVal) (F : Fast) : Prop :=
  participants.length = 7 ∧ (0, v) ∈ F.inMsgs ∧ (0, some v) ∈ F.voteMsgs ∧
    F.endorsements.claim = true ∧ ∀ i ∈ participants, i ≠ 0 → i ≠ 1 →
      i ∈ F.endorsements.marked ∧ (i, some v) ∈ F.voteMsgs

/-- Look only at values actually advertised by the primary. A symbol
alone supplies neither a candidate value nor any other sender's vote. -/
def Fast.shortcut (F : Fast) : Option ConsensusVal :=
  if decide (participants.length = 7) && F.endorsements.claim then
    ((F.inMsgs.filter fun m => decide (m.1 = 0)).map Prod.snd).find? fun v =>
      let voters := F.voters (isVoteFor v)
      inNats 0 voters && participants.all fun i =>
        decide (i = 0 ∨ i = 1) || (inNats i F.endorsements.marked && inNats i voters)
  else none

/-- Relayed early switch return (disabled so compact acknowledgments need no extra guard). -/
def Fast.Relayed (_v : ConsensusVal) (_F : Fast) : Prop :=
  False

/-- Relayed early switch return (disabled). -/
def Fast.relay (_F : Fast) : Option ConsensusVal :=
  none

/-- A restricted offer replaces precisely 3's ordinary acknowledgment
at 6. It cannot stand in for a positive vote or a local commitment. -/
def Fast.OfferedDecision (v : ConsensusVal) (F : Fast) : Prop :=
  participants.length = 7 ∧ F.endorsements.sixth = true ∧
  F.endorsements.offerSeen = true ∧
  F.grp.state = some (some (Strict.Restricted6.via3, v)) ∧
  (3, some v) ∈ F.voteMsgs ∧
  ∀ i ∈ [2, 4, 5], i ∈ F.grp.rowAckMsgs

instance (v : ConsensusVal) (F : Fast) : Decidable (F.OfferedDecision v) := by
  unfold Fast.OfferedDecision
  infer_instance

def Fast.offerChoice (F : Fast) : Option ConsensusVal :=
  if F.endorsements.offerSeen then
    match F.grp.state with
    | some (some b) => if F.OfferedDecision b.2 then some b.2 else none
    | _ => none
  else none

/-- Try the short returns and the original unanimous check before
the group decision and the decisions of the public lock. -/
def Fast.decided (F : Fast) : Option ConsensusVal :=
  F.offerChoice <|> (F.relay <|> (F.shortcut <|> (F.unanimous <|> (F.grpDecided.map Prod.snd <|>
    (F.lock.unanimous <|> F.lock.decided)))))

/-- Use the alternative tag when the local proposal has yet to validate. -/
def slotCode (nid : ℕ) (votes : List ConsensusVal) (pv : ConsensusVal) : ℕ :=
  if isValid votes pv then 2 * nid else 2 * nid + 1

/-- Once the first validation arrives, a backup can begin the sharing
step while it waits for a proposal. Phase four remembers that the work
has started. The actual advertisement still waits for the proposal. -/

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
        | none =>
          ({ F with crhPhase := if nid == 0 then F.crhPhase else if F.crhPhase == 0 then 1 else 4 }, [])
        | some pv =>
          if F.crhPhase == 0 && (decide (nid ≠ 0) || isValid votes pv) then ({ F with crhPhase := 1 }, [])
          else ({ F with inSent := true, crhPhase := 2 },
            [encodeInput (slotCode nid votes pv) v])
      else
        ({ F with inSent := true, crhPhase := 3 }, [encodeInput (2 * nid + 1) v])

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

/-- When a party has yet to vote, it can use a ping as a local progress signal. -/
def Fast.sendPing (votes : List ConsensusVal) (F : Fast) : Fast × List ByteString :=
  if !F.pingSent && (F.vote.isNone && decide (F.hintCount < 2) && F.ready votes) then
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
    l.filter fun w => !rankLt e (ConsensusValSerial.encode w)

/-- Maximum rank among currently validated votes for early-candidate hint inclusion:
`10` for non-`rowFull` 2-chunk senders `{4, 5}` and `14` for 3-chunk senders `{0, 1, 2, 3, 6}`. -/
def hintRankCap (nid : ℕ) : ℕ :=
  if nid = 4 || nid = 5 then 10 else 14

/-- Announce a bounded slice of the fresh batch for later reference. -/
def hintCandsFilteredRk (_nid _rk : ℕ) (_proposal : Option ConsensusVal) (_votes : List ConsensusVal)
    (l : List ConsensusVal) : List ConsensusVal :=
  let cap := if _votes.length ≤ 12 then _rk else 9
  l.take cap

/-- Rank-filtered early candidates using the default per-node `hintRankCap nid`. -/
def hintCandsFiltered (nid : ℕ) (proposal : Option ConsensusVal) (votes : List ConsensusVal)
    (l : List ConsensusVal) : List ConsensusVal :=
  hintCandsFilteredRk nid (hintRankCap nid) proposal votes l

/-- Staggered early-candidate thresholds `(c1, c2, c3, c4)` for `n = 7`. -/
def hintC1 (nid n : ℕ) : ℕ :=
  if n = 7 then
    if nid = 4 || nid = 5 then 13
    else if nid = 3 || nid = 6 then 11
    else 10
  else n
def hintC2 (nid n : ℕ) : ℕ :=
  if n = 7 then
    if nid = 3 then 19
    else if nid = 4 then 20
    else if nid = 5 then 23
    else if nid = 6 then 21
    else 20
  else 2 * n
def hintC4 (nid n : ℕ) : ℕ :=
  if n = 7 then hintC3 nid n
  else hintChunks * n

/-- Per-participant final-chunk capacity (`hintFinalCap` across all participants). -/
def hintFinalCapFor (_ _ : ℕ) : ℕ :=
  hintFinalCap

/-- Final-chunk slice emitted by `nid`. -/
def hintFinalTake (nid n : ℕ) (fresh : List ConsensusVal) : List ConsensusVal :=
  fresh.take (hintFinalCapFor nid n)

/-- Leave room for sharing messages before opening the hint stream. -/
def hintSchedule (nid n : ℕ) (isFb : Bool) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  if n = 7 then
    let first := if nid == 2 then 7 else if nid ≤ 1 then 9 else if nid == 3 || nid == 5 then 10 else 11
    if isFb then
      -- Retain the first checkpoint while the sender is awaiting validation.
      -- Close with a minimal final checkpoint to avoid uplink contention.
      let second := if nid == 3 then 17 else if nid == 2 then 18
        else if nid == 4 then 20 else 19
      (first, second, second, second, 1, 0)
    else
      -- Stagger the ordinary batches. Only participant 5 has a fourth release.
      if nid == 1 then (7, 14, 21, 21, 6, 7)
      else if nid == 2 then (7, 15, 22, 22, 6, 7)
      else if nid == 3 then (7, 16, 23, 23, 6, 7)
      else if nid == 4 then (8, 17, 24, 24, 7, 7)
      else if nid == 5 then (8, 15, 20, 27, 7, 5)
      else if nid == 6 then (8, 16, 24, 24, 7, 8)
      else (first, 16, 23, 23, 8, 7)
  else (hintC1 nid n, hintC2 nid n, hintC3 nid n, hintC4 nid n, hintRankCap nid, hintFinalCapFor nid n)

/-- Whether node `s`'s proposal is currently unvalidated (fallback shadow sender). -/
def Node.isFbHint (s : Node) : Bool :=
  match s.proposal with
  | some pv => !isValid s.validVotes pv
  | none => false

/-- Number of ordinary entries and groups of four to pack, by sender, validation
count, chunk number, ordinary slice length and number of available candidates. -/
def hint48Plan (nid count chunk cap available : ℕ) : Option (ℕ × ℕ) :=
  match nid, count, chunk, cap, available with
  | 1, 7, 0, 6, 6 => some (2, 1)
  | 1, 14, 1, 7, 7 => some (3, 1)
  | 1, 21, 2, 7, 7 => some (3, 1)
  | 5, 15, 1, 7, 7 => some (3, 1)
  | _, _, _, _, _ => none

/-- Preserve the compact rank of the original value while using its last
sixteen bytes to carry another prefix. Check both codec directions. -/
def hint48Carrier (v : ConsensusVal) (piece : ByteString) : Option ConsensusVal := do
  let encoded := ConsensusValSerial.encode v
  if encoded.length == 64 && piece.length == 16 then
    let frame := (rankFrame encoded).take 48 ++ piece
    let packed := unrankFrame frame
    let carrier ← ConsensusValSerial.decode packed
    if bytesEqual (ConsensusValSerial.encode carrier) packed then some carrier else none
  else none

/-- Three consecutive carriers contain the first 48 bytes of four ranked
frames. For multiple groups the last value of each group comes from the tail
of the sorted slice, so consecutive carriers remain in rank order. -/
def hint48Triples : List ConsensusVal → List ConsensusVal → Option (List ConsensusVal)
  | [], [] => some []
  | a :: b :: c :: more, w :: ws => do
    let encoded := ConsensusValSerial.encode w
    if encoded.length == 64 then
      let frame := rankFrame encoded
      let first ← hint48Carrier a (frame.take 16)
      let second ← hint48Carrier b ((frame.drop 16).take 16)
      let third ← hint48Carrier c ((frame.drop 32).take 16)
      let rest ← hint48Triples more ws
      some (first :: second :: third :: rest)
    else none
  | _, _ => none

/-- Use sorted, exact references for the smallest members of the
batch, then groups of three carriers for every four remaining members.
Keep a complete ordinary slice when packing is inapplicable. -/
def hint48Pack (nid n seen chunk _first _budget cap : ℕ) (isFb : Bool)
    (votes : List ConsensusVal) : Option (List ConsensusVal) := do
  if n == 7 && !isFb then
    let fresh := votes.take (votes.length - max 1 seen)
    let (whole, groups) ← hint48Plan nid votes.length chunk cap fresh.length
    let ranked := (sortByHead16 fresh).take (whole + 4 * groups)
    let toPack := ranked.drop whole
    let carriers ← hint48Triples (toPack.take (3 * groups)) (toPack.drop (3 * groups))
    some (ranked.take whole ++ carriers)
  else none

def hint48Cap (count last fcap len : ℕ) : ℕ :=
  if count == last then min fcap len else len

/-- A packed entry is a byte reference. It confers no local validation. -/
def hint48Entries (nid n seen chunk first budget last fcap : ℕ) (isFb : Bool)
    (votes raw : List ConsensusVal) : List ConsensusVal :=
  let cap := hint48Cap votes.length last fcap raw.length
  if hint48Sender nid = true then
    match hint48Pack nid n seen chunk first budget cap isFb votes with
    | some entries => entries
    | none => (sortByHead16 raw).take cap
  else (sortByHead16 raw).take cap

/-- Limit the second batch when the local proposal still awaits validation. -/
def hintFreshCount (n count seen second : ℕ) (isFb : Bool) : ℕ :=
  if isFb && n == 7 && count == second then min 4 (count - seen)
  else count - seen

/-- Broadcast early hints across staggered chunks. Returns
`(hintOut, hintSeen, hintCount, hintFinalSent)` and the payloads to send. Emits unconditionally at
`c2` (when `hintOut` is non-empty, giving a distinct `off > 0` second self-delivery) and at the
final chunk `c4` (closing `hintFinalSent` for 1-byte `encodeHintRow`). -/
def Fast.hintStep (nid : ℕ) (proposal : Option ConsensusVal) (votes : List ConsensusVal)
    (isFb : Bool) (F : Fast) :
    (List ConsensusVal × ℕ × ℕ × Bool) × List ByteString :=
  let n := participants.length
  let sch := hintSchedule nid n isFb
  let c1 := sch.1
  let c2 := sch.2.1
  let c3 := sch.2.2.1
  let c4 := sch.2.2.2.1
  let rk := sch.2.2.2.2.1
  let fcap := sch.2.2.2.2.2
  let atChunk :=
    decide (votes.length = c1) || decide (votes.length = c2) ||
      decide (votes.length = c3) || decide (votes.length = c4)
  if decide (0 < n) && atChunk && decide (F.hintSeen < votes.length) && F.vote.isNone &&
      !F.hintFinalSent then
    let raw := hintCandsFilteredRk nid rk proposal votes
      (votes.take (hintFreshCount n votes.length F.hintSeen c2 isFb))
    let fresh := hint48Entries nid n F.hintSeen F.hintCount c1 rk c4 fcap isFb votes raw
    if votes.length = c4 then
      let emit := fresh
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

def Fast.nomination (_nid : ℕ) (_votes : List ConsensusVal) (_F : Fast) : Option ConsensusVal := none

/-- Send at most one pre-nomination, using a hint index when it is available. -/
def Fast.preNomStep (nid : ℕ) (votes : List ConsensusVal) (F : Fast) :
    Option ConsensusVal × List ByteString :=
  if isZeroPreNom nid && F.vote.isNone && F.preNomOut.isNone then
    match F.nomination nid votes with
    | none => (F.preNomOut, [])
    | some u =>
      match hintIndex u F.hintOut with
      | some k => (some u, [encodePreNomHint k])
      | none => (some u, [encodePreNomVal u])
  else (F.preNomOut, [])


/-- Receiver-side predicate for an explicit report. The list can
contain conflicting reports from the same faulty sender. -/
def Fast.signal (F : Fast) (i : ℕ) (o : Option ConsensusVal) : Prop :=
  (i, o) ∈ F.endorsements.reports


/-- Look for any matching explicit report from i. -/
def Fast.reportedWith (i : ℕ) (p : Option ConsensusVal → Bool) (F : Fast) : Bool :=
  F.endorsements.reports.any fun m => decide (m.1 = i) && p m.2

/-- Distinct identities in a quorum are counted by the committee check.
The primary and symbolic sender are omitted from these tests. -/
def Fast.otherReporters (p : Option ConsensusVal → Bool) (F : Fast) : List ℕ :=
  participants.filter fun i => decide (i ≠ 0 ∧ i ≠ 1) && F.reportedWith i p

/-- Two other senders supplied either a neutral report or an endorsement
of v. The primary's index takes the remaining spot in a weak quorum. -/
def Fast.compatibleGate (v : ConsensusVal) (F : Fast) : Bool :=
  isWeakQuorumB (0 :: F.otherReporters (fun o => o.isNone || isVoteFor v o))

/-- An open state is compatible with a shortcut once the symbolic
sender reports a neutral disposition or there are two compatible peers. -/
def Fast.openGate (v : ConsensusVal) (F : Fast) : Bool :=
  F.reportedWith 1 Option.isNone || F.compatibleGate v

/-- A correction is backed by a weak quorum of other endorsements. -/
def Fast.tripleCheck (v : ConsensusVal) (F : Fast) : Bool :=
  isWeakQuorumB (F.otherReporters (isVoteFor v))

/-- Use the first endorsed value satisfying the correction test. -/
def Fast.triple (F : Fast) : Option ConsensusVal :=
  (F.endorsements.reports.filterMap Prod.snd).find? fun v => F.tripleCheck v

/-- A symbolic sender may retain its vote when two other senders are
compatible, or after four terminal reports with no correction. -/
def Fast.keepGate (v : ConsensusVal) (F : Fast) : Bool :=
  F.compatibleGate v ||
    (isQuorumB (0 :: F.otherReporters (fun _ => true)) && F.triple.isNone)

/-- Once the initial oracle has delivered, an explicit voter can keep
its vote when all group commits are ruled out. The symbolic endorser
must also rule out a hidden shortcut for a different primary value,
or recover an endorsed value from three other followers. -/
def Node.fallback (s : Node) : Option ConsensusVal :=
  match s.fast.vote with
  | some (some v) =>
    (s.troInput 0).bind fun _ =>
      if !s.fast.endorsements.symbolic || s.fast.keepGate v then some v
      else s.fast.triple
  | _ => s.troInput 0

/-- The candidate of the node in round `0`: the value of its commit. A node that has given up waits for the
states of a quorum, and until all open commits have the same value. It takes this value once a weak quorum
backs it, and the fallback if no commit is open. -/
def Node.candInput (s : Node) : Option ConsensusVal :=
  match s.fast.grp.state, s.fast.grp.stateSent with
  | some (some b), true => some b.2
  | some none, _ =>
    if isQuorumB s.fast.readyStates then
      match s.fast.openStates with
      | [] => s.fallback
      | b :: l =>
        if isValid s.validVotes b.2 && l.all (fun c => isVoteFor b.2 (some c.2)) &&
            s.fast.enoughBacks b.2 &&
            (decide (participants.length ≠ 7) || s.fast.openGate b.2) then some b.2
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

/-- Keep only primary endorsements backed by a positive vote on an
authenticated advertisement. All other votes have a neutral report. -/
def Fast.primaryMark (vote : Option (Option ConsensusVal)) (F : Fast) : Option ConsensusVal :=
  match vote with
  | some (some v) =>
    if participants.length == 7 && (0, v) ∈ F.inMsgs then some v else none
  | _ => none

/-- A symbol binds a positive for the primary to a value other than
the endorser’s fixed advertisement. The predicate uses only local facts. -/
def Node.useSymbol (nid : ℕ) (mark : Option ConsensusVal) (s : Node) : Bool :=
  match mark with
  | none => false
  | some v =>
    nid == 1 && s.fast.voteTicks == 0 && !s.fast.rowResent && !(s.troOutputs.lookup 0).isSome &&
    (s.fast.inSent && !isVoteFor v s.fast.endorsements.advertised) &&
    s.fast.remoteOrder nid (s.fast.validInputs s.validVotes) == [0]

/-- Reserve a receipt only for a matching vote with literal votes from
2 and 4 and an exact report from 5. An advertisement alone need not
suppress the receipt. Wait for the ordinary path if the first reserve has
already contributed a vote, a symbol or a row. The normal commitment
still goes out. -/
def Node.freshOffer (nid : ℕ) (s : Node) : Option ConsensusVal :=
  if participants.length = 7 ∧ nid = 3 ∧ s.fast.grp.state.isNone = true ∧
      s.fast.rowResent = false ∧ (s.troOutputs.lookup 0).isNone = true then
    match s.fast.vote with
    | some (some v) =>
      let hasRow := fun i => s.fast.grp.rowMsgs.any fun m =>
        decide (m.1 = i ∧ m.2.1 = Strict.Restricted6.via3)
      if (2, some v) ∈ s.fast.voteMsgs ∧ (4, some v) ∈ s.fast.voteMsgs ∧ hasRow 5 = true ∧
          s.fast.endorsements.claim = false ∧ 1 ∉ s.fast.voteMsgs.map Prod.fst ∧
          1 ∉ s.fast.grp.rowMsgs.map Prod.fst ∧
          6 ∉ s.fast.voteMsgs.map Prod.fst ∧ 6 ∉ s.fast.grp.rowMsgs.map Prod.fst then
        some v
      else none
    | _ => none
  else none

/-- Freeze the classification at the vote, and the advertised value
once the input goes out. Only receipt fields are mutable afterwards. -/
def Node.nextEndorsements (nid : ℕ) (vote : Option (Option ConsensusVal))
    (s : Node) : Endorsements :=
  let e := s.fast.endorsements
  let m := if nid == 0 then none else s.fast.primaryMark vote
  { e with
    advertised := if s.fast.inSent then e.advertised else s.advertisement
    identity := some nid
    primary := decide (nid = 0)
    mark := if s.fast.vote.isSome then e.mark else m
    symbolic := if s.fast.vote.isSome then e.symbolic else s.useSymbol nid m
    offered := if e.offered.isSome then e.offered else s.freshOffer nid
    sixth := decide (nid = 6)
    hadState := s.fast.grp.state.isSome }

/-- Eligibility for replacing the initial vote packet. A positive
can always be sent again via the existing explicit resend. -/
def Node.replacing (F : Fast) (s : Node) : Bool :=
  s.fast.vote.isNone && !s.fast.rowResent && s.fast.voteTicks == 0 &&
  !(s.troOutputs.lookup 0).isSome &&
  match F.vote with
  | some (some v) => isVoteFor v F.endorsements.mark
  | _ => false

/-- Reuse the checked hint codec for the value-bearing endorsements. -/
def Node.firstPackets (nid : ℕ) (F : Fast) (original : List ByteString) (s : Node) :
    List ByteString :=
  if s.replacing F then
    match F.vote with
    | some (some v) =>
      if nid == 1 && F.endorsements.symbolic then [symbolPacket]
      else [markedPacket (F.voteMsg v)]
    | _ => original
  else original

/-- A checkpoint with a short remote prefix leaves some peers
waiting for the value behind the symbolic vote. Send a paced copy on
that prefix before the regular disclosure. -/
def Node.earlyDisclosure (s : Node) : Bool :=
  s.fast.endorsements.symbolic && s.fast.dupInSenders.isEmpty && s.fast.wt2Senders.isEmpty &&
    inNats 1 s.fast.hint0Recv &&
    match s.fast.remoteOrder 1 (s.fast.validInputs s.validVotes) with
    | [0, j] => j == 5 || j == 3
    | _ => false

/-- A partial key and its two-byte tag fit in nineteen bytes.
A symbol without either kind of reference needs a longer follow-up.
Space the symbol and bring the follow-up one send step closer to it. -/
def Fast.longDisclosure (F : Fast) : Bool :=
  match F.vote with
  | some (some v) => decide (19 < (F.revealVote v).length)
  | _ => false

def Fast.disclosureTick (F : Fast) : ℕ :=
  if F.longDisclosure then 1 else 2

/-- The extra copy does not replace the ordinary or recovery resend. -/
def Node.restorePackets (F : Fast) (s : Node) : List ByteString :=
  let noEquiv := s.fast.dupInSenders.isEmpty && s.fast.wt2Senders.isEmpty
  if s.fast.endorsements.symbolic &&
      ((s.fast.voteTicks == 1 && s.earlyDisclosure) ||
       (noEquiv && s.fast.voteTicks == s.fast.disclosureTick) || (!noEquiv && s.fast.voteTicks == 3)) then
    match F.vote with
    | some (some v) =>
      if isVoteFor v F.endorsements.mark then [markedPacket (F.revealVote v)]
      else F.revote
    | _ => F.revote
  else []

/-- Transmit the terminal classification on the same transition that
first makes the full recovery state available. -/
def Node.terminalPackets (F : Fast) (s : Node) : List ByteString :=
  if participants.length == 7 && (s.troOutputs.lookup 0).isSome && !s.fast.rowResent &&
      F.vote.isSome then [terminalPacket F.endorsements.mark] else []

/-- Announce the first offer once. At the first recovery send disclose
the frozen option, including an explicit negative when no offer was made. -/
def Node.offerPackets (nid : ℕ) (F : Fast) (s : Node) : List ByteString :=
  if participants.length = 7 ∧ nid = 3 then
    if (s.troOutputs.lookup 0).isSome && !s.fast.rowResent then
      [closurePacket F.endorsements.offered]
    else if !s.fast.endorsements.offered.isSome && F.endorsements.offered.isSome then
      [offerPacket]
    else []
  else []

def Node.votePackets (nid : ℕ) (F : Fast) (original : List ByteString) (s : Node) :
    List ByteString :=
  s.firstPackets nid F original ++ s.restorePackets F ++ s.terminalPackets F ++
    s.offerPackets nid F

/-- The step of the fast choice at a send: fix the state of the group decision and send the new
messages. -/
def Node.fastSend (nid : ℕ) (s : Node) : Node × List ByteString :=
  let tro := (s.troOutputs.lookup 0).isSome
  let p0 := s.fast.fix nid tro
  let p1 := p0.1.sendInput nid s.proposal s.validVotes s.advertisement
  let p2 := p1.1.castVote nid s.ownReference s.validVotes tro
  let p3 := p2.1.sendPing s.validVotes
  let ready := { p3.1 with endorsements := s.nextEndorsements nid p3.1.vote }
  let p4 := p3.1.lock.send (Node.candInput { s with fast := ready }) tro
  let lockPackets :=
    p4.2.filter fun q => !Lock.carriedCandidate (!s.fast.grp.stateSent && p0.1.grp.stateSent) p0.1.grp.state q
  let boot := p3.1.vote.isSome && isQuorumB (p3.1.voters fun _ => true)
  let ticks := if boot && decide (p3.1.bootTicks < bootDelay) then p3.1.bootTicks + 1 else p3.1.bootTicks
  let ph := p3.1.hintStep nid s.advertisement s.validVotes s.isFbHint
  let ppn := p3.1.preNomStep nid s.validVotes
  let pr := if tro && !s.fast.rowResent then p3.1.resend else []
  let resent := s.fast.rowResent || tro
  let pv := if (tro && !s.fast.rowResent) ||
      (s.fast.vote.isSome && decide (s.fast.voteTicks + 1 = voteResendDelay)) then p3.1.revote else []
  let vt := if s.fast.vote.isSome && decide (s.fast.voteTicks < voteResendDelay) then s.fast.voteTicks + 1
    else s.fast.voteTicks
  let out := { p3.1 with
    lock := p4.1, bootTicks := ticks, hintOut := ph.1.1,
    hintSeen := ph.1.2.1, hintCount := ph.1.2.2.1, hintFinalSent := ph.1.2.2.2,
    rowResent := resent, voteTicks := vt, preNomOut := ppn.1,
    endorsements := s.nextEndorsements nid p3.1.vote }
  ({ s with fast := out },
    p0.2 ++ p1.2 ++ s.votePackets nid out p2.2 ++ p3.2 ++
      (lockPackets ++ (ph.2 ++ (ppn.2 ++ (pr ++ pv)))))

/-- Service the activated rounds once the node has voted, has the votes of a quorum, and has waited
`bootDelay` send steps so the fast path can finish without contention. -/
def Node.rounds (s : Node) : List ℕ :=
  if s.fast.vote.isSome && isQuorumB (s.fast.voters fun _ => true) &&
      decide (bootDelay ≤ s.fast.bootTicks) then
    List.range (s.actRound + 1)
  else []

/-- Use the initial traffic of a single sharing to space deliveries
of the following advertisement on a serialized uplink. The sharing is
never reconstructed. Its packets and callbacks are charged as usual.
The main protocol has a separate namespace from the TRO instances. -/
def Node.openShare (nid : ℕ) (s : Node) : Bool :=
  participants.length == 7 && fullStateSize == 3 && nid != 0 &&
    s.fast.crhPhase == 1 && !s.fast.inSent && !s.isFbHint

/-- When the primary and the preceding follower have advertised
validated inputs, leave one short uplink slot before sending a compact
vote for the reserve. The order of the advertisements is immaterial. -/
def Node.spaceReserveReference (nid : ℕ) (s : Node) : Bool :=
  if (nid == 3 || nid == 4) && s.fast.voteTicks == 0 &&
      !s.fast.rowResent && s.fast.endorsements.mark.isNone then
    match s.fast.vote with
    | some (some v) =>
      let inputs := s.fast.validInputs s.validVotes
      let ids := inputs.map Prod.fst
      inNats 0 ids && inNats (nid - 1) ids &&
        inputs.any (fun m => m.1 == 1 && isVoteFor v (some m.2)) &&
        (s.fast.revealVote v).length == 1
    | _ => false
  else false

/-- Keep the first two sends of each proposal apart on a serialized
uplink. The primary sends its vote separately to give the other
advertisements room. The local pacing work is bounded at every call. -/
def Node.crhCalls (nid : ℕ) (s : Node) : List ByteString :=
  if participants.length == 7 && fullStateSize == 3 then
    if s.fast.crhPhase == 1 && !s.fast.inSent then
      let copies := if s.isFbHint || nid == 0 then 1
        else if nid == 1 then 10 else if nid == 2 then 6
        else if nid == 3 then 1 else if nid == 4 then 11
        else if nid == 5 then 5 else if nid == 6 then 4 else 1
      List.replicate copies [1]
    else if s.fast.crhPhase == 2 && s.fast.inSent then
      if nid == 0 && s.isFbHint then []
      else
        let copies := if nid == 0 then 196 else if s.isFbHint then 240
          else if nid == 2 then 51 else if nid == 3 then 52 else if nid == 4 then 51
          else if nid == 5 then 65 else if nid == 6 then 70
          else if nid == 1 then 85 else 52
        List.replicate copies [2]
    else if nid == 0 && s.fast.vote.isSome && s.fast.voteTicks == 0 then
      List.replicate 1080 [3]
    else if nid == 1 && s.fast.voteTicks == 0 && !s.fast.rowResent &&
        s.fast.endorsements.symbolic && s.fast.longDisclosure &&
        s.fast.dupInSenders.isEmpty && s.fast.wt2Senders.isEmpty then
      List.replicate 108 [9]
    else if nid == 1 && s.fast.voteTicks == 2 && s.earlyDisclosure then
      List.replicate 17 [8]
    else if s.spaceReserveReference nid then
      List.replicate 11 [4]
    -- Stagger the two reports for the same reserve roster if the
    -- primary proposal has already reached the reporter. The local
    -- checkpoint distinguishes an early report from a later one.
    else if (nid == 2 || nid == 5) && s.fast.voteTicks == 0 && !s.fast.rowResent &&
        s.fast.dupInSenders.isEmpty && s.fast.wt2Senders.isEmpty &&
        s.fast.grp.row.any (fun r => decide (r.1 = Strict.Restricted6.via3)) &&
        inNats 0 (s.fast.remoteOrder nid (s.fast.validInputs s.validVotes)) &&
        (inNats nid s.fast.hint0Recv == (nid == 2)) then
      List.replicate (if nid == 2 then 106 else 125) [10]
    else if nid == 6 && s.fast.voteTicks == 0 && !s.fast.rowResent &&
        s.fast.grp.row.isSome && inNats 6 s.fast.hint0Recv &&
        (s.fast.remoteOrder 6 (s.fast.validInputs s.validVotes)).isEmpty then
      List.replicate 140 [9]
    else if nid == 3 && s.fast.endorsements.offered.isSome &&
        !s.fast.endorsements.hadState && s.fast.grp.state.isSome then
      List.replicate 83 [5]
    else if nid == 4 && s.fast.voteTicks == 0 && !s.fast.rowResent &&
        s.fast.dupInSenders.isEmpty && s.fast.wt2Senders.isEmpty &&
        !inNats 4 s.fast.hint0Recv &&
        s.fast.remoteOrder 4 (s.fast.validInputs s.validVotes) == [0, 1] then
      match s.fast.vote with
      | some (some v) =>
        if (s.fast.revealVote v).length == 1 then List.replicate 21 [5] else []
      | _ => []
    else if nid == 4 && s.fast.voteTicks == 0 && !s.fast.rowResent &&
        s.fast.dupInSenders.isEmpty && s.fast.wt2Senders.isEmpty &&
        !inNats 4 s.fast.hint0Recv &&
        s.fast.remoteOrder 4 (s.fast.validInputs s.validVotes) == [2, 0, 1] then
      match s.fast.vote with
      | some (some v) =>
        if (s.fast.revealVote v).length == 1 then List.replicate 1 [7] else []
      | _ => []
    else if (nid == 3 || nid == 5) && s.fast.voteTicks == 0 && !s.fast.rowResent && s.fast.grp.row.isSome &&
        s.fast.dupInSenders.isEmpty && s.fast.wt2Senders.isEmpty &&
        !inNats nid s.fast.hint0Recv then
      match s.fast.vote with
      | some none =>
        let ro := s.fast.remoteOrder nid (s.fast.validInputs s.validVotes)
        if nid == 5 && ro == [1, 0] then List.replicate 170 [6]
        else if nid == 5 && ro == [2, 3] then List.replicate 40 [6]
        else if nid == 3 && ro == [6] then List.replicate 12 [6]
        else []
      | _ => []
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
  asksActivate nid s := (s, if s.openShare nid then [(nid, [])] else [])
  asksDeal nid s := (s, if s.openShare nid then [[]] else [])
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

/-! ### Local facts about restricted acknowledgments -/

@[simp] theorem readClosure_closurePacket (o : Option ConsensusVal) :
    readClosure (closurePacket o) = some o := by
  cases o <;> simp [closurePacket, readClosure, ConsensusValSerial.decode_encode]

theorem Node.handleMsg_closure (o : Option ConsensusVal) (s : Node) :
    o ∈ (s.handleMsg (3, closurePacket o)).fast.endorsements.closures := by
  change o ∈ (readClosure (closurePacket o)).toList ++ s.fast.endorsements.closures
  simp

theorem Node.handleMsg_closures (msg : Message) (s : Node) :
    s.fast.endorsements.closures ⊆ (s.handleMsg msg).fast.endorsements.closures := by
  change _ ⊆ (if msg.1 = 3 then (readClosure msg.2).toList ++
    s.fast.endorsements.closures else s.fast.endorsements.closures)
  split
  · exact fun _ h => List.mem_append_right _ h
  · exact List.Subset.refl _

theorem Node.fastSend_closures (nid : ℕ) (s : Node) :
    (s.fastSend nid).1.fast.endorsements.closures = s.fast.endorsements.closures := rfl

theorem Node.fastSend_offered (nid : ℕ) (s : Node) :
    (s.fastSend nid).1.fast.endorsements.offered =
      if s.fast.endorsements.offered.isSome then s.fast.endorsements.offered
      else s.freshOffer nid := rfl

theorem Node.fastSend_sixth (nid : ℕ) (s : Node) :
    (s.fastSend nid).1.fast.endorsements.sixth = decide (nid = 6) := rfl

theorem Node.fastSend_offerSeen (nid : ℕ) (s : Node) :
    (s.fastSend nid).1.fast.endorsements.offerSeen = s.fast.endorsements.offerSeen := rfl

theorem Node.handleMsg_offered (msg : Message) (s : Node) :
    (s.handleMsg msg).fast.endorsements.offered = s.fast.endorsements.offered := rfl

theorem Node.handleMsg_sixth (msg : Message) (s : Node) :
    (s.handleMsg msg).fast.endorsements.sixth = s.fast.endorsements.sixth := rfl

theorem Node.handleMsg_offerSeen (msg : Message) (s : Node) :
    (s.handleMsg msg).fast.endorsements.offerSeen =
      (s.fast.endorsements.offerSeen || (decide (msg.1 = 3) && decide (msg.2 = offerPacket))) :=
  rfl

theorem Fast.offerChoice_spec {F : Fast} {v : ConsensusVal}
    (h : F.offerChoice = some v) : F.OfferedDecision v := by
  unfold Fast.offerChoice at h
  split at h
  · split at h
    · split at h
      · cases h
        assumption
      · contradiction
    · contradiction
  · contradiction

/-- A new offer has three literal votes and the exact report.
Neither the order of reception nor the absence of 6 is evidence for a
competing roster. -/
theorem Node.freshOffer_spec {nid : ℕ} {s : Node} {v : ConsensusVal}
    (h : s.freshOffer nid = some v) :
    participants.length = 7 ∧ nid = 3 ∧ s.fast.grp.state.isNone = true ∧
    s.fast.rowResent = false ∧ (s.troOutputs.lookup 0).isNone = true ∧
    s.fast.vote = some (some v) ∧ (2, some v) ∈ s.fast.voteMsgs ∧
    (4, some v) ∈ s.fast.voteMsgs ∧
    (∃ b, (5, (Strict.Restricted6.via3, b)) ∈ s.fast.grp.rowMsgs) := by
  unfold Node.freshOffer at h
  split at h
  · next hg =>
    obtain ⟨h7, hn, ht, hr, ho⟩ := hg
    split at h
    · next w hv =>
      dsimp only at h
      split at h
      · next hw =>
        cases h
        obtain ⟨h2, h4, h5, -⟩ := hw
        simp only [List.any_eq_true, decide_eq_true_iff] at h5
        obtain ⟨⟨_, _, b5⟩, hm5, rfl, rfl⟩ := h5
        exact ⟨h7, hn, ht, hr, ho, hv, h2, h4, ⟨b5, hm5⟩⟩
      · contradiction
    · contradiction
  · contradiction

theorem Node.fastSend_offered_frozen {s : Node} {nid : ℕ}
    (h : s.fast.rowResent = true) :
    (s.fastSend nid).1.fast.endorsements.offered = s.fast.endorsements.offered := by
  rw [Node.fastSend_offered]
  cases e : s.fast.endorsements.offered <;> simp [Node.freshOffer, h]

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
