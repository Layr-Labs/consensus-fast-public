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

/-- `k ∈ l` for pairs of natural numbers, decided by a loop over `l` (`inPairs_iff`). -/
def inPairs (k : ℕ × ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | y :: l => (decide (k.1 = y.1) && decide (k.2 = y.2)) || inPairs k l

theorem inPairs_iff (k : ℕ × ℕ) (l : List (ℕ × ℕ)) : inPairs k l = true ↔ k ∈ l := by
  induction l with
  | nil => simp [inPairs]
  | cons y l ih =>
    cases k with
    | mk a b =>
      cases y with
      | mk c d => simp [inPairs, ih]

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

/-- A row `(S, L)`: the node has the valid inputs of the nodes in `S`, and `L` are its valid votes up to
the smallest of these inputs. -/
abbrev Row := List ℕ × List ConsensusVal

/-- The state of the group decision of round `0`. A node that does not have the inputs of all
participants casts a row `(S, L)`. A member of `S` commits to `(S, v)` when each member of `S` has voted for
`v` or cast a row `(S, L)` with `v` in `L`, and `v` is the smallest common value of every two of these
lists. The value `v` is decided when all members have committed to `(S, v)`. -/
structure Group where
  /-- The row of the node, once cast. -/
  row : Option Row
  /-- The first row received from each node, as `(sender, row)`. -/
  rowMsgs : List (ℕ × Row)
  /-- The state of the node, once fixed: its committed value, or `none`. -/
  state : Option (Option ConsensusVal)
  /-- The first state received from each node, as `(sender, state)`. -/
  stateMsgs : List (ℕ × Option ConsensusVal)
  /-- The senders of compact commit acknowledgments received. -/
  ackMsgs : List ℕ
  /-- Whether the node has broadcast its full state message (`encodeState`). -/
  stateSent : Bool
  /-- Chunks of valid votes pre-streamed before voting, in index order. -/
  sentChunks : List (List ConsensusVal)
  /-- The first pre-streamed chunk received for each `(sender, idx)`. -/
  chunkMsgs : List ((ℕ × ℕ) × List ConsensusVal)
  /-- The first streamed row header received from each sender: `(S, nchunks, tail)`. -/
  streamRows : List (ℕ × List ℕ × ℕ × List ConsensusVal)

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
  /-- The senders of compact self-proposal votes (`encodeVoteOwn`) received. -/
  ownVoteMsgs : List ℕ
  /-- Buffered 1-byte pre-row chunk-referenced votes `(sender, chunkIdx, elemPos)`. -/
  chunkVoteMsgs : List (ℕ × ℕ × ℕ)
  grp : Group
  lock : Lock
  bootTicks : ℕ
  paceTicks : ℕ

/-- Local-step delay after the report gate before starting the fallback RBC/TRO rounds. -/
def bootDelay : ℕ := 40

/-- Maximum CRH-paced input delay in send steps (`0..9`). -/
def paceDelay : ℕ := 9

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
def init : Node := ⟨[], none, ∅, ∅, ∅, ∅, 0, 0, [], false, ⟨[], false, false, [], none, [], [], [],
  ⟨none, [], none, [], [], false, [], [], []⟩, ⟨none, [], none, [], none⟩, 0, 0⟩⟩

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
def encodeActivated (r : ℕ) : ByteString := 230 :: encodeNat r

/-- Parse the payload of a message `<Activated, r>`. -/
def decodeActivated : ByteString → Option ℕ
  | 230 :: p =>
    match decodeNat p with
    | some (r, []) => some r
    | _ => none
  | _ => none

omit [ConsensusInputConfig] [ConsensusValSerial] in
theorem decodeActivated_encodeActivated (r : ℕ) : decodeActivated (encodeActivated r) = some r := by
  have := decodeNat_encodeNat r []
  rw [List.append_nil] at this
  simp [decodeActivated, encodeActivated, this]

/-- The payload carrying the sender's input. -/
def encodeInput (v : ConsensusVal) : ByteString := 231 :: ConsensusValSerial.encode v

/-- The payload of a ping. A node sends one to learn when it has handled what had arrived before. -/
def encodePing : ByteString := [232]

/-- Tagless encoding of a positive vote `v` when its encoding has length at least 2 and its
leading byte is `< 156`, escaped with `234` otherwise. -/
def encodeVoteSome (v : ConsensusVal) : ByteString :=
  let e := ConsensusValSerial.encode v
  match e with
  | b :: c :: r => if b.toNat < 156 then b :: c :: r else 234 :: b :: c :: r
  | _ => 234 :: e

/-- Parse a positive vote payload (`0..155` multi-byte tagless or `234`-escaped). -/
def decodeVoteSome : ByteString → Option ConsensusVal
  | [] => none
  | b :: r =>
    if b = 234 then ConsensusValSerial.decode r
    else if !r.isEmpty && decide (b.toNat < 156) then ConsensusValSerial.decode (b :: r)
    else none

/-- The payload carrying the vote `o`. -/
def encodeVote : Option ConsensusVal → ByteString
  | none => [233]
  | some v => encodeVoteSome v

/-- The 1-byte payload voting for the sender's own already-broadcast input. -/
def encodeVoteOwn : ByteString := [235]

/-- 1-byte positive vote referencing element `pos < 16` of the sender's pre-row chunk `idx < 4`. -/
def encodeChunkVote (idx pos : ℕ) : ByteString :=
  [UInt8.ofNat (92 + idx * 16 + pos)]

/-- Parse a 1-byte pre-row chunk vote reference `(idx, pos)` (`idx < 4`, `pos < 16`). -/
def decodeChunkVote : ByteString → Option (ℕ × ℕ)
  | [b] =>
    if 92 ≤ b.toNat && b.toNat < 156 then
      some ((b.toNat - 92) / 16, (b.toNat - 92) % 16)
    else none
  | _ => none

/-- Find the first index `< 16` in `c` whose encoding matches `e`. -/
def findInChunk (e : ByteString) : ℕ → List ConsensusVal → Option ℕ
  | _, [] => none
  | pos, w :: rest =>
    if pos < 16 then
      if bytesEqual (ConsensusValSerial.encode w) e then some pos
      else findInChunk e (pos + 1) rest
    else none

/-- Find `(idx, pos)` with `idx < 4`, `pos < 16` where `chunks[idx]?[pos]?` matches `e`. -/
def findChunkValAux (e : ByteString) : ℕ → List (List ConsensusVal) → Option (ℕ × ℕ)
  | _, [] => none
  | idx, c :: rest =>
    if idx < 4 then
      match findInChunk e 0 c with
      | some pos => some (idx, pos)
      | none => findChunkValAux e (idx + 1) rest
    else none

/-- Find a compact pre-row chunk reference `(idx, pos)` (`idx < 4`, `pos < 16`) for `v`. -/
def findChunkVal (v : ConsensusVal) (chunks : List (List ConsensusVal)) : Option (ℕ × ℕ) :=
  findChunkValAux (ConsensusValSerial.encode v) 0 chunks

/-- The payload carrying the candidate `v`. -/
def encodeCand (v : ConsensusVal) : ByteString := 236 :: ConsensusValSerial.encode v

/-- The payload carrying the mark `o`. -/
def encodeMark : Option ConsensusVal → ByteString
  | none => [237]
  | some v => 238 :: ConsensusValSerial.encode v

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

/-- Canonical list of all 21 sorted 5-element subsets of `{0, ..., 6}` for 1-byte row framing. -/
def quorum5List : List (List ℕ) :=
  [[2, 3, 4, 5, 6], [1, 3, 4, 5, 6], [1, 2, 4, 5, 6], [1, 2, 3, 5, 6], [1, 2, 3, 4, 6],
   [1, 2, 3, 4, 5], [0, 3, 4, 5, 6], [0, 2, 4, 5, 6], [0, 2, 3, 5, 6], [0, 2, 3, 4, 6],
   [0, 2, 3, 4, 5], [0, 1, 4, 5, 6], [0, 1, 3, 5, 6], [0, 1, 3, 4, 6], [0, 1, 3, 4, 5],
   [0, 1, 2, 5, 6], [0, 1, 2, 4, 6], [0, 1, 2, 4, 5], [0, 1, 2, 3, 6], [0, 1, 2, 3, 5],
   [0, 1, 2, 3, 4]]

/-- Find the first index of `S` in `l`, offset by `i`. -/
def findListIdx (S : List ℕ) : ℕ → List (List ℕ) → Option ℕ
  | _, [] => none
  | i, q :: rest => if q == S then some i else findListIdx S (i + 1) rest

/-- Compact index `0..20` for a canonical 5-element subset of `{0, ..., 6}`. -/
def quorum5Index (S : List ℕ) : Option ℕ := findListIdx S 0 quorum5List

/-- The encoding of a row, using a 1-byte tag (`156..176`) for canonical 5-node stub rows, a
compact bitmask when `b.1` is canonical, and a general framing otherwise. -/
def encodeRow (b : Row) : ByteString :=
  if b.2.isEmpty then
    match quorum5Index b.1 with
    | some k => [UInt8.ofNat (156 + k)]
    | none =>
      if nodesOfMask (maskOfNodes b.1) == b.1 then 241 :: encodeNat (maskOfNodes b.1)
      else 240 :: (encodeNat b.1.length ++ (encodeNats b.1 ++ encodeRowValues b.2))
  else if nodesOfMask (maskOfNodes b.1) == b.1 then
    239 :: (encodeNat (maskOfNodes b.1) ++ encodeRowValues b.2)
  else 240 :: (encodeNat b.1.length ++ (encodeNats b.1 ++ encodeRowValues b.2))

/-- Parse a row of at most `n` nodes. -/
def decodeRow (n : ℕ) : ByteString → Option Row
  | 241 :: p =>
    (decodeNat p).bind fun m =>
      if m.2.isEmpty && (nodesOfMask m.1).length ≤ n then some (nodesOfMask m.1, []) else none
  | 239 :: p =>
    (decodeNat p).bind fun m =>
      if (nodesOfMask m.1).length ≤ n then
        (decodeRowValues p.length m.2).map fun v => (nodesOfMask m.1, v)
      else none
  | 240 :: p =>
    (decodeNat p).bind fun m =>
      if m.1 ≤ n then
        (decodeNats m.1 m.2).bind fun l =>
          (decodeRowValues p.length l.2).map fun v => (l.1, v)
      else none
  | b :: p =>
    if decide (156 ≤ b.toNat) && decide (b.toNat < 177) && p.isEmpty then
      (quorum5List[b.toNat - 156]?).bind fun S =>
        if S.length ≤ n then some (S, []) else none
    else none
  | [] => none

/-- The payload casting the row `b`. -/
def encodeCast (b : Row) : ByteString := encodeRow b

/-- The payload carrying the state `o`. -/
def encodeState : Option ConsensusVal → ByteString
  | none => [242]
  | some v => 243 :: ConsensusValSerial.encode v

/-- The 0-byte payload acknowledging a commit. -/
def encodeAck : ByteString := []

/-- The payload carrying pre-streamed row chunk `idx` with values `vals`. -/
def encodePreRow (idx : ℕ) (vals : List ConsensusVal) : ByteString :=
  if vals.isEmpty then 245 :: encodeNat idx
  else 246 :: (encodeNat idx ++ encodeRowValues vals)

/-- Parse a pre-streamed row chunk `(idx, vals)`. -/
def decodePreRow : ByteString → Option (ℕ × List ConsensusVal)
  | 245 :: p =>
    (decodeNat p).bind fun m => if m.2.isEmpty then some (m.1, []) else none
  | 246 :: p =>
    (decodeNat p).bind fun m => (decodeRowValues p.length m.2).map fun v => (m.1, v)
  | _ => none

/-- The payload casting a streamed row referencing `nchunks` pre-streamed chunks plus `tail`,
using a 1-byte tag (`177..197`) for canonical 5-node 4-chunk empty-tail rows. -/
def encodeStreamRow (S : List ℕ) (nchunks : ℕ) (tail : List ConsensusVal) : ByteString :=
  if tail.isEmpty && decide (nchunks = 4) then
    match quorum5Index S with
    | some k => [UInt8.ofNat (177 + k)]
    | none =>
      if nodesOfMask (maskOfNodes S) == S then 250 :: encodeNat (maskOfNodes S)
      else 253 :: (encodeNat S.length ++ (encodeNats S ++ (encodeNat nchunks ++ encodeRowValues tail)))
  else if nodesOfMask (maskOfNodes S) == S then
    if tail.isEmpty && decide (1 ≤ nchunks) && decide (nchunks ≤ 5) then
      UInt8.ofNat (246 + nchunks) :: encodeNat (maskOfNodes S)
    else 252 :: (encodeNat (maskOfNodes S) ++ (encodeNat nchunks ++ encodeRowValues tail))
  else 253 :: (encodeNat S.length ++ (encodeNats S ++ (encodeNat nchunks ++ encodeRowValues tail)))

/-- Parse a streamed row `(S, nchunks, tail)` of at most `n` nodes. -/
def decodeStreamRow (n : ℕ) : ByteString → Option (List ℕ × ℕ × List ConsensusVal)
  | 247 :: p =>
    (decodeNat p).bind fun m =>
      if m.2.isEmpty && (nodesOfMask m.1).length ≤ n then some (nodesOfMask m.1, 1, []) else none
  | 248 :: p =>
    (decodeNat p).bind fun m =>
      if m.2.isEmpty && (nodesOfMask m.1).length ≤ n then some (nodesOfMask m.1, 2, []) else none
  | 249 :: p =>
    (decodeNat p).bind fun m =>
      if m.2.isEmpty && (nodesOfMask m.1).length ≤ n then some (nodesOfMask m.1, 3, []) else none
  | 250 :: p =>
    (decodeNat p).bind fun m =>
      if m.2.isEmpty && (nodesOfMask m.1).length ≤ n then some (nodesOfMask m.1, 4, []) else none
  | 251 :: p =>
    (decodeNat p).bind fun m =>
      if m.2.isEmpty && (nodesOfMask m.1).length ≤ n then some (nodesOfMask m.1, 5, []) else none
  | 252 :: p =>
    (decodeNat p).bind fun m =>
      if (nodesOfMask m.1).length ≤ n then
        (decodeNat m.2).bind fun nc =>
          (decodeRowValues p.length nc.2).map fun v => (nodesOfMask m.1, nc.1, v)
      else none
  | 253 :: p =>
    (decodeNat p).bind fun m =>
      if m.1 ≤ n then
        (decodeNats m.1 m.2).bind fun l =>
          (decodeNat l.2).bind fun nc =>
            (decodeRowValues p.length nc.2).map fun v => (l.1, nc.1, v)
      else none
  | b :: p =>
    if decide (177 ≤ b.toNat) && decide (b.toNat < 198) && p.isEmpty then
      (quorum5List[b.toNat - 177]?).bind fun S =>
        if S.length ≤ n then some (S, 4, []) else none
    else none
  | [] => none

/-- Payloads that act as the node's ping: `encodePing` or pre-row chunk 0. -/
def PingPayload (p : ByteString) : Prop :=
  p = encodePing ∨ ∃ vals, p = encodePreRow 0 vals

/-- Record the row of `src`, unless one is recorded already. -/
def Group.recvRow (src : ℕ) (b : Row) (G : Group) : Group :=
  if inNats src (G.rowMsgs.map Prod.fst) then G else { G with rowMsgs := G.rowMsgs ++ [(src, b)] }

/-- Record the state of `src`, unless one is recorded already. -/
def Group.recvState (src : ℕ) (o : Option ConsensusVal) (G : Group) : Group :=
  if inNats src (G.stateMsgs.map Prod.fst) then G else { G with stateMsgs := G.stateMsgs ++ [(src, o)] }

/-- Record the commit acknowledgment of `src`, unless one is recorded already. -/
def Group.recvAck (src : ℕ) (G : Group) : Group :=
  if inNats src G.ackMsgs then G else { G with ackMsgs := G.ackMsgs ++ [src] }

/-- Look up the recorded pre-streamed chunk `(src, idx)`. -/
def Group.chunkOf (src idx : ℕ) (G : Group) : Option (List ConsensusVal) :=
  (G.chunkMsgs.find? fun m => decide (m.1.1 = src) && decide (m.1.2 = idx)).map Prod.snd

/-- Concatenate the recorded chunks `0 .. k - 1` from `src`, if all have arrived. -/
def Group.gatherChunks (src : ℕ) (G : Group) : ℕ → Option (List ConsensusVal)
  | 0 => some []
  | k + 1 =>
    (G.gatherChunks src k).bind fun acc =>
      (G.chunkOf src k).map fun c => acc ++ c

/-- Materialize `src`'s streamed row into `rowMsgs` once its header and all its chunks have arrived. -/
def Group.tryAssemble (src : ℕ) (G : Group) : Group :=
  if inNats src (G.rowMsgs.map Prod.fst) then G
  else
    match G.streamRows.find? fun m => decide (m.1 = src) with
    | none => G
    | some (_, S, nc, tail) =>
      match G.gatherChunks src nc with
      | none => G
      | some pref => G.recvRow src (S, pref ++ tail)

/-- Record pre-streamed chunk `(src, idx)` (if new) and assemble `src`'s row if complete. -/
def Group.recvChunk (src idx : ℕ) (vals : List ConsensusVal) (G : Group) : Group :=
  let G1 :=
    if inPairs (src, idx) (G.chunkMsgs.map Prod.fst) then G
    else { G with chunkMsgs := G.chunkMsgs ++ [((src, idx), vals)] }
  G1.tryAssemble src

/-- Record streamed row header of `src` (if new) and assemble `src`'s row if all chunks are present. -/
def Group.recvStreamRow (src : ℕ) (S : List ℕ) (nc : ℕ) (tail : List ConsensusVal)
    (G : Group) : Group :=
  let G1 :=
    if inNats src (G.streamRows.map Prod.fst) then G
    else { G with streamRows := G.streamRows ++ [(src, S, nc, tail)] }
  G1.tryAssemble src

/-- Record the candidate of `src`, unless one is recorded already. -/
def Lock.recvCand (src : ℕ) (v : ConsensusVal) (L : Lock) : Lock :=
  if inNats src (L.candMsgs.map Prod.fst) then L else { L with candMsgs := L.candMsgs ++ [(src, v)] }

/-- Record the mark of `src`, unless one is recorded already. -/
def Lock.recvMark (src : ℕ) (o : Option ConsensusVal) (L : Lock) : Lock :=
  if inNats src (L.markMsgs.map Prod.fst) then L else { L with markMsgs := L.markMsgs ++ [(src, o)] }

/-- Handle the messages of the lock. -/
def Lock.recv (_n src : ℕ) (p : ByteString) (L : Lock) : Lock :=
  match p with
  | 236 :: q =>
    match ConsensusValSerial.decode q with
    | some v => L.recvCand src v
    | none => L
  | [237] => L.recvMark src none
  | 238 :: q =>
    match ConsensusValSerial.decode q with
    | some v => L.recvMark src (some v)
    | none => L
  | 243 :: q =>
    match ConsensusValSerial.decode q with
    | some v => L.recvCand src v
    | none => L
  | _ => L

/-- Record the vote of `src`, unless one is recorded already. -/
def Fast.recvVote (src : ℕ) (o : Option ConsensusVal) (F : Fast) : Fast :=
  if inNats src (F.voteMsgs.map Prod.fst) then F else { F with voteMsgs := F.voteMsgs ++ [(src, o)] }

/-- Record the input of `src`, unless one is recorded already, resolving any buffered self-vote. -/
def Fast.recvInput (src : ℕ) (v : ConsensusVal) (F : Fast) : Fast :=
  if inNats src (F.inMsgs.map Prod.fst) then F
  else
    let F1 := { F with inMsgs := F.inMsgs ++ [(src, v)] }
    if inNats src F.ownVoteMsgs then F1.recvVote src (some v) else F1

/-- Record a compact self-proposal vote from `src` and resolve it if `src`'s input is already known. -/
def Fast.recvVoteOwn (src : ℕ) (F : Fast) : Fast :=
  let F1 :=
    if inNats src F.ownVoteMsgs then F
    else { F with ownVoteMsgs := F.ownVoteMsgs ++ [src] }
  match F1.inMsgs.find? fun m => decide (m.1 = src) with
  | some (_, v) => F1.recvVote src (some v)
  | none => F1

/-- Record a 1-byte chunk-referenced vote `(idx, pos)` from `src`, resolving it immediately if
chunk `(src, idx)` is already recorded. -/
def Fast.recvChunkVote (src idx pos : ℕ) (F : Fast) : Fast :=
  let F1 :=
    if F.chunkVoteMsgs.any fun m => decide (m.1 = src) && decide (m.2.1 = idx) && decide (m.2.2 = pos) then F
    else { F with chunkVoteMsgs := F.chunkVoteMsgs ++ [(src, idx, pos)] }
  match F1.grp.chunkOf src idx with
  | some c =>
    match c[pos]? with
    | some v => F1.recvVote src (some v)
    | none => F1
  | none => F1

/-- Record pre-row chunk `(src, idx, vals)` (doubling as ping for `idx = 0`) and resolve any
buffered chunk-referenced vote `(src, idx, pos)`. -/
def Fast.recvPreRowChunk (src idx : ℕ) (vals : List ConsensusVal) (F : Fast) : Fast :=
  let F1 := { F with grp := F.grp.recvChunk src idx vals }
  let F2 := if idx = 0 then { F1 with pingMsgs := src :: F1.pingMsgs } else F1
  match F2.grp.chunkOf src idx with
  | some c =>
    match F2.chunkVoteMsgs.find? fun m =>
        decide (m.1 = src) && decide (m.2.1 = idx) && decide (m.2.2 < c.length) with
    | some (_, _, pos) =>
      match c[pos]? with
      | some v => F2.recvVote src (some v)
      | none => F2
    | none => F2
  | none => F2

/-- Handle the messages of the fast choice, among `n` nodes. -/
def Fast.recv (n src : ℕ) (p : ByteString) (F : Fast) : Fast :=
  match p with
  | 231 :: q =>
    match ConsensusValSerial.decode q with
    | some v => F.recvInput src v
    | none => F
  | [232] => { F with pingMsgs := src :: F.pingMsgs }
  | [233] => F.recvVote src none
  | [235] => F.recvVoteOwn src
  | [242] => { F with grp := F.grp.recvState src none }
  | 243 :: q =>
    match ConsensusValSerial.decode q with
    | some v => { F with grp := F.grp.recvState src (some v), lock := F.lock.recvCand src v }
    | none => F
  | [] => { F with grp := F.grp.recvAck src }
  | _ =>
    match decodeChunkVote p with
    | some (idx, pos) => F.recvChunkVote src idx pos
    | none =>
      match decodeVoteSome p with
      | some v => F.recvVote src (some v)
      | none =>
        match decodeRow n p with
        | some b => { F.recvVote src none with grp := F.grp.recvRow src b }
        | none =>
          match decodeStreamRow n p with
          | some (S, nc, tail) => { F.recvVote src none with grp := F.grp.recvStreamRow src S nc tail }
          | none =>
            match decodePreRow p with
            | some (idx, vals) => F.recvPreRowChunk src idx vals
            | none => { F with lock := F.lock.recv n src p }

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

/-- Canonical suffix of `S` whose members send full candidate value lists in their rows; all other
members of `S` send an empty stub row. -/
def rowKeep (S : List ℕ) : List ℕ :=
  (canonNodes S).drop ((canonNodes S).length - fullRowSize)

/-- Candidate values carried by `nid`'s row for group `S`: full filtered `votes` if `nid ∈ rowKeep S`,
or the empty stub list otherwise. -/
def rowValues (nid : ℕ) (S : List ℕ) (v : ConsensusVal) (votes : List ConsensusVal) :
    List ConsensusVal :=
  if inNats nid (rowKeep S) then
    let e := ConsensusValSerial.encode v
    votes.filter fun w => !lexLt e (ConsensusValSerial.encode w)
  else []

/-- Number of leading participants that can never belong to `rowKeep S` for any quorum `S`. -/
def preRowSkipCount : ℕ :=
  match Byzantine.ConsensusCommittee.quorums with
  | q :: _ => q.length - fullRowSize
  | [] => 0

/-- Leading participants skipped from pre-row streaming. -/
def preRowSkip : List ℕ := participants.take preRowSkipCount

/-- Maximum number of pre-row chunks streamed before voting. -/
def preRowCap : ℕ := 4

/-- Milestone spacing for pre-row chunk streaming. -/
def preRowStep : ℕ := participants.length

/-- Minimum size of a weak quorum (`f + 1` in `StandardConfig f`), guaranteeing at least one honest
member in any set of that size. -/
def weakQuorumSize : ℕ :=
  match Byzantine.ConsensusCommittee.weakQuorums with
  | q :: _ => q.length
  | [] => 0

/-- Leading byte of the serialized value `v`, or `0` if empty. -/
def firstByte (v : ConsensusVal) : ℕ :=
  match ConsensusValSerial.encode v with
  | b :: _ => b.toNat
  | [] => 0

/-- Uniform rank `0..9` of `v` used to pace input broadcast with `0..9` distinct CRH evaluations.
Smaller values are broadcast earlier so participants receive inputs in value order without wire
padding. Single-node committees broadcast immediately (`rank = 0`). -/
def inputRank (v : ConsensusVal) : ℕ :=
  if participants.length ≤ 1 then 0
  else
    let b := firstByte v
    if b < 25 then 0
    else if b < 51 then 1
    else if b < 77 then 2
    else if b < 103 then 3
    else if b < 129 then 4
    else if b < 155 then 5
    else if b < 181 then 6
    else if b < 207 then 7
    else if b < 232 then 8
    else 9

omit [Byzantine.ConsensusCommittee] in
theorem inputRank_le (v : ConsensusVal) : inputRank v ≤ paceDelay := by
  unfold inputRank paceDelay
  split_ifs
  · omega
  · dsimp only
    split_ifs <;> omega

/-- Leading 16-bit big-endian key of `v` used to prioritize the smallest unstreamed values. -/
def head16 (v : ConsensusVal) : ℕ :=
  match ConsensusValSerial.encode v with
  | b0 :: b1 :: _ => b0.toNat * 256 + b1.toNat
  | [b0] => b0.toNat * 256
  | [] => 0

/-- Insert `x` into a list ordered by `head16`. -/
def insertByHead16 (x : ConsensusVal) : List ConsensusVal → List ConsensusVal
  | [] => [x]
  | y :: ys =>
    if head16 x ≤ head16 y then x :: y :: ys
    else y :: insertByHead16 x ys

/-- Insertion sort of `l` by `head16`. -/
def sortByHead16 : List ConsensusVal → List ConsensusVal
  | [] => []
  | x :: xs => insertByHead16 x (sortByHead16 xs)

/-- Milestone vote counts for pre-row chunk streaming (`[9, 16, 22, 28]` for `n = 7`). -/
def preRowMilestone (nc : ℕ) : ℕ :=
  match nc with
  | 0 => participants.length + 2
  | 1 => 2 * participants.length + 2
  | 2 => 3 * participants.length + 1
  | _ => 4 * participants.length

/-- Milestone vote count at which stub-only participants stream one compact chunk for 1-byte
chunk-referenced voting (`26` for `n = 7`). -/
def preRowNode0Milestone : ℕ := 3 * participants.length + 5

/-- Maximum number of smallest unstreamed values sent in the final pre-row chunk or stub-only
compact chunk. -/
def preRowFinalCap : ℕ := 4

/-- Leading-byte cap for pre-row streaming chunks `0..2`; values at or above this threshold remain
eligible for the final sorted pre-row chunk and streamed-row tail. -/
def preRowByteCap : ℕ := 195

/-- Values in `votes` at or below `v` and below `preRowByteCap` that have not already been streamed
in `sentChunks`. -/
def nextPreRowVals (v : ConsensusVal) (votes : List ConsensusVal)
    (sentChunks : List (List ConsensusVal)) : List ConsensusVal :=
  let e := ConsensusValSerial.encode v
  votes.filter fun w => !lexLt e (ConsensusValSerial.encode w) &&
    decide (firstByte w < preRowByteCap) &&
    !(sentChunks.any fun c => isValid c w)

/-- Values in `votes` at or below `v` that have not already been streamed in `sentChunks`. -/
def nextChunkVals (v : ConsensusVal) (votes : List ConsensusVal)
    (sentChunks : List (List ConsensusVal)) : List ConsensusVal :=
  let e := ConsensusValSerial.encode v
  votes.filter fun w => !lexLt e (ConsensusValSerial.encode w) &&
    !(sentChunks.any fun c => isValid c w)

/-- Values in `votes` strictly below `v` (used by stub-only participants whose own value already
uses `encodeVoteOwn`). -/
def nextStrictChunkVals (v : ConsensusVal) (votes : List ConsensusVal) : List ConsensusVal :=
  let e := ConsensusValSerial.encode v
  votes.filter fun w => lexLt (ConsensusValSerial.encode w) e

/-- At least two validated inputs have arrived (ensuring local validation has populated `votes`)
and an authenticated advertisement already names the least value in `votes`. -/
def validatedMinimumAdvertised (c : List (ℕ × ConsensusVal)) (votes : List ConsensusVal) : Bool :=
  decide (2 ≤ c.length) &&
    match minVal votes with
    | some v => isValid (c.map Prod.snd) v
    | none => false

/-- The node can vote without waiting for the last input: it has valid inputs `c` of all participants
but one unique missing participant `m`, and the already-arrived remote inputs witness via CRH pacing
order that `m`'s input rank strictly exceeds the rank of the current minimum. -/
def Fast.early (nid : ℕ) (c : List (ℕ × ConsensusVal)) (F : Fast) : Bool :=
  if decide (c.length + 1 = participants.length) && decide (F.inMsgs.length = c.length) then
    let missing := participants.filter fun j => !(c.any fun e => decide (e.1 = j))
    match missing, minVal (c.map Prod.snd) with
    | [m], some vmin =>
      let rmin := inputRank vmin
      let kmMinus1 := if nid < m then nid + 1 else nid
      let reqAny := (kmMinus1 * 10880 + 500 * rmin + 1000) / 20500 + 1
      let remotes := F.inMsgs.filter fun e => decide (e.1 ≠ nid)
      let anyStrong := remotes.any fun e => decide (rmin + reqAny ≤ inputRank e.2)
      let honestBound :=
        let good := (remotes.filter fun e =>
          let req := if decide (m < nid) || decide (nid < e.1) then 1 else 2
          decide (rmin + req ≤ inputRank e.2)).length
        decide (0 < weakQuorumSize) && decide (weakQuorumSize ≤ good)
      anyStrong || honestBound
    | _, _ => false
  else false

/-- Cast the vote: for the smallest input once the inputs of all participants are there and valid (or
all but one when CRH pacing witnesses that the missing input exceeds the current minimum); a row if
the node has the valid inputs of a quorum and either its ping has come back to it, an input of every
participant is recorded, or an unvalidated input has arrived; a blank vote if it has the TRO output
of round `0`. -/
def Fast.castVote (nid : ℕ) (proposal : Option ConsensusVal) (votes : List ConsensusVal)
    (tro : Bool) (F : Fast) : Fast × List ByteString :=
  match F.vote with
  | some _ => (F, [])
  | none =>
    let c := F.validInputs votes
    if tro then ({ F with vote := some none }, [encodeVote none])
    else if decide (c.length = participants.length) || F.early nid c ||
        validatedMinimumAdvertised c votes then
      let mv := minVal (c.map Prod.snd)
      let pkt :=
        match mv with
        | some v =>
          let ownOk :=
            match proposal with
            | some pv => F.inSent && bytesEqual (ConsensusValSerial.encode v) (ConsensusValSerial.encode pv)
            | none => false
          if ownOk then encodeVoteOwn
          else
            match findChunkVal v F.grp.sentChunks with
            | some (idx, pos) => encodeChunkVote idx pos
            | none => encodeVote (some v)
        | none => encodeVote none
      ({ F with vote := some mv }, [pkt])
    else if F.ready votes && (inNats nid F.pingMsgs || decide (participants.length ≤ F.inMsgs.length) ||
        F.inMsgs.any fun m => !isValid votes m.2) then
      match minVal (c.map Prod.snd) with
      | some v =>
        let S := c.map Prod.fst
        if inNats nid (rowKeep S) then
          let nc := F.grp.sentChunks.length
          if nc = 0 then
            let r : Row := (S, rowValues nid S v votes)
            ({ F with vote := some none, grp := { F.grp with row := some r } }, [encodeCast r])
          else
            let tail := nextChunkVals v votes F.grp.sentChunks
            let r : Row := (S, F.grp.sentChunks.flatten ++ tail)
            ({ F with vote := some none, grp := { F.grp with row := some r } },
              [encodeStreamRow S nc tail])
        else
          let r : Row := (S, [])
          ({ F with vote := some none, grp := { F.grp with row := some r } }, [encodeCast r])
      | none => ({ F with vote := some none }, [encodeVote none])
    else (F, [])

/-- The participants whose row was received and satisfies `p`. -/
def Group.casters (p : Row → Bool) (G : Group) : List ℕ :=
  participants.filter fun n => G.rowMsgs.any fun m => decide (m.1 = n) && p m.2

/-- The participants whose state was received and satisfies `p`. -/
def Group.states (p : Option ConsensusVal → Bool) (G : Group) : List ℕ :=
  participants.filter fun n => G.stateMsgs.any fun m => decide (m.1 = n) && p m.2

/-- The values of `l` that are in `k` too. -/
def common (l k : List ConsensusVal) : List ConsensusVal := l.filter fun v => isValid k v

/-- The members of `S` from which a row for `S` has been received. -/
def Fast.rowSenders (S : List ℕ) (F : Fast) : List ℕ :=
  (F.grp.rowMsgs.filter fun m => inNats m.1 S && decide (m.2.1 = S)).map Prod.fst

/-- The lists of the rows for `S` received from full-row members (`rowKeep S`), as `(sender, list)`. -/
def Fast.lists (S : List ℕ) (F : Fast) : List (ℕ × List ConsensusVal) :=
  (F.grp.rowMsgs.filter fun m => inNats m.1 (rowKeep S) && decide (m.2.1 = S)).map fun m => (m.1, m.2.2)

/-- The reports of the members of `S` certify `v`: each has voted for `v` or cast a row for `S`,
every full-row member in `rowKeep S` that cast a row has `v` in its list, and `v` is the smallest
common value of every two of those full lists. -/
def Fast.certifies (S : List ℕ) (v : ConsensusVal) (F : Fast) : Bool :=
  let R := F.rowSenders S
  let L := F.lists S
  (S.all fun j => inNats j (F.voters (isVoteFor v)) || inNats j R) &&
    L.all fun a => isValid a.2 v &&
      L.all fun b => decide (a.1 = b.1) || isVoteFor v (minVal (common a.2 b.2))

/-- The values that the reports of the members of `S` can certify: that of a vote, or the smallest common
value of two lists. -/
def Fast.targets (S : List ℕ) (F : Fast) : Option ConsensusVal :=
  match (F.voteMsgs.filter fun m => inNats m.1 S).findSome? Prod.snd with
  | some v => some v
  | none =>
    match F.lists S with
    | a :: b :: _ => minVal (common a.2 b.2)
    | _ => none

/-- The commit value that the node can make: a value voted for by a quorum, or certified by the
reports of any quorum `S` with a row received. -/
def Fast.commit (F : Fast) : Option ConsensusVal :=
  match (F.voteMsgs.filterMap Prod.snd).find? fun v => isQuorumB (F.voters (isVoteFor v)) with
  | some v => some v
  | none =>
    (F.grp.rowMsgs.map fun m => m.2.1).findSome? fun S =>
      if isQuorumB S then
        (F.targets S).filter fun v => F.certifies S v
      else none

/-- Fix the state of the node: its commit value, if it can make one (sending a 1-byte ack on the
fast path, and deferring the full state until TRO fallback). With the TRO output of round `0`, a
node that has not committed gives up, and a committed node that only sent an ack broadcasts its
full state. -/
def Fast.fix (_nid : ℕ) (tro : Bool) (F : Fast) : Fast × List ByteString :=
  match F.grp.state with
  | some (some v) =>
    if tro && !F.grp.stateSent then
      ({ F with grp := { F.grp with stateSent := true } }, [encodeState (some v)])
    else (F, [])
  | some none => (F, [])
  | none =>
    match F.commit with
    | some v =>
      if !tro && !F.grp.stateSent then
        ({ F with grp := { F.grp with state := some (some v), stateSent := false } }, [encodeAck])
      else
        ({ F with grp := { F.grp with state := some (some v), stateSent := true } }, [encodeState (some v)])
    | none =>
      if tro then
        ({ F with grp := { F.grp with state := some none, stateSent := true } }, [encodeState none])
      else (F, [])

/-- A value decided by the group stage: witnessed either by the node's own commit to `v` or by full
commits for `v` from a weak quorum, together with full commits for `v` or compact commit acks from a
quorum. -/
def Group.decided (G : Group) : Option ConsensusVal :=
  let cands := match G.state with
    | some (some v) => v :: G.stateMsgs.filterMap Prod.snd
    | _ => G.stateMsgs.filterMap Prod.snd
  cands.find? fun v =>
    (isVoteFor v G.state.join || isWeakQuorumB (G.states (isVoteFor v))) &&
    isQuorumB (participants.filter fun j => inNats j (G.states (isVoteFor v)) || inNats j G.ackMsgs)

/-- The participants that have voted for `v` or cast a row. -/
def Fast.backers (v : ConsensusVal) (F : Fast) : List ℕ :=
  participants.filter fun n =>
    inNats n (F.voters (isVoteFor v)) || inNats n (F.grp.casters fun _ => true)

/-- The committed values received against which no quorum has another state. -/
def Group.open (G : Group) : List ConsensusVal :=
  (G.stateMsgs.filterMap Prod.snd).filter fun v =>
    !isQuorumB (G.states fun o => !isVoteFor v o)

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
  F.unanimous <|> (F.grp.decided <|> (F.lock.unanimous <|> F.lock.decided))

/-- The message carrying the input of the node, once its CRH-paced rank delay has elapsed. -/
def Fast.sendInput (proposal : Option ConsensusVal) (F : Fast) : Fast × List ByteString :=
  match F.inSent, proposal with
  | false, some v =>
    if decide (inputRank v ≤ F.paceTicks) then
      ({ F with inSent := true }, [encodeInput v])
    else
      ({ F with paceTicks := F.paceTicks + 1 }, [])
  | _, _ => (F, [])

/-- Advertise the application proposal once locally validated. A multi-member committee may begin
with the oldest locally validated value before or while the application proposal is awaiting
validation. -/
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
    · rw [ite_eq_left hv] at h
      have hvalue := Option.some.inj h
      subst v
      exact ⟨hv, .inl hp⟩
    · by_cases hm : 1 < participants.length
      · rw [ite_eq_right hv, ite_eq_left hm] at h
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

/-- Stream pre-row chunks of valid votes during validation, with chunk 0 doubling as the ping
(falling back to `encodePing` for stub-only participants in `preRowSkip`, or if the node has
already voted or has no advertisement). -/
def Fast.sendPreRow (nid : ℕ) (proposal : Option ConsensusVal) (votes : List ConsensusVal)
    (F : Fast) : Fast × List ByteString :=
  if !F.pingSent && (decide (preRowMilestone 0 ≤ votes.length) ||
      decide (2 ≤ (F.validInputs votes).length) || F.ready votes) then
    if inNats nid preRowSkip then ({ F with pingSent := true }, [encodePing])
    else
      match F.vote, proposal with
      | none, some v =>
        if F.grp.sentChunks.isEmpty then
          let chunk := nextPreRowVals v votes []
          ({ F with pingSent := true, grp := { F.grp with sentChunks := [chunk] } },
            [encodePreRow 0 chunk])
        else ({ F with pingSent := true }, [encodePing])
      | _, _ => ({ F with pingSent := true }, [encodePing])
  else if inNats nid preRowSkip then
    match F.vote, proposal with
    | none, some v =>
      if F.grp.sentChunks.isEmpty && decide (preRowNode0Milestone ≤ votes.length) then
        let chunk := (sortByHead16 (nextStrictChunkVals v votes)).take preRowFinalCap
        if chunk.isEmpty then (F, [])
        else ({ F with grp := { F.grp with sentChunks := [chunk] } }, [encodePreRow 0 chunk])
      else (F, [])
    | _, _ => (F, [])
  else
    match F.vote, proposal with
    | none, some v =>
      let nc := F.grp.sentChunks.length
      if decide (1 ≤ nc) && decide (nc < preRowCap) &&
          decide (preRowMilestone nc ≤ votes.length) then
        let chunk :=
          if decide (nc + 1 = preRowCap) then
            (sortByHead16 (nextChunkVals v votes F.grp.sentChunks)).take preRowFinalCap
          else
            nextPreRowVals v votes F.grp.sentChunks
        ({ F with grp := { F.grp with sentChunks := F.grp.sentChunks ++ [chunk] } },
          [encodePreRow nc chunk])
      else (F, [])
    | _, _ => (F, [])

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
  | some (some v), true => some v
  | some none, _ =>
    if isQuorumB (s.fast.grp.states fun _ => true) then
      match s.fast.grp.open with
      | [] => s.fallback
      | v :: l =>
        if isValid s.validVotes v && l.all (fun w => isVoteFor v (some w)) &&
            isWeakQuorumB (s.fast.backers v) then some v
        else none
    else none
  | _, _ => none

/-- A newly broadcast full positive commit already carries its sender's candidate. -/
def Lock.carriedCandidate (fresh : Bool) (o : Option (Option ConsensusVal)) (q : ByteString) : Bool :=
  match fresh, o with
  | true, some (some v) => q == encodeCand v
  | _, _ => false

/-- The step of the fast choice at a send: fix the state of the group decision and send the new
messages. -/
def Node.fastSend (nid : ℕ) (s : Node) : Node × List ByteString :=
  let tro := (s.troOutputs.lookup 0).isSome
  let p0 := s.fast.fix nid tro
  let p1 := p0.1.sendInput s.advertisement
  let p2 := p1.1.castVote nid s.ownReference s.validVotes tro
  let p3 := p2.1.sendPreRow nid s.advertisement s.validVotes
  let p4 := p3.1.lock.send (Node.candInput { s with fast := p3.1 }) tro
  let lockPackets :=
    p4.2.filter fun q => !Lock.carriedCandidate (!s.fast.grp.stateSent && p0.1.grp.stateSent) p0.1.grp.state q
  let boot := p3.1.vote.isSome && isQuorumB (p3.1.voters fun _ => true)
  let ticks := if boot && decide (p3.1.bootTicks < bootDelay) then p3.1.bootTicks + 1 else p3.1.bootTicks
  ({ s with fast := { p3.1 with lock := p4.1, bootTicks := ticks } },
    p0.2 ++ p1.2 ++ p2.2 ++ p3.2 ++ lockPackets)

/-- Service the activated rounds once the node has voted, has the votes of a quorum, and has waited
`bootDelay` send steps so the fast path can finish without contention. -/
def Node.rounds (s : Node) : List ℕ :=
  if s.fast.vote.isSome && isQuorumB (s.fast.voters fun _ => true) &&
      decide (bootDelay ≤ s.fast.bootTicks) then
    List.range (s.actRound + 1)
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
  crhCallEval _ s :=
    (s, if !s.fast.inSent && decide (0 < s.fast.paceTicks) then [encodeNat s.fast.paceTicks] else [])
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
