import Consensus.Parameters
import ConsensusCandidate.Specs.RBCImpl
import ConsensusCandidate.ProposalSelection.BinaryAgreement

/-!
# Proposal selection through parallel binary agreement

Each participant reliably broadcasts its proposal. A node inputs true to the
corresponding binary instance after the proposal is locally available and validated.
After observing the first true result, the node inputs false to the remaining
unstarted instances. It returns the proposal for the first true instance in public
participant order once all binary results and local validation are available.
-/

open Serialize

namespace ConsensusCandidate.ProposalSelection

/-- Reliable-broadcast tags distinguish proposal messages from the three voting phases. -/
def phaseTag : Phase → UInt8
  | .estimate => 1
  | .preference => 2
  | .finalVote => 3

def ballotTag (owner round : ℕ) (phase : Phase) : ByteString :=
  phaseTag phase :: (encodeNat owner ++ encodeNat round)

private def parseBallotTag : ByteString → Option (ℕ × ℕ × Phase)
  | [] => none
  | head :: rest => do
    let phase ← match head with
      | 1 => some Phase.estimate
      | 2 => some Phase.preference
      | 3 => some Phase.finalVote
      | _ => none
    let (owner, suffix) ← decodeNat rest
    let (round, suffix) ← decodeNat suffix
    if suffix.isEmpty then some (owner, round, phase) else none

/-- Require the exact encoder output for a parsed tag. This prevents several
reliable-broadcast instances from naming the same logical ballot. -/
def decodeBallotTag (tag : ByteString) : Option (ℕ × ℕ × Phase) :=
  (parseBallotTag tag).filter fun (owner, round, phase) => decide (tag = ballotTag owner round phase)

def ballotPayload : Option Bool → ByteString
  | some false => [0]
  | some true => [1]
  | none => [2]

def decodeBallotPayload : ByteString → Option (Option Bool)
  | [0] => some (some false)
  | [1] => some (some true)
  | [2] => some none
  | _ => none

@[simp] theorem decodeBallotTag_ballotTag (owner round : ℕ) (phase : Phase) :
    decodeBallotTag (ballotTag owner round phase) = some (owner, round, phase) := by
  have hr := decodeNat_encodeNat round []
  rw [List.append_nil] at hr
  cases phase <;> simp [decodeBallotTag, parseBallotTag, ballotTag, phaseTag, decodeNat_encodeNat, hr]

theorem decodeBallotTag_canonical {tag : ByteString} {owner round : ℕ} {phase : Phase}
    (h : decodeBallotTag tag = some (owner, round, phase)) : tag = ballotTag owner round phase :=
  of_decide_eq_true (Option.filter_eq_some_iff.1 h).2

@[simp] theorem decodeBallotPayload_ballotPayload (vote : Option Bool) :
    decodeBallotPayload (ballotPayload vote) = some vote := by
  rcases vote with _ | bit
  · rfl
  · cases bit <;> rfl

theorem decodeBallotPayload_canonical {payload : ByteString} {vote : Option Bool}
    (h : decodeBallotPayload payload = some vote) : payload = ballotPayload vote := by
  unfold decodeBallotPayload at h
  split at h <;> cases h <;> rfl

/-- Progress announcements only request more activations. They never justify
an estimate, adoption, or decision. -/
def progressPayload (owner round : ℕ) : ByteString := encodeNat owner ++ encodeNat round

def decodeProgress (payload : ByteString) : Option (ℕ × ℕ) := do
  let (owner, rest) ← decodeNat payload
  let (round, suffix) ← decodeNat rest
  if suffix.isEmpty then some (owner, round) else none

@[simp] theorem decodeProgress_payload (owner round : ℕ) :
    decodeProgress (progressPayload owner round) = some (owner, round) := by
  have hr := decodeNat_encodeNat round []
  rw [List.append_nil] at hr
  simp [decodeProgress, progressPayload, decodeNat_encodeNat, hr]

/-- `decision` is the first decided round and its bit. A node completes one
additional round so peers can collect the evidence even after it has a decision. -/
structure BinaryInstance where
  round : ℕ := 0
  stage : Stage := .collectEstimates
  decision : Option (ℕ × Bool) := none

variable [ConsensusInputConfig]

structure Node where
  ownProposal : Option ConsensusVal := none
  validVotes : List ConsensusVal := []
  proposals : List (ℕ × ConsensusVal) := []
  instances : List (ℕ × BinaryInstance) := []
  inbox : List ((ℕ × ℕ) × RoundVotes) := []
  outgoing : List (ByteString × ByteString) := []
  pendingProgress : List (ℕ × ℕ) := []
  reportedRounds : List ((ℕ × ℕ) × ℕ) := []
  cursor : ℕ := 0
  hasReturned : Bool := false

namespace Node

variable [ConsensusValSerial]

/-- Updating the instance record leaves other owners' states unchanged. -/
def putInstance (s : Node) (owner : ℕ) (i : BinaryInstance) : Node :=
  { s with instances := (owner, i) :: s.instances.filter (·.1 != owner) }

def emit (s : Node) (owner round : ℕ) (phase : Phase) (vote : Option Bool) : Node :=
  { s with outgoing := (ballotTag owner round phase, ballotPayload vote) :: s.outgoing
           pendingProgress := if phase == .estimate then (owner, round) :: s.pendingProgress
             else s.pendingProgress }

def recordRound (s : Node) (owner round sender : ℕ) (phase : Phase) (vote : Option Bool) : Node :=
  let key := (owner, round)
  let previous := (s.inbox.lookup key).getD {}
  let votes := previous.record phase sender vote
  { s with inbox := (key, votes) :: s.inbox.filter (·.1 != key) }

def deliver (committee : List ℕ) (id : RbcId) (payload : ByteString) (s : Node) : Node :=
  if !committee.contains id.1 then s
  else if id.2 == [0] then
    match ConsensusValSerial.decode payload with
    | some value => { s with proposals := remember id.1 value s.proposals }
    | none => s
  else
    match decodeBallotTag id.2, decodeBallotPayload payload with
    | some (owner, round, phase), some vote =>
      if committee.contains owner then s.recordRound owner round id.1 phase vote else s
    | _, _ => s

def receiveProgress (committee : List ℕ) (msg : Message) (s : Node) : Node :=
  match decodeProgress msg.2 with
  | none => s
  | some (owner, round) =>
    if committee.contains msg.1 && committee.contains owner then
      let key := (owner, msg.1)
      let round := max round ((s.reportedRounds.lookup key).getD 0)
      { s with reportedRounds := (key, round) :: s.reportedRounds.filter (·.1 != key) }
    else s

/-- A weak quorum of distinct senders must support the activation height. Any
such quorum includes an honest sender, so Byzantine heights alone cannot expand
an honest node's activation range. -/
def activationRound (committee : List ℕ) (f owner : ℕ) (s : Node) : ℕ :=
  let localRound := ((s.instances.lookup owner).getD {}).round
  s.reportedRounds.foldl (fun best report =>
    if report.1.1 != owner || report.2 ≤ best then best else
      let supporters := committee.filter fun sender =>
        ((s.reportedRounds.lookup (owner, sender)).getD 0) ≥ report.2
      if hasBlockingSet f supporters then report.2 else best) localRound

def activations (committee : List ℕ) (f : ℕ) (s : Node) : List RbcId :=
  let ballots := committee.flatMap fun owner =>
    let round := s.activationRound committee f owner
    (List.range (round + 1)).flatMap fun r =>
      [ballotTag owner r .estimate, ballotTag owner r .preference, ballotTag owner r .finalVote]
  committee.flatMap fun sender => (sender, [0]) :: ballots.map fun tag => (sender, tag)

def broadcasts (s : Node) : List (ByteString × ByteString) :=
  (s.ownProposal.map fun value => ([0], ConsensusValSerial.encode value)).toList ++
    s.outgoing.filter fun entry => entry.1 != [0]

end Node

/-- A local transition either has one outcome or flips one fresh unbiased bit. -/
inductive LocalAction where
  | deterministic (next : Node)
  | uniformBit (zero one : Node)

namespace LocalAction

def outcomes : LocalAction → Dist Node
  | .deterministic next => [(next, 1)]
  | .uniformBit zero one => [(zero, 1 / 2), (one, 1 / 2)]

theorem outcomes_valid (action : LocalAction) : DistProbValid action.outcomes := by
  cases action with
  | deterministic next => exact dist_prob_valid_single next
  | uniformBit zero one =>
    simp only [outcomes, DistProbValid, List.mem_cons, forall_eq_or_imp,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num

end LocalAction

namespace Node

def decisionFor (s : Node) (owner : ℕ) : Option (ℕ × Bool) := do
  let i ← s.instances.lookup owner
  let verdict ← i.decision
  pure (owner, verdict.2)

def hasAccepted (s : Node) : Bool :=
  s.instances.any fun entry => s.decisionFor entry.1 == some (entry.1, true)

def initialEstimate (s : Node) (owner : ℕ) : Option Bool :=
  if (s.proposals.lookup owner).any (fun value => decide (value ∈ s.validVotes)) then some true
  else if s.hasAccepted then some false else none

def closeRound (s : Node) (owner : ℕ) (i : BinaryInstance) (next : Bool) (decided : Bool) : Node :=
  let result := if decided then i.decision.or (some (i.round, next)) else i.decision
  if result.any (fun verdict => decide (verdict.1 < i.round)) then
    s.putInstance owner { i with stage := .finished }
  else
    let subsequent : BinaryInstance := ⟨i.round + 1, .collectEstimates, result⟩
    (s.putInstance owner subsequent).emit owner subsequent.round .estimate (some next)

def advanceOwner (committee : List ℕ) (f : ℕ) (s : Node) (owner : ℕ) : LocalAction :=
  match s.instances.lookup owner with
  | none =>
    match s.initialEstimate owner with
    | some bit => .deterministic ((s.putInstance owner {}).emit owner 0 .estimate (some bit))
    | none => .deterministic s
  | some i =>
    let votes := (s.inbox.lookup (owner, i.round)).getD {}
    match roundAction committee f i.stage votes with
    | .wait => .deterministic s
    | .broadcast phase vote =>
      let nextStage := if phase == .preference then Stage.collectPreferences else .collectFinalVotes
      .deterministic ((s.putInstance owner { i with stage := nextStage }).emit owner i.round phase vote)
    | .decide bit => .deterministic (s.closeRound owner i bit true)
    | .adopt bit => .deterministic (s.closeRound owner i bit false)
    | .sample => .uniformBit (s.closeRound owner i false false) (s.closeRound owner i true false)

/-- Recover the highest current or later round whose final votes already pass the standard
round-finishing checks. The evidence is held locally and comes from reliable
broadcasts, rather than the progress announcements that enabled activation. -/
def recovery (committee : List ℕ) (f owner currentRound : ℕ) (s : Node) : Option (ℕ × Action) :=
  s.inbox.foldl (fun best entry =>
    let (key, votes) := entry
    if key.1 != owner || key.2 < (best.map Prod.fst).getD currentRound then best else
      match finishAction committee f (votes.eligibleFinalVotes committee f) with
      | .decide bit => some (key.2, .decide bit)
      | .adopt bit => some (key.2, .adopt bit)
      | .sample => some (key.2, .sample)
      | _ => best) none

def recoverOrAdvance (committee : List ℕ) (f : ℕ) (s : Node) (owner : ℕ) : LocalAction :=
  let ordinary := fun _ : Unit => s.advanceOwner committee f owner
  match s.instances.lookup owner with
  | none => ordinary ()
  | some i =>
    if i.decision.isSome then ordinary () else
      match s.recovery committee f owner i.round with
      | some (round, .decide bit) => .deterministic (s.closeRound owner { i with round } bit true)
      | some (round, .adopt bit) => .deterministic (s.closeRound owner { i with round } bit false)
      | some (round, .sample) => .uniformBit (s.closeRound owner { i with round } false false)
          (s.closeRound owner { i with round } true false)
      | _ => ordinary ()

/-- Cycle over every proposal owner. At most one binary round samples a bit per local step. -/
def advance (committee : List ℕ) (f : ℕ) (s : Node) : LocalAction :=
  let next := { s with cursor := s.cursor + 1 }
  match committee[s.cursor % committee.length]? with
  | some owner => next.recoverOrAdvance committee f owner
  | none => .deterministic next

/-- Choose the proposal as soon as its binary verdict vector and payload are available. -/
def selected (committee : List ℕ) (s : Node) : Option ConsensusVal := do
  let decisions ← committee.mapM s.decisionFor
  let winner ← decisions.find? Prod.snd
  s.proposals.lookup winner.1

def result (committee : List ℕ) (s : Node) : Option ConsensusVal :=
  (s.selected committee).filter fun value => decide (value ∈ s.validVotes)

end Node

/-- Candidate implementation over the existing verified reliable-broadcast abstraction. -/
def withReliableBroadcast [ConsensusValSerial] (f : ℕ) : MvaImplWithRBC where
  NodeState := Node
  nodeInit _ := {}
  addValidVote _ v s := { s with validVotes := v :: s.validVotes }
  propose _ v s := { s with ownProposal := s.ownProposal.or (some v) }
  handleMsg _ msg s := s.receiveProgress (List.range (3 * f + 1)) msg
  localStep _ s := (s.advance (List.range (3 * f + 1)) f).outcomes
  localStep_valid _ s := (s.advance (List.range (3 * f + 1)) f).outcomes_valid
  send _ s := ({ s with pendingProgress := [] }, s.pendingProgress.map fun e => progressPayload e.1 e.2)
  asksActivate _ s := (s, [])
  asksDeal _ s := (s, [])
  asksReconstruct _ s := (s, [])
  asksCallEval _ s := (s, [])
  crhCallEval _ s := (s, [])
  asksHandleDelivDeal _ _ s := s
  asksHandleDelivEval _ _ _ s := s
  crhHandleDelivEval _ _ _ s := s
  tryReturn _ s := s.result (List.range (3 * f + 1))
  markReturned _ s := { s with hasReturned := true }
  rbcActivate _ s := (s, s.activations (List.range (3 * f + 1)) f)
  rbcBroadcast _ s := (s, s.broadcasts)
  rbcHandleDeliver _ id payload s := s.deliver (List.range (3 * f + 1)) id payload

end ConsensusCandidate.ProposalSelection

namespace ConsensusCandidate.ProposalSelection

/-- The independent executable entry point. It uses local coins and Bracha reliable
broadcast and does not invoke the Das MVA implementation. -/
def protocol (p : Consensus.Parameters) : @MvaImpl p.input :=
  letI : ConsensusInputConfig := p.input
  letI : ConsensusValSerial := p.serialization
  letI : ConsensusParticipant := Byzantine.standardParticipant p.f
  letI : Byzantine.ConsensusCommittee := Byzantine.standardCommittee p.f
  (withReliableBroadcast p.f).withBracha

end ConsensusCandidate.ProposalSelection
