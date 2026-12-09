import Consensus.Model.ConfigByzantineStandard
import Consensus.Model.Distributions

/-!
# Validated local-coin binary agreement

A round has three reliable-broadcast phases. A preference needs a blocking set
of estimates for its bit. A final vote for a bit needs a quorum of preferences
for that bit. An abstention needs a quorum of preferences containing both bits.
The evidence is reconstructed locally from reliable broadcasts, so the sender
need not transmit a certificate and different nodes can validate at different times.

After a quorum of eligible final votes, a quorum for one bit decides it and a
blocking set for that bit carries it to the next round. All other cases use a
fresh local coin. This separates the threshold evidence from the probabilistic
transition, so safety does not depend on whether the coins agree.
-/

namespace ConsensusCandidate.ProposalSelection

inductive Phase where
  | estimate
  | preference
  | finalVote
  deriving DecidableEq, BEq

/-- `none` is an abstention, which is only legal in the final-vote phase. -/
structure RoundVotes where
  estimates : List (ℕ × Bool) := []
  preferences : List (ℕ × Bool) := []
  finalVotes : List (ℕ × Option Bool) := []

/-- Count the distinct senders whose first broadcast in a phase satisfies `p`. -/
def voters {α : Type} (committee : List ℕ) (messages : List (ℕ × α)) (p : α → Bool) : List ℕ :=
  committee.filter fun sender => (messages.lookup sender).any p

/-- Ignore a duplicate delivery in the same reliable-broadcast instance. -/
def remember {α : Type} (sender : ℕ) (value : α) (messages : List (ℕ × α)) : List (ℕ × α) :=
  if (messages.lookup sender).isSome then messages else (sender, value) :: messages

def hasQuorum (f : ℕ) (senders : List ℕ) : Bool :=
  decide (2 * f + 1 ≤ senders.length)

def hasBlockingSet (f : ℕ) (senders : List ℕ) : Bool :=
  decide (f + 1 ≤ senders.length)

namespace RoundVotes

def record (votes : RoundVotes) (phase : Phase) (sender : ℕ) (bit : Option Bool) : RoundVotes :=
  match phase, bit with
  | .estimate, some value => { votes with estimates := remember sender value votes.estimates }
  | .preference, some value => { votes with preferences := remember sender value votes.preferences }
  | .finalVote, value => { votes with finalVotes := remember sender value votes.finalVotes }
  | _, _ => votes

def supports (committee : List ℕ) (f : ℕ) (round : RoundVotes) (bit : Bool) : Bool :=
  hasBlockingSet f (voters committee round.estimates (· == bit))

def eligiblePreferences (committee : List ℕ) (f : ℕ) (round : RoundVotes) : List (ℕ × Bool) :=
  round.preferences.filter fun entry => round.supports committee f entry.2

def eligibleFinalVotes (committee : List ℕ) (f : ℕ) (round : RoundVotes) :
    List (ℕ × Option Bool) :=
  let preferences := round.eligiblePreferences committee f
  let forBit := fun bit => voters committee preferences (· == bit)
  round.finalVotes.filter fun entry =>
    match entry.2 with
    | some bit => hasQuorum f (forBit bit)
    | none => hasQuorum f (voters committee preferences fun _ => true) &&
        !(forBit false).isEmpty && !(forBit true).isEmpty

end RoundVotes

inductive Stage where
  | collectEstimates
  | collectPreferences
  | collectFinalVotes
  | finished
  deriving DecidableEq, BEq

inductive Action where
  | wait
  | broadcast (phase : Phase) (vote : Option Bool)
  | decide (bit : Bool)
  | adopt (bit : Bool)
  | sample
  deriving DecidableEq

/-- Decide, carry a supported bit, or sample once a quorum of eligible final votes is present. -/
def finishAction (committee : List ℕ) (f : ℕ) (finals : List (ℕ × Option Bool)) : Action :=
  if hasQuorum f (voters committee finals fun _ => true) then
    let zeros := voters committee finals (· == some false)
    let ones := voters committee finals (· == some true)
    if hasQuorum f zeros then .decide false
    else if hasQuorum f ones then .decide true
    else if hasBlockingSet f zeros then .adopt false
    else if hasBlockingSet f ones then .adopt true
    else .sample
  else .wait

/-- A completed estimate collection always supports some bit. A valid final vote
for a bit is unique across views by intersection of the preference quorums. -/
def roundAction (committee : List ℕ) (f : ℕ) (stage : Stage) (round : RoundVotes) : Action :=
  match stage with
  | .collectEstimates =>
    if hasQuorum f (voters committee round.estimates fun _ => true) then
      if round.supports committee f false then .broadcast .preference (some false)
      else if round.supports committee f true then .broadcast .preference (some true)
      else .wait
    else .wait
  | .collectPreferences =>
    let preferences := round.eligiblePreferences committee f
    if hasQuorum f (voters committee preferences (· == false)) then
      .broadcast .finalVote (some false)
    else if hasQuorum f (voters committee preferences (· == true)) then
      .broadcast .finalVote (some true)
    else if hasQuorum f (voters committee preferences fun _ => true) then
      .broadcast .finalVote none
    else .wait
  | .collectFinalVotes => finishAction committee f (round.eligibleFinalVotes committee f)
  | .finished => .wait

theorem mem_voters_iff {α : Type} {committee : List ℕ} {messages : List (ℕ × α)}
    {p : α → Bool} {sender : ℕ} :
    sender ∈ voters committee messages p ↔
      sender ∈ committee ∧ ∃ value, messages.lookup sender = some value ∧ p value = true := by
  unfold voters
  rw [List.mem_filter]
  cases messages.lookup sender <;> simp

theorem voters_nodup {α : Type} (committee : List ℕ) (messages : List (ℕ × α))
    (p : α → Bool) (h : committee.Nodup) : (voters committee messages p).Nodup :=
  h.sublist List.filter_sublist

theorem lookup_remember_same {α : Type} (sender : ℕ) (value : α) (messages : List (ℕ × α))
    (h : messages.lookup sender = none) : (remember sender value messages).lookup sender = some value := by
  simp [remember, h]

theorem remember_preserves_lookup {α : Type} (messages : List (ℕ × α))
    (sender other : ℕ) (value existing : α) (h : messages.lookup other = some existing) :
    (remember sender value messages).lookup other = some existing := by
  by_cases heq : sender = other
  · subst other
    simp [remember, h]
  · by_cases hfirst : (messages.lookup sender).isSome
    · simp [remember, hfirst, h]
    · have hbe : (other == sender) = false := beq_eq_false_iff_ne.2 (Ne.symm heq)
      simp [remember, hfirst, List.lookup_cons, hbe, h]

end ConsensusCandidate.ProposalSelection
