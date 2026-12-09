import ConsensusCandidate.ProposalSelection.Safety

namespace ConsensusCandidate.ProposalSelection

/-- A round observation records only messages from the corresponding canonical
reliable-broadcast instances. A shared broadcast history gives both honest
views the same evidence for any sender and phase they have in common. -/
structure RoundObservation (broadcast : RbcId → Option ByteString) (owner round : ℕ)
    (votes : RoundVotes) : Prop where
  estimates : ∀ sender bit, (sender, bit) ∈ votes.estimates →
    broadcast (sender, ballotTag owner round .estimate) = some (ballotPayload (some bit))
  preferences : ∀ sender bit, (sender, bit) ∈ votes.preferences →
    broadcast (sender, ballotTag owner round .preference) = some (ballotPayload (some bit))
  finalVotes : ∀ sender vote, (sender, vote) ∈ votes.finalVotes →
    broadcast (sender, ballotTag owner round .finalVote) = some (ballotPayload vote)

private theorem remember_evidence {α : Type} {P : ℕ → α → Prop} {messages : List (ℕ × α)}
    {sender : ℕ} {value : α} (old : ∀ n v, (n, v) ∈ messages → P n v) (new : P sender value) :
    ∀ n v, (n, v) ∈ remember sender value messages → P n v := by
  intro n v h
  unfold remember at h
  split at h
  · exact old n v h
  · rcases List.mem_cons.1 h with eq | h
    · cases eq
      exact new
    · exact old n v h

theorem RoundObservation.empty (broadcast : RbcId → Option ByteString) (owner round : ℕ) :
    RoundObservation broadcast owner round {} := by
  constructor <;> simp

theorem RoundObservation.record {broadcast : RbcId → Option ByteString} {owner round sender : ℕ}
    {votes : RoundVotes} {phase : Phase} {vote : Option Bool}
    (old : RoundObservation broadcast owner round votes)
    (new : broadcast (sender, ballotTag owner round phase) = some (ballotPayload vote)) :
    RoundObservation broadcast owner round (votes.record phase sender vote) := by
  cases phase with
  | estimate =>
    cases vote with
    | none => exact old
    | some bit => exact ⟨remember_evidence old.estimates new, old.preferences, old.finalVotes⟩
  | preference =>
    cases vote with
    | none => exact old
    | some bit => exact ⟨old.estimates, remember_evidence old.preferences new, old.finalVotes⟩
  | finalVote => exact ⟨old.estimates, old.preferences, remember_evidence old.finalVotes new⟩

private theorem payload_injective : Function.Injective ballotPayload := by
  intro a b h
  have decoded := congrArg decodeBallotPayload h
  simpa using decoded

/-- Connect the round's safety theorem to the agreement supplied by one reliable-
broadcast history. No per-view agreement premise is needed at this boundary. -/
theorem RoundObservation.carries_decision {broadcast : RbcId → Option ByteString}
    {owner round f : ℕ} {committee : List ℕ} {left right : RoundVotes} {bit : Bool}
    (hl : RoundObservation broadcast owner round left) (hr : RoundObservation broadcast owner round right)
    (hn : committee.length = 3 * f + 1) (hnd : committee.Nodup)
    (hdecision : hasQuorum f (voters committee (left.eligibleFinalVotes committee f)
      (· == some bit)) = true)
    (hfinish : hasQuorum f (voters committee (right.eligibleFinalVotes committee f) fun _ => true)
      = true) :
    roundAction committee f .collectFinalVotes right = .decide bit ∨
      roundAction committee f .collectFinalVotes right = .adopt bit := by
  refine decision_forces_round_transition hn hnd ?_ ?_ hdecision hfinish
  · intro n x y hx hy
    have equal := (hl.preferences n x hx).symm.trans (hr.preferences n y hy)
    exact Option.some.inj (payload_injective (Option.some.inj equal))
  · intro n x y hx hy
    have equal := (hl.finalVotes n x hx).symm.trans (hr.finalVotes n y hy)
    exact payload_injective (Option.some.inj equal)

section NodeEvidence

variable [ConsensusInputConfig] [ConsensusValSerial]

/-- Local proposals and inbox records are justified by the shared broadcast history. -/
structure NodeObservation (broadcast : RbcId → Option ByteString) (s : Node) : Prop where
  proposals : ∀ sender value, (sender, value) ∈ s.proposals →
    ∃ payload, broadcast (sender, [0]) = some payload ∧ ConsensusValSerial.decode payload = some value
  rounds : ∀ owner round votes, ((owner, round), votes) ∈ s.inbox →
    RoundObservation broadcast owner round votes

private theorem lookup_entry_mem {α β : Type} [BEq α] [LawfulBEq α]
    {entries : List (α × β)} {key : α} {value : β} (h : entries.lookup key = some value) :
    (key, value) ∈ entries := by
  obtain ⟨before, after, heq, _⟩ := List.lookup_eq_some_iff.1 h
  simp [heq]

theorem NodeObservation.init (broadcast : RbcId → Option ByteString) :
    NodeObservation broadcast {} := by
  constructor <;> simp

theorem NodeObservation.recordRound {broadcast : RbcId → Option ByteString} {s : Node}
    {owner round sender : ℕ} {phase : Phase} {vote : Option Bool}
    (old : NodeObservation broadcast s)
    (new : broadcast (sender, ballotTag owner round phase) = some (ballotPayload vote)) :
    NodeObservation broadcast (s.recordRound owner round sender phase vote) := by
  refine ⟨old.proposals, ?_⟩
  intro owner' round' votes h
  simp only [Node.recordRound, List.mem_cons, List.mem_filter] at h
  rcases h with same | ⟨prior, _⟩
  · simp only [Prod.mk.injEq] at same
    rcases same with ⟨⟨rfl, rfl⟩, rfl⟩
    cases hp : s.inbox.lookup (owner', round') with
    | none => simpa [hp] using (RoundObservation.empty broadcast owner' round').record new
    | some previous =>
      simpa [hp] using (old.rounds owner' round' previous (lookup_entry_mem hp)).record new
  · exact old.rounds owner' round' votes prior

theorem NodeObservation.deliver {broadcast : RbcId → Option ByteString} {s : Node}
    {committee : List ℕ} {id : RbcId} {payload : ByteString} (old : NodeObservation broadcast s)
    (hwire : broadcast id = some payload) : NodeObservation broadcast (s.deliver committee id payload) := by
  unfold Node.deliver
  split
  · exact old
  · split
    · rename_i htag
      split
      · rename_i value hvalue
        have hwire' : broadcast (id.1, [0]) = some payload := by
          rw [← beq_iff_eq.1 htag]
          exact hwire
        exact ⟨remember_evidence old.proposals ⟨payload, hwire', hvalue⟩, old.rounds⟩
      · exact old
    · split
      · rename_i owner round phase vote htag hpay
        split
        · have hwire' : broadcast (id.1, ballotTag owner round phase) = some (ballotPayload vote) := by
            rw [← decodeBallotTag_canonical htag, ← decodeBallotPayload_canonical hpay]
            exact hwire
          exact old.recordRound hwire'
        · exact old
      · exact old

/-- A full consistent vector of binary verdicts fixes the selected proposal from
the shared broadcast evidence. -/
theorem NodeObservation.selection_agreement {broadcast : RbcId → Option ByteString}
    {committee : List ℕ} {left right : Node} {v w : ConsensusVal}
    (hl : NodeObservation broadcast left) (hr : NodeObservation broadcast right)
    (hbinary : ∀ owner ∈ committee, ∀ u v, left.decisionFor owner = some u →
      right.decisionFor owner = some v → u = v)
    (hleft : left.selected committee = some v) (hright : right.selected committee = some w) : v = w := by
  refine selected_agreement_of_consistency hbinary ?_ hleft hright
  intro owner x y hx hy
  obtain ⟨payload, hwire, hdecode⟩ := hl.proposals owner x (lookup_entry_mem hx)
  obtain ⟨payload', hwire', hdecode'⟩ := hr.proposals owner y (lookup_entry_mem hy)
  have heq := Option.some.inj (hwire.symm.trans hwire')
  subst payload'
  exact Option.some.inj (hdecode.symm.trans hdecode')

end NodeEvidence

section TraceEvidence

open Semantics
variable [ConsensusInputConfig] [ConsensusValSerial]

private theorem close_round_preserves_observations (s : Node) (owner : ℕ) (i : BinaryInstance)
    (bit decided : Bool) : (s.closeRound owner i bit decided).proposals = s.proposals ∧
      (s.closeRound owner i bit decided).inbox = s.inbox := by
  unfold Node.closeRound
  split <;> dsimp only <;> split <;> exact ⟨rfl, rfl⟩

private theorem ordinary_advance_preserves_observations {committee : List ℕ} {f : ℕ} {s : Node}
    {owner : ℕ} {e : Node × ℚ} (h : e ∈ (s.advanceOwner committee f owner).outcomes) :
    e.1.proposals = s.proposals ∧ e.1.inbox = s.inbox := by
  unfold Node.advanceOwner at h
  split at h
  · split at h <;> cases List.mem_singleton.1 h <;> exact ⟨rfl, rfl⟩
  · dsimp only at h
    split at h
    · cases List.mem_singleton.1 h
      exact ⟨rfl, rfl⟩
    · cases List.mem_singleton.1 h
      exact ⟨rfl, rfl⟩
    · cases List.mem_singleton.1 h
      exact close_round_preserves_observations ..
    · cases List.mem_singleton.1 h
      exact close_round_preserves_observations ..
    · rcases List.mem_cons.1 h with he | he
      · cases he
        exact close_round_preserves_observations ..
      · cases List.mem_singleton.1 he
        exact close_round_preserves_observations ..

private theorem recovered_advance_preserves_observations {committee : List ℕ} {f : ℕ} {s : Node}
    {owner : ℕ} {e : Node × ℚ} (h : e ∈ (s.recoverOrAdvance committee f owner).outcomes) :
    e.1.proposals = s.proposals ∧ e.1.inbox = s.inbox := by
  unfold Node.recoverOrAdvance at h
  dsimp only at h
  split at h
  · exact ordinary_advance_preserves_observations h
  · split at h
    · exact ordinary_advance_preserves_observations h
    · split at h
      · cases List.mem_singleton.1 h
        exact close_round_preserves_observations ..
      · cases List.mem_singleton.1 h
        exact close_round_preserves_observations ..
      · rcases List.mem_cons.1 h with he | he
        · cases he
          exact close_round_preserves_observations ..
        · cases List.mem_singleton.1 he
          exact close_round_preserves_observations ..
      · exact ordinary_advance_preserves_observations h

theorem advance_preserves_observations {committee : List ℕ} {f : ℕ} {s : Node}
    {e : Node × ℚ} (h : e ∈ (s.advance committee f).outcomes) :
    e.1.proposals = s.proposals ∧ e.1.inbox = s.inbox := by
  unfold Node.advance at h
  dsimp only at h
  split at h
  · exact recovered_advance_preserves_observations (s := { s with cursor := s.cursor + 1 }) h
  · cases List.mem_singleton.1 h
    exact ⟨rfl, rfl⟩

theorem NodeObservation.advance {broadcast : RbcId → Option ByteString} {s : Node}
    {committee : List ℕ} {f : ℕ} {e : Node × ℚ} (old : NodeObservation broadcast s)
    (step : e ∈ (s.advance committee f).outcomes) : NodeObservation broadcast e.1 := by
  obtain ⟨hproposals, hinbox⟩ := advance_preserves_observations step
  constructor
  · rw [hproposals]
    exact old.proposals
  · rw [hinbox]
    exact old.rounds

theorem NodeObservation.extend {old new : RbcId → Option ByteString} {s : Node}
    (h : NodeObservation old s) (mono : ∀ i value, old i = some value → new i = some value) :
    NodeObservation new s := by
  constructor
  · intro sender value hsource
    obtain ⟨payload, hp, hd⟩ := h.proposals sender value hsource
    exact ⟨payload, mono _ _ hp, hd⟩
  · intro owner round votes hsource
    have prior := h.rounds owner round votes hsource
    exact ⟨fun n b h => mono _ _ (prior.estimates n b h),
      fun n b h => mono _ _ (prior.preferences n b h),
      fun n b h => mono _ _ (prior.finalVotes n b h)⟩

end TraceEvidence

section ReachabilityEvidence

open Semantics
variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant]
  [ConsensusParticipantIsByz] [AsksConfig]

private theorem NodeObservation.receiveProgress {broadcast : RbcId → Option ByteString} {s : Node}
    (old : NodeObservation broadcast s) (committee : List ℕ) (msg : Message) :
    NodeObservation broadcast (s.receiveProgress committee msg) := by
  unfold Node.receiveProgress
  split
  · exact old
  · split
    · exact ⟨old.proposals, old.rounds⟩
    · exact old

private theorem local_evidence_step {f : ℕ} {broadcast : RbcId → Option ByteString}
    {st : (withReliableBroadcast f).base.State} {d : Dist (withReliableBroadcast f).base.State}
    {e : (withReliableBroadcast f).base.State × ℚ}
    (h : (withReliableBroadcast f).base.LocalProbStep st d) (he : e ∈ d)
    (old : ∀ n, NodeObservation broadcast ((withReliableBroadcast f).base.node st n)) (n : ℕ) :
    NodeObservation broadcast ((withReliableBroadcast f).base.node e.1 n) := by
  cases h with
  | @deliver nid msg _ _ _ _ =>
    rw [List.mem_singleton.1 he, MvaImpl.node_doDeliver]
    split
    · exact (old nid).receiveProgress (List.range (3 * f + 1)) msg
    · exact old n
  | @send nid _ _ _ =>
    rw [List.mem_singleton.1 he, MvaImpl.node_doSend]
    split
    · exact ⟨(old nid).proposals, (old nid).rounds⟩
    · exact old n
  | localStep =>
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
    rw [MvaImpl.node_doLocalStep]
    split
    · exact (old _).advance hu
    · exact old n
  | asksAdversary =>
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 he
    exact old n
  | _ =>
    rw [List.mem_singleton.1 he]
    first
    | exact old n
    | simp only [MvaImpl.node_doDeliver, MvaImpl.node_doSend, MvaImpl.node_doAsksActivate,
        MvaImpl.node_doAsksDeal, MvaImpl.node_doAsksReconstruct, MvaImpl.node_doAsksCallEval,
        MvaImpl.node_doCrhCallEval, MvaImpl.node_doAsksDelivDeal, MvaImpl.node_doAsksDelivEval,
        MvaImpl.node_doCrhDelivEval]
      split <;> first | exact old _

/-- Filter broadcast history to ballots that have been delivered somewhere.
This exposes the premise needed to apply reliable-broadcast totality. -/
def deliveredValue (st : RbcState) (id : RbcId) : Option ByteString :=
  if st.delivs.any (·.2 == id) then st.valueOf id else none

theorem deliveredValue_eq {st : RbcState} {id : RbcId} {payload : ByteString}
    (hdeliv : ∃ n, (n, id) ∈ st.delivs) (hvalue : st.valueOf id = some payload) :
    deliveredValue st id = some payload := by
  obtain ⟨n, hn⟩ := hdeliv
  have ha : st.delivs.any (·.2 == id) = true :=
    List.any_eq_true.2 ⟨(n, id), hn, by simp⟩
  simp [deliveredValue, ha, hvalue]

theorem deliveredValue_source {st : RbcState} {id : RbcId} {payload : ByteString}
    (h : deliveredValue st id = some payload) :
    (∃ n, (n, id) ∈ st.delivs) ∧ st.valueOf id = some payload := by
  unfold deliveredValue at h
  split at h
  · rename_i hany
    obtain ⟨⟨n, key⟩, hn, hkey⟩ := List.any_eq_true.1 hany
    exact ⟨⟨n, (beq_iff_eq.1 hkey) ▸ hn⟩, h⟩
  · cases h

theorem deliveredValue_mono {old new : RbcState} (hr : rbcSem.Reachable old new) :
    ∀ id payload, deliveredValue old id = some payload → deliveredValue new id = some payload := by
  intro id payload h
  obtain ⟨⟨n, hn⟩, hw⟩ := deliveredValue_source h
  exact deliveredValue_eq ⟨n, rbc_deliv_mono hr hn⟩ (rbc_input_mono hr id payload hw)

/-- Stored ballots and proposals have all been delivered by a node, including
ballots sent by Byzantine participants. -/
theorem reachable_delivered_observation (f : ℕ) {st : (withReliableBroadcast f).State}
    (reachable : (withReliableBroadcast f).sem.ValidState st) (n : ℕ) :
    NodeObservation (deliveredValue st.2) ((withReliableBroadcast f).node st n) := by
  induction reachable generalizing n with
  | init => exact NodeObservation.init _
  | @step prior next _ step ih =>
    cases step with
    | addValidVote =>
      rw [MvaImplWithRBC.doAddValidVote]
      change NodeObservation (deliveredValue prior.2)
        ((withReliableBroadcast f).base.node ((withReliableBroadcast f).base.doAddValidVote _ _ prior.1) n)
      rw [MvaImpl.node_doAddValidVote]
      split
      · exact ⟨(ih _).proposals, (ih _).rounds⟩
      · exact ih n
    | propose =>
      rw [MvaImplWithRBC.doPropose]
      change NodeObservation (deliveredValue prior.2)
        ((withReliableBroadcast f).base.node ((withReliableBroadcast f).base.doPropose _ _ prior.1) n)
      rw [MvaImpl.node_doPropose]
      split
      · exact ⟨(ih _).proposals, (ih _).rounds⟩
      · exact ih n
    | «return» =>
      rw [MvaImplWithRBC.doReturn]
      change NodeObservation (deliveredValue prior.2)
        ((withReliableBroadcast f).base.node ((withReliableBroadcast f).base.doReturn _ prior.1) n)
      rw [MvaImpl.node_doReturn]
      split
      · exact ⟨(ih _).proposals, (ih _).rounds⟩
      · exact ih n
    | ofLocal hlocal he =>
      cases hlocal with
      | base hb =>
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
        exact local_evidence_step hb hu ih n
      | rbcActivate hp hh =>
        rw [List.mem_singleton.1 he]
        refine NodeObservation.extend ?_ (deliveredValue_mono (RbcState.activateAll_reachable hp hh _ _))
        rw [MvaImplWithRBC.node_doRbcActivate]
        split <;> first | exact ih _
      | rbcBroadcast hp hh =>
        rw [List.mem_singleton.1 he]
        refine NodeObservation.extend ?_ (deliveredValue_mono (RbcState.broadcastAll_reachable hp hh _ _))
        rw [MvaImplWithRBC.node_doRbcBroadcast]
        split <;> first | exact ih _
      | @rbcDeliver nid id payload _ hp hh ha hw =>
        rw [List.mem_singleton.1 he]
        have hreach : rbcSem.Reachable prior.2 (prior.2.deliver nid id) :=
          Relation.ReflTransGen.single (.deliver hp hh ha (by simp [hw]))
        rw [MvaImplWithRBC.node_doRbcDeliver]
        split
        · refine ((ih nid).extend (deliveredValue_mono hreach)).deliver ?_
          exact deliveredValue_eq (st := prior.2.deliver nid id) ⟨nid, List.mem_cons_self⟩ hw
        · exact (ih n).extend (deliveredValue_mono hreach)
      | rbcAdversary hb =>
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
        exact (ih n).extend (deliveredValue_mono (rbcProbLSem.transition_reachable _ _ hb _ hu))

/-- In particular, stored data agree with the canonical broadcast history. -/
theorem reachable_node_observation (f : ℕ) {st : (withReliableBroadcast f).State}
    (reachable : (withReliableBroadcast f).sem.ValidState st) (n : ℕ) :
    NodeObservation st.2.valueOf ((withReliableBroadcast f).node st n) :=
  (reachable_delivered_observation f reachable n).extend (fun _ _ h => (deliveredValue_source h).2)

end ReachabilityEvidence

end ConsensusCandidate.ProposalSelection
