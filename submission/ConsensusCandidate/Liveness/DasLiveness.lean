import ConsensusCandidate.Liveness.DasInputInvariant
import ConsensusCandidate.Liveness.DasVoteGate
import ConsensusCandidate.Liveness.DasBootstrapFacts
import ConsensusCandidate.Liveness.TROLiveness

/-!
# Liveness of Das: progress

The deterministic part of the liveness of `Das.impl`, following `liveness/Das.v`
(`das_eventual_progress`), on a fair network trace of the implementation of Das with one round of
Das et al. as TRO (`DasRound.impl`), `IndexCoverGather.impl` as ICG and Bracha's algorithm as
reliable broadcast.

The current round of a state (`Das.curRound`) is the first round that no honest node has
activated. If every honest node has proposed, then within `dasProgressDelay`, some honest node
returns, or the current round increases (`Das.das_progress`). The assumptions are those of the
liveness of TRO (`MvaImplWithRbcTro.tro_liveness`), the TRO core size of Das (`2f + 1`), and the
propagation of valid votes of MVA (`Das.MvaSpreadJ`): a value validated or proposed by an honest
node is validated by every honest node within `voteDelay`.

The proof works on the fair network trace, where the Das node of node `n` is `Das.dnode`:
* Network steps act on the Das node: a send activates the RBC and TRO instances of the activated
  rounds, broadcasts the RBC inputs, votes and proposes in TRO, and activates the target round while
  broadcasting `<Activated, r>`; a local step decides (`decideAll`) and receives the TRO outputs.
* Facts on reachable states come from their partners (`exists_chain`, `Chain.reach`): the safety
  invariants of Das, the decision invariants `Das.Node.OK`, and the justification of the activated
  rounds by TRO outputs (`Das.NetInv`).
* The TRO votes of Das spread (`das_tvote`), so the liveness of TRO applies to each round.
* A round (`stage_rs`): RBC2 of the previous round, decision of the previous round
  (`phase_decide`, using `Das.Node.decision_transfer`), RBC1, proposal and output of TRO, and
  activation of the next round. A lagging honest node catches up (`stage_cu`) through the
  `Activated` messages of the honest proposers of the core of the last TRO output.
* Once an honest node has committed, every honest node commits and returns (`phase_term`); a node
  that has committed stops proposing, so this is the other outcome of a round.
-/

open Byzantine Semantics

namespace Das

open MvaImplWithRbcTro

attribute [local instance_reducible] impl

/-! ### The Das node inside the implementation -/

section NodeFields

variable [ConsensusInputConfig]

/-- The fields of a node that the reliable broadcast deliveries and the activation do not change. -/
structure Node.SameCore (a b : Node) : Prop where
  decisions : a.decisions = b.decisions
  validVotes : a.validVotes = b.validVotes
  proposal : a.proposal = b.proposal
  troOutputs : a.troOutputs = b.troOutputs
  troMaxRound : a.troMaxRound = b.troMaxRound
  actRound : a.actRound = b.actRound
  actMsgs : a.actMsgs = b.actMsgs
  fast : a.fast = b.fast

theorem Node.SameCore.refl (a : Node) : a.SameCore a := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Node.SameCore.trans {a b c : Node} (h1 : a.SameCore b) (h2 : b.SameCore c) :
    a.SameCore c :=
  ⟨h1.decisions.trans h2.decisions, h1.validVotes.trans h2.validVotes,
    h1.proposal.trans h2.proposal, h1.troOutputs.trans h2.troOutputs,
    h1.troMaxRound.trans h2.troMaxRound, h1.actRound.trans h2.actRound,
    h1.actMsgs.trans h2.actMsgs, h1.fast.trans h2.fast⟩

theorem Node.SameCore.decision {a b : Node} (h : a.SameCore b) (r : ℕ) :
    a.decision r = b.decision r := by
  simp only [Node.decision, h.decisions]

theorem Node.SameCore.findCommitted {a b : Node} (h : a.SameCore b) :
    a.findCommitted = b.findCommitted := by
  simp only [Node.findCommitted, h.decisions, h.actRound]

variable [ConsensusValSerial]

theorem Node.sameCore_recvRbcOutput (a : Node) (i : RbcId) (p : ByteString) :
    a.SameCore (a.recvRbcOutput i p) := by
  unfold Node.recvRbcOutput
  split
  · split_ifs
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact Node.SameCore.refl _
  · exact Node.SameCore.refl _

end NodeFields

section Send

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusNodeAssump]
  [ConsensusCommittee] [AsksConfig] (f : ℕ) [StandardConfig f]

/-- The network implementation of Das. -/
abbrev Net : MvaImpl := ((impl f).troX f).icgM

/-- The Das node of node `n`. -/
abbrev dnode (st : (Net f).State) (n : ℕ) : Node := (xnode (J := impl f) f st n).1

/-- The Das node of node `n` after the reliable broadcast stage of a send. -/
abbrev sendMid (n : ℕ) (st : (Net f).State) : Node :=
  (sendRbcX (J := impl f) f n ((Net f).node st n)).1

/-- The payload of the message `<Activated, r>` on the network. -/
def actPayload (r : ℕ) : ByteString := protoFrame (protoFrame (encodeActivated r))

/-- The payload on the network of the message `q` of Das. -/
def dasPayload (q : ByteString) : ByteString := protoFrame (protoFrame q)

theorem sameCore_rbcHandleDeliver (n : ℕ) (i : RbcId) (p : ByteString)
    (y : ((impl f).troX f).NodeState) :
    y.1.SameCore (((impl f).troX f).rbcHandleDeliver n i p y).1 := by
  change y.1.SameCore ((impl f).routeId (DasRound.impl f) n i _ _ y).1
  unfold routeId
  split
  · exact Node.SameCore.refl _
  · exact Node.sameCore_recvRbcOutput _ _ _
  · exact Node.SameCore.refl _

theorem sameCore_foldl_rbcHandleDeliver (n : ℕ) : ∀ (outs : List (RbcId × ByteString)) (y :
    ((impl f).troX f).NodeState),
      Node.SameCore y.1
        (outs.foldl (fun x o => ((impl f).troX f).rbcHandleDeliver n o.1 o.2 x) y).1 := by
  intro outs
  induction outs with
  | nil => exact fun y => Node.SameCore.refl _
  | cons o outs ih =>
    exact fun y => (sameCore_rbcHandleDeliver f n o.1 o.2 y).trans (ih _)

theorem sameCore_sendRbcX (n : ℕ) (s : (Net f).NodeState) :
    Node.SameCore s.1.1.1 (sendRbcX (J := impl f) f n s).1 := by
  unfold sendRbcX
  exact sameCore_foldl_rbcHandleDeliver f n _ ((((impl f).troX f).rbcBroadcast n (((impl f).troX
      f).rbcActivate n s.1.1).1).1)

theorem sameCore_sendMid (n : ℕ) (st : (Net f).State) :
    (dnode f st n).SameCore (sendMid f n st) :=
  sameCore_sendRbcX f n ((Net f).node st n)

theorem send_chain (n : ℕ) (y : ((impl f).troX f).NodeState) :
    ((((impl f).troX f).send n (((impl f).troX f).icgAddValidVote n
      (((impl f).troX f).icgActivate n y).1).1).1).1 = ((y.1 : Node).activate.1.fastSend n).1 := rfl

theorem dnode_doSend (n : ℕ) (st : (Net f).State) :
    dnode f ((Net f).doSend n st) n = ((sendMid f n st).activate.1.fastSend n).1 := by
  obtain ⟨hxn, -⟩ := node_doSend_tro (J := impl f) f n st
  rw [dnode, hxn]
  exact send_chain f n _

omit [ConsensusNodeAssump] [AsksConfig] [StandardConfig f] in
theorem Node.fastSend_actRound (n : ℕ) (s : Node) :
    (s.fastSend n).1.actRound = s.actRound := rfl

theorem dnode_doSend_actRound (n : ℕ) (st : (Net f).State) :
    (dnode f ((Net f).doSend n st) n).actRound = (sendMid f n st).activate.1.actRound :=
  (congrArg Node.actRound (dnode_doSend f n st)).trans (Node.fastSend_actRound _ _)

/-- The requests of `J` are part of the reliable broadcast requests of a node. -/
theorem rbcActivate_J (n : ℕ) (y : ((impl f).troX f).NodeState) {i : RbcId}
    (h : i ∈ ((impl f).rbcActivate n y.1).2) :
    protoId i ∈ (((impl f).troX f).rbcActivate n y).2 := by
  change protoId i ∈ ((impl f).rbcActivate n y.1).2.map protoId ++ _
  exact List.mem_append_left _ (List.mem_map.2 ⟨i, h, rfl⟩)

theorem rbcBroadcast_J (n : ℕ) (y : ((impl f).troX f).NodeState) {b : ByteString × ByteString}
    (h : b ∈ ((impl f).rbcBroadcast n y.1).2) :
    (protoFrame b.1, b.2) ∈ (((impl f).troX f).rbcBroadcast n y).2 := by
  change _ ∈ ((impl f).rbcBroadcast n y.1).2.map (fun b => (protoFrame b.1, b.2)) ++ _
  exact List.mem_append_left _ (List.mem_map.2 ⟨b, h, rfl⟩)

theorem mem_rbcActivate_das {n r k : ℕ} {s : Node} (hgate : s.RoundsGate)
    (hr : r ≤ s.actRound) (hk : k ∈ participants) :
    rbc1Id k r ∈ ((impl f).rbcActivate n s).2 ∧ rbc2Id k r ∈ ((impl f).rbcActivate n s).2 := by
  simp only [impl, Node.rounds, Node.roundsReady_iff.mpr hgate, ↓reduceIte,
    List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false]
  exact ⟨⟨r, by omega, k, hk, .inl rfl⟩, ⟨r, by omega, k, hk, .inr rfl⟩⟩

/-- A send activates the reliable broadcast instances of the activated rounds. -/
theorem bnode_doSend_activated {n r k : ℕ} (st : (Net f).State)
    (hgate : (dnode f st n).RoundsGate) (hr : r ≤ (dnode f st n).actRound)
    (hk : k ∈ participants) :
    protoId (rbc1Id k r) ∈ (bn (J := impl f) f ((Net f).doSend n st) n).activated ∧
      protoId (rbc2Id k r) ∈ (bn (J := impl f) f ((Net f).doSend n st) n).activated := by
  have key : ∀ i, i ∈ ((impl f).rbcActivate n (dnode f st n)).2 →
      protoId i ∈ ((((impl f).troX f).withIcg IndexCoverGather.impl).sendPrep n
        ((Net f).node st n)).1.activated := fun i hi => by
    unfold MvaImplWithRBC.sendPrep
    rw [BrachaNode.prepare_activated]
    exact List.mem_append_left _ (rbcActivate_J f n ((Net f).node st n).1.1 hi)
  obtain ⟨h1, h2⟩ := mem_rbcActivate_das f (n := n) hgate hr hk
  simp only [bn, MvaImplWithRBC.bnode_doSend_self, BrachaNode.collectOutputs_activated']
  exact ⟨key _ h1, key _ h2⟩

theorem mem_rbcBroadcast_das {n r : ℕ} {s : Node} (hgate : s.RoundsGate)
    (hr : r ≤ s.actRound) :
    (∀ v, s.rbc1Input r = some v →
      ((rbc1Id n r).2, ConsensusValSerial.encode v) ∈ ((impl f).rbcBroadcast n s).2) ∧
    (∀ v, s.rbc2Input r = some v →
      ((rbc2Id n r).2, ConsensusValSerial.encode v) ∈ ((impl f).rbcBroadcast n s).2) := by
  have hround : r ∈ s.rounds := by
    simp only [Node.rounds, Node.roundsReady_iff.mpr hgate, ↓reduceIte, List.mem_range]
    omega
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩ <;>
    refine List.mem_flatMap.2 ⟨r, hround, ?_⟩ <;> simp [hv]

/-- A send broadcasts the RBC1 and RBC2 inputs of the activated rounds. -/
theorem bnode_doSend_inputs {n r : ℕ} (st : (Net f).State) (hn : n ∈ participants)
    (hgate : (dnode f st n).RoundsGate) (hr : r ≤ (dnode f st n).actRound) :
    (∀ v, (dnode f st n).rbc1Input r = some v →
      ((bn (J := impl f) f ((Net f).doSend n st) n).inputs.lookup
        (protoId (rbc1Id n r))).isSome) ∧
    (∀ v, (dnode f st n).rbc2Input r = some v →
      ((bn (J := impl f) f ((Net f).doSend n st) n).inputs.lookup
        (protoId (rbc2Id n r))).isSome) := by
  obtain ⟨b1, b2⟩ := mem_rbcBroadcast_das f (n := n) hgate hr
  obtain ⟨a1, a2⟩ := mem_rbcActivate_das f (n := n) (s := dnode f st n) hgate hr hn
  simp only [bn, MvaImplWithRBC.bnode_doSend_self, (BrachaNode.collectOutputs_spec _).1]
  unfold MvaImplWithRBC.sendPrep
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · exact BrachaNode.prepare_inputs (t := protoFrame (rbc1Id n r).2)
      (rbcBroadcast_J f n (((impl f).troX f).rbcActivate n ((Net f).node st n).1.1).1 (b1 v hv))
      (List.mem_append_left _ (rbcActivate_J f n ((Net f).node st n).1.1 a1))
  · exact BrachaNode.prepare_inputs (t := protoFrame (rbc2Id n r).2)
      (rbcBroadcast_J f n (((impl f).troX f).rbcActivate n ((Net f).node st n).1.1).1 (b2 v hv))
      (List.mem_append_left _ (rbcActivate_J f n ((Net f).node st n).1.1 a2))

omit [ConsensusValSerial] [ConsensusNodeAssump] [StandardConfig f] [AsksConfig] in
theorem bracha_send_mem {J' : MvaImplWithRBC} (n : ℕ) (s : J'.withBracha.NodeState) {q : ByteString}
    (h : q ∈ (J'.send n (((J'.sendPrep n s).1.collectOutputs.2).foldl
      (fun x o => J'.rbcHandleDeliver n o.1 o.2 x) (J'.rbcBroadcast n (J'.rbcActivate n
          s.1).1).1)).2) :
    protoFrame q ∈ (J'.withBracha.send n s).2 :=
  List.mem_append_left _ (List.mem_map.2 ⟨q, h, rfl⟩)

theorem icg_send_mem (n r : ℕ) (y : (((impl f).troX f).withIcg IndexCoverGather.impl).NodeState)
    (h : r ∈ (y.1.1 : Node).activate.2) :
    protoFrame (encodeActivated r) ∈
      ((((impl f).troX f).withIcg IndexCoverGather.impl).send n y).2 :=
  List.mem_append_left _ (List.mem_map.2
    ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨r, h, rfl⟩), rfl⟩)

theorem send_actPayload (n r : ℕ) (s : (Net f).NodeState)
    (h : r ∈ ((sendRbcX (J := impl f) f n s).1 : Node).activate.2) :
    actPayload r ∈ ((Net f).send n s).2 := by
  apply bracha_send_mem
  rw [foldl_rbcHandleDeliver f n]
  exact icg_send_mem f n r _ h

theorem send_dasPayload (n : ℕ) (s : (Net f).NodeState) {q : ByteString}
    (h : q ∈ (((sendRbcX (J := impl f) f n s).1 : Node).activate.1.fastSend n).2) :
    dasPayload q ∈ ((Net f).send n s).2 := by
  apply bracha_send_mem
  rw [foldl_rbcHandleDeliver f n]
  exact List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_append_right _ h, rfl⟩)

omit [ConsensusValSerial] [ConsensusNodeAssump] [AsksConfig] [StandardConfig f] in
theorem Node.activate_mem {r : ℕ} {y : Node} (h1 : y.actRound < r) (h2 :
    r ≤ y.activate.1.actRound) :
    r ∈ y.activate.2 := by
  by_cases hlt : y.actRound < y.targetRound
  · have e : y.activate = ({ y with actRound := y.targetRound },
        List.range' (y.actRound + 1) (y.targetRound - y.actRound)) := by
      simp only [Node.activate, hlt, ↓reduceIte]
    rw [e] at h2 ⊢
    exact List.mem_range'_1.2 ⟨by omega, by simp only at h2; omega⟩
  · have e : y.activate = (y, []) := by simp only [Node.activate, hlt, ↓reduceIte]
    rw [e] at h2
    simp only at h2
    omega

omit [ConsensusValSerial] [ConsensusNodeAssump] [AsksConfig] [StandardConfig f] in
theorem Node.activate_actRound (y : Node) :
    y.actRound ≤ y.activate.1.actRound ∧ y.targetRound ≤ y.activate.1.actRound := by
  unfold Node.activate
  split_ifs with h
  · exact ⟨h.le, le_rfl⟩
  · exact ⟨le_rfl, by simp only; omega⟩

omit [ConsensusValSerial] [ConsensusNodeAssump] [StandardConfig f] [ConsensusParticipant]
  [ConsensusCommittee] [AsksConfig] in
theorem _root_.MvaImpl.mem_sent_doSend {I : MvaImpl} {n : ℕ} {st : I.State} {p : ByteString}
    (h : p ∈ (I.send n (I.node st n)).2) : (n, p) ∈ (I.doSend n st).sent :=
  List.mem_append_left _ (List.mem_map.2 ⟨p, h, rfl⟩)

theorem send_actPayload' {n r : ℕ} (st : (Net f).State) (h : r ∈ (sendMid f n st).activate.2) :
    actPayload r ∈ ((Net f).send n ((Net f).node st n)).2 :=
  send_actPayload f n r ((Net f).node st n) h

theorem actPayload_sent_of {n r : ℕ} (st : (Net f).State)
    (h : actPayload r ∈ ((Net f).send n ((Net f).node st n)).2) :
    (n, actPayload r) ∈ ((Net f).doSend n st).sent :=
  MvaImpl.mem_sent_doSend h

/-- A send broadcasts `<Activated, r>` for the newly activated rounds. -/
theorem actPayload_sent {n r : ℕ} (st : (Net f).State) (h1 : (sendMid f n st).actRound < r)
    (h2 : r ≤ (sendMid f n st).activate.1.actRound) :
    (n, actPayload r) ∈ ((Net f).doSend n st).sent :=
  actPayload_sent_of f st (send_actPayload' f st (Node.activate_mem h1 h2))

omit [ConsensusNodeAssump] in
theorem voteAll_mem_das (n r : ℕ) (v : ConsensusVal) :
    ∀ (reqs : List (TroId × ConsensusVal)) (w : Instances (DasRound.impl f).NodeState),
      (r, v) ∈ reqs → r ∈ w.activated →
      v ∈ ((DasRound.impl f).instOf n ((DasRound.impl f).voteAll n reqs w) r).validVotes := by
  intro reqs
  induction reqs with
  | nil => intro _ h; cases h
  | cons q reqs ih =>
    intro w hq hr
    have hstep : (DasRound.impl f).voteAll n (q :: reqs) w = (DasRound.impl f).voteAll n reqs
        (if q.1 ∈ w.activated then w.setInst q.1 ((DasRound.impl f).addValidVote n q.2
          ((DasRound.impl f).instOf n w q.1)) else w) := rfl
    rw [hstep]
    set w' := (if q.1 ∈ w.activated then w.setInst q.1 ((DasRound.impl f).addValidVote n q.2
      ((DasRound.impl f).instOf n w q.1)) else w) with hw'
    have hact : w'.activated = w.activated := by rw [hw']; split_ifs <;> rfl
    rcases List.mem_cons.1 hq with rfl | hq
    · refine (voteAll_tro f n r reqs w').2.1.validVotes ?_
      rw [hw', ite_eq_left hr, TroImpl.instOf_setInst, ite_eq_left rfl]
      change v ∈ DasRound.insertEnc v _
      rw [DasRound.insertEnc_eq]
      exact List.mem_insert_iff.2 (Or.inl rfl)
    · exact ih w' hq (hact ▸ hr)

omit [ConsensusNodeAssump] in
theorem proposeAll_mem_das (n r : ℕ) (v : ConsensusVal) :
    ∀ (reqs : List (TroId × ConsensusVal)) (w : Instances (DasRound.impl f).NodeState),
      (r, v) ∈ reqs → r ∈ w.activated →
      ((DasRound.impl f).instOf n ((DasRound.impl f).proposeAll n reqs w) r).proposal ≠ none := by
  intro reqs
  induction reqs with
  | nil => intro _ h; cases h
  | cons q reqs ih =>
    intro w hq hr
    have hstep : (DasRound.impl f).proposeAll n (q :: reqs) w =
        (DasRound.impl f).proposeAll n reqs
          (if q.1 ∈ w.activated ∧
              (DasRound.impl f).hasProposed n ((DasRound.impl f).instOf n w q.1) = false then
            w.setInst q.1 ((DasRound.impl f).propose n q.2
              ((DasRound.impl f).instOf n w q.1)) else w) := rfl
    rw [hstep]
    set w' := (if q.1 ∈ w.activated ∧
        (DasRound.impl f).hasProposed n ((DasRound.impl f).instOf n w q.1) = false then
      w.setInst q.1 ((DasRound.impl f).propose n q.2 ((DasRound.impl f).instOf n w q.1)) else w)
      with hw'
    have hact : w'.activated = w.activated := by rw [hw']; split_ifs <;> rfl
    rcases List.mem_cons.1 hq with rfl | hq
    · have hp : ((DasRound.impl f).instOf n w' r).proposal ≠ none := by
        by_cases hc : (DasRound.impl f).hasProposed n ((DasRound.impl f).instOf n w r) = false
        · rw [hw', ite_eq_left ⟨hr, hc⟩, TroImpl.instOf_setInst, ite_eq_left rfl]
          simp [DasRound.impl, DasRound.Node.propose]
        · have hw'' : w' = w := by rw [hw', ite_eq_right (fun h => hc h.2)]
          rw [hw'']
          simpa [DasRound.impl, Option.isSome_iff_ne_none] using hc
      obtain ⟨p, hp'⟩ := Option.ne_none_iff_exists'.1 hp
      rw [(proposeAll_tro f n r reqs w').2.1.proposal p hp']
      simp
    · exact ih w' hq (hact ▸ hr)

/-- The TRO requests of a send, after the reliable broadcast stage (`y`). -/
theorem tro_after_send (n r : ℕ) (y : ((impl f).troX f).NodeState)
    (hgate : (y.1 : Node).RoundsGate) (hr : r ≤ (y.1 :
    Node).actRound) :
    let z := (((impl f).troX f).send n (((impl f).troX f).icgAddValidVote n
      (((impl f).troX f).icgActivate n y).1).1).1
    r ∈ z.2.activated ∧
      (∀ v ∈ (y.1 : Node).troVotes r,
        v ∈ ((DasRound.impl f).instOf n z.2 r).validVotes) ∧
      ((y.1 : Node).findCommitted = none → ∀ v, (y.1 : Node).rbc1Outputs.lookup (r, n) = some v →
        ((DasRound.impl f).instOf n z.2 r).proposal ≠ none) := by
  intro z
  set a := ((impl f).troX f).icgActivate n y with ha
  have ha1 : a.1.1 = y.1 := rfl
  have ha2 : a.1.2 = y.2.activateAll (y.1 : Node).rounds := rfl
  set w0 := a.1.2 with hw0
  set w1 := (DasRound.impl f).voteAll n ((impl f).troAddValidVote n a.1.1).2 w0 with hw1
  set w := (DasRound.impl f).proposeAll n ((impl f).troPropose n a.1.1).2 w1 with hw
  have hz : z.2 = ((DasRound.impl f).callAll (DasRound.impl f).icgVote (fun r j => (r, j)) n w).1 :=
    rfl
  have hcall := TroImpl.callAll_id (DasRound.impl f) (DasRound.impl f).icgVote (fun r j => (r, j))
    n (fun _ => rfl) w
  obtain ⟨vA, vG, -⟩ := voteAll_tro f n r ((impl f).troAddValidVote n a.1.1).2 w0
  obtain ⟨pA, pG, -⟩ := proposeAll_tro f n r ((impl f).troPropose n a.1.1).2 w1
  have hround : r ∈ (y.1 : Node).rounds := by
    simp only [Node.rounds, Node.roundsReady_iff.mpr hgate, ↓reduceIte, List.mem_range]
    omega
  have hr0 : r ∈ w0.activated := by
    rw [ha2, Instances.mem_activateAll]
    exact .inl hround
  refine ⟨?_, fun v hv => ?_, fun hc v hv => ?_⟩
  · rw [hz, hcall.2.1, pA, vA]
    exact hr0
  · rw [hz, hcall.1 r]
    refine pG.validVotes (voteAll_mem_das f n r v _ w0 ?_ hr0)
    change (r, v) ∈ (a.1.1 : Node).rounds.flatMap fun r => ((a.1.1 : Node).troVotes r).map (r, ·)
    exact List.mem_flatMap.2 ⟨r, by simpa only [ha1] using hround, List.mem_map.2 ⟨v, hv, rfl⟩⟩
  · rw [hz, hcall.1 r]
    refine proposeAll_mem_das f n r v _ w1 ?_ (vA ▸ hr0)
    change (r, v) ∈ (if (a.1.1 : Node).findCommitted.isSome then [] else
      (a.1.1 : Node).rounds.filterMap fun r => ((a.1.1 : Node).troProposal n r).map fun v => (r, v))
    simp only [ha1, hc, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    exact List.mem_filterMap.2 ⟨r, hround, by simp [Node.troProposal, hv]⟩

omit [ConsensusNodeAssump] [AsksConfig] [StandardConfig f] in
theorem Node.activate_core (y : Node) :
    (∀ r, y.activate.1.troVotes r = y.troVotes r) ∧ y.activate.1.rbc1Outputs = y.rbc1Outputs ∧
      y.activate.1.rbc2Outputs = y.rbc2Outputs ∧ y.activate.1.decisions = y.decisions ∧
      y.activate.1.validVotes = y.validVotes ∧ y.activate.1.proposal = y.proposal ∧
      y.activate.1.troOutputs = y.troOutputs ∧ y.activate.1.troMaxRound = y.troMaxRound ∧
      y.activate.1.actMsgs = y.actMsgs := by
  rw [(Node.activate_eq y).1]
  exact ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The TRO requests of a send: the activated rounds are activated in TRO, and the node votes and
proposes in them. -/
theorem tro_doSend {n r : ℕ} (st : (Net f).State)
    (hgate : (dnode f st n).RoundsGate) (hr : r ≤ (dnode f st n).actRound) :
    r ∈ (xnode (J := impl f) f ((Net f).doSend n st) n).2.activated ∧
      (∀ v ∈ (dnode f ((Net f).doSend n st) n).troVotes r,
        v ∈ (tnode (J := impl f) f ((Net f).doSend n st) n r).validVotes) ∧
      ((dnode f st n).findCommitted = none → ∀ v,
        (dnode f ((Net f).doSend n st) n).rbc1Outputs.lookup (r, n) = some v →
        (tnode (J := impl f) f ((Net f).doSend n st) n r).proposal ≠ none) := by
  have hc := sameCore_sendMid f n st
  have hd := dnode_doSend f n st
  obtain ⟨hxn, -⟩ := node_doSend_tro (J := impl f) f n st
  rw [hd]
  simp only [tnode, hxn]
  rw [hc.actRound] at hr
  have hgate' : (sendMid f n st).RoundsGate := by
    unfold Node.RoundsGate at hgate ⊢
    rw [← hc.fast]
    exact hgate
  rw [hc.findCommitted]
  simp only [sendMid] at hgate' hr ⊢
  generalize sendRbcX (J := impl f) f n ((Net f).node st n) = y at *
  obtain ⟨e1, e2, -⟩ := Node.activate_core (y.1 : Node)
  have key := tro_after_send f n r y hgate' hr
  refine ⟨key.1, fun v hv => key.2.1 v (by rw [← e1 r]; exact hv),
    fun hcom v hv => key.2.2 hcom v (by rw [← e2]; exact hv)⟩

omit [ConsensusValSerial] [ConsensusNodeAssump] [AsksConfig] [StandardConfig f]
  [ConsensusParticipant] [ConsensusCommittee] in
/-- The fields of a node that the TRO deliveries do not change. -/
theorem Node.recvTroOutput_core (a : Node) (r : ℕ) (out : TroOutput) :
    (a.recvTroOutput r out).decisions = a.decisions ∧
      (a.recvTroOutput r out).rbc1Outputs = a.rbc1Outputs ∧
      (a.recvTroOutput r out).rbc2Outputs = a.rbc2Outputs ∧
      (a.recvTroOutput r out).validVotes = a.validVotes ∧
      (a.recvTroOutput r out).actRound = a.actRound := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem collectTro_core (n : ℕ) (z : Node) (w : Instances (DasRound.impl f).NodeState) :
    let y := ((impl f).collectTroOutputs (DasRound.impl f) n (z, w)).1
    (y : Node).decisions = z.decisions ∧ (y : Node).rbc1Outputs = z.rbc1Outputs ∧
      (y : Node).rbc2Outputs = z.rbc2Outputs ∧ (y : Node).validVotes = z.validVotes ∧
      (y : Node).actRound = z.actRound ∧ (y : Node).fast = z.fast := by
  suffices ∀ (l : List TroId) (p : (impl f).TroNodeState (DasRound.impl f)),
      let y := (l.foldl (fun p r =>
        match (DasRound.impl f).tryDeliver n ((DasRound.impl f).instOf n p.2 r) with
        | some out => ((impl f).troHandleDeliver n r out p.1,
            p.2.setInst r ((DasRound.impl f).markDelivered n ((DasRound.impl f).instOf n p.2 r)))
        | none => p) p).1
      (y : Node).decisions = (p.1 : Node).decisions ∧ (y : Node).rbc1Outputs = (p.1 :
          Node).rbc1Outputs ∧
        (y : Node).rbc2Outputs = (p.1 : Node).rbc2Outputs ∧
        (y : Node).validVotes = (p.1 : Node).validVotes ∧ (y : Node).actRound = (p.1 :
            Node).actRound ∧ (y : Node).fast = (p.1 : Node).fast
    from this _ _
  intro l
  induction l with
  | nil => exact fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons r l ih =>
    intro p
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (match (DasRound.impl f).tryDeliver n
      ((DasRound.impl f).instOf n p.2 r) with
      | some out => ((impl f).troHandleDeliver n r out p.1,
          p.2.setInst r ((DasRound.impl f).markDelivered n ((DasRound.impl f).instOf n p.2 r)))
      | none => p)
    simp only [List.foldl_cons]
    refine ⟨h1.trans ?_, h2.trans ?_, h3.trans ?_, h4.trans ?_, h5.trans ?_,
      h6.trans ?_⟩ <;> split <;> rfl

theorem icgCollect_J (n : ℕ) (s : ((impl f).troX f).IcgNodeState IndexCoverGather.impl) :
    (((impl f).troX f).collectOutputs IndexCoverGather.impl n s).1.1 = s.1.1 := by
  suffices ∀ (l : List ℕ) (p : ((impl f).troX f).IcgNodeState IndexCoverGather.impl),
      (l.foldl (fun p i =>
        match IndexCoverGather.impl.tryOutput n (IndexCoverGather.impl.instOf n p.2 i) with
        | some out => (((impl f).troX f).icgHandleOutput n i out p.1,
            p.2.setInst i (IndexCoverGather.impl.markOutput n (IndexCoverGather.impl.instOf n p.2
                i)))
        | none => p) p).1.1 = p.1.1 from this _ _
  intro l
  induction l with
  | nil => exact fun _ => rfl
  | cons i l ih =>
    intro p
    simp only [List.foldl_cons]
    rw [ih]
    split <;> rfl

/-- A local step of a node: it decides (`decideAll`), and receives the TRO outputs. -/
theorem dnode_doLocalStep {n : ℕ} {st : (Net f).State} {e : (Net f).NodeState × ℚ}
    (he : e ∈ (Net f).localStep n ((Net f).node st n)) :
    let d := dnode f ((Net f).doLocalStep n e.1 st) n
    d.decisions = (dnode f st n).decideAll.decisions ∧
      d.rbc1Outputs = (dnode f st n).rbc1Outputs ∧ d.rbc2Outputs = (dnode f st n).rbc2Outputs ∧
      d.validVotes = (dnode f st n).validVotes ∧ d.actRound = (dnode f st n).actRound ∧
      d.fast = (dnode f st n).fast := by
  intro d
  obtain ⟨e1, he1, rfl⟩ := List.mem_map.1 he
  obtain ⟨e2, he2, rfl⟩ := List.mem_map.1 he1
  obtain ⟨e3, he3, rfl⟩ := List.mem_map.1 he2
  have he3' : e3 = ((dnode f st n).decideAll, 1) := List.mem_singleton.1 he3
  subst he3'
  have hd : d = (((impl f).collectTroOutputs (DasRound.impl f) n ((dnode f st n).decideAll,
      (DasRound.impl f).localStepAll n (xnode (J := impl f) f st n).2)).1 : Node) := by
    simp only [d, dnode, xnode, MvaImpl.node_doLocalStep, ite_true]
    exact icgCollect_J f n _
  rw [hd]
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := collectTro_core f n ((dnode f st n).decideAll)
    ((DasRound.impl f).localStepAll n (xnode (J := impl f) f st n).2)
  obtain ⟨ds, eds⟩ := Node.decideAll_eq (dnode f st n)
  refine ⟨c1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [c2, eds]
  · rw [c3, eds]
  · rw [c4, eds]
  · rw [c5, eds]
  · rw [c6, eds]

theorem handle_actPayload (n src r : ℕ) (s : (Net f).NodeState) :
    ((Net f).handleMsg n (src, actPayload r) s).1.1.1 = (s.1.1.1 : Node).recvActivated r src := by
  have h1 : rbcPayload (actPayload r) = none := rbcPayload_protoFrame _
  have h2 : protoPayload (actPayload r) = some (protoFrame (encodeActivated r)) :=
    protoPayload_protoFrame _
  have h3 : instPayload (protoFrame (encodeActivated r)) = none := instPayload_protoFrame _
  have h4 : protoPayload (protoFrame (encodeActivated r)) = some (encodeActivated r) :=
    protoPayload_protoFrame _
  change (MvaImplWithRBC.brachaHandleMsg _ n (src, actPayload r) s).1.1.1 = _
  simp only [MvaImplWithRBC.brachaHandleMsg, h1, h2]
  change (MvaImplWithRbcIcg.icgHandleMsg _ _ n (src, protoFrame (encodeActivated r)) s.1).1.1 = _
  simp only [MvaImplWithRbcIcg.icgHandleMsg, h3, h4]
  change (s.1.1.1 : Node).handleMsg (src, encodeActivated r) = _
  simp [Node.handleMsg, decodeActivated_encodeActivated]

theorem handle_dasPayload (n src : ℕ) (q : ByteString) (s : (Net f).NodeState) :
    ((Net f).handleMsg n (src, dasPayload q) s).1.1.1 = (s.1.1.1 : Node).handleMsg (src, q) := by
  have h1 : rbcPayload (dasPayload q) = none := rbcPayload_protoFrame _
  have h2 : protoPayload (dasPayload q) = some (protoFrame q) := protoPayload_protoFrame _
  have h3 : instPayload (protoFrame q) = none := instPayload_protoFrame _
  have h4 : protoPayload (protoFrame q) = some q := protoPayload_protoFrame _
  change (MvaImplWithRBC.brachaHandleMsg _ n (src, dasPayload q) s).1.1.1 = _
  simp only [MvaImplWithRBC.brachaHandleMsg, h1, h2]
  change (MvaImplWithRbcIcg.icgHandleMsg _ _ n (src, protoFrame q) s.1).1.1 = _
  simp only [MvaImplWithRbcIcg.icgHandleMsg, h3, h4]
  rfl

/-- Delivering the message `q` of Das from `src`. -/
theorem dnode_doDeliver_das (n src : ℕ) (q : ByteString) (st : (Net f).State) :
    dnode f ((Net f).doDeliver n (src, dasPayload q) st) n = (dnode f st n).handleMsg (src, q) := by
  simp only [dnode, xnode, MvaImpl.node_doDeliver, ite_true]
  exact handle_dasPayload f n src q _

omit [ConsensusValSerial] [ConsensusNodeAssump] [AsksConfig] [StandardConfig f]
  [ConsensusParticipant] [ConsensusCommittee] in
/-- The part of the state of a node that only its sends change. -/
def Node.out (s : Node) : ℕ × Option ConsensusVal × Option (Option ConsensusVal) ×
    Option Ballot × Option (Option Ballot) :=
  (s.actRound, s.fast.lock.cand, s.fast.lock.mark, s.fast.grp.ballot, s.fast.grp.state)

/-- Delivering `<Activated, r>` from `src` records it. -/
theorem dnode_doDeliver_act (n src r : ℕ) (st : (Net f).State) :
    dnode f ((Net f).doDeliver n (src, actPayload r) st) n =
      (dnode f st n).recvActivated r src := by
  simp only [dnode, xnode, MvaImpl.node_doDeliver, ite_true]
  exact handle_actPayload f n src r _

section Abstract

variable (n : ℕ) (s : (Net f).NodeState)

theorem act_addValidVote (v : ConsensusVal) :
    (((Net f).addValidVote n v s).1.1.1 : Node).out = (s.1.1.1 : Node).out := rfl

theorem act_propose (v : ConsensusVal) :
    (((Net f).propose n v s).1.1.1 : Node).out = (s.1.1.1 : Node).out := by
  change (if (s.1.1.1 : Node).proposal = none then (s.1.1.1 : Node).propose v
    else s.1.1.1).out = _
  split <;> rfl

theorem act_markReturned :
    (((Net f).markReturned n s).1.1.1 : Node).out = (s.1.1.1 : Node).out := rfl

theorem act_handleMsg (msg : Message) :
    (((Net f).handleMsg n msg s).1.1.1 : Node).out = (s.1.1.1 : Node).out := by
  change ((MvaImplWithRBC.brachaHandleMsg _ n msg s).1.1.1 : Node).out = _
  unfold MvaImplWithRBC.brachaHandleMsg
  split
  · rfl
  · change ((MvaImplWithRbcIcg.icgHandleMsg _ _ n _ s.1).1.1 : Node).out = _
    unfold MvaImplWithRbcIcg.icgHandleMsg
    split
    · rfl
    · next q _ _ =>
      change ((s.1.1.1 : Node).handleMsg (msg.1, q)).out = _
      generalize (s.1.1.1 : Node) = a
      have h1 : (a.handleMsg (msg.1, q)).actRound = a.actRound := by rw [Node.handleMsg_eq]
      have h2 : (a.handleMsg (msg.1, q)).fast.lock.cand = a.fast.lock.cand ∧
          (a.handleMsg (msg.1, q)).fast.lock.mark = a.fast.lock.mark :=
        ⟨(Node.handleMsg_lock (msg.1, q) a).1, (Node.handleMsg_lock (msg.1, q) a).2.1⟩
      have h3 : (a.handleMsg (msg.1, q)).fast.grp.ballot = a.fast.grp.ballot ∧
          (a.handleMsg (msg.1, q)).fast.grp.state = a.fast.grp.state :=
        ⟨(Node.handleMsg_grp (msg.1, q) a).1, (Node.handleMsg_grp (msg.1, q) a).2.1⟩
      unfold Node.out
      rw [h1, h2.1, h2.2, h3.1, h3.2]
    · rfl
  · rfl

theorem act_calls :
    (((Net f).asksActivate n s).1.1.1.1 : Node) = s.1.1.1 ∧
      (((Net f).asksDeal n s).1.1.1.1 : Node) = s.1.1.1 ∧
      (((Net f).asksReconstruct n s).1.1.1.1 : Node) = s.1.1.1 ∧
      (((Net f).asksCallEval n s).1.1.1.1 : Node) = s.1.1.1 ∧
      (((Net f).crhCallEval n s).1.1.1.1 : Node) = s.1.1.1 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem act_crhDeliv (str : ByteString) (h : Digest) :
    (((Net f).crhHandleDelivEval n str h s).1.1.1 : Node) = s.1.1.1 := rfl

theorem act_asksDelivDeal (d : DealId) :
    (((Net f).asksHandleDelivDeal n d s).1.1.1 : Node) = s.1.1.1 := by
  change ((impl f).routeId (DasRound.impl f) n d _ _ s.1.1).1 = _
  unfold routeId
  split <;> rfl

theorem act_asksDelivEval (e : EvalId) (v : ℕ) :
    (((Net f).asksHandleDelivEval n e v s).1.1.1 : Node) = s.1.1.1 := by
  change ((impl f).routeId (DasRound.impl f) n e.1 _ _ s.1.1).1 = _
  unfold routeId
  split <;> rfl

end Abstract

/-- Only a send by a node changes its activated rounds, its candidate, its mark, its ballot and its
state. -/
theorem step_out {st st' : (Net f).State} (hstep : (Net f).sem.step st st') (k : ℕ) :
    (dnode f st' k).out = (dnode f st k).out ∨ st' = (Net f).doSend k st := by
  cases hstep with
  | @addValidVote nid v _ =>
    refine .inl ?_
    simp only [dnode, xnode, MvaImpl.node_doAddValidVote]
    split_ifs with hn
    · subst hn
      exact act_addValidVote f k _ v
    · rfl
  | @propose nid v _ =>
    refine .inl ?_
    simp only [dnode, xnode, MvaImpl.node_doPropose]
    split_ifs with hn
    · subst hn
      exact act_propose f k _ v
    · rfl
  | @«return» nid _ _ =>
    refine .inl ?_
    simp only [dnode, xnode, MvaImpl.node_doReturn]
    split_ifs with hn
    · subst hn
      exact act_markReturned f k _
    · rfl
  | ofLocal h he =>
    cases h with
    | @deliver nid msg =>
      rw [List.mem_singleton.1 he]
      refine .inl ?_
      simp only [dnode, xnode, MvaImpl.node_doDeliver]
      split_ifs with hn
      · subst hn
        exact act_handleMsg f k _ msg
      · rfl
    | @localStep nid _ h1 h2 =>
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
      refine .inl ?_
      by_cases hn : k = nid
      · subst hn
        obtain ⟨-, -, -, -, h1, h2⟩ := dnode_doLocalStep f he0
        unfold Node.out
        rw [h1, h2]
      · simp only [dnode, xnode, MvaImpl.node_doLocalStep, hn, ↓reduceIte]
    | @send nid _ h1 h2 =>
      rw [List.mem_singleton.1 he]
      by_cases hn : k = nid
      · subst hn
        exact .inr rfl
      · refine .inl ?_
        simp only [dnode, xnode, MvaImpl.node_doSend, hn, ↓reduceIte]
    | @asksActivate nid =>
      rw [List.mem_singleton.1 he]
      refine .inl ?_
      simp only [dnode, xnode, MvaImpl.node_doAsksActivate]
      split_ifs with hn
      · subst hn
        rw [(act_calls f k _).1]
      · rfl
    | @asksDeal nid =>
      rw [List.mem_singleton.1 he]
      refine .inl ?_
      simp only [dnode, xnode, MvaImpl.node_doAsksDeal]
      split_ifs with hn
      · subst hn
        rw [(act_calls f k _).2.1]
      · rfl
    | @asksReconstruct nid =>
      rw [List.mem_singleton.1 he]
      refine .inl ?_
      simp only [dnode, xnode, MvaImpl.node_doAsksReconstruct]
      split_ifs with hn
      · subst hn
        rw [(act_calls f k _).2.2.1]
      · rfl
    | @asksCallEval nid =>
      rw [List.mem_singleton.1 he]
      refine .inl ?_
      simp only [dnode, xnode, MvaImpl.node_doAsksCallEval]
      split_ifs with hn
      · subst hn
        rw [(act_calls f k _).2.2.2.1]
      · rfl
    | @crhCallEval nid =>
      rw [List.mem_singleton.1 he]
      refine .inl ?_
      simp only [dnode, xnode, MvaImpl.node_doCrhCallEval]
      split_ifs with hn
      · subst hn
        rw [(act_calls f k _).2.2.2.2]
      · rfl
    | @asksDelivDeal nid d =>
      rw [List.mem_singleton.1 he]
      refine .inl ?_
      simp only [dnode, xnode, MvaImpl.node_doAsksDelivDeal]
      split_ifs with hn
      · subst hn
        rw [act_asksDelivDeal f k _ d]
      · rfl
    | @asksDelivEval nid e v =>
      rw [List.mem_singleton.1 he]
      refine .inl ?_
      simp only [dnode, xnode, MvaImpl.node_doAsksDelivEval]
      split_ifs with hn
      · subst hn
        rw [act_asksDelivEval f k _ e v]
      · rfl
    | @crhDelivEval nid str hh =>
      rw [List.mem_singleton.1 he]
      refine .inl ?_
      simp only [dnode, xnode, MvaImpl.node_doCrhDelivEval]
      split_ifs with hn
      · subst hn
        rw [act_crhDeliv f k _ str hh]
      · rfl
    | byzSend =>
      rw [List.mem_singleton.1 he]
      exact .inl rfl
    | asksAdversary =>
      obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
      exact .inl rfl
    | crhByzCall =>
      rw [List.mem_singleton.1 he]
      exact .inl rfl
    | crhFix =>
      rw [List.mem_singleton.1 he]
      exact .inl rfl
    | pollReturn =>
      rw [List.mem_singleton.1 he]
      exact .inl rfl

end Send

/-! ### Facts on the reachable states, from their partners -/

/-! ### Bootstrap fields changed only by a send -/

section BootstrapTransport
variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusNodeAssump]
  [ConsensusCommittee] [AsksConfig] (f : ℕ) [StandardConfig f]

/-- The sent-input flag, sent-flush flag, early vote, and vote change only when the node sends. -/
def Node.bootstrapOut (s : Node) : Bool × Bool × Option ConsensusVal × Option (Option ConsensusVal) :=
  (s.fast.inSent, s.fast.flushSent, s.fast.early, s.fast.vote)

variable (n : ℕ) (s : (Net f).NodeState) in
theorem act_bootstrap_handleMsg (msg : Message) :
    (((Net f).handleMsg n msg s).1.1.1 : Node).bootstrapOut = (s.1.1.1 : Node).bootstrapOut := by
  change ((MvaImplWithRBC.brachaHandleMsg _ n msg s).1.1.1 : Node).bootstrapOut = _
  unfold MvaImplWithRBC.brachaHandleMsg
  split
  · rfl
  · change ((MvaImplWithRbcIcg.icgHandleMsg _ _ n _ s.1).1.1 : Node).bootstrapOut = _
    unfold MvaImplWithRbcIcg.icgHandleMsg
    split
    · rfl
    · next q _ _ =>
      change ((s.1.1.1 : Node).handleMsg (msg.1, q)).bootstrapOut = _
      generalize (s.1.1.1 : Node) = a
      exact Prod.ext (Node.handleMsg_bootstrap _ _).1
        (Prod.ext (Node.handleMsg_bootstrap _ _).2.1
          (Prod.ext (Node.handleMsg_fast _ _).2.2.2.1 (Node.handleMsg_fast _ _).2.1))
    · rfl
  · rfl

/-- A network step changes bootstrap sent-state only at the node's own send. -/
theorem step_bootstrapOut {st st' : (Net f).State} (hstep : (Net f).sem.step st st') (k : ℕ) :
    (dnode f st' k).bootstrapOut = (dnode f st k).bootstrapOut ∨ st' = (Net f).doSend k st := by
  cases hstep with
  | @addValidVote nid v _ =>
    refine .inl ?_
    simp only [dnode, xnode, MvaImpl.node_doAddValidVote]
    split_ifs with hn
    · subst hn
      rfl
    · rfl
  | @propose nid v _ =>
    refine .inl ?_
    simp only [dnode, xnode, MvaImpl.node_doPropose]
    split_ifs with hn
    · subst hn
      change (if (dnode f st k).proposal = none then (dnode f st k).propose v
        else dnode f st k).bootstrapOut = _
      split <;> rfl
    · rfl
  | @«return» nid _ _ =>
    refine .inl ?_
    simp only [dnode, xnode, MvaImpl.node_doReturn]
    split_ifs with hn
    · subst hn
      rfl
    · rfl
  | ofLocal h he =>
    cases h with
    | @deliver nid msg =>
      rw [List.mem_singleton.1 he]
      refine .inl ?_
      simp only [dnode, xnode, MvaImpl.node_doDeliver]
      split_ifs with hn
      · subst hn
        exact act_bootstrap_handleMsg f k _ msg
      · rfl
    | @localStep nid _ h1 h2 =>
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
      refine .inl ?_
      by_cases hn : k = nid
      · subst hn
        have hF := (dnode_doLocalStep f he0).2.2.2.2.2
        unfold Node.bootstrapOut
        rw [hF]
      · simp only [dnode, xnode, MvaImpl.node_doLocalStep, hn, ↓reduceIte]
    | @send nid _ h1 h2 =>
      rw [List.mem_singleton.1 he]
      by_cases hn : k = nid
      · subst hn
        exact .inr rfl
      · refine .inl ?_
        simp only [dnode, xnode, MvaImpl.node_doSend, hn, ↓reduceIte]
    | @asksActivate nid =>
      rw [List.mem_singleton.1 he]
      refine .inl ?_
      simp only [dnode, xnode, MvaImpl.node_doAsksActivate]
      split_ifs with hn
      · subst hn
        rw [(act_calls f k _).1]
      · rfl
    | @asksDeal nid =>
      rw [List.mem_singleton.1 he]
      refine .inl ?_
      simp only [dnode, xnode, MvaImpl.node_doAsksDeal]
      split_ifs with hn
      · subst hn
        rw [(act_calls f k _).2.1]
      · rfl
    | @asksReconstruct nid =>
      rw [List.mem_singleton.1 he]
      refine .inl ?_
      simp only [dnode, xnode, MvaImpl.node_doAsksReconstruct]
      split_ifs with hn
      · subst hn
        rw [(act_calls f k _).2.2.1]
      · rfl
    | @asksCallEval nid =>
      rw [List.mem_singleton.1 he]
      refine .inl ?_
      simp only [dnode, xnode, MvaImpl.node_doAsksCallEval]
      split_ifs with hn
      · subst hn
        rw [(act_calls f k _).2.2.2.1]
      · rfl
    | @crhCallEval nid =>
      rw [List.mem_singleton.1 he]
      refine .inl ?_
      simp only [dnode, xnode, MvaImpl.node_doCrhCallEval]
      split_ifs with hn
      · subst hn
        rw [(act_calls f k _).2.2.2.2]
      · rfl
    | @asksDelivDeal nid d =>
      rw [List.mem_singleton.1 he]
      refine .inl ?_
      simp only [dnode, xnode, MvaImpl.node_doAsksDelivDeal]
      split_ifs with hn
      · subst hn
        rw [act_asksDelivDeal f k _ d]
      · rfl
    | @asksDelivEval nid e v =>
      rw [List.mem_singleton.1 he]
      refine .inl ?_
      simp only [dnode, xnode, MvaImpl.node_doAsksDelivEval]
      split_ifs with hn
      · subst hn
        rw [act_asksDelivEval f k _ e v]
      · rfl
    | @crhDelivEval nid str hh =>
      rw [List.mem_singleton.1 he]
      refine .inl ?_
      simp only [dnode, xnode, MvaImpl.node_doCrhDelivEval]
      split_ifs with hn
      · subst hn
        rw [act_crhDeliv f k _ str hh]
      · rfl
    | byzSend =>
      rw [List.mem_singleton.1 he]
      exact .inl rfl
    | asksAdversary =>
      obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
      exact .inl rfl
    | crhByzCall =>
      rw [List.mem_singleton.1 he]
      exact .inl rfl
    | crhFix =>
      rw [List.mem_singleton.1 he]
      exact .inl rfl
    | pollReturn =>
      rw [List.mem_singleton.1 he]
      exact .inl rfl

end BootstrapTransport

section Chain

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusNodeAssump]
  [ConsensusCommittee] [ConsensusAssump] [AsksConfig] [TroConfig] {f : ℕ} [StandardConfig f]
  {RT : TroRefinement (DasRound.impl f)}

theorem chain_dnode {st : (Net f).State} {sX : ((impl f).troX f).State} {sJ : (impl f).State}
    {σ : TroId → (DasRound.impl f).State} (hc : Chain f RT st sX sJ σ) (n : ℕ) :
    dnode f st n = (impl f).node sJ n := by
  simp only [dnode]
  rw [hc.xnode_eq n]
  exact hc.2.2.2.node n

theorem chain_delivs {st : (Net f).State} {sX : ((impl f).troX f).State} {sJ : (impl f).State}
    {σ : TroId → (DasRound.impl f).State} (hc : Chain f RT st sX sJ σ) {n : ℕ}
    (hn : nodeIsByz n = false) (i : RbcId) :
    (n, i) ∈ sJ.1.2.delivs ↔ protoId i ∈ (bn (J := impl f) f st n).outputs := by
  rw [hc.2.2.2.rbcJ.delivs n i]
  exact (tf_rbc f RT hc).1 n hn (ownId none i)

variable (f RT) in
/-- Every reachable state has partners. -/
theorem exists_chain' {st : (Net f).State} (hv : (Net f).sem.ValidState st) :
    ∃ sX sJ σ, Chain f RT st sX sJ σ := exists_chain f RT hv

variable (RT)
variable {st : (Net f).State} (hv : (Net f).sem.ValidState st)
include RT hv

theorem dnode_ok (n : ℕ) : (dnode f st n).OK := by
  obtain ⟨sX, sJ, σ, hc⟩ := exists_chain f RT hv
  rw [chain_dnode hc]
  exact das_node_ok hc.2.2.1 n

/-- An RBC2 output of an honest node has been output by its node of Bracha's algorithm. -/
theorem rbc2_out {n k r : ℕ} (hn : nodeIsByz n = false)
    (h : (dnode f st n).rbc2Outputs.lookup (r, k) ≠ none) :
    protoId (rbc2Id k r) ∈ (bn (J := impl f) f st n).outputs := by
  obtain ⟨sX, sJ, σ, hc⟩ := exists_chain f RT hv
  rw [chain_dnode hc] at h
  exact (chain_delivs hc hn _).1 ((das_node_rbc2_received hc.2.2.1 r n k).1 h).1

theorem rbc1_out {n k r : ℕ} (hn : nodeIsByz n = false)
    (h : (dnode f st n).rbc1Outputs.lookup (r, k) ≠ none) :
    protoId (rbc1Id k r) ∈ (bn (J := impl f) f st n).outputs := by
  obtain ⟨sX, sJ, σ, hc⟩ := exists_chain f RT hv
  rw [chain_dnode hc] at h
  exact (chain_delivs hc hn _).1 ((das_node_rbc1_received hc.2.2.1 r n k).1 h).1

/-- RBC2 outputs agree, and are recorded once output by Bracha's algorithm. -/
theorem rbc2_transfer {n n' k r : ℕ} {x : ConsensusVal} (hn' : nodeIsByz n' = false)
    (h : (dnode f st n).rbc2Outputs.lookup (r, k) = some x)
    (ho : protoId (rbc2Id k r) ∈ (bn (J := impl f) f st n').outputs) :
    (dnode f st n').rbc2Outputs.lookup (r, k) = some x := by
  obtain ⟨sX, sJ, σ, hc⟩ := exists_chain f RT hv
  rw [chain_dnode hc] at h ⊢
  have hvx := das_node_rbc2_outputs_correct hc.2.2.1 r n k x h
  have hne := (das_node_rbc2_received hc.2.2.1 r n' k).2
    ⟨(chain_delivs hc hn' _).2 ho, by rw [hvx]; simp⟩
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hne
  rw [hy]
  have := das_node_rbc2_outputs_correct hc.2.2.1 r n' k y hy
  rw [hvx] at this
  exact this.symm

theorem rbc1_transfer {n n' k r : ℕ} {x : ConsensusVal} (hn' : nodeIsByz n' = false)
    (h : (dnode f st n).rbc1Outputs.lookup (r, k) = some x)
    (ho : protoId (rbc1Id k r) ∈ (bn (J := impl f) f st n').outputs) :
    (dnode f st n').rbc1Outputs.lookup (r, k) = some x := by
  obtain ⟨sX, sJ, σ, hc⟩ := exists_chain f RT hv
  rw [chain_dnode hc] at h ⊢
  have hvx := das_node_rbc1_outputs_correct hc.2.2.1 r n k x h
  have hne := (das_node_rbc1_received hc.2.2.1 r n' k).2
    ⟨(chain_delivs hc hn' _).2 ho, by rw [hvx]; simp⟩
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hne
  rw [hy]
  have := das_node_rbc1_outputs_correct hc.2.2.1 r n' k y hy
  rw [hvx] at this
  exact this.symm

/-- The outputs of honest senders, once output by Bracha's algorithm, are recorded. -/
theorem rbc_out_honest {n k r : ℕ} (hn : nodeIsByz n = false) (hk : nodeIsByz k = false) :
    (protoId (rbc1Id k r) ∈ (bn (J := impl f) f st n).outputs →
      (dnode f st n).rbc1Outputs.lookup (r, k) ≠ none) ∧
    (protoId (rbc2Id k r) ∈ (bn (J := impl f) f st n).outputs →
      (dnode f st n).rbc2Outputs.lookup (r, k) ≠ none) := by
  obtain ⟨sX, sJ, σ, hc⟩ := exists_chain f RT hv
  have hrv := (impl f).rbc_valid_of_valid hc.2.2.1
  have key : ∀ i : RbcId, i.1 = k → (n, i) ∈ sJ.1.2.delivs → rbcValue sJ.1.2 i ≠ none :=
    fun i hik hd => by
      obtain ⟨-, -, -, hval⟩ := rbc_deliv_valid hrv n i hd
      obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hval
      obtain ⟨w, rfl⟩ := das_rbc_value_encoded hc.2.2.1 i (hik ▸ hk) hp
      simp [rbcValue, hp, ConsensusValSerial.decode_encode]
  rw [chain_dnode hc]
  refine ⟨fun ho => ?_, fun ho => ?_⟩
  · have hd := (chain_delivs hc hn _).2 ho
    exact (das_node_rbc1_received hc.2.2.1 r n k).2 ⟨hd, key _ rfl hd⟩
  · have hd := (chain_delivs hc hn _).2 ho
    exact (das_node_rbc2_received hc.2.2.1 r n k).2 ⟨hd, key _ rfl hd⟩

/-- The Das nodes of two states along an execution are the nodes of reachable states of Das. -/
theorem dnode_reach {st' : (Net f).State} (hr : (Net f).sem.Reachable st st') :
    ∃ sJ sJ', (impl f).sem.ValidState sJ ∧ (impl f).sem.Reachable sJ sJ' ∧
      (∀ n, dnode f st n = (impl f).node sJ n) ∧ ∀ n, dnode f st' n = (impl f).node sJ' n := by
  obtain ⟨sX, sJ, σ, hc⟩ := exists_chain f RT hv
  obtain ⟨sX', sJ', σ', hc', -, hrJ⟩ := hc.reach hr
  exact ⟨sJ, sJ', hc.2.2.1, hrJ, chain_dnode hc, chain_dnode hc'⟩

/-- Monotonicity of the Das nodes along an execution. -/
theorem dnode_mono {st' : (Net f).State} (hr : (Net f).sem.Reachable st st') (n : ℕ) :
    (dnode f st n).validVotes ⊆ (dnode f st' n).validVotes ∧
      (∀ r, Node.ViewIncl r (dnode f st n) (dnode f st' n)) ∧
      (∀ r k x, (dnode f st n).rbc1Outputs.lookup (r, k) = some x →
        (dnode f st' n).rbc1Outputs.lookup (r, k) = some x) ∧
      (dnode f st n).actRound ≤ (dnode f st' n).actRound ∧
      (dnode f st n).actMsgs ⊆ (dnode f st' n).actMsgs ∧
      (∀ r, (dnode f st n).decision r ≠ .undecided → (dnode f st' n).decision r ≠ .undecided) ∧
      (∀ r v, (dnode f st n).decision r = .committed v →
        (dnode f st' n).decision r = .committed v) ∧
      (∀ v, (dnode f st n).proposal = some v → (dnode f st' n).proposal = some v) := by
  obtain ⟨sJ, sJ', hvJ, hrJ, e, e'⟩ := dnode_reach RT hv hr
  simp only [e, e']
  refine ⟨das_valid_vote_mono hrJ n, fun r k x h => ?_, fun r k x h => ?_,
    das_actRound_mono hrJ n, das_actMsgs_mono hrJ n, fun r h => das_undecided_mono hrJ r n h,
    fun r v h => das_committed_mono hvJ hrJ r n v h, fun v h => ?_⟩
  · rw [← das_node_rbc2_mono hvJ hrJ r n k (by rw [h]; simp)]
    exact h
  · rw [← das_node_rbc1_mono hvJ hrJ r n k (by rw [h]; simp)]
    exact h
  · rw [← das_propose_mono hrJ n (by rw [h]; simp)]
    exact h

/-- The senders of the RBC outputs of a node are participants. -/
theorem rbc_out_part {n r k : ℕ} :
    ((dnode f st n).rbc1Outputs.lookup (r, k) ≠ none → k ∈ participants) ∧
    ((dnode f st n).rbc2Outputs.lookup (r, k) ≠ none → k ∈ participants) := by
  obtain ⟨sX, sJ, σ, hc⟩ := exists_chain f RT hv
  rw [chain_dnode hc]
  exact das_rbc_out_participant hc.2.2.1

/-- `Follows` is preserved along an execution. -/
theorem dnode_follows_mono {st' : (Net f).State} (hr : (Net f).sem.Reachable st st') (n r : ℕ)
    {d : Decision} (h : Node.Follows d ((dnode f st n).decision r)) :
    Node.Follows d ((dnode f st' n).decision r) := by
  obtain ⟨sJ, sJ', hvJ, hrJ, e, e'⟩ := dnode_reach RT hv hr
  rw [e] at h
  rw [e']
  exact das_follows_mono hvJ hrJ n r h

/-- An honest node that has activated a TRO round has activated the round. -/
theorem tact_actRound {r : ℕ} (h : TAct (J := impl f) f r st) (n : ℕ) (hn1 : n ∈ participants)
    (hn2 : nodeIsByz n = false) : r ≤ (dnode f st n).actRound := by
  obtain ⟨sX, sJ, σ, hc⟩ := exists_chain f RT hv
  have ha := h n hn1 hn2
  rw [hc.xnode_eq n] at ha
  rw [chain_dnode hc]
  exact das_tro_act_round hc.2.2.1 ((hc.2.2.2.actT n r).1 ha)

/-- A node that has returned stays returned. -/
theorem dnode_returned_mono {st' : (Net f).State} (hr : (Net f).sem.Reachable st st') (n : ℕ)
    (h : (dnode f st n).returned = true) : (dnode f st' n).returned = true := by
  obtain ⟨sJ, sJ', hvJ, hrJ, e, e'⟩ := dnode_reach RT hv hr
  rw [e] at h
  rw [e']
  exact das_returned_mono hrJ n h

/-- An honest node that has committed `v`, and validated it, can return `v`. -/
theorem dnode_tryReturn {n ρ : ℕ} {x : ConsensusVal} (hn : nodeIsByz n = false)
    (hc : (dnode f st n).decision ρ = .committed x) (hx : x ∈ (dnode f st n).validVotes) :
    (impl f).tryReturn n (dnode f st n) = some x := by
  obtain ⟨sX, sJ, σ, hc'⟩ := exists_chain f RT hv
  rw [chain_dnode hc'] at hc hx ⊢
  exact das_tryReturn_of_committed_valid_vote hc'.2.2.1 n ρ x ((node_is_byz_false n).1 hn) hc hx

/-- A commit of an honest node: a weak quorum of honest nodes has activated its round, and its
value is validated by an honest node. -/
theorem commit_facts {n0 ρ : ℕ} {x : ConsensusVal} (hc : (dnode f st n0).decision ρ =
    .committed x) :
    (∃ wq, IsWeakQuorum wq ∧ ∀ k ∈ wq, k ∈ participants ∧ nodeIsByz k = false ∧
      ρ ≤ (dnode f st k).actRound) ∧
    ∃ j, j ∈ participants ∧ nodeIsByz j = false ∧ x ∈ (dnode f st j).validVotes := by
  obtain ⟨sX, sJ, σ, hch⟩ := exists_chain f RT hv
  have hvJ := hch.2.2.1
  simp only [chain_dnode hch] at hc ⊢
  have hq := Node.commitPre_iff_supp.1 (das_committed_prop hvJ ρ n0 x hc)
  obtain ⟨wq, hwq, hsub, hhon⟩ := quorum_exists_honest_weak_quorum hq
  have hvi := tro_state_valid_inst ((impl f).tro_valid_of_valid hvJ) ρ
  -- an honest RBC2 sender of `x` has output in TRO and validated `x`
  have key : ∀ k ∈ wq, ρ ≤ ((impl f).node sJ k).actRound ∧
      ∃ j, j ∈ participants ∧ nodeIsByz j = false ∧ x ∈ ((impl f).node sJ j).validVotes :=
    fun k hk => by
      have hl := (Node.mem_supp.1 (hsub hk)).2
      have hrv := das_node_rbc2_outputs_correct hvJ ρ n0 k x hl
      obtain ⟨j, hj, hjk, ho | ⟨hjp, hjx, -⟩⟩ := das_rbc2_origin hvJ ρ k x (hhon k hk).2 hrv
      · obtain ⟨out, hout, e, he, hev, -⟩ := ho
        rw [das_node_tro_outputs_correct hvJ] at hout
        have hact := das_tro_act_round hvJ (tro_output_activated ((impl f).tro_valid_of_valid hvJ) ρ j
          (by rw [hout]; simp))
        have hvote := tro_output_voted hvi j out hout e he
        rw [hev] at hvote
        refine ⟨?_, j, tro_vote_valid hvi j x hvote, (node_is_byz_false j).2 hj,
          das_tro_vote_inv hvJ ρ j x hj hvote⟩
        rcases Nat.eq_zero_or_pos ρ with rfl | hρ
        · exact Nat.zero_le _
        · rw [← hjk (by omega)]
          exact hact
      · refine ⟨?_, j, hjp, (node_is_byz_false j).2 hj, hjx⟩
        rcases das_rbc2_input_inv hvJ ρ k x (hhon k hk).2 hrv with ⟨-, h⟩ | ⟨rfl, -⟩
        · obtain ⟨out, hout, -⟩ := Node.troInput_spec h
          rw [das_node_tro_outputs_correct hvJ] at hout
          exact das_tro_act_round hvJ (tro_output_activated ((impl f).tro_valid_of_valid hvJ) ρ k
            (by rw [hout]; simp))
        · exact Nat.zero_le _
  obtain ⟨j, hj, -⟩ := weak_quorum_exists_honest hwq
  exact ⟨⟨wq, hwq, fun k hk => ⟨(hhon k hk).1, (node_is_byz_false k).2 (hhon k hk).2,
    (key k hk).1⟩⟩, (key j hj).2⟩

/-- TRO outputs, once received, are kept. -/
theorem dnode_tro_mono {st' : (Net f).State} (hr : (Net f).sem.Reachable st st') {n r : ℕ}
    (h : (dnode f st n).troOutputs.lookup r ≠ none) :
    (dnode f st' n).troOutputs.lookup r ≠ none := by
  obtain ⟨sJ, sJ', hvJ, hrJ, e, e'⟩ := dnode_reach RT hv hr
  rw [e] at h
  rw [e']
  obtain ⟨out, hout⟩ := Option.ne_none_iff_exists'.1 h
  rw [das_troOutputs_mono hvJ hrJ hout]
  simp

theorem dnode_troMaxRound_mono {st' : (Net f).State} (hr : (Net f).sem.Reachable st st') (n : ℕ) :
    (dnode f st n).troMaxRound ≤ (dnode f st' n).troMaxRound := by
  obtain ⟨sJ, sJ', hvJ, hrJ, e, e'⟩ := dnode_reach RT hv hr
  rw [e, e']
  exact das_troMaxRound_mono hrJ n

end Chain

/-! ### The persistent round-service gate -/

section VoteGate

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusNodeAssump]
  [ConsensusCommittee] [ConsensusAssump] [AsksConfig] [TroConfig] {f : ℕ} [StandardConfig f]
  (RT : TroRefinement (DasRound.impl f))

include RT in
/-- The round-zero vote persists along the implemented network execution. -/
theorem dnode_vote_mono {st st' : (Net f).State} (hv : (Net f).sem.ValidState st)
    (hr : (Net f).sem.Reachable st st') {n : ℕ} (h : (dnode f st n).fast.vote ≠ none) :
    (dnode f st' n).fast.vote ≠ none := by
  obtain ⟨sJ, sJ', -, hrJ, e, e'⟩ := dnode_reach RT hv hr
  rw [e] at h
  rw [e']
  clear e e'
  induction hrJ with
  | refl => exact h
  | tail _ hs ih => exact step_vote_ne_none hs ih

include RT in
/-- Passing `RoundsGate` persists along network executions. -/
theorem dnode_gate_mono {st st' : (Net f).State} (hv : (Net f).sem.ValidState st)
    (hr : (Net f).sem.Reachable st st') {n : ℕ} (h : (dnode f st n).RoundsGate) :
    (dnode f st' n).RoundsGate := by
  obtain ⟨sJ, sJ', -, hrJ, e, e'⟩ := dnode_reach RT hv hr
  rw [e] at h
  rw [e']
  clear e e'
  induction hrJ with
  | refl => exact h
  | tail _ hs ih => exact step_roundsGate hs ih

include RT in
/-- Received vote messages grow monotonically along network executions. -/
theorem dnode_voteMsgs_mono {st st' : (Net f).State} (hv : (Net f).sem.ValidState st)
    (hr : (Net f).sem.Reachable st st') (n : ℕ) :
    (dnode f st n).fast.voteMsgs ⊆ (dnode f st' n).fast.voteMsgs := by
  obtain ⟨sJ, sJ', -, hrJ, e, e'⟩ := dnode_reach RT hv hr
  simp only [e, e']
  clear e e'
  induction hrJ with
  | refl => exact List.Subset.refl _
  | tail _ hs ih => exact fun _ hx => step_voteMsgs_mono hs n (ih hx)

include RT in
/-- Activating TRO witnesses that every honest node has passed its service gate. -/
theorem tact_voted {st : (Net f).State} (hv : (Net f).sem.ValidState st) {r : ℕ}
    (h : TAct (J := impl f) f r st) : ∀ n, n ∈ participants → nodeIsByz n = false →
      (dnode f st n).RoundsGate := by
  intro n hn1 hn2
  obtain ⟨sX, sJ, σ, hc⟩ := exists_chain f RT hv
  have ha := h n hn1 hn2
  rw [hc.xnode_eq n] at ha
  rw [chain_dnode hc]
  exact das_tro_activation_vote hc.2.2.1 ((hc.2.2.2.actT n r).1 ha)

include RT in
/-- An RBC1 output can only have arrived after its receiver passed `RoundsGate`. -/
theorem dnode_rbc1_vote {st : (Net f).State} (hv : (Net f).sem.ValidState st) {n r k : ℕ}
    (h : (dnode f st n).rbc1Outputs.lookup (r, k) ≠ none) : (dnode f st n).RoundsGate := by
  obtain ⟨sX, sJ, σ, hc⟩ := exists_chain f RT hv
  rw [chain_dnode hc] at h ⊢
  exact das_rbc1_output_vote hc.2.2.1 h

include RT in
/-- An RBC2 output can only have arrived after its receiver passed `RoundsGate`. -/
theorem dnode_rbc2_vote {st : (Net f).State} (hv : (Net f).sem.ValidState st) {n r k : ℕ}
    (h : (dnode f st n).rbc2Outputs.lookup (r, k) ≠ none) : (dnode f st n).RoundsGate := by
  obtain ⟨sX, sJ, σ, hc⟩ := exists_chain f RT hv
  rw [chain_dnode hc] at h ⊢
  exact das_rbc2_output_vote hc.2.2.1 h

include RT in
/-- A TRO output can only have arrived after its receiver passed `RoundsGate`. -/
theorem dnode_tro_output_vote {st : (Net f).State} (hv : (Net f).sem.ValidState st) {n r : ℕ}
    (h : (dnode f st n).troOutputs.lookup r ≠ none) : (dnode f st n).RoundsGate := by
  obtain ⟨sX, sJ, σ, hc⟩ := exists_chain f RT hv
  rw [chain_dnode hc] at h ⊢
  exact das_tro_output_vote hc.2.2.1 h

end VoteGate

/-! ### Activation messages -/

section ActInv

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusNodeAssump]
  [ConsensusCommittee] [ConsensusAssump] [AsksConfig] [TroConfig] {f : ℕ} [StandardConfig f]

/-- Invariants of the messages `<Activated, r>`: honest nodes have broadcast them for their
activated
rounds, and the delivered ones are recorded. -/
structure ActInv (st : (Net f).State) : Prop where
  sent : ∀ k, nodeIsByz k = false → ∀ r, 1 ≤ r → r ≤ (dnode f st k).actRound →
    (k, actPayload r) ∈ st.sent
  recv : ∀ k src r, (k, (src, actPayload r)) ∈ st.delivered → (r, src) ∈ (dnode f st k).actMsgs

theorem actInv_of_valid (RT : TroRefinement (DasRound.impl f)) {st : (Net f).State}
    (hv : (Net f).sem.ValidState st) : ActInv st := by
  induction hv with
  | init =>
    refine ⟨fun k _ r h1 h2 => ?_, fun k src r hd => ?_⟩
    · have : (dnode f (Net f).sem.init k).actRound = 0 := rfl
      omega
    · change _ ∈ ([] : List _) at hd
      cases hd
  | @step st st' hv0 hstep ih =>
    have hr1 : (Net f).sem.Reachable st st' := .single hstep
    have hsent : st.sent ⊆ st'.sent :=
      (MvaImplWithRbcIcg.reach_grows (J := (impl f).troX f) hv0 hr1).2.2
    have hmono := dnode_mono RT hv0 hr1
    refine ⟨fun k hk r h1 h2 => ?_, fun k src r hd => ?_⟩
    · rcases step_out f hstep k with e | e
      · have e1 : (dnode f st' k).actRound = (dnode f st k).actRound := congrArg Prod.fst e
        rw [e1] at h2
        exact hsent (ih.sent k hk r h1 h2)
      · subst e
        by_cases hle : r ≤ (dnode f st k).actRound
        · exact hsent (ih.sent k hk r h1 hle)
        · rw [dnode_doSend_actRound] at h2
          exact actPayload_sent f st (by rw [← (sameCore_sendMid f k st).actRound]; omega) h2
    · rcases MvaImplWithRBC.step_cases hstep with ⟨-, -, hdl⟩ | ⟨nid, msg, rfl⟩ | ⟨nid, -, rfl⟩
      · rw [hdl] at hd
        exact (hmono k).2.2.2.2.1 (ih.recv k src r hd)
      · change (k, (src, actPayload r)) ∈ (nid, msg) :: st.delivered at hd
        rcases List.mem_cons.1 hd with he | hd
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
          rw [dnode_doDeliver_act]
          exact List.mem_cons_self
        · exact (hmono k).2.2.2.2.1 (ih.recv k src r hd)
      · exact (hmono k).2.2.2.2.1 (ih.recv k src r hd)

theorem dnode_bootstrap_mono (RT : TroRefinement (DasRound.impl f)) {st st' : (Net f).State}
    (hv : (Net f).sem.ValidState st) (hr : (Net f).sem.Reachable st st') (n : ℕ) :
    ((dnode f st n).fast.inSent = true → (dnode f st' n).fast.inSent = true) ∧
    (dnode f st n).fast.inMsgs ⊆ (dnode f st' n).fast.inMsgs ∧
    (dnode f st n).fast.flushMsgs ⊆ (dnode f st' n).fast.flushMsgs ∧
    ((dnode f st n).fast.flushSent = true → (dnode f st' n).fast.flushSent = true) := by
  obtain ⟨sJ, sJ', hvJ, hrJ, e, e'⟩ := dnode_reach RT hv hr
  simp only [e, e']
  exact das_bootstrap_mono hvJ hrJ n

theorem dnode_ready_mono (RT : TroRefinement (DasRound.impl f)) {st st' : (Net f).State}
    (hv : (Net f).sem.ValidState st) (hr : (Net f).sem.Reachable st st') (n : ℕ)
    (h : (dnode f st n).fast.ready (dnode f st n).validVotes = true) :
    (dnode f st' n).fast.ready (dnode f st' n).validVotes = true := by
  obtain ⟨sJ, sJ', hvJ, hrJ, e, e'⟩ := dnode_reach RT hv hr
  simp only [e, e'] at h ⊢
  exact das_ready_mono hvJ hrJ n h

theorem dnode_confirmResolved (RT : TroRefinement (DasRound.impl f)) {st : (Net f).State}
    (hv : (Net f).sem.ValidState st) (n : ℕ) :
    ConfirmResolved (dnode f st n).fast := by
  obtain ⟨sX, sJ, σ, hc⟩ := exists_chain f RT hv
  rw [chain_dnode hc]
  exact das_confirmResolved hc.2.2.1 n

theorem dnode_candBallotResolved (RT : TroRefinement (DasRound.impl f)) {st : (Net f).State}
    (hv : (Net f).sem.ValidState st) (n : ℕ) :
    CandBallotResolved (dnode f st n).fast := by
  obtain ⟨sX, sJ, σ, hc⟩ := exists_chain f RT hv
  rw [chain_dnode hc]
  exact das_candBallotResolved hc.2.2.1 n

theorem dnode_markSelfResolved (RT : TroRefinement (DasRound.impl f)) {st : (Net f).State}
    (hv : (Net f).sem.ValidState st) (n : ℕ) :
    MarkSelfResolved (dnode f st n).fast.lock := by
  obtain ⟨sX, sJ, σ, hc⟩ := exists_chain f RT hv
  rw [chain_dnode hc]
  exact das_markSelfResolved hc.2.2.1 n

theorem dnode_voteEarlyResolved (RT : TroRefinement (DasRound.impl f)) {st : (Net f).State}
    (hv : (Net f).sem.ValidState st) (n : ℕ) :
    VoteEarlyResolved (dnode f st n).fast := by
  obtain ⟨sX, sJ, σ, hc⟩ := exists_chain f RT hv
  rw [chain_dnode hc]
  exact das_voteEarlyResolved hc.2.2.1 n

theorem dnode_candEarlyResolved (RT : TroRefinement (DasRound.impl f)) {st : (Net f).State}
    (hv : (Net f).sem.ValidState st) (n : ℕ) :
    CandEarlyResolved (dnode f st n).fast := by
  obtain ⟨sX, sJ, σ, hc⟩ := exists_chain f RT hv
  rw [chain_dnode hc]
  exact das_candEarlyResolved hc.2.2.1 n

theorem dnode_castEarlyResolved (RT : TroRefinement (DasRound.impl f)) {st : (Net f).State}
    (hv : (Net f).sem.ValidState st) (n : ℕ) :
    CastEarlyResolved (dnode f st n).fast := by
  obtain ⟨sX, sJ, σ, hc⟩ := exists_chain f RT hv
  rw [chain_dnode hc]
  exact das_castEarlyResolved hc.2.2.1 n

theorem dnode_castSelfResolved (RT : TroRefinement (DasRound.impl f)) {st : (Net f).State}
    (hv : (Net f).sem.ValidState st) (n : ℕ) :
    CastSelfResolved (dnode f st n).fast := by
  obtain ⟨sX, sJ, σ, hc⟩ := exists_chain f RT hv
  rw [chain_dnode hc]
  exact das_castSelfResolved hc.2.2.1 n

theorem dnode_earlySelfResolved (RT : TroRefinement (DasRound.impl f)) {st : (Net f).State}
    (hv : (Net f).sem.ValidState st) (n : ℕ) :
    EarlySelfResolved (dnode f st n).fast := by
  obtain ⟨sX, sJ, σ, hc⟩ := exists_chain f RT hv
  rw [chain_dnode hc]
  exact das_earlySelfResolved hc.2.2.1 n

theorem dnode_candSelfResolved (RT : TroRefinement (DasRound.impl f)) {st : (Net f).State}
    (hv : (Net f).sem.ValidState st) (n : ℕ) :
    CandSelfResolved (dnode f st n).fast := by
  obtain ⟨sX, sJ, σ, hc⟩ := exists_chain f RT hv
  rw [chain_dnode hc]
  exact das_candSelfResolved hc.2.2.1 n

theorem dnode_earlyMsgs_mono (RT : TroRefinement (DasRound.impl f)) {st st' : (Net f).State}
    (hv : (Net f).sem.ValidState st) (hr : (Net f).sem.Reachable st st') (n : ℕ) :
    (dnode f st n).fast.earlyMsgs ⊆ (dnode f st' n).fast.earlyMsgs ∧
    (dnode f st n).fast.voteEarlyMsgs ⊆ (dnode f st' n).fast.voteEarlyMsgs ∧
    (dnode f st n).fast.earlySelfMsgs ⊆ (dnode f st' n).fast.earlySelfMsgs := by
  obtain ⟨sJ, sJ', -, hrJ, e, e'⟩ := dnode_reach RT hv hr
  rw [e, e']
  clear e e'
  induction hrJ with
  | refl => exact ⟨List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
  | tail _ hs ih =>
    exact ⟨List.Subset.trans ih.1 (step_earlyMsgs_mono hs n),
      List.Subset.trans ih.2.1 (step_voteEarlyMsgs_mono hs n),
      List.Subset.trans ih.2.2 (step_earlySelfMsgs_mono hs n)⟩

/-- A network send is a fast send of a node with the same bootstrap fields and proposal. -/
theorem sendMid_bootstrap (n : ℕ) (st : (Net f).State) :
    (sendMid f n st).activate.1.fast = (dnode f st n).fast ∧
    (sendMid f n st).activate.1.proposal = (dnode f st n).proposal ∧
    (sendMid f n st).activate.1.validVotes = (dnode f st n).validVotes := by
  rw [(Node.activate_eq _).1]
  have h := sameCore_sendMid f n st
  exact ⟨h.fast.symm, h.proposal.symm, h.validVotes.symm⟩

/-- Sent bootstrap state has corresponding wire messages, and delivered bootstrap messages are
recorded. -/
structure BootstrapNet (st : (Net f).State) : Prop where
  inputSent : ∀ n, (dnode f st n).fast.inSent = true → ∃ v,
    (dnode f st n).proposal = some v ∧ (n, dasPayload (encodeInput v)) ∈ st.sent
  flushSent : ∀ n, (dnode f st n).fast.flushSent = true →
    (n, dasPayload encodeFlush) ∈ st.sent ∨
      (∃ v, (n, dasPayload (encodeEarly v)) ∈ st.sent) ∨
      ((∃ w, (n, dasPayload (encodeInput w)) ∈ st.sent) ∧
        (n, dasPayload encodeEarlySelf) ∈ st.sent)
  earlySent : ∀ n v, (dnode f st n).fast.early = some v →
    (n, dasPayload (encodeEarly v)) ∈ st.sent ∨
      ((∃ w, (n, dasPayload (encodeInput w)) ∈ st.sent) ∧
        (n, dasPayload encodeEarlySelf) ∈ st.sent)
  inputRecv : ∀ n src v, (n, (src, dasPayload (encodeInput v))) ∈ st.delivered →
    ∃ w, (src, w) ∈ (dnode f st n).fast.inMsgs
  flushRecv : ∀ n src, (n, (src, dasPayload encodeFlush)) ∈ st.delivered →
    src ∈ (dnode f st n).fast.flushMsgs
  earlyRecv : ∀ n src v, (n, (src, dasPayload (encodeEarly v))) ∈ st.delivered →
    src ∈ (dnode f st n).fast.flushMsgs ∧ ∃ w, (src, w) ∈ (dnode f st n).fast.earlyMsgs
  earlySelfRecv : ∀ n src, (n, (src, dasPayload encodeEarlySelf)) ∈ st.delivered →
    src ∈ (dnode f st n).fast.flushMsgs ∧ src ∈ (dnode f st n).fast.earlySelfMsgs
  voteEarlyRecv : ∀ n src, (n, (src, dasPayload encodeVoteEarly)) ∈ st.delivered →
    src ∈ (dnode f st n).fast.voteEarlyMsgs
  voteSent : ∀ n, (dnode f st n).fast.vote ≠ none →
    (∃ o, (n, dasPayload (encodeVote o)) ∈ st.sent) ∨
      (∃ b, b.1.length ≤ participants.length ∧ (n, dasPayload (encodeCast b)) ∈ st.sent) ∨
      (∃ m : UInt8, m.toNat < 128 ∧ (maskToList m.toNat).length ≤ participants.length ∧
        (n, dasPayload (encodeCastEarly m)) ∈ st.sent) ∨
      (∃ m : UInt8, m.toNat < 128 ∧ (maskToList m.toNat).length ≤ participants.length ∧
        (n, dasPayload (encodeCastSelf m)) ∈ st.sent) ∨
      (((∃ v, (n, dasPayload (encodeEarly v)) ∈ st.sent) ∨
        ((∃ w, (n, dasPayload (encodeInput w)) ∈ st.sent) ∧
          (n, dasPayload encodeEarlySelf) ∈ st.sent)) ∧
        (n, dasPayload encodeVoteEarly) ∈ st.sent)
  voteRecv : ∀ n src p,
    ((∃ o, p = encodeVote o) ∨
      (∃ b, b.1.length ≤ participants.length ∧ p = encodeCast b) ∨
      (∃ m : UInt8, m.toNat < 128 ∧ (maskToList m.toNat).length ≤ participants.length ∧
        p = encodeCastEarly m) ∨
      (∃ m : UInt8, m.toNat < 128 ∧ (maskToList m.toNat).length ≤ participants.length ∧
        p = encodeCastSelf m)) →
    (n, (src, dasPayload p)) ∈ st.delivered →
    ∃ o, (src, o) ∈ (dnode f st n).fast.voteMsgs

/-- Authenticated network delivery and the fast send handler maintain the bootstrap ledger. -/
theorem bootstrapNet_of_valid (RT : TroRefinement (DasRound.impl f)) {st : (Net f).State}
    (hv : (Net f).sem.ValidState st) : BootstrapNet st := by
  induction hv with
  | init =>
    refine ⟨fun n h => ?_, fun n h => ?_, fun n v h => ?_, fun n src v h => ?_,
      fun n src h => ?_, fun n src v h => ?_, fun n src h => ?_, fun n src h => ?_,
      fun n h => ?_, fun n src p _ h => ?_⟩
    · change false = true at h; cases h
    · change false = true at h; cases h
    · change (none : Option _) = some v at h; cases h
    · change _ ∈ ([] : List _) at h; cases h
    · change _ ∈ ([] : List _) at h; cases h
    · change _ ∈ ([] : List _) at h; cases h
    · change _ ∈ ([] : List _) at h; cases h
    · change _ ∈ ([] : List _) at h; cases h
    · change (none : Option _) ≠ none at h; exact absurd rfl h
    · change _ ∈ ([] : List _) at h; cases h
  | @step st st' hv0 hs ih =>
    have hr : (Net f).sem.Reachable st st' := .single hs
    have hsent : st.sent ⊆ st'.sent :=
      (MvaImplWithRbcIcg.reach_grows (J := (impl f).troX f) hv0 hr).2.2
    have M := dnode_bootstrap_mono RT hv0 hr
    have Mv := dnode_voteMsgs_mono RT hv0 hr
    have Me := dnode_earlyMsgs_mono RT hv0 hr
    have hinputSent' : ∀ n, (dnode f st' n).fast.inSent = true → ∃ v,
        (dnode f st' n).proposal = some v ∧ (n, dasPayload (encodeInput v)) ∈ st'.sent := fun n h => by
      rcases step_bootstrapOut f hs n with hsame | rfl
      · have hi : (dnode f st' n).fast.inSent = (dnode f st n).fast.inSent :=
          congrArg Prod.fst hsame
        rw [hi] at h
        obtain ⟨v, hp, hm⟩ := ih.inputSent n h
        exact ⟨v, (dnode_mono RT hv0 hr n).2.2.2.2.2.2.2 v hp, hsent hm⟩
      · cases hb : (dnode f st n).fast.inSent with
        | true =>
          obtain ⟨v, hp, hm⟩ := ih.inputSent n hb
          exact ⟨v, (dnode_mono RT hv0 hr n).2.2.2.2.2.2.2 v hp, hsent hm⟩
        | false =>
          rw [dnode_doSend] at h
          have hB := sendMid_bootstrap n st
          obtain ⟨v, hp, hm⟩ := Node.fastSend_input_new n (sendMid f n st).activate.1 h
            (by rw [hB.1]; exact hb)
          rw [hB.2.1] at hp
          exact ⟨v, (dnode_mono RT hv0 hr n).2.2.2.2.2.2.2 v hp,
            MvaImpl.mem_sent_doSend (send_dasPayload f n _ hm)⟩
    have hearlySent' : ∀ n v, (dnode f st' n).fast.early = some v →
        (n, dasPayload (encodeEarly v)) ∈ st'.sent ∨
          ((∃ w, (n, dasPayload (encodeInput w)) ∈ st'.sent) ∧
            (n, dasPayload encodeEarlySelf) ∈ st'.sent) := fun n v h => by
      rcases step_bootstrapOut f hs n with hsame | rfl
      · have he : (dnode f st' n).fast.early = (dnode f st n).fast.early :=
          congrArg (fun x => x.2.2.1) hsame
        rw [he] at h
        exact (ih.earlySent n v h).imp (fun h => hsent h) fun ⟨⟨w, hw⟩, h2⟩ => ⟨⟨w, hsent hw⟩, hsent h2⟩
      · cases hb : (dnode f st n).fast.early with
        | some u =>
          have hB := sendMid_bootstrap n st
          rw [dnode_doSend] at h
          have heq : (dnode f ((Net f).doSend n st) n).fast.early = some u := by
            rw [dnode_doSend]
            exact Node.fastSend_early_mono (by rw [hB.1]; exact hb)
          rw [dnode_doSend] at heq
          have huv : u = v := Option.some.inj (heq.symm.trans h)
          subst huv
          exact (ih.earlySent n u hb).imp (fun h => hsent h) fun ⟨⟨w, hw⟩, h2⟩ => ⟨⟨w, hsent hw⟩, hsent h2⟩
        | none =>
          rw [dnode_doSend] at h
          have hB := sendMid_bootstrap n st
          rcases Node.fastSend_early_new n (sendMid f n st).activate.1 h
              (by rw [hB.1]; exact hb) with hm | ⟨hin, hes⟩
          · exact .inl (MvaImpl.mem_sent_doSend (send_dasPayload f n _ hm))
          · obtain ⟨w, -, hw⟩ := hinputSent' n (by rw [dnode_doSend]; exact hin)
            exact .inr ⟨⟨w, hw⟩, MvaImpl.mem_sent_doSend (send_dasPayload f n _ hes)⟩
    refine ⟨hinputSent', fun n h => ?_, hearlySent', fun n src v hd => ?_,
      fun n src hd => ?_, fun n src v hd => ?_, fun n src hd => ?_, fun n src hd => ?_,
      fun n h => ?_, fun n src p hp hd => ?_⟩
    · rcases step_bootstrapOut f hs n with hsame | rfl
      · have he : (dnode f st' n).fast.flushSent = (dnode f st n).fast.flushSent :=
          congrArg (fun x => x.2.1) hsame
        rw [he] at h
        exact (ih.flushSent n h).imp (fun h => hsent h)
          (Or.imp (fun ⟨v, hv⟩ => ⟨v, hsent hv⟩) fun ⟨⟨w, hw⟩, h2⟩ => ⟨⟨w, hsent hw⟩, hsent h2⟩)
      · cases hb : (dnode f st n).fast.flushSent with
        | true =>
          exact (ih.flushSent n hb).imp (fun h => hsent h)
            (Or.imp (fun ⟨v, hv⟩ => ⟨v, hsent hv⟩) fun ⟨⟨w, hw⟩, h2⟩ => ⟨⟨w, hsent hw⟩, hsent h2⟩)
        | false =>
          rw [dnode_doSend] at h
          have hB := sendMid_bootstrap n st
          rcases Node.fastSend_flush_new n (sendMid f n st).activate.1 h
              (by rw [hB.1]; exact hb) with hm | ⟨v, hm⟩ | ⟨hin, hes⟩
          · exact .inl (MvaImpl.mem_sent_doSend (send_dasPayload f n _ hm))
          · exact .inr (.inl ⟨v, MvaImpl.mem_sent_doSend (send_dasPayload f n _ hm)⟩)
          · obtain ⟨w, -, hw⟩ := hinputSent' n (by rw [dnode_doSend]; exact hin)
            exact .inr (.inr ⟨⟨w, hw⟩, MvaImpl.mem_sent_doSend (send_dasPayload f n _ hes)⟩)
    · have hold : (n, (src, dasPayload (encodeInput v))) ∈ st.delivered →
          ∃ w, (src, w) ∈ (dnode f st' n).fast.inMsgs := fun h =>
        (ih.inputRecv n src v h).imp fun _ h => (M n).2.1 h
      rcases MvaImplWithRBC.step_cases hs with ⟨-, -, hdl⟩ | ⟨nid, msg, rfl⟩ | ⟨nid, -, rfl⟩
      · rw [hdl] at hd; exact hold hd
      · change (n, (src, dasPayload (encodeInput v))) ∈ (nid, msg) :: st.delivered at hd
        rcases List.mem_cons.1 hd with he | hd
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
          rw [dnode_doDeliver_das]
          exact Node.handleMsg_input _ _ _
        · exact hold hd
      · exact hold hd
    · have hold : (n, (src, dasPayload encodeFlush)) ∈ st.delivered →
          src ∈ (dnode f st' n).fast.flushMsgs := fun h =>
        (M n).2.2.1 (ih.flushRecv n src h)
      rcases MvaImplWithRBC.step_cases hs with ⟨-, -, hdl⟩ | ⟨nid, msg, rfl⟩ | ⟨nid, -, rfl⟩
      · rw [hdl] at hd; exact hold hd
      · change (n, (src, dasPayload encodeFlush)) ∈ (nid, msg) :: st.delivered at hd
        rcases List.mem_cons.1 hd with hx | hd
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
          rw [dnode_doDeliver_das]
          exact Node.handleMsg_flush _ _
        · exact hold hd
      · exact hold hd
    · have hold : (n, (src, dasPayload (encodeEarly v))) ∈ st.delivered →
          src ∈ (dnode f st' n).fast.flushMsgs ∧ ∃ w, (src, w) ∈ (dnode f st' n).fast.earlyMsgs :=
        fun h =>
          ⟨(M n).2.2.1 (ih.earlyRecv n src v h).1,
            (ih.earlyRecv n src v h).2.imp fun _ h => (Me n).1 h⟩
      rcases MvaImplWithRBC.step_cases hs with ⟨-, -, hdl⟩ | ⟨nid, msg, rfl⟩ | ⟨nid, -, rfl⟩
      · rw [hdl] at hd; exact hold hd
      · change (n, (src, dasPayload (encodeEarly v))) ∈ (nid, msg) :: st.delivered at hd
        rcases List.mem_cons.1 hd with hx | hd
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
          rw [dnode_doDeliver_das]
          exact Node.handleMsg_early _ _ _
        · exact hold hd
      · exact hold hd
    · have hold : (n, (src, dasPayload encodeEarlySelf)) ∈ st.delivered →
          src ∈ (dnode f st' n).fast.flushMsgs ∧ src ∈ (dnode f st' n).fast.earlySelfMsgs :=
        fun h =>
          ⟨(M n).2.2.1 (ih.earlySelfRecv n src h).1, (Me n).2.2 (ih.earlySelfRecv n src h).2⟩
      rcases MvaImplWithRBC.step_cases hs with ⟨-, -, hdl⟩ | ⟨nid, msg, rfl⟩ | ⟨nid, -, rfl⟩
      · rw [hdl] at hd; exact hold hd
      · change (n, (src, dasPayload encodeEarlySelf)) ∈ (nid, msg) :: st.delivered at hd
        rcases List.mem_cons.1 hd with hx | hd
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
          rw [dnode_doDeliver_das]
          exact Node.handleMsg_earlySelf _ _
        · exact hold hd
      · exact hold hd
    · have hold : (n, (src, dasPayload encodeVoteEarly)) ∈ st.delivered →
          src ∈ (dnode f st' n).fast.voteEarlyMsgs := fun h =>
        (Me n).2.1 (ih.voteEarlyRecv n src h)
      rcases MvaImplWithRBC.step_cases hs with ⟨-, -, hdl⟩ | ⟨nid, msg, rfl⟩ | ⟨nid, -, rfl⟩
      · rw [hdl] at hd; exact hold hd
      · change (n, (src, dasPayload encodeVoteEarly)) ∈ (nid, msg) :: st.delivered at hd
        rcases List.mem_cons.1 hd with hx | hd
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
          rw [dnode_doDeliver_das]
          exact Node.handleMsg_voteEarly _ _
        · exact hold hd
      · exact hold hd
    · by_cases hold : (dnode f st n).fast.vote ≠ none
      · exact (ih.voteSent n hold).imp
          (fun ⟨o, hm⟩ => ⟨o, hsent hm⟩)
          (Or.imp (fun ⟨b, hb, hm⟩ => ⟨b, hb, hsent hm⟩)
            (Or.imp (fun ⟨m, h1, h2, hm⟩ => ⟨m, h1, h2, hsent hm⟩)
              (Or.imp (fun ⟨m, h1, h2, hm⟩ => ⟨m, h1, h2, hsent hm⟩)
                (fun ⟨h1, h2⟩ => ⟨h1.imp (fun ⟨v, hv⟩ => ⟨v, hsent hv⟩)
                  (fun ⟨⟨w, hw⟩, hes⟩ => ⟨⟨w, hsent hw⟩, hsent hes⟩), hsent h2⟩))))
      · rcases step_bootstrapOut f hs n with hsame | rfl
        · have hv' : (dnode f st' n).fast.vote = (dnode f st n).fast.vote :=
            congrArg (fun x => x.2.2.2) hsame
          exact absurd (hv' ▸ h) hold
        · rw [dnode_doSend] at h
          have hB := sendMid_bootstrap n st
          rcases Node.fastSend_vote_new n (sendMid f n st).activate.1 h
              (by rw [hB.1]; exact not_not.1 hold) with
              ⟨o, hm⟩ | ⟨b, hb, hm⟩ | ⟨m, h1, h2, hm⟩ | ⟨m, h1, h2, hm⟩ | ⟨⟨v, hev⟩, hm⟩
          · exact .inl ⟨o, MvaImpl.mem_sent_doSend (send_dasPayload f n _ hm)⟩
          · exact .inr (.inl ⟨b, hb, MvaImpl.mem_sent_doSend (send_dasPayload f n _ hm)⟩)
          · exact .inr (.inr (.inl ⟨m, h1, h2, MvaImpl.mem_sent_doSend (send_dasPayload f n _ hm)⟩))
          · exact .inr (.inr (.inr (.inl ⟨m, h1, h2, MvaImpl.mem_sent_doSend (send_dasPayload f n _ hm)⟩)))
          · refine .inr (.inr (.inr (.inr ⟨?_, MvaImpl.mem_sent_doSend (send_dasPayload f n _ hm)⟩)))
            rcases hearlySent' n v (by rw [dnode_doSend]; exact hev) with h1 | h2
            · exact .inl ⟨v, h1⟩
            · exact .inr h2
    · have hold : (n, (src, dasPayload p)) ∈ st.delivered →
          ∃ o, (src, o) ∈ (dnode f st' n).fast.voteMsgs := fun h =>
        (ih.voteRecv n src p hp h).imp fun _ h => Mv n h
      rcases MvaImplWithRBC.step_cases hs with ⟨-, -, hdl⟩ | ⟨nid, msg, rfl⟩ | ⟨nid, -, rfl⟩
      · rw [hdl] at hd; exact hold hd
      · change (n, (src, dasPayload p)) ∈ (nid, msg) :: st.delivered at hd
        rcases List.mem_cons.1 hd with hx | hd
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
          rw [dnode_doDeliver_das]
          rcases hp with ⟨o, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨m, h1, h2, rfl⟩ | ⟨m, h1, h2, rfl⟩
          · exact Node.handleMsg_vote _ _ _
          · exact Node.handleMsg_cast_vote _ _ _ hb
          · exact Node.handleMsg_castEarly_vote _ _ _ h1 h2
          · exact Node.handleMsg_castSelf_vote _ _ _ h1 h2
        · exact hold hd
      · exact hold hd

/-- The candidate, the mark, the locked value and the recorded messages of a node are kept. -/
theorem dnode_lock_mono (RT : TroRefinement (DasRound.impl f)) {st st' : (Net f).State}
    (hv : (Net f).sem.ValidState st) (hr : (Net f).sem.Reachable st st') (n : ℕ) :
    (∀ v, (dnode f st n).fast.lock.cand = some v → (dnode f st' n).fast.lock.cand = some v) ∧
    (∀ m, (dnode f st n).fast.lock.mark = some m → (dnode f st' n).fast.lock.mark = some m) ∧
    (∀ u, (dnode f st n).fast.lock.value = some u → (dnode f st' n).fast.lock.value = some u) ∧
    (dnode f st n).fast.lock.candMsgs ⊆ (dnode f st' n).fast.lock.candMsgs ∧
    (dnode f st n).fast.lock.markMsgs ⊆ (dnode f st' n).fast.lock.markMsgs ∧
    (dnode f st n).fast.lock.markSelfMsgs ⊆ (dnode f st' n).fast.lock.markSelfMsgs ∧
    (dnode f st n).fast.lock.candEarlyMsgs ⊆ (dnode f st' n).fast.lock.candEarlyMsgs ∧
    (dnode f st n).fast.lock.candBallotMsgs ⊆ (dnode f st' n).fast.lock.candBallotMsgs ∧
    (dnode f st n).fast.lock.candSelfMsgs ⊆ (dnode f st' n).fast.lock.candSelfMsgs := by
  obtain ⟨sJ, sJ', -, hrJ, e, e'⟩ := dnode_reach RT hv hr
  simp only [e, e']
  clear e e'
  induction hrJ with
  | refl =>
    exact ⟨fun _ h => h, fun _ h => h, fun _ h => h,
      List.Subset.refl _, List.Subset.refl _, List.Subset.refl _,
      List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
  | tail _ hs ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ih
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := step_lock_mono hs n
    exact ⟨fun v h => g1 v (h1 v h), fun v h => g2 v (h2 v h), fun v h => g3 v (h3 v h),
      fun _ h => g4 (h4 h), fun _ h => g5 (h5 h), fun _ h => g6 (h6 h),
      fun _ h => g7 (h7 h), fun _ h => g8 (h8 h), fun _ h => g9 (h9 h)⟩

omit [ConsensusValSerial] [ConsensusParticipant] [ConsensusNodeAssump] [ConsensusCommittee]
  [ConsensusAssump] [AsksConfig] [TroConfig] in
theorem troInput_congr {a b : Node} (h : a.troOutputs = b.troOutputs) :
    a.troInput 0 = b.troInput 0 := by
  unfold Node.troInput
  rw [h]

omit [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig] [TroConfig] in
theorem fastSend_troOutputs (n : ℕ) (s : Node) : (s.fastSend n).1.troOutputs = s.troOutputs := rfl

/-- The lock of a node after a send. -/
theorem dnode_doSend_lock (n : ℕ) (st : (Net f).State) :
    ∃ o, (dnode f ((Net f).doSend n st) n).fast.lock = ((dnode f st n).fast.lock.send o
        ((dnode f st n).troOutputs.lookup 0).isSome).1 ∧
      o = (dnode f ((Net f).doSend n st) n).candInput ∧
      ∀ q ∈ ((dnode f st n).fast.lock.send o ((dnode f st n).troOutputs.lookup 0).isSome).2,
        (n, dasPayload q) ∈ ((Net f).doSend n st).sent ∨
        (∃ b, (dnode f ((Net f).doSend n st) n).fast.grp.state = some (some b) ∧
          (dnode f ((Net f).doSend n st) n).fast.lock.cand = some b.2 ∧
          q = encodeCand b.2 ∧ (n, dasPayload encodeStateConfirm) ∈ ((Net f).doSend n st).sent) ∨
        (∃ v, (dnode f ((Net f).doSend n st) n).fast.early = some v ∧
          (dnode f ((Net f).doSend n st) n).fast.lock.cand = some v ∧
          q = encodeCand v ∧
          ((n, dasPayload encodeCandEarly) ∈ ((Net f).doSend n st).sent ∨
            (n, dasPayload encodeDecEarly) ∈ ((Net f).doSend n st).sent)) ∨
        (∃ b, (dnode f ((Net f).doSend n st) n).fast.grp.ballot = some b ∧
          (dnode f ((Net f).doSend n st) n).fast.lock.cand = some b.2 ∧
          q = encodeCand b.2 ∧ (n, dasPayload encodeCandBallot) ∈ ((Net f).doSend n st).sent) ∨
        (∃ v, (dnode f ((Net f).doSend n st) n).fast.inSent = true ∧
          (dnode f st n).proposal = some v ∧
          (dnode f ((Net f).doSend n st) n).fast.lock.cand = some v ∧
          q = encodeCand v ∧ (n, dasPayload encodeCandSelf) ∈ ((Net f).doSend n st).sent) := by
  have hsc := sameCore_sendMid f n st
  have ha := (Node.activate_eq (sendMid f n st)).1
  have hF : (sendMid f n st).activate.1.fast = (dnode f st n).fast := by
    rw [ha]
    exact hsc.fast.symm
  have hT : (sendMid f n st).activate.1.troOutputs = (dnode f st n).troOutputs := by
    rw [ha]
    exact hsc.troOutputs.symm
  have hP : (sendMid f n st).activate.1.proposal = (dnode f st n).proposal := by
    rw [ha]
    exact hsc.proposal.symm
  obtain ⟨h1, h2⟩ := Node.fastSend_lock n (sendMid f n st).activate.1
  rw [hF, hT] at h1 h2
  refine ⟨((sendMid f n st).activate.1.fastSend n).1.candInput, ?_, by rw [dnode_doSend], fun q hq => ?_⟩
  · rw [dnode_doSend]; exact h1
  · rcases h2 q hq with hm | ⟨b, hst, hc, hqe, hconf⟩ | ⟨v, hear, hc, hqe, hce⟩ | ⟨b, hbal, hc, hqe, hcb⟩ | ⟨v, hin, hprop, hc, hqe, hcs⟩
    · exact .inl (MvaImpl.mem_sent_doSend (send_dasPayload f n _ hm))
    · refine .inr (.inl ⟨b, ?_, ?_, hqe, MvaImpl.mem_sent_doSend (send_dasPayload f n _ hconf)⟩)
      · rw [dnode_doSend]; exact hst
      · rw [dnode_doSend]; exact hc
    · refine .inr (.inr (.inl ⟨v, ?_, ?_, hqe, hce.imp (fun h => MvaImpl.mem_sent_doSend (send_dasPayload f n _ h))
          (fun h => MvaImpl.mem_sent_doSend (send_dasPayload f n _ h))⟩))
      · rw [dnode_doSend]; exact hear
      · rw [dnode_doSend]; exact hc
    · refine .inr (.inr (.inr (.inl ⟨b, ?_, ?_, hqe, MvaImpl.mem_sent_doSend (send_dasPayload f n _ hcb)⟩)))
      · rw [dnode_doSend]; exact hbal
      · rw [dnode_doSend]; exact hc
    · refine .inr (.inr (.inr (.inr ⟨v, ?_, hP ▸ hprop, ?_, hqe, MvaImpl.mem_sent_doSend (send_dasPayload f n _ hcs)⟩)))
      · rw [dnode_doSend]; exact hin
      · rw [dnode_doSend]; exact hc

/-- The ballot and the state of a node after a send: new ones are sent, and the state is fixed once the
node has the TRO output of round `0`. -/
theorem dnode_doSend_grp (n : ℕ) (st : (Net f).State) :
    (∀ b, (dnode f ((Net f).doSend n st) n).fast.grp.ballot = some b →
      (dnode f st n).fast.grp.ballot = some b ∨
        (n, dasPayload (encodeCast b)) ∈ ((Net f).doSend n st).sent ∨
        (∃ m : UInt8, m.toNat < 128 ∧ b.1 = maskToList m.toNat ∧
          (dnode f ((Net f).doSend n st) n).fast.early = some b.2 ∧
          (n, dasPayload (encodeCastEarly m)) ∈ ((Net f).doSend n st).sent) ∨
        (∃ m : UInt8, m.toNat < 128 ∧ b.1 = maskToList m.toNat ∧
          (dnode f ((Net f).doSend n st) n).fast.inSent = true ∧
          (n, dasPayload (encodeCastSelf m)) ∈ ((Net f).doSend n st).sent)) ∧
    (∀ o, (dnode f ((Net f).doSend n st) n).fast.grp.state = some o →
      (dnode f st n).fast.grp.state = some o ∨
        (n, dasPayload (encodeState o)) ∈ ((Net f).doSend n st).sent ∨
        (∃ b, o = some b ∧ (n, dasPayload encodeStateConfirm) ∈ ((Net f).doSend n st).sent)) ∧
    ((dnode f st n).troOutputs.lookup 0 ≠ none →
      (dnode f ((Net f).doSend n st) n).fast.grp.state ≠ none) := by
  have hsc := sameCore_sendMid f n st
  have ha := (Node.activate_eq (sendMid f n st)).1
  have hF : (sendMid f n st).activate.1.fast = (dnode f st n).fast := by
    rw [ha]
    exact hsc.fast.symm
  have hT : (sendMid f n st).activate.1.troOutputs = (dnode f st n).troOutputs := by
    rw [ha]
    exact hsc.troOutputs.symm
  obtain ⟨h1, h2⟩ := Node.fastSend_grp_new (nid := n) (s := (sendMid f n st).activate.1)
  rw [hF] at h1 h2
  rw [dnode_doSend]
  refine ⟨fun b h => (h1 b h).imp id fun h => h.imp
      (fun h => MvaImpl.mem_sent_doSend (send_dasPayload f n _ h))
      (Or.imp
        (fun ⟨m, h1', h2', h3', h4'⟩ => ⟨m, h1', h2', h3', MvaImpl.mem_sent_doSend (send_dasPayload f n _ h4')⟩)
        (fun ⟨m, h1', h2', h3', h4'⟩ => ⟨m, h1', h2', h3', MvaImpl.mem_sent_doSend (send_dasPayload f n _ h4')⟩)),
    fun o h => (h2 o h).imp id fun h => h.imp
      (fun h => MvaImpl.mem_sent_doSend (send_dasPayload f n _ h))
      (fun ⟨b, hb, hc⟩ => ⟨b, hb, MvaImpl.mem_sent_doSend (send_dasPayload f n _ hc)⟩), fun h => ?_⟩
  refine (Node.fastSend_vote_tro (nid := n) ?_).2
  rw [hT]
  exact Option.isSome_iff_ne_none.2 h

/-- The ballot, the state and the recorded ones of a node are kept. -/
theorem dnode_grp_mono (RT : TroRefinement (DasRound.impl f)) {st st' : (Net f).State}
    (hv : (Net f).sem.ValidState st) (hr : (Net f).sem.Reachable st st') (n : ℕ) :
    (∀ o, (dnode f st n).fast.grp.state = some o → (dnode f st' n).fast.grp.state = some o) ∧
    (dnode f st n).fast.grp.ballotMsgs ⊆ (dnode f st' n).fast.grp.ballotMsgs ∧
    (dnode f st n).fast.grp.stateMsgs ⊆ (dnode f st' n).fast.grp.stateMsgs ∧
    (dnode f st n).fast.grp.confirmMsgs ⊆ (dnode f st' n).fast.grp.confirmMsgs ∧
    (dnode f st n).fast.grp.castEarlyMsgs ⊆ (dnode f st' n).fast.grp.castEarlyMsgs ∧
    (dnode f st n).fast.grp.castSelfMsgs ⊆ (dnode f st' n).fast.grp.castSelfMsgs ∧
    (∀ b, (dnode f st n).fast.grp.ballot = some b → (dnode f st' n).fast.grp.ballot = some b) := by
  obtain ⟨sJ, sJ', hvJ, hrJ, e, e'⟩ := dnode_reach RT hv hr
  simp only [e, e']
  clear e e'
  induction hrJ with
  | refl =>
    exact ⟨fun _ h => h, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _,
      List.Subset.refl _, List.Subset.refl _, fun _ h => h⟩
  | tail hr1 hs ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih
    obtain ⟨g0, g1, g2, g3, g4, g5, g6⟩ := step_grp_mono hs n fun b hb => by
      rw [((das_groupInv (valid_reach_valid hvJ hr1)).ballot n b hb).1]
      simp
    exact ⟨fun o h => g1 o (h1 o h), fun _ h => g2 (h2 h), fun _ h => g3 (h3 h),
      fun _ h => g4 (h4 h), fun _ h => g5 (h5 h), fun _ h => g6 (h6 h), fun b h => g0 b (h7 b h)⟩

/-- Invariants of the messages of the group decision: honest nodes have broadcast their ballot and their
state (or compact forms `CastEarly`, `CastSelf`, `StateConfirm`), and delivered ones are recorded. -/
structure GroupNet (st : (Net f).State) : Prop where
  castSent : ∀ k b, (dnode f st k).fast.grp.ballot = some b →
    (k, dasPayload (encodeCast b)) ∈ st.sent ∨
    (∃ m : UInt8, m.toNat < 128 ∧ b.1 = maskToList m.toNat ∧
      ((k, dasPayload (encodeEarly b.2)) ∈ st.sent ∨
        ((∃ w, (k, dasPayload (encodeInput w)) ∈ st.sent) ∧
          (k, dasPayload encodeEarlySelf) ∈ st.sent)) ∧
      (k, dasPayload (encodeCastEarly m)) ∈ st.sent) ∨
    (∃ m : UInt8, m.toNat < 128 ∧ b.1 = maskToList m.toNat ∧
      (∃ v, (k, dasPayload (encodeInput v)) ∈ st.sent) ∧
      (k, dasPayload (encodeCastSelf m)) ∈ st.sent)
  stateSent : ∀ k o, (dnode f st k).fast.grp.state = some o →
    (k, dasPayload (encodeState o)) ∈ st.sent ∨
    (∃ b, o = some b ∧ (k, dasPayload encodeStateConfirm) ∈ st.sent)
  castRecv : ∀ k src b, b.1.length ≤ participants.length →
    (k, (src, dasPayload (encodeCast b))) ∈ st.delivered →
    ∃ c, (src, c) ∈ (dnode f st k).fast.grp.ballotMsgs
  castEarlyRecv : ∀ k src (m : UInt8), m.toNat < 128 →
    (maskToList m.toNat).length ≤ participants.length →
    (k, (src, dasPayload (encodeCastEarly m))) ∈ st.delivered →
    ∃ S, (src, S) ∈ (dnode f st k).fast.grp.castEarlyMsgs
  castSelfRecv : ∀ k src (m : UInt8), m.toNat < 128 →
    (maskToList m.toNat).length ≤ participants.length →
    (k, (src, dasPayload (encodeCastSelf m))) ∈ st.delivered →
    ∃ S, (src, S) ∈ (dnode f st k).fast.grp.castSelfMsgs
  stateRecv : ∀ k src o, (∀ b : Ballot, o = some b → b.1.length ≤ participants.length) →
    (k, (src, dasPayload (encodeState o))) ∈ st.delivered →
    ∃ c, (src, c) ∈ (dnode f st k).fast.grp.stateMsgs
  confirmRecv : ∀ k src, (k, (src, dasPayload encodeStateConfirm)) ∈ st.delivered →
    src ∈ (dnode f st k).fast.grp.confirmMsgs

theorem groupNet_of_valid (RT : TroRefinement (DasRound.impl f)) {st : (Net f).State}
    (hv : (Net f).sem.ValidState st) : GroupNet st := by
  induction hv with
  | init =>
    refine ⟨fun k v h => ?_, fun k v h => ?_, fun k src v _ hd => ?_,
      fun k src m _ _ hd => ?_, fun k src m _ _ hd => ?_,
      fun k src v _ hd => ?_, fun k src hd => ?_⟩
    · have : (dnode f (Net f).sem.init k).fast.grp.ballot = none := rfl
      rw [this] at h; cases h
    · have : (dnode f (Net f).sem.init k).fast.grp.state = none := rfl
      rw [this] at h; cases h
    · change _ ∈ ([] : List _) at hd; cases hd
    · change _ ∈ ([] : List _) at hd; cases hd
    · change _ ∈ ([] : List _) at hd; cases hd
    · change _ ∈ ([] : List _) at hd; cases hd
    · change _ ∈ ([] : List _) at hd; cases hd
  | @step st st' hv0 hstep ih =>
    have hv' : (Net f).sem.ValidState st' := .step hv0 hstep
    have hr1 : (Net f).sem.Reachable st st' := .single hstep
    have hsent : st.sent ⊆ st'.sent :=
      (MvaImplWithRbcIcg.reach_grows (J := (impl f).troX f) hv0 hr1).2.2
    have M := dnode_grp_mono RT hv0 hr1
    refine ⟨fun k v h => ?_, fun k v h => ?_, fun k src v hl hd => ?_,
      fun k src m hlt hlen hd => ?_, fun k src m hlt hlen hd => ?_,
      fun k src v hl hd => ?_, fun k src hd => ?_⟩
    · rcases step_out f hstep k with e | e
      · have e1 : (dnode f st' k).fast.grp.ballot = (dnode f st k).fast.grp.ballot :=
          congrArg (fun x => x.2.2.2.1) e
        rw [e1] at h
        exact (ih.castSent k v h).imp (fun h => hsent h)
          (Or.imp (fun ⟨m, h1, h2, h3, h4⟩ => ⟨m, h1, h2, h3.imp (fun h => hsent h)
              (fun ⟨⟨w, hw⟩, hes⟩ => ⟨⟨w, hsent hw⟩, hsent hes⟩), hsent h4⟩)
            (fun ⟨m, h1, h2, ⟨u, hu⟩, h4⟩ => ⟨m, h1, h2, ⟨u, hsent hu⟩, hsent h4⟩))
      · subst e
        rcases (dnode_doSend_grp k st).1 v h with h | h | ⟨m, hlt, hml, hear, hce⟩ | ⟨m, hlt, hml, hin, hcs⟩
        · exact (ih.castSent k v h).imp (fun h => hsent h)
            (Or.imp (fun ⟨m, h1, h2, h3, h4⟩ => ⟨m, h1, h2, h3.imp (fun h => hsent h)
                (fun ⟨⟨w, hw⟩, hes⟩ => ⟨⟨w, hsent hw⟩, hsent hes⟩), hsent h4⟩)
              (fun ⟨m, h1, h2, ⟨u, hu⟩, h4⟩ => ⟨m, h1, h2, ⟨u, hsent hu⟩, hsent h4⟩))
        · exact .inl h
        · exact .inr (.inl ⟨m, hlt, hml, (bootstrapNet_of_valid RT hv').earlySent k v.2 hear, hce⟩)
        · obtain ⟨u, -, hu⟩ := (bootstrapNet_of_valid RT hv').inputSent k hin
          exact .inr (.inr ⟨m, hlt, hml, ⟨u, hu⟩, hcs⟩)
    · rcases step_out f hstep k with e | e
      · have e1 : (dnode f st' k).fast.grp.state = (dnode f st k).fast.grp.state :=
          congrArg (fun x => x.2.2.2.2) e
        rw [e1] at h
        exact (ih.stateSent k v h).imp (fun h => hsent h) fun ⟨b, hb, hc⟩ => ⟨b, hb, hsent hc⟩
      · subst e
        rcases (dnode_doSend_grp k st).2.1 v h with h | h | ⟨b, hb, hc⟩
        · exact (ih.stateSent k v h).imp (fun h => hsent h) fun ⟨b, hb, hc⟩ => ⟨b, hb, hsent hc⟩
        · exact .inl h
        · exact .inr ⟨b, hb, hc⟩
    · have hold : (k, (src, dasPayload (encodeCast v))) ∈ st.delivered →
          ∃ w, (src, w) ∈ (dnode f st' k).fast.grp.ballotMsgs := fun hd =>
        (ih.castRecv k src v hl hd).imp fun _ h => (M k).2.1 h
      rcases MvaImplWithRBC.step_cases hstep with ⟨-, -, hdl⟩ | ⟨nid, msg, rfl⟩ | ⟨nid, -, rfl⟩
      · rw [hdl] at hd; exact hold hd
      · change (k, (src, dasPayload (encodeCast v))) ∈ (nid, msg) :: st.delivered at hd
        rcases List.mem_cons.1 hd with he | hd
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
          rw [dnode_doDeliver_das]
          exact (Node.handleMsg_grp_rec src _).1 v hl
        · exact hold hd
      · exact hold hd
    · have hold : (k, (src, dasPayload (encodeCastEarly m))) ∈ st.delivered →
          ∃ S, (src, S) ∈ (dnode f st' k).fast.grp.castEarlyMsgs := fun hd =>
        (ih.castEarlyRecv k src m hlt hlen hd).imp fun _ h => (M k).2.2.2.2.1 h
      rcases MvaImplWithRBC.step_cases hstep with ⟨-, -, hdl⟩ | ⟨nid, msg, rfl⟩ | ⟨nid, -, rfl⟩
      · rw [hdl] at hd; exact hold hd
      · change (k, (src, dasPayload (encodeCastEarly m))) ∈ (nid, msg) :: st.delivered at hd
        rcases List.mem_cons.1 hd with he | hd
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
          rw [dnode_doDeliver_das]
          exact Node.handleMsg_castEarly_rec src _ m hlt hlen
        · exact hold hd
      · exact hold hd
    · have hold : (k, (src, dasPayload (encodeCastSelf m))) ∈ st.delivered →
          ∃ S, (src, S) ∈ (dnode f st' k).fast.grp.castSelfMsgs := fun hd =>
        (ih.castSelfRecv k src m hlt hlen hd).imp fun _ h => (M k).2.2.2.2.2.1 h
      rcases MvaImplWithRBC.step_cases hstep with ⟨-, -, hdl⟩ | ⟨nid, msg, rfl⟩ | ⟨nid, -, rfl⟩
      · rw [hdl] at hd; exact hold hd
      · change (k, (src, dasPayload (encodeCastSelf m))) ∈ (nid, msg) :: st.delivered at hd
        rcases List.mem_cons.1 hd with he | hd
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
          rw [dnode_doDeliver_das]
          exact Node.handleMsg_castSelf_rec src _ m hlt hlen
        · exact hold hd
      · exact hold hd
    · have hold : (k, (src, dasPayload (encodeState v))) ∈ st.delivered →
          ∃ w, (src, w) ∈ (dnode f st' k).fast.grp.stateMsgs := fun hd =>
        (ih.stateRecv k src v hl hd).imp fun _ h => (M k).2.2.1 h
      rcases MvaImplWithRBC.step_cases hstep with ⟨-, -, hdl⟩ | ⟨nid, msg, rfl⟩ | ⟨nid, -, rfl⟩
      · rw [hdl] at hd; exact hold hd
      · change (k, (src, dasPayload (encodeState v))) ∈ (nid, msg) :: st.delivered at hd
        rcases List.mem_cons.1 hd with he | hd
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
          rw [dnode_doDeliver_das]
          exact (Node.handleMsg_grp_rec src _).2.1 v hl
        · exact hold hd
      · exact hold hd
    · have hold : (k, (src, dasPayload encodeStateConfirm)) ∈ st.delivered →
          src ∈ (dnode f st' k).fast.grp.confirmMsgs := fun hd =>
        (M k).2.2.2.1 (ih.confirmRecv k src hd)
      rcases MvaImplWithRBC.step_cases hstep with ⟨-, -, hdl⟩ | ⟨nid, msg, rfl⟩ | ⟨nid, -, rfl⟩
      · rw [hdl] at hd; exact hold hd
      · change (k, (src, dasPayload encodeStateConfirm)) ∈ (nid, msg) :: st.delivered at hd
        rcases List.mem_cons.1 hd with he | hd
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
          rw [dnode_doDeliver_das]
          exact (Node.handleMsg_grp_rec src _).2.2.1.1
        · exact hold hd
      · exact hold hd

/-- The invariants of the group decision, for the nodes of the network. -/
theorem dnode_groupInv (RT : TroRefinement (DasRound.impl f)) {st : (Net f).State}
    (hv : (Net f).sem.ValidState st) :
    ∃ sJ : (impl f).State, GroupInv sJ ∧ ∀ n, dnode f st n = (impl f).node sJ n := by
  obtain ⟨sX, sJ, σ, hc⟩ := exists_chain f RT hv
  exact ⟨sJ, das_groupInv hc.2.2.1, chain_dnode hc⟩

/-- Once all messages sent by `s` have been delivered to `n` by `t`, any ballot cast by an honest
node `k` in `s` is recorded in `n`'s `ballotMsgs` in `t`. -/
theorem dnode_ballotAt (RT : TroRefinement (DasRound.impl f)) {s t : (Net f).State} {n k : ℕ}
    {b : Ballot} (hv : (Net f).sem.ValidState s) (hst : (Net f).sem.Reachable s t)
    (hdel : ∀ msg ∈ s.sent, msg.1 ∈ participants → nodeIsByz msg.1 = false → (n, msg) ∈ t.delivered)
    (hk1 : k ∈ participants) (hk2 : nodeIsByz k = false)
    (hbal : (dnode f s k).fast.grp.ballot = some b) :
    ∃ c, (k, c) ∈ (dnode f t n).fast.grp.ballotMsgs := by
  have hvt := valid_reach_valid hv hst
  obtain ⟨sJ, G, e⟩ := dnode_groupInv RT hv
  have hblen : b.1.length ≤ participants.length := (G.ballot k b ((e k) ▸ hbal)).2.1
  have hgt := groupNet_of_valid RT hvt
  have hbt := bootstrapNet_of_valid RT hvt
  rcases (groupNet_of_valid RT hv).castSent k b hbal with
      hcast | ⟨m, hlt, hml, hear, hce⟩ | ⟨m, hlt, hml, ⟨v, hin⟩, hcs⟩
  · exact hgt.castRecv n k b hblen (hdel _ hcast hk1 hk2)
  · have hmlen : (maskToList m.toNat).length ≤ participants.length := hml ▸ hblen
    obtain ⟨S, hS⟩ := hgt.castEarlyRecv n k m hlt hmlen (hdel _ hce hk1 hk2)
    have he : ∃ w, (k, w) ∈ (dnode f t n).fast.earlyMsgs := by
      rcases hear with hear | ⟨⟨w, hw⟩, hes⟩
      · exact (hbt.earlyRecv n k b.2 (hdel _ hear hk1 hk2)).2
      · exact dnode_earlySelfResolved RT hvt n k
          (hbt.earlySelfRecv n k (hdel _ hes hk1 hk2)).2
          (hbt.inputRecv n k w (hdel _ hw hk1 hk2))
    exact dnode_castEarlyResolved RT hvt n k S hS he
  · have hmlen : (maskToList m.toNat).length ≤ participants.length := hml ▸ hblen
    obtain ⟨S, hS⟩ := hgt.castSelfRecv n k m hlt hmlen (hdel _ hcs hk1 hk2)
    have hi := hbt.inputRecv n k v (hdel _ hin hk1 hk2)
    exact dnode_castSelfResolved RT hvt n k S hS hi

/-- Invariants of the messages of the lock: honest nodes have broadcast their candidate and their
mark (or compact forms `StateConfirm`, `CandEarly`, `DecEarly`, `CandBallot`, `CandSelf`, `MarkSelf`),
and delivered ones are recorded. -/
structure LockNet (st : (Net f).State) : Prop where
  candSent : ∀ k v, (dnode f st k).fast.lock.cand = some v →
    (k, dasPayload (encodeCand v)) ∈ st.sent ∨
    (∃ b, (dnode f st k).fast.grp.ballot = some b ∧
      (k, dasPayload encodeStateConfirm) ∈ st.sent) ∨
    (((∃ u, (k, dasPayload (encodeEarly u)) ∈ st.sent) ∨
      ((∃ w, (k, dasPayload (encodeInput w)) ∈ st.sent) ∧
        (k, dasPayload encodeEarlySelf) ∈ st.sent)) ∧
      ((k, dasPayload encodeCandEarly) ∈ st.sent ∨
        (k, dasPayload encodeDecEarly) ∈ st.sent)) ∨
    (∃ b, (dnode f st k).fast.grp.ballot = some b ∧
      (k, dasPayload encodeCandBallot) ∈ st.sent) ∨
    ((∃ w, (k, dasPayload (encodeInput w)) ∈ st.sent) ∧
      (k, dasPayload encodeCandSelf) ∈ st.sent)
  markSent : ∀ k m, (dnode f st k).fast.lock.mark = some m →
    (k, dasPayload (encodeMark m)) ∈ st.sent ∨
    (∃ v, m = some v ∧ (dnode f st k).fast.lock.cand = some v ∧
      (k, dasPayload encodeMarkSelf) ∈ st.sent)
  candRecv : ∀ k src v, (k, (src, dasPayload (encodeCand v))) ∈ st.delivered →
    ∃ w, (src, w) ∈ (dnode f st k).fast.lock.candMsgs
  candEarlyRecv : ∀ k src, (k, (src, dasPayload encodeCandEarly)) ∈ st.delivered →
    src ∈ (dnode f st k).fast.lock.candEarlyMsgs
  decEarlyRecv : ∀ k src, (k, (src, dasPayload encodeDecEarly)) ∈ st.delivered →
    src ∈ (dnode f st k).fast.lock.candEarlyMsgs
  candBallotRecv : ∀ k src, (k, (src, dasPayload encodeCandBallot)) ∈ st.delivered →
    src ∈ (dnode f st k).fast.lock.candBallotMsgs
  candSelfRecv : ∀ k src, (k, (src, dasPayload encodeCandSelf)) ∈ st.delivered →
    src ∈ (dnode f st k).fast.lock.candSelfMsgs
  markRecv : ∀ k src m, (k, (src, dasPayload (encodeMark m))) ∈ st.delivered →
    ∃ w, (src, w) ∈ (dnode f st k).fast.lock.markMsgs
  markSelfRecv : ∀ k src, (k, (src, dasPayload encodeMarkSelf)) ∈ st.delivered →
    src ∈ (dnode f st k).fast.lock.markSelfMsgs

theorem lockNet_of_valid (RT : TroRefinement (DasRound.impl f)) {st : (Net f).State}
    (hv : (Net f).sem.ValidState st) : LockNet st := by
  induction hv with
  | init =>
    refine ⟨fun k v h => ?_, fun k v h => ?_, fun k src v hd => ?_,
      fun k src hd => ?_, fun k src hd => ?_, fun k src hd => ?_,
      fun k src hd => ?_, fun k src v hd => ?_, fun k src hd => ?_⟩
    · have : (dnode f (Net f).sem.init k).fast.lock.cand = none := rfl
      rw [this] at h; cases h
    · have : (dnode f (Net f).sem.init k).fast.lock.mark = none := rfl
      rw [this] at h; cases h
    · change _ ∈ ([] : List _) at hd; cases hd
    · change _ ∈ ([] : List _) at hd; cases hd
    · change _ ∈ ([] : List _) at hd; cases hd
    · change _ ∈ ([] : List _) at hd; cases hd
    · change _ ∈ ([] : List _) at hd; cases hd
    · change _ ∈ ([] : List _) at hd; cases hd
    · change _ ∈ ([] : List _) at hd; cases hd
  | @step st st' hv0 hstep ih =>
    have hv' : (Net f).sem.ValidState st' := .step hv0 hstep
    have hr1 : (Net f).sem.Reachable st st' := .single hstep
    have hsent : st.sent ⊆ st'.sent :=
      (MvaImplWithRbcIcg.reach_grows (J := (impl f).troX f) hv0 hr1).2.2
    have M := dnode_lock_mono RT hv0 hr1
    have MG := dnode_grp_mono RT hv0 hr1
    have hcandMono : ∀ k v, (dnode f st k).fast.lock.cand = some v →
        (k, dasPayload (encodeCand v)) ∈ st'.sent ∨
        (∃ b, (dnode f st' k).fast.grp.ballot = some b ∧
          (k, dasPayload encodeStateConfirm) ∈ st'.sent) ∨
        (((∃ u, (k, dasPayload (encodeEarly u)) ∈ st'.sent) ∨
          ((∃ w, (k, dasPayload (encodeInput w)) ∈ st'.sent) ∧
            (k, dasPayload encodeEarlySelf) ∈ st'.sent)) ∧
          ((k, dasPayload encodeCandEarly) ∈ st'.sent ∨
            (k, dasPayload encodeDecEarly) ∈ st'.sent)) ∨
        (∃ b, (dnode f st' k).fast.grp.ballot = some b ∧
          (k, dasPayload encodeCandBallot) ∈ st'.sent) ∨
        ((∃ w, (k, dasPayload (encodeInput w)) ∈ st'.sent) ∧
          (k, dasPayload encodeCandSelf) ∈ st'.sent) := fun k v h =>
      (ih.candSent k v h).imp (fun h => hsent h)
        (Or.imp (fun ⟨b, h1, h2⟩ => ⟨b, (MG k).2.2.2.2.2.2 b h1, hsent h2⟩)
          (Or.imp (fun ⟨h1, h2⟩ => ⟨h1.imp (fun ⟨u, hu⟩ => ⟨u, hsent hu⟩)
              (fun ⟨⟨w, hw⟩, hes⟩ => ⟨⟨w, hsent hw⟩, hsent hes⟩),
              h2.imp (fun h => hsent h) (fun h => hsent h)⟩)
            (Or.imp (fun ⟨b, h1, h2⟩ => ⟨b, (MG k).2.2.2.2.2.2 b h1, hsent h2⟩)
              (fun ⟨⟨w, hw⟩, hcs⟩ => ⟨⟨w, hsent hw⟩, hsent hcs⟩))))
    refine ⟨fun k v h => ?_, fun k m h => ?_, fun k src v hd => ?_,
      fun k src hd => ?_, fun k src hd => ?_, fun k src hd => ?_,
      fun k src hd => ?_, fun k src m hd => ?_, fun k src hd => ?_⟩
    · rcases step_out f hstep k with e | e
      · have e1 : (dnode f st' k).fast.lock.cand = (dnode f st k).fast.lock.cand :=
          congrArg (fun x => x.2.1) e
        rw [e1] at h
        exact hcandMono k v h
      · subst e
        obtain ⟨o, h1, -, h3⟩ := dnode_doSend_lock k st
        rw [h1] at h
        rcases Lock.send_new.1 v h with h | h
        · exact hcandMono k v h
        · rcases h3 _ h with hm | ⟨b, hst, -, -, hconf⟩ | ⟨u, hear, -, -, hce⟩ | ⟨b, hbal, -, -, hcb⟩ | ⟨u, hin, -, -, -, hcs⟩
          · exact .inl hm
          · obtain ⟨sJ', G', e'⟩ := dnode_groupInv RT hv'
            have hbalJ := (G'.commit k b ((e' k) ▸ hst)).2.1
            exact .inr (.inl ⟨b, (e' k).symm ▸ hbalJ, hconf⟩)
          · refine .inr (.inr (.inl ⟨?_, hce⟩))
            rcases (bootstrapNet_of_valid RT hv').earlySent k u hear with h1 | h2
            · exact .inl ⟨u, h1⟩
            · exact .inr h2
          · exact .inr (.inr (.inr (.inl ⟨b, hbal, hcb⟩)))
          · obtain ⟨w, -, hw⟩ := (bootstrapNet_of_valid RT hv').inputSent k hin
            exact .inr (.inr (.inr (.inr ⟨⟨w, hw⟩, hcs⟩)))
    · rcases step_out f hstep k with e | e
      · have e1 : (dnode f st' k).fast.lock.mark = (dnode f st k).fast.lock.mark :=
          congrArg (fun x => x.2.2.1) e
        rw [e1] at h
        exact (ih.markSent k m h).imp (fun h => hsent h)
          fun ⟨v, h1, h2, h3⟩ => ⟨v, h1, (M k).1 v h2, hsent h3⟩
      · subst e
        obtain ⟨o, h1, -, h3⟩ := dnode_doSend_lock k st
        rw [h1] at h
        rcases Lock.send_new.2 m h with h | h | ⟨v, rfl, hcand, hms⟩
        · exact (ih.markSent k m h).imp (fun h => hsent h)
            fun ⟨v, h1, h2, h3⟩ => ⟨v, h1, (M k).1 v h2, hsent h3⟩
        · rcases h3 _ h with hm | ⟨b, -, -, hqe, -⟩ | ⟨u, -, -, hqe, -⟩ | ⟨b, -, -, hqe, -⟩ | ⟨u, -, -, -, hqe, -⟩
          · exact .inl hm
          · cases m <;> simp [encodeMark, encodeCand] at hqe
          · cases m <;> simp [encodeMark, encodeCand] at hqe
          · cases m <;> simp [encodeMark, encodeCand] at hqe
          · cases m <;> simp [encodeMark, encodeCand] at hqe
        · rcases h3 _ hms with hm | ⟨b, -, -, hqe, -⟩ | ⟨u, -, -, hqe, -⟩ | ⟨b, -, -, hqe, -⟩ | ⟨u, -, -, -, hqe, -⟩
          · exact .inr ⟨v, rfl, h1 ▸ hcand, hm⟩
          · simp [encodeMarkSelf, encodeCand] at hqe
          · simp [encodeMarkSelf, encodeCand] at hqe
          · simp [encodeMarkSelf, encodeCand] at hqe
          · simp [encodeMarkSelf, encodeCand] at hqe
    · have hold : (k, (src, dasPayload (encodeCand v))) ∈ st.delivered →
          ∃ w, (src, w) ∈ (dnode f st' k).fast.lock.candMsgs := fun hd =>
        (ih.candRecv k src v hd).imp fun _ h => (M k).2.2.2.1 h
      rcases MvaImplWithRBC.step_cases hstep with ⟨-, -, hdl⟩ | ⟨nid, msg, rfl⟩ | ⟨nid, -, rfl⟩
      · rw [hdl] at hd; exact hold hd
      · change (k, (src, dasPayload (encodeCand v))) ∈ (nid, msg) :: st.delivered at hd
        rcases List.mem_cons.1 hd with he | hd
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
          rw [dnode_doDeliver_das]
          exact (Node.handleMsg_lock_rec src _).1 v
        · exact hold hd
      · exact hold hd
    · have hold : (k, (src, dasPayload encodeCandEarly)) ∈ st.delivered →
          src ∈ (dnode f st' k).fast.lock.candEarlyMsgs := fun hd =>
        (M k).2.2.2.2.2.2.1 (ih.candEarlyRecv k src hd)
      rcases MvaImplWithRBC.step_cases hstep with ⟨-, -, hdl⟩ | ⟨nid, msg, rfl⟩ | ⟨nid, -, rfl⟩
      · rw [hdl] at hd; exact hold hd
      · change (k, (src, dasPayload encodeCandEarly)) ∈ (nid, msg) :: st.delivered at hd
        rcases List.mem_cons.1 hd with he | hd
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
          rw [dnode_doDeliver_das]
          exact Node.handleMsg_candEarly_rec src _
        · exact hold hd
      · exact hold hd
    · have hold : (k, (src, dasPayload encodeDecEarly)) ∈ st.delivered →
          src ∈ (dnode f st' k).fast.lock.candEarlyMsgs := fun hd =>
        (M k).2.2.2.2.2.2.1 (ih.decEarlyRecv k src hd)
      rcases MvaImplWithRBC.step_cases hstep with ⟨-, -, hdl⟩ | ⟨nid, msg, rfl⟩ | ⟨nid, -, rfl⟩
      · rw [hdl] at hd; exact hold hd
      · change (k, (src, dasPayload encodeDecEarly)) ∈ (nid, msg) :: st.delivered at hd
        rcases List.mem_cons.1 hd with he | hd
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
          rw [dnode_doDeliver_das]
          exact (Node.handleMsg_decEarly_rec src _).1
        · exact hold hd
      · exact hold hd
    · have hold : (k, (src, dasPayload encodeCandBallot)) ∈ st.delivered →
          src ∈ (dnode f st' k).fast.lock.candBallotMsgs := fun hd =>
        (M k).2.2.2.2.2.2.2.1 (ih.candBallotRecv k src hd)
      rcases MvaImplWithRBC.step_cases hstep with ⟨-, -, hdl⟩ | ⟨nid, msg, rfl⟩ | ⟨nid, -, rfl⟩
      · rw [hdl] at hd; exact hold hd
      · change (k, (src, dasPayload encodeCandBallot)) ∈ (nid, msg) :: st.delivered at hd
        rcases List.mem_cons.1 hd with he | hd
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
          rw [dnode_doDeliver_das]
          exact Node.handleMsg_candBallot_rec src _
        · exact hold hd
      · exact hold hd
    · have hold : (k, (src, dasPayload encodeCandSelf)) ∈ st.delivered →
          src ∈ (dnode f st' k).fast.lock.candSelfMsgs := fun hd =>
        (M k).2.2.2.2.2.2.2.2 (ih.candSelfRecv k src hd)
      rcases MvaImplWithRBC.step_cases hstep with ⟨-, -, hdl⟩ | ⟨nid, msg, rfl⟩ | ⟨nid, -, rfl⟩
      · rw [hdl] at hd; exact hold hd
      · change (k, (src, dasPayload encodeCandSelf)) ∈ (nid, msg) :: st.delivered at hd
        rcases List.mem_cons.1 hd with he | hd
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
          rw [dnode_doDeliver_das]
          exact Node.handleMsg_candSelf_rec src _
        · exact hold hd
      · exact hold hd
    · have hold : (k, (src, dasPayload (encodeMark m))) ∈ st.delivered →
          ∃ w, (src, w) ∈ (dnode f st' k).fast.lock.markMsgs := fun hd =>
        (ih.markRecv k src m hd).imp fun _ h => (M k).2.2.2.2.1 h
      rcases MvaImplWithRBC.step_cases hstep with ⟨-, -, hdl⟩ | ⟨nid, msg, rfl⟩ | ⟨nid, -, rfl⟩
      · rw [hdl] at hd; exact hold hd
      · change (k, (src, dasPayload (encodeMark m))) ∈ (nid, msg) :: st.delivered at hd
        rcases List.mem_cons.1 hd with he | hd
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
          rw [dnode_doDeliver_das]
          exact (Node.handleMsg_lock_rec src _).2.1 m
        · exact hold hd
      · exact hold hd
    · have hold : (k, (src, dasPayload encodeMarkSelf)) ∈ st.delivered →
          src ∈ (dnode f st' k).fast.lock.markSelfMsgs := fun hd =>
        (M k).2.2.2.2.2.1 (ih.markSelfRecv k src hd)
      rcases MvaImplWithRBC.step_cases hstep with ⟨-, -, hdl⟩ | ⟨nid, msg, rfl⟩ | ⟨nid, -, rfl⟩
      · rw [hdl] at hd; exact hold hd
      · change (k, (src, dasPayload encodeMarkSelf)) ∈ (nid, msg) :: st.delivered at hd
        rcases List.mem_cons.1 hd with he | hd
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
          rw [dnode_doDeliver_das]
          exact (Node.handleMsg_lock_rec src _).2.2.1.1
        · exact hold hd
      · exact hold hd

end ActInv

/-! ### Phases -/

section Target

variable [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee]

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
theorem le_foldr_max {x : ℕ} : ∀ {l : List ℕ} (i : ℕ), x ∈ l → x ≤ l.foldr max i
  | [], _, h => by cases h
  | a :: l, i, h => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (le_foldr_max i h) (le_max_right _ _)

theorem Node.le_targetRound {s : Node} {ρ : ℕ} (h : ρ ∈ s.quorumRounds) : ρ ≤ s.targetRound :=
  le_foldr_max _ h

theorem Node.troMaxRound_le_targetRound (s : Node) : s.troMaxRound ≤ s.targetRound := by
  unfold Node.targetRound
  induction s.quorumRounds with
  | nil => exact le_rfl
  | cons a l ih => exact le_trans ih (le_max_right _ _)

theorem Node.targetRound_congr {a b : Node} (h1 : a.troMaxRound = b.troMaxRound)
    (h2 : a.actMsgs = b.actMsgs) : a.targetRound = b.targetRound := by
  unfold Node.targetRound Node.quorumRounds Node.actSenders
  rw [h1, h2]

theorem Node.mem_quorumRounds [ConsensusNodeAssump] [ConsensusAssump] {s : Node} {ρ : ℕ}
    {wq : List ℕ} (hwq : IsWeakQuorum wq)
    (h : ∀ k ∈ wq, k ∈ participants ∧ (ρ, k) ∈ s.actMsgs) : ρ ∈ s.quorumRounds := by
  obtain ⟨k, hk, -⟩ := weak_quorum_exists_honest hwq
  simp only [Node.quorumRounds, List.mem_filter, List.mem_map, decide_eq_true_eq]
  refine ⟨⟨(ρ, k), (h k hk).2, rfl⟩, is_weak_quorum_superset hwq fun j hj => ?_⟩
  simp only [Node.actSenders, List.mem_filter, decide_eq_true_eq]
  exact h j hj

end Target

section Phases

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusNodeAssump]
  [ConsensusCommittee] [ConsensusAssump] [AsksConfig] [TroConfig] {f : ℕ} [StandardConfig f]
  (RT : TroRefinement (DasRound.impl f)) {m : ℕ → List (Dist (Net f).State)}
  {bigStep smallStep : ℕ}

include RT in
/-- After passing `RoundsGate`, a send of an honest node activates its reliable broadcast rounds. -/
theorem phase_bact (hfair : FairNetworkTrace (Net f) m bigStep smallStep) :
    BoundedEventual m (fun s s' => ∀ R, (∀ n, n ∈ participants → nodeIsByz n = false →
      (dnode f s n).RoundsGate) → (∀ n, n ∈ participants → nodeIsByz n = false →
      R ≤ (dnode f s n).actRound) → ∀ n, n ∈ participants → nodeIsByz n = false →
      ∀ k ∈ participants, ∀ r ≤ R, protoId (rbc1Id k r) ∈ (bn (J := impl f) f s' n).activated ∧
        protoId (rbc2Id k r) ∈ (bn (J := impl f) f s' n).activated) smallStep := by
  refine bounded_eventual_imp hfair.sgt ?_ (eventually_send hfair)
  intro s s' hv _ h R hgate hR n hn1 hn2 k hk r hr
  obtain ⟨t, hst, hts⟩ := h n hn1 hn2
  have hrt : r ≤ (dnode f t n).actRound :=
    le_trans hr (le_trans (hR n hn1 hn2) (dnode_mono RT hv hst n).2.2.2.1)
  obtain ⟨a1, a2⟩ := bnode_doSend_activated f t (dnode_gate_mono RT hv hst (hgate n hn1 hn2)) hrt hk
  have hg := (MvaImplWithRBC.reach_grows hts).1 n
  exact ⟨hg.activated a1, hg.activated a2⟩

include RT in
/-- A round activated by a weak quorum of honest nodes is activated by every honest node. -/
theorem phase_act (hfair : FairNetworkTrace (Net f) m bigStep smallStep) :
    BoundedEventual m (fun s s' => ∀ ρ, (∃ wq, IsWeakQuorum wq ∧ ∀ k ∈ wq, k ∈ participants ∧
      nodeIsByz k = false ∧ ρ ≤ (dnode f s k).actRound) →
      ∀ n, n ∈ participants → nodeIsByz n = false → ρ ≤ (dnode f s' n).actRound)
      (bigStep + smallStep) := by
  refine bounded_eventual_imp hfair.sgt ?_ (round_send hfair)
  intro s s' hv _ hround ρ ⟨wq, hwq, hk⟩ n hn1 hn2
  rcases Nat.eq_zero_or_pos ρ with rfl | hρ
  · exact Nat.zero_le _
  obtain ⟨t, hst, hts, hdel⟩ := hround n hn1 hn2
  have hvt := valid_reach_valid hv hst
  have hai := actInv_of_valid RT hv
  have hait := actInv_of_valid RT hvt
  have hq : ρ ∈ (dnode f t n).quorumRounds := Node.mem_quorumRounds hwq fun k hk' => by
    obtain ⟨hk1, hk2, hk3⟩ := hk k hk'
    exact ⟨hk1, hait.recv n k ρ (hdel _ (hai.sent k hk2 ρ hρ hk3) hk1 hk2)⟩
  have hsc := sameCore_sendMid f n t
  have htgt : ρ ≤ (sendMid f n t).targetRound := by
    rw [← Node.targetRound_congr hsc.troMaxRound hsc.actMsgs]
    exact Node.le_targetRound hq
  have hvs := MvaImplWithRbcIcg.valid_doSend (J := (impl f).troX f) hvt hn1 hn2
  refine le_trans ?_ (dnode_mono RT hvs hts n).2.2.2.1
  rw [dnode_doSend_actRound]
  exact le_trans htgt (Node.activate_actRound _).2

include RT in
/-- After passing `RoundsGate`, a send of an honest node activates its TRO rounds. -/
theorem phase_tact (hfair : FairNetworkTrace (Net f) m bigStep smallStep) (r : ℕ) :
    BoundedEventual m (fun s s' => (∀ n, n ∈ participants → nodeIsByz n = false →
      (dnode f s n).RoundsGate) → (∀ n, n ∈ participants → nodeIsByz n = false →
      r ≤ (dnode f s n).actRound) → TAct (J := impl f) f r s') smallStep := by
  refine bounded_eventual_imp hfair.sgt ?_ (eventually_send hfair)
  intro s s' hv _ h hgate hR n hn1 hn2
  obtain ⟨t, hst, hts⟩ := h n hn1 hn2
  have hvt := valid_reach_valid hv hst
  have hrt : r ≤ (dnode f t n).actRound :=
    le_trans (hR n hn1 hn2) (dnode_mono RT hv hst n).2.2.2.1
  have hvs := MvaImplWithRbcIcg.valid_doSend (J := (impl f).troX f) hvt hn1 hn2
  exact (reach_tgrows f RT hvs hts n r).2 (tro_doSend f t (dnode_gate_mono RT hv hst (hgate n hn1 hn2)) hrt).1

include RT in
/-- RBC2 totality: the RBC2 outputs of honest nodes in the activated rounds reach every honest
node. -/
theorem phase_views (hfair : FairNetworkTrace (Net f) m bigStep smallStep)
    (hsim : Always m (MvaImplWithRBC.SimOK (J :=
        ((impl f).troX f).withIcg IndexCoverGather.impl))) :
    BoundedEventual m (fun s s' => ∀ R, (∀ n, n ∈ participants → nodeIsByz n = false →
      (dnode f s n).RoundsGate) → (∀ n, n ∈ participants → nodeIsByz n = false →
      R ≤ (dnode f s n).actRound) → ∀ h n, h ∈ participants → nodeIsByz h = false →
      n ∈ participants → nodeIsByz n = false → ∀ r ≤ R,
        Node.ViewIncl r (dnode f s h) (dnode f s' n)) (smallStep + 3 * (bigStep + smallStep)) := by
  refine bounded_eventual_bounded_eventual hfair.sgt ?_ (phase_bact RT hfair)
    (MvaImplWithRBC.bracha_liveness hfair hsim)
  intro s s1 s2 hv hr1 hr2 hA hB R hgate hR h n hh1 hh2 hn1 hn2 r hr k x hx
  have hv1 := valid_reach_valid hv hr1
  have hv2 := valid_reach_valid hv1 hr2
  have hx1 := (dnode_mono RT hv hr1 h).2.1 r k x hx
  have hk := (rbc_out_part RT hv1).2 (by rw [hx1]; simp)
  have ho := rbc2_out RT hv1 hh2 (by rw [hx1]; simp)
  have hout := hB _ (fun n' hn1' hn2' => (hA R hgate hR n' hn1' hn2' k hk r hr).2)
    (.inr ⟨h, hh2, ho⟩) n hn1 hn2
  have hx2 := (dnode_mono RT hv1 hr2 h).2.1 r k x hx1
  exact rbc2_transfer RT hv2 hn2 hx2 hout

include RT in
/-- Decision transfer: after RBC2 totality and a local step, the decisions of honest nodes in the
activated rounds follow the earlier decisions of every honest node. -/
theorem phase_follows (hfair : FairNetworkTrace (Net f) m bigStep smallStep)
    (hsim : Always m (MvaImplWithRBC.SimOK (J :=
        ((impl f).troX f).withIcg IndexCoverGather.impl))) :
    BoundedEventual m (fun s s' => ∀ R, (∀ n, n ∈ participants → nodeIsByz n = false →
      (dnode f s n).RoundsGate) → (∀ n, n ∈ participants → nodeIsByz n = false →
      R ≤ (dnode f s n).actRound) → ∀ h n, h ∈ participants → nodeIsByz h = false →
      n ∈ participants → nodeIsByz n = false → ∀ r ≤ R,
        Node.Follows ((dnode f s h).decision r) ((dnode f s' n).decision r))
      (smallStep + 3 * (bigStep + smallStep) + smallStep) := by
  refine bounded_eventual_bounded_eventual hfair.sgt ?_ (phase_views RT hfair hsim)
    (eventually_localStep hfair)
  intro s s1 s2 hv hr1 hr2 hA hB R hgate hR h n hh1 hh2 hn1 hn2 r hr
  obtain ⟨t, e, he, hst, hts⟩ := hB n hn1 hn2
  have hv1 := valid_reach_valid hv hr1
  have hvt := valid_reach_valid hv1 hst
  have hRt : R ≤ (dnode f t n).actRound :=
    le_trans (hR n hn1 hn2) (dnode_mono RT hv (hr1.trans hst) n).2.2.2.1
  have hincl : ∀ r' ≤ R, Node.ViewIncl r' (dnode f s h) (dnode f t n) := fun r' hr' =>
    (hA R hgate hR h n hh1 hh2 hn1 hn2 r' hr').trans ((dnode_mono RT hv1 hst n).2.1 r')
  have htr := Node.decision_transfer f (dnode_ok RT hv h) hRt hincl r hr
  have hl := dnode_doLocalStep f he
  have hvl := MvaImplWithRbcIcg.valid_doLocalStep (J := (impl f).troX f) hvt hn1 hn2 he
  refine dnode_follows_mono RT hvl hts n r ?_
  have : (dnode f ((Net f).doLocalStep n e.1 t) n).decision r =
      (dnode f t n).decideAll.decision r := by
    simp only [Node.decision, hl.1]
  rw [this]
  exact htr

end Phases

/-! ### TRO votes and proposals of Das -/

section TroFactsDas

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusNodeAssump]
  [ConsensusCommittee] [ConsensusAssump] [AsksConfig] [TroConfig] {f : ℕ} [StandardConfig f]
  (RT : TroRefinement (DasRound.impl f))
  (hRT : ∀ st stTro, RT.refine st stTro → DasRound.DasRoundRefineTro f st stTro)
  {st : (Net f).State} (hv : (Net f).sem.ValidState st)
include RT hRT hv

/-- An honest TRO vote: validated, backed by an RBC1 output, and compatible with the decision of
the previous round. -/
theorem tro_vote_facts {h r : ℕ} {v : ConsensusVal} (hh : nodeIsByz h = false)
    (hvt : v ∈ (tnode (J := impl f) f st h r).validVotes) :
    v ∈ (dnode f st h).validVotes ∧
      (∃ k ∈ participants, (dnode f st h).rbc1Outputs.lookup (r, k) = some v) ∧
      ∀ ρ, r = ρ + 1 → Node.Compat ((dnode f st h).decision ρ) v := by
  obtain ⟨sX, sJ, σ, hc⟩ := exists_chain f RT hv
  have hvJ := hc.2.2.1
  have D := hRT _ _ (hc.2.2.2.refine r)
  rw [hc.tnode_eq] at hvt
  have hJ := (D.valid_vote h v).1 hvt
  have hh' := (node_is_byz_false h).1 hh
  rw [chain_dnode hc]
  refine ⟨das_tro_vote_inv hvJ r h v hh' hJ, das_tro_vote_rbc1 hvJ hJ, fun ρ hρ => ?_⟩
  subst hρ
  cases hd : ((impl f).node sJ h).decision ρ with
  | undecided =>
    exact absurd (List.mem_map.2 ⟨(h, v), hJ, rfl⟩) (das_tro_vote_undecided hvJ ρ h hh' hd)
  | uncommitted => exact .inr (.inr rfl)
  | committed w =>
    rw [das_tro_vote_inv_commit hvJ ρ h w v hh' (.inl hd) hJ]
    exact .inl rfl
  | maybeCommitted w =>
    rw [das_tro_vote_inv_commit hvJ ρ h w v hh' (.inr hd) hJ]
    exact .inr (.inl rfl)

/-- An honest TRO proposal: compatible with the decision of the previous round, validated or
proposed by an honest node, and broadcast in RBC1. -/
theorem tro_prop_facts {h r : ℕ} {v : ConsensusVal} (hh : nodeIsByz h = false)
    (hp : (tnode (J := impl f) f st h r).proposal = some v) :
    (∀ ρ, r = ρ + 1 → Node.Compat ((dnode f st h).decision ρ) v) ∧
      (∃ h', h' ∈ participants ∧ nodeIsByz h' = false ∧
        (v ∈ (dnode f st h').validVotes ∨ (dnode f st h').proposal = some v)) ∧
      ∃ w, BrachaMsg.init (protoId (rbc1Id h r)) w ∈ (bn (J := impl f) f st h).sentMsgs := by
  obtain ⟨sX, sJ, σ, hc⟩ := exists_chain f RT hv
  have hvJ := hc.2.2.1
  have D := hRT _ _ (hc.2.2.2.refine r)
  have hh' := (node_is_byz_false h).1 hh
  rw [hc.tnode_eq] at hp
  have hJ := (D.proposal_honest h v hh').1 hp
  have hrv := das_tro_propose_inv hvJ r h v hh' hJ
  have hhp : h ∈ participants := tro_propose_valid
    (tro_state_valid_inst ((impl f).tro_valid_of_valid hvJ) r) h v hJ
  simp only [chain_dnode hc]
  refine ⟨fun ρ hρ => ?_, ?_, ?_⟩
  · subst hρ
    have hdec := das_rbc1_input_undecided' hvJ ρ h hh' (by rw [hrv]; simp)
    cases hd : ((impl f).node sJ h).decision ρ with
    | undecided => exact absurd hd hdec
    | uncommitted => exact .inr (.inr rfl)
    | committed w =>
      rcases das_rbc1_input_inv_commit hvJ ρ h w hh' (.inl hd) with e | e <;> rw [hrv] at e
      · cases e
      · cases e
        exact .inl rfl
    | maybeCommitted w =>
      rcases das_rbc1_input_inv_commit hvJ ρ h w hh' (.inr hd) with e | e <;> rw [hrv] at e
      · cases e
      · cases e
        exact .inr (.inl rfl)
  · cases r with
    | zero => exact ⟨h, hhp, hh, .inr (das_rbc1_input_inv_0 hvJ h v hh' hrv)⟩
    | succ ρ =>
      rcases das_rbc1_input_inv hvJ ρ h v hh' hrv with e | ⟨nid', hn', hn'v⟩
      · exact ⟨h, hhp, hh, .inr e⟩
      · obtain ⟨j, hj, -, ho | ⟨hjp, hjx, -⟩⟩ := das_rbc2_origin hvJ ρ nid' v hn' hn'v
        · obtain ⟨out, hout, e, he, hev, -⟩ := ho
          rw [das_node_tro_outputs_correct hvJ] at hout
          have hvi := tro_state_valid_inst ((impl f).tro_valid_of_valid hvJ) ρ
          have hvote := tro_output_voted hvi j out hout e he
          rw [hev] at hvote
          exact ⟨j, tro_vote_valid hvi j v hvote, (node_is_byz_false j).2 hj,
            .inl (das_tro_vote_inv hvJ ρ j v hj hvote)⟩
        · exact ⟨j, hjp, (node_is_byz_false j).2 hj, .inl hjx⟩
  · obtain ⟨w, hw⟩ : ∃ w, sJ.1.2.valueOf (rbc1Id h r) = some w := by
      unfold rbcValue at hrv
      cases e : sJ.1.2.valueOf (rbc1Id h r) with
      | none => rw [e] at hrv; cases hrv
      | some w => exact ⟨w, rfl⟩
    rw [hc.2.2.2.rbcJ.value, (tf_rbc f RT hc).2 _ hh] at hw
    exact ⟨w, ((MvaImplWithRBC.wInv_of_valid hv).node h).init _ w hw⟩

/-- The RBC1 output of an honest proposer is its TRO proposal. -/
theorem tro_prop_rbc1 {h r : ℕ} {v : ConsensusVal} (hh : nodeIsByz h = false)
    (hp : (tnode (J := impl f) f st h r).proposal = some v) {n : ℕ}
    (hl : (dnode f st n).rbc1Outputs.lookup (r, h) ≠ none) :
    (dnode f st n).rbc1Outputs.lookup (r, h) = some v := by
  obtain ⟨sX, sJ, σ, hc⟩ := exists_chain f RT hv
  have hvJ := hc.2.2.1
  have D := hRT _ _ (hc.2.2.2.refine r)
  have hh' := (node_is_byz_false h).1 hh
  rw [hc.tnode_eq] at hp
  have hrv := das_tro_propose_inv hvJ r h v hh' ((D.proposal_honest h v hh').1 hp)
  rw [chain_dnode hc] at hl ⊢
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hl
  rw [hy, ← hrv, das_node_rbc1_outputs_correct hvJ r n h y hy]

/-- An honest node that has returned in round `r` of TRO has received its output. -/
theorem tro_out_of_returned {n r : ℕ} (h : (tnode (J := impl f) f st n r).returned = true) :
    (dnode f st n).troOutputs.lookup r ≠ none := by
  obtain ⟨sX, sJ, σ, hc⟩ := exists_chain f RT hv
  have D := hRT _ _ (hc.2.2.2.refine r)
  rw [hc.tnode_eq] at h
  rw [chain_dnode hc, das_node_tro_outputs_correct hc.2.2.1]
  exact (D.returned n).1 h

end TroFactsDas

/-! ### Spreading of the TRO votes of Das -/

section Bootstrap

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusNodeAssump]
  [ConsensusCommittee] [ConsensusAssump] [AsksConfig] [TroConfig] {f : ℕ} [StandardConfig f]
  (RT : TroRefinement (DasRound.impl f)) {m : ℕ → List (Dist (Net f).State)}
  {bigStep smallStep : ℕ}

variable (f) in
/-- The propagation of the valid votes and proposals of MVA: a value validated or proposed by an
honest node is validated by every honest node. -/
def MvaSpread (s s' : (Net f).State) : Prop :=
  ∀ h n v, h ∈ participants → nodeIsByz h = false → n ∈ participants → nodeIsByz n = false →
    (v ∈ (dnode f s h).validVotes ∨ (dnode f s h).proposal = some v) →
    v ∈ (dnode f s' n).validVotes


variable (f) in
/-- Every honest node has proposed. -/
def AllProp (s : (Net f).State) : Prop :=
  ∀ n, n ∈ participants → nodeIsByz n = false → (dnode f s n).proposal ≠ none

include RT in
theorem AllProp.reach {s s' : (Net f).State} (hv : (Net f).sem.ValidState s)
    (hr : (Net f).sem.Reachable s s') (h : AllProp f s) : AllProp f s' := fun n h1 h2 => by
  obtain ⟨v, hv'⟩ := Option.ne_none_iff_exists'.1 (h n h1 h2)
  rw [(dnode_mono RT hv hr n).2.2.2.2.2.2.2 v hv']
  simp

variable (f) in
/-- Every honest node has passed `RoundsGate`. -/
def AllVoted (s : (Net f).State) : Prop :=
  ∀ n, n ∈ participants → nodeIsByz n = false → (dnode f s n).RoundsGate

include RT in
/-- Once every honest node has passed `RoundsGate`, their round-service gates remain open. -/
theorem AllVoted.reach {s s' : (Net f).State} (hv : (Net f).sem.ValidState s)
    (hr : (Net f).sem.Reachable s s') (h : AllVoted f s) : AllVoted f s' :=
  fun n hn1 hn2 => dnode_gate_mono RT hv hr (h n hn1 hn2)

omit [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig] [TroConfig] [StandardConfig f] in
theorem Node.fastSend_wait_step (nid : ℕ) (s : Node)
    (hv : s.fast.vote ≠ none) (hq : IsQuorum (s.fast.voters fun _ => true)) :
    min (s.fast.wait + 1) fallbackTicks ≤ (s.fastSend nid).1.fast.wait := by
  have hfix : { s.fast with
      grp := (s.fast.grp.fix s.fast.pick.isNone (s.troOutputs.lookup 0).isSome).1 } = s.fixed := rfl
  have hpre : (((s.fixed.choose nid s.validVotes).sendInput s.proposal).1.sendEarly nid s.proposal s.validVotes).1 =
      s.preCast nid := rfl
  have hp3_wait : (((s.preCast nid).castVote nid s.validVotes
      (s.troOutputs.lookup 0).isSome).1.sendFlush s.validVotes).1.wait = s.fast.wait :=
    Node.fastSend_preWait nid s
  have hp3_vote : (((s.preCast nid).castVote nid s.validVotes
      (s.troOutputs.lookup 0).isSome).1.sendFlush s.validVotes).1.vote.isSome = true := by
    rw [Fast.sendFlush_fields]
    obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 hv
    have hpreV : (s.preCast nid).vote = some o := (Node.sendInput_choose_vote nid s).1.trans ho
    simp [Fast.castVote, hpreV]
  have hp3_vm : (((s.preCast nid).castVote nid s.validVotes
      (s.troOutputs.lookup 0).isSome).1.sendFlush s.validVotes).1.voteMsgs = s.fast.voteMsgs := by
    rw [Fast.sendFlush_fields, Fast.castVote_fields]
    dsimp only
    unfold Node.preCast
    rw [Fast.sendEarly_fields]
    dsimp only
    rw [Fast.sendInput_fields]
    dsimp only
    rw [Fast.choose_fields]
    rfl
  have hqb : isQuorumB (s.fast.voters fun _ => true) = true := by
    simpa only [isQuorumB_eq, decide_eq_true_eq] using hq
  unfold Node.fastSend
  dsimp only
  rw [hfix, hpre]
  change min (s.fast.wait + 1) fallbackTicks ≤
    if (((s.preCast nid).castVote nid s.validVotes
        (s.troOutputs.lookup 0).isSome).1.sendFlush s.validVotes).1.vote.isSome &&
      isQuorumB ((((s.preCast nid).castVote nid s.validVotes
        (s.troOutputs.lookup 0).isSome).1.sendFlush s.validVotes).1.voters fun _ => true) &&
      (((s.preCast nid).castVote nid s.validVotes
        (s.troOutputs.lookup 0).isSome).1.sendFlush s.validVotes).1.wait < fallbackTicks
    then (((s.preCast nid).castVote nid s.validVotes
        (s.troOutputs.lookup 0).isSome).1.sendFlush s.validVotes).1.wait + 1
    else (((s.preCast nid).castVote nid s.validVotes
        (s.troOutputs.lookup 0).isSome).1.sendFlush s.validVotes).1.wait
  have hqv : isQuorumB ((((s.preCast nid).castVote nid s.validVotes
      (s.troOutputs.lookup 0).isSome).1.sendFlush s.validVotes).1.voters fun _ => true) = true := by
    unfold Fast.voters
    rw [hp3_vm]
    exact hqb
  rw [hp3_vote, hqv, hp3_wait]
  simp only [Bool.true_and, decide_eq_true_eq]
  split_ifs <;> omega

include RT in
theorem dnode_wait_mono {st st' : (Net f).State} (hv : (Net f).sem.ValidState st)
    (hr : (Net f).sem.Reachable st st') (n : ℕ) :
    (dnode f st n).fast.wait ≤ (dnode f st' n).fast.wait := by
  obtain ⟨sJ, sJ', -, hrJ, e, e'⟩ := dnode_reach RT hv hr
  rw [e, e']
  clear e e'
  induction hrJ with
  | refl => exact le_rfl
  | tail _ hs ih => exact le_trans ih (step_wait_mono hs n)

include RT in
theorem phase_wait (hfair : FairNetworkTrace (Net f) m bigStep smallStep) :
    ∀ k : ℕ, BoundedEventual m (fun s s' =>
      (∀ n, n ∈ participants → nodeIsByz n = false →
        (dnode f s n).fast.vote ≠ none ∧ IsQuorum ((dnode f s n).fast.voters fun _ => true)) →
      ∀ n, n ∈ participants → nodeIsByz n = false →
        (dnode f s' n).fast.vote ≠ none ∧ IsQuorum ((dnode f s' n).fast.voters fun _ => true) ∧
        min (k + 1) fallbackTicks ≤ (dnode f s' n).fast.wait) ((k + 1) * smallStep)
  | 0 => by
    have h1 := bounded_eventual_imp hfair.sgt
      (B := fun s s' =>
        (∀ n, n ∈ participants → nodeIsByz n = false →
          (dnode f s n).fast.vote ≠ none ∧ IsQuorum ((dnode f s n).fast.voters fun _ => true)) →
        ∀ n, n ∈ participants → nodeIsByz n = false →
          (dnode f s' n).fast.vote ≠ none ∧ IsQuorum ((dnode f s' n).fast.voters fun _ => true) ∧
          min 1 fallbackTicks ≤ (dnode f s' n).fast.wait)
      (fun s s' hv hr hB hpre n hn1 hn2 => by
        obtain ⟨t, hst, hts⟩ := hB n hn1 hn2
        have hvt := valid_reach_valid hv hst
        have hvs := MvaImplWithRbcIcg.valid_doSend (J := (impl f).troX f) hvt hn1 hn2
        have h1 := hpre n hn1 hn2
        have hvt_v : (dnode f t n).fast.vote ≠ none := dnode_vote_mono RT hv hst h1.1
        have hvt_q : IsQuorum ((dnode f t n).fast.voters fun _ => true) :=
          is_quorum_superset h1.2 fun j hj => by
            obtain ⟨hj1, o, ho, -⟩ := Fast.mem_voters.1 hj
            exact Fast.mem_voters.2 ⟨hj1, o, dnode_voteMsgs_mono RT hv hst n ho, rfl⟩
        have hstep_w : min ((dnode f t n).fast.wait + 1) fallbackTicks ≤
            (dnode f ((Net f).doSend n t) n).fast.wait := by
          rw [dnode_doSend]
          have hB' := sendMid_bootstrap n t
          have hst' := Node.fastSend_wait_step n (sendMid f n t).activate.1
            (by rw [hB'.1]; exact hvt_v) (by rw [hB'.1]; exact hvt_q)
          simpa only [hB'.1] using hst'
        refine ⟨dnode_vote_mono RT hv hr h1.1,
          is_quorum_superset h1.2 fun j hj => ?_,
          le_trans (by omega) (le_trans hstep_w (dnode_wait_mono RT hvs hts n))⟩
        obtain ⟨hj1, o, ho, -⟩ := Fast.mem_voters.1 hj
        exact Fast.mem_voters.2 ⟨hj1, o, dnode_voteMsgs_mono RT hv hr n ho, rfl⟩)
      (eventually_send hfair)
    simpa only [Nat.zero_add, Nat.one_mul] using h1
  | k + 1 => by
    have hstep := bounded_eventual_bounded_eventual hfair.sgt
      (C := fun s s' =>
        (∀ n, n ∈ participants → nodeIsByz n = false →
          (dnode f s n).fast.vote ≠ none ∧ IsQuorum ((dnode f s n).fast.voters fun _ => true)) →
        ∀ n, n ∈ participants → nodeIsByz n = false →
          (dnode f s' n).fast.vote ≠ none ∧ IsQuorum ((dnode f s' n).fast.voters fun _ => true) ∧
          min (k + 2) fallbackTicks ≤ (dnode f s' n).fast.wait)
      (fun s s1 s2 hv hr1 hr2 hA hB hpre n hn1 hn2 => by
        have hv1 := valid_reach_valid hv hr1
        obtain ⟨t, hst, hts⟩ := hB n hn1 hn2
        have hvt := valid_reach_valid hv1 hst
        have hvs := MvaImplWithRbcIcg.valid_doSend (J := (impl f).troX f) hvt hn1 hn2
        have h1 := hA hpre n hn1 hn2
        have hvt_v : (dnode f t n).fast.vote ≠ none := dnode_vote_mono RT hv1 hst h1.1
        have hvt_q : IsQuorum ((dnode f t n).fast.voters fun _ => true) :=
          is_quorum_superset h1.2.1 fun j hj => by
            obtain ⟨hj1, o, ho, -⟩ := Fast.mem_voters.1 hj
            exact Fast.mem_voters.2 ⟨hj1, o, dnode_voteMsgs_mono RT hv1 hst n ho, rfl⟩
        have hvt_w : min (k + 1) fallbackTicks ≤ (dnode f t n).fast.wait :=
          le_trans h1.2.2 (dnode_wait_mono RT hv1 hst n)
        have hstep_w : min ((dnode f t n).fast.wait + 1) fallbackTicks ≤
            (dnode f ((Net f).doSend n t) n).fast.wait := by
          rw [dnode_doSend]
          have hB' := sendMid_bootstrap n t
          have hst' := Node.fastSend_wait_step n (sendMid f n t).activate.1
            (by rw [hB'.1]; exact hvt_v) (by rw [hB'.1]; exact hvt_q)
          simpa only [hB'.1] using hst'
        refine ⟨dnode_vote_mono RT hv1 hr2 h1.1,
          is_quorum_superset h1.2.1 fun j hj => ?_,
          le_trans (by omega) (le_trans hstep_w (dnode_wait_mono RT hvs hts n))⟩
        obtain ⟨hj1, o, ho, -⟩ := Fast.mem_voters.1 hj
        exact Fast.mem_voters.2 ⟨hj1, o, dnode_voteMsgs_mono RT hv1 hr2 n ho, rfl⟩)
      (phase_wait hfair k) (eventually_send hfair)
    have heq : (k + 1) * smallStep + smallStep = (k + 1 + 1) * smallStep := by ring
    rwa [heq] at hstep

/-- A validation period, an input send, three delivery/send periods, and the optimistic fast-path
window suffice to pass `RoundsGate`. -/
def bootstrapDelay (bigStep smallStep voteDelay : ℕ) : ℕ :=
  voteDelay + smallStep + (bigStep + smallStep) + smallStep + (bigStep + smallStep) +
    (bigStep + smallStep) + fallbackTicks * smallStep

include RT in
/-- Honest proposals and their validation bootstrap all local votes, a quorum of received votes,
and the optimistic fast-path window without RBC or TRO. -/
theorem phase_bootstrap (hfair : FairNetworkTrace (Net f) m bigStep smallStep)
    {voteDelay : ℕ} (hmva : BoundedEventual m (MvaSpread f) voteDelay) :
    BoundedEventual m (fun s s' => AllProp f s → AllVoted f s')
      (bootstrapDelay bigStep smallStep voteDelay) := by
  have cI := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s2 => AllProp f s → ∀ n, n ∈ participants → nodeIsByz n = false →
      (dnode f s2 n).fast.inSent = true ∧
      ∀ k v, k ∈ participants → nodeIsByz k = false → (dnode f s k).proposal = some v →
        v ∈ (dnode f s2 n).validVotes)
    (fun s s1 s2 hv hr1 hr2 hA hB hp n hn1 hn2 => by
      have hv1 := valid_reach_valid hv hr1
      obtain ⟨t, hst, hts⟩ := hB n hn1 hn2
      have hvt := valid_reach_valid hv1 hst
      have hvs := MvaImplWithRbcIcg.valid_doSend (J := (impl f).troX f) hvt hn1 hn2
      constructor
      · have hp' := (hp.reach RT hv (hr1.trans hst)) n hn1 hn2
        have hs : (dnode f ((Net f).doSend n t) n).fast.inSent = true := by
          rw [dnode_doSend]
          apply Node.fastSend_inSent
          simpa only [(sendMid_bootstrap n t).2.1] using hp'
        exact (dnode_bootstrap_mono RT hvs hts n).1 hs
      · intro k v hk1 hk2 hpv
        exact (dnode_mono RT hv1 hr2 n).1 (hA k n v hk1 hk2 hn1 hn2 (.inr hpv)))
    hmva (eventually_send hfair)
  have cQ := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s3 => AllProp f s → ∀ n, n ∈ participants → nodeIsByz n = false →
      (dnode f s3 n).fast.ready (dnode f s3 n).validVotes = true ∧
      ((dnode f s3 n).fast.vote ≠ none ∨ (dnode f s3 n).fast.flushSent = true))
    (fun s s2 s3 hv hr1 hr2 hA hB hp n hn1 hn2 => by
      have hv2 := valid_reach_valid hv hr1
      obtain ⟨t, hst, hts, hdel⟩ := hB n hn1 hn2
      have hvt := valid_reach_valid hv2 hst
      have hvs := MvaImplWithRbcIcg.valid_doSend (J := (impl f).troX f) hvt hn1 hn2
      have hin : IsQuorum (((dnode f t n).fast.inMsgs.filter fun e =>
          isValid (dnode f t n).validVotes e.2).map Prod.fst) := by
        apply is_quorum_superset honest_set_quorum
        intro k hk
        obtain ⟨hk1, hk2⟩ := MvaImplWithRbcIcg.mem_honestSet hk
        obtain ⟨v, hpv⟩ := Option.ne_none_iff_exists'.1 (hp k hk1 hk2)
        obtain ⟨w, hw, hsent⟩ := (bootstrapNet_of_valid RT hv2).inputSent k (hA hp k hk1 hk2).1
        obtain ⟨u, hu⟩ := (bootstrapNet_of_valid RT hvt).inputRecv n k w
          (hdel _ hsent hk1 hk2)
        have hpu : (dnode f t k).proposal = some u := by
          obtain ⟨sX, sJ, σ, hc⟩ := exists_chain f RT hvt
          rw [chain_dnode hc] at hu ⊢
          exact (das_fastInv hc.2.2.1).recv n _ hu hk2
        have hpv' := (dnode_mono RT hv (hr1.trans hst) k).2.2.2.2.2.2.2 v hpv
        have huv : u = v := Option.some.inj (hpu.symm.trans hpv')
        subst u
        have hvv := (dnode_mono RT hv2 hst n).1 ((hA hp n hn1 hn2).2 k v hk1 hk2 hpv)
        exact List.mem_map.2 ⟨(k, v), List.mem_filter.2 ⟨hu, by
          simp only [isValid, List.any_eq_true]
          exact ⟨v, hvv, by simp [bytesEqual_eq]⟩⟩, rfl⟩
      have hm := sendMid_bootstrap n t
      have hrt : (dnode f t n).fast.ready (dnode f t n).validVotes = true := by
        simpa only [Fast.ready, isQuorumB_eq, decide_eq_true_eq] using hin
      have hq := Node.fastSend_flush_ready n (sendMid f n t).activate.1
        (fun h => by obtain ⟨k, hk, -⟩ := quorum_exists_honest h; cases hk)
        (by simpa only [hm.1, hm.2.2] using hrt)
      rw [← dnode_doSend] at hq
      refine ⟨dnode_ready_mono RT hvt (hts.head
        (.ofLocal (MvaImpl.LocalProbStep.send hn1 hn2) List.mem_cons_self)) n hrt,
        hq.imp (dnode_vote_mono RT hvs hts) (dnode_bootstrap_mono RT hvs hts n).2.2.2⟩)
    cI (round_send hfair)
  have cV := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s4 => AllProp f s → ∀ n, n ∈ participants → nodeIsByz n = false →
      (dnode f s4 n).fast.vote ≠ none)
    (fun s s3 s4 hv hr1 hr2 hA hB hp n hn1 hn2 => by
      have hv3 := valid_reach_valid hv hr1
      obtain ⟨t, hst, hts, hdel⟩ := hB n hn1 hn2
      have hvt := valid_reach_valid hv3 hst
      have hvs := MvaImplWithRbcIcg.valid_doSend (J := (impl f).troX f) hvt hn1 hn2
      obtain ⟨hrd, hnv | hfs⟩ := hA hp n hn1 hn2
      · exact dnode_vote_mono RT hv3 hr2 hnv
      have hf : (dnode f t n).fast.flushed n = true := by
        rcases (bootstrapNet_of_valid RT hv3).flushSent n hfs with hsent | ⟨v, hsent⟩ | ⟨-, hsent⟩
        · have hrec := (bootstrapNet_of_valid RT hvt).flushRecv n n (hdel _ hsent hn1 hn2)
          exact (inNats_iff _ _).2 hrec
        · have hrec := ((bootstrapNet_of_valid RT hvt).earlyRecv n n v (hdel _ hsent hn1 hn2)).1
          exact (inNats_iff _ _).2 hrec
        · have hrec := ((bootstrapNet_of_valid RT hvt).earlySelfRecv n n (hdel _ hsent hn1 hn2)).1
          exact (inNats_iff _ _).2 hrec
      have hfst : (dnode f t n).fast.flushSent = true :=
        (dnode_bootstrap_mono RT hv3 hst n).2.2.2 hfs
      have hs : (dnode f ((Net f).doSend n t) n).fast.vote ≠ none := by
        rw [dnode_doSend]
        apply Node.fastSend_vote_ready
        · simpa only [(sendMid_bootstrap n t).1, (sendMid_bootstrap n t).2.2] using
            dnode_ready_mono RT hv3 hst n hrd
        · simpa only [(sendMid_bootstrap n t).1] using hfst
        · simpa only [Fast.flushed, (sendMid_bootstrap n t).1] using hf
      exact dnode_vote_mono RT hvs hts hs)
    cQ (round_send hfair)
  have cG := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s5 => AllProp f s → ∀ n, n ∈ participants → nodeIsByz n = false →
      (dnode f s5 n).fast.vote ≠ none ∧ IsQuorum ((dnode f s5 n).fast.voters fun _ => true))
    (fun s s4 s5 hv hr1 hr2 hA hB hp n hn1 hn2 => by
      have hv4 := valid_reach_valid hv hr1
      obtain ⟨t, hst, hts, hdel⟩ := hB n hn1 hn2
      have hvt := valid_reach_valid hv4 hst
      have hq_t : IsQuorum ((dnode f t n).fast.voters fun _ => true) := by
        refine is_quorum_superset honest_set_quorum fun k hk => ?_
        obtain ⟨hk1, hk2⟩ := MvaImplWithRbcIcg.mem_honestSet hk
        have hbn4 := bootstrapNet_of_valid RT hv4
        have hbnt := bootstrapNet_of_valid RT hvt
        rcases hbn4.voteSent k (hA hp k hk1 hk2) with
            ⟨o, hs⟩ | ⟨b, hb, hs⟩ | ⟨m, h1, h2, hs⟩ | ⟨m, h1, h2, hs⟩ | ⟨hsE, hsVE⟩
        · obtain ⟨w, hw⟩ := hbnt.voteRecv n k (encodeVote o) (.inl ⟨o, rfl⟩) (hdel _ hs hk1 hk2)
          exact Fast.mem_voters.2 ⟨hk1, w, hw, rfl⟩
        · obtain ⟨w, hw⟩ := hbnt.voteRecv n k (encodeCast b) (.inr (.inl ⟨b, hb, rfl⟩)) (hdel _ hs hk1 hk2)
          exact Fast.mem_voters.2 ⟨hk1, w, hw, rfl⟩
        · obtain ⟨w, hw⟩ := hbnt.voteRecv n k (encodeCastEarly m) (.inr (.inr (.inl ⟨m, h1, h2, rfl⟩))) (hdel _ hs hk1 hk2)
          exact Fast.mem_voters.2 ⟨hk1, w, hw, rfl⟩
        · obtain ⟨w, hw⟩ := hbnt.voteRecv n k (encodeCastSelf m) (.inr (.inr (.inr ⟨m, h1, h2, rfl⟩))) (hdel _ hs hk1 hk2)
          exact Fast.mem_voters.2 ⟨hk1, w, hw, rfl⟩
        · have he : ∃ w, (k, w) ∈ (dnode f t n).fast.earlyMsgs := by
            rcases hsE with ⟨v, hsE⟩ | ⟨⟨w, hw⟩, hes⟩
            · exact (hbnt.earlyRecv n k v (hdel _ hsE hk1 hk2)).2
            · exact dnode_earlySelfResolved RT hvt n k
                (hbnt.earlySelfRecv n k (hdel _ hes hk1 hk2)).2
                (hbnt.inputRecv n k w (hdel _ hw hk1 hk2))
          have hve := hbnt.voteEarlyRecv n k (hdel _ hsVE hk1 hk2)
          obtain ⟨w, hw⟩ := dnode_voteEarlyResolved RT hvt n k hve he
          exact Fast.mem_voters.2 ⟨hk1, w, hw, rfl⟩
      have hrs : (Net f).sem.Reachable t s5 :=
        hts.head (.ofLocal (MvaImpl.LocalProbStep.send hn1 hn2) List.mem_cons_self)
      refine ⟨dnode_vote_mono RT hv4 hr2 (hA hp n hn1 hn2),
        is_quorum_superset hq_t fun j hj => ?_⟩
      obtain ⟨hj1, o, ho, -⟩ := Fast.mem_voters.1 hj
      exact Fast.mem_voters.2 ⟨hj1, o, dnode_voteMsgs_mono RT hvt hrs n ho, rfl⟩)
    cV (round_send hfair)
  have cW := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s6 => AllProp f s → AllVoted f s6)
    (fun s s5 s6 _ _ _ hA hB hp n hn1 hn2 => by
      have h := hB (hA hp) n hn1 hn2
      exact ⟨h.1, h.2.1, by simpa [fallbackTicks] using h.2.2⟩)
    cG (phase_wait RT hfair (fallbackTicks - 1))
  refine bounded_eventual_extension hfair.sgt
    (fun s s' s'' hv hr1 hr2 h hp => (h hp).reach RT (valid_reach_valid hv hr1) hr2) cW ?_
  unfold bootstrapDelay fallbackTicks
  omega


end Bootstrap

section TVoteDas

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusNodeAssump]
  [ConsensusCommittee] [ConsensusAssump] [AsksConfig] [TroConfig] {f : ℕ} [StandardConfig f]
  (RT : TroRefinement (DasRound.impl f))
  (hRT : ∀ st stTro, RT.refine st stTro → DasRound.DasRoundRefineTro f st stTro)
  {m : ℕ → List (Dist (Net f).State)} {bigStep smallStep : ℕ}

omit [ConsensusValSerial] [ConsensusParticipant] [ConsensusNodeAssump] [ConsensusCommittee]
  [ConsensusAssump] [AsksConfig] [TroConfig] in
theorem Node.follows_compat {d d' : Decision} {v : ConsensusVal} (h : Node.Follows d d')
    (hc : Node.Compat d v) : Node.Compat d' v := by
  rcases hc with rfl | rfl | rfl
  · rw [h]
    exact .inl rfl
  · exact h
  · rw [h]
    exact .inr (.inr rfl)


include RT hRT in
/-- RBC1 totality and validity: an RBC1 output of an honest node, or the RBC1 instance of an
honest TRO proposer, reaches every honest node. -/
theorem phase_rbc1 (hfair : FairNetworkTrace (Net f) m bigStep smallStep)
    (hsim : Always m (MvaImplWithRBC.SimOK (J :=
        ((impl f).troX f).withIcg IndexCoverGather.impl))) :
    BoundedEventual m (fun s s' => ∀ R, (∀ n, n ∈ participants → nodeIsByz n = false →
      (dnode f s n).RoundsGate) → (∀ n, n ∈ participants → nodeIsByz n = false →
      R ≤ (dnode f s n).actRound) → ∀ r ≤ R, ∀ k v,
      ((∃ h, h ∈ participants ∧ nodeIsByz h = false ∧
          (dnode f s h).rbc1Outputs.lookup (r, k) = some v) ∨
        (k ∈ participants ∧ nodeIsByz k = false ∧
          (tnode (J := impl f) f s k r).proposal = some v)) →
      ∀ n, n ∈ participants → nodeIsByz n = false → (dnode f s' n).rbc1Outputs.lookup (r, k) =
          some v)
      (smallStep + 3 * (bigStep + smallStep)) := by
  refine bounded_eventual_bounded_eventual hfair.sgt ?_ (phase_bact RT hfair)
    (MvaImplWithRBC.bracha_liveness hfair hsim)
  intro s s1 s2 hv hr1 hr2 hA hB R hgate hR r hr k v hsrc n hn1 hn2
  have hv1 := valid_reach_valid hv hr1
  have hv2 := valid_reach_valid hv1 hr2
  rcases hsrc with ⟨h, hh1, hh2, hl⟩ | ⟨hk1, hk2, hp⟩
  · have hl1 := (dnode_mono RT hv hr1 h).2.2.1 r k v hl
    have hk := (rbc_out_part RT hv1).1 (by rw [hl1]; simp)
    have hout := hB _ (fun n' hn1' hn2' => (hA R hgate hR n' hn1' hn2' k hk r hr).1)
      (.inr ⟨h, hh2, rbc1_out RT hv1 hh2 (by rw [hl1]; simp)⟩) n hn1 hn2
    exact rbc1_transfer RT hv2 hn2 ((dnode_mono RT hv1 hr2 h).2.2.1 r k v hl1) hout
  · have hp1 := (reach_tgrows f RT hv hr1 k r).1.proposal v hp
    obtain ⟨-, -, w, hw⟩ := tro_prop_facts RT hRT hv1 hk2 hp1
    have hout := hB _ (fun n' hn1' hn2' => (hA R hgate hR n' hn1' hn2' k hk1 r hr).1)
      (.inl ⟨hk1, hk2, w, hw⟩) n hn1 hn2
    have hp2 := (reach_tgrows f RT hv1 hr2 k r).1.proposal v hp1
    exact tro_prop_rbc1 RT hRT hv2 hk2 hp2 ((rbc_out_honest RT hv2 hn2 hk2).1 hout)

/-- The time within which the TRO votes of Das spread. -/
def tvoteDelay (bigStep smallStep voteDelay : ℕ) : ℕ :=
  voteDelay + 6 * bigStep + 10 * smallStep

include RT hRT in
/-- Port of `das_eventual_tro_vote` and `das_eventual_tro_propose_vote`: the TRO votes and
proposals of honest nodes are validated in TRO by every honest node, once the round is activated. -/
theorem das_tvote (hfair : FairNetworkTrace (Net f) m bigStep smallStep)
    (hsim : Always m (MvaImplWithRBC.SimOK (J := ((impl f).troX f).withIcg IndexCoverGather.impl)))
    {voteDelay : ℕ} (hmva : BoundedEventual m (MvaSpread f) voteDelay) (r : ℕ) :
    BoundedEventual m (TVote (J := impl f) f r) (tvoteDelay bigStep smallStep voteDelay) := by
  -- the source of a vote or proposal of round `r`
  let Src : (Net f).State → ℕ → ConsensusVal → Prop := fun s h v =>
    h ∈ participants ∧ nodeIsByz h = false ∧
      (v ∈ (tnode (J := impl f) f s h r).validVotes ∨
        (tnode (J := impl f) f s h r).proposal = some v)
  have c1 := bounded_eventual_imp hfair.sgt (B := fun s s1 => TAct (J := impl f) f r s →
      ∀ h v, Src s h v → ∀ n, n ∈ participants → nodeIsByz n = false →
        v ∈ (dnode f s1 n).validVotes)
    (fun s s1 hv _ hA _ h v ⟨hh1, hh2, hsrc⟩ n hn1 hn2 => by
      rcases hsrc with hvt | hp
      · exact hA h n v hh1 hh2 hn1 hn2 (.inl (tro_vote_facts RT hRT hv hh2 hvt).1)
      · obtain ⟨-, ⟨h', hh1', hh2', hs⟩, -⟩ := tro_prop_facts RT hRT hv hh2 hp
        exact hA h' n v hh1' hh2' hn1 hn2 hs) hmva
  have c2 := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s2 => TAct (J := impl f) f r s → ∀ h v, Src s h v → ∃ k ∈ participants,
      ∀ n, n ∈ participants → nodeIsByz n = false →
        v ∈ (dnode f s2 n).validVotes ∧ (dnode f s2 n).rbc1Outputs.lookup (r, k) = some v)
    (fun s s1 s2 hv hr1 hr2 hA hB hact h v hsrc => by
      obtain ⟨hh1, hh2, hs⟩ := hsrc
      have hv1 := valid_reach_valid hv hr1
      have hR := tact_actRound RT hv1 (hact.reach f RT hv hr1)
      rcases hs with hvt | hp
      · obtain ⟨-, ⟨k, hk, hl⟩, -⟩ := tro_vote_facts RT hRT hv hh2 hvt
        refine ⟨k, hk, fun n hn1 hn2 => ⟨(dnode_mono RT hv1 hr2 n).1
          (hA hact h v ⟨hh1, hh2, .inl hvt⟩ n hn1 hn2), ?_⟩⟩
        exact hB r (tact_voted RT hv1 (hact.reach f RT hv hr1)) hR r le_rfl k v (.inl ⟨h, hh1, hh2, (dnode_mono RT hv hr1 h).2.2.1 r k v hl⟩)
          n hn1 hn2
      · refine ⟨h, hh1, fun n hn1 hn2 => ⟨(dnode_mono RT hv1 hr2 n).1
          (hA hact h v ⟨hh1, hh2, .inr hp⟩ n hn1 hn2), ?_⟩⟩
        exact hB r (tact_voted RT hv1 (hact.reach f RT hv hr1)) hR r le_rfl h v
          (.inr ⟨hh1, hh2, (reach_tgrows f RT hv hr1 h r).1.proposal v hp⟩) n hn1 hn2)
    c1 (phase_rbc1 RT hRT hfair hsim)
  have c3 := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s3 => TAct (J := impl f) f r s → ∀ h v, Src s h v → ∃ k ∈ participants,
      ∀ n, n ∈ participants → nodeIsByz n = false →
        v ∈ (dnode f s3 n).validVotes ∧ (dnode f s3 n).rbc1Outputs.lookup (r, k) = some v ∧
        ∀ ρ, r = ρ + 1 → Node.Compat ((dnode f s3 n).decision ρ) v)
    (fun s s2 s3 hv hr1 hr2 hA hB hact h v hsrc => by
      obtain ⟨k, hk, hx⟩ := hA hact h v hsrc
      obtain ⟨hh1, hh2, hs⟩ := hsrc
      have hv2 := valid_reach_valid hv hr1
      have hR := tact_actRound RT hv2 (hact.reach f RT hv hr1)
      -- the decision of `h` in the previous round is compatible with `v`
      have hcomp : ∀ ρ, r = ρ + 1 → Node.Compat ((dnode f s h).decision ρ) v := by
        rcases hs with hvt | hp
        · exact (tro_vote_facts RT hRT hv hh2 hvt).2.2
        · exact (tro_prop_facts RT hRT hv hh2 hp).1
      refine ⟨k, hk, fun n hn1 hn2 => ⟨(dnode_mono RT hv2 hr2 n).1 (hx n hn1 hn2).1,
        (dnode_mono RT hv2 hr2 n).2.2.1 r k v (hx n hn1 hn2).2, fun ρ hρ => ?_⟩⟩
      have hc2 : Node.Compat ((dnode f s2 h).decision ρ) v :=
        dnode_follows_mono RT hv hr1 h ρ (d := .maybeCommitted v) (hcomp ρ hρ)
      exact Node.follows_compat
        (hB ρ (tact_voted RT hv2 (hact.reach f RT hv hr1)) (fun n' hn1' hn2' => le_trans (by omega) (hR n' hn1' hn2')) h n hh1 hh2 hn1 hn2 ρ
          le_rfl) hc2)
    c2 (phase_follows RT hfair hsim)
  have c4 := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s4 => TVote (J := impl f) f r s s4)
    (fun s s3 s4 hv hr1 hr2 hA hB hact h n v hh1 hh2 hn1 hn2 hs => by
      obtain ⟨k, hk, hx⟩ := hA hact h v ⟨hh1, hh2, hs⟩
      obtain ⟨hvv, hl, hc⟩ := hx n hn1 hn2
      obtain ⟨t, hst, hts⟩ := hB n hn1 hn2
      have hv3 := valid_reach_valid hv hr1
      have hvt := valid_reach_valid hv3 hst
      have hvs := MvaImplWithRbcIcg.valid_doSend (J := (impl f).troX f) hvt hn1 hn2
      have hR := tact_actRound RT hvt (hact.reach f RT hv (hr1.trans hst)) n hn1 hn2
      have hrs : (Net f).sem.Reachable s3 ((Net f).doSend n t) :=
        hst.trans (.single (.ofLocal (MvaImpl.LocalProbStep.send hn1 hn2) List.mem_cons_self))
      obtain ⟨hm1, -, hm3, -, -, -, -, -⟩ := dnode_mono RT hv3 hrs n
      have hpre : (dnode f ((Net f).doSend n t) n).AddValidVotePre r v := by
        cases r with
        | zero => exact ⟨hm1 hvv, k, hk, hm3 0 k v hl⟩
        | succ ρ =>
          exact ⟨hm1 hvv, ⟨k, hk, hm3 (ρ + 1) k v hl⟩,
            dnode_follows_mono RT hv3 hrs n ρ (d := .maybeCommitted v) (hc ρ rfl)⟩
      have hmem : v ∈ (dnode f ((Net f).doSend n t) n).troVotes r :=
        Node.mem_troVotes.2 ⟨hm1 hvv, hpre⟩
      exact (reach_tgrows f RT hvs hts n r).1.validVotes ((tro_doSend f t (tact_voted RT hvt (hact.reach f RT hv (hr1.trans hst)) n hn1 hn2) hR).2.1 v hmem))
    c3 (eventually_send hfair)
  have e : voteDelay + (smallStep + 3 * (bigStep + smallStep)) +
      (smallStep + 3 * (bigStep + smallStep) + smallStep) + smallStep =
      tvoteDelay bigStep smallStep voteDelay := by
    unfold tvoteDelay
    ring
  rwa [e] at c4

end TVoteDas

/-! ### Termination after a commit -/

section Term

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusNodeAssump]
  [ConsensusCommittee] [ConsensusAssump] [AsksConfig] [TroConfig] {f : ℕ} [StandardConfig f]
  (RT : TroRefinement (DasRound.impl f)) {m : ℕ → List (Dist (Net f).State)}
  {bigStep smallStep : ℕ}

omit [ConsensusAssump] [TroConfig] in
theorem tryReturn_net (n : ℕ) (s : (Net f).NodeState) :
    (Net f).tryReturn n s = (impl f).tryReturn n s.1.1.1 := rfl

omit [ConsensusAssump] [TroConfig] in
theorem dnode_doReturn (n : ℕ) (st : (Net f).State) :
    (dnode f ((Net f).doReturn n st) n).returned = true := by
  simp only [dnode, xnode, MvaImpl.node_doReturn, ite_true]
  rfl

/-- The time within which every honest node returns once an honest node has committed. -/
def termVotedDelay (bigStep smallStep voteDelay : ℕ) : ℕ := voteDelay + 4 * bigStep + 7 * smallStep

include RT in
/-- Once every honest node has voted and an honest node has committed, every honest node returns. -/
theorem phase_term_voted (hfair : FairNetworkTrace (Net f) m bigStep smallStep)
    (hsim : Always m (MvaImplWithRBC.SimOK (J := ((impl f).troX f).withIcg IndexCoverGather.impl)))
    {voteDelay : ℕ} (hmva : BoundedEventual m (MvaSpread f) voteDelay) :
    BoundedEventual m (fun s s' => (∀ n, n ∈ participants → nodeIsByz n = false →
      (dnode f s n).RoundsGate) → (∃ n0 ρ x, n0 ∈ participants ∧ nodeIsByz n0 = false ∧
      (dnode f s n0).decision ρ = .committed x) →
      ∀ n, n ∈ participants → nodeIsByz n = false → (dnode f s' n).returned = true)
      (termVotedDelay bigStep smallStep voteDelay) := by
  let Com : (Net f).State → ℕ → ConsensusVal → Prop := fun s ρ x =>
    (∀ n, n ∈ participants → nodeIsByz n = false → (dnode f s n).RoundsGate) ∧
    ∃ n0, n0 ∈ participants ∧ nodeIsByz n0 = false ∧ (dnode f s n0).decision ρ = .committed x
  have c1 := bounded_eventual_imp hfair.sgt (B := fun s s1 => ∀ ρ x, Com s ρ x →
      (∀ n, n ∈ participants → nodeIsByz n = false → ρ ≤ (dnode f s1 n).actRound) ∧
      Com s1 ρ x ∧ ∃ j, j ∈ participants ∧ nodeIsByz j = false ∧ x ∈ (dnode f s1 j).validVotes)
    (fun s s1 hv hr hA ρ x ⟨hgate, n0, h1, h2, hc⟩ => by
      obtain ⟨hwq, j, hj1, hj2, hj⟩ := commit_facts RT hv hc
      exact ⟨hA ρ hwq, ⟨(fun n hn1 hn2 => dnode_gate_mono RT hv hr (hgate n hn1 hn2)),
        n0, h1, h2, (dnode_mono RT hv hr n0).2.2.2.2.2.2.1 ρ x hc⟩,
        j, hj1, hj2, (dnode_mono RT hv hr j).1 hj⟩)
    (phase_act RT hfair)
  have c2 := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s2 => ∀ ρ x, Com s ρ x →
      (∀ n, n ∈ participants → nodeIsByz n = false → (dnode f s2 n).decision ρ = .committed x) ∧
      ∃ j, j ∈ participants ∧ nodeIsByz j = false ∧ x ∈ (dnode f s2 j).validVotes)
    (fun s s1 s2 hv hr1 hr2 hA hB ρ x hc => by
      obtain ⟨hR, ⟨hgate, n0, h1, h2, hc1⟩, j, hj1, hj2, hj⟩ := hA ρ x hc
      refine ⟨fun n hn1 hn2 => ?_, j, hj1, hj2,
        (dnode_mono RT (valid_reach_valid hv hr1) hr2 j).1 hj⟩
      have := hB ρ hgate hR n0 n h1 h2 hn1 hn2 ρ le_rfl
      rw [hc1] at this
      exact this)
    c1 (phase_follows RT hfair hsim)
  have c3 := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s3 => ∀ ρ x, Com s ρ x → ∀ n, n ∈ participants → nodeIsByz n = false →
      (dnode f s3 n).decision ρ = .committed x ∧ x ∈ (dnode f s3 n).validVotes)
    (fun s s2 s3 hv hr1 hr2 hA hB ρ x hc n hn1 hn2 => by
      obtain ⟨hcom, j, hj1, hj2, hj⟩ := hA ρ x hc
      exact ⟨(dnode_mono RT (valid_reach_valid hv hr1) hr2 n).2.2.2.2.2.2.1 ρ x
        (hcom n hn1 hn2), hB j n x hj1 hj2 hn1 hn2 (.inl hj)⟩)
    c2 hmva
  have c4 := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s4 => (∃ ρ x, Com s ρ x) → ∀ n, n ∈ participants → nodeIsByz n = false →
      (dnode f s4 n).returned = true)
    (fun s s3 s4 hv hr1 hr2 hA hB ⟨ρ, x, hc⟩ n hn1 hn2 => by
      obtain ⟨t, hst, ht⟩ := hB n hn1 hn2
      have hv3 := valid_reach_valid hv hr1
      have hvt := valid_reach_valid hv3 hst
      obtain ⟨hcom, hx⟩ := hA ρ x hc n hn1 hn2
      obtain ⟨hm1, -, -, -, -, -, hm7, -⟩ := dnode_mono RT hv3 hst n
      have hret := dnode_tryReturn RT hvt hn2 (hm7 ρ x hcom) (hm1 hx)
      rcases ht with ⟨-, hts⟩ | ⟨hnone, -⟩
      · have hvr : (Net f).sem.ValidState ((Net f).doReturn n t) :=
          .step hvt (MvaImpl.Step.return hn1 hn2 (by rw [tryReturn_net]; exact hret))
        exact dnode_returned_mono RT hvr hts n (dnode_doReturn n t)
      · rw [tryReturn_net] at hnone
        change (impl f).tryReturn n (dnode f t n) = none at hnone
        rw [hret] at hnone
        cases hnone)
    c3 (eventually_return hfair)
  have e : bigStep + smallStep + (smallStep + 3 * (bigStep + smallStep) + smallStep) + voteDelay +
      smallStep = termVotedDelay bigStep smallStep voteDelay := by
    unfold termVotedDelay
    ring
  rw [e] at c4
  exact bounded_eventual_imp hfair.sgt (fun s s' _ _ h hgate ⟨n0, ρ, x, h1, h2, hc⟩ =>
    h ⟨ρ, x, hgate, n0, h1, h2, hc⟩) c4

/-- Bootstrap voting and then transfer an honest commitment to every honest return. -/
def termDelay (bigStep smallStep voteDelay : ℕ) : ℕ :=
  bootstrapDelay bigStep smallStep voteDelay + termVotedDelay bigStep smallStep voteDelay

include RT in
/-- After all honest proposals, an honest commitment leads to every honest return. -/
theorem phase_term (hfair : FairNetworkTrace (Net f) m bigStep smallStep)
    (hsim : Always m (MvaImplWithRBC.SimOK (J := ((impl f).troX f).withIcg IndexCoverGather.impl)))
    {voteDelay : ℕ} (hmva : BoundedEventual m (MvaSpread f) voteDelay) :
    BoundedEventual m (fun s s' => AllProp f s →
      (∃ n0 ρ x, n0 ∈ participants ∧ nodeIsByz n0 = false ∧
        (dnode f s n0).decision ρ = .committed x) →
      ∀ n, n ∈ participants → nodeIsByz n = false → (dnode f s' n).returned = true)
      (termDelay bigStep smallStep voteDelay) := by
  refine bounded_eventual_bounded_eventual hfair.sgt ?_ (phase_bootstrap RT hfair hmva)
    (phase_term_voted RT hfair hsim hmva)
  intro s s1 s2 hv hr1 hr2 hA hB hp ⟨n0, ρ, x, hn1, hn2, hc⟩
  exact hB (hA hp) ⟨n0, ρ, x, hn1, hn2,
    (dnode_mono RT hv hr1 n0).2.2.2.2.2.2.1 ρ x hc⟩

end Term

/-! ### Facts for the progress of rounds -/

theorem exists_max_of_ne_nil {α : Type} (g : α → ℕ) :
    ∀ (l : List α), l ≠ [] → ∃ e ∈ l, ∀ e' ∈ l, g e' ≤ g e
  | [], h => absurd rfl h
  | [a], _ => ⟨a, List.mem_singleton_self a, fun e' he' => by rw [List.mem_singleton.1 he']⟩
  | a :: b :: l, _ => by
    obtain ⟨e, he, hmax⟩ := exists_max_of_ne_nil g (b :: l) (List.cons_ne_nil _ _)
    by_cases hae : g e ≤ g a
    · refine ⟨a, List.mem_cons_self, fun e' he' => ?_⟩
      rcases List.mem_cons.1 he' with rfl | he'
      · exact le_rfl
      · exact le_trans (hmax e' he') hae
    · refine ⟨e, List.mem_cons_of_mem _ he, fun e' he' => ?_⟩
      rcases List.mem_cons.1 he' with rfl | he'
      · omega
      · exact hmax e' he'


section RoundFacts

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusNodeAssump]
  [ConsensusCommittee] [ConsensusAssump] [AsksConfig] [TroConfig] {f : ℕ} [StandardConfig f]
  (RT : TroRefinement (DasRound.impl f))
  {st : (Net f).State} (hv : (Net f).sem.ValidState st)
include RT hv

/-- The RBC2 output of an honest node in round `ρ + 1` follows its decision of round `ρ`. -/
theorem rbc2_honest_compat {n j ρ : ℕ} {y : ConsensusVal} (hj : nodeIsByz j = false)
    (h : (dnode f st n).rbc2Outputs.lookup (ρ + 1, j) = some y) :
    (dnode f st j).decision ρ ≠ .undecided ∧ ∀ w, ((dnode f st j).decision ρ = .committed w ∨
      (dnode f st j).decision ρ = .maybeCommitted w) → y = w := by
  obtain ⟨sX, sJ, σ, hc⟩ := exists_chain f RT hv
  have hvJ := hc.2.2.1
  have hj' := (node_is_byz_false j).1 hj
  simp only [chain_dnode hc] at h ⊢
  have hrv := das_node_rbc2_outputs_correct hvJ (ρ + 1) n j y h
  obtain ⟨out, hout, e, he, hev, -⟩ := das_tro_rbc2_input_inv hvJ (ρ + 1) j y ρ.succ_ne_zero hj' hrv
  rw [das_node_tro_outputs_correct hvJ] at hout
  have hvi := tro_state_valid_inst ((impl f).tro_valid_of_valid hvJ) (ρ + 1)
  have hvote := tro_output_voted hvi j out hout e he
  rw [hev] at hvote
  refine ⟨fun hu => das_tro_vote_undecided hvJ ρ j hj' hu (List.mem_map.2 ⟨_, hvote, rfl⟩),
    fun w hw => (das_tro_vote_inv_commit hvJ ρ j w y hj' hw hvote).symm⟩

/-- A TRO output of an honest node has been proposed by a weak quorum of honest nodes, which have
activated the round and decided the previous one. -/
theorem tro_core_facts (hcore : coreSize = 2 * f + 1) {k ρ : ℕ} (_hk : nodeIsByz k = false)
    (h : (dnode f st k).troOutputs.lookup ρ ≠ none) :
    ∃ wq, IsWeakQuorum wq ∧ ∀ p ∈ wq, p ∈ participants ∧ nodeIsByz p = false ∧
      ρ ≤ (dnode f st p).actRound ∧
      ∀ ρ', ρ = ρ' + 1 → (dnode f st p).decision ρ' ≠ .undecided := by
  obtain ⟨sX, sJ, σ, hc⟩ := exists_chain f RT hv
  have hvJ := hc.2.2.1
  simp only [chain_dnode hc] at h ⊢
  rw [das_node_tro_outputs_correct hvJ] at h
  have hvt := (impl f).tro_valid_of_valid hvJ
  have hvi := tro_state_valid_inst hvt ρ
  obtain ⟨hcore', -⟩ := tro_output_has_core_cover hvi k h
  obtain ⟨c, hcs⟩ := Option.ne_none_iff_exists'.1 hcore'
  have hsize := tro_core_size_ge hvi c hcs
  have hprop := tro_proposal_incl_core hvi c hcs
  set L := (c.map Prod.fst).dedup with hL
  have hLp : L ⊆ participants := fun p hp => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hp)
    exact tro_propose_valid hvi e.1 e.2 (hprop he)
  have hq : IsQuorum L := (byzantine_quorum_iff f L hLp (List.nodup_dedup _)).2 (hcore ▸ hsize)
  obtain ⟨wq, hwq, hsub, hhon⟩ := quorum_exists_honest_weak_quorum hq
  refine ⟨wq, hwq, fun p hp => ?_⟩
  obtain ⟨hp1, hp2⟩ := hhon p hp
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 (hsub hp))
  have hpr := hprop he
  have hpb := (node_is_byz_false e.1).2 hp2
  refine ⟨hp1, hpb, das_tro_act_round hvJ (tro_propose_activated hvt ρ e.1 e.2 hpb hpr),
    fun ρ' hρ => ?_⟩
  subst hρ
  have hrv := das_tro_propose_inv hvJ _ e.1 e.2 hp2 hpr
  exact das_rbc1_input_undecided' hvJ ρ' e.1 hp2 (by rw [hrv]; simp)

/-- A node has received TRO outputs only in rounds below `troMaxRound`. -/
theorem dnode_troOutputs_lt {n r : ℕ} (h : (dnode f st n).troOutputs.lookup r ≠ none) :
    r < (dnode f st n).troMaxRound := by
  obtain ⟨sX, sJ, σ, hc⟩ := exists_chain f RT hv
  rw [chain_dnode hc] at h ⊢
  exact das_troOutputs_lt hc.2.2.1 n r h

/-- The activated rounds of honest nodes are justified by TRO outputs of honest nodes. -/
theorem dnode_just {n : ℕ} (hn : nodeIsByz n = false) :
    (dnode f st n).actRound = 0 ∨ ∃ k, k ∈ participants ∧ nodeIsByz k = false ∧
      (dnode f st n).actRound ≤ (dnode f st k).troMaxRound ∧
      (dnode f st k).troOutputs.lookup ((dnode f st k).troMaxRound - 1) ≠ none := by
  obtain ⟨sX, sJ, σ, hc⟩ := exists_chain f RT hv
  have hni := das_netInv hc.2.2.1
  rcases hni.just n hn with h0 | ⟨k, hk1, hk2, hk⟩
  · exact .inl (by rw [chain_dnode hc]; exact h0)
  · rcases hni.tro k with h0 | h0
    · left
      rw [chain_dnode hc]
      omega
    · exact .inr ⟨k, hk1, hk2, by rw [chain_dnode hc, chain_dnode hc]; exact hk,
        by rw [chain_dnode hc]; exact h0⟩

/-- The TRO output of an honest node gives a value. -/
theorem troInput_of_output (hcore : coreSize = 2 * f + 1) {n r : ℕ}
    (h : (dnode f st n).troOutputs.lookup r ≠ none) : (dnode f st n).troInput r ≠ none := by
  obtain ⟨sX, sJ, σ, hc⟩ := exists_chain f RT hv
  have hvJ := hc.2.2.1
  rw [chain_dnode hc] at h ⊢
  obtain ⟨out, hout⟩ := Option.ne_none_iff_exists'.1 h
  have hout' := hout
  rw [das_node_tro_outputs_correct hvJ] at hout'
  have hvi := tro_state_valid_inst ((impl f).tro_valid_of_valid hvJ) r
  obtain ⟨hcore', -⟩ := tro_output_has_core_cover hvi n (by rw [hout']; simp)
  obtain ⟨c, hcs⟩ := Option.ne_none_iff_exists'.1 hcore'
  have hsize := tro_core_size_ge hvi c hcs
  have hincl := tro_output_incl_core hvi c n out hcs hout'
  -- the output is not empty, so it has an entry of maximal rank
  have hne : out ≠ [] := by
    rintro rfl
    have : c = [] := List.eq_nil_of_subset_nil hincl
    subst this
    simp at hsize
    omega
  obtain ⟨e, he, hmax⟩ := exists_max_of_ne_nil (fun e : ℕ × ConsensusVal × ℕ => e.2.2) out hne
  unfold Node.troInput
  rw [hout]
  simp only [Option.bind_some, ne_eq, Option.map_eq_none_iff]
  intro hn
  have := List.find?_eq_none.1 hn e he
  simp only [List.all_eq_true, decide_eq_true_eq, not_forall] at this
  obtain ⟨e', he', hlt⟩ := this
  exact hlt (hmax e' he')

end RoundFacts

/-! ### Phases of a round -/

section RoundPhases

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusNodeAssump]
  [ConsensusCommittee] [ConsensusAssump] [AsksConfig] [TroConfig] {f : ℕ} [StandardConfig f]
  (RT : TroRefinement (DasRound.impl f)) {m : ℕ → List (Dist (Net f).State)}
  {bigStep smallStep : ℕ}

include RT in
/-- The lock: once every honest node has received the TRO output of round `0`, every honest node sends
its state in the group decision, then its candidate, then its mark, and then locks a value. -/
theorem phase_lock (hcore : coreSize = 2 * f + 1)
    (hfair : FairNetworkTrace (Net f) m bigStep smallStep) :
    BoundedEventual m (fun s s' => (∀ n, n ∈ participants → nodeIsByz n = false →
      (dnode f s n).troOutputs.lookup 0 ≠ none) →
      ∀ n, n ∈ participants → nodeIsByz n = false → (dnode f s' n).fast.lock.value ≠ none)
      (smallStep + (bigStep + smallStep) + (bigStep + smallStep) + (bigStep + smallStep)) := by
  have hS := bounded_eventual_imp hfair.sgt (B := fun s s' => (∀ n, n ∈ participants →
      nodeIsByz n = false → (dnode f s n).troOutputs.lookup 0 ≠ none) →
      ∀ n, n ∈ participants → nodeIsByz n = false → (dnode f s' n).fast.grp.state ≠ none)
    (fun s s' hv _ h hout n hn1 hn2 => by
      obtain ⟨t, hst, hts⟩ := h n hn1 hn2
      have hvt := valid_reach_valid hv hst
      have hvs := MvaImplWithRbcIcg.valid_doSend (J := (impl f).troX f) hvt hn1 hn2
      obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1
        ((dnode_doSend_grp n t).2.2 (dnode_tro_mono RT hv hst (hout n hn1 hn2)))
      rw [(dnode_grp_mono RT hvs hts n).1 o ho]
      simp)
    (eventually_send hfair)
  have hC := bounded_eventual_bounded_eventual hfair.sgt (C := fun s s' => (∀ n, n ∈ participants →
      nodeIsByz n = false → (dnode f s n).troOutputs.lookup 0 ≠ none) →
      ∀ n, n ∈ participants → nodeIsByz n = false → (dnode f s' n).fast.lock.cand ≠ none)
    (fun s s1 s2 hv hr1 hr2 hA hB hout n hn1 hn2 => by
      have hv1 := valid_reach_valid hv hr1
      have hstates := hA hout
      obtain ⟨t, hst, hts, hdel⟩ := hB n hn1 hn2
      have hvt := valid_reach_valid hv1 hst
      have hvs := MvaImplWithRbcIcg.valid_doSend (J := (impl f).troX f) hvt hn1 hn2
      have hrT : (Net f).sem.Reachable t ((Net f).doSend n t) :=
        .single (.ofLocal (.send hn1 hn2) (List.mem_singleton_self _))
      have hr1T := hst.trans hrT
      have hout' := dnode_tro_mono RT hv1 hst (dnode_tro_mono RT hv hr1 (hout n hn1 hn2))
      have hin := troInput_of_output RT hvs hcore (dnode_tro_mono RT hvt hrT hout')
      have N1 := groupNet_of_valid RT hv1
      have Nt := groupNet_of_valid RT hvt
      have hmT := dnode_grp_mono RT hvt hrT n
      obtain ⟨s1J, G1, e1⟩ := dnode_groupInv RT hv1
      -- the states of all honest nodes are known
      have hss : ∀ k ∈ participants, nodeIsByz k = false →
          ∃ o, (k, o) ∈ (dnode f ((Net f).doSend n t) n).fast.grp.stateMsgs := fun k hk1 hk2 => by
        obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 (hstates k hk1 hk2)
        rcases N1.stateSent k o ho with hst | ⟨b, rfl, hconf⟩
        · obtain ⟨c, hc⟩ := Nt.stateRecv n k o (fun b hb => by
            subst hb
            rw [e1] at ho
            exact (G1.ballot k b (G1.commit k b ho).2.1).2.1)
            (hdel _ hst hk1 hk2)
          exact ⟨c, hmT.2.2.1 hc⟩
        · have hoJ : ((impl f).node s1J k).fast.grp.state = some (some b) := by rw [← e1]; exact ho
          have hbalJ := (G1.commit k b hoJ).2.1
          have hcm := Nt.confirmRecv n k (hdel _ hconf hk1 hk2)
          have hbm := dnode_ballotAt RT hv1 hst hdel hk1 hk2 (by rw [e1]; exact hbalJ)
          obtain ⟨⟨c, hc⟩, -⟩ := dnode_confirmResolved RT hvt n k hcm hbm
          exact ⟨c, hmT.2.2.1 hc⟩
      -- and the ballots to which they have committed
      have hbs : ∀ j b, nodeIsByz j = false →
          (dnode f ((Net f).doSend n t) j).fast.grp.state = some (some b) →
          ∀ k ∈ b.1, k ∈ participants → nodeIsByz k = false →
            ∃ c, (k, c) ∈ (dnode f ((Net f).doSend n t) n).fast.grp.ballotMsgs :=
        fun j b hj h k hk hk1 hk2 => by
        obtain ⟨sJ, GT, eT⟩ := dnode_groupInv RT hvs
        have hjp : j ∈ participants := by
          rw [eT] at h
          exact (GT.ballot j b (GT.commit j b h).2.1).2.2.1
        obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 (hstates j hjp hj)
        have e2 := (dnode_grp_mono RT hv1 hr1T j).1 o ho
        have e3 : o = some b := Option.some.inj (e2.symm.trans h)
        rw [e3, e1] at ho
        have hb := G1.castRecv j _ ((G1.commit j b ho).2.2.2 k hk) hk2
        obtain ⟨c, hc⟩ := dnode_ballotAt RT hv1 hst hdel hk1 hk2 (by rw [e1]; exact hb)
        exact ⟨c, hmT.2.1 hc⟩
      have key : (dnode f ((Net f).doSend n t) n).candInput ≠ none := by
        have hs := (dnode_doSend_grp n t).2.2 hout'
        obtain ⟨sX, sJ, σ, hch⟩ := exists_chain f RT hvs
        simp only [chain_dnode hch] at hss hbs hs hin ⊢
        exact das_candInput_ne_none hch.2.2.1 hs hin hss hbs
      obtain ⟨o, h1, h2, -⟩ := dnode_doSend_lock n t
      rw [← h2] at key
      have h3 := Lock.send_cand_ne_none (tro := ((dnode f t n).troOutputs.lookup 0).isSome)
        (L := (dnode f t n).fast.lock) key
      rw [← h1] at h3
      obtain ⟨v, hv'⟩ := Option.ne_none_iff_exists'.1 h3
      rw [(dnode_lock_mono RT hvs hts n).1 v hv']
      simp)
    hS (round_send hfair)
  -- the candidates of all honest nodes are known at `n` once delivered
  have candAt : ∀ {s t : (Net f).State} {n : ℕ}, (Net f).sem.ValidState s →
      (Net f).sem.Reachable s t → (∀ msg ∈ s.sent, msg.1 ∈ participants → nodeIsByz msg.1 = false →
        (n, msg) ∈ t.delivered) → (∀ k, k ∈ participants → nodeIsByz k = false →
        (dnode f s k).fast.lock.cand ≠ none) → ∀ k ∈ participants, nodeIsByz k = false →
        ∃ w, (k, w) ∈ (dnode f t n).fast.lock.candMsgs := fun {s t n} hv hst hdel hc k hk1 hk2 => by
    have hvt := valid_reach_valid hv hst
    obtain ⟨v, hv'⟩ := Option.ne_none_iff_exists'.1 (hc k hk1 hk2)
    rcases (lockNet_of_valid RT hv).candSent k v hv' with
        hsc | ⟨b, hbal, hconf⟩ | ⟨hear, hce⟩ | ⟨b, hbal, hcb⟩ | ⟨⟨w, hw⟩, hcs⟩
    · exact (lockNet_of_valid RT hvt).candRecv n k v (hdel _ hsc hk1 hk2)
    · have hgt := groupNet_of_valid RT hvt
      exact (dnode_confirmResolved RT hvt n k (hgt.confirmRecv n k (hdel _ hconf hk1 hk2))
        (dnode_ballotAt RT hv hst hdel hk1 hk2 hbal)).2
    · have he : ∃ w, (k, w) ∈ (dnode f t n).fast.earlyMsgs := by
        rcases hear with ⟨u, hear⟩ | ⟨⟨w, hw⟩, hes⟩
        · exact ((bootstrapNet_of_valid RT hvt).earlyRecv n k u (hdel _ hear hk1 hk2)).2
        · exact dnode_earlySelfResolved RT hvt n k
            ((bootstrapNet_of_valid RT hvt).earlySelfRecv n k (hdel _ hes hk1 hk2)).2
            ((bootstrapNet_of_valid RT hvt).inputRecv n k w (hdel _ hw hk1 hk2))
      have hcem : k ∈ (dnode f t n).fast.lock.candEarlyMsgs := by
        rcases hce with hce | hde
        · exact (lockNet_of_valid RT hvt).candEarlyRecv n k (hdel _ hce hk1 hk2)
        · exact (lockNet_of_valid RT hvt).decEarlyRecv n k (hdel _ hde hk1 hk2)
      exact dnode_candEarlyResolved RT hvt n k hcem he
    · exact dnode_candBallotResolved RT hvt n k
        ((lockNet_of_valid RT hvt).candBallotRecv n k (hdel _ hcb hk1 hk2))
        (dnode_ballotAt RT hv hst hdel hk1 hk2 hbal)
    · exact dnode_candSelfResolved RT hvt n k
        ((lockNet_of_valid RT hvt).candSelfRecv n k (hdel _ hcs hk1 hk2))
        ((bootstrapNet_of_valid RT hvt).inputRecv n k w (hdel _ hw hk1 hk2))
  let Pre : (Net f).State → Prop := fun s => ∀ n, n ∈ participants → nodeIsByz n = false →
      (dnode f s n).troOutputs.lookup 0 ≠ none
  have hM := bounded_eventual_bounded_eventual hfair.sgt (C := fun s s' => Pre s →
      ∀ n, n ∈ participants → nodeIsByz n = false → (dnode f s' n).fast.lock.cand ≠ none ∧
        (dnode f s' n).fast.lock.mark ≠ none)
    (fun s s1 s2 hv hr1 hr2 hA hB hout n hn1 hn2 => by
      have hv1 := valid_reach_valid hv hr1
      have hc := hA hout
      obtain ⟨t, hst, hts, hdel⟩ := hB n hn1 hn2
      have hvt := valid_reach_valid hv1 hst
      have hvs := MvaImplWithRbcIcg.valid_doSend (J := (impl f).troX f) hvt hn1 hn2
      constructor
      · obtain ⟨v, hv'⟩ := Option.ne_none_iff_exists'.1 (hc n hn1 hn2)
        rw [(dnode_lock_mono RT hv1 hr2 n).1 v hv']
        simp
      · obtain ⟨o, h1, -, -⟩ := dnode_doSend_lock n t
        have ht : ((dnode f t n).troOutputs.lookup 0).isSome = true :=
          Option.isSome_iff_ne_none.2
            (dnode_tro_mono RT hv1 hst (dnode_tro_mono RT hv hr1 (hout n hn1 hn2)))
        have h3 := Lock.send_mark_ne_none (o := o) (L := (dnode f t n).fast.lock)
          (is_quorum_superset honest_set_quorum fun k hk => by
            obtain ⟨hk1, hk2⟩ := (honest_set_correct k).1 hk
            obtain ⟨w, hw⟩ := candAt hv1 hst hdel hc k hk1 ((node_is_byz_false k).2 hk2)
            exact Lock.mem_cands.2 ⟨hk1, w, hw, rfl⟩)
        rw [ht] at h1
        rw [← h1] at h3
        obtain ⟨v, hv'⟩ := Option.ne_none_iff_exists'.1 h3
        rw [(dnode_lock_mono RT hvs hts n).2.1 v hv']
        simp)
    hC (round_send hfair)
  refine bounded_eventual_bounded_eventual hfair.sgt ?_ hM (round_send hfair)
  intro s s1 s2 hv hr1 hr2 hA hB hout n hn1 hn2
  have hv1 := valid_reach_valid hv hr1
  have hcm := hA hout
  obtain ⟨t, hst, hts, hdel⟩ := hB n hn1 hn2
  have hvt := valid_reach_valid hv1 hst
  have hvs := MvaImplWithRbcIcg.valid_doSend (J := (impl f).troX f) hvt hn1 hn2
  obtain ⟨o, h1, -, -⟩ := dnode_doSend_lock n t
  have key : (dnode f ((Net f).doSend n t) n).fast.lock.choice ≠ none := by
    have hcs := candAt hv1 hst hdel fun k hk1 hk2 => (hcm k hk1 hk2).1
    have hms : ∀ k ∈ participants, nodeIsByz k = false →
        ∃ w, (k, w) ∈ (dnode f t n).fast.lock.markMsgs := fun k hk1 hk2 => by
      obtain ⟨v, hv'⟩ := Option.ne_none_iff_exists'.1 (hcm k hk1 hk2).2
      rcases (lockNet_of_valid RT hv1).markSent k v hv' with hsm | ⟨u, -, -, hmself⟩
      · exact (lockNet_of_valid RT hvt).markRecv n k v (hdel _ hsm hk1 hk2)
      · exact dnode_markSelfResolved RT hvt n k
          ((lockNet_of_valid RT hvt).markSelfRecv n k (hdel _ hmself hk1 hk2))
          (hcs k hk1 hk2)
    have e1 : (dnode f ((Net f).doSend n t) n).fast.lock.candMsgs =
        (dnode f t n).fast.lock.candMsgs := by
      rw [h1]
      exact (Lock.send_fields _ _ _).1
    have e2 : (dnode f ((Net f).doSend n t) n).fast.lock.markMsgs =
        (dnode f t n).fast.lock.markMsgs := by
      rw [h1]
      exact (Lock.send_fields _ _ _).2.1
    have e3 : (dnode f ((Net f).doSend n t) n).fast.lock.cand ≠ none := by
      obtain ⟨v, hv'⟩ := Option.ne_none_iff_exists'.1 (hcm n hn1 hn2).1
      rw [h1, Lock.send_cand_mono ((dnode_lock_mono RT hv1 hst n).1 v hv')]
      simp
    have e4 : (dnode f ((Net f).doSend n t) n).fast.lock.mark ≠ none := by
      obtain ⟨v, hv'⟩ := Option.ne_none_iff_exists'.1 (hcm n hn1 hn2).2
      rw [h1, Lock.send_mark_mono ((dnode_lock_mono RT hv1 hst n).2.1 v hv')]
      simp
    rw [← e1] at hcs
    rw [← e2] at hms
    obtain ⟨sX, sJ, σ, hch⟩ := exists_chain f RT hvs
    rw [chain_dnode hch] at hcs hms e3 e4 ⊢
    exact das_choice_ne_none hch.2.2.1 e3 e4 hcs hms
  rw [h1] at key
  have h3 := Lock.send_value_ne_none key
  rw [← h1] at h3
  obtain ⟨v, hv'⟩ := Option.ne_none_iff_exists'.1 h3
  rw [(dnode_lock_mono RT hvs hts n).2.2.1 v hv']
  simp

/-- The time of the lock. -/
def lockDelay (bigStep smallStep : ℕ) : ℕ :=
  smallStep + (bigStep + smallStep) + (bigStep + smallStep) + (bigStep + smallStep)

include RT in
/-- RBC2: once every honest node has received the TRO output of round `r`, every honest node
receives the RBC2 outputs of every honest node in round `r`. -/
theorem phase_rbc2_all (hcore : coreSize = 2 * f + 1)
    (hfair : FairNetworkTrace (Net f) m bigStep smallStep)
    (hsim : Always m (MvaImplWithRBC.SimOK (J :=
        ((impl f).troX f).withIcg IndexCoverGather.impl))) :
    BoundedEventual m (fun s s' => ∀ r, (∀ n, n ∈ participants → nodeIsByz n = false →
      r ≤ (dnode f s n).actRound ∧ (dnode f s n).troOutputs.lookup r ≠ none) →
      ∀ n j, n ∈ participants → nodeIsByz n = false → j ∈ participants → nodeIsByz j = false →
        (dnode f s' n).rbc2Outputs.lookup (r, j) ≠ none)
      (lockDelay bigStep smallStep + (smallStep + 3 * (bigStep + smallStep))) := by
  -- first, every honest node gets an input for RBC2
  have hin := bounded_eventual_imp hfair.sgt (B := fun s s' => ∀ r, (∀ n, n ∈ participants →
      nodeIsByz n = false → r ≤ (dnode f s n).actRound ∧
        (dnode f s n).troOutputs.lookup r ≠ none) →
      ∀ n, n ∈ participants → nodeIsByz n = false → r ≤ (dnode f s' n).actRound ∧
        ((dnode f s' n).troOutputs.lookup r ≠ none ∧
          (r = 0 → (dnode f s' n).fast.lock.value ≠ none)))
    (fun s s' hv hr h r hp n hn1 hn2 => ⟨le_trans (hp n hn1 hn2).1 (dnode_mono RT hv hr n).2.2.2.1,
      dnode_tro_mono RT hv hr (hp n hn1 hn2).2, fun h0 => by
        subst h0
        exact h (fun n hn1 hn2 => (hp n hn1 hn2).2) n hn1 hn2⟩)
    (phase_lock RT hcore hfair)
  refine bounded_eventual_bounded_eventual hfair.sgt ?_ hin (B := fun s s' => ∀ r,
      (∀ n, n ∈ participants → nodeIsByz n = false → r ≤ (dnode f s n).actRound ∧
        ((dnode f s n).troOutputs.lookup r ≠ none ∧
          (r = 0 → (dnode f s n).fast.lock.value ≠ none))) →
      ∀ n j, n ∈ participants → nodeIsByz n = false → j ∈ participants → nodeIsByz j = false →
        (dnode f s' n).rbc2Outputs.lookup (r, j) ≠ none) ?_
  · exact fun s s1 s2 _ _ _ hA hB r hp => hB r (hA r hp)
  refine bounded_eventual_bounded_eventual hfair.sgt (B := fun s s' => ∀ i,
      MvaImplWithRBC.Activated s i → ((i.1 ∈ participants ∧ nodeIsByz i.1 = false ∧
        ∃ v, .init i v ∈ (bn (J := impl f) f s i.1).sentMsgs) ∨
        (∃ n0, nodeIsByz n0 = false ∧ i ∈ (bn (J := impl f) f s n0).outputs)) →
      ∀ n, n ∈ participants → nodeIsByz n = false → i ∈ (bn (J := impl f) f s' n).outputs)
    ?_ (eventually_send hfair) (MvaImplWithRBC.bracha_liveness hfair hsim)
  intro s s1 s2 hv hr1 hr2 hA hB r hr n j hn1 hn2 hj1 hj2
  have hv1 := valid_reach_valid hv hr1
  have hv2 := valid_reach_valid hv1 hr2
  -- every honest node activates the RBC2 instance of `j`, and `j` broadcasts in it
  have hact : ∀ k, k ∈ participants → nodeIsByz k = false →
      protoId (rbc2Id j r) ∈ (bn (J := impl f) f s1 k).activated := fun k hk1 hk2 => by
    obtain ⟨t, hst, hts⟩ := hA k hk1 hk2
    have hrt := le_trans (hr k hk1 hk2).1 (dnode_mono RT hv hst k).2.2.2.1
    exact ((MvaImplWithRBC.reach_grows hts).1 k).activated (bnode_doSend_activated f t (dnode_gate_mono RT hv hst
      (dnode_tro_output_vote RT hv (hr k hk1 hk2).2.1)) hrt hj1).2
  have hinit : ∃ w, .init (protoId (rbc2Id j r)) w ∈ (bn (J := impl f) f s1 j).sentMsgs := by
    obtain ⟨t, hst, hts⟩ := hA j hj1 hj2
    have hvt := valid_reach_valid hv hst
    have hrt := le_trans (hr j hj1 hj2).1 (dnode_mono RT hv hst j).2.2.2.1
    have hout := dnode_tro_mono RT hv hst (hr j hj1 hj2).2.1
    have hinp : (dnode f t j).rbc2Input r ≠ none := by
      cases r with
      | zero =>
        obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 ((hr j hj1 hj2).2.2 rfl)
        change (dnode f t j).fast.lock.value ≠ none
        rw [(dnode_lock_mono RT hv hst j).2.2.1 u hu]
        simp
      | succ r => exact troInput_of_output RT hvt hcore hout
    obtain ⟨v, hv'⟩ := Option.ne_none_iff_exists'.1 hinp
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 ((bnode_doSend_inputs f t hj1 (dnode_tro_output_vote RT hvt hout) hrt).2 v hv')
    have hvs := MvaImplWithRbcIcg.valid_doSend (J := (impl f).troX f) hvt hj1 hj2
    exact ⟨w, ((MvaImplWithRBC.reach_grows hts).1 j).sentMsgs
      (((MvaImplWithRBC.wInv_of_valid hvs).node j).init _ w hw)⟩
  have hout := hB _ hact (.inl ⟨hj1, hj2, hinit⟩) n hn1 hn2
  exact (rbc_out_honest RT hv2 hn2 hj2).2 hout

include RT in
/-- RBC1: once every honest node can broadcast in RBC1 of round `r`, every honest node receives
its own RBC1 output of round `r`. -/
theorem phase_rbc1_own (hfair : FairNetworkTrace (Net f) m bigStep smallStep)
    (hsim : Always m (MvaImplWithRBC.SimOK (J :=
        ((impl f).troX f).withIcg IndexCoverGather.impl))) :
    BoundedEventual m (fun s s' => ∀ r, (∀ n, n ∈ participants → nodeIsByz n = false →
      (dnode f s n).RoundsGate) → (∀ n, n ∈ participants → nodeIsByz n = false →
      r ≤ (dnode f s n).actRound ∧ (dnode f s n).proposal ≠ none ∧
        ∀ ρ, r = ρ + 1 → (dnode f s n).decision ρ ≠ .undecided) →
      ∀ n, n ∈ participants → nodeIsByz n = false → (dnode f s' n).rbc1Outputs.lookup (r, n) ≠ none)
      (smallStep + 3 * (bigStep + smallStep)) := by
  refine bounded_eventual_bounded_eventual hfair.sgt (B := fun s s' => ∀ i,
      MvaImplWithRBC.Activated s i → ((i.1 ∈ participants ∧ nodeIsByz i.1 = false ∧
        ∃ v, .init i v ∈ (bn (J := impl f) f s i.1).sentMsgs) ∨
        (∃ n0, nodeIsByz n0 = false ∧ i ∈ (bn (J := impl f) f s n0).outputs)) →
      ∀ n, n ∈ participants → nodeIsByz n = false → i ∈ (bn (J := impl f) f s' n).outputs)
    ?_ (eventually_send hfair) (MvaImplWithRBC.bracha_liveness hfair hsim)
  intro s s1 s2 hv hr1 hr2 hA hB r hgate hr n hn1 hn2
  have hv1 := valid_reach_valid hv hr1
  have hv2 := valid_reach_valid hv1 hr2
  have hact : ∀ k, k ∈ participants → nodeIsByz k = false →
      protoId (rbc1Id n r) ∈ (bn (J := impl f) f s1 k).activated := fun k hk1 hk2 => by
    obtain ⟨t, hst, hts⟩ := hA k hk1 hk2
    have hrt := le_trans (hr k hk1 hk2).1 (dnode_mono RT hv hst k).2.2.2.1
    exact ((MvaImplWithRBC.reach_grows hts).1 k).activated (bnode_doSend_activated f t (dnode_gate_mono RT hv hst (hgate k hk1 hk2)) hrt hn1).1
  have hinit : ∃ w, .init (protoId (rbc1Id n r)) w ∈ (bn (J := impl f) f s1 n).sentMsgs := by
    obtain ⟨t, hst, hts⟩ := hA n hn1 hn2
    have hvt := valid_reach_valid hv hst
    obtain ⟨hrr, hp, hd⟩ := hr n hn1 hn2
    obtain ⟨-, -, -, hm4, -, hm6, -, hm8⟩ := dnode_mono RT hv hst n
    have hp' : (dnode f t n).proposal ≠ none := by
      obtain ⟨v, hv'⟩ := Option.ne_none_iff_exists'.1 hp
      rw [hm8 v hv']
      simp
    obtain ⟨v, hv'⟩ := Option.ne_none_iff_exists'.1
      (Node.rbc1Input_some hp' fun ρ hρ => hm6 ρ (hd ρ hρ))
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1
      ((bnode_doSend_inputs f t hn1 (dnode_gate_mono RT hv hst (hgate n hn1 hn2)) (le_trans hrr hm4)).1 v hv')
    have hvs := MvaImplWithRbcIcg.valid_doSend (J := (impl f).troX f) hvt hn1 hn2
    exact ⟨w, ((MvaImplWithRBC.reach_grows hts).1 n).sentMsgs
      (((MvaImplWithRBC.wInv_of_valid hvs).node n).init _ w hw)⟩
  have hout := hB _ hact (.inl ⟨hn1, hn2, hinit⟩) n hn1 hn2
  exact (rbc_out_honest RT hv2 hn2 hn2).1 hout

/-- Some honest node has committed. -/
def Comm (s : (Net f).State) : Prop :=
  ∃ n0 ρ x, n0 ∈ participants ∧ nodeIsByz n0 = false ∧ (dnode f s n0).decision ρ = .committed x

include RT in
theorem Comm.reach {s s' : (Net f).State} (hv : (Net f).sem.ValidState s)
    (hr : (Net f).sem.Reachable s s') (h : Comm s) : Comm s' := by
  obtain ⟨n0, ρ, x, h1, h2, hc⟩ := h
  exact ⟨n0, ρ, x, h1, h2, (dnode_mono RT hv hr n0).2.2.2.2.2.2.1 ρ x hc⟩

include RT in
/-- Proposing in TRO: once every honest node has its own RBC1 output of round `r`, every honest node
activates round `r` of TRO and proposes in it, unless some honest node has committed. -/
theorem phase_propose (hfair : FairNetworkTrace (Net f) m bigStep smallStep) :
    BoundedEventual m (fun s s' => ∀ r, (∀ n, n ∈ participants → nodeIsByz n = false →
      r ≤ (dnode f s n).actRound ∧ (dnode f s n).rbc1Outputs.lookup (r, n) ≠ none) →
      Comm s' ∨ (TAct (J := impl f) f r s' ∧ Proposed (J := impl f) f r s')) smallStep := by
  refine bounded_eventual_imp hfair.sgt ?_ (eventually_send hfair)
  intro s s' hv _ h r hr
  by_cases hc : Comm s'
  · exact .inl hc
  refine .inr ⟨fun n hn1 hn2 => ?_, fun n hn1 hn2 => ?_⟩ <;>
    obtain ⟨t, hst, hts⟩ := h n hn1 hn2 <;>
    have hvt := valid_reach_valid hv hst <;>
    have hvs := MvaImplWithRbcIcg.valid_doSend (J := (impl f).troX f) hvt hn1 hn2 <;>
    have hrt := le_trans (hr n hn1 hn2).1 (dnode_mono RT hv hst n).2.2.2.1 <;>
    have hgate := dnode_gate_mono RT hv hst (dnode_rbc1_vote RT hv (hr n hn1 hn2).2)
  · exact (reach_tgrows f RT hvs hts n r).2 (tro_doSend f t hgate hrt).1
  · have hrs : (Net f).sem.Reachable s ((Net f).doSend n t) :=
      hst.trans (.single (.ofLocal (MvaImpl.LocalProbStep.send hn1 hn2) List.mem_cons_self))
    obtain ⟨v, hv'⟩ := Option.ne_none_iff_exists'.1 (hr n hn1 hn2).2
    have hl := (dnode_mono RT hv hrs n).2.2.1 r n v hv'
    cases hfc : (dnode f t n).findCommitted with
    | none =>
      obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 ((tro_doSend f t hgate hrt).2.2 hfc v hl)
      rw [(reach_tgrows f RT hvs hts n r).1.proposal p hp]
      simp
    | some y =>
      obtain ⟨r', hr'⟩ := das_find_committed_sound hfc
      exact absurd (Comm.reach RT hvt (hts.head (.ofLocal (MvaImpl.LocalProbStep.send hn1 hn2)
        List.mem_cons_self)) ⟨n, r', y, hn1, hn2, hr'⟩) hc

include RT in
/-- Advancing: once every honest node has received the TRO output of round `r`, every honest node
activates round `r + 1`. -/
theorem phase_advance (hfair : FairNetworkTrace (Net f) m bigStep smallStep) :
    BoundedEventual m (fun s s' => ∀ r, (∀ n, n ∈ participants → nodeIsByz n = false →
      (dnode f s n).troOutputs.lookup r ≠ none) →
      ∀ n, n ∈ participants → nodeIsByz n = false → r + 1 ≤ (dnode f s' n).actRound)
      smallStep := by
  refine bounded_eventual_imp hfair.sgt ?_ (eventually_send hfair)
  intro s s' hv _ h r hr n hn1 hn2
  obtain ⟨t, hst, hts⟩ := h n hn1 hn2
  have hvt := valid_reach_valid hv hst
  have hvs := MvaImplWithRbcIcg.valid_doSend (J := (impl f).troX f) hvt hn1 hn2
  have hlt := dnode_troOutputs_lt RT hvt (dnode_tro_mono RT hv hst (hr n hn1 hn2))
  have hsc := sameCore_sendMid f n t
  refine le_trans ?_ (dnode_mono RT hvs hts n).2.2.2.1
  rw [dnode_doSend_actRound]
  refine le_trans ?_ (Node.activate_actRound _).2
  rw [← Node.targetRound_congr hsc.troMaxRound hsc.actMsgs]
  exact le_trans hlt (Node.troMaxRound_le_targetRound _)

include RT in
/-- Deciding: once every honest node has decided the earlier rounds and has received the RBC2
outputs of every honest node in round `r`, every honest node decides round `r`. If it has adopted
`x` from round `r - 1`, then every honest RBC2 output of round `r` is `x`. -/
theorem phase_decide (hfair : FairNetworkTrace (Net f) m bigStep smallStep)
    (hsim : Always m (MvaImplWithRBC.SimOK (J :=
        ((impl f).troX f).withIcg IndexCoverGather.impl))) :
    BoundedEventual m (fun s s' => ∀ r, (∀ n, n ∈ participants → nodeIsByz n = false →
      r ≤ (dnode f s n).actRound ∧ ∀ ρ, ρ + 1 ≤ r → (dnode f s n).decision ρ ≠ .undecided) →
      (∀ n j, n ∈ participants → nodeIsByz n = false → j ∈ participants → nodeIsByz j = false →
        (dnode f s n).rbc2Outputs.lookup (r, j) ≠ none) →
      ∀ n, n ∈ participants → nodeIsByz n = false → (dnode f s' n).decision r ≠ .undecided)
      (smallStep + 3 * (bigStep + smallStep) + smallStep) := by
  refine bounded_eventual_bounded_eventual hfair.sgt ?_ (phase_views RT hfair hsim)
    (eventually_localStep hfair)
  intro s s1 s2 hv hr1 hr2 hA hB r hR hout n hn1 hn2
  obtain ⟨t, e, he, hst, hts⟩ := hB n hn1 hn2
  have hv1 := valid_reach_valid hv hr1
  have hvt := valid_reach_valid hv1 hst
  have hrst : (Net f).sem.Reachable s t := hr1.trans hst
  have hRt : r ≤ (dnode f t n).actRound :=
    le_trans (hR n hn1 hn2).1 (dnode_mono RT hv hrst n).2.2.2.1
  have hgate : ∀ k, k ∈ participants → nodeIsByz k = false →
      (dnode f s k).RoundsGate := by
    obtain ⟨j, hj⟩ := honest_set_nonempty
    obtain ⟨hj1, hj2⟩ := MvaImplWithRbcIcg.mem_honestSet hj
    exact fun k hk1 hk2 => dnode_rbc2_vote RT hv (hout k j hk1 hk2 hj1 hj2)
  have hincl : ∀ j, j ∈ participants → nodeIsByz j = false → ∀ r' ≤ r,
      Node.ViewIncl r' (dnode f s j) (dnode f t n) := fun j hj1 hj2 r' hr' =>
    (hA r hgate (fun k hk1 hk2 => (hR k hk1 hk2).1) j n hj1 hj2 hn1 hn2 r' hr').trans
      ((dnode_mono RT hv1 hst n).2.1 r')
  have htr : ∀ j, j ∈ participants → nodeIsByz j = false → ∀ r' ≤ r,
      Node.Follows ((dnode f s j).decision r') ((dnode f t n).decideAll.decision r') :=
    fun j hj1 hj2 => Node.decision_transfer f (dnode_ok RT hv j) hRt (hincl j hj1 hj2)
  obtain ⟨u, hu1, -, hu3, hu4⟩ := Node.decideAll_prefix (dnode f t n) hRt
  -- the view of round `r` contains a quorum
  have hview : ∀ j, j ∈ participants → nodeIsByz j = false →
      u.rbc2Outputs.lookup (r, j) = (dnode f s n).rbc2Outputs.lookup (r, j) := fun j hj1 hj2 => by
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (hout n j hn1 hn2 hj1 hj2)
    rw [hu1, hy]
    exact (dnode_mono RT hv hrst n).2.1 r j y hy
  have hq : IsQuorum (u.received r) := is_quorum_superset honest_set_quorum fun j hj => by
    obtain ⟨hj1, hj2⟩ := MvaImplWithRbcIcg.mem_honestSet hj
    simp only [Node.received, List.mem_filter, decide_eq_true_eq]
    exact ⟨hj1, by rw [hview j hj1 hj2]; exact hout n j hn1 hn2 hj1 hj2⟩
  have hdec : (u.decideRound r).decision r ≠ .undecided := by
    -- the previous round is decided
    have hp : u.prevDecided r = true := by
      cases r with
      | zero => rfl
      | succ ρ =>
        obtain ⟨j0, hj0⟩ := honest_set_nonempty
        obtain ⟨hj1, hj2⟩ := MvaImplWithRbcIcg.mem_honestSet hj0
        have := (htr j0 hj1 hj2 ρ (by omega)).ne_undecided ((hR j0 hj1 hj2).2 ρ le_rfl)
        rw [← hu3 ρ (by omega)] at this
        simpa [Node.prevDecided] using this
    cases ha : u.adopted r with
    | none =>
      have e' : u.decideRound r = u.decideRoundFree r := by
        simp [Node.decideRound, Node.decideRoundAdopt, hp, ha]
      rw [e']
      exact Node.decideRoundFree_decided hq
    | some x =>
      obtain ⟨ρ, rfl, hx⟩ := Node.adopted_some ha
      rw [hu3 ρ (by omega)] at hx
      -- every honest RBC2 output of round `ρ + 1` is `x`
      have hsupp : IsQuorum (u.supp (ρ + 1) x) :=
          is_quorum_superset honest_set_quorum fun j hj => by
        obtain ⟨hj1, hj2⟩ := MvaImplWithRbcIcg.mem_honestSet hj
        obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (hout n j hn1 hn2 hj1 hj2)
        obtain ⟨hjd, hjy⟩ := rbc2_honest_compat RT hv hj2 hy
        have hf := htr j hj1 hj2 ρ (by omega)
        have hyx : y = x := by
          cases hd : (dnode f s j).decision ρ with
          | undecided => exact absurd hd hjd
          | uncommitted =>
            rw [hd] at hf
            change _ = Decision.uncommitted at hf
            rcases hx with hx | hx <;> rw [hf] at hx <;> cases hx
          | committed w =>
            rw [hd] at hf
            change _ = Decision.committed w at hf
            rw [hjy w (.inl hd)]
            rcases hx with hx | hx <;> rw [hf] at hx <;> cases hx
            rfl
          | maybeCommitted w =>
            rw [hd] at hf
            rw [hjy w (.inr hd)]
            rcases hf with hf | hf | hf <;> rcases hx with hx | hx <;> rw [hf] at hx <;>
              cases hx <;> rfl
        refine Node.mem_supp.2 ⟨hj1, ?_⟩
        rw [hview j hj1 hj2, hy, hyx]
      have e' : u.decideRound (ρ + 1) = u.setDecision (ρ + 1) (.committed x) := by
        simp [Node.decideRound, Node.decideRoundAdopt, hp, ha, Node.commitPre_iff_supp.2 hsupp]
      rw [e', Node.decision_setDecision]
      simp
  have hl := dnode_doLocalStep f he
  have hvl := MvaImplWithRbcIcg.valid_doLocalStep (J := (impl f).troX f) hvt hn1 hn2 he
  refine (dnode_mono RT hvl hts n).2.2.2.2.2.1 r ?_
  have : (dnode f ((Net f).doLocalStep n e.1 t) n).decision r =
      (dnode f t n).decideAll.decision r := by
    simp only [Node.decision, hl.1]
  rw [this, hu4]
  exact hdec

end RoundPhases

/-! ### Progress -/

section Progress

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusNodeAssump]
  [ConsensusCommittee] [ConsensusAssump] [AsksConfig] [TroConfig] {f : ℕ} [StandardConfig f]
  (RT : TroRefinement (DasRound.impl f))
  (hRT : ∀ st stTro, RT.refine st stTro → DasRound.DasRoundRefineTro f st stTro)
  {m : ℕ → List (Dist (Net f).State)} {bigStep smallStep : ℕ}

omit [ConsensusValSerial] [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig] [TroConfig]
  [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
theorem be_true {State : Type} {m : ℕ → List (Dist State)} (k : ℕ) :
    BoundedEventual m (fun _ _ => True) k := fun _ _ _ _ _ _ => trivial

omit [ConsensusValSerial] [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig] [TroConfig]
  [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
theorem be_and {State : Type} {m : ℕ → List (Dist State)} {A B : State → State → Prop} {k : ℕ}
    (ha : BoundedEventual m A k) (hb : BoundedEventual m B k) :
    BoundedEventual m (fun s s' => A s s' ∧ B s s') k :=
  fun k i e he e' he' => ⟨ha k i e he e' he', hb k i e he e' he'⟩

omit [ConsensusValSerial] [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig] [TroConfig]
  [ConsensusInputConfig] [ConsensusParticipant] [ConsensusCommittee] in
theorem be_forall {State α : Type} {m : ℕ → List (Dist State)} {A : α → State → State → Prop}
    {k : ℕ} (h : ∀ a, BoundedEventual m (A a) k) :
    BoundedEventual m (fun s s' => ∀ a, A a s s') k :=
  fun k i e he e' he' a => h a k i e he e' he'

variable (f) in
/-- The goal of a round `R`: some honest node has committed, or some honest node has activated
round `R + 1`. -/
def Goal (R : ℕ) (s : (Net f).State) : Prop :=
  Comm (f := f) s ∨ ∃ n, n ∈ participants ∧ nodeIsByz n = false ∧ R + 1 ≤ (dnode f s n).actRound

include RT in
theorem Goal.reach {R : ℕ} {s s' : (Net f).State} (hv : (Net f).sem.ValidState s)
    (hr : (Net f).sem.Reachable s s') (h : Goal f R s) : Goal f R s' := by
  rcases h with h | ⟨n, h1, h2, h3⟩
  · exact .inl (Comm.reach RT hv hr h)
  · exact .inr ⟨n, h1, h2, le_trans h3 (dnode_mono RT hv hr n).2.2.2.1⟩

include RT in
theorem be_pad (hfair : FairNetworkTrace (Net f) m bigStep smallStep)
    {P : (Net f).State → Prop} {R : (Net f).State → ℕ} {t : ℕ} (k : ℕ)
    (h : BoundedEventual m (fun s s' => P s → Goal f (R s) s') t) :
    BoundedEventual m (fun s s' => P s → Goal f (R s) s') (t + k) :=
  bounded_eventual_bounded_eventual hfair.sgt
    (fun _ _ _ hv hr1 hr2 hA (_ : True) hp =>
      Goal.reach RT (valid_reach_valid hv hr1) hr2 (hA hp))
    h (be_true k)

/-- The time of the steps of a round from the RBC1 inputs to the TRO outputs. -/
def poDelay (bigStep smallStep voteDelay : ℕ) : ℕ :=
  bootstrapDelay bigStep smallStep voteDelay + (smallStep + 3 * (bigStep + smallStep)) + smallStep +
    troDelay bigStep smallStep (tvoteDelay bigStep smallStep voteDelay)

include RT hRT in
/-- From the RBC1 inputs of round `r` to the TRO outputs of round `r`. -/
theorem stage_po (hfair : FairNetworkTrace (Net f) m bigStep smallStep)
    (hsim : Always m (MvaImplWithRBC.SimOK (J := ((impl f).troX f).withIcg IndexCoverGather.impl)))
    {mX : ℕ → List (Dist ((impl f).troX f).State)}
    (sgtX : SegmentTrace ((impl f).troX f).probSem mX)
    (hrefX : SgtRefinement m mX MvaImplWithRbcIcg.RelX)
    (hrecons : ∀ q, IsQuorum q → IsReconsQuorum q)
    {voteDelay : ℕ} (hmva : BoundedEventual m (MvaSpread f) voteDelay) (r : ℕ) :
    BoundedEventual m (fun s s' => AllProp f s → (∀ n, n ∈ participants → nodeIsByz n = false →
      r ≤ (dnode f s n).actRound ∧ ∀ ρ, r = ρ + 1 → (dnode f s n).decision ρ ≠ .undecided) →
      Comm (f := f) s' ∨ ∀ n, n ∈ participants → nodeIsByz n = false →
        (dnode f s' n).troOutputs.lookup r ≠ none)
      (poDelay bigStep smallStep voteDelay) := by
  have c1 := bounded_eventual_bounded_eventual hfair.sgt (C := fun s s1 => AllProp f s →
      (∀ n, n ∈ participants → nodeIsByz n = false →
        r ≤ (dnode f s n).actRound ∧ ∀ ρ, r = ρ + 1 → (dnode f s n).decision ρ ≠ .undecided) →
      ∀ n, n ∈ participants → nodeIsByz n = false →
        r ≤ (dnode f s1 n).actRound ∧ (dnode f s1 n).rbc1Outputs.lookup (r, n) ≠ none)
    (fun s s0 s1 hv hr0 hr1 hA hB hp hpre n hn1 hn2 => by
      have hv0 := valid_reach_valid hv hr0
      have hpre0 : ∀ k, k ∈ participants → nodeIsByz k = false →
          r ≤ (dnode f s0 k).actRound ∧ (dnode f s0 k).proposal ≠ none ∧
          ∀ ρ, r = ρ + 1 → (dnode f s0 k).decision ρ ≠ .undecided := fun k hk1 hk2 =>
        ⟨le_trans (hpre k hk1 hk2).1 (dnode_mono RT hv hr0 k).2.2.2.1,
          (hp.reach RT hv hr0) k hk1 hk2,
          fun ρ hρ => (dnode_mono RT hv hr0 k).2.2.2.2.2.1 ρ ((hpre k hk1 hk2).2 ρ hρ)⟩
      exact ⟨le_trans (hpre n hn1 hn2).1 (dnode_mono RT hv (hr0.trans hr1) n).2.2.2.1,
        hB r (hA hp) hpre0 n hn1 hn2⟩)
    (phase_bootstrap RT hfair hmva) (phase_rbc1_own RT hfair hsim)
  have c2 := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s2 => AllProp f s →
      (∀ n, n ∈ participants → nodeIsByz n = false →
        r ≤ (dnode f s n).actRound ∧ ∀ ρ, r = ρ + 1 → (dnode f s n).decision ρ ≠ .undecided) →
      Comm (f := f) s2 ∨ (TAct (J := impl f) f r s2 ∧ Proposed (J := impl f) f r s2))
    (fun s s1 s2 hv hr1 hr2 hA hB hp hpre => hB r (hA hp hpre))
    c1 (phase_propose RT hfair)
  have c3 := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s3 => AllProp f s →
      (∀ n, n ∈ participants → nodeIsByz n = false →
        r ≤ (dnode f s n).actRound ∧ ∀ ρ, r = ρ + 1 → (dnode f s n).decision ρ ≠ .undecided) →
      Comm (f := f) s3 ∨ ∀ n, n ∈ participants → nodeIsByz n = false →
        (dnode f s3 n).troOutputs.lookup r ≠ none)
    (fun s s2 s3 hv hr1 hr2 hA hB hp hpre => by
      have hv2 := valid_reach_valid hv hr1
      rcases hA hp hpre with hc | ⟨hact, hprop⟩
      · exact .inl (Comm.reach RT hv2 hr2 hc)
      · exact .inr fun n hn1 hn2 => tro_out_of_returned RT hRT (valid_reach_valid hv2 hr2)
          (hB hact hprop n hn1 hn2))
    c2 (tro_liveness_net f RT hfair hsim sgtX hrefX hrecons r
      (das_tvote RT hRT hfair hsim hmva r))
  exact c3

/-- The time of a round. -/
def rsDelay (bigStep smallStep voteDelay : ℕ) : ℕ :=
  lockDelay bigStep smallStep + (smallStep + 3 * (bigStep + smallStep)) + (smallStep + 3 * (bigStep + smallStep) + smallStep) +
    poDelay bigStep smallStep voteDelay + smallStep

include RT hRT in
/-- A round: once every honest node has activated round `r`, received the TRO output of round
`r - 1` and decided the rounds before, some honest node commits or activates round `r + 1`. -/
theorem stage_rs (hcore : coreSize = 2 * f + 1)
    (hfair : FairNetworkTrace (Net f) m bigStep smallStep)
    (hsim : Always m (MvaImplWithRBC.SimOK (J := ((impl f).troX f).withIcg IndexCoverGather.impl)))
    {mX : ℕ → List (Dist ((impl f).troX f).State)}
    (sgtX : SegmentTrace ((impl f).troX f).probSem mX)
    (hrefX : SgtRefinement m mX MvaImplWithRbcIcg.RelX)
    (hrecons : ∀ q, IsQuorum q → IsReconsQuorum q)
    {voteDelay : ℕ} (hmva : BoundedEventual m (MvaSpread f) voteDelay) (r : ℕ) :
    BoundedEventual m (fun s s' => AllProp f s → (∀ n, n ∈ participants → nodeIsByz n = false →
      r ≤ (dnode f s n).actRound ∧ (∀ ρ, r = ρ + 1 → (dnode f s n).troOutputs.lookup ρ ≠ none) ∧
      ∀ ρ, ρ + 2 ≤ r → (dnode f s n).decision ρ ≠ .undecided) → Goal f r s')
      (rsDelay bigStep smallStep voteDelay) := by
  have hpo := stage_po RT hRT hfair hsim sgtX hrefX hrecons hmva
  -- the last stage: from the TRO outputs to the activation of the next round
  have hlast : ∀ r', BoundedEventual m (fun s s' => (Comm (f := f) s ∨
      ∀ n, n ∈ participants → nodeIsByz n = false → (dnode f s n).troOutputs.lookup r' ≠ none) →
      Goal f r' s') smallStep := fun r' =>
    bounded_eventual_imp hfair.sgt (fun s s' hv hr hA h => by
      rcases h with hc | hout
      · exact .inl (Comm.reach RT hv hr hc)
      · obtain ⟨j, hj⟩ := honest_set_nonempty
        obtain ⟨hj1, hj2⟩ := MvaImplWithRbcIcg.mem_honestSet hj
        exact .inr ⟨j, hj1, hj2, hA r' hout j hj1 hj2⟩) (phase_advance RT hfair)
  cases r with
  | zero =>
    have c := bounded_eventual_bounded_eventual hfair.sgt
      (C := fun s s' => AllProp f s → (∀ n, n ∈ participants → nodeIsByz n = false →
        0 ≤ (dnode f s n).actRound ∧
          (∀ ρ, 0 = ρ + 1 → (dnode f s n).troOutputs.lookup ρ ≠ none) ∧
          ∀ ρ, ρ + 2 ≤ 0 → (dnode f s n).decision ρ ≠ .undecided) → Goal f 0 s')
      (fun s s1 s2 hv hr1 hr2 hA hB hp hpre =>
        hB (hA hp fun n _ _ => ⟨Nat.zero_le _, fun ρ h => absurd h (by omega)⟩))
      (hpo 0) (hlast 0)
    have e : poDelay bigStep smallStep voteDelay + smallStep +
        (lockDelay bigStep smallStep + (smallStep + 3 * (bigStep + smallStep)) +
          (smallStep + 3 * (bigStep + smallStep) + smallStep)) = rsDelay bigStep smallStep voteDelay := by
      unfold rsDelay
      ring
    rw [← e]
    have c' := be_pad RT hfair (P := fun s => AllProp f s ∧ ∀ n, n ∈ participants →
        nodeIsByz n = false → 0 ≤ (dnode f s n).actRound ∧
          (∀ ρ, 0 = ρ + 1 → (dnode f s n).troOutputs.lookup ρ ≠ none) ∧
          ∀ ρ, ρ + 2 ≤ 0 → (dnode f s n).decision ρ ≠ .undecided)
      (lockDelay bigStep smallStep + (smallStep + 3 * (bigStep + smallStep)) +
        (smallStep + 3 * (bigStep + smallStep) + smallStep))
      (bounded_eventual_imp hfair.sgt (fun s s' _ _ h hp => h hp.1 hp.2) c)
    exact bounded_eventual_imp hfair.sgt (fun s s' _ _ h hp hpre => h ⟨hp, hpre⟩) c'
  | succ ρ =>
    let Pre : (Net f).State → Prop := fun s => AllProp f s ∧
      ∀ n, n ∈ participants → nodeIsByz n = false →
        ρ + 1 ≤ (dnode f s n).actRound ∧
        (∀ ρ', ρ + 1 = ρ' + 1 → (dnode f s n).troOutputs.lookup ρ' ≠ none) ∧
        ∀ ρ', ρ' + 2 ≤ ρ + 1 → (dnode f s n).decision ρ' ≠ .undecided
    have c1 := bounded_eventual_imp hfair.sgt (B := fun s s1 => Pre s →
        ∀ n j, n ∈ participants → nodeIsByz n = false → j ∈ participants →
          nodeIsByz j = false → (dnode f s1 n).rbc2Outputs.lookup (ρ, j) ≠ none)
      (fun s s1 hv hr hA ⟨_, hpre⟩ => hA ρ fun n hn1 hn2 =>
        ⟨le_trans (Nat.le_succ ρ) (hpre n hn1 hn2).1, (hpre n hn1 hn2).2.1 ρ rfl⟩)
      (phase_rbc2_all RT hcore hfair hsim)
    have c2 := bounded_eventual_bounded_eventual hfair.sgt
      (C := fun s s2 => Pre s → ∀ n, n ∈ participants → nodeIsByz n = false →
        (dnode f s2 n).decision ρ ≠ .undecided)
      (fun s s1 s2 hv hr1 hr2 hA hB hpre => by
        refine hB ρ (fun n hn1 hn2 => ⟨?_, fun ρ' hρ' => ?_⟩) (hA hpre)
        · exact le_trans (Nat.le_succ ρ)
            (le_trans (hpre.2 n hn1 hn2).1 (dnode_mono RT hv hr1 n).2.2.2.1)
        · exact (dnode_mono RT hv hr1 n).2.2.2.2.2.1 ρ'
            ((hpre.2 n hn1 hn2).2.2 ρ' (by omega)))
      c1 (phase_decide RT hfair hsim)
    have c3 := bounded_eventual_bounded_eventual hfair.sgt
      (C := fun s s3 => Pre s → Comm (f := f) s3 ∨ ∀ n, n ∈ participants →
        nodeIsByz n = false → (dnode f s3 n).troOutputs.lookup (ρ + 1) ≠ none)
      (fun s s2 s3 hv hr1 hr2 hA hB hpre => by
        refine hB (hpre.1.reach RT hv hr1) fun n hn1 hn2 => ⟨?_, fun ρ' hρ' => ?_⟩
        · exact le_trans (hpre.2 n hn1 hn2).1 (dnode_mono RT hv hr1 n).2.2.2.1
        · obtain rfl : ρ' = ρ := by omega
          exact hA hpre n hn1 hn2)
      c2 (hpo (ρ + 1))
    have c4 := bounded_eventual_bounded_eventual hfair.sgt
      (C := fun s s4 => Pre s → Goal f (ρ + 1) s4)
      (fun s s3 s4 hv hr1 hr2 hA hB hpre => hB (hA hpre)) c3 (hlast (ρ + 1))
    have e : lockDelay bigStep smallStep + (smallStep + 3 * (bigStep + smallStep)) +
        (smallStep + 3 * (bigStep + smallStep) + smallStep) + poDelay bigStep smallStep voteDelay +
        smallStep = rsDelay bigStep smallStep voteDelay := rfl
    rw [e] at c4
    exact bounded_eventual_imp hfair.sgt (fun s s' _ _ h hp hpre => h ⟨hp, hpre⟩) c4

include RT in
/-- An honest node that has received the TRO output of round `R` activates round `R + 1`. -/
theorem phase_fast (hfair : FairNetworkTrace (Net f) m bigStep smallStep) :
    BoundedEventual m (fun s s' => ∀ k R, k ∈ participants → nodeIsByz k = false →
      R + 1 ≤ (dnode f s k).troMaxRound → R + 1 ≤ (dnode f s' k).actRound) smallStep := by
  refine bounded_eventual_imp hfair.sgt ?_ (eventually_send hfair)
  intro s s' hv _ h k R hk1 hk2 hR
  obtain ⟨t, hst, hts⟩ := h k hk1 hk2
  have hvt := valid_reach_valid hv hst
  have hvs := MvaImplWithRbcIcg.valid_doSend (J := (impl f).troX f) hvt hk1 hk2
  have hsc := sameCore_sendMid f k t
  refine le_trans ?_ (dnode_mono RT hvs hts k).2.2.2.1
  rw [dnode_doSend_actRound]
  refine le_trans ?_ (Node.activate_actRound _).2
  rw [← Node.targetRound_congr hsc.troMaxRound hsc.actMsgs]
  exact le_trans (le_trans hR (dnode_troMaxRound_mono RT hv hst k))
    (Node.troMaxRound_le_targetRound _)

/-- The time of the catch-up of a round. -/
def cuDelay (bigStep smallStep voteDelay : ℕ) : ℕ :=
  bootstrapDelay bigStep smallStep voteDelay + (bigStep + smallStep) + (smallStep + 3 * (bigStep + smallStep) + smallStep) +
    poDelay bigStep smallStep voteDelay + smallStep

include RT hRT in
/-- Catching up: once some honest node has received the TRO output of round `ρ`, every honest node
activates and completes round `ρ`, then round `ρ + 1` is played (`stage_rs`). -/
theorem stage_cu (hcore : coreSize = 2 * f + 1)
    (hfair : FairNetworkTrace (Net f) m bigStep smallStep)
    (hsim : Always m (MvaImplWithRBC.SimOK (J := ((impl f).troX f).withIcg IndexCoverGather.impl)))
    {mX : ℕ → List (Dist ((impl f).troX f).State)}
    (sgtX : SegmentTrace ((impl f).troX f).probSem mX)
    (hrefX : SgtRefinement m mX MvaImplWithRbcIcg.RelX)
    (hrecons : ∀ q, IsQuorum q → IsReconsQuorum q)
    {voteDelay : ℕ} (hmva : BoundedEventual m (MvaSpread f) voteDelay) (ρ : ℕ) :
    BoundedEventual m (fun s s' => AllProp f s → (∃ k, k ∈ participants ∧ nodeIsByz k = false ∧
      (dnode f s k).troOutputs.lookup ρ ≠ none) → Goal f (ρ + 1) s')
      (cuDelay bigStep smallStep voteDelay + rsDelay bigStep smallStep voteDelay) := by
  -- the decisions of the rounds before `ρ`
  let Dec : (Net f).State → Prop := fun s => ∀ n, n ∈ participants → nodeIsByz n = false →
    ∀ ρ', ρ = ρ' + 1 → ∀ ρ'' ≤ ρ', (dnode f s n).decision ρ'' ≠ .undecided
  have cact := bounded_eventual_imp hfair.sgt (B := fun s s1 => AllProp f s →
      (∃ k, k ∈ participants ∧ nodeIsByz k = false ∧ (dnode f s k).troOutputs.lookup ρ ≠ none) →
      (∀ n, n ∈ participants → nodeIsByz n = false → ρ ≤ (dnode f s1 n).actRound) ∧
      ∃ p, p ∈ participants ∧ nodeIsByz p = false ∧ ∀ ρ', ρ = ρ' + 1 → ∀ ρ'' ≤ ρ',
        (dnode f s1 p).decision ρ'' ≠ .undecided)
    (fun s s1 hv hr hA _ ⟨k, _, hk2, hk⟩ => by
      obtain ⟨wq, hwq, hwp⟩ := tro_core_facts RT hv hcore hk2 hk
      obtain ⟨p, hp, -⟩ := weak_quorum_exists_honest hwq
      obtain ⟨hp1, hp2, -, hp4⟩ := hwp p hp
      exact ⟨hA ρ ⟨wq, hwq, fun q hq => ⟨(hwp q hq).1, (hwp q hq).2.1, (hwp q hq).2.2.1⟩⟩,
        p, hp1, hp2, fun ρ' hρ ρ'' hle => (dnode_mono RT hv hr p).2.2.2.2.2.1 ρ''
          ((dnode_ok RT hv p).decided_le (hp4 ρ' hρ) hle)⟩)
    (phase_act RT hfair)
  have c1 := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s1 => AllProp f s →
      (∃ k, k ∈ participants ∧ nodeIsByz k = false ∧ (dnode f s k).troOutputs.lookup ρ ≠ none) →
      AllVoted f s1 ∧
      (∀ n, n ∈ participants → nodeIsByz n = false → ρ ≤ (dnode f s1 n).actRound) ∧
      ∃ p, p ∈ participants ∧ nodeIsByz p = false ∧ ∀ ρ', ρ = ρ' + 1 → ∀ ρ'' ≤ ρ',
        (dnode f s1 p).decision ρ'' ≠ .undecided)
    (fun s s0 s1 hv hr0 hr1 hA hB hp hk => by
      have hv0 := valid_reach_valid hv hr0
      refine ⟨(hA hp).reach RT hv0 hr1, hB (hp.reach RT hv hr0) ?_⟩
      obtain ⟨k, hk1, hk2, hout⟩ := hk
      exact ⟨k, hk1, hk2, dnode_tro_mono RT hv hr0 hout⟩)
    (phase_bootstrap RT hfair hmva) cact
  have c2 := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s2 => AllProp f s →
      (∃ k, k ∈ participants ∧ nodeIsByz k = false ∧ (dnode f s k).troOutputs.lookup ρ ≠ none) →
      (∀ n, n ∈ participants → nodeIsByz n = false → ρ ≤ (dnode f s2 n).actRound) ∧ Dec s2)
    (fun s s1 s2 hv hr1 hr2 hA hB hp hk => by
      obtain ⟨hgate, hact, p, hp1, hp2, hdec⟩ := hA hp hk
      have hv1 := valid_reach_valid hv hr1
      refine ⟨fun n hn1 hn2 => le_trans (hact n hn1 hn2) (dnode_mono RT hv1 hr2 n).2.2.2.1,
        fun n hn1 hn2 ρ' hρ ρ'' hle => ?_⟩
      exact (hB (ρ - 1) hgate (fun k hk1 hk2 => le_trans (Nat.sub_le ρ 1) (hact k hk1 hk2)) p n hp1
        hp2 hn1 hn2 ρ'' (by omega)).ne_undecided (hdec ρ' hρ ρ'' hle))
    c1 (phase_follows RT hfair hsim)
  have c3 := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s3 => AllProp f s →
      (∃ k, k ∈ participants ∧ nodeIsByz k = false ∧ (dnode f s k).troOutputs.lookup ρ ≠ none) →
      (Comm (f := f) s3 ∨ ∀ n, n ∈ participants → nodeIsByz n = false →
        (dnode f s3 n).troOutputs.lookup ρ ≠ none) ∧ Dec s3)
    (fun s s2 s3 hv hr1 hr2 hA hB hp hk => by
      obtain ⟨hact, hdec⟩ := hA hp hk
      have hv2 := valid_reach_valid hv hr1
      refine ⟨hB (hp.reach RT hv hr1) fun n hn1 hn2 => ⟨hact n hn1 hn2, fun ρ' hρ' =>
        hdec n hn1 hn2 ρ' hρ' ρ' le_rfl⟩, fun n hn1 hn2 ρ' hρ ρ'' hle =>
        (dnode_mono RT hv2 hr2 n).2.2.2.2.2.1 ρ'' (hdec n hn1 hn2 ρ' hρ ρ'' hle)⟩)
    c2 (stage_po RT hRT hfair hsim sgtX hrefX hrecons hmva ρ)
  have c4 := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s4 => AllProp f s →
      (∃ k, k ∈ participants ∧ nodeIsByz k = false ∧ (dnode f s k).troOutputs.lookup ρ ≠ none) →
      Comm (f := f) s4 ∨ (∀ n, n ∈ participants → nodeIsByz n = false →
        ρ + 1 ≤ (dnode f s4 n).actRound ∧ (dnode f s4 n).troOutputs.lookup ρ ≠ none) ∧ Dec s4)
    (fun s s3 s4 hv hr1 hr2 hA hB hp hk => by
      obtain ⟨hout, hdec⟩ := hA hp hk
      have hv3 := valid_reach_valid hv hr1
      rcases hout with hc | hout
      · exact .inl (Comm.reach RT hv3 hr2 hc)
      · exact .inr ⟨fun n hn1 hn2 => ⟨hB ρ hout n hn1 hn2,
          dnode_tro_mono RT hv3 hr2 (hout n hn1 hn2)⟩, fun n hn1 hn2 ρ' hρ ρ'' hle =>
          (dnode_mono RT hv3 hr2 n).2.2.2.2.2.1 ρ'' (hdec n hn1 hn2 ρ' hρ ρ'' hle)⟩)
    c3 (phase_advance RT hfair)
  have c5 := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s5 => AllProp f s →
      (∃ k, k ∈ participants ∧ nodeIsByz k = false ∧ (dnode f s k).troOutputs.lookup ρ ≠ none) →
      Goal f (ρ + 1) s5)
    (fun s s4 s5 hv hr1 hr2 hA hB hp hk => by
      have hv4 := valid_reach_valid hv hr1
      rcases hA hp hk with hc | ⟨hx, hdec⟩
      · exact .inl (Comm.reach RT hv4 hr2 hc)
      · refine hB (hp.reach RT hv hr1) fun n hn1 hn2 => ⟨(hx n hn1 hn2).1, fun ρ' hρ' => ?_,
          fun ρ'' hρ'' => ?_⟩
        · obtain rfl : ρ' = ρ := by omega
          exact (hx n hn1 hn2).2
        · exact hdec n hn1 hn2 (ρ - 1) (by omega) ρ'' (by omega))
    c4 (stage_rs RT hRT hcore hfair hsim sgtX hrefX hrecons hmva (ρ + 1))
  exact c5

variable (f) in
/-- The largest round activated by an honest node: the current round, the first round that no
honest node has activated, is `maxAct f s + 1`. -/
def maxAct (s : (Net f).State) : ℕ := (honestSet.map fun n => (dnode f s n).actRound).foldr max 0

omit [ConsensusAssump] [TroConfig] in
theorem le_maxAct {s : (Net f).State} {n : ℕ} (hn : n ∈ honestSet) :
    (dnode f s n).actRound ≤ maxAct f s :=
  le_foldr_max 0 (List.mem_map.2 ⟨n, hn, rfl⟩)

omit [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusNodeAssump]
  [ConsensusCommittee] [ConsensusAssump] [AsksConfig] [TroConfig] [StandardConfig f] in
theorem foldr_max_cases : ∀ l : List ℕ, l.foldr max 0 = 0 ∨ l.foldr max 0 ∈ l
  | [] => .inl rfl
  | a :: l => by
    simp only [List.foldr_cons, List.mem_cons]
    rcases Nat.le_total a (l.foldr max 0) with h | h
    · rw [max_eq_right h]
      rcases foldr_max_cases l with h' | h'
      · exact .inl h'
      · exact .inr (.inr h')
    · rw [max_eq_left h]
      exact .inr (.inl rfl)

omit [TroConfig] [ConsensusAssump] in
theorem maxAct_cases (s : (Net f).State) :
    maxAct f s = 0 ∨ ∃ n ∈ honestSet, (dnode f s n).actRound = maxAct f s := by
  rcases foldr_max_cases (honestSet.map fun n => (dnode f s n).actRound) with h | h
  · exact .inl h
  · obtain ⟨n, hn, e⟩ := List.mem_map.1 h
    exact .inr ⟨n, hn, e⟩

/-- The time of the progress of the current round. -/
def progressDelay (bigStep smallStep voteDelay : ℕ) : ℕ :=
  cuDelay bigStep smallStep voteDelay + rsDelay bigStep smallStep voteDelay

include RT hRT in
/-- Within `progressDelay`, some honest node commits or the current round increases. -/
theorem stage_progress (hcore : coreSize = 2 * f + 1)
    (hfair : FairNetworkTrace (Net f) m bigStep smallStep)
    (hsim : Always m (MvaImplWithRBC.SimOK (J := ((impl f).troX f).withIcg IndexCoverGather.impl)))
    {mX : ℕ → List (Dist ((impl f).troX f).State)}
    (sgtX : SegmentTrace ((impl f).troX f).probSem mX)
    (hrefX : SgtRefinement m mX MvaImplWithRbcIcg.RelX)
    (hrecons : ∀ q, IsQuorum q → IsReconsQuorum q)
    {voteDelay : ℕ} (hmva : BoundedEventual m (MvaSpread f) voteDelay) :
    BoundedEventual m (fun s s' => AllProp f s → Goal f (maxAct f s) s')
      (progressDelay bigStep smallStep voteDelay) := by
  have hrs0 := be_pad RT hfair (cuDelay bigStep smallStep voteDelay)
    (bounded_eventual_imp hfair.sgt (B := fun s s' => (AllProp f s ∧ maxAct f s = 0) →
        Goal f (maxAct f s) s')
      (fun s s' _ _ h ⟨hp, h0⟩ => by
        rw [h0]
        exact h hp fun n hn1 hn2 => ⟨Nat.zero_le _, fun ρ h => absurd h (by omega),
          fun ρ h => absurd h (by omega)⟩)
      (stage_rs RT hRT hcore hfair hsim sgtX hrefX hrecons hmva 0))
  have hfast := be_pad RT hfair (progressDelay bigStep smallStep voteDelay - smallStep)
    (bounded_eventual_imp hfair.sgt (B := fun s s' => (∃ k, k ∈ participants ∧
        nodeIsByz k = false ∧ maxAct f s + 1 ≤ (dnode f s k).troMaxRound) →
        Goal f (maxAct f s) s')
      (fun s s' _ _ h ⟨k, hk1, hk2, hk⟩ => .inr ⟨k, hk1, hk2, h k _ hk1 hk2 hk⟩)
      (phase_fast RT hfair))
  have hcu := be_forall (fun ρ => bounded_eventual_imp hfair.sgt
    (B := fun s s' => (AllProp f s ∧ maxAct f s = ρ + 1 ∧ ∃ k, k ∈ participants ∧
      nodeIsByz k = false ∧ (dnode f s k).troOutputs.lookup ρ ≠ none) → Goal f (maxAct f s) s')
    (fun s s' _ _ h ⟨hp, hm, hk⟩ => by rw [hm]; exact h hp hk)
    (stage_cu RT hRT hcore hfair hsim sgtX hrefX hrecons hmva ρ))
  have hle : smallStep ≤ progressDelay bigStep smallStep voteDelay := by
    unfold progressDelay rsDelay
    omega
  have e1 : rsDelay bigStep smallStep voteDelay + cuDelay bigStep smallStep voteDelay =
      progressDelay bigStep smallStep voteDelay := by
    unfold progressDelay
    ring
  rw [e1] at hrs0
  rw [Nat.add_sub_cancel' hle] at hfast
  refine bounded_eventual_imp hfair.sgt ?_ (be_and (be_and hrs0 hfast) hcu)
  rintro s s' hv - ⟨⟨h0, hf⟩, hc⟩ hp
  rcases maxAct_cases s with hm | ⟨a, ha, hma⟩
  · exact h0 ⟨hp, hm⟩
  obtain ⟨ha1, ha2⟩ := MvaImplWithRbcIcg.mem_honestSet ha
  rcases dnode_just RT hv ha2 with hz | ⟨k, hk1, hk2, hk, hout⟩
  · exact h0 ⟨hp, by omega⟩
  · rw [hma] at hk
    by_cases hlt : maxAct f s + 1 ≤ (dnode f s k).troMaxRound
    · exact hf ⟨k, hk1, hk2, hlt⟩
    · rcases Nat.eq_zero_or_pos (maxAct f s) with hm0 | hpos
      · exact h0 ⟨hp, hm0⟩
      · obtain ⟨ρ, hρ⟩ : ∃ ρ, maxAct f s = ρ + 1 := ⟨maxAct f s - 1, by omega⟩
        have hT : (dnode f s k).troMaxRound - 1 = ρ := by omega
        rw [hT] at hout
        exact hc ρ ⟨hp, hρ, k, hk1, hk2, hout⟩

/-- The time bound of the progress theorem. -/
def dasProgressDelay (bigStep smallStep voteDelay : ℕ) : ℕ :=
  progressDelay bigStep smallStep voteDelay + termDelay bigStep smallStep voteDelay

include RT hRT in
/-- Progress of Das, on the fair network trace: within `dasProgressDelay`, some honest node returns,
or the current round increases. -/
theorem das_progress_net (hcore : coreSize = 2 * f + 1)
    (hfair : FairNetworkTrace (Net f) m bigStep smallStep)
    (hsim : Always m (MvaImplWithRBC.SimOK (J := ((impl f).troX f).withIcg IndexCoverGather.impl)))
    {mX : ℕ → List (Dist ((impl f).troX f).State)}
    (sgtX : SegmentTrace ((impl f).troX f).probSem mX)
    (hrefX : SgtRefinement m mX MvaImplWithRbcIcg.RelX)
    (hrecons : ∀ q, IsQuorum q → IsReconsQuorum q)
    {voteDelay : ℕ} (hmva : BoundedEventual m (MvaSpread f) voteDelay) :
    BoundedEventual m (fun s s' => AllProp f s →
      (∃ n, n ∈ participants ∧ nodeIsByz n = false ∧ (dnode f s' n).returned = true) ∨
        maxAct f s < maxAct f s')
      (dasProgressDelay bigStep smallStep voteDelay) := by
  refine bounded_eventual_bounded_eventual hfair.sgt ?_
    (stage_progress RT hRT hcore hfair hsim sgtX hrefX hrecons hmva)
    (phase_term RT hfair hsim hmva)
  intro s s1 s2 hv hr1 hr2 hA hB hp
  rcases hA hp with hc | ⟨n, hn1, hn2, hn⟩
  · obtain ⟨j, hj⟩ := honest_set_nonempty
    obtain ⟨hj1, hj2⟩ := MvaImplWithRbcIcg.mem_honestSet hj
    exact .inl ⟨j, hj1, hj2, hB (hp.reach RT hv hr1) hc j hj1 hj2⟩
  · refine .inr (lt_of_lt_of_le (Nat.lt_of_succ_le hn) ?_)
    refine le_trans (dnode_mono RT (valid_reach_valid hv hr1) hr2 n).2.2.2.1 (le_maxAct ?_)
    exact (honest_set_correct n).2 ⟨hn1, (node_is_byz_false n).1 hn2⟩

end Progress

/-! ### Progress of Das -/

section Main

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusNodeAssump]
  [ConsensusCommittee] [ConsensusAssump] [AsksConfig] [TroConfig] {f : ℕ} [StandardConfig f]

variable (f) in
/-- The largest round that an honest node has activated. -/
def maxActJ (st : (impl f).State) : ℕ :=
  (honestSet.map fun n => ((impl f).node st n).actRound).foldr max 0

variable (f) in
/-- The current round: the first round that no honest node has activated. An honest node has
activated the rounds `r ≤ actRound`, so this is `maxActJ + 1`. -/
def curRound (st : (impl f).State) : ℕ := maxActJ f st + 1

variable (f) in
/-- The propagation of the valid votes and proposals of MVA, at the level of Das: a value validated
or proposed by an honest node is validated by every honest node. -/
def MvaSpreadJ (st st' : (impl f).State) : Prop :=
  ∀ h n v, h ∈ participants → nodeIsByz h = false → n ∈ participants → nodeIsByz n = false →
    (v ∈ ((impl f).node st h).validVotes ∨ ((impl f).node st h).proposal = some v) →
    v ∈ ((impl f).node st' n).validVotes

/-- Progress of Das. Let `mJ` be a segmented trace of `Das.impl f`, refined by a segmented trace
`mX`
of its implementation with one round of Das et al. as TRO, itself refined by a segmented trace `mW`
of the implementation of ICG, itself refined by a fair network trace `m` of the implementation with
Bracha's algorithm. Assume that the values validated or proposed by honest nodes are validated by
every honest node within `voteDelay`. If every honest node has proposed, then within
`dasProgressDelay bigStep smallStep voteDelay`, some honest node returns, or the current round
increases. -/
theorem das_progress (RT : TroRefinement (DasRound.impl f))
    (hRT : ∀ st stTro, RT.refine st stTro → DasRound.DasRoundRefineTro f st stTro)
    (hcore : coreSize = 2 * f + 1) (hrecons : ∀ q, IsQuorum q → IsReconsQuorum q)
    {m : ℕ → List (Dist (Net f).State)} {bigStep smallStep : ℕ}
    (hfair : FairNetworkTrace (Net f) m bigStep smallStep)
    {mW : ℕ → List (Dist (((impl f).troX f).withIcg IndexCoverGather.impl).State)}
    (sgtW : SegmentTrace (((impl f).troX f).withIcg IndexCoverGather.impl).probSem mW)
    (hrefW : SgtRefinement m mW MvaImplWithRBC.Sim)
    {mX : ℕ → List (Dist ((impl f).troX f).State)}
    (sgtX : SegmentTrace ((impl f).troX f).probSem mX)
    (hrefX : SgtRefinement mW mX fun sW sX =>
      ∃ σ, MvaImplWithRbcIcg.IcgSim (J := (impl f).troX f) IndexCoverGather.refinement sW sX σ)
    {mJ : ℕ → List (Dist (impl f).State)} (sgtJ : SegmentTrace (impl f).probSem mJ)
    (hrefJ : SgtRefinement mX mJ fun sX sJ => ∃ σ, TroSim RT sX sJ σ)
    {voteDelay : ℕ} (hmva : BoundedEventual mJ (MvaSpreadJ f) voteDelay) :
    BoundedEventual mJ (fun st st' =>
      (∀ n, n ∈ participants → nodeIsByz n = false → ((impl f).node st n).proposal ≠ none) →
      (∃ n, n ∈ participants ∧ nodeIsByz n = false ∧ ((impl f).node st' n).returned = true) ∨
        curRound f st < curRound f st')
      (dasProgressDelay bigStep smallStep voteDelay) := by
  have hrefX' : SgtRefinement m mX fun s sX =>
      MvaImplWithRbcIcg.RelX s sX ∧ ((impl f).troX f).sem.ValidState sX :=
    sgt_refinement_trans hfair.sgt sgtW sgtX hrefW hrefX
      fun _ st' _ _ _ hv'' h1 h2 => ⟨⟨st', h1, h2⟩, hv''⟩
  have href : SgtRefinement m mJ (RelT f RT) :=
    sgt_refinement_trans hfair.sgt sgtX sgtJ hrefX' hrefJ
      fun _ sX _ _ _ hvJ h1 ⟨σ, h2⟩ => ⟨sX, σ, h1.1, h1.2, hvJ, h2⟩
  have hrefX0 : SgtRefinement m mX MvaImplWithRbcIcg.RelX :=
    sgt_refinement_trans hfair.sgt sgtW sgtX hrefW hrefX fun _ st' _ _ _ _ h1 h2 => ⟨st', h1, h2⟩
  -- the propagation of valid votes, on the fair network trace
  have hmva' : BoundedEventual m (MvaSpread f) voteDelay := by
    refine bounded_eventual_refine sgtJ hfair.sgt (sgt_refinement_sym.1 href) ?_ hmva
    intro sJ sJ' s s' _ _ hA _ _ ⟨sX, σ, hc⟩ ⟨sX', σ', hc'⟩ h n v hh1 hh2 hn1 hn2 hv
    rw [chain_dnode hc] at hv
    rw [chain_dnode hc']
    exact hA h n v hh1 hh2 hn1 hn2 hv
  refine bounded_eventual_refine hfair.sgt sgtJ href ?_
    (das_progress_net RT hRT hcore hfair (always_of_sgt_refinement hrefW) sgtX hrefX0 hrecons
      hmva')
  intro s s' sJ sJ' _ _ hA _ _ ⟨sX, σ, hc⟩ ⟨sX', σ', hc'⟩ hp
  have e : ∀ {s : (Net f).State} {sX : ((impl f).troX f).State} {sJ : (impl f).State}
      {σ : TroId → (DasRound.impl f).State}, Chain f RT s sX sJ σ → maxAct f s = maxActJ f sJ :=
    fun hc => by
      unfold maxAct maxActJ
      congr 2
      funext n
      rw [chain_dnode hc]
  rcases hA (fun n hn1 hn2 => by rw [chain_dnode hc]; exact hp n hn1 hn2) with
    ⟨n, hn1, hn2, hr⟩ | hlt
  · exact .inl ⟨n, hn1, hn2, by rw [← chain_dnode hc']; exact hr⟩
  · refine .inr ?_
    unfold curRound
    rw [← e hc, ← e hc']
    omega

end Main

end Das
