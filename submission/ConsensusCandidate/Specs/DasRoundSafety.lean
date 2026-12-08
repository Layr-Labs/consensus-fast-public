import ConsensusCandidate.Specs.DasRound

/-!
# Invariants of one Das et al. round

Port of `specs/das/DasRound.v`, lines 658--922 (section `DasRoundProps`).

Differences from the Rocq development:
* Rocq's numeric ASKS and RBC identifiers are represented by `dealId` and `rbcId`, whose
  generalized Lean identifiers carry the empty tag.
* Rocq typed RBC input `(ConsensusVal × List ℕ)` is exposed through `rbcValue`, which decodes
  the raw byte-valued RBC input. `RbcDelivered` additionally requires both raw delivery and a
  successful typed decode. Thus a malformed adversarial payload remains present in the raw RBC
  semantics, but is not visible as a typed delivery and does not update a round node.
* `Finmap.lookup` replaces Rocq's nested finite-map lookup operations.
-/

open Semantics
open scoped Byzantine

namespace DasRound

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [AsksConfig]
  [Byzantine.ConsensusCommittee] [Byzantine.ConsensusNodeAssump]

variable (f : ℕ) [Byzantine.StandardConfig f]

/-- Typed view of a round node, exposing the implementation's concrete node state. -/
abbrev nodeAt (f : ℕ) [Byzantine.StandardConfig f] (st : (DasRound.impl f).State)
    (nid : ℕ) : Node := (DasRound.impl f).node st nid
/-- Typed view of the byte-valued RBC input for a round proposer. -/
def rbcValue (st : RbcState) (proposer : ℕ) : Option (ConsensusVal × List ℕ) :=
  (st.valueOf (rbcId proposer)).bind decodeRbcValue

/-- A raw RBC delivery that also has a well-formed round payload. -/
def RbcDelivered (st : RbcState) (nid proposer : ℕ) : Prop :=
  (nid, rbcId proposer) ∈ st.delivs ∧ rbcValue st proposer ≠ none

theorem rbcValue_eq_some {st : RbcState} {proposer : ℕ}
    {p : ConsensusVal × List ℕ} :
    rbcValue st proposer = some p ↔
      ∃ payload, st.valueOf (rbcId proposer) = some payload ∧
        decodeRbcValue payload = some p :=
  Option.bind_eq_some_iff

@[simp] private theorem valueOf_deliver (st : RbcState) (actor : ℕ)
    (i j : RbcId) : (st.deliver actor i).valueOf j = st.valueOf j := rfl

@[simp] private theorem delivs_deliver (st : RbcState) (actor : ℕ) (i : RbcId) :
    (st.deliver actor i).delivs = (actor, i) :: st.delivs := rfl

@[simp] theorem rbcValue_deliver (st : RbcState) (nid : ℕ) (i : RbcId)
    (proposer : ℕ) :
    rbcValue (st.deliver nid i) proposer = rbcValue st proposer := rfl

theorem rbcValue_mono {st st' : RbcState} (hreach : rbcSem.Reachable st st') :
    ∀ proposer p, rbcValue st proposer = some p →
      rbcValue st' proposer = some p := by
  intro proposer p hp
  obtain ⟨payload, hraw, hdecode⟩ := rbcValue_eq_some.1 hp
  exact rbcValue_eq_some.2
    ⟨payload, rbc_input_mono hreach _ _ hraw, hdecode⟩

theorem RbcDelivered_iff (st : RbcState) (nid proposer : ℕ) :
    RbcDelivered st nid proposer ↔
      (nid, rbcId proposer) ∈ st.delivs ∧
        ∃ p, rbcValue st proposer = some p := by
  simp [RbcDelivered, Option.ne_none_iff_exists']

@[simp] theorem nodeAt_setNode (st : (DasRound.impl f).State) (actor : ℕ) (s : Node)
    (nid : ℕ) :
    nodeAt f ((DasRound.impl f).setNode st actor s) nid =
      if nid = actor then s else nodeAt f st nid := by
  exact (DasRound.impl f).node_setNode st actor s nid
@[simp] private theorem nodeAt_init (nid : ℕ) :
    nodeAt f ((DasRound.impl f).init) nid = Node.init := by
  simp only [nodeAt, TroImpl.init, TroImpl.node]
  rw [Finmap.lookup_empty]
  rfl

@[simp] private theorem outputs_voteAll (st : IcgInst) (nid : ℕ) (reqs : List ℕ) :
    (st.voteAll nid reqs).outputs = st.outputs := by
  induction reqs generalizing st with
  | nil => rfl
  | cons proposer reqs ih =>
    simp only [IcgInst.voteAll, List.foldl_cons]
    split
    · change (IcgInst.voteAll nid reqs (st.addValidVote nid proposer)).outputs = st.outputs
      rw [ih]
      rfl
    · exact ih st

private theorem asksHandleDelivDeal_icgOutput (s : Node) (d : DealId) (actor : ℕ) :
    ((DasRound.impl f).asksHandleDelivDeal actor d s).icgOutput = s.icgOutput := by
  change (if d.2 = [] then s.recvDeal d.1 else s).icgOutput = s.icgOutput
  split <;> rfl

private theorem asksHandleDelivEval_icgOutput (s : Node) (e : EvalId)
    (value actor : ℕ) :
    ((DasRound.impl f).asksHandleDelivEval actor e value s).icgOutput = s.icgOutput := by
  change
    (if e.1.2 = [] then
      match Serialize.decodeNat e.2 with
      | some (index, []) => s.recvHash e.1.1 index value
      | _ => s
    else s).icgOutput = s.icgOutput
  by_cases ht : e.1.2 = []
  · rw [ite_eq_left ht]
    cases hd : Serialize.decodeNat e.2 with
    | none => rfl
    | some p =>
      obtain ⟨index, rest⟩ := p
      cases rest <;> rfl
  · rw [ite_eq_right ht]

private theorem rbcHandleDeliver_icgOutput (s : Node) (i : RbcId)
    (payload : ByteString) (actor : ℕ) :
    ((DasRound.impl f).rbcHandleDeliver actor i payload s).icgOutput = s.icgOutput := by
  change
    (if i.2 = [] then
      match decodeRbcValue payload with
      | some (v, deals) => s.recvRbc i.1 v deals
      | none => s
    else s).icgOutput = s.icgOutput
  by_cases ht : i.2 = []
  · rw [ite_eq_left ht]
    cases decodeRbcValue payload <;> rfl
  · rw [ite_eq_right ht]

@[simp] private theorem nodeAt_doAsksDelivDeal_icgOutput
    (st : (DasRound.impl f).State) (actor : ℕ) (d : DealId) (nid : ℕ) :
    (nodeAt f ((DasRound.impl f).doAsksDelivDeal actor d st) nid).icgOutput =
      (nodeAt f st nid).icgOutput := by
  by_cases hn : nid = actor
  · subst nid
    simpa [nodeAt, TroImpl.doAsksDelivDeal, TroImpl.updateNode,
      TroImpl.setNode, TroImpl.node, Finmap.lookup_insert] using
        asksHandleDelivDeal_icgOutput f (nodeAt f st actor) d actor
  · simp [nodeAt, TroImpl.doAsksDelivDeal, TroImpl.updateNode,
      TroImpl.setNode, TroImpl.node, Finmap.lookup_insert_of_ne _ hn]

@[simp] private theorem nodeAt_doAsksDelivEval_icgOutput
    (st : (DasRound.impl f).State) (actor : ℕ) (e : EvalId) (value nid : ℕ) :
    (nodeAt f ((DasRound.impl f).doAsksDelivEval actor e value st) nid).icgOutput =
      (nodeAt f st nid).icgOutput := by
  by_cases hn : nid = actor
  · subst nid
    simpa [nodeAt, TroImpl.doAsksDelivEval, TroImpl.updateNode,
      TroImpl.setNode, TroImpl.node, Finmap.lookup_insert] using
        asksHandleDelivEval_icgOutput f (nodeAt f st actor) e value actor
  · simp [nodeAt, TroImpl.doAsksDelivEval, TroImpl.updateNode,
      TroImpl.setNode, TroImpl.node, Finmap.lookup_insert_of_ne _ hn]

@[simp] private theorem nodeAt_doRbcDeliver_icgOutput
    (st : (DasRound.impl f).State) (actor : ℕ) (i : RbcId)
    (payload : ByteString) (nid : ℕ) :
    (nodeAt f ((DasRound.impl f).doRbcDeliver actor i payload st) nid).icgOutput =
      (nodeAt f st nid).icgOutput := by
  by_cases hn : nid = actor
  · subst nid
    simpa [nodeAt, TroImpl.doRbcDeliver, TroImpl.updateNode,
      TroImpl.setNode, TroImpl.node, Finmap.lookup_insert] using
        rbcHandleDeliver_icgOutput f (nodeAt f st actor) i payload actor
  · simp [nodeAt, TroImpl.doRbcDeliver, TroImpl.updateNode,
      TroImpl.setNode, TroImpl.node, Finmap.lookup_insert_of_ne _ hn]
@[simp] private theorem nodeAt_replaceAsks (st : (DasRound.impl f).State)
    (asks : AsksState) (nid : ℕ) :
    nodeAt f {st with asks := asks} nid = nodeAt f st nid := rfl

@[simp] private theorem nodeAt_replaceRbc (st : (DasRound.impl f).State)
    (rbc : RbcState) (nid : ℕ) :
    nodeAt f {st with rbc := rbc} nid = nodeAt f st nid := rfl

@[simp] private theorem nodeAt_replaceIcg (st : (DasRound.impl f).State)
    (icg : IcgInst) (nid : ℕ) :
    nodeAt f {st with icg := icg} nid = nodeAt f st nid := rfl

@[simp] private theorem deals_activateAll (st : AsksState) (nid : ℕ)
    (ds : List DealId) :
    (st.activateAll nid ds).deals = st.deals := by
  induction ds generalizing st with
  | nil => rfl
  | cons d ds ih =>
    simp only [AsksState.activateAll, List.foldl_cons]
    change (AsksState.activateAll nid ds (st.activate nid d)).deals = st.deals
    rw [ih]
    rfl

@[simp] private theorem deals_reconstructAll (st : AsksState) (nid : ℕ)
    (ds : List DealId) :
    (st.reconstructAll nid ds).deals = st.deals := by
  induction ds generalizing st with
  | nil => rfl
  | cons d ds ih =>
    simp only [AsksState.reconstructAll, List.foldl_cons]
    split
    · change (AsksState.reconstructAll nid ds (st.reconstruct nid d)).deals = st.deals
      rw [ih]
      rfl
    · exact ih st

@[simp] private theorem deals_callEvalAll (st : AsksState) (nid : ℕ)
    (es : List EvalId) :
    (st.callEvalAll nid es).deals = st.deals := by
  induction es generalizing st with
  | nil => rfl
  | cons e es ih =>
    simp only [AsksState.callEvalAll, List.foldl_cons]
    split
    · change (AsksState.callEvalAll nid es (st.callEval nid e)).deals = st.deals
      rw [ih]
      rfl
    · exact ih st
@[simp] private theorem delivDeals_activateAll (st : AsksState) (nid : ℕ)
    (ds : List DealId) :
    (st.activateAll nid ds).delivDeals = st.delivDeals := by
  induction ds generalizing st with
  | nil => rfl
  | cons d ds ih =>
    simp only [AsksState.activateAll, List.foldl_cons]
    change (AsksState.activateAll nid ds (st.activate nid d)).delivDeals = st.delivDeals
    rw [ih]
    rfl

@[simp] private theorem delivDeals_dealAll (st : AsksState) (nid : ℕ)
    (tags : List ByteString) :
    (st.dealAll nid tags).delivDeals = st.delivDeals := by
  induction tags generalizing st with
  | nil => rfl
  | cons tag tags ih =>
    simp only [AsksState.dealAll, List.foldl_cons]
    split
    · change (AsksState.dealAll nid tags (st.deal (nid, tag))).delivDeals = st.delivDeals
      rw [ih]
      rfl
    · exact ih st

@[simp] private theorem delivDeals_reconstructAll (st : AsksState) (nid : ℕ)
    (ds : List DealId) :
    (st.reconstructAll nid ds).delivDeals = st.delivDeals := by
  induction ds generalizing st with
  | nil => rfl
  | cons d ds ih =>
    simp only [AsksState.reconstructAll, List.foldl_cons]
    split
    · change (AsksState.reconstructAll nid ds (st.reconstruct nid d)).delivDeals = st.delivDeals
      rw [ih]
      rfl
    · exact ih st

@[simp] private theorem delivDeals_callEvalAll (st : AsksState) (nid : ℕ)
    (es : List EvalId) :
    (st.callEvalAll nid es).delivDeals = st.delivDeals := by
  induction es generalizing st with
  | nil => rfl
  | cons e es ih =>
    simp only [AsksState.callEvalAll, List.foldl_cons]
    split
    · change (AsksState.callEvalAll nid es (st.callEval nid e)).delivDeals = st.delivDeals
      rw [ih]
      rfl
    · exact ih st

private theorem asksHandleDelivEval_dealSet (s : Node) (e : EvalId)
    (value actor : ℕ) :
    ((DasRound.impl f).asksHandleDelivEval actor e value s).dealSet = s.dealSet := by
  change
    (if e.1.2 = [] then
      match Serialize.decodeNat e.2 with
      | some (index, []) => s.recvHash e.1.1 index value
      | _ => s
    else s).dealSet = s.dealSet
  by_cases ht : e.1.2 = []
  · rw [ite_eq_left ht]
    cases hd : Serialize.decodeNat e.2 with
    | none => rfl
    | some p =>
      obtain ⟨index, rest⟩ := p
      cases rest <;> rfl
  · rw [ite_eq_right ht]

private theorem rbcHandleDeliver_dealSet (s : Node) (i : RbcId)
    (payload : ByteString) (actor : ℕ) :
    ((DasRound.impl f).rbcHandleDeliver actor i payload s).dealSet = s.dealSet := by
  change
    (if i.2 = [] then
      match decodeRbcValue payload with
      | some (v, deals) => s.recvRbc i.1 v deals
      | none => s
    else s).dealSet = s.dealSet
  by_cases ht : i.2 = []
  · rw [ite_eq_left ht]
    cases decodeRbcValue payload <;> rfl
  · rw [ite_eq_right ht]

@[simp] private theorem nodeAt_doAsksDelivEval_dealSet
    (st : (DasRound.impl f).State) (actor : ℕ) (e : EvalId) (value nid : ℕ) :
    (nodeAt f ((DasRound.impl f).doAsksDelivEval actor e value st) nid).dealSet =
      (nodeAt f st nid).dealSet := by
  by_cases hn : nid = actor
  · subst nid
    simpa [nodeAt, TroImpl.doAsksDelivEval, TroImpl.updateNode,
      TroImpl.setNode, TroImpl.node, Finmap.lookup_insert] using
        asksHandleDelivEval_dealSet f (nodeAt f st actor) e value actor
  · simp [nodeAt, TroImpl.doAsksDelivEval, TroImpl.updateNode,
      TroImpl.setNode, TroImpl.node, Finmap.lookup_insert_of_ne _ hn]

@[simp] private theorem nodeAt_doRbcDeliver_dealSet
    (st : (DasRound.impl f).State) (actor : ℕ) (i : RbcId)
    (payload : ByteString) (nid : ℕ) :
    (nodeAt f ((DasRound.impl f).doRbcDeliver actor i payload st) nid).dealSet =
      (nodeAt f st nid).dealSet := by
  by_cases hn : nid = actor
  · subst nid
    simpa [nodeAt, TroImpl.doRbcDeliver, TroImpl.updateNode,
      TroImpl.setNode, TroImpl.node, Finmap.lookup_insert] using
        rbcHandleDeliver_dealSet f (nodeAt f st actor) i payload actor
  · simp [nodeAt, TroImpl.doRbcDeliver, TroImpl.updateNode,
      TroImpl.setNode, TroImpl.node, Finmap.lookup_insert_of_ne _ hn]

@[simp] theorem nodeAt_doAddValidVote (st : (DasRound.impl f).State) (actor : ℕ)
    (v : ConsensusVal) (nid : ℕ) :
    nodeAt f ((DasRound.impl f).doAddValidVote actor v st) nid =
      if nid = actor then (nodeAt f st actor).addValidVote v else nodeAt f st nid := by
  rw [TroImpl.doAddValidVote, TroImpl.updateNode]
  change nodeAt f ((DasRound.impl f).setNode st actor ((nodeAt f st actor).addValidVote v)) nid = _
  rw [nodeAt_setNode]

@[simp] theorem nodeAt_doPropose (st : (DasRound.impl f).State) (actor : ℕ)
    (v : ConsensusVal) (nid : ℕ) :
    nodeAt f ((DasRound.impl f).doPropose actor v st) nid =
      if nid = actor then (nodeAt f st actor).propose v else nodeAt f st nid := by
  rw [TroImpl.doPropose, TroImpl.updateNode]
  change nodeAt f ((DasRound.impl f).setNode st actor ((nodeAt f st actor).propose v)) nid = _
  rw [nodeAt_setNode]

@[simp] theorem nodeAt_doDeliver (st : (DasRound.impl f).State) (actor nid : ℕ) :
    nodeAt f ((DasRound.impl f).doDeliver actor st) nid =
      if nid = actor then (nodeAt f st actor).markReturned else nodeAt f st nid := by
  rw [TroImpl.doDeliver, TroImpl.updateNode]
  change nodeAt f ((DasRound.impl f).setNode st actor ((nodeAt f st actor).markReturned)) nid = _
  rw [nodeAt_setNode]

private theorem nodeAt_doAsksActivate_eq (st : (DasRound.impl f).State)
    (actor nid : ℕ) :
    nodeAt f ((DasRound.impl f).doAsksActivate actor st) nid =
      if nid = actor then
        if (nodeAt f st actor).asksActSent then nodeAt f st actor
        else { nodeAt f st actor with asksActSent := true }
      else nodeAt f st nid := by
  change (DasRound.impl f).node ((DasRound.impl f).doAsksActivate actor st) nid = _
  rw [TroImpl.node_doAsksActivate]
  by_cases h : nid = actor
  · subst h
    simp only [↓reduceIte]
    change (if (nodeAt f st nid).asksActSent then (nodeAt f st nid, _)
      else ({ nodeAt f st nid with asksActSent := true }, _)).1 = _
    split_ifs <;> rfl
  · simp only [h, ↓reduceIte]

@[simp] private theorem nodeAt_doAsksActivate_validVotes (st : (DasRound.impl f).State)
    (actor nid : ℕ) :
    (nodeAt f ((DasRound.impl f).doAsksActivate actor st) nid).validVotes =
      (nodeAt f st nid).validVotes := by
  rw [nodeAt_doAsksActivate_eq]; split_ifs <;> subst_vars <;> rfl

@[simp] private theorem nodeAt_doAsksActivate_proposal (st : (DasRound.impl f).State)
    (actor nid : ℕ) :
    (nodeAt f ((DasRound.impl f).doAsksActivate actor st) nid).proposal =
      (nodeAt f st nid).proposal := by
  rw [nodeAt_doAsksActivate_eq]; split_ifs <;> subst_vars <;> rfl

@[simp] private theorem nodeAt_doAsksActivate_dealSet (st : (DasRound.impl f).State)
    (actor nid : ℕ) :
    (nodeAt f ((DasRound.impl f).doAsksActivate actor st) nid).dealSet =
      (nodeAt f st nid).dealSet := by
  rw [nodeAt_doAsksActivate_eq]; split_ifs <;> subst_vars <;> rfl

@[simp] private theorem nodeAt_doAsksActivate_evalSet (st : (DasRound.impl f).State)
    (actor nid : ℕ) :
    (nodeAt f ((DasRound.impl f).doAsksActivate actor st) nid).evalSet =
      (nodeAt f st nid).evalSet := by
  rw [nodeAt_doAsksActivate_eq]; split_ifs <;> subst_vars <;> rfl

@[simp] private theorem nodeAt_doAsksActivate_rbcOutputs (st : (DasRound.impl f).State)
    (actor nid : ℕ) :
    (nodeAt f ((DasRound.impl f).doAsksActivate actor st) nid).rbcOutputs =
      (nodeAt f st nid).rbcOutputs := by
  rw [nodeAt_doAsksActivate_eq]; split_ifs <;> subst_vars <;> rfl

@[simp] private theorem nodeAt_doAsksActivate_icgOutput (st : (DasRound.impl f).State)
    (actor nid : ℕ) :
    (nodeAt f ((DasRound.impl f).doAsksActivate actor st) nid).icgOutput =
      (nodeAt f st nid).icgOutput := by
  rw [nodeAt_doAsksActivate_eq]; split_ifs <;> subst_vars <;> rfl

@[simp] private theorem nodeAt_doAsksActivate_returned (st : (DasRound.impl f).State)
    (actor nid : ℕ) :
    (nodeAt f ((DasRound.impl f).doAsksActivate actor st) nid).returned =
      (nodeAt f st nid).returned := by
  rw [nodeAt_doAsksActivate_eq]; split_ifs <;> subst_vars <;> rfl

@[simp] private theorem nodeAt_doAsksActivate_dealSent (st : (DasRound.impl f).State)
    (actor nid : ℕ) :
    (nodeAt f ((DasRound.impl f).doAsksActivate actor st) nid).dealSent =
      (nodeAt f st nid).dealSent := by
  rw [nodeAt_doAsksActivate_eq]; split_ifs <;> subst_vars <;> rfl

@[simp] private theorem nodeAt_doLocalStep (st : (DasRound.impl f).State)
    (actor nid : ℕ) :
    nodeAt f ((DasRound.impl f).doLocalStep actor st) nid = nodeAt f st nid := by
  rw [TroImpl.doLocalStep, TroImpl.updateNode]
  change nodeAt f ((DasRound.impl f).setNode st actor (nodeAt f st actor)) nid = _
  rw [nodeAt_setNode]
  split <;> simp_all

private theorem nodeAt_doAsksDeal_eq (st : (DasRound.impl f).State)
    (actor nid : ℕ) :
    nodeAt f ((DasRound.impl f).doAsksDeal actor st) nid =
      if nid = actor then
        if (nodeAt f st actor).proposal.isSome && (nodeAt f st actor).asksActSent &&
            !(nodeAt f st actor).dealSent then
          { nodeAt f st actor with dealSent := true }
        else nodeAt f st actor
      else nodeAt f st nid := by
  change (DasRound.impl f).node ((DasRound.impl f).doAsksDeal actor st) nid = _
  rw [TroImpl.node_doAsksDeal]
  by_cases h : nid = actor
  · subst h
    simp only [↓reduceIte]
    change (if (nodeAt f st nid).proposal.isSome && (nodeAt f st nid).asksActSent &&
        !(nodeAt f st nid).dealSent then ({ nodeAt f st nid with dealSent := true }, _)
      else (nodeAt f st nid, _)).1 = _
    split_ifs <;> rfl
  · simp only [h, ↓reduceIte]

@[simp] private theorem nodeAt_doAsksDeal_validVotes (st : (DasRound.impl f).State)
    (actor nid : ℕ) :
    (nodeAt f ((DasRound.impl f).doAsksDeal actor st) nid).validVotes =
      (nodeAt f st nid).validVotes := by
  rw [nodeAt_doAsksDeal_eq]; split_ifs <;> subst_vars <;> rfl

@[simp] private theorem nodeAt_doAsksDeal_proposal (st : (DasRound.impl f).State)
    (actor nid : ℕ) :
    (nodeAt f ((DasRound.impl f).doAsksDeal actor st) nid).proposal =
      (nodeAt f st nid).proposal := by
  rw [nodeAt_doAsksDeal_eq]; split_ifs <;> subst_vars <;> rfl

@[simp] private theorem nodeAt_doAsksDeal_dealSet (st : (DasRound.impl f).State)
    (actor nid : ℕ) :
    (nodeAt f ((DasRound.impl f).doAsksDeal actor st) nid).dealSet =
      (nodeAt f st nid).dealSet := by
  rw [nodeAt_doAsksDeal_eq]; split_ifs <;> subst_vars <;> rfl

@[simp] private theorem nodeAt_doAsksDeal_evalSet (st : (DasRound.impl f).State)
    (actor nid : ℕ) :
    (nodeAt f ((DasRound.impl f).doAsksDeal actor st) nid).evalSet =
      (nodeAt f st nid).evalSet := by
  rw [nodeAt_doAsksDeal_eq]; split_ifs <;> subst_vars <;> rfl

@[simp] private theorem nodeAt_doAsksDeal_rbcOutputs (st : (DasRound.impl f).State)
    (actor nid : ℕ) :
    (nodeAt f ((DasRound.impl f).doAsksDeal actor st) nid).rbcOutputs =
      (nodeAt f st nid).rbcOutputs := by
  rw [nodeAt_doAsksDeal_eq]; split_ifs <;> subst_vars <;> rfl

@[simp] private theorem nodeAt_doAsksDeal_icgOutput (st : (DasRound.impl f).State)
    (actor nid : ℕ) :
    (nodeAt f ((DasRound.impl f).doAsksDeal actor st) nid).icgOutput =
      (nodeAt f st nid).icgOutput := by
  rw [nodeAt_doAsksDeal_eq]; split_ifs <;> subst_vars <;> rfl

@[simp] private theorem nodeAt_doAsksDeal_returned (st : (DasRound.impl f).State)
    (actor nid : ℕ) :
    (nodeAt f ((DasRound.impl f).doAsksDeal actor st) nid).returned =
      (nodeAt f st nid).returned := by
  rw [nodeAt_doAsksDeal_eq]; split_ifs <;> subst_vars <;> rfl

@[simp] private theorem nodeAt_doAsksDeal_asksActSent (st : (DasRound.impl f).State)
    (actor nid : ℕ) :
    (nodeAt f ((DasRound.impl f).doAsksDeal actor st) nid).asksActSent =
      (nodeAt f st nid).asksActSent := by
  rw [nodeAt_doAsksDeal_eq]; split_ifs <;> subst_vars <;> rfl

@[simp] private theorem nodeAt_doAsksReconstruct (st : (DasRound.impl f).State)
    (actor nid : ℕ) :
    nodeAt f ((DasRound.impl f).doAsksReconstruct actor st) nid = nodeAt f st nid := by
  rw [TroImpl.doAsksReconstruct, TroImpl.doCall]
  change nodeAt f ((DasRound.impl f).setNode st actor (nodeAt f st actor)) nid = _
  rw [nodeAt_setNode]
  split <;> simp_all

@[simp] private theorem nodeAt_doAsksCallEval (st : (DasRound.impl f).State)
    (actor nid : ℕ) :
    nodeAt f ((DasRound.impl f).doAsksCallEval actor st) nid = nodeAt f st nid := by
  rw [TroImpl.doAsksCallEval, TroImpl.doCall]
  change nodeAt f ((DasRound.impl f).setNode st actor (nodeAt f st actor)) nid = _
  rw [nodeAt_setNode]
  split <;> simp_all

@[simp] private theorem nodeAt_doRbcActivate (st : (DasRound.impl f).State)
    (actor nid : ℕ) :
    nodeAt f ((DasRound.impl f).doRbcActivate actor st) nid = nodeAt f st nid := by
  rw [TroImpl.doRbcActivate, TroImpl.doCall]
  change nodeAt f ((DasRound.impl f).setNode st actor (nodeAt f st actor)) nid = _
  rw [nodeAt_setNode]
  split <;> simp_all

@[simp] private theorem nodeAt_doRbcBroadcast (st : (DasRound.impl f).State)
    (actor nid : ℕ) :
    nodeAt f ((DasRound.impl f).doRbcBroadcast actor st) nid = nodeAt f st nid := by
  rw [TroImpl.doRbcBroadcast, TroImpl.doCall]
  change nodeAt f ((DasRound.impl f).setNode st actor (nodeAt f st actor)) nid = _
  rw [nodeAt_setNode]
  split <;> simp_all

@[simp] private theorem nodeAt_doIcgVote (st : (DasRound.impl f).State)
    (actor nid : ℕ) :
    nodeAt f ((DasRound.impl f).doIcgVote actor st) nid = nodeAt f st nid := by
  rw [TroImpl.doIcgVote, TroImpl.doCall]
  change nodeAt f ((DasRound.impl f).setNode st actor (nodeAt f st actor)) nid = _
  rw [nodeAt_setNode]
  split <;> simp_all

private def stableView (s : Node) := (s.validVotes, s.proposal)

private theorem asksHandleDelivDeal_stableView (s : Node) (d : DealId) (actor : ℕ) :
    stableView ((DasRound.impl f).asksHandleDelivDeal actor d s) = stableView s := by
  change stableView (if d.2 = [] then s.recvDeal d.1 else s) = stableView s
  by_cases hd : d.2 = []
  · rw [ite_eq_left hd]
    rfl
  · rw [ite_eq_right hd]

private theorem asksHandleDelivEval_stableView (s : Node) (e : EvalId) (value actor : ℕ) :
    stableView ((DasRound.impl f).asksHandleDelivEval actor e value s) = stableView s := by
  change stableView
    (if e.1.2 = [] then
      match Serialize.decodeNat e.2 with
      | some (index, []) => s.recvHash e.1.1 index value
      | _ => s
    else s) = stableView s
  by_cases ht : e.1.2 = []
  · rw [ite_eq_left ht]
    cases hd : Serialize.decodeNat e.2 with
    | none => rfl
    | some p =>
      obtain ⟨index, rest⟩ := p
      cases rest <;> rfl
  · rw [ite_eq_right ht]

private theorem rbcHandleDeliver_stableView (s : Node) (i : RbcId)
    (payload : ByteString) (actor : ℕ) :
    stableView ((DasRound.impl f).rbcHandleDeliver actor i payload s) = stableView s := by
  change stableView
    (if i.2 = [] then
      match decodeRbcValue payload with
      | some (v, deals) => s.recvRbc i.1 v deals
      | none => s
    else s) = stableView s
  by_cases ht : i.2 = []
  · rw [ite_eq_left ht]
    cases decodeRbcValue payload <;> rfl
  · rw [ite_eq_right ht]

private theorem icgHandleOutput_stableView (s : Node) (out : List ℕ) (actor : ℕ) :
    stableView ((DasRound.impl f).icgHandleOutput actor out s) = stableView s := rfl

private theorem local_stableView {st : (DasRound.impl f).State}
    {D : Dist (DasRound.impl f).State} {e : (DasRound.impl f).State × ℚ}
    (h : (DasRound.impl f).LocalProbStep st D) (he : e ∈ D) (nid : ℕ) :
    stableView (nodeAt f e.1 nid) = stableView (nodeAt f st nid) := by
  cases h with
  | localStep
  | asksActivate | asksDeal | asksReconstruct | asksCallEval | rbcActivate | rbcBroadcast |
      icgVote =>
    simp only [List.mem_singleton] at he
    subst e
    simp [stableView]
  | @asksDelivDeal actor d =>
    simp only [List.mem_singleton] at he
    subst e
    by_cases hn : nid = actor
    · subst nid
      simpa [nodeAt, TroImpl.doAsksDelivDeal, TroImpl.updateNode,
        TroImpl.setNode, TroImpl.node, Finmap.lookup_insert] using
          asksHandleDelivDeal_stableView f (nodeAt f st actor) d actor
    · simp [nodeAt, TroImpl.doAsksDelivDeal, TroImpl.updateNode,
        TroImpl.setNode, TroImpl.node, Finmap.lookup_insert_of_ne _ hn]
  | @asksDelivEval actor e' value =>
    simp only [List.mem_singleton] at he
    subst e
    by_cases hn : nid = actor
    · subst nid
      simpa [nodeAt, TroImpl.doAsksDelivEval, TroImpl.updateNode,
        TroImpl.setNode, TroImpl.node, Finmap.lookup_insert] using
          asksHandleDelivEval_stableView f (nodeAt f st actor) e' value actor
    · simp [nodeAt, TroImpl.doAsksDelivEval, TroImpl.updateNode,
        TroImpl.setNode, TroImpl.node, Finmap.lookup_insert_of_ne _ hn]
  | @rbcDeliver actor i payload =>
    simp only [List.mem_singleton] at he
    subst e
    by_cases hn : nid = actor
    · subst nid
      simpa [nodeAt, TroImpl.doRbcDeliver, TroImpl.updateNode,
        TroImpl.setNode, TroImpl.node, Finmap.lookup_insert] using
          rbcHandleDeliver_stableView f (nodeAt f st actor) i payload actor
    · simp [nodeAt, TroImpl.doRbcDeliver, TroImpl.updateNode,
        TroImpl.setNode, TroImpl.node, Finmap.lookup_insert_of_ne _ hn]
  | @icgOutput _ _ actor out =>
    simp only [List.mem_singleton] at he
    subst e
    by_cases hn : nid = actor
    · subst nid
      simpa [nodeAt, TroImpl.doIcgOutput, TroImpl.updateNode,
        TroImpl.setNode, TroImpl.node, Finmap.lookup_insert] using
          icgHandleOutput_stableView f (nodeAt f st actor) out actor
    · simp [nodeAt, TroImpl.doIcgOutput, TroImpl.updateNode,
        TroImpl.setNode, TroImpl.node, Finmap.lookup_insert_of_ne _ hn]
  | asksAdversary =>
    obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
    rfl
  | rbcAdversary =>
    obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
    rfl
  | icgAdversary =>
    obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
    rfl
theorem das_round_valid_vote_mono {st st' : (DasRound.impl f).State}
    (hreach : (DasRound.impl f).sem.Reachable st st') :
    ∀ nid, (nodeAt f st nid).validVotes ⊆ (nodeAt f st' nid).validVotes := by
  induction hreach with
  | refl => exact fun _ => List.Subset.refl _
  | @tail mid next _ hstep ih =>
    intro nid
    refine List.Subset.trans (ih nid) ?_
    cases hstep with
    | @addValidVote actor v =>
      by_cases hn : nid = actor
      · subst nid
        simp [Node.addValidVote]
        exact fun _ h => List.mem_insert_iff.2 (Or.inr h)
      · simp [hn]
    | @propose actor v =>
      by_cases hn : nid = actor <;> simp [hn, Node.propose]
    | @deliver actor out =>
      by_cases hn : nid = actor <;> simp [hn, Node.markReturned]
    | ofLocal h he =>
      intro v hv
      have hs := congrArg Prod.fst (local_stableView f h he nid)
      simp only [stableView] at hs
      rw [hs]
      exact hv

theorem das_round_proposal_mono {st st' : (DasRound.impl f).State}
    (hreach : (DasRound.impl f).sem.Reachable st st') :
    ∀ nid, (nodeAt f st nid).proposal ≠ none →
      (nodeAt f st nid).proposal = (nodeAt f st' nid).proposal := by
  induction hreach with
  | refl => exact fun _ _ => rfl
  | @tail mid next _ hstep ih =>
    intro nid hsome
    have hp := ih nid hsome
    have hsome' : (nodeAt f mid nid).proposal ≠ none := by simpa [← hp] using hsome
    rw [hp]
    cases hstep with
    | @propose actor v s _ _ hpre =>
      by_cases hn : nid = actor
      · subst nid
        cases hcur : (nodeAt f mid actor).proposal with
        | none => exact (hsome' hcur).elim
        | some w =>
          change (nodeAt f mid actor).proposal.isSome = false at hpre
          rw [hcur] at hpre
          simp at hpre
      · simp [hn]
    | @addValidVote actor v =>
      by_cases hn : nid = actor <;> simp [hn, Node.addValidVote]
    | @deliver actor out =>
      by_cases hn : nid = actor <;> simp [hn, Node.markReturned]
    | ofLocal h he =>
      have hs := congrArg Prod.snd (local_stableView f h he nid)
      simp only [stableView] at hs
      exact hs.symm

theorem das_round_node_asks_deal_set_correct {st : (DasRound.impl f).State}
    (hval : (DasRound.impl f).sem.ValidState st) :
    ∀ nid nid', nid' ∈ (nodeAt f st nid).dealSet ↔
      (nid, dealId nid') ∈ st.asks.delivDeals := by
  induction hval with
  | init =>
    intro nid nid'
    change nid' ∈ (nodeAt f ((DasRound.impl f).init) nid).dealSet ↔
      (nid, dealId nid') ∈ AsksState.init.delivDeals
    have hn : nodeAt f ((DasRound.impl f).init) nid = Node.init := by
      simp only [nodeAt, TroImpl.init, TroImpl.node]
      rw [Finmap.lookup_empty]
      rfl
    rw [hn]
    simp [Node.init, AsksState.init]
  | @step s0 s1 hv hstep ih =>
    cases hstep with
    | @addValidVote actor v =>
      intro nid nid'
      change nid' ∈ (nodeAt f ((DasRound.impl f).doAddValidVote actor v s0) nid).dealSet ↔
        (nid, dealId nid') ∈ s0.asks.delivDeals
      rw [nodeAt_doAddValidVote]
      by_cases hn : nid = actor
      · subst nid
        simpa [Node.addValidVote] using ih actor nid'
      · simpa [hn, Node.addValidVote] using ih nid nid'
    | @propose actor v =>
      intro nid nid'
      change nid' ∈ (nodeAt f ((DasRound.impl f).doPropose actor v s0) nid).dealSet ↔
        (nid, dealId nid') ∈ s0.asks.delivDeals
      rw [nodeAt_doPropose]
      by_cases hn : nid = actor
      · subst nid
        simpa [Node.propose] using ih actor nid'
      · simpa [hn, Node.propose] using ih nid nid'
    | @deliver actor out =>
      intro nid nid'
      change nid' ∈ (nodeAt f ((DasRound.impl f).doDeliver actor s0) nid).dealSet ↔
        (nid, dealId nid') ∈ s0.asks.delivDeals
      rw [nodeAt_doDeliver]
      by_cases hn : nid = actor
      · subst nid
        simpa [Node.markReturned] using ih actor nid'
      · simpa [hn, Node.markReturned] using ih nid nid'
    | ofLocal h he =>
      cases h with
      | @asksDelivDeal actor d =>
        rw [List.mem_singleton.1 he]
        intro nid nid'
        by_cases hn : nid = actor
        · subst nid
          by_cases hd : d.2 = []
          · obtain ⟨dealer, tag⟩ := d
            simp only at hd
            subst tag
            simp [nodeAt, TroImpl.doAsksDelivDeal, TroImpl.updateNode,
              TroImpl.setNode, TroImpl.node, DasRound.impl, Node.recvDeal,
              AsksState.delivDeal, dealId]
            have hold :
                nid' ∈ ((s0.nodes.lookup actor).getD Node.init).dealSet ↔
                  (actor, nid', []) ∈ s0.asks.delivDeals := by
              simpa only [nodeAt, TroImpl.node, DasRound.impl, dealId] using ih actor nid'
            exact or_congr Iff.rfl hold
          · have hne : (nid', []) ≠ d := by
              intro h
              apply hd
              rw [← h]
            simp [nodeAt, TroImpl.doAsksDelivDeal, TroImpl.updateNode,
              TroImpl.setNode, TroImpl.node, DasRound.impl, Node.recvDeal,
              AsksState.delivDeal, dealId, hd, hne]
            exact ih actor nid'
        · simp [nodeAt, TroImpl.doAsksDelivDeal, TroImpl.updateNode,
            TroImpl.setNode, TroImpl.node, DasRound.impl, Node.recvDeal,
            AsksState.delivDeal, Finmap.lookup_insert_of_ne _ hn, dealId, hn]
          exact ih nid nid'
      | @asksActivate actor =>
        rw [List.mem_singleton.1 he]
        intro nid nid'
        change nid' ∈ (nodeAt f ((DasRound.impl f).doAsksActivate actor s0) nid).dealSet ↔
          (nid, dealId nid') ∈ (s0.asks.activateAll actor _).delivDeals
        rw [nodeAt_doAsksActivate_dealSet, delivDeals_activateAll]
        exact ih nid nid'
      | @asksDeal actor =>
        rw [List.mem_singleton.1 he]
        intro nid nid'
        change nid' ∈ (nodeAt f ((DasRound.impl f).doAsksDeal actor s0) nid).dealSet ↔
          (nid, dealId nid') ∈ (s0.asks.dealAll actor _).delivDeals
        rw [nodeAt_doAsksDeal_dealSet, delivDeals_dealAll]
        exact ih nid nid'
      | @asksReconstruct actor =>
        rw [List.mem_singleton.1 he]
        intro nid nid'
        rw [nodeAt_doAsksReconstruct]
        change nid' ∈ (nodeAt f s0 nid).dealSet ↔
          (nid, dealId nid') ∈
            (s0.asks.reconstructAll actor
              (if (nodeAt f s0 actor).icgOutput.isSome then
                ((nodeAt f s0 actor).dealSet.filter fun k => !(participants.any fun j =>
                  ((nodeAt f s0 actor).evalSet.lookup (k, j)).isSome)).map dealId
              else [])).delivDeals
        rw [delivDeals_reconstructAll]
        exact ih nid nid'
      | @asksCallEval actor =>
        rw [List.mem_singleton.1 he]
        intro nid nid'
        rw [nodeAt_doAsksCallEval]
        change nid' ∈ (nodeAt f s0 nid).dealSet ↔
          (nid, dealId nid') ∈ (s0.asks.callEvalAll actor _).delivDeals
        rw [delivDeals_callEvalAll]
        exact ih nid nid'
      | @asksDelivEval actor e value =>
        rw [List.mem_singleton.1 he]
        intro nid nid'
        change nid' ∈
            (nodeAt f ((DasRound.impl f).doAsksDelivEval actor e value s0) nid).dealSet ↔
          (nid, dealId nid') ∈ s0.asks.delivDeals
        rw [nodeAt_doAsksDelivEval_dealSet]
        exact ih nid nid'
      | @localStep actor =>
        rw [List.mem_singleton.1 he]
        intro nid nid'
        change nid' ∈ (nodeAt f ((DasRound.impl f).doLocalStep actor s0) nid).dealSet ↔
          (nid, dealId nid') ∈ s0.asks.delivDeals
        rw [nodeAt_doLocalStep]
        exact ih nid nid'
      | @rbcActivate actor =>
        rw [List.mem_singleton.1 he]
        intro nid nid'
        change nid' ∈ (nodeAt f ((DasRound.impl f).doRbcActivate actor s0) nid).dealSet ↔
          (nid, dealId nid') ∈ s0.asks.delivDeals
        rw [nodeAt_doRbcActivate]
        exact ih nid nid'
      | @rbcBroadcast actor =>
        rw [List.mem_singleton.1 he]
        intro nid nid'
        change nid' ∈ (nodeAt f ((DasRound.impl f).doRbcBroadcast actor s0) nid).dealSet ↔
          (nid, dealId nid') ∈ s0.asks.delivDeals
        rw [nodeAt_doRbcBroadcast]
        exact ih nid nid'
      | @rbcDeliver actor i payload =>
        rw [List.mem_singleton.1 he]
        intro nid nid'
        change nid' ∈
            (nodeAt f ((DasRound.impl f).doRbcDeliver actor i payload s0) nid).dealSet ↔
          (nid, dealId nid') ∈ s0.asks.delivDeals
        rw [nodeAt_doRbcDeliver_dealSet]
        exact ih nid nid'
      | @icgVote actor =>
        rw [List.mem_singleton.1 he]
        intro nid nid'
        change nid' ∈ (nodeAt f ((DasRound.impl f).doIcgVote actor s0) nid).dealSet ↔
          (nid, dealId nid') ∈ s0.asks.delivDeals
        rw [nodeAt_doIcgVote]
        exact ih nid nid'
      | @icgOutput _ _ actor out =>
        rw [List.mem_singleton.1 he]
        intro nid nid'
        by_cases hn : nid = actor
        · subst nid
          simp [nodeAt, TroImpl.doIcgOutput, TroImpl.updateNode,
            TroImpl.setNode, TroImpl.node, DasRound.impl, Node.recvIcg]
          exact ih actor nid'
        · simp [nodeAt, TroImpl.doIcgOutput, TroImpl.updateNode,
            TroImpl.setNode, TroImpl.node, DasRound.impl, Node.recvIcg,
            Finmap.lookup_insert_of_ne _ hn]
          exact ih nid nid'
      | asksAdversary h =>
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        cases h with
        | dealByz =>
          rw [List.mem_singleton.1 he0]
          simpa [AsksState.dealByz] using ih
        | reconsByz =>
          rw [List.mem_singleton.1 he0]
          simpa [AsksState.reconstruct] using ih
        | reveal =>
          obtain ⟨value, hvalue, rfl⟩ := List.mem_map.1 he0
          simpa [AsksState.reveal] using ih
      | rbcAdversary h =>
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        cases h
        rw [List.mem_singleton.1 he0]
        exact ih
      | icgAdversary h =>
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        cases h <;> rw [List.mem_singleton.1 he0] <;> exact ih
private theorem icg_outputs_mono {st st' : IcgInst}
    (hreach : icgInstSem.Reachable st st') :
    ∀ nid, st.outputs.lookup nid ≠ none → st'.outputs.lookup nid ≠ none := by
  induction hreach with
  | refl => exact fun _ h => h
  | tail _ hstep ih =>
    intro nid hsome
    have hmid := ih nid hsome
    cases hstep with
    | output =>
      rw [IcgInst.outputs_setOutput]
      split <;> simp_all
    | addValidVote | setCore | setCover => exact hmid

private theorem mem_reconstructAll (st : AsksState) (actor : ℕ) (ds : List DealId)
    (x : ℕ × DealId) :
    x ∈ (st.reconstructAll actor ds).recons →
      x ∈ st.recons ∨ (x.1 = actor ∧ x.2 ∈ ds) := by
  induction ds generalizing st with
  | nil => exact fun h => .inl h
  | cons d ds ih =>
    simp only [AsksState.reconstructAll, List.foldl_cons]
    split
    · intro hx
      rcases ih (st.reconstruct actor d) hx with hold | hnew
      · rcases List.mem_cons.1 hold with rfl | hold
        · exact .inr ⟨rfl, List.mem_cons_self⟩
        · exact .inl hold
      · exact .inr ⟨hnew.1, List.mem_cons_of_mem _ hnew.2⟩
    · intro hx
      rcases ih st hx with hold | hnew
      · exact .inl hold
      · exact .inr ⟨hnew.1, List.mem_cons_of_mem _ hnew.2⟩

@[simp] private theorem recons_activateAll (st : AsksState) (actor : ℕ)
    (ds : List DealId) :
    (st.activateAll actor ds).recons = st.recons := by
  induction ds generalizing st with
  | nil => rfl
  | cons d ds ih =>
    simp only [AsksState.activateAll, List.foldl_cons]
    change (AsksState.activateAll actor ds (st.activate actor d)).recons = st.recons
    rw [ih]
    rfl

@[simp] private theorem recons_dealAll (st : AsksState) (actor : ℕ)
    (tags : List ByteString) :
    (st.dealAll actor tags).recons = st.recons := by
  induction tags generalizing st with
  | nil => rfl
  | cons tag tags ih =>
    simp only [AsksState.dealAll, List.foldl_cons]
    split
    · change (AsksState.dealAll actor tags (st.deal (actor, tag))).recons = st.recons
      rw [ih]
      rfl
    · exact ih st

@[simp] private theorem recons_callEvalAll (st : AsksState) (actor : ℕ)
    (es : List EvalId) :
    (st.callEvalAll actor es).recons = st.recons := by
  induction es generalizing st with
  | nil => rfl
  | cons e es ih =>
    simp only [AsksState.callEvalAll, List.foldl_cons]
    split
    · change (AsksState.callEvalAll actor es (st.callEval actor e)).recons = st.recons
      rw [ih]
      rfl
    · exact ih st

theorem das_round_node_icg_output_correct {st : (DasRound.impl f).State}
    (hval : (DasRound.impl f).sem.ValidState st) :
    ∀ nid, (nodeAt f st nid).icgOutput = st.icg.outputs.lookup nid := by
  induction hval with
  | init =>
    intro nid
    change (nodeAt f ((DasRound.impl f).init) nid).icgOutput =
      IcgInst.init.outputs.lookup nid
    rw [nodeAt_init]
    simp [Node.init, IcgInst.init, Finmap.lookup_empty]
  | @step s0 s1 hv hstep ih =>
    cases hstep with
    | @addValidVote actor v =>
      intro nid
      change (nodeAt f ((DasRound.impl f).doAddValidVote actor v s0) nid).icgOutput =
        s0.icg.outputs.lookup nid
      rw [nodeAt_doAddValidVote]
      by_cases hn : nid = actor
      · subst nid
        simpa [Node.addValidVote] using ih actor
      · simpa [hn, Node.addValidVote] using ih nid
    | @propose actor v =>
      intro nid
      change (nodeAt f ((DasRound.impl f).doPropose actor v s0) nid).icgOutput =
        s0.icg.outputs.lookup nid
      rw [nodeAt_doPropose]
      by_cases hn : nid = actor
      · subst nid
        simpa [Node.propose] using ih actor
      · simpa [hn, Node.propose] using ih nid
    | @deliver actor out =>
      intro nid
      change (nodeAt f ((DasRound.impl f).doDeliver actor s0) nid).icgOutput =
        s0.icg.outputs.lookup nid
      rw [nodeAt_doDeliver]
      by_cases hn : nid = actor
      · subst nid
        simpa [Node.markReturned] using ih actor
      · simpa [hn, Node.markReturned] using ih nid
    | ofLocal h he =>
      cases h with
      | @localStep actor =>
        rw [List.mem_singleton.1 he]
        intro nid
        change (nodeAt f ((DasRound.impl f).doLocalStep actor s0) nid).icgOutput =
          s0.icg.outputs.lookup nid
        rw [nodeAt_doLocalStep]
        exact ih nid
      | @asksActivate actor =>
        rw [List.mem_singleton.1 he]
        intro nid
        change (nodeAt f ((DasRound.impl f).doAsksActivate actor s0) nid).icgOutput =
          s0.icg.outputs.lookup nid
        rw [nodeAt_doAsksActivate_icgOutput]
        exact ih nid
      | @asksDeal actor =>
        rw [List.mem_singleton.1 he]
        intro nid
        change (nodeAt f ((DasRound.impl f).doAsksDeal actor s0) nid).icgOutput =
          s0.icg.outputs.lookup nid
        rw [nodeAt_doAsksDeal_icgOutput]
        exact ih nid
      | @asksReconstruct actor =>
        rw [List.mem_singleton.1 he]
        intro nid
        change (nodeAt f ((DasRound.impl f).doAsksReconstruct actor s0) nid).icgOutput =
          s0.icg.outputs.lookup nid
        rw [nodeAt_doAsksReconstruct]
        exact ih nid
      | @asksCallEval actor =>
        rw [List.mem_singleton.1 he]
        intro nid
        change (nodeAt f ((DasRound.impl f).doAsksCallEval actor s0) nid).icgOutput =
          s0.icg.outputs.lookup nid
        rw [nodeAt_doAsksCallEval]
        exact ih nid
      | @asksDelivDeal actor d =>
        rw [List.mem_singleton.1 he]
        intro nid
        change
          (nodeAt f ((DasRound.impl f).doAsksDelivDeal actor d s0) nid).icgOutput =
            s0.icg.outputs.lookup nid
        rw [nodeAt_doAsksDelivDeal_icgOutput]
        exact ih nid
      | @asksDelivEval actor e value =>
        rw [List.mem_singleton.1 he]
        intro nid
        change
          (nodeAt f ((DasRound.impl f).doAsksDelivEval actor e value s0) nid).icgOutput =
            s0.icg.outputs.lookup nid
        rw [nodeAt_doAsksDelivEval_icgOutput]
        exact ih nid
      | @rbcActivate actor =>
        rw [List.mem_singleton.1 he]
        intro nid
        change (nodeAt f ((DasRound.impl f).doRbcActivate actor s0) nid).icgOutput =
          s0.icg.outputs.lookup nid
        rw [nodeAt_doRbcActivate]
        exact ih nid
      | @rbcBroadcast actor =>
        rw [List.mem_singleton.1 he]
        intro nid
        change (nodeAt f ((DasRound.impl f).doRbcBroadcast actor s0) nid).icgOutput =
          s0.icg.outputs.lookup nid
        rw [nodeAt_doRbcBroadcast]
        exact ih nid
      | @rbcDeliver actor i payload =>
        rw [List.mem_singleton.1 he]
        intro nid
        change
          (nodeAt f ((DasRound.impl f).doRbcDeliver actor i payload s0) nid).icgOutput =
            s0.icg.outputs.lookup nid
        rw [nodeAt_doRbcDeliver_icgOutput]
        exact ih nid
      | @icgVote actor =>
        rw [List.mem_singleton.1 he]
        intro nid
        change (nodeAt f ((DasRound.impl f).doIcgVote actor s0) nid).icgOutput =
          (s0.icg.voteAll actor _).outputs.lookup nid
        rw [nodeAt_doIcgVote, outputs_voteAll]
        exact ih nid
      | @icgOutput core cover actor out =>
        rw [List.mem_singleton.1 he]
        intro nid
        by_cases hn : nid = actor
        · subst nid
          simp [nodeAt, TroImpl.doIcgOutput, TroImpl.updateNode,
            TroImpl.setNode, TroImpl.node, DasRound.impl, Node.recvIcg,
            IcgInst.outputs_setOutput]
        · simp [nodeAt, TroImpl.doIcgOutput, TroImpl.updateNode,
            TroImpl.setNode, TroImpl.node, DasRound.impl, Node.recvIcg,
            Finmap.lookup_insert_of_ne _ hn, IcgInst.outputs_setOutput, hn]
          simpa only [nodeAt, TroImpl.node, DasRound.impl] using ih nid
      | asksAdversary h =>
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        exact ih
      | rbcAdversary h =>
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        exact ih
      | icgAdversary h =>
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        cases h with
        | setCore =>
          rw [List.mem_singleton.1 he0]
          simpa [IcgInst.setCore] using ih
        | setCover =>
          rw [List.mem_singleton.1 he0]
          simpa [IcgInst.setCover] using ih
private theorem recons_has_icgOutput {st : (DasRound.impl f).State}
    (hval : (DasRound.impl f).sem.ValidState st) :
    ∀ nid d, Byzantine.nodeAssump nid = .honest →
      (nid, d) ∈ st.asks.recons → (nodeAt f st nid).icgOutput ≠ none := by
  induction hval with
  | init =>
    intro nid d hh hr
    change (nid, d) ∈ AsksState.init.recons at hr
    simpa [AsksState.init] using hr
  | @step s0 s1 hv hstep ih =>
    intro nid d hh hr
    have lift : (nodeAt f s0 nid).icgOutput ≠ none →
        (nodeAt f s1 nid).icgOutput ≠ none := by
      intro hout
      rw [das_round_node_icg_output_correct f hv nid] at hout
      rw [das_round_node_icg_output_correct f (.step hv hstep) nid]
      exact icg_outputs_mono ((DasRound.impl f).step_icg_reachable hstep) nid hout
    cases hstep with
    | addValidVote | propose | deliver =>
      change (nid, d) ∈ s0.asks.recons at hr
      exact lift (ih nid d hh hr)
    | @ofLocal _ _ result h he =>
      cases h with
      | @asksReconstruct actor =>
        simp only [List.mem_singleton] at he
        subst result
        change (nid, d) ∈
          (s0.asks.reconstructAll actor
            (if (nodeAt f s0 actor).icgOutput.isSome then
              ((nodeAt f s0 actor).dealSet.filter fun k => !(participants.any fun j =>
                ((nodeAt f s0 actor).evalSet.lookup (k, j)).isSome)).map dealId
            else [])).recons at hr
        rcases mem_reconstructAll _ _ _ _ hr with hold | hnew
        · exact lift (ih nid d hh hold)
        · have hn : nid = actor := hnew.1
          subst nid
          cases hout : (nodeAt f s0 actor).icgOutput with
          | none => simp [hout] at hnew
          | some out =>
            rw [nodeAt_doAsksReconstruct]
            simp [hout]
      | @asksActivate actor =>
        simp only [List.mem_singleton] at he
        subst result
        change (nid, d) ∈ (s0.asks.activateAll actor _).recons at hr
        rw [recons_activateAll] at hr
        exact lift (ih nid d hh hr)
      | @asksDeal actor =>
        simp only [List.mem_singleton] at he
        subst result
        change (nid, d) ∈ (s0.asks.dealAll actor _).recons at hr
        rw [recons_dealAll] at hr
        exact lift (ih nid d hh hr)
      | @asksCallEval actor =>
        simp only [List.mem_singleton] at he
        subst result
        change (nid, d) ∈ (s0.asks.callEvalAll actor _).recons at hr
        rw [recons_callEvalAll] at hr
        exact lift (ih nid d hh hr)
      | localStep | asksDelivDeal | asksDelivEval | rbcActivate | rbcBroadcast | rbcDeliver |
          icgVote | icgOutput =>
        simp only [List.mem_singleton] at he
        subst result
        exact lift (ih nid d hh hr)
      | asksAdversary h =>
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        cases h with
        | dealByz =>
          rw [List.mem_singleton.1 he0] at hr
          exact lift (ih nid d hh hr)
        | @reconsByz actor deal _ hpart hbyz hdealer =>
          rw [List.mem_singleton.1 he0] at hr
          simp [AsksState.reconstruct] at hr
          rcases hr with hnew | hold
          · have hn : nid = actor := hnew.1
            subst nid
            rw [Byzantine.node_is_byz_true, hh] at hbyz
            cases hbyz
          · exact lift (ih nid d hh hold)
        | reveal =>
          obtain ⟨value, hvalue, rfl⟩ := List.mem_map.1 he0
          exact lift (ih nid d hh hr)
      | rbcAdversary h =>
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        cases h
        rw [List.mem_singleton.1 he0] at hr
        exact lift (ih nid d hh hr)
      | icgAdversary h =>
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        cases h <;> rw [List.mem_singleton.1 he0] at hr <;>
          exact lift (ih nid d hh hr)
theorem das_round_asks_recons_inv {st : (DasRound.impl f).State}
    (hval : (DasRound.impl f).sem.ValidState st) :
    ∀ nid nid', Byzantine.nodeAssump nid = .honest →
      (nid, dealId nid') ∈ st.asks.recons →
      nid' ∈ (nodeAt f st nid).dealSet ∧ (nodeAt f st nid).icgOutput ≠ none := by
  intro nid nid' hh hr
  have hasks := (DasRound.impl f).asks_valid_of_valid hval
  have hdeliv := asks_recons_has_deal hasks nid (dealId nid') hr
    ((Byzantine.node_is_byz_false nid).2 hh)
  exact ⟨(das_round_node_asks_deal_set_correct f hval nid nid').2 hdeliv,
    recons_has_icgOutput f hval nid (dealId nid') hh hr⟩
@[simp] private theorem evalCalls_activateAll (st : AsksState) (actor : ℕ)
    (ds : List DealId) : (st.activateAll actor ds).evalCalls = st.evalCalls := by
  induction ds generalizing st with
  | nil => rfl
  | cons d ds ih =>
    simp only [AsksState.activateAll, List.foldl_cons]
    change (AsksState.activateAll actor ds (st.activate actor d)).evalCalls = st.evalCalls
    rw [ih]
    rfl

@[simp] private theorem evalCalls_dealAll (st : AsksState) (actor : ℕ)
    (tags : List ByteString) : (st.dealAll actor tags).evalCalls = st.evalCalls := by
  induction tags generalizing st with
  | nil => rfl
  | cons tag tags ih =>
    simp only [AsksState.dealAll, List.foldl_cons]
    split
    · change (AsksState.dealAll actor tags (st.deal (actor, tag))).evalCalls = st.evalCalls
      rw [ih]
      rfl
    · exact ih st

@[simp] private theorem evalCalls_reconstructAll (st : AsksState) (actor : ℕ)
    (ds : List DealId) : (st.reconstructAll actor ds).evalCalls = st.evalCalls := by
  induction ds generalizing st with
  | nil => rfl
  | cons d ds ih =>
    simp only [AsksState.reconstructAll, List.foldl_cons]
    split
    · change (AsksState.reconstructAll actor ds (st.reconstruct actor d)).evalCalls = st.evalCalls
      rw [ih]
      rfl
    · exact ih st

private theorem mem_callEvalAll (st : AsksState) (actor : ℕ) (es : List EvalId)
    (x : ℕ × EvalId) :
    x ∈ (st.callEvalAll actor es).evalCalls →
      x ∈ st.evalCalls ∨ (x.1 = actor ∧ x.2 ∈ es) := by
  induction es generalizing st with
  | nil => exact fun h => .inl h
  | cons e es ih =>
    simp only [AsksState.callEvalAll, List.foldl_cons]
    split
    · intro hx
      rcases ih (st.callEval actor e) hx with hold | hnew
      · rcases List.mem_cons.1 hold with hfirst | hold
        · exact .inr ⟨congrArg Prod.fst hfirst, by rw [congrArg Prod.snd hfirst]; exact List.mem_cons_self⟩
        · exact .inl hold
      · exact .inr ⟨hnew.1, List.mem_cons_of_mem _ hnew.2⟩
    · intro hx
      rcases ih st hx with hold | hnew
      · exact .inl hold
      · exact .inr ⟨hnew.1, List.mem_cons_of_mem _ hnew.2⟩
private theorem asksCallEval_request_canonical (actor : ℕ) (s : Node) (e : EvalId) :
    e ∈ ((DasRound.impl f).asksCallEval actor s).2 →
      ∃ dealer proposer, e = (dealId dealer, Serialize.encodeNat proposer) := by
  change e ∈ (match s.icgOutput with
    | none => []
    | some out => out.flatMap fun proposer =>
        match s.rbcOutputs.lookup proposer with
        | none => []
        | some (_, deals) => (deals.filter fun dealer =>
            (s.evalSet.lookup (dealer, proposer)).isNone).map fun dealer =>
              (dealId dealer, Serialize.encodeNat proposer)) → _
  cases hout : s.icgOutput with
  | none => simp
  | some out =>
    intro he
    obtain ⟨proposer, hproposer, he⟩ := List.mem_flatMap.1 he
    cases hrbc : s.rbcOutputs.lookup proposer with
    | none => simp [hrbc] at he
    | some p =>
      obtain ⟨v, deals⟩ := p
      have he' : e ∈ (deals.filter fun dealer =>
          (s.evalSet.lookup (dealer, proposer)).isNone).map (fun dealer =>
          (dealId dealer, Serialize.encodeNat proposer)) := by
        rw [hrbc] at he
        exact he
      obtain ⟨dealer, hdealer, rfl⟩ := List.mem_map.1 he'
      exact ⟨dealer, proposer, rfl⟩

private theorem evalCalls_canonical {st : (DasRound.impl f).State}
    (hval : (DasRound.impl f).sem.ValidState st) :
    ∀ nid e, (nid, e) ∈ st.asks.evalCalls →
      ∃ dealer proposer, e = (dealId dealer, Serialize.encodeNat proposer) := by
  induction hval with
  | init =>
    intro nid e he
    change (nid, e) ∈ AsksState.init.evalCalls at he
    simpa [AsksState.init] using he
  | @step s0 s1 hv hstep ih =>
    cases hstep with
    | addValidVote | propose | deliver => exact ih
    | @ofLocal _ _ result h he =>
      cases h with
      | @asksCallEval actor =>
        rw [List.mem_singleton.1 he]
        intro nid e heval
        change (nid, e) ∈ (s0.asks.callEvalAll actor _).evalCalls at heval
        rcases mem_callEvalAll _ _ _ _ heval with hold | hnew
        · exact ih nid e hold
        · exact asksCallEval_request_canonical f actor (nodeAt f s0 actor) e hnew.2
      | @asksActivate actor =>
        rw [List.mem_singleton.1 he]
        intro nid e heval
        change (nid, e) ∈ (s0.asks.activateAll actor _).evalCalls at heval
        rw [evalCalls_activateAll] at heval
        exact ih nid e heval
      | @asksDeal actor =>
        rw [List.mem_singleton.1 he]
        intro nid e heval
        change (nid, e) ∈ (s0.asks.dealAll actor _).evalCalls at heval
        rw [evalCalls_dealAll] at heval
        exact ih nid e heval
      | @asksReconstruct actor =>
        rw [List.mem_singleton.1 he]
        intro nid e heval
        change (nid, e) ∈ (s0.asks.reconstructAll actor _).evalCalls at heval
        rw [evalCalls_reconstructAll] at heval
        exact ih nid e heval
      | localStep | asksDelivDeal | asksDelivEval | rbcActivate | rbcBroadcast | rbcDeliver |
          icgVote | icgOutput =>
        rw [List.mem_singleton.1 he]
        exact ih
      | asksAdversary h =>
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        cases h with
        | dealByz => rw [List.mem_singleton.1 he0]; simpa [AsksState.dealByz] using ih
        | reconsByz => rw [List.mem_singleton.1 he0]; simpa [AsksState.reconstruct] using ih
        | reveal =>
          obtain ⟨value, hvalue, rfl⟩ := List.mem_map.1 he0
          simpa [AsksState.reveal] using ih
      | rbcAdversary h =>
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        exact ih
      | icgAdversary h =>
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        exact ih
@[simp] private theorem evalDelivs_activateAll (st : AsksState) (actor : ℕ)
    (ds : List DealId) : (st.activateAll actor ds).evalDelivs = st.evalDelivs := by
  induction ds generalizing st with
  | nil => rfl
  | cons d ds ih =>
    simp only [AsksState.activateAll, List.foldl_cons]
    change (AsksState.activateAll actor ds (st.activate actor d)).evalDelivs = st.evalDelivs
    rw [ih]
    rfl

@[simp] private theorem evalDelivs_dealAll (st : AsksState) (actor : ℕ)
    (tags : List ByteString) : (st.dealAll actor tags).evalDelivs = st.evalDelivs := by
  induction tags generalizing st with
  | nil => rfl
  | cons tag tags ih =>
    simp only [AsksState.dealAll, List.foldl_cons]
    split
    · change (AsksState.dealAll actor tags (st.deal (actor, tag))).evalDelivs = st.evalDelivs
      rw [ih]
      rfl
    · exact ih st

@[simp] private theorem evalDelivs_reconstructAll (st : AsksState) (actor : ℕ)
    (ds : List DealId) : (st.reconstructAll actor ds).evalDelivs = st.evalDelivs := by
  induction ds generalizing st with
  | nil => rfl
  | cons d ds ih =>
    simp only [AsksState.reconstructAll, List.foldl_cons]
    split
    · change (AsksState.reconstructAll actor ds (st.reconstruct actor d)).evalDelivs = st.evalDelivs
      rw [ih]
      rfl
    · exact ih st

@[simp] private theorem evalDelivs_callEvalAll (st : AsksState) (actor : ℕ)
    (es : List EvalId) : (st.callEvalAll actor es).evalDelivs = st.evalDelivs := by
  induction es generalizing st with
  | nil => rfl
  | cons e es ih =>
    simp only [AsksState.callEvalAll, List.foldl_cons]
    split
    · change (AsksState.callEvalAll actor es (st.callEval actor e)).evalDelivs = st.evalDelivs
      rw [ih]
      rfl
    · exact ih st

private theorem asksHandleDelivEval_evalSet (s : Node) (e : EvalId)
    (value actor : ℕ) :
    ((DasRound.impl f).asksHandleDelivEval actor e value s).evalSet =
      if e.1.2 = [] then
        match Serialize.decodeNat e.2 with
        | some (index, []) => s.evalSet.insert (e.1.1, index) value
        | _ => s.evalSet
      else s.evalSet := by
  change
    (if e.1.2 = [] then
      match Serialize.decodeNat e.2 with
      | some (index, []) => s.recvHash e.1.1 index value
      | _ => s
    else s).evalSet = _
  by_cases ht : e.1.2 = []
  · rw [ite_eq_left ht, ite_eq_left ht]
    cases hdecode : Serialize.decodeNat e.2 with
    | none => rfl
    | some p =>
      obtain ⟨index, rest⟩ := p
      cases rest <;> rfl
  · rw [ite_eq_right ht, ite_eq_right ht]

private theorem nodeAt_doAsksDelivEval_evalSet
    (st : (DasRound.impl f).State) (actor : ℕ) (e : EvalId) (value nid : ℕ) :
    (nodeAt f ((DasRound.impl f).doAsksDelivEval actor e value st) nid).evalSet =
      if nid = actor then
        ((DasRound.impl f).asksHandleDelivEval actor e value (nodeAt f st actor)).evalSet
      else (nodeAt f st nid).evalSet := by
  by_cases hn : nid = actor
  · subst nid
    simp [nodeAt, TroImpl.doAsksDelivEval, TroImpl.updateNode,
      TroImpl.setNode, TroImpl.node, Finmap.lookup_insert]
  · simp [nodeAt, TroImpl.doAsksDelivEval, TroImpl.updateNode,
      TroImpl.setNode, TroImpl.node, Finmap.lookup_insert_of_ne _ hn, hn]

private theorem encodeNat_injective : Function.Injective Serialize.encodeNat := by
  intro a b h
  have ha := Serialize.decodeNat_encodeNat a []
  have hb := Serialize.decodeNat_encodeNat b []
  simp only [List.append_nil] at ha hb
  have hdecode := congrArg (fun r => (Serialize.decodeNat r).map Prod.fst) h
  rw [ha, hb] at hdecode
  exact Option.some.inj hdecode
@[simp] private theorem asks_doAddValidVote (st : (DasRound.impl f).State)
    (actor : ℕ) (v : ConsensusVal) :
    ((DasRound.impl f).doAddValidVote actor v st).asks = st.asks := rfl
@[simp] private theorem asks_doPropose (st : (DasRound.impl f).State)
    (actor : ℕ) (v : ConsensusVal) :
    ((DasRound.impl f).doPropose actor v st).asks = st.asks := rfl
@[simp] private theorem asks_doDeliver (st : (DasRound.impl f).State) (actor : ℕ) :
    ((DasRound.impl f).doDeliver actor st).asks = st.asks := rfl
@[simp] private theorem asks_doAsksDelivDeal (st : (DasRound.impl f).State)
    (actor : ℕ) (d : DealId) :
    ((DasRound.impl f).doAsksDelivDeal actor d st).asks = st.asks.delivDeal actor d := rfl
@[simp] private theorem asks_doRbcActivate (st : (DasRound.impl f).State) (actor : ℕ) :
    ((DasRound.impl f).doRbcActivate actor st).asks = st.asks := rfl
@[simp] private theorem asks_doRbcBroadcast (st : (DasRound.impl f).State) (actor : ℕ) :
    ((DasRound.impl f).doRbcBroadcast actor st).asks = st.asks := rfl
@[simp] private theorem asks_doRbcDeliver (st : (DasRound.impl f).State)
    (actor : ℕ) (i : RbcId) (payload : ByteString) :
    ((DasRound.impl f).doRbcDeliver actor i payload st).asks = st.asks := rfl
@[simp] private theorem asks_doIcgVote (st : (DasRound.impl f).State) (actor : ℕ) :
    ((DasRound.impl f).doIcgVote actor st).asks = st.asks := rfl
@[simp] private theorem asks_doIcgOutput (st : (DasRound.impl f).State)
    (actor : ℕ) (out : List ℕ) :
    ((DasRound.impl f).doIcgOutput actor out st).asks = st.asks := rfl

private theorem asksHandleDelivDeal_evalSet (s : Node) (d : DealId) (actor : ℕ) :
    ((DasRound.impl f).asksHandleDelivDeal actor d s).evalSet = s.evalSet := by
  change (if d.2 = [] then s.recvDeal d.1 else s).evalSet = s.evalSet
  split <;> rfl

private theorem rbcHandleDeliver_evalSet (s : Node) (i : RbcId)
    (payload : ByteString) (actor : ℕ) :
    ((DasRound.impl f).rbcHandleDeliver actor i payload s).evalSet = s.evalSet := by
  change
    (if i.2 = [] then
      match decodeRbcValue payload with
      | some (v, deals) => s.recvRbc i.1 v deals
      | none => s
    else s).evalSet = s.evalSet
  by_cases ht : i.2 = []
  · rw [ite_eq_left ht]
    cases decodeRbcValue payload <;> rfl
  · rw [ite_eq_right ht]

@[simp] private theorem nodeAt_doAsksDelivDeal_evalSet
    (st : (DasRound.impl f).State) (actor : ℕ) (d : DealId) (nid : ℕ) :
    (nodeAt f ((DasRound.impl f).doAsksDelivDeal actor d st) nid).evalSet =
      (nodeAt f st nid).evalSet := by
  by_cases hn : nid = actor
  · subst nid
    simpa [nodeAt, TroImpl.doAsksDelivDeal, TroImpl.updateNode,
      TroImpl.setNode, TroImpl.node, Finmap.lookup_insert] using
        asksHandleDelivDeal_evalSet f (nodeAt f st actor) d actor
  · simp [nodeAt, TroImpl.doAsksDelivDeal, TroImpl.updateNode,
      TroImpl.setNode, TroImpl.node, Finmap.lookup_insert_of_ne _ hn]

@[simp] private theorem nodeAt_doRbcDeliver_evalSet
    (st : (DasRound.impl f).State) (actor : ℕ) (i : RbcId)
    (payload : ByteString) (nid : ℕ) :
    (nodeAt f ((DasRound.impl f).doRbcDeliver actor i payload st) nid).evalSet =
      (nodeAt f st nid).evalSet := by
  by_cases hn : nid = actor
  · subst nid
    simpa [nodeAt, TroImpl.doRbcDeliver, TroImpl.updateNode,
      TroImpl.setNode, TroImpl.node, Finmap.lookup_insert] using
        rbcHandleDeliver_evalSet f (nodeAt f st actor) i payload actor
  · simp [nodeAt, TroImpl.doRbcDeliver, TroImpl.updateNode,
      TroImpl.setNode, TroImpl.node, Finmap.lookup_insert_of_ne _ hn]

@[simp] private theorem asks_doAsksDelivEval (st : (DasRound.impl f).State)
    (actor : ℕ) (e : EvalId) (value : ℕ) :
    ((DasRound.impl f).doAsksDelivEval actor e value st).asks = st.asks.delivEval actor e := rfl

theorem das_round_node_asks_eval_set_received {st : (DasRound.impl f).State}
    (hval : (DasRound.impl f).sem.ValidState st) :
    ∀ nid dealer index,
      (nodeAt f st nid).evalSet.lookup (dealer, index) ≠ none ↔
        (nid, (dealId dealer, Serialize.encodeNat index)) ∈ st.asks.evalDelivs := by
  induction hval with
  | init =>
    intro nid dealer index
    change (nodeAt f ((DasRound.impl f).init) nid).evalSet.lookup (dealer, index) ≠ none ↔
      (nid, (dealId dealer, Serialize.encodeNat index)) ∈ AsksState.init.evalDelivs
    rw [nodeAt_init]
    simp [Node.init, AsksState.init, Finmap.lookup_empty]
  | @step s0 s1 hv hstep ih =>
    cases hstep with
    | @addValidVote actor v =>
      intro nid dealer index
      by_cases hn : nid = actor <;> simpa [hn, Node.addValidVote] using ih nid dealer index
    | @propose actor v =>
      intro nid dealer index
      by_cases hn : nid = actor <;> simpa [hn, Node.propose] using ih nid dealer index
    | @deliver actor out =>
      intro nid dealer index
      by_cases hn : nid = actor <;> simpa [hn, Node.markReturned] using ih nid dealer index
    | @ofLocal _ _ result h he =>
      cases h with
      | @asksDelivEval actor e value _ _ _ hcall =>
        rename_i hvalue
        rw [List.mem_singleton.1 he]
        obtain ⟨dealer0, index0, heq⟩ := evalCalls_canonical f hv actor e hcall
        subst e
        intro nid dealer index
        rw [nodeAt_doAsksDelivEval_evalSet, asks_doAsksDelivEval]
        by_cases hn : nid = actor
        · subst nid
          rw [ite_eq_left rfl, asksHandleDelivEval_evalSet]
          have hdecode := Serialize.decodeNat_encodeNat index0 []
          simp only [List.append_nil] at hdecode
          rw [show (dealId dealer0).2 = [] by rfl, ite_eq_left rfl]
          simp only [hdecode, dealId, Prod.fst, Prod.snd]
          by_cases hk : (dealer, index) = (dealer0, index0)
          · obtain ⟨rfl, rfl⟩ := hk
            simp [Finmap.lookup_insert, AsksState.delivEval]
          · have heval : (dealId dealer, Serialize.encodeNat index) ≠
                (dealId dealer0, Serialize.encodeNat index0) := by
              intro hEq
              apply hk
              apply Prod.ext
              · exact congrArg (fun x => x.1.1) hEq
              · apply encodeNat_injective
                exact congrArg Prod.snd hEq
            rw [Finmap.lookup_insert_of_ne _ hk]
            have hfields : ¬(dealer = dealer0 ∧
                Serialize.encodeNat index = Serialize.encodeNat index0) := by
              rintro ⟨rfl, henc⟩
              apply hk
              exact Prod.ext rfl (encodeNat_injective henc)
            simpa only [AsksState.delivEval, List.mem_cons, Prod.mk.injEq,
              true_and, and_true, hfields, false_or, dealId] using ih actor dealer index
        · have hpair : (nid, (dealId dealer, Serialize.encodeNat index)) ≠
              (actor, (dealId dealer0, Serialize.encodeNat index0)) := by
            intro hEq
            exact hn (congrArg Prod.fst hEq)
          rw [ite_eq_right hn]
          simpa [AsksState.delivEval, hpair] using ih nid dealer index
      | @localStep actor =>
        rw [List.mem_singleton.1 he]
        intro nid dealer index
        rw [nodeAt_doLocalStep]
        exact ih nid dealer index
      | @asksActivate actor =>
        rw [List.mem_singleton.1 he]
        intro nid dealer index
        change (nodeAt f ((DasRound.impl f).doAsksActivate actor s0) nid).evalSet.lookup
            (dealer, index) ≠ none ↔ _ ∈ (s0.asks.activateAll actor _).evalDelivs
        rw [nodeAt_doAsksActivate_evalSet, evalDelivs_activateAll]
        exact ih nid dealer index
      | @asksDeal actor =>
        rw [List.mem_singleton.1 he]
        intro nid dealer index
        change (nodeAt f ((DasRound.impl f).doAsksDeal actor s0) nid).evalSet.lookup
            (dealer, index) ≠ none ↔ _ ∈ (s0.asks.dealAll actor _).evalDelivs
        rw [nodeAt_doAsksDeal_evalSet, evalDelivs_dealAll]
        exact ih nid dealer index
      | @asksReconstruct actor =>
        rw [List.mem_singleton.1 he]
        intro nid dealer index
        rw [nodeAt_doAsksReconstruct]
        change _ ↔ _ ∈ (s0.asks.reconstructAll actor _).evalDelivs
        rw [evalDelivs_reconstructAll]
        exact ih nid dealer index
      | @asksCallEval actor =>
        rw [List.mem_singleton.1 he]
        intro nid dealer index
        rw [nodeAt_doAsksCallEval]
        change _ ↔ _ ∈ (s0.asks.callEvalAll actor _).evalDelivs
        rw [evalDelivs_callEvalAll]
        exact ih nid dealer index
      | @asksDelivDeal actor d =>
        rw [List.mem_singleton.1 he]
        intro nid dealer index
        simpa [AsksState.delivDeal] using ih nid dealer index
      | @rbcActivate actor =>
        rw [List.mem_singleton.1 he]
        intro nid dealer index
        rw [nodeAt_doRbcActivate]
        simpa using ih nid dealer index
      | @rbcBroadcast actor =>
        rw [List.mem_singleton.1 he]
        intro nid dealer index
        rw [nodeAt_doRbcBroadcast]
        simpa using ih nid dealer index
      | @icgVote actor =>
        rw [List.mem_singleton.1 he]
        intro nid dealer index
        rw [nodeAt_doIcgVote]
        simpa using ih nid dealer index
      | @rbcDeliver actor i payload =>
        rw [List.mem_singleton.1 he]
        intro nid dealer index
        rw [nodeAt_doRbcDeliver_evalSet]
        simpa using ih nid dealer index
      | @icgOutput _ _ actor out =>
        rw [List.mem_singleton.1 he]
        intro nid dealer index
        by_cases hn : nid = actor
        · subst nid
          simpa [nodeAt, TroImpl.doIcgOutput, TroImpl.updateNode,
            TroImpl.setNode, TroImpl.node, DasRound.impl, Node.recvIcg] using ih actor dealer index
        · simpa [nodeAt, TroImpl.doIcgOutput, TroImpl.updateNode,
            TroImpl.setNode, TroImpl.node, DasRound.impl, Node.recvIcg,
            Finmap.lookup_insert_of_ne _ hn] using ih nid dealer index
      | asksAdversary h =>
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        cases h with
        | dealByz => rw [List.mem_singleton.1 he0]; simpa [AsksState.dealByz] using ih
        | reconsByz => rw [List.mem_singleton.1 he0]; simpa [AsksState.reconstruct] using ih
        | reveal =>
          obtain ⟨value, hvalue, rfl⟩ := List.mem_map.1 he0
          simpa [AsksState.reveal] using ih
      | rbcAdversary h =>
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        exact ih
      | icgAdversary h =>
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        exact ih
theorem das_round_node_asks_eval_set_correct {st : (DasRound.impl f).State}
    (hval : (DasRound.impl f).sem.ValidState st) :
    ∀ nid dealer index v,
      (nodeAt f st nid).evalSet.lookup (dealer, index) = some v →
        st.asks.evalOf (dealId dealer, Serialize.encodeNat index) = some v := by
  induction hval with
  | init =>
    intro nid dealer index v hlookup
    change (nodeAt f ((DasRound.impl f).init) nid).evalSet.lookup (dealer, index) = some v at hlookup
    rw [nodeAt_init] at hlookup
    simp [Node.init, Finmap.lookup_empty] at hlookup
  | @step s0 s1 hv hstep ih =>
    have hasks := (DasRound.impl f).step_asks_reachable hstep
    have hasksval := (DasRound.impl f).asks_valid_of_valid hv
    intro nid dealer index v hlookup
    have lift (hold : (nodeAt f s0 nid).evalSet.lookup (dealer, index) = some v) :
        s1.asks.evalOf (dealId dealer, Serialize.encodeNat index) = some v := by
      have holdValue := ih nid dealer index v hold
      have hmono := asks_eval_mono hasksval hasks
        (dealId dealer, Serialize.encodeNat index) (by simp [holdValue])
      simpa [holdValue] using hmono
    cases hstep with
    | @addValidVote actor value =>
      apply lift
      by_cases hn : nid = actor <;> simpa [hn, Node.addValidVote] using hlookup
    | @propose actor value =>
      apply lift
      by_cases hn : nid = actor <;> simpa [hn, Node.propose] using hlookup
    | @deliver actor out =>
      apply lift
      by_cases hn : nid = actor <;> simpa [hn, Node.markReturned] using hlookup
    | @ofLocal _ _ result h he =>
      cases h with
      | @asksDelivEval actor e value _ _ _ hcall =>
        rename_i hvalue
        rw [List.mem_singleton.1 he] at hasks lift hlookup ⊢
        obtain ⟨dealer0, index0, heq⟩ := evalCalls_canonical f hv actor e hcall
        subst e
        rw [nodeAt_doAsksDelivEval_evalSet] at hlookup
        by_cases hn : nid = actor
        · subst nid
          rw [ite_eq_left rfl, asksHandleDelivEval_evalSet] at hlookup
          have hdecode := Serialize.decodeNat_encodeNat index0 []
          simp only [List.append_nil] at hdecode
          rw [show (dealId dealer0).2 = [] by rfl, ite_eq_left rfl] at hlookup
          simp only [hdecode, dealId, Prod.fst, Prod.snd] at hlookup
          by_cases hk : (dealer, index) = (dealer0, index0)
          · obtain ⟨rfl, rfl⟩ := hk
            rw [Finmap.lookup_insert] at hlookup
            cases hlookup
            change (s0.asks.delivEval actor (dealId dealer, Serialize.encodeNat index)).evalOf (dealId dealer, Serialize.encodeNat index) = some v
            simpa [AsksState.delivEval, AsksState.evalOf, AsksState.valMap] using hvalue
          · rw [Finmap.lookup_insert_of_ne _ hk] at hlookup
            exact lift hlookup
        · rw [ite_eq_right hn] at hlookup
          exact lift hlookup
      | @asksDelivDeal actor d =>
        rw [List.mem_singleton.1 he] at hasks lift hlookup ⊢
        apply lift
        simpa using hlookup
      | @rbcDeliver actor i payload =>
        rw [List.mem_singleton.1 he] at hasks lift hlookup ⊢
        apply lift
        simpa using hlookup
      | @icgOutput _ _ actor out =>
        rw [List.mem_singleton.1 he] at hasks lift hlookup ⊢
        apply lift
        by_cases hn : nid = actor
        · subst nid
          simpa [nodeAt, TroImpl.doIcgOutput, TroImpl.updateNode,
            TroImpl.setNode, TroImpl.node, DasRound.impl, Node.recvIcg] using hlookup
        · simpa [nodeAt, TroImpl.doIcgOutput, TroImpl.updateNode,
            TroImpl.setNode, TroImpl.node, DasRound.impl, Node.recvIcg,
            Finmap.lookup_insert_of_ne _ hn] using hlookup
      | localStep
      | asksActivate | asksDeal | asksReconstruct | asksCallEval | rbcActivate | rbcBroadcast |
          icgVote =>
        rw [List.mem_singleton.1 he] at hasks lift hlookup ⊢
        apply lift
        simpa using hlookup
      | asksAdversary h =>
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        apply lift
        exact hlookup
      | rbcAdversary h =>
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        apply lift
        exact hlookup
      | icgAdversary h =>
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        apply lift
        exact hlookup
@[simp] private theorem valueOf_activateAll (st : RbcState) (actor : ℕ)
    (is : List RbcId) (i : RbcId) :
    (st.activateAll actor is).valueOf i = st.valueOf i := by
  induction is generalizing st with
  | nil => rfl
  | cons j is ih =>
    simp only [RbcState.activateAll, List.foldl_cons]
    change (RbcState.activateAll actor is (st.activate actor j)).valueOf i = st.valueOf i
    rw [ih]
    rfl

private theorem encodeRbcValue_injective : Function.Injective encodeRbcValue := by
  intro p q h
  have hdecode := congrArg decodeRbcValue h
  simpa only [decodeRbcValue_encodeRbcValue, Option.some.injEq] using hdecode

private theorem dealSet_mono_step {st st' : (DasRound.impl f).State}
    (hval : (DasRound.impl f).sem.ValidState st)
    (hstep : (DasRound.impl f).Step st st') (nid : ℕ) :
    (nodeAt f st nid).dealSet ⊆ (nodeAt f st' nid).dealSet := by
  intro dealer hdealer
  apply (das_round_node_asks_deal_set_correct f (.step hval hstep) nid dealer).2
  apply asks_deliv_deal_mono ((DasRound.impl f).step_asks_reachable hstep)
  exact (das_round_node_asks_deal_set_correct f hval nid dealer).1 hdealer

theorem das_round_rbc_input_inv {st : (DasRound.impl f).State}
    (hval : (DasRound.impl f).sem.ValidState st) :
    ∀ nid p, Byzantine.nodeAssump nid = .honest →
      st.rbc.valueOf (rbcId nid) = some (encodeRbcValue p) →
      (nodeAt f st nid).proposal = some p.1 ∧
        p.2 ⊆ (nodeAt f st nid).dealSet ∧ p.2.Nodup ∧
          Byzantine.IsWeakQuorum p.2 := by
  induction hval with
  | init =>
    intro nid p hh hinput
    change RbcState.init.valueOf (rbcId nid) = some (encodeRbcValue p) at hinput
    simp [RbcState.init, RbcState.valueOf, Finmap.lookup_empty] at hinput
  | @step s0 s1 hv hstep ih =>
    intro nid p hh hinput
    have liftOld (hold : s0.rbc.valueOf (rbcId nid) = some (encodeRbcValue p)) :
        (nodeAt f s1 nid).proposal = some p.1 ∧
          p.2 ⊆ (nodeAt f s1 nid).dealSet ∧ p.2.Nodup ∧
            Byzantine.IsWeakQuorum p.2 := by
      obtain ⟨hproposal, hsubset, hnodup, hquorum⟩ := ih nid p hh hold
      have hproposal' := das_round_proposal_mono f (Relation.ReflTransGen.single hstep)
        nid (by simp [hproposal])
      exact ⟨hproposal' ▸ hproposal,
        List.Subset.trans hsubset (dealSet_mono_step f hv hstep nid), hnodup, hquorum⟩
    cases hstep with
    | addValidVote | propose | deliver =>
      apply liftOld
      exact hinput
    | @ofLocal _ _ result h he =>
      cases h with
      | @rbcBroadcast actor =>
        rw [List.mem_singleton.1 he] at hinput liftOld ⊢
        change
          (s0.rbc.broadcastAll actor
            (match (nodeAt f s0 actor).proposal with
            | none => []
            | some v =>
              let deals := (nodeAt f s0 actor).dealSet.dedup
              if Byzantine.IsWeakQuorum deals then
                [([], encodeRbcValue (v, deals))]
              else [])).valueOf (rbcId nid) = some (encodeRbcValue p) at hinput
        cases hproposal : (nodeAt f s0 actor).proposal with
        | none =>
          simp [hproposal, RbcState.broadcastAll] at hinput
          exact liftOld hinput
        | some value =>
          let deals := (nodeAt f s0 actor).dealSet.dedup
          by_cases hquorum : Byzantine.IsWeakQuorum deals
          · simp only [hproposal] at hinput
            rw [ite_eq_left hquorum] at hinput
            simp only [RbcState.broadcastAll, List.foldl_cons, List.foldl_nil] at hinput
            by_cases hpre :
                (actor, (actor, ([] : ByteString))) ∈ s0.rbc.activations ∧
                  s0.rbc.valueOf (actor, []) = none
            · rw [ite_eq_left hpre, RbcState.valueOf_broadcast] at hinput
              by_cases hid : rbcId nid = (actor, [])
              · rw [ite_eq_left hid] at hinput
                have hp : p = (value, deals) := by
                  apply encodeRbcValue_injective
                  exact Option.some.inj hinput |>.symm
                subst p
                have hnid : nid = actor := congrArg Prod.fst hid
                subst nid
                rw [nodeAt_doRbcBroadcast]
                exact ⟨hproposal, List.dedup_subset (nodeAt f s0 actor).dealSet,
                  List.nodup_dedup _, hquorum⟩
              · rw [ite_eq_right hid] at hinput
                exact liftOld hinput
            · rw [ite_eq_right hpre] at hinput
              exact liftOld hinput
          · simp only [hproposal] at hinput
            rw [ite_eq_right hquorum] at hinput
            simpa [RbcState.broadcastAll] using liftOld hinput
      | rbcAdversary h =>
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        cases h with
        | @broadcastByz actor tag payload _ _ hbyz =>
          rename_i hnone
          rw [List.mem_singleton.1 he0] at hinput liftOld ⊢
          rw [RbcState.valueOf_broadcast] at hinput
          by_cases hid : rbcId nid = (actor, tag)
          · rw [ite_eq_left hid] at hinput
            have hnid : nid = actor := congrArg Prod.fst hid
            subst nid
            rw [Byzantine.node_is_byz_true, hh] at hbyz
            cases hbyz
          · rw [ite_eq_right hid] at hinput
            exact liftOld hinput
      | @rbcActivate actor =>
        rw [List.mem_singleton.1 he] at hinput liftOld ⊢
        change (s0.rbc.activateAll actor _).valueOf (rbcId nid) =
          some (encodeRbcValue p) at hinput
        rw [valueOf_activateAll] at hinput
        exact liftOld hinput
      | localStep | asksActivate | asksDeal | asksReconstruct | asksCallEval | asksDelivDeal |
          asksDelivEval | rbcDeliver | icgVote | icgOutput =>
        rw [List.mem_singleton.1 he] at hinput liftOld ⊢
        simpa using liftOld hinput
      | asksAdversary h =>
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        exact liftOld hinput
      | icgAdversary h =>
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        exact liftOld hinput
@[simp] private theorem rbc_doAddValidVote (st : (DasRound.impl f).State)
    (actor : ℕ) (v : ConsensusVal) :
    ((DasRound.impl f).doAddValidVote actor v st).rbc = st.rbc := rfl
@[simp] private theorem rbc_doPropose (st : (DasRound.impl f).State)
    (actor : ℕ) (v : ConsensusVal) :
    ((DasRound.impl f).doPropose actor v st).rbc = st.rbc := rfl
@[simp] private theorem rbc_doDeliver (st : (DasRound.impl f).State) (actor : ℕ) :
    ((DasRound.impl f).doDeliver actor st).rbc = st.rbc := rfl
@[simp] private theorem rbc_doAsksActivate (st : (DasRound.impl f).State) (actor : ℕ) :
    ((DasRound.impl f).doAsksActivate actor st).rbc = st.rbc := rfl
@[simp] private theorem rbc_doAsksDeal (st : (DasRound.impl f).State) (actor : ℕ) :
    ((DasRound.impl f).doAsksDeal actor st).rbc = st.rbc := rfl
@[simp] private theorem rbc_doAsksReconstruct (st : (DasRound.impl f).State) (actor : ℕ) :
    ((DasRound.impl f).doAsksReconstruct actor st).rbc = st.rbc := rfl
@[simp] private theorem rbc_doAsksCallEval (st : (DasRound.impl f).State) (actor : ℕ) :
    ((DasRound.impl f).doAsksCallEval actor st).rbc = st.rbc := rfl
@[simp] private theorem rbc_doAsksDelivDeal (st : (DasRound.impl f).State)
    (actor : ℕ) (d : DealId) :
    ((DasRound.impl f).doAsksDelivDeal actor d st).rbc = st.rbc := rfl
@[simp] private theorem rbc_doAsksDelivEval (st : (DasRound.impl f).State)
    (actor : ℕ) (e : EvalId) (value : ℕ) :
    ((DasRound.impl f).doAsksDelivEval actor e value st).rbc = st.rbc := rfl
@[simp] private theorem rbc_doIcgVote (st : (DasRound.impl f).State) (actor : ℕ) :
    ((DasRound.impl f).doIcgVote actor st).rbc = st.rbc := rfl
@[simp] private theorem rbc_doIcgOutput (st : (DasRound.impl f).State)
    (actor : ℕ) (out : List ℕ) :
    ((DasRound.impl f).doIcgOutput actor out st).rbc = st.rbc := rfl
@[simp] private theorem rbc_doRbcDeliver (st : (DasRound.impl f).State)
    (actor : ℕ) (i : RbcId) (payload : ByteString) :
    ((DasRound.impl f).doRbcDeliver actor i payload st).rbc = st.rbc.deliver actor i := rfl

@[simp] private theorem delivs_activateAll (st : RbcState) (actor : ℕ)
    (is : List RbcId) : (st.activateAll actor is).delivs = st.delivs := by
  induction is generalizing st with
  | nil => rfl
  | cons i is ih =>
    simp only [RbcState.activateAll, List.foldl_cons]
    change (RbcState.activateAll actor is (st.activate actor i)).delivs = st.delivs
    rw [ih]
    rfl

@[simp] private theorem delivs_broadcastAll (st : RbcState) (actor : ℕ)
    (bs : List (ByteString × ByteString)) : (st.broadcastAll actor bs).delivs = st.delivs := by
  induction bs generalizing st with
  | nil => rfl
  | cons b bs ih =>
    simp only [RbcState.broadcastAll, List.foldl_cons]
    split
    · change (RbcState.broadcastAll actor bs (st.broadcast (actor, b.1) b.2)).delivs = st.delivs
      rw [ih]
      rfl
    · exact ih st

@[simp] private theorem delivs_doRbcActivate (st : (DasRound.impl f).State) (actor : ℕ) :
    ((DasRound.impl f).doRbcActivate actor st).rbc.delivs = st.rbc.delivs := by
  rw [TroImpl.doRbcActivate, TroImpl.doCall]
  change (st.rbc.activateAll actor (participants.map rbcId)).delivs = st.rbc.delivs
  rw [delivs_activateAll]

@[simp] private theorem delivs_doRbcBroadcast (st : (DasRound.impl f).State) (actor : ℕ) :
    ((DasRound.impl f).doRbcBroadcast actor st).rbc.delivs = st.rbc.delivs := by
  rw [TroImpl.doRbcBroadcast, TroImpl.doCall]
  change (st.rbc.broadcastAll actor _).delivs = st.rbc.delivs
  rw [delivs_broadcastAll]

private theorem RbcDelivered_iff_of_delivs_eq {st st' : RbcState}
    (hval : rbcSem.ValidState st) (hreach : rbcSem.Reachable st st')
    (hdelivs : st'.delivs = st.delivs) (nid proposer : ℕ) :
    RbcDelivered st' nid proposer ↔ RbcDelivered st nid proposer := by
  rw [RbcDelivered, hdelivs]
  refine and_congr_right fun hdeliv => ?_
  obtain ⟨payload, hraw⟩ := Option.ne_none_iff_exists'.1
    (rbc_deliv_valid hval nid (rbcId proposer) hdeliv).2.2.2
  have hraw' := rbc_input_mono hreach (rbcId proposer) payload hraw
  simp [rbcValue, hraw, hraw']

private theorem asksHandleDelivDeal_rbcOutputs (s : Node) (d : DealId) (actor : ℕ) :
    ((DasRound.impl f).asksHandleDelivDeal actor d s).rbcOutputs = s.rbcOutputs := by
  change (if d.2 = [] then s.recvDeal d.1 else s).rbcOutputs = s.rbcOutputs
  split <;> rfl

private theorem asksHandleDelivEval_rbcOutputs (s : Node) (e : EvalId)
    (value actor : ℕ) :
    ((DasRound.impl f).asksHandleDelivEval actor e value s).rbcOutputs = s.rbcOutputs := by
  change
    (if e.1.2 = [] then
      match Serialize.decodeNat e.2 with
      | some (index, []) => s.recvHash e.1.1 index value
      | _ => s
    else s).rbcOutputs = s.rbcOutputs
  by_cases ht : e.1.2 = []
  · rw [ite_eq_left ht]
    cases hd : Serialize.decodeNat e.2 with
    | none => rfl
    | some p =>
      obtain ⟨index, rest⟩ := p
      cases rest <;> rfl
  · rw [ite_eq_right ht]

@[simp] private theorem nodeAt_doAsksDelivDeal_rbcOutputs
    (st : (DasRound.impl f).State) (actor : ℕ) (d : DealId) (nid : ℕ) :
    (nodeAt f ((DasRound.impl f).doAsksDelivDeal actor d st) nid).rbcOutputs =
      (nodeAt f st nid).rbcOutputs := by
  by_cases hn : nid = actor
  · subst nid
    simpa [nodeAt, TroImpl.doAsksDelivDeal, TroImpl.updateNode,
      TroImpl.setNode, TroImpl.node, Finmap.lookup_insert] using
        asksHandleDelivDeal_rbcOutputs f (nodeAt f st actor) d actor
  · simp [nodeAt, TroImpl.doAsksDelivDeal, TroImpl.updateNode,
      TroImpl.setNode, TroImpl.node, Finmap.lookup_insert_of_ne _ hn]

@[simp] private theorem nodeAt_doAsksDelivEval_rbcOutputs
    (st : (DasRound.impl f).State) (actor : ℕ) (e : EvalId) (value nid : ℕ) :
    (nodeAt f ((DasRound.impl f).doAsksDelivEval actor e value st) nid).rbcOutputs =
      (nodeAt f st nid).rbcOutputs := by
  by_cases hn : nid = actor
  · subst nid
    simpa [nodeAt, TroImpl.doAsksDelivEval, TroImpl.updateNode,
      TroImpl.setNode, TroImpl.node, Finmap.lookup_insert] using
        asksHandleDelivEval_rbcOutputs f (nodeAt f st actor) e value actor
  · simp [nodeAt, TroImpl.doAsksDelivEval, TroImpl.updateNode,
      TroImpl.setNode, TroImpl.node, Finmap.lookup_insert_of_ne _ hn]

private theorem rbcHandleDeliver_rbcOutputs (s : Node) (i : RbcId)
    (payload : ByteString) (actor : ℕ) :
    ((DasRound.impl f).rbcHandleDeliver actor i payload s).rbcOutputs =
      if i.2 = [] then
        match decodeRbcValue payload with
        | some (v, deals) => s.rbcOutputs.insert i.1 (v, deals)
        | none => s.rbcOutputs
      else s.rbcOutputs := by
  change
    (if i.2 = [] then
      match decodeRbcValue payload with
      | some (v, deals) => s.recvRbc i.1 v deals
      | none => s
    else s).rbcOutputs = _
  by_cases ht : i.2 = []
  · rw [ite_eq_left ht, ite_eq_left ht]
    cases hdecode : decodeRbcValue payload with
    | none => rfl
    | some p =>
      obtain ⟨v, deals⟩ := p
      rfl
  · rw [ite_eq_right ht, ite_eq_right ht]

private theorem nodeAt_doRbcDeliver_rbcOutputs
    (st : (DasRound.impl f).State) (actor : ℕ) (i : RbcId)
    (payload : ByteString) (nid : ℕ) :
    (nodeAt f ((DasRound.impl f).doRbcDeliver actor i payload st) nid).rbcOutputs =
      if nid = actor then
        ((DasRound.impl f).rbcHandleDeliver actor i payload (nodeAt f st actor)).rbcOutputs
      else (nodeAt f st nid).rbcOutputs := by
  by_cases hn : nid = actor
  · subst nid
    simp [nodeAt, TroImpl.doRbcDeliver, TroImpl.updateNode,
      TroImpl.setNode, TroImpl.node, Finmap.lookup_insert]
  · simp [nodeAt, TroImpl.doRbcDeliver, TroImpl.updateNode,
      TroImpl.setNode, TroImpl.node, Finmap.lookup_insert_of_ne _ hn, hn]

@[simp] private theorem rbcValue_doRbcDeliver
    (st : (DasRound.impl f).State) (actor : ℕ) (i : RbcId)
    (payload : ByteString) (proposer : ℕ) :
    rbcValue ((DasRound.impl f).doRbcDeliver actor i payload st).rbc proposer =
      rbcValue st.rbc proposer := rfl

theorem das_round_node_rbc_output_set_received {st : (DasRound.impl f).State}
    (hval : (DasRound.impl f).sem.ValidState st) :
    ∀ nid proposer, (nodeAt f st nid).rbcOutputs.lookup proposer ≠ none ↔
      RbcDelivered st.rbc nid proposer := by
  induction hval with
  | init =>
    intro nid proposer
    change (nodeAt f ((DasRound.impl f).init) nid).rbcOutputs.lookup proposer ≠ none ↔
      RbcDelivered ((DasRound.impl f).init).rbc nid proposer
    rw [nodeAt_init]
    simp [Node.init, RbcDelivered, TroImpl.init, RbcState.init,
      rbcValue, RbcState.valueOf, Finmap.lookup_empty]
  | @step s0 s1 hv hstep ih =>
    have hrbc := (DasRound.impl f).step_rbc_reachable hstep
    have hrbcval := (DasRound.impl f).rbc_valid_of_valid hv
    cases hstep with
    | @addValidVote actor v =>
      intro nid proposer
      by_cases hn : nid = actor <;>
        simpa [hn, Node.addValidVote, RbcDelivered] using ih nid proposer
    | @propose actor v =>
      intro nid proposer
      by_cases hn : nid = actor <;>
        simpa [hn, Node.propose, RbcDelivered] using ih nid proposer
    | @deliver actor out =>
      intro nid proposer
      by_cases hn : nid = actor <;>
        simpa [hn, Node.markReturned, RbcDelivered] using ih nid proposer
    | @ofLocal _ _ result h he =>
      cases h with
      | @rbcDeliver actor i payload _ _ _ hvalue =>
        rename_i hactive
        rw [List.mem_singleton.1 he] at hrbc ⊢
        intro nid proposer
        simp only [Prod.fst]
        rw [nodeAt_doRbcDeliver_rbcOutputs]
        rw [rbc_doRbcDeliver]
        by_cases hn : nid = actor
        · subst nid
          rw [ite_eq_left rfl, rbcHandleDeliver_rbcOutputs]
          obtain ⟨sender, tag⟩ := i
          by_cases ht : tag = []
          · subst tag
            cases hdecode : decodeRbcValue payload with
            | none =>
              by_cases hprop : proposer = sender
              · subst proposer
                simpa [hdecode, RbcDelivered, rbc_doRbcDeliver,
                  rbcValue, rbcId, hactive] using ih actor sender
              · have hne : rbcId proposer ≠ (sender, []) := by
                  intro hEq
                  exact hprop (congrArg Prod.fst hEq)
                simpa [hdecode, hprop, RbcDelivered, rbc_doRbcDeliver,
                  rbcValue, hne] using ih actor proposer
            | some q =>
              obtain ⟨v, deals⟩ := q
              by_cases hprop : proposer = sender
              · subst proposer
                simp [hdecode, Node.recvRbc, Finmap.lookup_insert,
                  RbcDelivered, rbc_doRbcDeliver, rbcValue_deliver, rbcValue, rbcId, hactive]
              · have hne : rbcId proposer ≠ (sender, []) := by
                  intro hEq
                  exact hprop (congrArg Prod.fst hEq)
                simpa [hdecode, Node.recvRbc,
                  Finmap.lookup_insert_of_ne _ hprop, RbcDelivered,
                  rbcValue, hne] using ih actor proposer
          · have hne : rbcId proposer ≠ (sender, tag) := by
              intro hEq
              apply ht
              exact congrArg Prod.snd hEq.symm
            simpa [ht, RbcDelivered, rbc_doRbcDeliver,
              rbcValue, hne] using ih actor proposer
        · have hne : (nid, rbcId proposer) ≠ (actor, i) := by
            intro hEq
            exact hn (congrArg Prod.fst hEq)
          simpa [ite_eq_right hn, RbcDelivered, rbc_doRbcDeliver,
            rbcValue, hne] using ih nid proposer
      | localStep | asksActivate | asksDeal | asksReconstruct | asksCallEval | icgVote =>
        rw [List.mem_singleton.1 he] at hrbc ⊢
        intro nid proposer
        simpa [RbcDelivered, rbcValue] using ih nid proposer
      | @asksDelivDeal actor d =>
        rw [List.mem_singleton.1 he] at hrbc ⊢
        intro nid proposer
        simpa [RbcDelivered, rbcValue] using ih nid proposer
      | @asksDelivEval actor e value =>
        rw [List.mem_singleton.1 he] at hrbc ⊢
        intro nid proposer
        simpa [RbcDelivered, rbcValue] using ih nid proposer
      | @icgOutput _ _ actor out =>
        rw [List.mem_singleton.1 he] at hrbc ⊢
        intro nid proposer
        by_cases hn : nid = actor
        · subst nid
          simpa [nodeAt, TroImpl.doIcgOutput, TroImpl.updateNode,
            TroImpl.setNode, TroImpl.node, DasRound.impl, Node.recvIcg,
            RbcDelivered, rbcValue] using ih actor proposer
        · simpa [nodeAt, TroImpl.doIcgOutput, TroImpl.updateNode,
            TroImpl.setNode, TroImpl.node, DasRound.impl, Node.recvIcg,
            Finmap.lookup_insert_of_ne _ hn, RbcDelivered, rbcValue] using ih nid proposer
      | @rbcActivate actor =>
        rw [List.mem_singleton.1 he] at hrbc ⊢
        intro nid proposer
        have ht := RbcDelivered_iff_of_delivs_eq hrbcval hrbc
          (delivs_doRbcActivate f s0 actor) nid proposer
        rw [ht]
        simpa using ih nid proposer
      | @rbcBroadcast actor =>
        rw [List.mem_singleton.1 he] at hrbc ⊢
        intro nid proposer
        have ht := RbcDelivered_iff_of_delivs_eq hrbcval hrbc
          (delivs_doRbcBroadcast f s0 actor) nid proposer
        rw [ht]
        simpa using ih nid proposer
      | asksAdversary h =>
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        intro nid proposer
        simpa [RbcDelivered, rbcValue] using ih nid proposer
      | rbcAdversary h =>
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        cases h
        rw [List.mem_singleton.1 he0] at hrbc ⊢
        intro nid proposer
        have ht := RbcDelivered_iff_of_delivs_eq hrbcval hrbc rfl nid proposer
        rw [ht]
        exact ih nid proposer
      | icgAdversary h =>
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        intro nid proposer
        simpa [RbcDelivered, rbcValue] using ih nid proposer
theorem das_round_node_rbc_output_set_correct {st : (DasRound.impl f).State}
    (hval : (DasRound.impl f).sem.ValidState st) :
    ∀ nid proposer p, (nodeAt f st nid).rbcOutputs.lookup proposer = some p →
      rbcValue st.rbc proposer = some p := by
  induction hval with
  | init =>
    intro nid proposer p hp
    change (nodeAt f ((DasRound.impl f).init) nid).rbcOutputs.lookup proposer = some p at hp
    rw [nodeAt_init] at hp
    simp [Node.init, Finmap.lookup_empty] at hp
  | @step s0 s1 hv hstep ih =>
    have hrbc := (DasRound.impl f).step_rbc_reachable hstep
    cases hstep with
    | @addValidVote actor v =>
      intro nid proposer p hp
      apply rbcValue_mono hrbc proposer p
      apply ih nid proposer p
      by_cases hn : nid = actor <;> simpa [hn, Node.addValidVote] using hp
    | @propose actor v =>
      intro nid proposer p hp
      apply rbcValue_mono hrbc proposer p
      apply ih nid proposer p
      by_cases hn : nid = actor <;> simpa [hn, Node.propose] using hp
    | @deliver actor out =>
      intro nid proposer p hp
      apply rbcValue_mono hrbc proposer p
      apply ih nid proposer p
      by_cases hn : nid = actor <;> simpa [hn, Node.markReturned] using hp
    | @ofLocal _ _ result h he =>
      cases h with
      | @rbcDeliver actor i payload _ _ _ hvalue =>
        rename_i hraw
        rw [List.mem_singleton.1 he] at hrbc ⊢
        intro nid proposer p hp
        simp only [Prod.fst] at hp ⊢
        rw [nodeAt_doRbcDeliver_rbcOutputs] at hp
        by_cases hn : nid = actor
        · subst nid
          rw [if_pos rfl, rbcHandleDeliver_rbcOutputs] at hp
          obtain ⟨sender, tag⟩ := i
          by_cases ht : tag = []
          · subst tag
            cases hdecode : decodeRbcValue payload with
            | none =>
              simp [hdecode] at hp
              change rbcValue s0.rbc proposer = some p
              exact ih actor proposer p hp
            | some q =>
              obtain ⟨v, deals⟩ := q
              simp [hdecode] at hp
              by_cases hprop : proposer = sender
              · subst proposer
                rw [Finmap.lookup_insert] at hp
                cases hp
                change rbcValue s0.rbc sender = some (v, deals)
                simp [rbcValue, rbcId, hraw, hdecode]
              · rw [Finmap.lookup_insert_of_ne _ hprop] at hp
                change rbcValue s0.rbc proposer = some p
                exact ih actor proposer p hp
          · simp [ht] at hp
            change rbcValue s0.rbc proposer = some p
            exact ih actor proposer p hp
        · rw [if_neg hn] at hp
          change rbcValue s0.rbc proposer = some p
          exact ih nid proposer p hp
      | localStep
      | asksActivate | asksDeal | asksReconstruct | asksCallEval | rbcActivate | rbcBroadcast |
          icgVote =>
        rw [List.mem_singleton.1 he] at hrbc ⊢
        intro nid proposer p hp
        apply rbcValue_mono hrbc proposer p
        apply ih nid proposer p
        simpa using hp
      | @asksDelivDeal actor d =>
        rw [List.mem_singleton.1 he] at hrbc ⊢
        intro nid proposer p hp
        apply rbcValue_mono hrbc proposer p
        apply ih nid proposer p
        simpa using hp
      | @asksDelivEval actor e value =>
        rw [List.mem_singleton.1 he] at hrbc ⊢
        intro nid proposer p hp
        apply rbcValue_mono hrbc proposer p
        apply ih nid proposer p
        simpa using hp
      | @icgOutput _ _ actor out =>
        rw [List.mem_singleton.1 he] at hrbc ⊢
        intro nid proposer p hp
        apply rbcValue_mono hrbc proposer p
        apply ih nid proposer p
        by_cases hn : nid = actor
        · subst nid
          simpa [nodeAt, TroImpl.doIcgOutput, TroImpl.updateNode,
            TroImpl.setNode, TroImpl.node, DasRound.impl, Node.recvIcg] using hp
        · simpa [nodeAt, TroImpl.doIcgOutput, TroImpl.updateNode,
            TroImpl.setNode, TroImpl.node, DasRound.impl, Node.recvIcg,
            Finmap.lookup_insert_of_ne _ hn] using hp
      | asksAdversary h =>
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        intro nid proposer p hp
        apply rbcValue_mono hrbc proposer p
        exact ih nid proposer p hp
      | rbcAdversary h =>
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        intro nid proposer p hp
        apply rbcValue_mono hrbc proposer p
        exact ih nid proposer p hp
      | icgAdversary h =>
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        intro nid proposer p hp
        apply rbcValue_mono hrbc proposer p
        exact ih nid proposer p hp
private def IcgVoteCondition (s : Node) (proposer : ℕ) : Prop :=
  match s.rbcOutputs.lookup proposer with
  | none => False
  | some (v, deals) =>
      v ∈ s.validVotes ∧ deals.Nodup ∧ Byzantine.IsWeakQuorum deals ∧
        deals ⊆ s.dealSet

private theorem rbcOutputs_mono_step {st st' : (DasRound.impl f).State}
    (hval : (DasRound.impl f).sem.ValidState st)
    (hstep : (DasRound.impl f).Step st st') :
    ∀ nid proposer p, (nodeAt f st nid).rbcOutputs.lookup proposer = some p →
      (nodeAt f st' nid).rbcOutputs.lookup proposer = some p := by
  intro nid proposer p hp
  cases hstep with
  | @addValidVote actor v =>
    by_cases hn : nid = actor <;> simpa [hn, Node.addValidVote] using hp
  | @propose actor v =>
    by_cases hn : nid = actor <;> simpa [hn, Node.propose] using hp
  | @deliver actor out =>
    by_cases hn : nid = actor <;> simpa [hn, Node.markReturned] using hp
  | @ofLocal _ _ result h he =>
    cases h with
    | @rbcDeliver actor i payload _ _ _ hactive =>
      rename_i hvalue
      rw [List.mem_singleton.1 he]
      rw [nodeAt_doRbcDeliver_rbcOutputs]
      by_cases hn : nid = actor
      · subst nid
        rw [ite_eq_left rfl, rbcHandleDeliver_rbcOutputs]
        obtain ⟨sender, tag⟩ := i
        by_cases ht : tag = []
        · subst tag
          simp only [Prod.snd, ite_eq_left rfl]
          cases hdecode : decodeRbcValue payload with
          | none => simpa [hdecode] using hp
          | some q =>
            obtain ⟨v, deals⟩ := q
            by_cases hprop : proposer = sender
            · subst proposer
              have htyped := das_round_node_rbc_output_set_correct f hval actor sender p hp
              simp [rbcValue, rbcId, hvalue, hdecode] at htyped
              have hpq : (v, deals) = p := htyped
              subst p
              simp [hdecode, Finmap.lookup_insert]
            · simpa [hdecode, Finmap.lookup_insert_of_ne _ hprop] using hp
        · simpa [ht] using hp
      · simpa [ite_eq_right hn] using hp
    | @asksDelivDeal actor d =>
      rw [List.mem_singleton.1 he]
      simpa using hp
    | @asksDelivEval actor e value =>
      rw [List.mem_singleton.1 he]
      simpa using hp
    | @icgOutput _ _ actor out =>
      rw [List.mem_singleton.1 he]
      by_cases hn : nid = actor
      · subst nid
        simpa [nodeAt, TroImpl.doIcgOutput, TroImpl.updateNode,
          TroImpl.setNode, TroImpl.node, DasRound.impl, Node.recvIcg] using hp
      · simpa [nodeAt, TroImpl.doIcgOutput, TroImpl.updateNode,
          TroImpl.setNode, TroImpl.node, DasRound.impl, Node.recvIcg,
          Finmap.lookup_insert_of_ne _ hn] using hp
    | localStep
    | asksActivate | asksDeal | asksReconstruct | asksCallEval | rbcActivate | rbcBroadcast |
        icgVote =>
      rw [List.mem_singleton.1 he]
      simpa using hp
    | asksAdversary h =>
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
      exact hp
    | rbcAdversary h =>
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
      exact hp
    | icgAdversary h =>
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
      exact hp

private theorem icgVoteCondition_mono_step {st st' : (DasRound.impl f).State}
    (hval : (DasRound.impl f).sem.ValidState st)
    (hstep : (DasRound.impl f).Step st st') (nid proposer : ℕ) :
    IcgVoteCondition (nodeAt f st nid) proposer →
      IcgVoteCondition (nodeAt f st' nid) proposer := by
  intro hcond
  cases hold : (nodeAt f st nid).rbcOutputs.lookup proposer with
  | none => simp [IcgVoteCondition, hold] at hcond
  | some p =>
    obtain ⟨v, deals⟩ := p
    have hnew := rbcOutputs_mono_step f hval hstep nid proposer (v, deals) hold
    rw [IcgVoteCondition, hnew]
    rw [IcgVoteCondition, hold] at hcond
    exact ⟨das_round_valid_vote_mono f (Relation.ReflTransGen.single hstep) nid hcond.1,
      hcond.2.1, hcond.2.2.1,
      List.Subset.trans hcond.2.2.2 (dealSet_mono_step f hval hstep nid)⟩

private theorem mem_validVotes_voteAll (st : IcgInst) (actor : ℕ) (reqs : List ℕ)
    (x : ℕ × ℕ) :
    x ∈ (st.voteAll actor reqs).validVotes →
      x ∈ st.validVotes ∨ (x.1 = actor ∧ x.2 ∈ reqs) := by
  induction reqs generalizing st with
  | nil => exact fun h => .inl h
  | cons proposer reqs ih =>
    simp only [IcgInst.voteAll, List.foldl_cons]
    by_cases hpart : proposer ∈ participants
    · rw [ite_eq_left hpart]
      intro hx
      rcases ih (st.addValidVote actor proposer) hx with hold | hnew
      · rcases List.mem_cons.1 hold with hfirst | hold
        · exact .inr ⟨congrArg Prod.fst hfirst,
            by rw [congrArg Prod.snd hfirst]; exact List.mem_cons_self⟩
        · exact .inl hold
      · exact .inr ⟨hnew.1, List.mem_cons_of_mem _ hnew.2⟩
    · rw [ite_eq_right hpart]
      intro hx
      rcases ih st hx with hold | hnew
      · exact .inl hold
      · exact .inr ⟨hnew.1, List.mem_cons_of_mem _ hnew.2⟩

private theorem icgVote_request_valid (actor proposer : ℕ) (s : Node)
    (h : proposer ∈ ((DasRound.impl f).icgVote actor s).2) :
    IcgVoteCondition s proposer := by
  change proposer ∈ participants.filter (fun proposer => DasRound.validRbcOutput s proposer) at h
  simp only [DasRound.validRbcOutput_eq] at h
  rw [List.mem_filter] at h
  cases hlookup : s.rbcOutputs.lookup proposer with
  | none => simp [IcgVoteCondition, hlookup] at h
  | some p =>
    obtain ⟨v, deals⟩ := p
    simpa [IcgVoteCondition, hlookup] using h.2

theorem das_round_icg_vote_inv {st : (DasRound.impl f).State}
    (hval : (DasRound.impl f).sem.ValidState st) :
    ∀ nid proposer, Byzantine.nodeAssump nid = .honest →
      (nid, proposer) ∈ st.icg.validVotes →
      match (nodeAt f st nid).rbcOutputs.lookup proposer with
      | none => False
      | some (v, deals) =>
          v ∈ (nodeAt f st nid).validVotes ∧ deals.Nodup ∧
            Byzantine.IsWeakQuorum deals ∧
              deals ⊆ (nodeAt f st nid).dealSet := by
  induction hval with
  | init =>
    intro nid proposer hh hvote
    change (nid, proposer) ∈ IcgInst.init.validVotes at hvote
    simpa [IcgInst.init] using hvote
  | @step s0 s1 hv hstep ih =>
    intro nid proposer hh hvote
    have liftOld (hold : (nid, proposer) ∈ s0.icg.validVotes) :
        IcgVoteCondition (nodeAt f s1 nid) proposer :=
      icgVoteCondition_mono_step f hv hstep nid proposer (ih nid proposer hh hold)
    cases hstep with
    | addValidVote | propose | deliver => exact liftOld hvote
    | @ofLocal _ _ result h he =>
      cases h with
      | @icgVote actor _ hhonest =>
        rw [List.mem_singleton.1 he] at hvote liftOld ⊢
        change (nid, proposer) ∈
          (s0.icg.voteAll actor
            ((DasRound.impl f).icgVote actor (nodeAt f s0 actor)).2).validVotes at hvote
        rcases mem_validVotes_voteAll _ _ _ _ hvote with hold | hnew
        · exact liftOld hold
        · have hn : nid = actor := hnew.1
          subst nid
          rw [nodeAt_doIcgVote]
          exact icgVote_request_valid f actor proposer (nodeAt f s0 actor) hnew.2
      | localStep | asksActivate | asksDeal | asksReconstruct | asksCallEval | asksDelivDeal |
          asksDelivEval | rbcActivate | rbcBroadcast | rbcDeliver | icgOutput =>
        rw [List.mem_singleton.1 he] at hvote liftOld ⊢
        exact liftOld hvote
      | asksAdversary h =>
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        exact liftOld hvote
      | rbcAdversary h =>
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        exact liftOld hvote
      | icgAdversary h =>
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        cases h <;> rw [List.mem_singleton.1 he0] at hvote liftOld ⊢ <;>
          exact liftOld hvote

@[simp] private theorem nodeAt_doAsksDelivDeal_asksActSent (st : (DasRound.impl f).State)
    (actor : ℕ) (d : DealId) (nid : ℕ) :
    (nodeAt f ((DasRound.impl f).doAsksDelivDeal actor d st) nid).asksActSent =
      (nodeAt f st nid).asksActSent := by
  by_cases hn : nid = actor
  · subst nid
    simp only [nodeAt, TroImpl.doAsksDelivDeal, TroImpl.updateNode, TroImpl.setNode,
      TroImpl.node, Finmap.lookup_insert, Option.getD_some, DasRound.impl]
    split <;> rfl
  · simp [nodeAt, TroImpl.doAsksDelivDeal, TroImpl.updateNode, TroImpl.setNode,
      TroImpl.node, Finmap.lookup_insert_of_ne _ hn]

@[simp] private theorem nodeAt_doAsksDelivEval_asksActSent (st : (DasRound.impl f).State)
    (actor : ℕ) (e : EvalId) (value nid : ℕ) :
    (nodeAt f ((DasRound.impl f).doAsksDelivEval actor e value st) nid).asksActSent =
      (nodeAt f st nid).asksActSent := by
  by_cases hn : nid = actor
  · subst nid
    simp only [nodeAt, TroImpl.doAsksDelivEval, TroImpl.updateNode, TroImpl.setNode,
      TroImpl.node, Finmap.lookup_insert, Option.getD_some, DasRound.impl, recvEval]
    split
    · cases Serialize.decodeNat e.2 with
      | none => rfl
      | some p =>
        obtain ⟨index, rest⟩ := p
        cases rest <;> rfl
    · rfl
  · simp [nodeAt, TroImpl.doAsksDelivEval, TroImpl.updateNode, TroImpl.setNode,
      TroImpl.node, Finmap.lookup_insert_of_ne _ hn]

@[simp] private theorem nodeAt_doRbcDeliver_asksActSent (st : (DasRound.impl f).State)
    (actor : ℕ) (i : RbcId) (payload : ByteString) (nid : ℕ) :
    (nodeAt f ((DasRound.impl f).doRbcDeliver actor i payload st) nid).asksActSent =
      (nodeAt f st nid).asksActSent := by
  by_cases hn : nid = actor
  · subst nid
    simp only [nodeAt, TroImpl.doRbcDeliver, TroImpl.updateNode, TroImpl.setNode,
      TroImpl.node, Finmap.lookup_insert, Option.getD_some, DasRound.impl, recvRbcOutput]
    split
    · cases decodeRbcValue payload <;> rfl
    · rfl
  · simp [nodeAt, TroImpl.doRbcDeliver, TroImpl.updateNode, TroImpl.setNode,
      TroImpl.node, Finmap.lookup_insert_of_ne _ hn]

@[simp] private theorem nodeAt_doIcgOutput_asksActSent (st : (DasRound.impl f).State)
    (actor : ℕ) (out : List ℕ) (nid : ℕ) :
    (nodeAt f ((DasRound.impl f).doIcgOutput actor out st) nid).asksActSent =
      (nodeAt f st nid).asksActSent := by
  by_cases hn : nid = actor
  · subst nid
    simp [nodeAt, TroImpl.doIcgOutput, TroImpl.updateNode, TroImpl.setNode,
      TroImpl.node, DasRound.impl, Node.recvIcg]
  · simp [nodeAt, TroImpl.doIcgOutput, TroImpl.updateNode, TroImpl.setNode,
      TroImpl.node, Finmap.lookup_insert_of_ne _ hn]

theorem das_round_asksActSent_inv {st : (DasRound.impl f).State}
    (hval : (DasRound.impl f).sem.ValidState st) (nid : ℕ) :
    (nodeAt f st nid).asksActSent = true →
      ∀ k ∈ participants, (nid, dealId k) ∈ st.asks.activations := by
  induction hval with
  | init =>
    intro h
    change (nodeAt f (DasRound.impl f).init nid).asksActSent = true at h
    rw [nodeAt_init] at h
    cases h
  | @step s0 s1 hv hstep ih =>
    intro h k hk
    have hmono := asks_activation_mono ((DasRound.impl f).step_asks_reachable hstep)
    cases hstep with
    | @addValidVote actor v =>
      exact hmono (ih (by by_cases hn : nid = actor <;> simpa [hn, Node.addValidVote] using h) k hk)
    | @propose actor v =>
      exact hmono (ih (by by_cases hn : nid = actor <;> simpa [hn, Node.propose] using h) k hk)
    | @deliver actor out =>
      exact hmono (ih (by by_cases hn : nid = actor <;> simpa [hn, Node.markReturned] using h) k hk)
    | @ofLocal _ _ result loc he =>
      cases loc with
      | @asksActivate actor _ _ _ =>
        rw [List.mem_singleton.1 he] at hmono h ⊢
        by_cases hn : nid = actor
        · subst nid
          by_cases hs : (nodeAt f s0 actor).asksActSent = true
          · exact hmono (ih hs k hk)
          · change (actor, dealId k) ∈
              (s0.asks.activateAll actor
                ((DasRound.impl f).asksActivate actor (nodeAt f s0 actor)).2).activations
            rw [AsksState.mem_activateAll]
            refine .inl ⟨rfl, ?_⟩
            change dealId k ∈ (if (nodeAt f s0 actor).asksActSent then (_, [])
              else (_, participants.map dealId)).2
            rw [ite_eq_right hs]
            exact List.mem_map.2 ⟨k, hk, rfl⟩
        · rw [nodeAt_doAsksActivate_eq, ite_eq_right hn] at h
          exact hmono (ih h k hk)
      | localStep | asksDeal | asksReconstruct | asksCallEval | asksDelivDeal | asksDelivEval |
          rbcActivate | rbcBroadcast | rbcDeliver | icgVote | icgOutput =>
        rw [List.mem_singleton.1 he] at hmono h ⊢
        exact hmono (ih (by simpa using h) k hk)
      | asksAdversary hA =>
        obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
        exact hmono (ih h k hk)
      | rbcAdversary hR =>
        obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
        exact hmono (ih h k hk)
      | icgAdversary hI =>
        obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
        exact hmono (ih h k hk)

theorem das_round_asksActSent_of_act {st : (DasRound.impl f).State}
    (hval : (DasRound.impl f).sem.ValidState st) (nid : ℕ) (d : DealId) :
    (nid, d) ∈ st.asks.activations → (nodeAt f st nid).asksActSent = true := by
  induction hval with
  | init =>
    intro h
    change (nid, d) ∈ AsksState.init.activations at h
    simpa [AsksState.init] using h
  | @step s0 s1 hv hstep ih =>
    intro h
    cases hstep with
    | @addValidVote actor v =>
      by_cases hn : nid = actor <;> simpa [hn, Node.addValidVote] using ih h
    | @propose actor v =>
      by_cases hn : nid = actor <;> simpa [hn, Node.propose] using ih h
    | @deliver actor out =>
      by_cases hn : nid = actor <;> simpa [hn, Node.markReturned] using ih h
    | @ofLocal _ _ result loc he =>
      cases loc with
      | @asksActivate actor =>
        rw [List.mem_singleton.1 he] at h ⊢
        change (nid, d) ∈ (s0.asks.activateAll actor _).activations at h
        rw [AsksState.mem_activateAll] at h
        rw [nodeAt_doAsksActivate_eq]
        rcases h with ⟨rfl, _⟩ | hold
        · simp only [↓reduceIte]
          split_ifs with hs
          · exact hs
          · rfl
        · split_ifs with hn hs
          · exact hs
          · rfl
          · exact ih hold
      | @asksDeal actor =>
        rw [List.mem_singleton.1 he] at h ⊢
        change (nid, d) ∈ (s0.asks.dealAll actor _).activations at h
        rw [(AsksState.activations_dealAll _ _ _).1] at h
        rw [nodeAt_doAsksDeal_asksActSent]
        exact ih h
      | @asksReconstruct actor =>
        rw [List.mem_singleton.1 he] at h ⊢
        change (nid, d) ∈ (s0.asks.reconstructAll actor _).activations at h
        rw [(AsksState.activations_reconstructAll _ _ _).1] at h
        rw [nodeAt_doAsksReconstruct]
        exact ih h
      | @asksCallEval actor =>
        rw [List.mem_singleton.1 he] at h ⊢
        change (nid, d) ∈ (s0.asks.callEvalAll actor _).activations at h
        rw [AsksState.activations_callEvalAll] at h
        rw [nodeAt_doAsksCallEval]
        exact ih h
      | localStep | asksDelivDeal | asksDelivEval | rbcActivate | rbcBroadcast | rbcDeliver |
          icgVote | icgOutput =>
        rw [List.mem_singleton.1 he] at h ⊢
        simpa using ih h
      | asksAdversary hA =>
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        cases hA with
        | dealByz => rw [List.mem_singleton.1 he0] at h; exact ih h
        | reconsByz => rw [List.mem_singleton.1 he0] at h; exact ih h
        | reveal =>
          obtain ⟨v, -, rfl⟩ := List.mem_map.1 he0
          exact ih h
      | rbcAdversary hR =>
        obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
        exact ih h
      | icgAdversary hI =>
        obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
        exact ih h

theorem das_round_dealSent_inv {st : (DasRound.impl f).State}
    (hval : (DasRound.impl f).sem.ValidState st) (nid : ℕ) :
    (nodeAt f st nid).dealSent = true → dealId nid ∈ st.asks.deals := by
  induction hval with
  | init =>
    intro h
    change (nodeAt f (DasRound.impl f).init nid).dealSent = true at h
    rw [nodeAt_init] at h
    cases h
  | @step s0 s1 hv hstep ih =>
    intro h
    have hmono := asks_deal_mono ((DasRound.impl f).step_asks_reachable hstep)
    cases hstep with
    | @addValidVote actor v =>
      exact hmono (ih (by by_cases hn : nid = actor <;> simpa [hn, Node.addValidVote] using h))
    | @propose actor v =>
      exact hmono (ih (by by_cases hn : nid = actor <;> simpa [hn, Node.propose] using h))
    | @deliver actor out =>
      exact hmono (ih (by by_cases hn : nid = actor <;> simpa [hn, Node.markReturned] using h))
    | @ofLocal _ _ result loc he =>
      cases loc with
      | @asksDeal actor _ hpart _ =>
        rw [List.mem_singleton.1 he] at hmono h ⊢
        rw [nodeAt_doAsksDeal_eq] at h
        by_cases hn : nid = actor
        · subst nid
          simp only [↓reduceIte] at h
          by_cases hd : (nodeAt f s0 actor).dealSent = true
          · exact hmono (ih hd)
          · split_ifs at h with hcond
            · have hact : (nodeAt f s0 actor).asksActSent = true := by
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
                exact hcond.1.2
              have ha := das_round_asksActSent_inv f hv actor hact actor hpart
              change dealId actor ∈
                (s0.asks.dealAll actor
                  ((DasRound.impl f).asksDeal actor (nodeAt f s0 actor)).2).deals
              simp only [DasRound.impl, hcond, ↓reduceIte, AsksState.dealAll, List.foldl_cons,
                List.foldl_nil, dealId] at ha ⊢
              by_cases hmem : (actor, ([] : ByteString)) ∈ s0.asks.deals
              · rw [ite_eq_right (by intro hc; exact hc.2 hmem)]
                exact hmem
              · rw [ite_eq_left ⟨ha, hmem⟩]
                exact List.mem_cons_self
            · exact absurd h hd
        · rw [ite_eq_right hn] at h
          exact hmono (ih h)
      | @asksDelivDeal actor d =>
        rw [List.mem_singleton.1 he] at hmono h ⊢
        apply hmono (ih _)
        by_cases hn : nid = actor
        · subst nid
          simp only [nodeAt, TroImpl.doAsksDelivDeal, TroImpl.updateNode, TroImpl.setNode,
            TroImpl.node, Finmap.lookup_insert, Option.getD_some, DasRound.impl] at h
          split at h <;> exact h
        · simpa [nodeAt, TroImpl.doAsksDelivDeal, TroImpl.updateNode, TroImpl.setNode,
            TroImpl.node, Finmap.lookup_insert_of_ne _ hn] using h
      | @asksDelivEval actor e value =>
        rw [List.mem_singleton.1 he] at hmono h ⊢
        apply hmono (ih _)
        by_cases hn : nid = actor
        · subst nid
          simp only [nodeAt, TroImpl.doAsksDelivEval, TroImpl.updateNode, TroImpl.setNode,
            TroImpl.node, Finmap.lookup_insert, Option.getD_some, DasRound.impl, recvEval] at h
          split at h
          · cases hd : Serialize.decodeNat e.2 with
            | none => rw [hd] at h; exact h
            | some p =>
              obtain ⟨index, rest⟩ := p
              cases hr : rest <;> rw [hd, hr] at h <;> exact h
          · exact h
        · simpa [nodeAt, TroImpl.doAsksDelivEval, TroImpl.updateNode, TroImpl.setNode,
            TroImpl.node, Finmap.lookup_insert_of_ne _ hn] using h
      | @rbcDeliver actor i payload =>
        rw [List.mem_singleton.1 he] at hmono h ⊢
        apply hmono (ih _)
        by_cases hn : nid = actor
        · subst nid
          simp only [nodeAt, TroImpl.doRbcDeliver, TroImpl.updateNode, TroImpl.setNode,
            TroImpl.node, Finmap.lookup_insert, Option.getD_some, DasRound.impl, recvRbcOutput] at h
          split at h
          · cases hd : decodeRbcValue payload <;> rw [hd] at h <;> exact h
          · exact h
        · simpa [nodeAt, TroImpl.doRbcDeliver, TroImpl.updateNode, TroImpl.setNode,
            TroImpl.node, Finmap.lookup_insert_of_ne _ hn] using h
      | @icgOutput _ _ actor out =>
        rw [List.mem_singleton.1 he] at hmono h ⊢
        apply hmono (ih _)
        by_cases hn : nid = actor
        · subst nid
          simpa [nodeAt, TroImpl.doIcgOutput, TroImpl.updateNode, TroImpl.setNode,
            TroImpl.node, DasRound.impl, Node.recvIcg] using h
        · simpa [nodeAt, TroImpl.doIcgOutput, TroImpl.updateNode, TroImpl.setNode,
            TroImpl.node, Finmap.lookup_insert_of_ne _ hn] using h
      | localStep | asksActivate | asksReconstruct | asksCallEval | rbcActivate | rbcBroadcast |
          icgVote =>
        rw [List.mem_singleton.1 he] at hmono h ⊢
        exact hmono (ih (by simpa using h))
      | asksAdversary hA =>
        obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
        exact hmono (ih h)
      | rbcAdversary hR =>
        obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
        exact hmono (ih h)
      | icgAdversary hI =>
        obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
        exact hmono (ih h)

end DasRound
