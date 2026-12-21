import Consensus.Model.ConfigByzantine
import Consensus.Crypto.SecretSharing
import ConsensusCandidate.Specs.RBC
import ConsensusCandidate.Specs.ICG
import ConsensusCandidate.Specs.TRO

/-!
# Implementations of the threshold ranking oracle

Port of `specs/TRO.v` lines 739--852 (record `tro_impl`) and
`specs/das/DasRound.v` lines 28--428 (sections `ASKSApp` and `ASKSAppProps`).

`TroImpl` describes a per-node implementation of one threshold-ranking-oracle instance on top of
asynchronous secret sharing (ASKS), reliable broadcast (RBC), and one index-cover-gather instance
(ICG). Honest actions are handlers returning a new node state and batched functionality requests.

Differences from the Rocq development:
* The Rocq `asks_app` record and its `Prop`-valued preconditions/transitions are replaced by
  handlers, following `MvaImpl` and `MvaImplWithRBC`. Batched helpers drop requests whose
  functionality precondition fails.
* ASKS and RBC identifiers are the generalized `DealId`, `EvalId`, and `RbcId` used by the Lean
  functionalities. ICG is deliberately a single `IcgInst`, since this framework implements one
  TRO instance.
* Delivery is an external `Step`, alongside `addValidVote` and `propose`; it is not a local action
  refining an internal TRO step. `tryDeliver` supplies the output and `markDelivered` records it.
* The Rocq fields asserting that implementation operations are valid probabilistic steps are
  implied by the corresponding `Step` / `LocalProbStep` constructors and are omitted.
* Rocq's separate deliver precondition and result are combined as `tryDeliver`. `hasProposed`
  exposes the proposal precondition without fixing a node-state representation.
* TRO's `info` component is dropped, consistently with `ConsensusCandidate.Specs.TRO`.
* The deterministic local computation step `localStep` (which calls no functionality) is new, as
  in `IcgImpl`.
* `TroRefinement.refine_local` uses `TroRefinesLocalSteps`, restoring Rocq's TRO-specific
  intermediate permutation and shared-weight joint coupling. Generic MVA refinement remains
  ordered through `RefinesLocalSteps'`.
-/

open Semantics

section Framework

variable [ConsensusInputConfig]

/-- A per-node implementation of one TRO instance using ASKS, RBC, and ICG. -/
structure TroImpl where
  NodeState : Type
  nodeInit : ℕ → NodeState
  addValidVote : ℕ → ConsensusVal → NodeState → NodeState
  propose : ℕ → ConsensusVal → NodeState → NodeState
  /-- A deterministic local computation step, which calls no functionality. -/
  localStep : ℕ → NodeState → NodeState
  asksActivate : ℕ → NodeState → NodeState × List DealId
  asksDeal : ℕ → NodeState → NodeState × List ByteString
  asksReconstruct : ℕ → NodeState → NodeState × List DealId
  asksCallEval : ℕ → NodeState → NodeState × List EvalId
  asksHandleDelivDeal : ℕ → DealId → NodeState → NodeState
  asksHandleDelivEval : ℕ → EvalId → ℕ → NodeState → NodeState
  rbcActivate : ℕ → NodeState → NodeState × List RbcId
  rbcBroadcast : ℕ → NodeState → NodeState × List (ByteString × ByteString)
  rbcHandleDeliver : ℕ → RbcId → ByteString → NodeState → NodeState
  icgVote : ℕ → NodeState → NodeState × List ℕ
  icgHandleOutput : ℕ → List ℕ → NodeState → NodeState
  hasProposed : ℕ → NodeState → Bool
  tryDeliver : ℕ → NodeState → Option TroOutput
  markDelivered : ℕ → NodeState → NodeState

/-- The global state of a TRO implementation. -/
structure TroImplState (NodeState : Type) where
  nodes : Finmap fun _ : ℕ => NodeState
  asks : AsksState
  rbc : RbcState
  icg : IcgInst

namespace IcgInst

/-- Batched ICG votes. Requests for indices that are not participants are dropped. -/
def voteAll [ConsensusParticipant] (nid : ℕ) (reqs : List ℕ) (st : IcgInst) : IcgInst :=
  reqs.foldl (fun st nid' =>
    if nid' ∈ participants then st.addValidVote nid nid' else st) st

variable [ConsensusParticipant] [Byzantine.ConsensusCommittee]
  [Byzantine.ConsensusNodeAssump]

omit [ConsensusInputConfig] in
theorem voteAll_reachable {nid : ℕ} (hnid : nid ∈ participants)
    (hhonest : Byzantine.nodeAssump nid = .honest) (reqs : List ℕ) (st : IcgInst) :
    icgInstSem.Reachable st (st.voteAll nid reqs) := by
  induction reqs generalizing st with
  | nil => exact .refl
  | cons nid' reqs ih =>
    simp only [voteAll, List.foldl_cons]
    by_cases hpart : nid' ∈ participants
    · rw [ite_eq_left hpart]
      exact (Relation.ReflTransGen.single
        (IcgInst.Step.addValidVote hnid hhonest hpart)).trans (ih _)
    · rw [ite_eq_right hpart]
      exact ih _

end IcgInst

namespace TroImpl

variable (I : TroImpl)

abbrev State := TroImplState I.NodeState

def init : I.State where
  nodes := ∅
  asks := AsksState.init
  rbc := RbcState.init
  icg := IcgInst.init

/-- The local state of node `nid`. -/
def node (st : I.State) (nid : ℕ) : I.NodeState :=
  (st.nodes.lookup nid).getD (I.nodeInit nid)

def setNode (st : I.State) (nid : ℕ) (s : I.NodeState) : I.State :=
  { st with nodes := st.nodes.insert nid s }

def updateNode (st : I.State) (nid : ℕ) (f : I.NodeState → I.NodeState) : I.State :=
  I.setNode st nid (f (I.node st nid))

theorem node_setNode (st : I.State) (nid : ℕ) (s : I.NodeState) (nid' : ℕ) :
    I.node (I.setNode st nid s) nid' = if nid' = nid then s else I.node st nid' := by
  simp only [node, setNode]
  split_ifs with h
  · rw [h, Finmap.lookup_insert, Option.getD_some]
  · rw [Finmap.lookup_insert_of_ne _ h]

theorem node_eq_of_nodes {st st' : I.State} {nid : ℕ} {s : I.NodeState}
    (h : st'.nodes = st.nodes.insert nid s) (nid' : ℕ) :
    I.node st' nid' = if nid' = nid then s else I.node st nid' := by
  rw [← node_setNode]
  simp only [node, setNode, h]

def doAddValidVote (nid : ℕ) (v : ConsensusVal) (st : I.State) : I.State :=
  I.updateNode st nid (I.addValidVote nid v)

def doPropose (nid : ℕ) (v : ConsensusVal) (st : I.State) : I.State :=
  I.updateNode st nid (I.propose nid v)

/-- Node `nid` executes a local step. -/
def doLocalStep (nid : ℕ) (st : I.State) : I.State :=
  I.updateNode st nid (I.localStep nid)

@[simp] theorem asks_doLocalStep (nid : ℕ) (st : I.State) : (I.doLocalStep nid st).asks = st.asks :=
  rfl

@[simp] theorem rbc_doLocalStep (nid : ℕ) (st : I.State) : (I.doLocalStep nid st).rbc = st.rbc :=
  rfl

@[simp] theorem icg_doLocalStep (nid : ℕ) (st : I.State) : (I.doLocalStep nid st).icg = st.icg :=
  rfl

/-- Mark node `nid`'s TRO output as delivered. The output is supplied by `tryDeliver`. -/
def doDeliver (nid : ℕ) (st : I.State) : I.State :=
  I.updateNode st nid (I.markDelivered nid)

/-- Run a handler and pass its batched requests to a functionality. -/
def doCall {α : Type} (call : ℕ → I.NodeState → I.NodeState × List α)
    (apply : List α → I.State → I.State) (nid : ℕ) (st : I.State) : I.State :=
  let r := call nid (I.node st nid)
  apply r.2 (I.setNode st nid r.1)

def doAsksActivate (nid : ℕ) (st : I.State) : I.State :=
  I.doCall I.asksActivate (fun ds st => { st with asks := st.asks.activateAll nid ds }) nid st

def doAsksDeal (nid : ℕ) (st : I.State) : I.State :=
  I.doCall I.asksDeal (fun tags st => { st with asks := st.asks.dealAll nid tags }) nid st

def doAsksReconstruct (nid : ℕ) (st : I.State) : I.State :=
  I.doCall I.asksReconstruct (fun ds st => { st with asks := st.asks.reconstructAll nid ds }) nid st

def doAsksCallEval (nid : ℕ) (st : I.State) : I.State :=
  I.doCall I.asksCallEval (fun es st => { st with asks := st.asks.callEvalAll nid es }) nid st

def doAsksDelivDeal (nid : ℕ) (d : DealId) (st : I.State) : I.State :=
  { I.updateNode st nid (I.asksHandleDelivDeal nid d) with asks := st.asks.delivDeal nid d }

def doAsksDelivEval (nid : ℕ) (e : EvalId) (v : ℕ) (st : I.State) : I.State :=
  { I.updateNode st nid (I.asksHandleDelivEval nid e v) with asks := st.asks.delivEval nid e }

def doRbcActivate (nid : ℕ) (st : I.State) : I.State :=
  I.doCall I.rbcActivate (fun is st => { st with rbc := st.rbc.activateAll nid is }) nid st

def doRbcBroadcast (nid : ℕ) (st : I.State) : I.State :=
  I.doCall I.rbcBroadcast (fun bs st => { st with rbc := st.rbc.broadcastAll nid bs }) nid st

def doRbcDeliver (nid : ℕ) (i : RbcId) (v : ByteString) (st : I.State) : I.State :=
  { I.updateNode st nid (I.rbcHandleDeliver nid i v) with rbc := st.rbc.deliver nid i }

def doIcgVote [ConsensusParticipant] (nid : ℕ) (st : I.State) : I.State :=
  I.doCall I.icgVote (fun ns st => { st with icg := st.icg.voteAll nid ns }) nid st

def doIcgOutput (nid : ℕ) (out : List ℕ) (st : I.State) : I.State :=
  { I.updateNode st nid (I.icgHandleOutput nid out) with icg := st.icg.setOutput nid out }

theorem node_updateNode (st : I.State) (nid : ℕ) (f : I.NodeState → I.NodeState) (n : ℕ) :
    I.node (I.updateNode st nid f) n = if n = nid then f (I.node st nid) else I.node st n :=
  I.node_setNode _ _ _ _

theorem node_doAddValidVote (nid : ℕ) (v : ConsensusVal) (st : I.State) (n : ℕ) :
    I.node (I.doAddValidVote nid v st) n =
      if n = nid then I.addValidVote nid v (I.node st nid) else I.node st n :=
  I.node_updateNode _ _ _ _

theorem node_doPropose (nid : ℕ) (v : ConsensusVal) (st : I.State) (n : ℕ) :
    I.node (I.doPropose nid v st) n =
      if n = nid then I.propose nid v (I.node st nid) else I.node st n :=
  I.node_updateNode _ _ _ _

theorem node_doLocalStep (nid : ℕ) (st : I.State) (n : ℕ) :
    I.node (I.doLocalStep nid st) n =
      if n = nid then I.localStep nid (I.node st nid) else I.node st n :=
  I.node_updateNode _ _ _ _

theorem node_doDeliver (nid : ℕ) (st : I.State) (n : ℕ) :
    I.node (I.doDeliver nid st) n =
      if n = nid then I.markDelivered nid (I.node st nid) else I.node st n :=
  I.node_updateNode _ _ _ _

theorem node_doAsksActivate (nid : ℕ) (st : I.State) (n : ℕ) :
    I.node (I.doAsksActivate nid st) n =
      if n = nid then (I.asksActivate nid (I.node st nid)).1 else I.node st n :=
  I.node_setNode _ _ _ _

theorem node_doAsksDeal (nid : ℕ) (st : I.State) (n : ℕ) :
    I.node (I.doAsksDeal nid st) n =
      if n = nid then (I.asksDeal nid (I.node st nid)).1 else I.node st n :=
  I.node_setNode _ _ _ _

theorem node_doAsksReconstruct (nid : ℕ) (st : I.State) (n : ℕ) :
    I.node (I.doAsksReconstruct nid st) n =
      if n = nid then (I.asksReconstruct nid (I.node st nid)).1 else I.node st n :=
  I.node_setNode _ _ _ _

theorem node_doAsksCallEval (nid : ℕ) (st : I.State) (n : ℕ) :
    I.node (I.doAsksCallEval nid st) n =
      if n = nid then (I.asksCallEval nid (I.node st nid)).1 else I.node st n :=
  I.node_setNode _ _ _ _

theorem node_doRbcActivate (nid : ℕ) (st : I.State) (n : ℕ) :
    I.node (I.doRbcActivate nid st) n =
      if n = nid then (I.rbcActivate nid (I.node st nid)).1 else I.node st n :=
  I.node_setNode _ _ _ _

theorem node_doRbcBroadcast (nid : ℕ) (st : I.State) (n : ℕ) :
    I.node (I.doRbcBroadcast nid st) n =
      if n = nid then (I.rbcBroadcast nid (I.node st nid)).1 else I.node st n :=
  I.node_setNode _ _ _ _

theorem node_doAsksDelivDeal (nid : ℕ) (d : DealId) (st : I.State) (n : ℕ) :
    I.node (I.doAsksDelivDeal nid d st) n =
      if n = nid then I.asksHandleDelivDeal nid d (I.node st nid) else I.node st n :=
  I.node_updateNode _ _ _ _

theorem node_doAsksDelivEval (nid : ℕ) (e : EvalId) (v : ℕ) (st : I.State) (n : ℕ) :
    I.node (I.doAsksDelivEval nid e v st) n =
      if n = nid then I.asksHandleDelivEval nid e v (I.node st nid) else I.node st n :=
  I.node_updateNode _ _ _ _

theorem node_doRbcDeliver (nid : ℕ) (i : RbcId) (v : ByteString) (st : I.State) (n : ℕ) :
    I.node (I.doRbcDeliver nid i v st) n =
      if n = nid then I.rbcHandleDeliver nid i v (I.node st nid) else I.node st n :=
  I.node_updateNode _ _ _ _

theorem node_doIcgVote [ConsensusParticipant] (nid : ℕ) (st : I.State) (n : ℕ) :
    I.node (I.doIcgVote nid st) n =
      if n = nid then (I.icgVote nid (I.node st nid)).1 else I.node st n :=
  I.node_setNode _ _ _ _

theorem node_doIcgOutput (nid : ℕ) (out : List ℕ) (st : I.State) (n : ℕ) :
    I.node (I.doIcgOutput nid out st) n =
      if n = nid then I.icgHandleOutput nid out (I.node st nid) else I.node st n :=
  I.node_updateNode _ _ _ _

/-- The ASKS functionality takes an adversary-controlled step. -/
def asksAdversaryDist (D : Dist AsksState) (st : I.State) : Dist I.State :=
  D.map fun e => ({ st with asks := e.1 }, e.2)

/-- The RBC functionality takes an adversary-controlled step. -/
def rbcAdversaryDist (D : Dist RbcState) (st : I.State) : Dist I.State :=
  D.map fun e => ({ st with rbc := e.1 }, e.2)

/-- The ICG functionality takes an adversary-controlled step. -/
def icgAdversaryDist (D : Dist IcgInst) (st : I.State) : Dist I.State :=
  D.map fun e => ({ st with icg := e.1 }, e.2)

variable [ConsensusParticipant] [ConsensusParticipantIsByz] [AsksConfig]
  [Byzantine.ConsensusCommittee] [Byzantine.ConsensusNodeAssump]

/-- Internal actions of a TRO implementation. Delivery is intentionally not among them. -/
inductive LocalProbStep : I.State → Dist I.State → Prop
  | localStep {nid st} : nid ∈ participants → nodeIsByz nid = false →
      LocalProbStep st [(I.doLocalStep nid st, 1)]
  | asksActivate {nid st} : nid ∈ participants → nodeIsByz nid = false →
      LocalProbStep st [(I.doAsksActivate nid st, 1)]
  | asksDeal {nid st} : nid ∈ participants → nodeIsByz nid = false →
      LocalProbStep st [(I.doAsksDeal nid st, 1)]
  | asksReconstruct {nid st} : nid ∈ participants → nodeIsByz nid = false →
      LocalProbStep st [(I.doAsksReconstruct nid st, 1)]
  | asksCallEval {nid st} : nid ∈ participants → nodeIsByz nid = false →
      LocalProbStep st [(I.doAsksCallEval nid st, 1)]
  | asksDelivDeal {nid d st} : nid ∈ participants → nodeIsByz nid = false →
      (nid, d) ∈ st.asks.activations → d ∈ st.asks.deals →
      LocalProbStep st [(I.doAsksDelivDeal nid d st, 1)]
  | asksDelivEval {nid e v st} : nid ∈ participants → nodeIsByz nid = false →
      (nid, e) ∈ st.asks.evalCalls → st.asks.evalOf e = some v →
      LocalProbStep st [(I.doAsksDelivEval nid e v st, 1)]
  | rbcActivate {nid st} : nid ∈ participants → nodeIsByz nid = false →
      LocalProbStep st [(I.doRbcActivate nid st, 1)]
  | rbcBroadcast {nid st} : nid ∈ participants → nodeIsByz nid = false →
      LocalProbStep st [(I.doRbcBroadcast nid st, 1)]
  | rbcDeliver {nid i v st} : nid ∈ participants → nodeIsByz nid = false →
      (nid, i) ∈ st.rbc.activations → st.rbc.valueOf i = some v →
      LocalProbStep st [(I.doRbcDeliver nid i v st, 1)]
  | icgVote {nid st} : nid ∈ participants → Byzantine.nodeAssump nid = .honest →
      LocalProbStep st [(I.doIcgVote nid st, 1)]
  | icgOutput {core cover nid out st} : st.icg.core = some core → st.icg.cover = some cover →
      nid ∈ participants → Byzantine.nodeAssump nid = .honest → st.icg.outputs.lookup nid = none →
      core ⊆ out → out ⊆ cover → (∀ nid' ∈ out, (nid, nid') ∈ st.icg.validVotes) →
      LocalProbStep st [(I.doIcgOutput nid out st, 1)]
  | asksAdversary {D st} : AsksProbLStep st.asks D →
      LocalProbStep st (I.asksAdversaryDist D st)
  | rbcAdversary {D st} : RbcProbLStep st.rbc D →
      LocalProbStep st (I.rbcAdversaryDist D st)
  | icgAdversary {D st} : IcgInst.ProbLStep st.icg D →
      LocalProbStep st (I.icgAdversaryDist D st)

/-- External TRO operations and outcomes of internal actions. -/
inductive Step : I.State → I.State → Prop
  | addValidVote {nid v st} : nid ∈ participants → nodeIsByz nid = false →
      Step st (I.doAddValidVote nid v st)
  | propose {nid v st} : nid ∈ participants → nodeIsByz nid = false →
      I.hasProposed nid (I.node st nid) = false → Step st (I.doPropose nid v st)
  | deliver {nid out st} : nid ∈ participants → nodeIsByz nid = false →
      I.tryDeliver nid (I.node st nid) = some out → Step st (I.doDeliver nid st)
  | ofLocal {st D e} : I.LocalProbStep st D → e ∈ D → Step st e.1

def sem : Semantics I.State := ⟨I.init, I.Step⟩

inductive ProbStep : I.State → Dist I.State → Prop
  | addValidVote {nid v st} : nid ∈ participants → nodeIsByz nid = false →
      ProbStep st [(I.doAddValidVote nid v st, 1)]
  | propose {nid v st} : nid ∈ participants → nodeIsByz nid = false →
      I.hasProposed nid (I.node st nid) = false → ProbStep st [(I.doPropose nid v st, 1)]
  | deliver {nid out st} : nid ∈ participants → nodeIsByz nid = false →
      I.tryDeliver nid (I.node st nid) = some out → ProbStep st [(I.doDeliver nid st, 1)]
  | ofLocal {st D} : I.LocalProbStep st D → ProbStep st D

theorem localProbStep_valid {st : I.State} {D : Dist I.State} (h : I.LocalProbStep st D) :
    DistProbValid D := by
  cases h with
  | asksAdversary h =>
    exact dist_prob_valid_map_fst (fun a => { st with asks := a })
      (asksProbLSem.transition_valid _ _ h)
  | rbcAdversary h =>
    exact dist_prob_valid_map_fst (fun r => { st with rbc := r })
      (rbcProbLSem.transition_valid _ _ h)
  | icgAdversary h =>
    exact dist_prob_valid_map_fst (fun i => { st with icg := i })
      (icgInstProbLSem.transition_valid _ _ h)
  | _ => exact dist_prob_valid_single _

def probSem : ProbSemantics I.sem where
  transition := I.ProbStep
  transition_valid st d h := by
    cases h with
    | addValidVote h1 h2 =>
      exact (single_transition_valid (sem := I.sem) (.addValidVote h1 h2)).1
    | propose h1 h2 h3 =>
      exact (single_transition_valid (sem := I.sem) (.propose h1 h2 h3)).1
    | deliver h1 h2 h3 =>
      exact (single_transition_valid (sem := I.sem) (.deliver h1 h2 h3)).1
    | ofLocal h => exact I.localProbStep_valid h
  transition_reachable st d h := by
    cases h with
    | addValidVote h1 h2 =>
      exact (single_transition_valid (sem := I.sem) (.addValidVote h1 h2)).2
    | propose h1 h2 h3 =>
      exact (single_transition_valid (sem := I.sem) (.propose h1 h2 h3)).2
    | deliver h1 h2 h3 =>
      exact (single_transition_valid (sem := I.sem) (.deliver h1 h2 h3)).2
    | ofLocal h => exact fun e he => .single (.ofLocal h he)

/-! ### Projection onto the three functionalities -/

theorem step_asks_reachable {st st' : I.State} (h : I.Step st st') :
    asksSem.Reachable st.asks st'.asks := by
  cases h with
  | addValidVote | propose | deliver => exact .refl
  | ofLocal h he =>
    cases h with
    | asksActivate h1 h2 =>
      rw [List.mem_singleton.1 he]
      exact AsksState.activateAll_reachable h1 h2 _ _
    | asksDeal h1 h2 =>
      rw [List.mem_singleton.1 he]
      exact AsksState.dealAll_reachable h1 h2 _ _
    | asksReconstruct =>
      rw [List.mem_singleton.1 he]
      exact AsksState.reconstructAll_reachable _ _
    | asksCallEval h1 h2 =>
      rw [List.mem_singleton.1 he]
      exact AsksState.callEvalAll_reachable h1 h2 _ _
    | asksDelivDeal h1 h2 h3 h4 =>
      rw [List.mem_singleton.1 he]
      exact .single (.delivDeal h1 h2 h3 h4)
    | asksDelivEval _ _ h3 h4 =>
      rw [List.mem_singleton.1 he]
      exact .single (.delivEval h3 (by simp [h4]))
    | asksAdversary h =>
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
      exact asksProbLSem.transition_reachable _ _ h e0 he0
    | rbcAdversary =>
      obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
      exact .refl
    | icgAdversary =>
      obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
      exact .refl
    | _ =>
      rw [List.mem_singleton.1 he]
      exact .refl

theorem step_rbc_reachable {st st' : I.State} (h : I.Step st st') :
    rbcSem.Reachable st.rbc st'.rbc := by
  cases h with
  | addValidVote | propose | deliver => exact .refl
  | ofLocal h he =>
    cases h with
    | rbcActivate h1 h2 =>
      rw [List.mem_singleton.1 he]
      exact RbcState.activateAll_reachable h1 h2 _ _
    | rbcBroadcast h1 h2 =>
      rw [List.mem_singleton.1 he]
      exact RbcState.broadcastAll_reachable h1 h2 _ _
    | rbcDeliver h1 h2 h3 h4 =>
      rw [List.mem_singleton.1 he]
      exact .single (.deliver h1 h2 h3 (by simp [h4]))
    | rbcAdversary h =>
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
      exact rbcProbLSem.transition_reachable _ _ h e0 he0
    | asksAdversary =>
      obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
      exact .refl
    | icgAdversary =>
      obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
      exact .refl
    | _ =>
      rw [List.mem_singleton.1 he]
      exact .refl

theorem step_icg_reachable {st st' : I.State} (h : I.Step st st') :
    icgInstSem.Reachable st.icg st'.icg := by
  cases h with
  | addValidVote | propose | deliver => exact .refl
  | ofLocal h he =>
    cases h with
    | icgVote h1 h2 =>
      rw [List.mem_singleton.1 he]
      exact IcgInst.voteAll_reachable h1 h2 _ _
    | icgOutput h1 h2 h3 h4 h5 h6 h7 h8 =>
      rw [List.mem_singleton.1 he]
      exact .single (.output h1 h2 h3 h4 h5 h6 h7 h8)
    | icgAdversary h =>
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
      exact icgInstProbLSem.transition_reachable _ _ h e0 he0
    | asksAdversary =>
      obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
      exact .refl
    | rbcAdversary =>
      obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
      exact .refl
    | _ =>
      rw [List.mem_singleton.1 he]
      exact .refl

theorem asks_valid_of_valid {st : I.State} (h : I.sem.ValidState st) :
    asksSem.ValidState st.asks := by
  induction h with
  | init => exact .init
  | step _ hs ih => exact valid_reach_valid ih (I.step_asks_reachable hs)

theorem rbc_valid_of_valid {st : I.State} (h : I.sem.ValidState st) :
    rbcSem.ValidState st.rbc := by
  induction h with
  | init => exact .init
  | step _ hs ih => exact valid_reach_valid ih (I.step_rbc_reachable hs)

theorem icg_valid_of_valid {st : I.State} (h : I.sem.ValidState st) :
    icgInstSem.ValidState st.icg := by
  induction h with
  | init => exact .init
  | step _ hs ih => exact valid_reach_valid ih (I.step_icg_reachable hs)

/-- A distribution with constant projected state is reachable by splitting probabilities. -/
private theorem prob_reachable_split {T α : Type*} {sem : Semantics T}
    (P : ProbSemantics sem) (s : T) {D : Dist α} (hD : DistProbValid D) :
    P.Reachable [(s, 1)] (D.map fun e => (s, e.2)) := by
  have hs := ProbSemantics.Step.split (P := P) (d := [(s, 1)]) (d1 := []) (d2 := [])
    (s := (s, 1)) (l := D.map Prod.snd) rfl
    (fun x hx => by obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx; exact hD.1 e he) hD.2
  simpa [Function.comp_def] using Relation.ReflTransGen.single hs

/-- Lift deterministic reachability to singleton-distribution reachability. -/
private theorem prob_reachable_single_of_reachable {T : Type*} {sem : Semantics T}
    (P : ProbSemantics sem) (hdet : ∀ {s s'}, sem.step s s' → P.transition s [(s', 1)])
    {s s' : T} (h : sem.Reachable s s') : P.Reachable [(s, 1)] [(s', 1)] := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    refine ih.tail ?_
    simpa using ProbSemantics.Step.action (P := P) (d1 := []) (d2 := []) rfl (hdet hs)

private theorem asks_prob_l_to_prob {st : AsksState} {D : Dist AsksState}
    (h : AsksProbLStep st D) : AsksProbStep st D := by
  cases h with
  | dealByz h1 h2 h3 h4 => exact .det (.dealByz h1 h2 h3 h4)
  | reconsByz h1 h2 h3 => exact .det (.reconsByz h1 h2 h3)
  | reveal h1 h2 => exact .reveal h1 h2

private theorem rbc_prob_l_to_prob {st : RbcState} {D : Dist RbcState}
    (h : RbcProbLStep st D) : RbcProbStep st D := by
  cases h with
  | broadcastByz h1 h2 h3 => exact .det (.broadcastByz h1 h2 h3)

private theorem icg_prob_l_to_prob {st : IcgInst} {D : Dist IcgInst}
    (h : IcgInst.ProbLStep st D) : IcgInst.ProbStep st D := by
  cases h with
  | setCore h1 h2 h3 h4 => exact .det (.setCore h1 h2 h3 h4)
  | setCover h1 h2 h3 h4 => exact .det (.setCover h1 h2 h3 h4)

theorem probStep_asks_prob_reachable {st : I.State} {D : Dist I.State} (h : I.ProbStep st D) :
    asksProbSem.Reachable [(st.asks, 1)] (D.map fun e => (e.1.asks, e.2)) := by
  cases h with
  | addValidVote | propose | deliver => exact .refl
  | ofLocal h =>
    cases h with
    | asksActivate h1 h2 =>
      exact prob_reachable_single_of_reachable asksProbSem (fun h => .det h)
        (AsksState.activateAll_reachable h1 h2 _ _)
    | asksDeal h1 h2 =>
      exact prob_reachable_single_of_reachable asksProbSem (fun h => .det h)
        (AsksState.dealAll_reachable h1 h2 _ _)
    | asksReconstruct =>
      exact prob_reachable_single_of_reachable asksProbSem (fun h => .det h)
        (AsksState.reconstructAll_reachable _ _)
    | asksCallEval h1 h2 =>
      exact prob_reachable_single_of_reachable asksProbSem (fun h => .det h)
        (AsksState.callEvalAll_reachable h1 h2 _ _)
    | asksDelivDeal h1 h2 h3 h4 =>
      exact prob_reachable_single_of_reachable asksProbSem (fun h => .det h)
        (.single (.delivDeal h1 h2 h3 h4))
    | asksDelivEval _ _ h3 h4 =>
      exact prob_reachable_single_of_reachable asksProbSem (fun h => .det h)
        (.single (.delivEval h3 (by simp [h4])))
    | @asksAdversary D _ h =>
      have hs := ProbSemantics.Step.action (P := asksProbSem) (d := [(st.asks, 1)])
        (d1 := []) (d2 := []) (s := (st.asks, 1)) (s' := D) rfl (by
          change AsksProbStep st.asks D
          exact asks_prob_l_to_prob (st := st.asks) h)
      simpa [asksAdversaryDist, Function.comp_def] using Relation.ReflTransGen.single hs
    | rbcAdversary h =>
      simpa [rbcAdversaryDist, Function.comp_def] using
        prob_reachable_split asksProbSem st.asks (rbcProbLSem.transition_valid _ _ h)
    | icgAdversary h =>
      simpa [icgAdversaryDist, Function.comp_def] using
        prob_reachable_split asksProbSem st.asks (icgInstProbLSem.transition_valid _ _ h)
    | _ => exact .refl

theorem probStep_rbc_prob_reachable {st : I.State} {D : Dist I.State} (h : I.ProbStep st D) :
    rbcProbSem.Reachable [(st.rbc, 1)] (D.map fun e => (e.1.rbc, e.2)) := by
  cases h with
  | addValidVote | propose | deliver => exact .refl
  | ofLocal h =>
    cases h with
    | rbcActivate h1 h2 =>
      exact prob_reachable_single_of_reachable rbcProbSem (fun h => .det h)
        (RbcState.activateAll_reachable h1 h2 _ _)
    | rbcBroadcast h1 h2 =>
      exact prob_reachable_single_of_reachable rbcProbSem (fun h => .det h)
        (RbcState.broadcastAll_reachable h1 h2 _ _)
    | rbcDeliver h1 h2 h3 h4 =>
      exact prob_reachable_single_of_reachable rbcProbSem (fun h => .det h)
        (.single (.deliver h1 h2 h3 (by simp [h4])))
    | @rbcAdversary D _ h =>
      have hs := ProbSemantics.Step.action (P := rbcProbSem) (d := [(st.rbc, 1)])
        (d1 := []) (d2 := []) (s := (st.rbc, 1)) (s' := D) rfl (by
          change RbcProbStep st.rbc D
          exact rbc_prob_l_to_prob (st := st.rbc) h)
      simpa [rbcAdversaryDist, Function.comp_def] using Relation.ReflTransGen.single hs
    | asksAdversary h =>
      simpa [asksAdversaryDist, Function.comp_def] using
        prob_reachable_split rbcProbSem st.rbc (asksProbLSem.transition_valid _ _ h)
    | icgAdversary h =>
      simpa [icgAdversaryDist, Function.comp_def] using
        prob_reachable_split rbcProbSem st.rbc (icgInstProbLSem.transition_valid _ _ h)
    | _ => exact .refl

theorem probStep_icg_prob_reachable {st : I.State} {D : Dist I.State} (h : I.ProbStep st D) :
    icgInstProbSem.Reachable [(st.icg, 1)] (D.map fun e => (e.1.icg, e.2)) := by
  cases h with
  | addValidVote | propose | deliver => exact .refl
  | ofLocal h =>
    cases h with
    | icgVote h1 h2 =>
      exact prob_reachable_single_of_reachable icgInstProbSem (fun h => .det h)
        (IcgInst.voteAll_reachable h1 h2 _ _)
    | icgOutput h1 h2 h3 h4 h5 h6 h7 h8 =>
      exact prob_reachable_single_of_reachable icgInstProbSem (fun h => .det h)
        (.single (.output h1 h2 h3 h4 h5 h6 h7 h8))
    | @icgAdversary D _ h =>
      have hs := ProbSemantics.Step.action (P := icgInstProbSem) (d := [(st.icg, 1)])
        (d1 := []) (d2 := []) (s := (st.icg, 1)) (s' := D) rfl (by
          change IcgInst.ProbStep st.icg D
          exact icg_prob_l_to_prob (st := st.icg) h)
      simpa [icgAdversaryDist, Function.comp_def] using Relation.ReflTransGen.single hs
    | asksAdversary h =>
      simpa [asksAdversaryDist, Function.comp_def] using
        prob_reachable_split icgInstProbSem st.icg (asksProbLSem.transition_valid _ _ h)
    | rbcAdversary h =>
      simpa [rbcAdversaryDist, Function.comp_def] using
        prob_reachable_split icgInstProbSem st.icg (rbcProbLSem.transition_valid _ _ h)
    | _ => exact .refl

end TroImpl

/-- A shared-weight coupling between implementation and TRO distributions. -/
def TroJointCoupling {S : Type*} (refine : S → TroInst → Prop)
    (D : Dist S) (D' : Dist TroInst) : Prop :=
  ∃ R : Dist (S × TroInst),
    D = R.map (fun e => (e.1.1, e.2)) ∧
    D' = R.map (fun e => (e.1.2, e.2)) ∧
    R.Forall (fun e => refine e.1.1 e.1.2)

theorem troJointCoupling_iff_forall₂ {S : Type*} (refine : S → TroInst → Prop)
    (D : Dist S) (D' : Dist TroInst) :
    TroJointCoupling refine D D' ↔
      List.Forall₂ (fun e e' => refine e.1 e'.1 ∧ e.2 = e'.2) D D' := by
  constructor
  · rintro ⟨R, rfl, rfl, hR⟩
    induction R with
    | nil => exact .nil
    | cons e R ih =>
      rw [List.forall_cons] at hR
      exact .cons ⟨hR.1, rfl⟩ (ih hR.2)
  · intro h
    induction h with
    | nil => exact ⟨[], rfl, rfl, by simp⟩
    | @cons a b as bs hab _ ih =>
      obtain ⟨R, hleft, hright, hR⟩ := ih
      refine ⟨((a.1, b.1), a.2) :: R, ?_, ?_, ?_⟩
      · simp [hleft]
      · simp [hright, hab.2]
      · rw [List.forall_cons]
        exact ⟨hab.1, hR⟩

section TroLocalRefinement

variable [ConsensusParticipant] [ConsensusParticipantIsByz] [TroConfig]

/-- Literal TRO-local refinement contract from Rocq: a reachable target distribution may be
permuted before coupling it, with the joint distribution preserving the shared weights. -/
def TroRefinesLocalSteps {S : Type*} (refine : S → TroInst → Prop)
    (st : TroInst) (D : Dist S) : Prop :=
  ∃ D' D'' : Dist TroInst,
    troInstProbLSem.Reachable [(st, 1)] D' ∧
    D'.Perm D'' ∧
    TroJointCoupling refine D D''

theorem troRefinesLocalSteps_iff_permuted_forall₂ {S : Type*}
    (refine : S → TroInst → Prop) (st : TroInst) (D : Dist S) :
    TroRefinesLocalSteps refine st D ↔
      ∃ D' D'' : Dist TroInst,
        troInstProbLSem.Reachable [(st, 1)] D' ∧ D'.Perm D'' ∧
        List.Forall₂ (fun e e' => refine e.1 e'.1 ∧ e.2 = e'.2) D D'' := by
  simp only [TroRefinesLocalSteps, troJointCoupling_iff_forall₂]

theorem refinesLocalSteps_to_troRefinesLocalSteps {S : Type*}
    (refine : S → TroInst → Prop) (st : TroInst) (D : Dist S) :
    RefinesLocalSteps' troInstProbLSem refine st D → TroRefinesLocalSteps refine st D := by
  rintro ⟨D', hreach, hcorr⟩
  exact troRefinesLocalSteps_iff_permuted_forall₂ refine st D |>.2
    ⟨D', D', hreach, List.Perm.refl D', hcorr⟩

end TroLocalRefinement

variable [ConsensusParticipant] [ConsensusParticipantIsByz] [AsksConfig]
  [Byzantine.ConsensusCommittee] [Byzantine.ConsensusNodeAssump] [TroConfig]

/-- Refinement obligations for a TRO implementation.

The seven obligations correspond to the behavioral fields of Rocq's `tro_impl`; operation-validity
fields are represented by the implementation semantics itself. -/
structure TroRefinement (I : TroImpl) where
  refine : I.State → TroInst → Prop
  refine_init : refine I.init TroInst.init
  refine_add_valid_vote : ∀ nid v st st_tro,
    I.sem.ValidState st → troInstSem.ValidState st_tro → refine st st_tro →
    nid ∈ participants → nodeIsByz nid = false →
    refine (I.doAddValidVote nid v st) (st_tro.addValidVote nid v)
  propose_pre_iff : ∀ nid st st_tro,
    I.sem.ValidState st → troInstSem.ValidState st_tro → refine st st_tro →
    nid ∈ participants → nodeIsByz nid = false →
    (I.hasProposed nid (I.node st nid) = false ↔ TroInst.ProposePre nid st_tro)
  refine_propose : ∀ nid v st st_tro,
    I.sem.ValidState st → troInstSem.ValidState st_tro → refine st st_tro →
    nid ∈ participants → nodeIsByz nid = false →
    I.hasProposed nid (I.node st nid) = false →
    refine (I.doPropose nid v st) (st_tro.propose nid v)
  deliver_allowed : ∀ nid out st st_tro,
    I.sem.ValidState st → troInstSem.ValidState st_tro → refine st st_tro →
    nid ∈ participants → nodeIsByz nid = false →
    I.tryDeliver nid (I.node st nid) = some out →
    ∃ core cover, st_tro.core = some core ∧ st_tro.cover = some cover ∧
      TroInst.DeliverPre nid out core cover st_tro
  refine_deliver : ∀ nid out st st_tro,
    I.sem.ValidState st → troInstSem.ValidState st_tro → refine st st_tro →
    nid ∈ participants → nodeIsByz nid = false →
    I.tryDeliver nid (I.node st nid) = some out →
    refine (I.doDeliver nid st) (st_tro.deliver nid out)
  refine_local : ∀ st st_tro D,
    I.sem.ValidState st → troInstSem.ValidState st_tro → refine st st_tro →
    I.LocalProbStep st D → TroRefinesLocalSteps refine st_tro D

end Framework
