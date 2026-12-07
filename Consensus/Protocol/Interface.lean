import Consensus.Spec.MVA

open Semantics

/-! ### Implementations of MVA -/

section MVAImpl

variable [ConsensusInputConfig]

/-- An implementation of MVA, given by the local state of a node and its handlers. Every handler
takes the identifier of the node running it as first argument.

Nodes use two cryptographic functionalities: secret sharing (`AsksState`) and a collision-resistant
hash function (`CrhState`). Like `send`, the functions calling these functionalities return the
new local state of the node and a list of requests, so that several instances can be called at
once. -/
structure MvaImpl where
  NodeState : Type
  nodeInit : ℕ → NodeState
  /-- `v` becomes a valid value for the node to return. -/
  addValidVote : ℕ → ConsensusVal → NodeState → NodeState
  /-- The node proposes `v`. -/
  propose : ℕ → ConsensusVal → NodeState → NodeState
  /-- The node receives a message. -/
  handleMsg : ℕ → Message → NodeState → NodeState
  /-- A (possibly probabilistic) local computation step, which does not send messages. -/
  localStep : ℕ → NodeState → Dist NodeState
  localStep_valid : ∀ nid s, DistProbValid (localStep nid s)
  /-- The node sends messages: returns its new state (e.g. recording what has been sent) and the
  payloads of the messages to send. -/
  send : ℕ → NodeState → NodeState × List ByteString
  /-- Secret sharing: the deals the node activates. -/
  asksActivate : ℕ → NodeState → NodeState × List DealId
  /-- Secret sharing: the tags of the deals the node makes as dealer. -/
  asksDeal : ℕ → NodeState → NodeState × List ByteString
  /-- Secret sharing: the deals whose reconstruction the node requests. -/
  asksReconstruct : ℕ → NodeState → NodeState × List DealId
  /-- Secret sharing: the hashes `H(s || data)` the node requests. -/
  asksCallEval : ℕ → NodeState → NodeState × List EvalId
  /-- Hash function: the strings whose hash the node requests. -/
  crhCallEval : ℕ → NodeState → NodeState × List ByteString
  /-- Secret sharing: the node learns that a deal has been made. -/
  asksHandleDelivDeal : ℕ → DealId → NodeState → NodeState
  /-- Secret sharing: the node receives the value of a requested hash. -/
  asksHandleDelivEval : ℕ → EvalId → ℕ → NodeState → NodeState
  /-- Hash function: the node receives the digest of a requested string. -/
  crhHandleDelivEval : ℕ → ByteString → Digest → NodeState → NodeState
  /-- `some v` if the node can return `v` as consensus value, `none` otherwise. -/
  tryReturn : ℕ → NodeState → Option ConsensusVal
  /-- The node is informed that it has returned (the value given by `tryReturn`). -/
  markReturned : ℕ → NodeState → NodeState

/-- The global state of an implementation: the network, and the states of the secret sharing and
hash functionalities. -/
structure ImplState (NodeState : Type) extends NetState NodeState where
  asks : AsksState
  crh : CrhState

namespace MvaImpl

variable (I : MvaImpl)

abbrev State := ImplState I.NodeState

def init : I.State where
  nodes := ∅
  sent := []
  delivered := []
  localStepCount := ∅
  sendCount := ∅
  asksActivateCount := ∅
  asksDealCount := ∅
  asksReconstructCount := ∅
  asksCallEvalCount := ∅
  crhCallEvalCount := ∅
  tryReturnCount := ∅
  asks := AsksState.init
  crh := CrhState.init

/-- The local state of node `nid`. -/
def node (st : I.State) (nid : ℕ) : I.NodeState := (st.nodes.lookup nid).getD (I.nodeInit nid)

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

/-- Node `nid` is polled and returns (the value given by `tryReturn`), which increments its poll
count. -/
def doReturn (nid : ℕ) (st : I.State) : I.State :=
  { I.updateNode st nid (I.markReturned nid) with
    tryReturnCount := st.tryReturnCount.insert nid (st.tryReturnCountOf nid + 1) }

/-- Node `nid` is polled but is not ready to return, which only increments its poll count. -/
def doPollReturn (nid : ℕ) (st : I.State) : I.State :=
  { st with tryReturnCount := st.tryReturnCount.insert nid (st.tryReturnCountOf nid + 1) }

/-- Deliver `msg` to node `nid`. -/
def doDeliver (nid : ℕ) (msg : Message) (st : I.State) : I.State :=
  { I.updateNode st nid (I.handleMsg nid msg) with delivered := (nid, msg) :: st.delivered }

/-- Node `nid` moves to local state `s` by a local step, which increments its local step count. -/
def doLocalStep (nid : ℕ) (s : I.NodeState) (st : I.State) : I.State :=
  { I.setNode st nid s with
    localStepCount := st.localStepCount.insert nid (st.localStepCountOf nid + 1) }

/-- Node `nid` executes a local step. -/
def localStepDist (nid : ℕ) (st : I.State) : Dist I.State :=
  (I.localStep nid (I.node st nid)).map fun e => (I.doLocalStep nid e.1 st, e.2)

/-- Node `nid` sends the messages it wants to send, in its own name, which increments its send
count. -/
def doSend (nid : ℕ) (st : I.State) : I.State :=
  let r := I.send nid (I.node st nid)
  { I.setNode st nid r.1 with
    sent := r.2.map (nid, ·) ++ st.sent
    sendCount := st.sendCount.insert nid (st.sendCountOf nid + 1) }

/-- Node `nid` runs `call`, which returns its new local state and a list of requests, and the
requests are passed to `apply`. -/
def doCall {α : Type} (call : ℕ → I.NodeState → I.NodeState × List α)
    (apply : List α → I.State → I.State) (nid : ℕ) (st : I.State) : I.State :=
  let r := call nid (I.node st nid)
  apply r.2 (I.setNode st nid r.1)

/-- Node `nid` activates the deals it wants to activate, which increments its activation count. -/
def doAsksActivate (nid : ℕ) (st : I.State) : I.State :=
  I.doCall I.asksActivate (fun ds st => { st with
    asks := st.asks.activateAll nid ds
    asksActivateCount := st.asksActivateCount.insert nid (st.asksActivateCountOf nid + 1) }) nid st

/-- Node `nid` deals the secrets it wants to deal, which increments its deal count. -/
def doAsksDeal (nid : ℕ) (st : I.State) : I.State :=
  I.doCall I.asksDeal (fun tags st => { st with
    asks := st.asks.dealAll nid tags
    asksDealCount := st.asksDealCount.insert nid (st.asksDealCountOf nid + 1) }) nid st

/-- Node `nid` requests the reconstructions it wants, which increments its reconstruction count. -/
def doAsksReconstruct (nid : ℕ) (st : I.State) : I.State :=
  I.doCall I.asksReconstruct (fun ds st => { st with
    asks := st.asks.reconstructAll nid ds
    asksReconstructCount :=
      st.asksReconstructCount.insert nid (st.asksReconstructCountOf nid + 1) }) nid st

/-- Node `nid` requests the hashes of secrets it wants, which increments its evaluation count. -/
def doAsksCallEval (nid : ℕ) (st : I.State) : I.State :=
  I.doCall I.asksCallEval (fun es st => { st with
    asks := st.asks.callEvalAll nid es
    asksCallEvalCount := st.asksCallEvalCount.insert nid (st.asksCallEvalCountOf nid + 1) }) nid st

/-- Node `nid` requests the digests it wants, which increments its hash evaluation count. -/
def doCrhCallEval (nid : ℕ) (st : I.State) : I.State :=
  I.doCall I.crhCallEval (fun strs st => { st with
    crh := st.crh.callEvalAll nid strs
    crhCallEvalCount := st.crhCallEvalCount.insert nid (st.crhCallEvalCountOf nid + 1) }) nid st

/-- Node `nid` learns that deal `d` has been made. -/
def doAsksDelivDeal (nid : ℕ) (d : DealId) (st : I.State) : I.State :=
  { I.updateNode st nid (I.asksHandleDelivDeal nid d) with asks := st.asks.delivDeal nid d }

/-- Node `nid` receives the value `v` of the hash `e`. -/
def doAsksDelivEval (nid : ℕ) (e : EvalId) (v : ℕ) (st : I.State) : I.State :=
  { I.updateNode st nid (I.asksHandleDelivEval nid e v) with asks := st.asks.delivEval nid e }

/-- Node `nid` receives the digest `h` of `str`. -/
def doCrhDelivEval (nid : ℕ) (str : ByteString) (h : Digest) (st : I.State) : I.State :=
  { I.updateNode st nid (I.crhHandleDelivEval nid str h) with crh := st.crh.delivEval nid str }

/-- Byzantine node `nid` sends an arbitrary message. -/
def doByzSend (nid : ℕ) (payload : ByteString) (st : I.State) : I.State :=
  { st with sent := (nid, payload) :: st.sent }

/-- The secret sharing functionality takes an adversary-controlled step, with outcomes `D`. -/
def asksAdversaryDist (D : Dist AsksState) (st : I.State) : Dist I.State :=
  D.map fun e => ({ st with asks := e.1 }, e.2)

/-- Byzantine node `nid` evaluates the hash function on `str`. -/
def doCrhByzCall (nid : ℕ) (str : ByteString) (st : I.State) : I.State :=
  { st with crh := st.crh.byzCall nid str }

/-- The adversary fixes the digest of `str` to `h`. -/
def doCrhFix (str : ByteString) (h : Digest) (st : I.State) : I.State :=
  { st with crh := st.crh.fix str h }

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

theorem node_doReturn (nid : ℕ) (st : I.State) (n : ℕ) :
    I.node (I.doReturn nid st) n =
      if n = nid then I.markReturned nid (I.node st nid) else I.node st n :=
  I.node_updateNode _ _ _ _

theorem node_doDeliver (nid : ℕ) (msg : Message) (st : I.State) (n : ℕ) :
    I.node (I.doDeliver nid msg st) n =
      if n = nid then I.handleMsg nid msg (I.node st nid) else I.node st n :=
  I.node_updateNode _ _ _ _

theorem node_doLocalStep (nid : ℕ) (s : I.NodeState) (st : I.State) (n : ℕ) :
    I.node (I.doLocalStep nid s st) n = if n = nid then s else I.node st n :=
  I.node_setNode _ _ _ _

theorem node_doSend (nid : ℕ) (st : I.State) (n : ℕ) :
    I.node (I.doSend nid st) n = if n = nid then (I.send nid (I.node st nid)).1 else I.node st n :=
  I.node_setNode _ _ _ _

theorem node_doCall {α : Type} (call : ℕ → I.NodeState → I.NodeState × List α)
    (apply : List α → I.State → I.State) (happly : ∀ l st, (apply l st).nodes = st.nodes)
    (nid : ℕ) (st : I.State) (n : ℕ) :
    I.node (I.doCall call apply nid st) n =
      if n = nid then (call nid (I.node st nid)).1 else I.node st n := by
  rw [← I.node_setNode]
  simp only [doCall, node, happly]

theorem node_doAsksActivate (nid : ℕ) (st : I.State) (n : ℕ) :
    I.node (I.doAsksActivate nid st) n =
      if n = nid then (I.asksActivate nid (I.node st nid)).1 else I.node st n :=
  I.node_doCall _ _ (fun _ _ => rfl) _ _ _

theorem node_doAsksDeal (nid : ℕ) (st : I.State) (n : ℕ) :
    I.node (I.doAsksDeal nid st) n =
      if n = nid then (I.asksDeal nid (I.node st nid)).1 else I.node st n :=
  I.node_doCall _ _ (fun _ _ => rfl) _ _ _

theorem node_doAsksReconstruct (nid : ℕ) (st : I.State) (n : ℕ) :
    I.node (I.doAsksReconstruct nid st) n =
      if n = nid then (I.asksReconstruct nid (I.node st nid)).1 else I.node st n :=
  I.node_doCall _ _ (fun _ _ => rfl) _ _ _

theorem node_doAsksCallEval (nid : ℕ) (st : I.State) (n : ℕ) :
    I.node (I.doAsksCallEval nid st) n =
      if n = nid then (I.asksCallEval nid (I.node st nid)).1 else I.node st n :=
  I.node_doCall _ _ (fun _ _ => rfl) _ _ _

theorem node_doCrhCallEval (nid : ℕ) (st : I.State) (n : ℕ) :
    I.node (I.doCrhCallEval nid st) n =
      if n = nid then (I.crhCallEval nid (I.node st nid)).1 else I.node st n :=
  I.node_doCall _ _ (fun _ _ => rfl) _ _ _

theorem node_doAsksDelivDeal (nid : ℕ) (d : DealId) (st : I.State) (n : ℕ) :
    I.node (I.doAsksDelivDeal nid d st) n =
      if n = nid then I.asksHandleDelivDeal nid d (I.node st nid) else I.node st n :=
  I.node_updateNode _ _ _ _

theorem node_doAsksDelivEval (nid : ℕ) (e : EvalId) (v : ℕ) (st : I.State) (n : ℕ) :
    I.node (I.doAsksDelivEval nid e v st) n =
      if n = nid then I.asksHandleDelivEval nid e v (I.node st nid) else I.node st n :=
  I.node_updateNode _ _ _ _

theorem node_doCrhDelivEval (nid : ℕ) (str : ByteString) (h : Digest) (st : I.State) (n : ℕ) :
    I.node (I.doCrhDelivEval nid str h st) n =
      if n = nid then I.crhHandleDelivEval nid str h (I.node st nid) else I.node st n :=
  I.node_updateNode _ _ _ _

theorem localStepDist_valid (nid : ℕ) (st : I.State) : DistProbValid (I.localStepDist nid st) :=
  dist_prob_valid_map_fst (fun s => I.doLocalStep nid s st) (I.localStep_valid nid (I.node st nid))

variable [ConsensusParticipant] [ConsensusParticipantIsByz] [AsksConfig]

/-- The local steps of the implementation: all steps except `addValidVote` and `propose`.

Honest nodes deliver messages, take local steps, send messages, call the functionalities, receive
their results, and are polled for returning without being ready (`pollReturn`; a poll of a ready
node is the `return` step). Byzantine nodes have no meaningful local state (the adversary already
sees the whole system state); they can only send arbitrary messages (in their own name) and
evaluate the hash function (`crhByzCall`, recorded to bound their number of evaluations). The
adversary also controls the steps of the functionalities that are not triggered by honest nodes. -/
inductive LocalProbStep : I.State → Dist I.State → Prop
  | deliver {nid msg st} : nid ∈ participants → nodeIsByz nid = false → msg ∈ st.sent →
      LocalProbStep st [(I.doDeliver nid msg st, 1)]
  | localStep {nid st} : nid ∈ participants → nodeIsByz nid = false →
      LocalProbStep st (I.localStepDist nid st)
  | send {nid st} : nid ∈ participants → nodeIsByz nid = false →
      LocalProbStep st [(I.doSend nid st, 1)]
  | asksActivate {nid st} : nid ∈ participants → nodeIsByz nid = false →
      LocalProbStep st [(I.doAsksActivate nid st, 1)]
  | asksDeal {nid st} : nid ∈ participants → nodeIsByz nid = false →
      LocalProbStep st [(I.doAsksDeal nid st, 1)]
  | asksReconstruct {nid st} : nid ∈ participants → nodeIsByz nid = false →
      LocalProbStep st [(I.doAsksReconstruct nid st, 1)]
  | asksCallEval {nid st} : nid ∈ participants → nodeIsByz nid = false →
      LocalProbStep st [(I.doAsksCallEval nid st, 1)]
  | crhCallEval {nid st} : nid ∈ participants → nodeIsByz nid = false →
      LocalProbStep st [(I.doCrhCallEval nid st, 1)]
  | asksDelivDeal {nid d st} : nid ∈ participants → nodeIsByz nid = false →
      (nid, d) ∈ st.asks.activations → d ∈ st.asks.deals →
      LocalProbStep st [(I.doAsksDelivDeal nid d st, 1)]
  | asksDelivEval {nid e v st} : nid ∈ participants → nodeIsByz nid = false →
      (nid, e) ∈ st.asks.evalCalls → st.asks.evalOf e = some v →
      LocalProbStep st [(I.doAsksDelivEval nid e v st, 1)]
  | crhDelivEval {nid str h st} : nid ∈ participants → nodeIsByz nid = false →
      (nid, str) ∈ st.crh.evalCalls → st.crh.evalOf str = some h →
      LocalProbStep st [(I.doCrhDelivEval nid str h st, 1)]
  | byzSend {nid payload st} : nid ∈ participants → nodeIsByz nid = true →
      LocalProbStep st [(I.doByzSend nid payload st, 1)]
  | asksAdversary {D st} : AsksProbLStep st.asks D → LocalProbStep st (I.asksAdversaryDist D st)
  | crhByzCall {nid str st} : nid ∈ participants → nodeIsByz nid = true →
      LocalProbStep st [(I.doCrhByzCall nid str st, 1)]
  | crhFix {str h st} : CrhFixable st.crh str h → LocalProbStep st [(I.doCrhFix str h st, 1)]
  | pollReturn {nid st} : nid ∈ participants → nodeIsByz nid = false →
      I.tryReturn nid (I.node st nid) = none → LocalProbStep st [(I.doPollReturn nid st, 1)]

/-- The steps of the implementation: `addValidVote` and `propose` by honest nodes, and the outcomes
of local steps. -/
inductive Step : I.State → I.State → Prop
  | addValidVote {nid v st} : nid ∈ participants → nodeIsByz nid = false →
      Step st (I.doAddValidVote nid v st)
  | propose {nid v st} : nid ∈ participants → nodeIsByz nid = false →
      Step st (I.doPropose nid v st)
  | «return» {nid v st} : nid ∈ participants → nodeIsByz nid = false →
      I.tryReturn nid (I.node st nid) = some v → Step st (I.doReturn nid st)
  | ofLocal {st D e} : I.LocalProbStep st D → e ∈ D → Step st e.1

def sem : Semantics I.State := ⟨I.init, I.Step⟩

/-- The probabilistic steps of the implementation. -/
inductive ProbStep : I.State → Dist I.State → Prop
  | addValidVote {nid v st} : nid ∈ participants → nodeIsByz nid = false →
      ProbStep st [(I.doAddValidVote nid v st, 1)]
  | propose {nid v st} : nid ∈ participants → nodeIsByz nid = false →
      ProbStep st [(I.doPropose nid v st, 1)]
  | «return» {nid v st} : nid ∈ participants → nodeIsByz nid = false →
      I.tryReturn nid (I.node st nid) = some v → ProbStep st [(I.doReturn nid st, 1)]
  | ofLocal {st D} : I.LocalProbStep st D → ProbStep st D

theorem localProbStep_valid {st : I.State} {D : Dist I.State} (h : I.LocalProbStep st D) :
    DistProbValid D := by
  cases h with
  | localStep => exact I.localStepDist_valid _ _
  | asksAdversary h =>
    exact dist_prob_valid_map_fst (fun a => { st with asks := a })
      (asksProbLSem.transition_valid _ _ h)
  | _ => exact dist_prob_valid_single _

def probSem : ProbSemantics I.sem where
  transition := I.ProbStep
  transition_valid st d h := by
    cases h with
    | addValidVote h1 h2 =>
      exact (single_transition_valid (sem := I.sem) (.addValidVote h1 h2)).1
    | propose h1 h2 => exact (single_transition_valid (sem := I.sem) (.propose h1 h2)).1
    | «return» h1 h2 h3 =>
      exact (single_transition_valid (sem := I.sem) (.return h1 h2 h3)).1
    | ofLocal h => exact I.localProbStep_valid h
  transition_reachable st d h := by
    cases h with
    | addValidVote h1 h2 =>
      exact (single_transition_valid (sem := I.sem) (.addValidVote h1 h2)).2
    | propose h1 h2 => exact (single_transition_valid (sem := I.sem) (.propose h1 h2)).2
    | «return» h1 h2 h3 =>
      exact (single_transition_valid (sem := I.sem) (.return h1 h2 h3)).2
    | ofLocal h => exact fun e he => Relation.ReflTransGen.single (Step.ofLocal h he)

/-! #### The functionalities evolve according to their specifications -/

theorem step_asks_reachable {st st' : I.State} (h : I.Step st st') :
    asksSem.Reachable st.asks st'.asks := by
  cases h with
  | addValidVote => exact .refl
  | propose => exact .refl
  | «return» => exact .refl
  | ofLocal h he =>
    cases h with
    | localStep =>
      obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
      exact .refl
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
      exact .single (AsksStep.delivDeal h1 h2 h3 h4)
    | asksDelivEval _ _ h3 h4 =>
      rw [List.mem_singleton.1 he]
      exact .single (AsksStep.delivEval h3 (by simp [h4]))
    | asksAdversary h =>
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
      exact asksProbLSem.transition_reachable _ _ h e0 he0
    | _ =>
      rw [List.mem_singleton.1 he]
      exact .refl

theorem step_crh_reachable {st st' : I.State} (h : I.Step st st') :
    crhSem.Reachable st.crh st'.crh := by
  cases h with
  | addValidVote => exact .refl
  | propose => exact .refl
  | «return» => exact .refl
  | ofLocal h he =>
    cases h with
    | localStep =>
      obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
      exact .refl
    | asksAdversary =>
      obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
      exact .refl
    | crhCallEval h1 h2 =>
      rw [List.mem_singleton.1 he]
      exact CrhState.callEvalAll_reachable h1 h2 _ _
    | crhDelivEval _ _ h3 h4 =>
      rw [List.mem_singleton.1 he]
      exact .single (CrhStep.delivEval h3 (by simp [h4]))
    | crhByzCall h1 h2 =>
      rw [List.mem_singleton.1 he]
      exact .single (CrhStep.byzCall h1 h2)
    | crhFix h =>
      rw [List.mem_singleton.1 he]
      exact .single (CrhStep.fix h)
    | _ =>
      rw [List.mem_singleton.1 he]
      exact .refl

/-- In a valid implementation state, the secret sharing functionality is in a valid state. -/
theorem asks_valid_of_valid {st : I.State} (h : I.sem.ValidState st) :
    asksSem.ValidState st.asks := by
  induction h with
  | init => exact .init
  | step _ hs ih => exact valid_reach_valid ih (I.step_asks_reachable hs)

/-- In a valid implementation state, the hash functionality is in a valid state. -/
theorem crh_valid_of_valid {st : I.State} (h : I.sem.ValidState st) :
    crhSem.ValidState st.crh := by
  induction h with
  | init => exact .init
  | step _ hs ih => exact valid_reach_valid ih (I.step_crh_reachable hs)

end MvaImpl

end MVAImpl
