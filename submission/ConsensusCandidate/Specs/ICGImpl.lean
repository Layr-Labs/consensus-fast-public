import ConsensusCandidate.Specs.ICG
import ConsensusCandidate.Specs.RBCImpl

/-!
# Implementations of index cover gather

This file contains:
1. `IcgImpl`: an implementation of a single ICG instance (`IcgInst`). ICG can be implemented using
   only authenticated communication, so an implementation is a message-passing system over a
   `NetState` (see `Consensus.Model.Network`) that calls no functionality.
2. `IcgRefinement`: a refinement from such an implementation to the ICG specification.
3. `MvaImplWithRbcIcg`: an MVA implementation that may use the ICG functionality (`IcgState`, one
   instance per `IcgId`) in addition to the reliable broadcast, secret sharing and hash
   functionalities. It stacks ICG on top of `MvaImplWithRBC`, the way `MvaImplWithRBC` stacks
   reliable broadcast on top of `MvaImpl`.
4. `MvaWithRbcIcgRefinement`: a refinement from such an implementation to MVA.
5. `MvaImplWithRbcIcg.withIcg`: the `MvaImplWithRBC` obtained by implementing the ICG
   functionality with an `IcgImpl`, running one instance of it per activated `IcgId`. The first
   byte of each payload tells whether the message belongs to ICG (`0x00`, followed by the
   identifier of the instance and the payload of that instance) or to the protocol itself (any
   other byte, which is stripped).
-/

open Semantics Byzantine Serialize

/-! ### Single-instance implementations -/

/-- An implementation of a single ICG instance, given by the local state of a node and its
handlers. Every handler takes the identifier of the node running it as first argument. -/
structure IcgImpl where
  NodeState : Type
  nodeInit : ℕ → NodeState
  /-- The node considers the index `nid'` valid. -/
  addValidVote : ℕ → ℕ → NodeState → NodeState
  /-- The node receives a message. -/
  handleMsg : ℕ → Message → NodeState → NodeState
  /-- A deterministic local computation step, which does not send messages. -/
  localStep : ℕ → NodeState → NodeState
  /-- The node sends messages: returns its new state and the payloads of the messages to send. -/
  send : ℕ → NodeState → NodeState × List ByteString
  /-- `some out` if the node can output `out`, `none` otherwise. -/
  tryOutput : ℕ → NodeState → Option (List ℕ)
  /-- The node is informed that it has output (the value returned by `tryOutput`), so that it does
  not output again. -/
  markOutput : ℕ → NodeState → NodeState

namespace IcgImpl

variable (I : IcgImpl)

/-- The global state of an implementation: the network only. -/
abbrev State := NetState I.NodeState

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

def doAddValidVote (nid nid' : ℕ) (st : I.State) : I.State :=
  I.updateNode st nid (I.addValidVote nid nid')

/-- Node `nid` outputs (the value returned by `tryOutput`). -/
def doOutput (nid : ℕ) (st : I.State) : I.State :=
  I.updateNode st nid (I.markOutput nid)

/-- Deliver `msg` to node `nid`. -/
def doDeliver (nid : ℕ) (msg : Message) (st : I.State) : I.State :=
  { I.updateNode st nid (I.handleMsg nid msg) with delivered := (nid, msg) :: st.delivered }

/-- Node `nid` executes a local step, which increments its local step count. -/
def doLocalStep (nid : ℕ) (st : I.State) : I.State :=
  { I.updateNode st nid (I.localStep nid) with
    localStepCount := st.localStepCount.insert nid (st.localStepCountOf nid + 1) }

/-- Node `nid` sends the messages it wants to send, in its own name, which increments its send
count. -/
def doSend (nid : ℕ) (st : I.State) : I.State :=
  let r := I.send nid (I.node st nid)
  { I.setNode st nid r.1 with
    sent := r.2.map (nid, ·) ++ st.sent
    sendCount := st.sendCount.insert nid (st.sendCountOf nid + 1) }

/-- Byzantine node `nid` sends an arbitrary message. -/
def doByzSend (nid : ℕ) (payload : ByteString) (st : I.State) : I.State :=
  { st with sent := (nid, payload) :: st.sent }

theorem node_updateNode (st : I.State) (nid : ℕ) (f : I.NodeState → I.NodeState) (n : ℕ) :
    I.node (I.updateNode st nid f) n = if n = nid then f (I.node st nid) else I.node st n :=
  I.node_setNode _ _ _ _

theorem node_doAddValidVote (nid nid' : ℕ) (st : I.State) (n : ℕ) :
    I.node (I.doAddValidVote nid nid' st) n =
      if n = nid then I.addValidVote nid nid' (I.node st nid) else I.node st n :=
  I.node_updateNode _ _ _ _

theorem node_doOutput (nid : ℕ) (st : I.State) (n : ℕ) :
    I.node (I.doOutput nid st) n =
      if n = nid then I.markOutput nid (I.node st nid) else I.node st n :=
  I.node_updateNode _ _ _ _

theorem node_doDeliver (nid : ℕ) (msg : Message) (st : I.State) (n : ℕ) :
    I.node (I.doDeliver nid msg st) n =
      if n = nid then I.handleMsg nid msg (I.node st nid) else I.node st n :=
  I.node_updateNode _ _ _ _

theorem node_doLocalStep (nid : ℕ) (st : I.State) (n : ℕ) :
    I.node (I.doLocalStep nid st) n =
      if n = nid then I.localStep nid (I.node st nid) else I.node st n :=
  I.node_updateNode _ _ _ _

theorem node_doSend (nid : ℕ) (st : I.State) (n : ℕ) :
    I.node (I.doSend nid st) n =
      if n = nid then (I.send nid (I.node st nid)).1 else I.node st n :=
  I.node_setNode _ _ _ _

@[simp] theorem node_doByzSend (nid : ℕ) (payload : ByteString) (st : I.State) (n : ℕ) :
    I.node (I.doByzSend nid payload st) n = I.node st n := rfl

@[simp] theorem sent_doAddValidVote (nid nid' : ℕ) (st : I.State) :
    (I.doAddValidVote nid nid' st).sent = st.sent := rfl

@[simp] theorem sent_doOutput (nid : ℕ) (st : I.State) : (I.doOutput nid st).sent = st.sent := rfl

@[simp] theorem sent_doDeliver (nid : ℕ) (msg : Message) (st : I.State) :
    (I.doDeliver nid msg st).sent = st.sent := rfl

@[simp] theorem sent_doLocalStep (nid : ℕ) (st : I.State) : (I.doLocalStep nid st).sent = st.sent :=
  rfl

theorem sent_doSend (nid : ℕ) (st : I.State) :
    (I.doSend nid st).sent = (I.send nid (I.node st nid)).2.map (nid, ·) ++ st.sent := rfl

@[simp] theorem sent_doByzSend (nid : ℕ) (payload : ByteString) (st : I.State) :
    (I.doByzSend nid payload st).sent = (nid, payload) :: st.sent := rfl

variable [ConsensusParticipant] [ConsensusNodeAssump]

/-- The local steps of the implementation: all steps except `addValidVote`. Honest nodes deliver
messages, take local steps, and send messages; byzantine nodes send arbitrary messages (in their own
name). -/
inductive LocalProbStep : I.State → Dist I.State → Prop
  | deliver {nid msg st} : nid ∈ participants → nodeAssump nid = .honest → msg ∈ st.sent →
      LocalProbStep st [(I.doDeliver nid msg st, 1)]
  | localStep {nid st} : nid ∈ participants → nodeAssump nid = .honest →
      LocalProbStep st [(I.doLocalStep nid st, 1)]
  | send {nid st} : nid ∈ participants → nodeAssump nid = .honest →
      LocalProbStep st [(I.doSend nid st, 1)]
  | byzSend {nid payload st} : nid ∈ participants → nodeAssump nid = .byzantine →
      LocalProbStep st [(I.doByzSend nid payload st, 1)]

/-- The steps of the implementation: `addValidVote` by honest nodes (for participants), outputs of
honest nodes (when `tryOutput` succeeds), and the outcomes of local steps. -/
inductive Step : I.State → I.State → Prop
  | addValidVote {nid nid' st} : nid ∈ participants → nodeAssump nid = .honest →
      nid' ∈ participants → Step st (I.doAddValidVote nid nid' st)
  | output {nid out st} : nid ∈ participants → nodeAssump nid = .honest →
      I.tryOutput nid (I.node st nid) = some out → Step st (I.doOutput nid st)
  | ofLocal {st D e} : I.LocalProbStep st D → e ∈ D → Step st e.1

def sem : Semantics I.State := ⟨I.init, I.Step⟩

/-- The probabilistic steps of the implementation. -/
inductive ProbStep : I.State → Dist I.State → Prop
  | addValidVote {nid nid' st} : nid ∈ participants → nodeAssump nid = .honest →
      nid' ∈ participants → ProbStep st [(I.doAddValidVote nid nid' st, 1)]
  | output {nid out st} : nid ∈ participants → nodeAssump nid = .honest →
      I.tryOutput nid (I.node st nid) = some out → ProbStep st [(I.doOutput nid st, 1)]
  | ofLocal {st D} : I.LocalProbStep st D → ProbStep st D

theorem localProbStep_valid {st : I.State} {D : Dist I.State} (h : I.LocalProbStep st D) :
    DistProbValid D := by
  cases h <;> exact dist_prob_valid_single _

def probSem : ProbSemantics I.sem where
  transition := I.ProbStep
  transition_valid st d h := by
    cases h with
    | addValidVote h1 h2 h3 =>
      exact (single_transition_valid (sem := I.sem) (.addValidVote h1 h2 h3)).1
    | output h1 h2 h3 => exact (single_transition_valid (sem := I.sem) (.output h1 h2 h3)).1
    | ofLocal h => exact I.localProbStep_valid h
  transition_reachable st d h := by
    cases h with
    | addValidVote h1 h2 h3 =>
      exact (single_transition_valid (sem := I.sem) (.addValidVote h1 h2 h3)).2
    | output h1 h2 h3 => exact (single_transition_valid (sem := I.sem) (.output h1 h2 h3)).2
    | ofLocal h => exact fun e he => Relation.ReflTransGen.single (Step.ofLocal h he)

end IcgImpl

section IcgRefinement

variable [ConsensusParticipant] [ConsensusNodeAssump] [ConsensusCommittee]

/-- A refinement relation from the implementation `I` to the ICG specification (a single instance).
Starting from related valid states:
* `addValidVote` by an honest node must refine the corresponding ICG step;
* every local step (`IcgImpl.LocalProbStep`) must refine zero or more local ICG steps (fixing the
  core and the cover);
* if `tryOutput` returns `some out` for an honest node, then the ICG step in which the node outputs
  `out` is allowed, and refined by the implementation state in which the node has been informed of
  its output (`IcgImpl.doOutput`). -/
structure IcgRefinement (I : IcgImpl) where
  refine : I.State → IcgInst → Prop
  refine_init : refine I.init IcgInst.init
  refine_add_valid_vote : ∀ nid nid' st st_icg,
    I.sem.ValidState st → icgInstSem.ValidState st_icg → refine st st_icg →
    nid ∈ participants → nodeAssump nid = .honest → nid' ∈ participants →
    refine (I.doAddValidVote nid nid' st) (st_icg.addValidVote nid nid')
  refine_local : ∀ st st_icg D,
    I.sem.ValidState st → icgInstSem.ValidState st_icg → refine st st_icg →
    I.LocalProbStep st D → RefinesLocalSteps' icgInstProbLSem refine st_icg D
  refine_try_output : ∀ nid out st st_icg,
    I.sem.ValidState st → icgInstSem.ValidState st_icg → refine st st_icg →
    nid ∈ participants → nodeAssump nid = .honest → I.tryOutput nid (I.node st nid) = some out →
    (∃ core cover, st_icg.core = some core ∧ st_icg.cover = some cover ∧
        core ⊆ out ∧ out ⊆ cover) ∧
      st_icg.outputs.lookup nid = none ∧ (∀ nid' ∈ out, (nid, nid') ∈ st_icg.validVotes) ∧
      refine (I.doOutput nid st) (st_icg.setOutput nid out)

namespace IcgRefinement

variable {I : IcgImpl} (R : IcgRefinement I)

/-- If `tryOutput` returns `some out`, then outputting `out` is a valid ICG step. -/
theorem icg_step_of_try_output {nid : ℕ} {out : List ℕ} {st : I.State} {st_icg : IcgInst}
    (hval : I.sem.ValidState st) (hval_icg : icgInstSem.ValidState st_icg)
    (hrefine : R.refine st st_icg) (hnid : nid ∈ participants) (hhonest : nodeAssump nid = .honest)
    (hout : I.tryOutput nid (I.node st nid) = some out) :
    icgInstSem.step st_icg (st_icg.setOutput nid out) ∧
      R.refine (I.doOutput nid st) (st_icg.setOutput nid out) := by
  obtain ⟨⟨core, cover, h1, h2, h3, h4⟩, h5, h6, h7⟩ :=
    R.refine_try_output nid out st st_icg hval hval_icg hrefine hnid hhonest hout
  exact ⟨IcgInst.Step.output h1 h2 hnid hhonest h5 h3 h4 h6, h7⟩

end IcgRefinement

end IcgRefinement

/-! ### MVA implementations using reliable broadcast and ICG -/

section MvaImplWithRbcIcg

variable [ConsensusInputConfig]

/-- An MVA implementation that may also use the ICG functionality: on top of the handlers of
`MvaImplWithRBC`, a node can activate ICG instances, vote for indices in ICG instances (each
`(i, nid')` votes for `nid'` in instance `i`), and handle the outputs delivered by the
functionality. -/
structure MvaImplWithRbcIcg extends rbcBase : MvaImplWithRBC where
  icgActivate : ℕ → NodeState → NodeState × List IcgId
  icgAddValidVote : ℕ → NodeState → NodeState × List (IcgId × ℕ)
  /-- The node receives the output `out` of instance `i`. -/
  icgHandleOutput : ℕ → IcgId → List ℕ → NodeState → NodeState

namespace MvaImplWithRbcIcg

variable (J : MvaImplWithRbcIcg)

/-- The global state: the global state of the underlying `MvaImplWithRBC`, and the state of the ICG
functionality. -/
abbrev State := J.rbcBase.State × IcgState

def init : J.State := (J.rbcBase.init, IcgState.init)

/-- The local state of node `nid`. -/
abbrev node (st : J.State) (nid : ℕ) : J.NodeState := J.rbcBase.node st.1 nid

/-- Lift a step of the underlying implementation. -/
def lift (st : J.State) (st' : J.rbcBase.State) : J.State := (st', st.2)

def doIcgActivate (nid : ℕ) (st : J.State) : J.State :=
  let r := J.icgActivate nid (J.node st nid)
  ((J.base.setNode st.1.1 nid r.1, st.1.2), st.2.activateAll nid r.2)

def doIcgVote [ConsensusParticipant] (nid : ℕ) (st : J.State) : J.State :=
  let r := J.icgAddValidVote nid (J.node st nid)
  ((J.base.setNode st.1.1 nid r.1, st.1.2), st.2.voteAll nid r.2)

/-- Node `nid` receives the output `out` of instance `i`. -/
def doIcgOutput (nid : ℕ) (i : IcgId) (out : List ℕ) (st : J.State) : J.State :=
  ((J.base.updateNode st.1.1 nid (J.icgHandleOutput nid i out), st.1.2), st.2.output nid i out)

/-- The ICG functionality takes an adversary-controlled step, with outcomes `D`. -/
def icgAdversaryDist (D : Dist IcgState) (st : J.State) : Dist J.State :=
  D.map fun e => ((st.1, e.1), e.2)

def doAddValidVote (nid : ℕ) (v : ConsensusVal) (st : J.State) : J.State :=
  J.lift st (J.rbcBase.doAddValidVote nid v st.1)

def doPropose (nid : ℕ) (v : ConsensusVal) (st : J.State) : J.State :=
  J.lift st (J.rbcBase.doPropose nid v st.1)

def doReturn (nid : ℕ) (st : J.State) : J.State :=
  J.lift st (J.rbcBase.doReturn nid st.1)

variable [ConsensusParticipant] [ConsensusNodeAssump] [ConsensusCommittee] [AsksConfig]

/-- The local steps: those of the underlying implementation, and those involving the ICG
functionality. -/
inductive LocalProbStep : J.State → Dist J.State → Prop
  | base {st D} : J.rbcBase.LocalProbStep st.1 D →
      LocalProbStep st (D.map fun e => (J.lift st e.1, e.2))
  | icgActivate {nid st} : nid ∈ participants → nodeIsByz nid = false →
      LocalProbStep st [(J.doIcgActivate nid st, 1)]
  | icgVote {nid st} : nid ∈ participants → nodeIsByz nid = false →
      LocalProbStep st [(J.doIcgVote nid st, 1)]
  | icgOutput {nid i core cover out st} : nid ∈ participants → nodeIsByz nid = false →
      (nid, i) ∈ st.2.activations → (st.2.inst i).core = some core →
      (st.2.inst i).cover = some cover → (st.2.inst i).outputs.lookup nid = none →
      core ⊆ out → out ⊆ cover → (∀ nid' ∈ out, (nid, nid') ∈ (st.2.inst i).validVotes) →
      LocalProbStep st [(J.doIcgOutput nid i out st, 1)]
  | icgAdversary {D st} : IcgState.ProbLStep st.2 D → LocalProbStep st (J.icgAdversaryDist D st)

inductive Step : J.State → J.State → Prop
  | addValidVote {nid v st} : nid ∈ participants → nodeIsByz nid = false →
      Step st (J.doAddValidVote nid v st)
  | propose {nid v st} : nid ∈ participants → nodeIsByz nid = false →
      Step st (J.doPropose nid v st)
  | «return» {nid v st} : nid ∈ participants → nodeIsByz nid = false →
      J.tryReturn nid (J.node st nid) = some v → Step st (J.doReturn nid st)
  | ofLocal {st D e} : J.LocalProbStep st D → e ∈ D → Step st e.1

def sem : Semantics J.State := ⟨J.init, J.Step⟩

inductive ProbStep : J.State → Dist J.State → Prop
  | addValidVote {nid v st} : nid ∈ participants → nodeIsByz nid = false →
      ProbStep st [(J.doAddValidVote nid v st, 1)]
  | propose {nid v st} : nid ∈ participants → nodeIsByz nid = false →
      ProbStep st [(J.doPropose nid v st, 1)]
  | «return» {nid v st} : nid ∈ participants → nodeIsByz nid = false →
      J.tryReturn nid (J.node st nid) = some v → ProbStep st [(J.doReturn nid st, 1)]
  | ofLocal {st D} : J.LocalProbStep st D → ProbStep st D

theorem localProbStep_valid {st : J.State} {D : Dist J.State} (h : J.LocalProbStep st D) :
    DistProbValid D := by
  cases h with
  | base h => exact dist_prob_valid_map_fst _ (J.rbcBase.localProbStep_valid h)
  | icgAdversary h =>
    exact dist_prob_valid_map_fst (fun r => (st.1, r)) (icgProbLSem.transition_valid _ _ h)
  | _ => exact dist_prob_valid_single _

def probSem : ProbSemantics J.sem where
  transition := J.ProbStep
  transition_valid st d h := by
    cases h with
    | addValidVote h1 h2 =>
      exact (single_transition_valid (sem := J.sem) (.addValidVote h1 h2)).1
    | propose h1 h2 => exact (single_transition_valid (sem := J.sem) (.propose h1 h2)).1
    | «return» h1 h2 h3 =>
      exact (single_transition_valid (sem := J.sem) (.return h1 h2 h3)).1
    | ofLocal h => exact J.localProbStep_valid h
  transition_reachable st d h := by
    cases h with
    | addValidVote h1 h2 =>
      exact (single_transition_valid (sem := J.sem) (.addValidVote h1 h2)).2
    | propose h1 h2 => exact (single_transition_valid (sem := J.sem) (.propose h1 h2)).2
    | «return» h1 h2 h3 =>
      exact (single_transition_valid (sem := J.sem) (.return h1 h2 h3)).2
    | ofLocal h => exact fun e he => Relation.ReflTransGen.single (Step.ofLocal h he)

/-- The ICG functionality evolves according to its specification. -/
theorem step_icg_reachable {st st' : J.State} (h : J.Step st st') :
    icgSem.Reachable st.2 st'.2 := by
  cases h with
  | addValidVote => exact .refl
  | propose => exact .refl
  | «return» => exact .refl
  | ofLocal h he =>
    cases h with
    | base =>
      obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
      exact .refl
    | icgActivate h1 h2 =>
      rw [List.mem_singleton.1 he]
      exact IcgState.activateAll_reachable h1 ((node_is_byz_false _).1 h2) _ _
    | icgVote h1 h2 =>
      rw [List.mem_singleton.1 he]
      exact IcgState.voteAll_reachable h1 ((node_is_byz_false _).1 h2) _ _
    | icgOutput h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      rw [List.mem_singleton.1 he]
      exact .single (IcgState.Step.output h4 h5 h1 ((node_is_byz_false _).1 h2) h3 h6 h7 h8 h9)
    | icgAdversary h =>
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
      exact icgProbLSem.transition_reachable _ _ h e0 he0

/-- In a valid implementation state, the ICG functionality is in a valid state. -/
theorem icg_valid_of_valid {st : J.State} (h : J.sem.ValidState st) : icgSem.ValidState st.2 := by
  induction h with
  | init => exact .init
  | step _ hs ih => exact valid_reach_valid ih (J.step_icg_reachable hs)

end MvaImplWithRbcIcg

variable [ConsensusParticipant] [ConsensusNodeAssump] [ConsensusCommittee] [AsksConfig]

/-- A refinement relation from `J` to the MVA specification, with the same obligations as
`MvaRefinement`. -/
structure MvaWithRbcIcgRefinement (J : MvaImplWithRbcIcg) where
  refine : J.State → MvaState → Prop
  refine_init : refine J.init MvaState.init
  refine_add_valid_vote : ∀ nid v st st_mva,
    J.sem.ValidState st → mvaSem.ValidState st_mva → refine st st_mva →
    nid ∈ participants → nodeIsByz nid = false →
    refine (J.doAddValidVote nid v st) (st_mva.addValidVote nid v)
  refine_propose : ∀ nid v st st_mva,
    J.sem.ValidState st → mvaSem.ValidState st_mva → refine st st_mva →
    nid ∈ participants → nodeIsByz nid = false →
    refine (J.doPropose nid v st)
      (if nid ∈ st_mva.proposals.map Prod.fst then st_mva else st_mva.propose nid v)
  refine_local : ∀ st st_mva D,
    J.sem.ValidState st → mvaSem.ValidState st_mva → refine st st_mva →
    J.LocalProbStep st D → RefinesLocalSteps refine st_mva D
  refine_try_return : ∀ nid v st st_mva,
    J.sem.ValidState st → mvaSem.ValidState st_mva → refine st st_mva →
    nid ∈ participants → nodeIsByz nid = false → J.tryReturn nid (J.node st nid) = some v →
    st_mva.value = some v ∧ (nid, v) ∈ st_mva.validVotes ∧
      refine (J.doReturn nid st) (st_mva.addReturn nid)

end MvaImplWithRbcIcg

/-! ### Implementing ICG with an `IcgImpl` -/

/-! Payloads of `withIcg`: `0x00` followed by the serialized identifier of an ICG instance and a
payload of that instance, or any other byte followed by a payload of the protocol (`protoFrame`,
`protoPayload`, as in `ConsensusCandidate.Specs.RBCImpl`). The same framing is used for the identifiers of
the functionality instances of the TRO instances in `MvaImplWithRbcTro.withTro`. -/

/-- The byte string carrying the byte string `q` of instance `i` (of ICG, or of TRO). -/
def instFrame (i : ℕ) (q : ByteString) : ByteString := 254 :: (encodeNat i ++ q)

/-- The instance and the byte string of a byte string, if it is framed by `instFrame`. -/
def instPayload : ByteString → Option (ℕ × ByteString)
  | [] => none
  | b :: r => if b = 254 then decodeNat r else none

@[simp] theorem instPayload_instFrame (i : ℕ) (q : ByteString) :
    instPayload (instFrame i q) = some (i, q) := by
  simp [instPayload, instFrame, decodeNat_encodeNat]

@[simp] theorem protoPayload_instFrame (i : ℕ) (q : ByteString) :
    protoPayload (instFrame i q) = none := by
  simp [protoPayload, instFrame]

@[simp] theorem instPayload_protoFrame (q : ByteString) : instPayload (protoFrame q) = none := by
  cases q with
  | nil => simp [protoFrame, instPayload]
  | cons b r =>
    simp only [protoFrame]
    split_ifs with h
    · simp [instPayload]
    · have hb : b ≠ 254 := fun h0 => h (.inl h0)
      simp [instPayload, hb]

/-- A hint slot and the sixteen bytes that finish its prefix. -/
def slimHintKey : ByteString → Bool
  | [] => false
  | b :: q => decide (b.toNat < 240) && decide (80 ≤ b.toNat) && decide (q.length = 16)

/-- Trade the short key for its tagged field in both directions. Ordinary
messages occupying the short shape acquire the tag and still round trip.
Only the protocol payload passing through the ICG layer uses this swap. -/
def slimHintSwap (p : ByteString) : ByteString :=
  if slimHintKey p = true then 253 :: 19 :: p
  else if p.take 2 = [253, 19] ∧ slimHintKey (p.drop 2) = true then p.drop 2
  else p

theorem slimHintSwap_short {p : ByteString} (h : slimHintKey p = true) :
    slimHintSwap p = 253 :: 19 :: p := by
  rw [slimHintSwap, if_pos h]

theorem slimHintSwap_tagged {p : ByteString} (h : slimHintKey p = true) :
    slimHintSwap (253 :: 19 :: p) = p := by
  have hk : slimHintKey (253 :: 19 :: p) = false := rfl
  have hn : ¬ slimHintKey (253 :: 19 :: p) = true := by simp [hk]
  have ht : (253 :: 19 :: p).take 2 = [253, 19] ∧
      slimHintKey ((253 :: 19 :: p).drop 2) = true := ⟨rfl, h⟩
  rw [slimHintSwap, if_neg hn, if_pos ht] <;> rfl

theorem slimHintSwap_twice (p : ByteString) : slimHintSwap (slimHintSwap p) = p := by
  by_cases hk : slimHintKey p = true
  · rw [slimHintSwap_short hk, slimHintSwap_tagged hk]
  by_cases ht : p.take 2 = [253, 19] ∧ slimHintKey (p.drop 2) = true
  · have hw : slimHintSwap p = p.drop 2 := by rw [slimHintSwap, if_neg hk, if_pos ht]
    rw [hw, slimHintSwap_short ht.2]
    have hp := List.take_append_drop 2 p
    rw [ht.1] at hp
    exact hp
  · have hw : slimHintSwap p = p := by rw [slimHintSwap, if_neg hk, if_neg ht]
    rw [hw, hw]

/-- An ordinary 64-byte frame in one of the ranges we can exchange
for a high-rank positive vote. Exclude the single-value hint opcodes.
A short single-value row in this range will receive the extra tag. -/
def slimVoteKey (p : ByteString) : Bool :=
  (match p with
   | [] => false
   | b :: _ =>
     decide (b.toNat = 125 ∨ (127 ≤ b.toNat ∧ b.toNat < 244) ∨
       (247 ≤ b.toNat ∧ b.toNat < 254))) && decide (p.length = 64)

/-- Exchange these shapes in both directions, including arbitrary
payloads that do not encode positive votes. -/
def slimVoteSwap (p : ByteString) : ByteString :=
  if slimVoteKey p = true then 125 :: p
  else if p.take 1 = [125] ∧ slimVoteKey (p.drop 1) = true then p.drop 1
  else p

theorem slimVoteSwap_short {p : ByteString} (h : slimVoteKey p = true) :
    slimVoteSwap p = 125 :: p := by
  rw [slimVoteSwap, if_pos h]

theorem slimVoteSwap_tagged {p : ByteString} (h : slimVoteKey p = true) :
    slimVoteSwap (125 :: p) = p := by
  have hp : p.length = 64 := by
    simp only [slimVoteKey, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  have hn : ¬ slimVoteKey (125 :: p) = true := by simp [slimVoteKey, hp]
  have ht : (125 :: p).take 1 = [125] ∧ slimVoteKey ((125 :: p).drop 1) = true :=
    ⟨rfl, h⟩
  rw [slimVoteSwap, if_neg hn, if_pos ht] <;> rfl

theorem slimVoteSwap_twice (p : ByteString) : slimVoteSwap (slimVoteSwap p) = p := by
  by_cases hk : slimVoteKey p = true
  · rw [slimVoteSwap_short hk, slimVoteSwap_tagged hk]
  by_cases ht : p.take 1 = [125] ∧ slimVoteKey (p.drop 1) = true
  · have hw : slimVoteSwap p = p.drop 1 := by rw [slimVoteSwap, if_neg hk, if_pos ht]
    rw [hw, slimVoteSwap_short ht.2]
    have hp := List.take_append_drop 1 p
    rw [ht.1] at hp
    exact hp
  · have hw : slimVoteSwap p = p := by rw [slimVoteSwap, if_neg hk, if_neg ht]
    rw [hw, hw]

/-- Recognize the shapes that are common in a positive vote. This test is
independent of the application codec. Receipt will still check the data. -/
def symPositiveShape : ByteString → Bool
  | [] => false
  | b :: r =>
    if b = 253 then
      match r with
      | 19 :: _ => true
      | _ => false
    else if b = 125 then decide (r.length = 64)
    else decide (b.toNat < 125) &&
      ((decide (b.toNat < 80) && r.isEmpty) || decide (r.length = 63))

/-- Trade a marked positive for its unwrapped shape. -/
def symMarkedSwap (p : ByteString) : ByteString :=
  if symPositiveShape p = true then 253 :: 23 :: 1 :: p
  else if p.take 3 = [253, 23, 1] ∧ symPositiveShape (p.drop 3) = true then p.drop 3
  else p

theorem symMarkedSwap_short {p : ByteString} (h : symPositiveShape p = true) :
    symMarkedSwap p = 253 :: 23 :: 1 :: p := by
  rw [symMarkedSwap, if_pos h]

theorem symMarkedSwap_long {p : ByteString} (h : symPositiveShape p = true) :
    symMarkedSwap (253 :: 23 :: 1 :: p) = p := by
  have hn : symPositiveShape (253 :: 23 :: 1 :: p) = false := rfl
  have ht : (253 :: 23 :: 1 :: p).take 3 = [253, 23, 1] ∧
      symPositiveShape ((253 :: 23 :: 1 :: p).drop 3) = true := ⟨rfl, h⟩
  rw [symMarkedSwap, if_neg (by simp [hn]), if_pos ht] <;> rfl

theorem symMarkedSwap_twice (p : ByteString) : symMarkedSwap (symMarkedSwap p) = p := by
  by_cases hk : symPositiveShape p = true
  · rw [symMarkedSwap_short hk, symMarkedSwap_long hk]
  by_cases ht : p.take 3 = [253, 23, 1] ∧ symPositiveShape (p.drop 3) = true
  · have hw : symMarkedSwap p = p.drop 3 := by rw [symMarkedSwap, if_neg hk, if_pos ht]
    rw [hw, symMarkedSwap_short ht.2]
    have hp := List.take_append_drop 3 p
    rw [ht.1] at hp
    exact hp
  · have hw : symMarkedSwap p = p := by rw [symMarkedSwap, if_neg hk, if_neg ht]
    rw [hw, hw]

/-- Give the displaced unmarked positive a single extra wire byte. Preserve
the one-byte acknowledgment [252] and escape any occupied longer shape. -/
def symBackupSwap (p : ByteString) : ByteString :=
  if p.take 3 = [253, 23, 1] ∧ symPositiveShape (p.drop 3) = true then
    252 :: slimHintSwap (p.drop 3)
  else if p.take 1 = [252] ∧ symPositiveShape (slimHintSwap (p.drop 1)) = true then
    253 :: 23 :: 1 :: slimHintSwap (p.drop 1)
  else p

theorem symBackupSwap_long {p : ByteString} (h : symPositiveShape p = true) :
    symBackupSwap (253 :: 23 :: 1 :: p) = 252 :: slimHintSwap p := by
  have ht : (253 :: 23 :: 1 :: p).take 3 = [253, 23, 1] ∧
      symPositiveShape ((253 :: 23 :: 1 :: p).drop 3) = true := ⟨rfl, h⟩
  rw [symBackupSwap, if_pos ht] <;> rfl

theorem symBackupSwap_short {p : ByteString} (h : symPositiveShape (slimHintSwap p) = true) :
    symBackupSwap (252 :: p) = 253 :: 23 :: 1 :: slimHintSwap p := by
  have hn : ¬ ((252 :: p).take 3 = [253, 23, 1] ∧
      symPositiveShape ((252 :: p).drop 3) = true) := by
    intro he
    have hc : (252 : UInt8) = 253 := (List.cons.inj he.1).1
    exact (by decide : (252 : UInt8) ≠ 253) hc
  have ht : (252 :: p).take 1 = [252] ∧
      symPositiveShape (slimHintSwap ((252 :: p).drop 1)) = true := ⟨rfl, h⟩
  rw [symBackupSwap, if_neg hn, if_pos ht] <;> rfl

theorem symBackupSwap_twice (p : ByteString) : symBackupSwap (symBackupSwap p) = p := by
  by_cases ht : p.take 3 = [253, 23, 1] ∧ symPositiveShape (p.drop 3) = true
  · have hw : symBackupSwap p = 252 :: slimHintSwap (p.drop 3) := by
      rw [symBackupSwap, if_pos ht]
    have hk : symPositiveShape (slimHintSwap (slimHintSwap (p.drop 3))) = true := by
      rw [slimHintSwap_twice]
      exact ht.2
    rw [hw, symBackupSwap_short hk, slimHintSwap_twice]
    have hp := List.take_append_drop 3 p
    rw [ht.1] at hp
    exact hp
  by_cases hs : p.take 1 = [252] ∧ symPositiveShape (slimHintSwap (p.drop 1)) = true
  · have hw : symBackupSwap p = 253 :: 23 :: 1 :: slimHintSwap (p.drop 1) := by
      rw [symBackupSwap, if_neg ht, if_pos hs]
    rw [hw, symBackupSwap_long hs.2, slimHintSwap_twice]
    have hp := List.take_append_drop 1 p
    rw [hs.1] at hp
    exact hp
  · have hw : symBackupSwap p = p := by rw [symBackupSwap, if_neg ht, if_neg hs]
    rw [hw, hw]

private theorem toUInt8_toNat_lt {n : ℕ} (h : n < 256) : n.toUInt8.toNat = n := by
  simp [Nat.mod_eq_of_lt h]

private theorem ofNat_toNat_eq (b : UInt8) : b.toNat.toUInt8 = b := by
  change UInt8.ofNat b.toNat = b
  exact UInt8.ofNat_toNat

/-- Reserve unused 1-byte opcodes `190..231` for unmarked whole-hint positive
votes (`k < 42`), shrinking them from 2 bytes (`[252, k]`) to 1 byte. -/
def symUnmarkedHintSwap : ByteString → ByteString
  | [253, 23, 1, d] =>
    if d.toNat < 42 then [(190 + d.toNat).toUInt8] else [253, 23, 1, d]
  | [c] =>
    if 190 ≤ c.toNat ∧ c.toNat < 232 then [253, 23, 1, (c.toNat - 190).toUInt8] else [c]
  | p => p

theorem symUnmarkedHintSwap_twice (p : ByteString) :
    symUnmarkedHintSwap (symUnmarkedHintSwap p) = p := by
  cases p with
  | nil => rfl
  | cons a r =>
    cases r with
    | nil =>
      by_cases h : 190 ≤ a.toNat ∧ a.toNat < 232
      · have hstep : symUnmarkedHintSwap [a] = [253, 23, 1, (a.toNat - 190).toUInt8] := by
          simp [symUnmarkedHintSwap, h]
        rw [hstep]
        have h2 : (a.toNat - 190).toUInt8.toNat = a.toNat - 190 := toUInt8_toNat_lt (by omega)
        have hback : symUnmarkedHintSwap [253, 23, 1, (a.toNat - 190).toUInt8] =
            [(190 + (a.toNat - 190).toUInt8.toNat).toUInt8] := by
          simp only [symUnmarkedHintSwap, h2]
          rw [if_pos (by omega)]
        rw [hback, h2]
        have heq : 190 + (a.toNat - 190) = a.toNat := by omega
        rw [heq, ofNat_toNat_eq]
      · have hstep : symUnmarkedHintSwap [a] = [a] := by simp [symUnmarkedHintSwap, h]
        rw [hstep, hstep]
    | cons b r2 =>
      cases r2 with
      | nil => simp [symUnmarkedHintSwap]
      | cons c r3 =>
        cases r3 with
        | nil => simp [symUnmarkedHintSwap]
        | cons d r4 =>
          cases r4 with
          | nil =>
            by_cases hpre : a = 253 ∧ b = 23 ∧ c = 1
            · rcases hpre with ⟨rfl, rfl, rfl⟩
              by_cases hd : d.toNat < 42
              · have hstep : symUnmarkedHintSwap [253, 23, 1, d] = [(190 + d.toNat).toUInt8] := by
                  simp [symUnmarkedHintSwap, hd]
                rw [hstep]
                have h2 : (190 + d.toNat).toUInt8.toNat = 190 + d.toNat := toUInt8_toNat_lt (by omega)
                have hback : symUnmarkedHintSwap [(190 + d.toNat).toUInt8] =
                    [253, 23, 1, ((190 + d.toNat).toUInt8.toNat - 190).toUInt8] := by
                  simp only [symUnmarkedHintSwap, h2]
                  rw [if_pos (by omega)]
                rw [hback, h2]
                have heq : 190 + d.toNat - 190 = d.toNat := by omega
                rw [heq, ofNat_toNat_eq]
              · have hstep : symUnmarkedHintSwap [253, 23, 1, d] = [253, 23, 1, d] := by
                  simp [symUnmarkedHintSwap, hd]
                rw [hstep, hstep]
            · have hstep : symUnmarkedHintSwap [a, b, c, d] = [a, b, c, d] := by
                unfold symUnmarkedHintSwap
                split <;> simp_all
              rw [hstep, hstep]
          | cons e r5 => simp [symUnmarkedHintSwap]

/-- Check whether `p` is an unmarked partial-hint positive vote in the
compactable range (`80..119` direct or `160..199` joined, 16-byte suffix). -/
def symUnmarkedPartialLong (p : ByteString) : Bool :=
  decide (p.take 5 = [253, 23, 1, 253, 19]) && decide (p.length = 22) &&
    match p.drop 5 with
    | b :: _ => decide ((80 ≤ b.toNat ∧ b.toNat < 120) ∨ (160 ≤ b.toNat ∧ b.toNat < 200))
    | [] => false

/-- Check whether `p` is a compact 17-byte unmarked partial-hint payload (`0..79`). -/
def symUnmarkedPartialShort (p : ByteString) : Bool :=
  decide (p.length = 17) &&
    match p with
    | c :: _ => decide (c.toNat < 80)
    | [] => false

/-- Reserve unused 17-byte payloads starting with `0..79` for unmarked
partial-hint positive votes (`80..119` direct and `160..199` joined),
shrinking them from 18 bytes (`252 :: b :: q`) to 17 bytes. -/
def symUnmarkedPartialSwap (p : ByteString) : ByteString :=
  if symUnmarkedPartialLong p = true then
    match p.drop 5 with
    | b :: q =>
      (if b.toNat < 120 then (b.toNat - 80).toUInt8 else (b.toNat - 120).toUInt8) :: q
    | [] => p
  else if symUnmarkedPartialShort p = true then
    match p with
    | c :: q =>
      253 :: 23 :: 1 :: 253 :: 19 ::
        (if c.toNat < 40 then (c.toNat + 80).toUInt8 else (c.toNat + 120).toUInt8) :: q
    | [] => p
  else p

theorem symUnmarkedPartialSwap_twice (p : ByteString) :
    symUnmarkedPartialSwap (symUnmarkedPartialSwap p) = p := by
  by_cases h1 : symUnmarkedPartialLong p = true
  · have h1' := h1
    simp only [symUnmarkedPartialLong, Bool.and_eq_true, decide_eq_true_eq] at h1'
    rcases h1' with ⟨⟨ht, hl⟩, hm⟩
    have hd : p = 253 :: 23 :: 1 :: 253 :: 19 :: p.drop 5 := by
      have hp := List.take_append_drop 5 p
      rw [ht] at hp
      exact hp.symm
    cases hdrop : p.drop 5 with
    | nil => rw [hdrop] at hm; cases hm
    | cons b q =>
      rw [hdrop] at hm hd
      have hmb : (80 ≤ b.toNat ∧ b.toNat < 120) ∨ (160 ≤ b.toNat ∧ b.toNat < 200) :=
        of_decide_eq_true hm
      have hql : q.length = 16 := by
        have := congrArg List.length hd
        simp at this; omega
      have hstep : symUnmarkedPartialSwap p =
          (if b.toNat < 120 then (b.toNat - 80).toUInt8 else (b.toNat - 120).toUInt8) :: q := by
        rw [symUnmarkedPartialSwap.eq_def, if_pos h1, hdrop]
      rw [hstep]
      rcases hmb with hlo | hhi
      · rw [if_pos hlo.2]
        have htn : (b.toNat - 80).toUInt8.toNat = b.toNat - 80 := toUInt8_toNat_lt (by omega)
        have hn1 : ¬ symUnmarkedPartialLong ((b.toNat - 80).toUInt8 :: q) = true := by
          simp [symUnmarkedPartialLong, hql]
        have hs : symUnmarkedPartialShort ((b.toNat - 80).toUInt8 :: q) = true := by
          simp [symUnmarkedPartialShort, hql, htn]; omega
        rw [symUnmarkedPartialSwap.eq_def, if_neg hn1, if_pos hs]
        simp only [htn]
        rw [if_pos (by omega)]
        have heq : b.toNat - 80 + 80 = b.toNat := by omega
        rw [heq, ofNat_toNat_eq, ← hd]
      · rw [if_neg (by omega)]
        have htn : (b.toNat - 120).toUInt8.toNat = b.toNat - 120 := toUInt8_toNat_lt (by omega)
        have hn1 : ¬ symUnmarkedPartialLong ((b.toNat - 120).toUInt8 :: q) = true := by
          simp [symUnmarkedPartialLong, hql]
        have hs : symUnmarkedPartialShort ((b.toNat - 120).toUInt8 :: q) = true := by
          simp [symUnmarkedPartialShort, hql, htn]; omega
        rw [symUnmarkedPartialSwap.eq_def, if_neg hn1, if_pos hs]
        simp only [htn]
        rw [if_neg (by omega)]
        have heq : b.toNat - 120 + 120 = b.toNat := by omega
        rw [heq, ofNat_toNat_eq, ← hd]
  · by_cases h2 : symUnmarkedPartialShort p = true
    · cases p with
      | nil => simp [symUnmarkedPartialShort] at h2
      | cons c q =>
        have h2' := h2
        simp only [symUnmarkedPartialShort, Bool.and_eq_true, decide_eq_true_eq] at h2'
        have hql : q.length = 16 := by simp at h2'; omega
        have hc80 : c.toNat < 80 := h2'.2
        have hstep : symUnmarkedPartialSwap (c :: q) =
            253 :: 23 :: 1 :: 253 :: 19 ::
              (if c.toNat < 40 then (c.toNat + 80).toUInt8 else (c.toNat + 120).toUInt8) :: q := by
          rw [symUnmarkedPartialSwap.eq_def, if_neg h1, if_pos h2]
        rw [hstep]
        by_cases h40 : c.toNat < 40
        · rw [if_pos h40]
          have hbn : (c.toNat + 80).toUInt8.toNat = c.toNat + 80 := toUInt8_toNat_lt (by omega)
          have hl : symUnmarkedPartialLong
              (253 :: 23 :: 1 :: 253 :: 19 :: (c.toNat + 80).toUInt8 :: q) = true := by
            simp [symUnmarkedPartialLong, hql, hbn]; omega
          rw [symUnmarkedPartialSwap.eq_def, if_pos hl]
          simp only [List.drop_succ_cons, List.drop_zero, hbn]
          rw [if_pos (by omega)]
          have heq : c.toNat + 80 - 80 = c.toNat := by omega
          rw [heq, ofNat_toNat_eq]
        · rw [if_neg h40]
          have hbn : (c.toNat + 120).toUInt8.toNat = c.toNat + 120 := toUInt8_toNat_lt (by omega)
          have hl : symUnmarkedPartialLong
              (253 :: 23 :: 1 :: 253 :: 19 :: (c.toNat + 120).toUInt8 :: q) = true := by
            simp [symUnmarkedPartialLong, hql, hbn]; omega
          rw [symUnmarkedPartialSwap.eq_def, if_pos hl]
          simp only [List.drop_succ_cons, List.drop_zero, hbn]
          rw [if_neg (by omega)]
          have heq : c.toNat + 120 - 120 = c.toNat := by omega
          rw [heq, ofNat_toNat_eq]
    · have hw : symUnmarkedPartialSwap p = p := by
        rw [symUnmarkedPartialSwap.eq_def, if_neg h1, if_neg h2]
      rw [hw, hw]

def symUnmarkedHighVoteLong (p : ByteString) : Bool :=
  decide (p.take 2 = [252, 125]) && decide (p.length = 66) &&
    match p.drop 2 with
    | b :: _ => decide (125 ≤ b.toNat)
    | [] => false

def symUnmarkedHighVoteShort (p : ByteString) : Bool :=
  decide (p.take 1 = [252]) && decide (p.length = 65) &&
    match p.drop 1 with
    | b :: _ => decide (125 ≤ b.toNat)
    | [] => false

/-- Shrink unmarked high-rank full positive votes (`[252, 125, b] ++ q`, `125 ≤ b`, `q.length = 63`)
from 66 bytes to 65 bytes (`[252, b] ++ q`), disjoint from low-rank unmarked votes (`b < 125`). -/
def symUnmarkedHighVoteSwap (p : ByteString) : ByteString :=
  if symUnmarkedHighVoteLong p = true then 252 :: p.drop 2
  else if symUnmarkedHighVoteShort p = true then 252 :: 125 :: p.drop 1
  else p

theorem symUnmarkedHighVoteSwap_twice (p : ByteString) :
    symUnmarkedHighVoteSwap (symUnmarkedHighVoteSwap p) = p := by
  by_cases h1 : symUnmarkedHighVoteLong p = true
  · have h1' := h1
    simp only [symUnmarkedHighVoteLong, Bool.and_eq_true, decide_eq_true_eq] at h1'
    rcases h1' with ⟨⟨ht, hl⟩, hm⟩
    have hd : p = 252 :: 125 :: p.drop 2 := by
      have hp := List.take_append_drop 2 p
      rw [ht] at hp
      exact hp.symm
    have hstep : symUnmarkedHighVoteSwap p = 252 :: p.drop 2 := by
      rw [symUnmarkedHighVoteSwap, if_pos h1]
    rw [hstep]
    have hdl : (p.drop 2).length = 64 := by simp [hl]
    have hn1 : ¬ symUnmarkedHighVoteLong (252 :: p.drop 2) = true := by
      simp [symUnmarkedHighVoteLong, hdl]
    have hs : symUnmarkedHighVoteShort (252 :: p.drop 2) = true := by
      simp only [symUnmarkedHighVoteShort, List.take_succ_cons, List.take_zero,
        List.length_cons, hdl, List.drop_succ_cons, List.drop_zero, decide_true,
        Bool.true_and]
      exact hm
    rw [symUnmarkedHighVoteSwap.eq_def, if_neg hn1, if_pos hs]
    exact hd.symm
  · by_cases h2 : symUnmarkedHighVoteShort p = true
    · have h2' := h2
      simp only [symUnmarkedHighVoteShort, Bool.and_eq_true, decide_eq_true_eq] at h2'
      rcases h2' with ⟨⟨ht, hl⟩, hm⟩
      have hd : p = 252 :: p.drop 1 := by
        have hp := List.take_append_drop 1 p
        rw [ht] at hp
        exact hp.symm
      have hstep : symUnmarkedHighVoteSwap p = 252 :: 125 :: p.drop 1 := by
        rw [symUnmarkedHighVoteSwap, if_neg h1, if_pos h2]
      rw [hstep]
      have hdl : (p.drop 1).length = 64 := by simp [hl]
      have hlong : symUnmarkedHighVoteLong (252 :: 125 :: p.drop 1) = true := by
        simp only [symUnmarkedHighVoteLong, List.take_succ_cons, List.take_zero,
          List.length_cons, hdl, List.drop_succ_cons, List.drop_zero, decide_true,
          Bool.true_and]
        exact hm
      rw [symUnmarkedHighVoteSwap.eq_def, if_pos hlong]
      exact hd.symm
    · have hw : symUnmarkedHighVoteSwap p = p := by
        rw [symUnmarkedHighVoteSwap.eq_def, if_neg h1, if_neg h2]
      rw [hw, hw]

/-- Reserve the short symbol and preserve the original singleton payload as
the long symbol. The two-byte pre-nomination remains unchanged. -/
def symSymbolSwap (p : ByteString) : ByteString :=
  if p = [253, 23, 0] then [81] else if p = [81] then [253, 23, 0] else p

theorem symSymbolSwap_twice (p : ByteString) : symSymbolSwap (symSymbolSwap p) = p := by
  by_cases ha : p = [253, 23, 0]
  · rw [ha] <;> rfl
  by_cases hb : p = [81]
  · rw [hb] <;> rfl
  · have hw : symSymbolSwap p = p := by rw [symSymbolSwap, if_neg ha, if_neg hb]
    rw [hw, hw]

def symWire (p : ByteString) : ByteString :=
  slimHintSwap (symSymbolSwap (symUnmarkedHighVoteSwap (symBackupSwap
    (symUnmarkedPartialSwap (symUnmarkedHintSwap (symMarkedSwap p))))))

def symUnwire (p : ByteString) : ByteString :=
  symMarkedSwap (symUnmarkedHintSwap (symUnmarkedPartialSwap (symBackupSwap
    (symUnmarkedHighVoteSwap (symSymbolSwap (slimHintSwap p))))))

theorem symUnwire_symWire (p : ByteString) : symUnwire (symWire p) = p := by
  simp only [symWire, symUnwire, slimHintSwap_twice, symSymbolSwap_twice,
    symUnmarkedHighVoteSwap_twice, symBackupSwap_twice,
    symUnmarkedPartialSwap_twice, symUnmarkedHintSwap_twice, symMarkedSwap_twice]

theorem symWire_symUnwire (p : ByteString) : symWire (symUnwire p) = p := by
  simp only [symWire, symUnwire, slimHintSwap_twice, symSymbolSwap_twice,
    symUnmarkedHighVoteSwap_twice, symBackupSwap_twice,
    symUnmarkedPartialSwap_twice, symUnmarkedHintSwap_twice, symMarkedSwap_twice]

def slimFrame (q : ByteString) : ByteString := protoFrame (slimVoteSwap (symWire q))

def slimPayload (p : ByteString) : Option ByteString :=
  (protoPayload p).map fun q => symUnwire (slimVoteSwap q)

@[simp] theorem slimPayload_slimFrame (q : ByteString) :
    slimPayload (slimFrame q) = some q := by
  simp [slimPayload, slimFrame, slimVoteSwap_twice, symUnwire_symWire]

@[simp] theorem slimPayload_instFrame (i : ℕ) (q : ByteString) :
    slimPayload (instFrame i q) = none := by
  simp [slimPayload]

@[simp] theorem instPayload_slimFrame (q : ByteString) :
    instPayload (slimFrame q) = none := by
  exact instPayload_protoFrame _

/-- The local states of a node in the instances of a functionality implemented by the node (ICG
instances in `withIcg`, TRO instances in `MvaImplWithRbcTro.withTro`), together with the instances
it has activated. -/
structure Instances (S : Type) where
  /-- The local states in the instances that have been started. -/
  insts : Finmap fun _ : ℕ => S
  /-- The instances the node has activated (without duplicates). -/
  activated : List ℕ

namespace Instances

variable {S : Type}

def init : Instances S := ⟨∅, []⟩

/-- The local state in instance `i`, or `s0` if it has not been started. -/
def inst (w : Instances S) (s0 : S) (i : ℕ) : S := (w.insts.lookup i).getD s0

def setInst (w : Instances S) (i : ℕ) (s : S) : Instances S :=
  { w with insts := w.insts.insert i s }

/-- Activate the instances `is` that have not been activated yet. -/
def activateAll (w : Instances S) (is : List ℕ) : Instances S :=
  { w with activated := is.foldl (fun l i => if i ∈ l then l else l ++ [i]) w.activated }

end Instances

namespace IcgImpl

variable (I : IcgImpl)

/-- The local state of node `nid` in instance `i`. -/
abbrev instOf (nid : ℕ) (w : Instances I.NodeState) (i : IcgId) : I.NodeState :=
  w.inst (I.nodeInit nid) i

/-- Node `nid` votes, for each `(i, nid')` in `reqs`, for the index `nid'` in instance `i`, if it
has activated instance `i` and `nid'` is a participant (as `IcgState.voteAll`). -/
def voteAll [ConsensusParticipant] (nid : ℕ) (reqs : List (IcgId × ℕ))
    (w : Instances I.NodeState) : Instances I.NodeState :=
  reqs.foldl (fun w q =>
    if q.1 ∈ w.activated ∧ q.2 ∈ participants then
      w.setInst q.1 (I.addValidVote nid q.2 (I.instOf nid w q.1))
    else w) w

/-- Node `nid` sends the messages of each activated instance, framed with the instance identifier.
Returns the new states and the payloads to send. -/
def sendAll (nid : ℕ) (w : Instances I.NodeState) :
    Instances I.NodeState × List ByteString :=
  w.activated.foldl (fun p i =>
    let r := I.send nid (I.instOf nid p.1 i)
    (p.1.setInst i r.1, p.2 ++ r.2.map (instFrame i))) (w, [])

/-- Every activated instance of node `nid` takes a local step. -/
def localStepAll (nid : ℕ) (w : Instances I.NodeState) : Instances I.NodeState :=
  w.activated.foldl (fun w i => w.setInst i (I.localStep nid (I.instOf nid w i))) w

end IcgImpl

namespace MvaImplWithRbcIcg

variable [ConsensusInputConfig] (J : MvaImplWithRbcIcg) (I : IcgImpl)

/-- The local state of a node of `J.withIcg I`: its state in `J`, and its states in the ICG
instances. -/
abbrev IcgNodeState := J.NodeState × Instances I.NodeState

/-- A call of `J` to a functionality, on the combined node state. -/
def liftIcgCall {α : Type} (call : ℕ → J.NodeState → J.NodeState × List α) (nid : ℕ)
    (s : J.IcgNodeState I) : J.IcgNodeState I × List α :=
  let r := call nid s.1
  ((r.1, s.2), r.2)

/-- Hand the outputs of the activated instances to `J`: for each activated instance that can output
`out`, `J` handles `out`, and the instance is informed of its output (`IcgImpl.markOutput`). -/
def collectOutputs (nid : ℕ) (s : J.IcgNodeState I) : J.IcgNodeState I :=
  s.2.activated.foldl (fun p i =>
    match I.tryOutput nid (I.instOf nid p.2 i) with
    | some out =>
      (J.icgHandleOutput nid i out p.1, p.2.setInst i (I.markOutput nid (I.instOf nid p.2 i)))
    | none => p) s

/-- Deliver a message: ICG messages are passed to the instance in their header (and discarded if
the header does not parse), others are passed to `J`. -/
def icgHandleMsg (nid : ℕ) (msg : Message) (s : J.IcgNodeState I) :
    J.IcgNodeState I :=
  match instPayload msg.2, slimPayload msg.2 with
  | some (i, q), _ => (s.1, s.2.setInst i (I.handleMsg nid (msg.1, q) (I.instOf nid s.2 i)))
  | none, some q => (J.handleMsg nid (msg.1, q) s.1, s.2)
  | none, none => s

/-- A local step of node `nid`: `J` takes a local step, then every activated instance takes a local
step, and finally the outputs of the instances are handed to `J` (`collectOutputs`). -/
def icgLocalStep (nid : ℕ) (s : J.IcgNodeState I) : Dist (J.IcgNodeState I) :=
  (J.localStep nid s.1).map fun e => (J.collectOutputs I nid (e.1, I.localStepAll nid s.2), e.2)

theorem icgLocalStep_valid (nid : ℕ) (s : J.IcgNodeState I) :
    DistProbValid (J.icgLocalStep I nid s) :=
  dist_prob_valid_map_fst (fun s1 => J.collectOutputs I nid (s1, I.localStepAll nid s.2))
    (J.localStep_valid nid s.1)

/-- What node `nid` does when it sends messages: it activates the instances that `J` asks to
activate, votes as `J` asks, and sends the messages of `J` and of every activated instance. -/
def icgSend [ConsensusParticipant] (nid : ℕ) (s : J.IcgNodeState I) :
    J.IcgNodeState I × List ByteString :=
  let r1 := J.icgActivate nid s.1
  let r2 := J.icgAddValidVote nid r1.1
  let w := I.voteAll nid r2.2 (s.2.activateAll r1.2)
  let r3 := I.sendAll nid w
  let r4 := J.send nid r2.1
  ((r4.1, r3.1), r4.2.map slimFrame ++ r3.2)

/-- The implementation of MVA with reliable broadcast obtained by implementing the ICG functionality
with `I`. -/
@[reducible] def withIcg [ConsensusParticipant] : MvaImplWithRBC where
  NodeState := J.IcgNodeState I
  nodeInit nid := (J.nodeInit nid, Instances.init)
  addValidVote nid v s := (J.addValidVote nid v s.1, s.2)
  propose nid v s := (J.propose nid v s.1, s.2)
  handleMsg := J.icgHandleMsg I
  localStep := J.icgLocalStep I
  localStep_valid := J.icgLocalStep_valid I
  send := J.icgSend I
  asksActivate := J.liftIcgCall I J.asksActivate
  asksDeal := J.liftIcgCall I J.asksDeal
  asksReconstruct := J.liftIcgCall I J.asksReconstruct
  asksCallEval := J.liftIcgCall I J.asksCallEval
  crhCallEval := J.liftIcgCall I J.crhCallEval
  asksHandleDelivDeal nid d s := (J.asksHandleDelivDeal nid d s.1, s.2)
  asksHandleDelivEval nid e v s := (J.asksHandleDelivEval nid e v s.1, s.2)
  crhHandleDelivEval nid str h s := (J.crhHandleDelivEval nid str h s.1, s.2)
  tryReturn nid s := J.tryReturn nid s.1
  markReturned nid s := (J.markReturned nid s.1, s.2)
  rbcActivate := J.liftIcgCall I J.rbcActivate
  rbcBroadcast := J.liftIcgCall I J.rbcBroadcast
  rbcHandleDeliver nid i v s := (J.rbcHandleDeliver nid i v s.1, s.2)

end MvaImplWithRbcIcg

/-! ### Correctness of `withIcg` -/

section IcgProjection

namespace Instances

variable {S : Type}

theorem inst_setInst (w : Instances S) (s0 : S) (i j : ℕ) (s : S) :
    (w.setInst i s).inst s0 j = if j = i then s else w.inst s0 j := by
  simp only [inst, setInst]
  split_ifs with h
  · rw [h, Finmap.lookup_insert, Option.getD_some]
  · rw [Finmap.lookup_insert_of_ne _ h]

@[simp] theorem activated_setInst (w : Instances S) (i : ℕ) (s : S) :
    (w.setInst i s).activated = w.activated := rfl

theorem mem_activateAll (w : Instances S) (is : List ℕ) (i : ℕ) :
    i ∈ (w.activateAll is).activated ↔ i ∈ is ∨ i ∈ w.activated := by
  simp only [activateAll]
  generalize w.activated = l
  induction is generalizing l with
  | nil => simp
  | cons j is ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih]
    split_ifs with h
    · constructor
      · rintro (h' | h')
        · exact .inl (.inr h')
        · exact .inr h'
      · rintro ((rfl | h') | h')
        · exact .inr h
        · exact .inl h'
        · exact .inr h'
    · simp only [List.mem_append, List.mem_singleton]
      tauto

theorem nodup_activateAll (w : Instances S) (is : List ℕ) (h : w.activated.Nodup) :
    (w.activateAll is).activated.Nodup := by
  simp only [activateAll]
  generalize w.activated = l at h ⊢
  induction is generalizing l with
  | nil => exact h
  | cons j is ih =>
    simp only [List.foldl_cons]
    apply ih
    split_ifs with hj
    · exact h
    · exact List.nodup_append.2 ⟨h, List.nodup_singleton _,
        by simpa using fun a ha (he : a = j) => hj (he ▸ ha)⟩

theorem inst_init (s0 : S) (i : ℕ) : (Instances.init : Instances S).inst s0 i = s0 := by
  simp [inst, init]

end Instances

namespace IcgState

theorem mem_activateAll (st : IcgState) (nid : ℕ) (is : List IcgId) (n : ℕ) (i : IcgId) :
    (n, i) ∈ (st.activateAll nid is).activations ↔
      (n = nid ∧ i ∈ is) ∨ (n, i) ∈ st.activations := by
  induction is generalizing st with
  | nil => simp [activateAll]
  | cons j is ih =>
    simp only [activateAll, List.foldl_cons] at ih ⊢
    rw [ih]
    simp only [activate, List.mem_cons, Prod.mk.injEq]
    tauto

theorem inst_activateAll (st : IcgState) (nid : ℕ) (is : List IcgId) (i : IcgId) :
    (st.activateAll nid is).inst i = st.inst i := by
  induction is generalizing st with
  | nil => rfl
  | cons j is ih => exact ih _

theorem activations_vote (st : IcgState) (nid i nid' : ℕ) :
    (st.vote nid i nid').activations = st.activations := rfl

theorem inst_init (i : IcgId) : IcgState.init.inst i = IcgInst.init := by
  simp [inst, init]

end IcgState

theorem protoPayload_eq_none_of_instPayload {p : ByteString} {i : ℕ} {q : ByteString}
    (h : instPayload p = some (i, q)) : protoPayload p = none := by
  match p with
  | [] => simp [instPayload] at h
  | b :: r =>
    simp only [instPayload] at h
    split_ifs at h with hb
    simp [protoPayload, hb]

theorem slimPayload_eq_none_of_instPayload {p : ByteString} {i : ℕ} {q : ByteString}
    (h : instPayload p = some (i, q)) : slimPayload p = none := by
  simp [slimPayload, protoPayload_eq_none_of_instPayload h]

theorem instPayload_eq_none_of_protoPayload {p q : ByteString} (h : protoPayload p = some q) :
    instPayload p = none := by
  match p with
  | [] => simp [instPayload]
  | b :: r =>
    simp only [protoPayload] at h
    split_ifs at h with hb
    · simp [instPayload, hb]
    · simp [instPayload, hb]

namespace MvaImplWithRbcIcg

variable [ConsensusInputConfig] [ConsensusParticipant] [ConsensusNodeAssump] [ConsensusCommittee]
  [AsksConfig]

/-- The local probabilistic steps of `J`, as a probabilistic semantics. -/
def localProbSem (J : MvaImplWithRbcIcg) : ProbSemantics J.sem where
  transition := J.LocalProbStep
  transition_valid _ _ h := J.localProbStep_valid h
  transition_reachable _ _ h _ he := .single (Step.ofLocal h he)

variable {J : MvaImplWithRbcIcg}

theorem reach_step {a : J.State} {D : Dist J.State} (h : J.LocalProbStep a D) :
    J.localProbSem.Reachable [(a, 1)] D := by
  have := ProbSemantics.Step.action (P := J.localProbSem) (d := [(a, 1)]) (d1 := []) (d2 := [])
    (s := (a, 1)) rfl h
  simpa using Relation.ReflTransGen.single this

/-- A local step of an implementation `I` of ICG in instance `i`, refined by `RI`, is simulated by
local (adversarial) steps of the ICG functionality of `J`, which only change instance `i`. -/
theorem icg_chain {I : IcgImpl} (RI : IcgRefinement I) {stJ : J.State} (hv : J.sem.ValidState stJ)
    {i : IcgId} {σ σ' : I.State} (hσ : I.sem.ValidState σ) (hr : RI.refine σ (stJ.2.inst i))
    (hstep : I.LocalProbStep σ [(σ', 1)]) :
    ∃ stJ', J.localProbSem.Reachable [(stJ, 1)] [(stJ', 1)] ∧ stJ'.1 = stJ.1 ∧
      stJ'.2.activations = stJ.2.activations ∧ (∀ j, j ≠ i → stJ'.2.inst j = stJ.2.inst j) ∧
      RI.refine σ' (stJ'.2.inst i) ∧ J.sem.ValidState stJ' ∧ I.sem.ValidState σ' := by
  obtain ⟨D', hreach, hrel⟩ := RI.refine_local σ (stJ.2.inst i) _ hσ
    (icg_state_valid_inst (J.icg_valid_of_valid hv) i) hr hstep
  obtain ⟨x, rfl, hx⟩ : ∃ x, D' = [(x, 1)] ∧ RI.refine σ' x := by
    cases hrel with
    | @cons a b _ _ hab hrest =>
      cases hrest
      obtain ⟨b1, b2⟩ := b
      obtain ⟨h1, h2⟩ := hab
      simp only at h1 h2
      subst h2
      exact ⟨b1, rfl, h1⟩
  let G : IcgInst → J.State → Prop := fun y sj => sj.1 = stJ.1 ∧
    sj.2.activations = stJ.2.activations ∧ sj.2.inst i = y ∧ ∀ j, j ≠ i → sj.2.inst j = stJ.2.inst j
  obtain ⟨db, hdb, hrel'⟩ := ProbSemantics.reachable_sim icgInstProbLSem J.localProbSem G
    (fun y sj dy hG hy => by
      obtain ⟨g1, g2, g3, g4⟩ := hG
      refine ⟨J.icgAdversaryDist (dy.map fun e => (sj.2.update i e.1, e.2)) sj,
        reach_step (LocalProbStep.icgAdversary (IcgState.ProbLStep.inst (g3 ▸ hy))), ?_⟩
      simp only [icgAdversaryDist, List.map_map]
      refine List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun e _ => ⟨⟨g1, g2, ?_, ?_⟩, rfl⟩)
      · exact IcgState.inst_update_eq _ _ _
      · intro j hj
        simp only [Function.comp_apply]
        rw [IcgState.inst_update_ne _ _ _ _ hj, g4 j hj])
    hreach (db := [(stJ, 1)]) (.cons ⟨⟨rfl, rfl, rfl, fun _ _ => rfl⟩, rfl⟩ .nil)
  cases hrel' with
  | @cons a b _ _ hab hrest =>
    cases hrest
    obtain ⟨stJ', p⟩ := b
    obtain ⟨⟨g1, g2, g3, g4⟩, hp⟩ := hab
    simp only at g1 g2 g3 g4 hp
    subst hp
    refine ⟨stJ', hdb, g1, g2, g4, g3 ▸ hx, ?_, ?_⟩
    · exact valid_reach_valid hv
        (ProbSemantics.reachable_dist_single_root hdb _ List.mem_cons_self)
    · cases hstep with
      | deliver h1 h2 h3 => exact .step hσ (.ofLocal (.deliver h1 h2 h3) List.mem_cons_self)
      | localStep h1 h2 => exact .step hσ (.ofLocal (.localStep h1 h2) List.mem_cons_self)
      | send h1 h2 => exact .step hσ (.ofLocal (.send h1 h2) List.mem_cons_self)
      | byzSend h1 h2 => exact .step hσ (.ofLocal (.byzSend h1 h2) List.mem_cons_self)

/-- The relation between the states of `J.withIcg I` and of `J`, given the states `σ` of the
implementations of the ICG instances: the protocol states of the nodes agree, the secret sharing,
hash and reliable broadcast functionalities are in the same state, protocol messages have been sent
in `J`, the activations agree, and for each instance `i`, `σ i` is a valid state of `I` refining
the instance `i` of the ICG functionality, whose node states are those of the nodes in instance
`i`, and in which the messages of instance `i` have been sent. -/
structure IcgSim {I : IcgImpl} (RI : IcgRefinement I) (st : (J.withIcg I).State) (stJ : J.State)
    (σ : IcgId → I.State) : Prop where
  node : ∀ n, ((J.withIcg I).node st n).1 = J.node stJ n
  asks : st.1.asks = stJ.1.1.asks
  crh : st.1.crh = stJ.1.1.crh
  rbc : st.2 = stJ.1.2
  proto : ∀ s p q, (s, p) ∈ st.1.sent → slimPayload p = some q → (s, q) ∈ stJ.1.1.sent
  act : ∀ n i, i ∈ ((J.withIcg I).node st n).2.activated ↔ (n, i) ∈ stJ.2.activations
  valid : ∀ i, I.sem.ValidState (σ i)
  refine : ∀ i, RI.refine (σ i) (stJ.2.inst i)
  inode : ∀ i n, I.node (σ i) n = I.instOf n ((J.withIcg I).node st n).2 i
  isent : ∀ i s p q, (s, p) ∈ st.1.sent → instPayload p = some (i, q) → (s, q) ∈ (σ i).sent

variable {I : IcgImpl} {RI : IcgRefinement I}

omit [AsksConfig] in
/-- A step of `J` alone: the protocol states of the nodes are those of `J`, the instance states are
unchanged, no message is sent, and the ICG functionality is unchanged. -/
theorem IcgSim.jstep {st st' : (J.withIcg I).State} {stJ stJ' : J.State} {σ : IcgId → I.State}
    (h : IcgSim RI st stJ σ)
    (hn : ∀ n, (J.withIcg I).node st' n = (J.node stJ' n, ((J.withIcg I).node st n).2))
    (hs : st'.1.sent = st.1.sent) (ha : st'.1.asks = stJ'.1.1.asks)
    (hc : st'.1.crh = stJ'.1.1.crh) (hb : st'.2 = stJ'.1.2) (hsJ : stJ.1.1.sent ⊆ stJ'.1.1.sent)
    (hg : stJ'.2 = stJ.2) : IcgSim RI st' stJ' σ where
  node n := by rw [hn]
  asks := ha
  crh := hc
  rbc := hb
  proto s p q hp hq := hsJ (h.proto s p q (hs ▸ hp) hq)
  act n i := by rw [hn, hg]; exact h.act n i
  valid := h.valid
  refine i := hg ▸ h.refine i
  inode i n := by rw [hn]; exact h.inode i n
  isent i s p q hp hq := h.isent i s p q (hs ▸ hp) hq

omit [AsksConfig] in
/-- States with the same views are related in the same way. -/
theorem IcgSim.congrK {st st' : (J.withIcg I).State} {stJ : J.State} {σ : IcgId → I.State}
    (h : IcgSim RI st stJ σ) (hn : ∀ n, (J.withIcg I).node st' n = (J.withIcg I).node st n)
    (hs : st'.1.sent = st.1.sent) (ha : st'.1.asks = st.1.asks) (hc : st'.1.crh = st.1.crh)
    (hb : st'.2 = st.2) : IcgSim RI st' stJ σ where
  node n := by rw [hn]; exact h.node n
  asks := ha.trans h.asks
  crh := hc.trans h.crh
  rbc := hb.trans h.rbc
  proto s p q hp hq := h.proto s p q (hs ▸ hp) hq
  act n i := by rw [hn]; exact h.act n i
  valid := h.valid
  refine := h.refine
  inode i n := by rw [hn]; exact h.inode i n
  isent i s p q hp hq := h.isent i s p q (hs ▸ hp) hq

omit [AsksConfig] in
/-- A step of the implementation of instance `i`: the protocol states, activations and the other
instances are unchanged, and `J` takes local (adversarial) steps of the ICG functionality in
instance `i` only. -/
theorem IcgSim.istep {st : (J.withIcg I).State} {stJ : J.State} {σ : IcgId → I.State}
    (h : IcgSim RI st stJ σ) {X : (J.withIcg I).State} {stJ' : J.State} {i : IcgId}
    {σi : I.State}
    (hn1 : ∀ n, ((J.withIcg I).node X n).1 = ((J.withIcg I).node st n).1)
    (hact : ∀ n, ((J.withIcg I).node X n).2.activated = ((J.withIcg I).node st n).2.activated)
    (hinst : ∀ n j, j ≠ i →
      I.instOf n ((J.withIcg I).node X n).2 j = I.instOf n ((J.withIcg I).node st n).2 j)
    (hσn : ∀ n, I.node σi n = I.instOf n ((J.withIcg I).node X n).2 i)
    (hasks : X.1.asks = st.1.asks) (hcrh : X.1.crh = st.1.crh) (hrbc : X.2 = st.2)
    (hproto : ∀ s p q, (s, p) ∈ X.1.sent → slimPayload p = some q → (s, q) ∈ stJ.1.1.sent)
    (hisent : ∀ j s p q, (s, p) ∈ X.1.sent → instPayload p = some (j, q) →
      (s, q) ∈ (Function.update σ i σi j).sent)
    (hJ1 : stJ'.1 = stJ.1) (hJact : stJ'.2.activations = stJ.2.activations)
    (hJinst : ∀ j, j ≠ i → stJ'.2.inst j = stJ.2.inst j) (hr : RI.refine σi (stJ'.2.inst i))
    (hvσ : I.sem.ValidState σi) : IcgSim RI X stJ' (Function.update σ i σi) where
  node n := by
    rw [hn1, h.node]
    simp only [MvaImplWithRbcIcg.node, MvaImplWithRBC.node, hJ1]
  asks := by rw [hasks, h.asks, hJ1]
  crh := by rw [hcrh, h.crh, hJ1]
  rbc := by rw [hrbc, h.rbc, hJ1]
  proto s p q hp hq := hJ1 ▸ hproto s p q hp hq
  act n j := by rw [hact, hJact]; exact h.act n j
  valid j := by
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      exact hvσ
    · rw [Function.update_of_ne hj]
      exact h.valid j
  refine j := by
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      exact hr
    · rw [Function.update_of_ne hj, hJinst j hj]
      exact h.refine j
  inode j n := by
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      exact hσn n
    · rw [Function.update_of_ne hj, hinst n j hj]
      exact h.inode j n
  isent := hisent

/-- The state of `J.withIcg I` obtained from `st` by setting the state of node `nid` to `s` and the
sent messages to `sent`. Used for the intermediate states of the steps of `withIcg`. -/
def vst (st : (J.withIcg I).State) (nid : ℕ) (s : J.IcgNodeState I) (sent : List Message) :
    (J.withIcg I).State :=
  ({ (J.withIcg I).base.setNode st.1 nid s with sent := sent }, st.2)

omit [ConsensusNodeAssump] [ConsensusCommittee] [AsksConfig] in
theorem node_vst (st : (J.withIcg I).State) (nid : ℕ) (s : J.IcgNodeState I)
    (sent : List Message) (n : ℕ) :
    (J.withIcg I).node (vst st nid s sent) n = if n = nid then s else (J.withIcg I).node st n :=
  MvaImpl.node_setNode _ _ _ _ _

omit [ConsensusInputConfig] [ConsensusParticipant] [ConsensusNodeAssump] [ConsensusCommittee]
  [AsksConfig] in
theorem instOf_setInst (nid : ℕ) (w : Instances I.NodeState) (i j : IcgId) (x : I.NodeState) :
    I.instOf nid (w.setInst i x) j = if j = i then x else I.instOf nid w j :=
  Instances.inst_setInst _ _ _ _ _

/-- The instances of node `nid` take local steps. -/
theorem sim_localStepAll {st : (J.withIcg I).State} {nid : ℕ} (hp : nid ∈ participants)
    (hh : nodeAssump nid = .honest) (sJ : J.NodeState) (sent : List Message) (l : List IcgId) :
    ∀ (w : Instances I.NodeState) (stJ : J.State) (σ : IcgId → I.State),
      IcgSim RI (vst st nid (sJ, w) sent) stJ σ → J.sem.ValidState stJ →
      ∃ stJ' σ', J.localProbSem.Reachable [(stJ, 1)] [(stJ', 1)] ∧
        IcgSim RI (vst st nid (sJ, l.foldl (fun w i => w.setInst i (I.localStep nid
          (I.instOf nid w i))) w) sent) stJ' σ' ∧ J.sem.ValidState stJ' := by
  induction l with
  | nil => exact fun w stJ σ h hv => ⟨stJ, σ, .refl, h, hv⟩
  | cons i l ih =>
    intro w stJ σ h hv
    have hI : I.LocalProbStep (σ i) [(I.doLocalStep nid (σ i), 1)] := .localStep hp hh
    obtain ⟨stJ1, hr1, hJ1, hJact, hJinst, href, hv1, hvσ⟩ :=
      icg_chain RI hv (h.valid i) (h.refine i) hI
    have h1 : IcgSim RI (vst st nid (sJ, w.setInst i (I.localStep nid (I.instOf nid w i))) sent)
        stJ1 (Function.update σ i (I.doLocalStep nid (σ i))) := by
      refine h.istep (fun n => ?_) (fun n => ?_) (fun n j hj => ?_) (fun n => ?_) rfl rfl rfl
        h.proto (fun j s p q hp hq => ?_) hJ1 hJact hJinst href hvσ
      · rw [node_vst, node_vst]
        split_ifs <;> rfl
      · rw [node_vst, node_vst]
        split_ifs <;> rfl
      · rw [node_vst, node_vst]
        split_ifs
        · rw [instOf_setInst, ite_eq_right hj]
        · rfl
      · have := h.inode i n
        rw [node_vst] at this
        rw [IcgImpl.node_doLocalStep, node_vst]
        split_ifs with hn
        · subst hn
          rw [ite_eq_left rfl] at this
          rw [instOf_setInst, ite_eq_left rfl, this]
        · rw [ite_eq_right hn] at this
          exact this
      · by_cases hj : j = i
        · subst hj
          rw [Function.update_self]
          exact h.isent j s p q hp hq
        · rw [Function.update_of_ne hj]
          exact h.isent j s p q hp hq
    obtain ⟨stJ2, σ2, hr2, h2, hv2⟩ := ih _ stJ1 _ h1 hv1
    exact ⟨stJ2, σ2, hr1.trans hr2, h2, hv2⟩

/-- The instances of node `nid` send their messages. -/
theorem sim_sendAll {st : (J.withIcg I).State} {nid : ℕ} (hp : nid ∈ participants)
    (hh : nodeAssump nid = .honest) (sJ : J.NodeState) (sent0 : List Message) (l : List IcgId) :
    ∀ (pw : Instances I.NodeState × List ByteString) (stJ : J.State) (σ : IcgId → I.State),
      IcgSim RI (vst st nid (sJ, pw.1) (pw.2.map (nid, ·) ++ sent0)) stJ σ →
      J.sem.ValidState stJ →
      ∃ stJ' σ', J.localProbSem.Reachable [(stJ, 1)] [(stJ', 1)] ∧
        IcgSim RI (vst st nid (sJ, (l.foldl (fun p i =>
          let r := I.send nid (I.instOf nid p.1 i)
          (p.1.setInst i r.1, p.2 ++ r.2.map (instFrame i))) pw).1)
          ((l.foldl (fun p i =>
            let r := I.send nid (I.instOf nid p.1 i)
            (p.1.setInst i r.1, p.2 ++ r.2.map (instFrame i))) pw).2.map (nid, ·) ++ sent0))
          stJ' σ' ∧ J.sem.ValidState stJ' := by
  induction l with
  | nil => exact fun pw stJ σ h hv => ⟨stJ, σ, .refl, h, hv⟩
  | cons i l ih =>
    intro pw stJ σ h hv
    have hI : I.LocalProbStep (σ i) [(I.doSend nid (σ i), 1)] := .send hp hh
    obtain ⟨stJ1, hr1, hJ1, hJact, hJinst, href, hv1, hvσ⟩ :=
      icg_chain RI hv (h.valid i) (h.refine i) hI
    have hσi : I.node (σ i) nid = I.instOf nid pw.1 i := by
      have := h.inode i nid
      rwa [node_vst, ite_eq_left rfl] at this
    set r := I.send nid (I.instOf nid pw.1 i) with hr
    have h1 : IcgSim RI (vst st nid (sJ, pw.1.setInst i r.1)
        ((pw.2 ++ r.2.map (instFrame i)).map (nid, ·) ++ sent0)) stJ1
        (Function.update σ i (I.doSend nid (σ i))) := by
      refine h.istep (fun n => ?_) (fun n => ?_) (fun n j hj => ?_) (fun n => ?_) rfl rfl rfl
        (fun s p q hp hq => ?_) (fun j s p q hp hq => ?_) hJ1 hJact hJinst href hvσ
      · rw [node_vst, node_vst]
        split_ifs <;> rfl
      · rw [node_vst, node_vst]
        split_ifs <;> rfl
      · rw [node_vst, node_vst]
        split_ifs
        · rw [instOf_setInst, ite_eq_right hj]
        · rfl
      · have := h.inode i n
        rw [node_vst] at this
        rw [IcgImpl.node_doSend, node_vst]
        split_ifs with hn
        · subst hn
          rw [instOf_setInst, ite_eq_left rfl, hσi]
        · rw [ite_eq_right hn] at this
          exact this
      · change (s, p) ∈ (pw.2 ++ r.2.map (instFrame i)).map (nid, ·) ++ sent0 at hp
        simp only [List.map_append, List.append_assoc, List.mem_append, List.map_map,
          List.mem_map, Function.comp_apply] at hp
        rcases hp with hp | ⟨q', -, he⟩ | hp
        · exact h.proto s p q (List.mem_append_left _ (List.mem_map.2 hp)) hq
        · cases he
          rw [slimPayload_instFrame] at hq
          cases hq
        · exact h.proto s p q (List.mem_append_right _ hp) hq
      · change (s, p) ∈ (pw.2 ++ r.2.map (instFrame i)).map (nid, ·) ++ sent0 at hp
        simp only [List.map_append, List.append_assoc, List.mem_append, List.map_map,
          List.mem_map, Function.comp_apply] at hp
        have hold : ∀ x, (s, p) = x → x ∈ pw.2.map (nid, ·) ++ sent0 →
            (s, q) ∈ (Function.update σ i (I.doSend nid (σ i)) j).sent := by
          rintro x rfl hx
          by_cases hj : j = i
          · subst hj
            rw [Function.update_self, IcgImpl.sent_doSend]
            exact List.mem_append_right _ (h.isent j s p q hx hq)
          · rw [Function.update_of_ne hj]
            exact h.isent j s p q hx hq
        rcases hp with hp | ⟨q', hq', he⟩ | hp
        · exact hold _ rfl (List.mem_append_left _ (List.mem_map.2 hp))
        · cases he
          rw [instPayload_instFrame] at hq
          cases hq
          rw [Function.update_self, IcgImpl.sent_doSend, hσi, ← hr]
          exact List.mem_append_left _ (List.mem_map.2 ⟨_, hq', rfl⟩)
        · exact hold _ rfl (List.mem_append_right _ hp)
    obtain ⟨stJ2, σ2, hr2, h2, hv2⟩ :=
      ih (pw.1.setInst i r.1, pw.2 ++ r.2.map (instFrame i)) stJ1 _ h1 hv1
    exact ⟨stJ2, σ2, hr1.trans hr2, h2, hv2⟩

/-- The outputs of the instances of node `nid` are handed to `J`. -/
theorem sim_collect {st : (J.withIcg I).State} {nid : ℕ} (hp : nid ∈ participants)
    (hh : nodeAssump nid = .honest) (sent : List Message) (l : List IcgId) :
    ∀ (p : J.IcgNodeState I) (stJ : J.State) (σ : IcgId → I.State),
      (∀ i ∈ l, i ∈ p.2.activated) → IcgSim RI (vst st nid p sent) stJ σ →
      J.sem.ValidState stJ →
      ∃ stJ' σ', J.localProbSem.Reachable [(stJ, 1)] [(stJ', 1)] ∧
        IcgSim RI (vst st nid (l.foldl (fun p i =>
          match I.tryOutput nid (I.instOf nid p.2 i) with
          | some out =>
            (J.icgHandleOutput nid i out p.1, p.2.setInst i (I.markOutput nid (I.instOf nid p.2 i)))
          | none => p) p) sent) stJ' σ' ∧ J.sem.ValidState stJ' := by
  induction l with
  | nil => exact fun p stJ σ _ h hv => ⟨stJ, σ, .refl, h, hv⟩
  | cons i l ih =>
    intro p stJ σ hact h hv
    have hσi : I.node (σ i) nid = I.instOf nid p.2 i := by
      have := h.inode i nid
      rwa [node_vst, ite_eq_left rfl] at this
    have hJn : J.node stJ nid = p.1 := by
      have := h.node nid
      rw [node_vst, ite_eq_left rfl] at this
      exact this.symm
    have hia : i ∈ p.2.activated := hact i List.mem_cons_self
    have hact' : ∀ j ∈ l, j ∈ p.2.activated := fun j hj => hact j (List.mem_cons_of_mem _ hj)
    simp only [List.foldl_cons]
    cases ht : I.tryOutput nid (I.instOf nid p.2 i) with
    | none => exact ih p stJ σ hact' h hv
    | some out =>
      obtain ⟨⟨core, cover, hcore, hcover, hco, hoc⟩, hnone, hvotes, href⟩ :=
        RI.refine_try_output nid out (σ i) (stJ.2.inst i) (h.valid i)
          (icg_state_valid_inst (J.icg_valid_of_valid hv) i) (h.refine i) hp hh
          (by rw [hσi]; exact ht)
      have hacti : (nid, i) ∈ stJ.2.activations :=
        (h.act nid i).1 (by rw [node_vst, ite_eq_left rfl]; exact hia)
      have hstepJ : J.LocalProbStep stJ [(J.doIcgOutput nid i out stJ, 1)] :=
        .icgOutput hp ((node_is_byz_false nid).2 hh) hacti hcore hcover hnone hco hoc hvotes
      set p' : J.IcgNodeState I :=
        (J.icgHandleOutput nid i out p.1, p.2.setInst i (I.markOutput nid (I.instOf nid p.2 i)))
        with hp'
      have hJnode : ∀ n, J.node (J.doIcgOutput nid i out stJ) n =
          if n = nid then J.icgHandleOutput nid i out (J.node stJ nid) else J.node stJ n :=
        fun n => MvaImpl.node_updateNode _ _ _ _ n
      have h' : IcgSim RI (vst st nid p' sent) (J.doIcgOutput nid i out stJ)
          (Function.update σ i (I.doOutput nid (σ i))) := by
        refine ⟨fun n => ?_, h.asks, h.crh, h.rbc, h.proto, fun n j => ?_, fun j => ?_, fun j => ?_,
          fun j n => ?_, fun j s q r hs hq => ?_⟩
        · have := h.node n
          rw [node_vst] at this ⊢
          rw [hJnode]
          split_ifs with hn
          · subst hn
            rw [hJn]
          · rw [ite_eq_right hn] at this
            exact this
        · have := h.act n j
          rw [node_vst] at this ⊢
          split_ifs with hn
          · subst hn
            rw [ite_eq_left rfl] at this
            exact this
          · rw [ite_eq_right hn] at this
            exact this
        · by_cases hj : j = i
          · subst hj
            rw [Function.update_self]
            exact .step (h.valid j) (IcgImpl.Step.output hp hh (by rw [hσi]; exact ht))
          · rw [Function.update_of_ne hj]
            exact h.valid j
        · by_cases hj : j = i
          · subst hj
            rw [Function.update_self]
            change RI.refine _ ((stJ.2.update j ((stJ.2.inst j).setOutput nid out)).inst j)
            rw [IcgState.inst_update_eq]
            exact href
          · rw [Function.update_of_ne hj]
            change RI.refine _ ((stJ.2.update i ((stJ.2.inst i).setOutput nid out)).inst j)
            rw [IcgState.inst_update_ne _ _ _ _ hj]
            exact h.refine j
        · have := h.inode j n
          rw [node_vst] at this ⊢
          by_cases hj : j = i
          · subst hj
            rw [Function.update_self, IcgImpl.node_doOutput]
            split_ifs with hn
            · subst hn
              rw [ite_eq_left rfl] at this
              rw [this, instOf_setInst, ite_eq_left rfl]
            · rw [ite_eq_right hn] at this
              exact this
          · rw [Function.update_of_ne hj]
            split_ifs with hn
            · subst hn
              rw [ite_eq_left rfl] at this
              rw [this, instOf_setInst, ite_eq_right hj]
            · rw [ite_eq_right hn] at this
              exact this
        · by_cases hj : j = i
          · subst hj
            rw [Function.update_self]
            exact h.isent j s q r hs hq
          · rw [Function.update_of_ne hj]
            exact h.isent j s q r hs hq
      obtain ⟨stJ2, σ2, hr2, h2, hv2⟩ := ih p' _ _ hact' h'
        (.step hv (Step.ofLocal hstepJ List.mem_cons_self))
      exact ⟨stJ2, σ2, (reach_step hstepJ).trans hr2, h2, hv2⟩

omit [ConsensusInputConfig] [ConsensusNodeAssump] [ConsensusCommittee] [AsksConfig] in
theorem activated_voteAll (nid : ℕ) (reqs : List (IcgId × ℕ)) (w : Instances I.NodeState) :
    (I.voteAll nid reqs w).activated = w.activated := by
  induction reqs generalizing w with
  | nil => rfl
  | cons q reqs ih =>
    simp only [IcgImpl.voteAll, List.foldl_cons] at ih ⊢
    rw [ih]
    split_ifs <;> rfl

omit [ConsensusInputConfig] [ConsensusNodeAssump] [ConsensusCommittee] [AsksConfig] in
theorem activations_voteAll (nid : ℕ) (reqs : List (IcgId × ℕ)) (G : IcgState) :
    (G.voteAll nid reqs).activations = G.activations := by
  induction reqs generalizing G with
  | nil => rfl
  | cons q reqs ih =>
    simp only [IcgState.voteAll, List.foldl_cons] at ih ⊢
    rw [ih]
    split_ifs <;> rfl

omit [ConsensusInputConfig] [AsksConfig] in
/-- The votes of node `nid` in the instances: the external `addValidVote` steps of the
implementations of the instances, matching the batched votes of `J` in the ICG functionality. -/
theorem sim_voteAll {nid : ℕ} (hp : nid ∈ participants) (hh : nodeAssump nid = .honest)
    (reqs : List (IcgId × ℕ)) :
    ∀ (w : Instances I.NodeState) (G : IcgState) (σ : IcgId → I.State), icgSem.ValidState G →
      (∀ j, (nid, j) ∈ G.activations ↔ j ∈ w.activated) →
      (∀ j, I.sem.ValidState (σ j) ∧ RI.refine (σ j) (G.inst j) ∧
        I.node (σ j) nid = I.instOf nid w j) →
      ∃ σ' : IcgId → I.State,
        (∀ j, I.sem.ValidState (σ' j) ∧ RI.refine (σ' j) ((G.voteAll nid reqs).inst j) ∧
          I.node (σ' j) nid = I.instOf nid (I.voteAll nid reqs w) j) ∧
        (∀ j n, n ≠ nid → I.node (σ' j) n = I.node (σ j) n) ∧ ∀ j, (σ' j).sent = (σ j).sent := by
  induction reqs with
  | nil => exact fun w G σ _ _ hσ => ⟨σ, hσ, fun _ _ _ => rfl, fun _ => rfl⟩
  | cons q reqs ih =>
    intro w G σ hG hact hσ
    simp only [IcgState.voteAll, IcgImpl.voteAll, List.foldl_cons]
    by_cases hq : (nid, q.1) ∈ G.activations ∧ q.2 ∈ participants
    · have hq' : q.1 ∈ w.activated ∧ q.2 ∈ participants := ⟨(hact q.1).1 hq.1, hq.2⟩
      rw [ite_eq_left hq, ite_eq_left hq']
      set σ1 := Function.update σ q.1 (I.doAddValidVote nid q.2 (σ q.1))
      have hG' : icgSem.ValidState (G.vote nid q.1 q.2) :=
        .step hG (IcgState.Step.addValidVote hp hh hq.2 hq.1)
      have hact' : ∀ j, (nid, j) ∈ (G.vote nid q.1 q.2).activations ↔
          j ∈ (w.setInst q.1 (I.addValidVote nid q.2 (I.instOf nid w q.1))).activated := hact
      have hσ1 : ∀ j, I.sem.ValidState (σ1 j) ∧ RI.refine (σ1 j) ((G.vote nid q.1 q.2).inst j) ∧
          I.node (σ1 j) nid =
            I.instOf nid (w.setInst q.1 (I.addValidVote nid q.2 (I.instOf nid w q.1))) j := by
        intro j
        by_cases hj : j = q.1
        · subst hj
          simp only [σ1, Function.update_self]
          refine ⟨.step (hσ _).1 (IcgImpl.Step.addValidVote hp hh hq.2), ?_, ?_⟩
          · change RI.refine _ ((G.update q.1 ((G.inst q.1).addValidVote nid q.2)).inst q.1)
            rw [IcgState.inst_update_eq]
            exact RI.refine_add_valid_vote nid q.2 (σ q.1) (G.inst q.1) (hσ _).1
              (icg_state_valid_inst hG _) (hσ _).2.1 hp hh hq.2
          · rw [IcgImpl.node_doAddValidVote, ite_eq_left rfl, (hσ _).2.2, instOf_setInst,
              ite_eq_left rfl]
        · simp only [σ1, Function.update_of_ne hj]
          refine ⟨(hσ j).1, ?_, ?_⟩
          · change RI.refine _ ((G.update q.1 ((G.inst q.1).addValidVote nid q.2)).inst j)
            rw [IcgState.inst_update_ne _ _ _ _ hj]
            exact (hσ j).2.1
          · rw [(hσ j).2.2, instOf_setInst, ite_eq_right hj]
      obtain ⟨σ', h1, h2, h3⟩ := ih _ _ σ1 hG' hact' hσ1
      refine ⟨σ', h1, fun j n hn => ?_, fun j => ?_⟩
      · rw [h2 j n hn]
        by_cases hj : j = q.1
        · subst hj
          simp only [σ1, Function.update_self]
          rw [IcgImpl.node_doAddValidVote, ite_eq_right hn]
        · simp only [σ1, Function.update_of_ne hj]
      · rw [h3 j]
        by_cases hj : j = q.1
        · subst hj
          simp only [σ1, Function.update_self]
          rfl
        · simp only [σ1, Function.update_of_ne hj]
    · rw [ite_eq_right hq, ite_eq_right fun h' => hq ⟨(hact q.1).2 h'.1, h'.2⟩]
      exact ih w G σ hG hact hσ

/-- A deterministic step of `J`, simulating a step of `J.withIcg I` that only involves `J`. -/
theorem sim_det {st : (J.withIcg I).State} {stJ : J.State} {σ : IcgId → I.State}
    (h : IcgSim RI st stJ σ) {X : (J.withIcg I).State} {Y : J.State}
    (hY : J.LocalProbStep stJ [(Y, 1)])
    (hn : ∀ n, (J.withIcg I).node X n = (J.node Y n, ((J.withIcg I).node st n).2))
    (hs : X.1.sent = st.1.sent) (ha : X.1.asks = Y.1.1.asks) (hc : X.1.crh = Y.1.1.crh)
    (hb : X.2 = Y.1.2) (hsJ : stJ.1.1.sent ⊆ Y.1.1.sent) (hg : Y.2 = stJ.2) :
    ∃ DJ, J.localProbSem.Reachable [(stJ, 1)] DJ ∧
      List.Forall₂ (fun e e' => (∃ σ', IcgSim RI e.1 e'.1 σ') ∧ e.2 = e'.2) [(X, 1)] DJ :=
  ⟨_, reach_step hY, .cons ⟨⟨σ, h.jstep hn hs ha hc hb hsJ hg⟩, rfl⟩ .nil⟩

/-- A deterministic step of the underlying `MvaImpl` of `J`, simulating a step of
`J.withIcg I` that only involves `J`. -/
theorem sim_det_base {st : (J.withIcg I).State} {stJ : J.State} {σ : IcgId → I.State}
    (h : IcgSim RI st stJ σ) {X0 : (J.withIcg I).base.State} {Y0 : J.base.State}
    (hY : J.base.LocalProbStep stJ.1.1 [(Y0, 1)])
    (hn : ∀ n, (J.withIcg I).base.node X0 n =
      (J.base.node Y0 n, ((J.withIcg I).base.node st.1 n).2))
    (hs : X0.sent = st.1.sent) (ha : X0.asks = Y0.asks) (hc : X0.crh = Y0.crh)
    (hsJ : stJ.1.1.sent ⊆ Y0.sent) :
    ∃ DJ, J.localProbSem.Reachable [(stJ, 1)] DJ ∧
      List.Forall₂ (fun e e' => (∃ σ', IcgSim RI e.1 e'.1 σ') ∧ e.2 = e'.2)
        ([(X0, 1)].map fun e => ((J.withIcg I).lift st e.1, e.2)) DJ :=
  sim_det h (Y := J.lift stJ (J.rbcBase.lift stJ.1 Y0))
    (by simpa using LocalProbStep.base (MvaImplWithRBC.LocalProbStep.base hY)) hn hs ha hc h.rbc
    hsJ rfl

theorem sim_local {st : (J.withIcg I).State} {stJ : J.State} {σ : IcgId → I.State}
    {D : Dist (J.withIcg I).State} (h : IcgSim RI st stJ σ) (hv : J.sem.ValidState stJ)
    (hstep : (J.withIcg I).LocalProbStep st D) :
    ∃ DJ, J.localProbSem.Reachable [(stJ, 1)] DJ ∧
      List.Forall₂ (fun e e' => (∃ σ', IcgSim RI e.1 e'.1 σ') ∧ e.2 = e'.2) D DJ := by
  have hnode : ∀ n, ((J.withIcg I).base.node st.1 n).1 = J.base.node stJ.1.1 n := h.node
  cases hstep with
  | base hb =>
    cases hb with
    | @asksActivate nid _ h1 h2 =>
      refine sim_det_base h (.asksActivate h1 h2) (fun n => ?_) rfl ?_ h.crh (List.Subset.refl _)
      · rw [MvaImpl.node_doAsksActivate, MvaImpl.node_doAsksActivate]
        split_ifs with hn
        · subst hn
          exact Prod.ext (congrArg (fun x => (J.asksActivate n x).1) (hnode n)) rfl
        · exact Prod.ext (hnode n) rfl
      · change st.1.asks.activateAll nid (J.asksActivate nid ((J.withIcg I).node st nid).1).2 = _
        rw [h.asks, h.node]
        rfl
    | @asksDeal nid _ h1 h2 =>
      refine sim_det_base h (.asksDeal h1 h2) (fun n => ?_) rfl ?_ h.crh (List.Subset.refl _)
      · rw [MvaImpl.node_doAsksDeal, MvaImpl.node_doAsksDeal]
        split_ifs with hn
        · subst hn
          exact Prod.ext (congrArg (fun x => (J.asksDeal n x).1) (hnode n)) rfl
        · exact Prod.ext (hnode n) rfl
      · change st.1.asks.dealAll nid (J.asksDeal nid ((J.withIcg I).node st nid).1).2 = _
        rw [h.asks, h.node]
        rfl
    | @asksReconstruct nid _ h1 h2 =>
      refine sim_det_base h (.asksReconstruct h1 h2) (fun n => ?_) rfl ?_ h.crh (List.Subset.refl _)
      · rw [MvaImpl.node_doAsksReconstruct, MvaImpl.node_doAsksReconstruct]
        split_ifs with hn
        · subst hn
          exact Prod.ext (congrArg (fun x => (J.asksReconstruct n x).1) (hnode n)) rfl
        · exact Prod.ext (hnode n) rfl
      · change st.1.asks.reconstructAll nid
          (J.asksReconstruct nid ((J.withIcg I).node st nid).1).2 = _
        rw [h.asks, h.node]
        rfl
    | @asksCallEval nid _ h1 h2 =>
      refine sim_det_base h (.asksCallEval h1 h2) (fun n => ?_) rfl ?_ h.crh (List.Subset.refl _)
      · rw [MvaImpl.node_doAsksCallEval, MvaImpl.node_doAsksCallEval]
        split_ifs with hn
        · subst hn
          exact Prod.ext (congrArg (fun x => (J.asksCallEval n x).1) (hnode n)) rfl
        · exact Prod.ext (hnode n) rfl
      · change st.1.asks.callEvalAll nid (J.asksCallEval nid ((J.withIcg I).node st nid).1).2 = _
        rw [h.asks, h.node]
        rfl
    | @crhCallEval nid _ h1 h2 =>
      refine sim_det_base h (.crhCallEval h1 h2) (fun n => ?_) rfl h.asks ?_ (List.Subset.refl _)
      · rw [MvaImpl.node_doCrhCallEval, MvaImpl.node_doCrhCallEval]
        split_ifs with hn
        · subst hn
          exact Prod.ext (congrArg (fun x => (J.crhCallEval n x).1) (hnode n)) rfl
        · exact Prod.ext (hnode n) rfl
      · change st.1.crh.callEvalAll nid (J.crhCallEval nid ((J.withIcg I).node st nid).1).2 = _
        rw [h.crh, h.node]
        rfl
    | @asksDelivDeal nid d _ h1 h2 h3 h4 =>
      rw [h.asks] at h3 h4
      refine sim_det_base h (.asksDelivDeal h1 h2 h3 h4) (fun n => ?_) rfl ?_ h.crh
        (List.Subset.refl _)
      · rw [MvaImpl.node_doAsksDelivDeal, MvaImpl.node_doAsksDelivDeal]
        split_ifs with hn
        · subst hn
          exact Prod.ext (congrArg (J.asksHandleDelivDeal n d) (hnode n)) rfl
        · exact Prod.ext (hnode n) rfl
      · change st.1.asks.delivDeal nid d = _
        rw [h.asks]
        rfl
    | @asksDelivEval nid e v _ h1 h2 h3 h4 =>
      rw [h.asks] at h3 h4
      refine sim_det_base h (.asksDelivEval h1 h2 h3 h4) (fun n => ?_) rfl ?_ h.crh
        (List.Subset.refl _)
      · rw [MvaImpl.node_doAsksDelivEval, MvaImpl.node_doAsksDelivEval]
        split_ifs with hn
        · subst hn
          exact Prod.ext (congrArg (J.asksHandleDelivEval n e v) (hnode n)) rfl
        · exact Prod.ext (hnode n) rfl
      · change st.1.asks.delivEval nid e = _
        rw [h.asks]
        rfl
    | @crhDelivEval nid str hh _ h1 h2 h3 h4 =>
      rw [h.crh] at h3 h4
      refine sim_det_base h (.crhDelivEval h1 h2 h3 h4) (fun n => ?_) rfl h.asks ?_
        (List.Subset.refl _)
      · rw [MvaImpl.node_doCrhDelivEval, MvaImpl.node_doCrhDelivEval]
        split_ifs with hn
        · subst hn
          exact Prod.ext (congrArg (J.crhHandleDelivEval n str hh) (hnode n)) rfl
        · exact Prod.ext (hnode n) rfl
      · change st.1.crh.delivEval nid str = _
        rw [h.crh]
        rfl
    | @crhByzCall nid str _ h1 h2 =>
      refine sim_det_base h (.crhByzCall (str := str) h1 h2) (fun n => Prod.ext (hnode n) rfl) rfl
        h.asks ?_ (List.Subset.refl _)
      change st.1.crh.byzCall nid str = _
      rw [h.crh]
      rfl
    | @crhFix str hh _ hfix =>
      rw [h.crh] at hfix
      refine sim_det_base h (.crhFix hfix) (fun n => Prod.ext (hnode n) rfl) rfl h.asks ?_
        (List.Subset.refl _)
      change st.1.crh.fix str hh = _
      rw [h.crh]
      rfl
    | @pollReturn nid _ h1 h2 h3 =>
      have h3' : J.tryReturn nid (J.base.node stJ.1.1 nid) = none := by
        rw [← hnode]
        exact h3
      exact sim_det_base h (.pollReturn h1 h2 h3') (fun n => Prod.ext (hnode n) rfl) rfl h.asks
        h.crh (List.Subset.refl _)
    | @asksAdversary D _ hD =>
      rw [h.asks] at hD
      refine ⟨_, reach_step (LocalProbStep.base (MvaImplWithRBC.LocalProbStep.base
        (MvaImpl.LocalProbStep.asksAdversary hD))), ?_⟩
      simp only [MvaImpl.asksAdversaryDist, List.map_map]
      exact List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
        (List.forall₂_same.2 fun x _ => ⟨⟨σ, h.jstep (fun n => Prod.ext (hnode n) rfl) rfl rfl
          h.crh h.rbc (List.Subset.refl _) rfl⟩, rfl⟩))
    | @deliver nid msg _ h1 h2 hmsg =>
      have hh : nodeAssump nid = .honest := (node_is_byz_false nid).1 h2
      have hK : ∀ n, (J.withIcg I).node
          ((J.withIcg I).lift st ((J.withIcg I).base.doDeliver nid msg st.1)) n =
          if n = nid then J.icgHandleMsg I nid msg ((J.withIcg I).node st nid)
          else (J.withIcg I).node st n := MvaImpl.node_doDeliver _ _ _ _
      have hK' : ∀ n, (J.withIcg I).base.node ((J.withIcg I).base.doDeliver nid msg st.1) n =
          if n = nid then J.icgHandleMsg I nid msg ((J.withIcg I).base.node st.1 nid)
          else (J.withIcg I).base.node st.1 n := MvaImpl.node_doDeliver _ _ _ _
      simp only [List.map_cons, List.map_nil]
      cases hi : instPayload msg.2 with
      | some x =>
        obtain ⟨i, q⟩ := x
        have hI : I.LocalProbStep (σ i) [(I.doDeliver nid (msg.1, q) (σ i), 1)] :=
          .deliver h1 hh (h.isent i msg.1 msg.2 q hmsg hi)
        obtain ⟨stJ', hreach, hJ1, hJact, hJinst, hr, hvJ', hvσ⟩ :=
          icg_chain RI hv (h.valid i) (h.refine i) hI
        refine ⟨[(stJ', 1)], hreach, .cons ⟨⟨_, h.istep (fun n => ?_) (fun n => ?_)
          (fun n j hj => ?_) (fun n => ?_) rfl rfl rfl h.proto (fun j s p q hp hq => ?_) hJ1 hJact
          hJinst hr hvσ⟩, rfl⟩ .nil⟩
        · rw [hK]
          split_ifs with hn <;> simp [icgHandleMsg, hi, hn]
        · rw [hK]
          split_ifs with hn <;> simp [icgHandleMsg, hi, hn]
        · rw [hK]
          split_ifs with hn <;> simp [icgHandleMsg, hi, hn, Instances.inst_setInst, hj]
        · rw [IcgImpl.node_doDeliver, hK]
          split_ifs with hn
          · subst hn
            simp [icgHandleMsg, hi, Instances.inst_setInst, h.inode i n]
          · exact h.inode i n
        · by_cases hj : j = i
          · subst hj
            rw [Function.update_self]
            exact h.isent j s p q hp hq
          · rw [Function.update_of_ne hj]
            exact h.isent j s p q hp hq
      | none =>
        cases hq : slimPayload msg.2 with
        | some q =>
          refine sim_det_base h (X0 := (J.withIcg I).base.doDeliver nid msg st.1)
            (.deliver (msg := (msg.1, q)) h1 h2 (h.proto _ _ _ hmsg hq))
            (fun n => ?_) rfl h.asks h.crh (List.Subset.refl _)
          rw [MvaImpl.node_doDeliver, MvaImpl.node_doDeliver]
          split_ifs with hn
          · subst hn
            change J.icgHandleMsg I n msg _ = _
            simp only [icgHandleMsg, hi, hq]
            exact Prod.ext (congrArg (J.handleMsg n (msg.1, q)) (hnode n)) rfl
          · exact Prod.ext (hnode n) rfl
        | none =>
          refine ⟨[(stJ, 1)], .refl, .cons ⟨⟨σ, h.congrK (fun n => ?_) rfl rfl rfl rfl⟩, rfl⟩ .nil⟩
          rw [hK]
          split_ifs with hn
          · subst hn
            simp [icgHandleMsg, hi, hq]
          · rfl
    | @byzSend nid payload _ h1 h2 =>
      have hb : nodeAssump nid = .byzantine := (node_is_byz_true nid).1 h2
      simp only [List.map_cons, List.map_nil]
      cases hi : instPayload payload with
      | some x =>
        obtain ⟨i, q⟩ := x
        have hI : I.LocalProbStep (σ i) [(I.doByzSend nid q (σ i), 1)] := .byzSend h1 hb
        obtain ⟨stJ', hreach, hJ1, hJact, hJinst, hr, hvJ', hvσ⟩ :=
          icg_chain RI hv (h.valid i) (h.refine i) hI
        refine ⟨[(stJ', 1)], hreach, .cons ⟨⟨_, h.istep (σi := I.doByzSend nid q (σ i))
          (fun n => rfl) (fun n => rfl)
          (fun n j hj => rfl) (fun n => h.inode i n) rfl rfl rfl (fun s p q' hp hq' => ?_)
          (fun j s p q' hp hq' => ?_) hJ1 hJact hJinst hr hvσ⟩, rfl⟩ .nil⟩
        · rcases List.mem_cons.1 hp with he | hp
          · cases he
            rw [slimPayload_eq_none_of_instPayload hi] at hq'
            cases hq'
          · exact h.proto s p q' hp hq'
        · rcases List.mem_cons.1 hp with he | hp
          · cases he
            rw [hi] at hq'
            cases hq'
            rw [Function.update_self]
            exact List.mem_cons_self
          · by_cases hj : j = i
            · subst hj
              rw [Function.update_self]
              exact List.mem_cons_of_mem _ (h.isent j s p q' hp hq')
            · rw [Function.update_of_ne hj]
              exact h.isent j s p q' hp hq'
      | none =>
        cases hq : slimPayload payload with
        | some q =>
          refine ⟨_, reach_step (LocalProbStep.base (MvaImplWithRBC.LocalProbStep.base
            (MvaImpl.LocalProbStep.byzSend (payload := q) h1 h2))), ?_⟩
          simp only [List.map_cons, List.map_nil]
          refine .cons ⟨⟨σ, ⟨h.node, h.asks, h.crh, h.rbc, fun s p q' hp hq' => ?_, h.act, h.valid,
            h.refine, h.inode, fun j s p q' hp hq' => ?_⟩⟩, rfl⟩ .nil
          · rcases List.mem_cons.1 hp with he | hp
            · cases he
              rw [hq] at hq'
              cases hq'
              exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (h.proto s p q' hp hq')
          · rcases List.mem_cons.1 hp with he | hp
            · cases he
              rw [hi] at hq'
              cases hq'
            · exact h.isent j s p q' hp hq'
        | none =>
          refine ⟨[(stJ, 1)], .refl, .cons ⟨⟨σ, ⟨h.node, h.asks, h.crh, h.rbc,
            fun s p q' hp hq' => ?_, h.act, h.valid, h.refine, h.inode,
            fun j s p q' hp hq' => ?_⟩⟩, rfl⟩ .nil⟩
          · rcases List.mem_cons.1 hp with he | hp
            · cases he
              rw [hq] at hq'
              cases hq'
            · exact h.proto s p q' hp hq'
          · rcases List.mem_cons.1 hp with he | hp
            · cases he
              rw [hi] at hq'
              cases hq'
            · exact h.isent j s p q' hp hq'
    | @localStep nid _ h1 h2 =>
      have hh : nodeAssump nid = .honest := (node_is_byz_false nid).1 h2
      set s := (J.withIcg I).base.node st.1 nid with hs
      have hsJ : J.base.node stJ.1.1 nid = s.1 := (hnode nid).symm
      have hJ := LocalProbStep.base (MvaImplWithRBC.LocalProbStep.base
        (MvaImpl.LocalProbStep.localStep (I := J.base) (st := stJ.1.1) h1 h2))
      let Jout : J.NodeState → J.State := fun x =>
        J.lift stJ (J.rbcBase.lift stJ.1 (J.base.doLocalStep nid x stJ.1.1))
      let Kout : J.NodeState → (J.withIcg I).State := fun x => (J.withIcg I).lift st
        ((J.withIcg I).base.doLocalStep nid (J.collectOutputs I nid (x, I.localStepAll nid s.2))
          st.1)
      have hDJ : ((J.base.localStepDist nid stJ.1.1).map
          fun e => (J.rbcBase.lift stJ.1 e.1, e.2)).map (fun e => (J.lift stJ e.1, e.2)) =
          (J.localStep nid s.1).map fun e => (Jout e.1, e.2) := by
        simp only [MvaImpl.localStepDist, List.map_map]
        rw [hsJ]
        rfl
      have hD : ((J.withIcg I).base.localStepDist nid st.1).map
          (fun e => ((J.withIcg I).lift st e.1, e.2)) =
          (J.localStep nid s.1).map fun e => (Kout e.1, e.2) := by
        change ((((J.localStep nid s.1).map fun e =>
          (J.collectOutputs I nid (e.1, I.localStepAll nid s.2), e.2)).map fun e =>
            ((J.withIcg I).base.doLocalStep nid e.1 st.1, e.2)).map fun e =>
              ((J.withIcg I).lift st e.1, e.2)) = _
        simp only [List.map_map]
        rfl
      have hper : ∀ e ∈ J.localStep nid s.1,
          ∃ y, J.localProbSem.Reachable [(Jout e.1, 1)] [(y, 1)] ∧
          ∃ σ', IcgSim RI (Kout e.1) y σ' := by
        intro e he
        set x := e.1
        have hvx : J.sem.ValidState (Jout x) := valid_reach_valid hv
          (ProbSemantics.reachable_dist_single_root (reach_step hJ) _
            (by rw [hDJ]; exact List.mem_map.2 ⟨e, he, rfl⟩))
        have hJx : ∀ n, J.node (Jout x) n = if n = nid then x else J.node stJ n :=
          fun n => MvaImpl.node_doLocalStep _ _ _ _ n
        have h0 : IcgSim RI (vst st nid (x, s.2) st.1.sent) (Jout x) σ := by
          refine ⟨fun n => ?_, h.asks, h.crh, h.rbc, h.proto, fun n j => ?_, h.valid, h.refine,
            fun j n => ?_, h.isent⟩
          · rw [node_vst, hJx]
            split_ifs
            · rfl
            · exact h.node n
          · rw [node_vst]
            split_ifs with hn
            · subst hn
              exact h.act n j
            · exact h.act n j
          · rw [node_vst]
            split_ifs with hn
            · subst hn
              exact h.inode j n
            · exact h.inode j n
        obtain ⟨stJa, σa, hra, ha, hva⟩ :=
          sim_localStepAll h1 hh x st.1.sent s.2.activated s.2 (Jout x) σ h0 hvx
        obtain ⟨stJb, σb, hrb, hb', hvb⟩ := sim_collect h1 hh st.1.sent
          (I.localStepAll nid s.2).activated (x, I.localStepAll nid s.2) stJa σa
          (fun i hi => hi) ha hva
        refine ⟨stJb, hra.trans hrb, σb, hb'.congrK (fun n => ?_) rfl rfl rfl rfl⟩
        change (J.withIcg I).base.node ((J.withIcg I).base.doLocalStep nid _ st.1) n = _
        rw [MvaImpl.node_doLocalStep, node_vst]
        rfl
      rw [hD]
      obtain ⟨db, hdb, hF⟩ := ProbSemantics.reachable_pointwise J.localProbSem Jout
        (fun x y => ∃ σ', IcgSim RI (Kout x) y σ') (J.localStep nid s.1) hper
      refine ⟨db, (reach_step hJ).trans (by rw [hDJ]; exact hdb), ?_⟩
      exact List.forall₂_map_left_iff.2 hF
    | @send nid _ h1 h2 =>
      have hh : nodeAssump nid = .honest := (node_is_byz_false nid).1 h2
      set s := (J.withIcg I).base.node st.1 nid with hs
      have hsJ : J.node stJ nid = s.1 := (hnode nid).symm
      set r1 := J.icgActivate nid s.1 with hr1
      set r2 := J.icgAddValidVote nid r1.1 with hr2
      set w1 := s.2.activateAll r1.2 with hw1
      set w2 := I.voteAll nid r2.2 w1 with hw2
      set r3 := I.sendAll nid w2 with hr3
      set r4 := J.send nid r2.1 with hr4
      have hs1 : J.LocalProbStep stJ [(J.doIcgActivate nid stJ, 1)] := .icgActivate h1 h2
      set stJ1 := J.doIcgActivate nid stJ with hstJ1
      have hJn1 : ∀ n, J.node stJ1 n = if n = nid then r1.1 else J.node stJ n := by
        intro n
        change J.base.node (J.base.setNode stJ.1.1 nid (J.icgActivate nid (J.node stJ nid)).1) n = _
        rw [hsJ, MvaImpl.node_setNode]
      have hG1 : stJ1.2 = stJ.2.activateAll nid r1.2 := by
        change stJ.2.activateAll nid (J.icgActivate nid (J.node stJ nid)).2 = _
        rw [hsJ]
      have hv1 : J.sem.ValidState stJ1 := .step hv (Step.ofLocal hs1 List.mem_cons_self)
      have hs2 : J.LocalProbStep stJ1 [(J.doIcgVote nid stJ1, 1)] := .icgVote h1 h2
      set stJ2 := J.doIcgVote nid stJ1 with hstJ2
      have hJ1n : J.node stJ1 nid = r1.1 := by rw [hJn1, ite_eq_left rfl]
      have hJn2 : ∀ n, J.node stJ2 n = if n = nid then r2.1 else J.node stJ n := by
        intro n
        change J.base.node (J.base.setNode stJ1.1.1 nid
          (J.icgAddValidVote nid (J.node stJ1 nid)).1) n = _
        rw [hJ1n, MvaImpl.node_setNode]
        split_ifs with hn
        · rfl
        · change J.node stJ1 n = _
          rw [hJn1, ite_eq_right hn]
      have hG2 : stJ2.2 = stJ1.2.voteAll nid r2.2 := by
        change stJ1.2.voteAll nid (J.icgAddValidVote nid (J.node stJ1 nid)).2 = _
        rw [hJ1n]
      have hv2 : J.sem.ValidState stJ2 := .step hv1 (Step.ofLocal hs2 List.mem_cons_self)
      have hact1 : ∀ j, (nid, j) ∈ stJ1.2.activations ↔ j ∈ w1.activated := by
        intro j
        rw [hG1, IcgState.mem_activateAll, Instances.mem_activateAll, ← h.act nid j]
        simp only [true_and]
        exact Iff.rfl
      obtain ⟨σ2, hσ2, hσn, hσs⟩ := sim_voteAll (RI := RI) h1 hh r2.2 w1 stJ1.2 σ
        (J.icg_valid_of_valid hv1) hact1
        (fun j => ⟨h.valid j, by rw [hG1, IcgState.inst_activateAll]; exact h.refine j,
          h.inode j nid⟩)
      have hS2 : IcgSim RI
          (vst st nid (r2.1, w2) (([] : List ByteString).map (nid, ·) ++ st.1.sent))
          stJ2 σ2 := by
        refine ⟨fun n => ?_, h.asks, h.crh, h.rbc, h.proto, fun n j => ?_, fun j => (hσ2 j).1,
          fun j => by rw [hG2]; exact (hσ2 j).2.1, fun j n => ?_, fun j s p q hp hq => ?_⟩
        · rw [node_vst, hJn2]
          split_ifs
          · rfl
          · exact h.node n
        · rw [node_vst, hG2, activations_voteAll, hG1, IcgState.mem_activateAll]
          split_ifs with hn
          · subst hn
            rw [activated_voteAll, Instances.mem_activateAll, ← h.act n j]
            simp only [true_and]
            exact Iff.rfl
          · simp only [hn, false_and, false_or]
            exact h.act n j
        · rw [node_vst]
          split_ifs with hn
          · subst hn
            exact (hσ2 j).2.2
          · rw [hσn j n hn]
            exact h.inode j n
        · rw [hσs j]
          exact h.isent j s p q hp hq
      obtain ⟨stJ3, σ3, hr3', hS3, hv3⟩ := sim_sendAll h1 hh r2.1 st.1.sent w2.activated (w2, [])
        stJ2 σ2 hS2 hv2
      have hJ3n : J.node stJ3 nid = r2.1 := by
        have := hS3.node nid
        rw [node_vst, ite_eq_left rfl] at this
        exact this.symm
      have hs4 := LocalProbStep.base (MvaImplWithRBC.LocalProbStep.base
        (MvaImpl.LocalProbStep.send (I := J.base) (st := stJ3.1.1) h1 h2))
      simp only [List.map_cons, List.map_nil] at hs4 ⊢
      refine ⟨_, (reach_step hs1).trans ((reach_step hs2).trans (hr3'.trans (reach_step hs4))),
        .cons ⟨⟨σ3, ?_⟩, rfl⟩ .nil⟩
      have hJ4 : ∀ n, J.base.node (J.base.doSend nid stJ3.1.1) n =
          if n = nid then r4.1 else J.node stJ3 n := by
        intro n
        rw [MvaImpl.node_doSend]
        change _ = if n = nid then (J.send nid r2.1).1 else _
        rw [← hJ3n]
      have hK4 : ∀ n, (J.withIcg I).node
          ((J.withIcg I).lift st ((J.withIcg I).base.doSend nid st.1)) n =
          if n = nid then (r4.1, r3.1) else (J.withIcg I).node st n :=
        fun n => MvaImpl.node_doSend _ _ _ _
      have hsent4 : (J.base.doSend nid stJ3.1.1).sent = r4.2.map (nid, ·) ++ stJ3.1.1.sent := by
        change (J.send nid (J.base.node stJ3.1.1 nid)).2.map (nid, ·) ++ stJ3.1.1.sent = _
        rw [show J.base.node stJ3.1.1 nid = r2.1 from hJ3n]
      have hS3n : ∀ n, n ≠ nid → J.node stJ3 n = J.node stJ n := fun n hn => by
        have := hS3.node n
        rw [node_vst, ite_eq_right hn] at this
        rw [← this]
        exact h.node n
      refine ⟨fun n => ?_, hS3.asks, hS3.crh, hS3.rbc, fun s' p q hp hq => ?_, fun n j => ?_,
        hS3.valid, hS3.refine, fun j n => ?_, fun j s' p q hp hq => ?_⟩
      · rw [hK4]
        change _ = J.base.node (J.base.doSend nid stJ3.1.1) n
        rw [hJ4]
        split_ifs with hn
        · rfl
        · rw [hS3n n hn]
          exact h.node n
      · change (s', p) ∈ (r4.2.map slimFrame ++ r3.2).map (nid, ·) ++ st.1.sent at hp
        change (s', q) ∈ (J.base.doSend nid stJ3.1.1).sent
        rw [hsent4]
        rw [List.map_append, List.append_assoc, List.mem_append, List.map_map] at hp
        rcases hp with hp | hp
        · obtain ⟨q', hq', he⟩ := List.mem_map.1 hp
          simp only [Function.comp_apply, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          rw [slimPayload_slimFrame] at hq
          cases hq
          exact List.mem_append_left _ (List.mem_map.2 ⟨_, hq', rfl⟩)
        · exact List.mem_append_right _ (hS3.proto s' p q hp hq)
      · have := hS3.act n j
        rw [node_vst] at this
        rw [hK4]
        split_ifs at this ⊢ <;> exact this
      · have := hS3.inode j n
        rw [node_vst] at this
        rw [hK4]
        split_ifs at this ⊢ <;> exact this
      · change (s', p) ∈ (r4.2.map slimFrame ++ r3.2).map (nid, ·) ++ st.1.sent at hp
        rw [List.map_append, List.append_assoc, List.mem_append, List.map_map] at hp
        rcases hp with hp | hp
        · obtain ⟨q', -, he⟩ := List.mem_map.1 hp
          simp only [Function.comp_apply, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          rw [instPayload_slimFrame] at hq
          cases hq
        · exact hS3.isent j s' p q hp hq
  | @rbcActivate nid _ h1 h2 =>
    refine sim_det h (Y := J.lift stJ (J.rbcBase.doRbcActivate nid stJ.1))
      (by simpa using LocalProbStep.base (MvaImplWithRBC.LocalProbStep.rbcActivate h1 h2))
      (fun n => ?_) rfl h.asks h.crh ?_ (List.Subset.refl _) rfl
    · change (J.withIcg I).node ((J.withIcg I).doRbcActivate nid st) n =
        (J.rbcBase.node (J.rbcBase.doRbcActivate nid stJ.1) n, _)
      rw [MvaImplWithRBC.node_doRbcActivate, MvaImplWithRBC.node_doRbcActivate]
      split_ifs with hn
      · subst hn
        exact Prod.ext (congrArg (fun x => (J.rbcActivate n x).1) (hnode n)) rfl
      · exact Prod.ext (hnode n) rfl
    · change st.2.activateAll nid (J.rbcActivate nid ((J.withIcg I).node st nid).1).2 = _
      rw [h.rbc, h.node]
      rfl
  | @rbcBroadcast nid _ h1 h2 =>
    refine sim_det h (Y := J.lift stJ (J.rbcBase.doRbcBroadcast nid stJ.1))
      (by simpa using LocalProbStep.base (MvaImplWithRBC.LocalProbStep.rbcBroadcast h1 h2))
      (fun n => ?_) rfl h.asks h.crh ?_ (List.Subset.refl _) rfl
    · change (J.withIcg I).node ((J.withIcg I).doRbcBroadcast nid st) n =
        (J.rbcBase.node (J.rbcBase.doRbcBroadcast nid stJ.1) n, _)
      rw [MvaImplWithRBC.node_doRbcBroadcast, MvaImplWithRBC.node_doRbcBroadcast]
      split_ifs with hn
      · subst hn
        exact Prod.ext (congrArg (fun x => (J.rbcBroadcast n x).1) (hnode n)) rfl
      · exact Prod.ext (hnode n) rfl
    · change st.2.broadcastAll nid (J.rbcBroadcast nid ((J.withIcg I).node st nid).1).2 = _
      rw [h.rbc, h.node]
      rfl
  | @rbcDeliver nid i v _ h1 h2 h3 h4 =>
    rw [h.rbc] at h3 h4
    refine sim_det h (Y := J.lift stJ (J.rbcBase.doRbcDeliver nid i v stJ.1))
      (by simpa using LocalProbStep.base (MvaImplWithRBC.LocalProbStep.rbcDeliver h1 h2 h3 h4))
      (fun n => ?_) rfl h.asks h.crh ?_ (List.Subset.refl _) rfl
    · change (J.withIcg I).node ((J.withIcg I).doRbcDeliver nid i v st) n =
        (J.rbcBase.node (J.rbcBase.doRbcDeliver nid i v stJ.1) n, _)
      rw [MvaImplWithRBC.node_doRbcDeliver, MvaImplWithRBC.node_doRbcDeliver]
      split_ifs with hn
      · subst hn
        exact Prod.ext (congrArg (J.rbcHandleDeliver n i v) (hnode n)) rfl
      · exact Prod.ext (hnode n) rfl
    · change st.2.deliver nid i = _
      rw [h.rbc]
      rfl
  | @rbcAdversary D _ hD =>
    rw [h.rbc] at hD
    refine ⟨_, reach_step (LocalProbStep.base (MvaImplWithRBC.LocalProbStep.rbcAdversary hD)), ?_⟩
    simp only [MvaImplWithRBC.rbcAdversaryDist, List.map_map]
    exact List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
      (List.forall₂_same.2 fun x _ => ⟨⟨σ, h.jstep (fun n => Prod.ext (hnode n) rfl) rfl h.asks
        h.crh rfl (List.Subset.refl _) rfl⟩, rfl⟩))

omit [ConsensusNodeAssump] [ConsensusCommittee] [AsksConfig] in
theorem node_init_withIcg (n : ℕ) :
    (J.withIcg I).node (J.withIcg I).init n = (J.nodeInit n, Instances.init) := by
  simp [MvaImplWithRBC.init, MvaImpl.node, MvaImpl.init]

omit [ConsensusNodeAssump] [ConsensusCommittee] [AsksConfig] [ConsensusParticipant] in
theorem node_init (n : ℕ) : J.node J.init n = J.nodeInit n := by
  simp [MvaImplWithRbcIcg.init, MvaImplWithRBC.init, MvaImpl.node, MvaImpl.init]

omit [AsksConfig] in
theorem sim_init : IcgSim RI (J.withIcg I).init J.init (fun _ => I.init) where
  node n := by rw [node_init_withIcg, node_init]
  asks := rfl
  crh := rfl
  rbc := rfl
  proto _ _ _ hp := by simp [MvaImplWithRBC.init, MvaImpl.init] at hp
  act n i := by
    rw [node_init_withIcg]
    simp [Instances.init, MvaImplWithRbcIcg.init, IcgState.init]
  valid _ := .init
  refine i := by
    change RI.refine I.init (IcgState.init.inst i)
    rw [IcgState.inst_init]
    exact RI.refine_init
  inode i n := by
    rw [node_init_withIcg]
    simp [IcgImpl.instOf, Instances.inst_init, IcgImpl.node, IcgImpl.init]
  isent _ _ _ _ hp := by simp [MvaImplWithRBC.init, MvaImpl.init] at hp

end MvaImplWithRbcIcg

namespace MvaWithRbcIcgRefinement

open MvaImplWithRbcIcg

variable [ConsensusInputConfig] [ConsensusParticipant] [ConsensusNodeAssump] [ConsensusCommittee]
  [AsksConfig] {J : MvaImplWithRbcIcg} (R : MvaWithRbcIcgRefinement J)

/-- Every distribution reachable by local steps of `J` refines zero or more local steps of MVA. -/
theorem refines_of_reach {stJ : J.State} {m : MvaState} (hv : J.sem.ValidState stJ)
    (hm : mvaSem.ValidState m) (hr : R.refine stJ m) {DJ : Dist J.State}
    (hreach : J.localProbSem.Reachable [(stJ, 1)] DJ) :
    ∃ D', mvaProbLSem.Reachable [(m, 1)] D' ∧
      List.Forall₂ (fun e e' => (J.sem.ValidState e.1 ∧ mvaSem.ValidState e'.1 ∧
        R.refine e.1 e'.1) ∧ e.2 = e'.2) DJ D' := by
  refine ProbSemantics.reachable_sim J.localProbSem mvaProbLSem
    (fun a b => J.sem.ValidState a ∧ mvaSem.ValidState b ∧ R.refine a b)
    (fun a b da hG hstep => ?_) hreach (.cons ⟨⟨hv, hm, hr⟩, rfl⟩ .nil)
  obtain ⟨va, vb, rab⟩ := hG
  obtain ⟨D', hD', hF⟩ := R.refine_local a b da va vb rab hstep
  refine ⟨D', hD', forall₂_imp_mem hF fun x hx y hy hxy => ⟨⟨?_, ?_, hxy.1⟩, hxy.2⟩⟩
  · exact .step va (Step.ofLocal hstep hx)
  · exact valid_reach_valid vb (ProbSemantics.reachable_dist_single_root hD' _ hy)

variable {I : IcgImpl}

/-- The refinement relation from `J.withIcg I` to MVA: some valid state of `J`, related to the
state of `J.withIcg I` (given some states of the implementations of the ICG instances), refines the
MVA state. -/
def icgRefine (RI : IcgRefinement I) (st : (J.withIcg I).State) (m : MvaState) : Prop :=
  ∃ stJ σ, J.sem.ValidState stJ ∧ IcgSim RI st stJ σ ∧ R.refine stJ m

/-- A refinement of `J` to MVA and a refinement of `I` to (a single instance of) ICG yield a
refinement of `J.withIcg I` (where the ICG functionality is implemented by `I`) to MVA. -/
def toRbcRefinement (RI : IcgRefinement I) : MvaWithRBCRefinement (J.withIcg I) where
  refine := R.icgRefine RI
  refine_init := ⟨J.init, fun _ => I.init, .init, sim_init, R.refine_init⟩
  refine_add_valid_vote nid v st m _ hm := by
    rintro ⟨stJ, σ, hv, h, hr⟩ h1 h2
    refine ⟨J.doAddValidVote nid v stJ, σ, .step hv (.addValidVote h1 h2),
      h.jstep (fun n => ?_) rfl h.asks h.crh h.rbc (List.Subset.refl _) rfl,
      R.refine_add_valid_vote nid v stJ m hv hm hr h1 h2⟩
    change (J.withIcg I).base.node ((J.withIcg I).base.doAddValidVote nid v st.1) n =
      (J.base.node (J.base.doAddValidVote nid v stJ.1.1) n, _)
    rw [MvaImpl.node_doAddValidVote, MvaImpl.node_doAddValidVote]
    split_ifs with hn
    · subst hn
      exact Prod.ext (congrArg (J.addValidVote n v) (h.node n)) rfl
    · exact Prod.ext (h.node n) rfl
  refine_propose nid v st m _ hm := by
    rintro ⟨stJ, σ, hv, h, hr⟩ h1 h2
    refine ⟨J.doPropose nid v stJ, σ, .step hv (.propose h1 h2),
      h.jstep (fun n => ?_) rfl h.asks h.crh h.rbc (List.Subset.refl _) rfl,
      R.refine_propose nid v stJ m hv hm hr h1 h2⟩
    change (J.withIcg I).base.node ((J.withIcg I).base.doPropose nid v st.1) n =
      (J.base.node (J.base.doPropose nid v stJ.1.1) n, _)
    rw [MvaImpl.node_doPropose, MvaImpl.node_doPropose]
    split_ifs with hn
    · subst hn
      exact Prod.ext (congrArg (J.propose n v) (h.node n)) rfl
    · exact Prod.ext (h.node n) rfl
  refine_local st m D _ hm := by
    rintro ⟨stJ, σ, hv, h, hr⟩ hstep
    obtain ⟨DJ, hreach, hF⟩ := sim_local h hv hstep
    obtain ⟨D', hD', hF'⟩ := R.refines_of_reach hv hm hr hreach
    exact ⟨D', hD', hF.trans_mem hF' fun _ b _ _ hab hbc =>
      ⟨by obtain ⟨σ', hs⟩ := hab.1; exact ⟨b.1, σ', hbc.1.1, hs, hbc.1.2.2⟩, hab.2.trans hbc.2⟩⟩
  refine_try_return nid v st m _ hm := by
    rintro ⟨stJ, σ, hv, h, hr⟩ h1 h2 hret
    have hret' : J.tryReturn nid (J.node stJ nid) = some v := by
      rw [← h.node]
      exact hret
    obtain ⟨h3, h4, h5⟩ := R.refine_try_return nid v stJ m hv hm hr h1 h2 hret'
    refine ⟨h3, h4, J.doReturn nid stJ, σ, .step hv (.return h1 h2 hret'),
      h.jstep (fun n => ?_) rfl h.asks h.crh h.rbc (List.Subset.refl _) rfl, h5⟩
    change (J.withIcg I).base.node ((J.withIcg I).base.doReturn nid st.1) n =
      (J.base.node (J.base.doReturn nid stJ.1.1) n, _)
    rw [MvaImpl.node_doReturn, MvaImpl.node_doReturn]
    split_ifs with hn
    · subst hn
      exact Prod.ext (congrArg (J.markReturned n) (h.node n)) rfl
    · exact Prod.ext (h.node n) rfl

end MvaWithRbcIcgRefinement

end IcgProjection
