import Consensus.Requirements.Fairness
import Consensus.Requirements.Liveness
import ConsensusCandidate.Specs.DasLink
import ConsensusCandidate.Liveness.Termination

/-!
# Datagram bundling wrapper

`Bundle.impl I` runs the protocol `I` unchanged, except that the list of
payloads returned by one `send` step is coalesced into a single datagram
whenever it contains at least two payloads (a singleton payload is sent as
is, unless it would itself parse as a bundle).  A bundle is the tag byte
`252` followed by the length-prefixed components.  On delivery, a bundle is
unpacked and the components are handed to `I.handleMsg` in order, in the
same handler call; a payload that does not parse as a (nonempty) bundle is
handed over unchanged, so arbitrary messages from faulty nodes behave
exactly as in `I`: a faulty bundle is equivalent to the faulty node sending
its components one by one.

Correctness is by expansion: `Bundle.expand` maps a state of the bundled
protocol to the state of `I` obtained by replacing every sent bundle by its
components (in order) and every delivered bundle by its components (in
reverse order, matching the order in which sequential deliveries prepend
delivery records).  Every bundled step expands to zero or more steps of
`I` with the same node states, functionality states and ghost counters.
Hence a refinement of `I` to MVA gives a refinement of `Bundle.impl I`
(`Bundle.refinement`), fair traces of the bundled protocol expand to fair
traces of `I` with the same constants, and termination transfers
(`Bundle.termination`).
-/

open Byzantine Semantics

namespace Bundle

/-! ### Bundle encoding -/

/-- Length-prefixed concatenation of the components of a bundle. -/
def encodeList (msgs : List ByteString) : ByteString :=
  msgs.flatMap Serialize.encodeBytes

/-- Parse a length-prefixed list of components, with fuel bounding the
number of components. -/
def decodeList : ℕ → ByteString → Option (List ByteString)
  | 0, r => if r = [] then some [] else none
  | fuel + 1, r =>
    if r = [] then some []
    else (Serialize.decodeBytes r).bind fun p =>
      (decodeList fuel p.2).map (p.1 :: ·)

theorem encodeNat_ne_nil (n : ℕ) : Serialize.encodeNat n ≠ [] := by
  unfold Serialize.encodeNat
  split <;> simp

theorem encodeBytes_ne_nil (s : ByteString) : Serialize.encodeBytes s ≠ [] := by
  unfold Serialize.encodeBytes
  exact List.append_ne_nil_of_left_ne_nil (encodeNat_ne_nil _) _

theorem decodeList_encodeList (msgs : List ByteString) (fuel : ℕ)
    (h : msgs.length ≤ fuel) : decodeList fuel (encodeList msgs) = some msgs := by
  induction msgs generalizing fuel with
  | nil =>
    cases fuel <;> simp [decodeList, encodeList]
  | cons m msgs ih =>
    cases fuel with
    | zero => simp at h
    | succ fuel =>
      have hne : encodeList (m :: msgs) ≠ [] := by
        simp only [encodeList, List.flatMap_cons]
        exact List.append_ne_nil_of_left_ne_nil (encodeBytes_ne_nil m) _
      rw [decodeList, if_neg hne]
      have hdec : Serialize.decodeBytes (encodeList (m :: msgs)) =
          some (m, encodeList msgs) := by
        have := Serialize.decodeBytes_encodeBytes m (encodeList msgs)
        simpa [encodeList] using this
      rw [hdec]
      simp [ih fuel (by simpa using h)]

theorem length_encodeList (msgs : List ByteString) :
    msgs.length ≤ (encodeList msgs).length := by
  induction msgs with
  | nil => simp [encodeList]
  | cons m msgs ih =>
    have h1 : 1 ≤ (Serialize.encodeBytes m).length :=
      List.length_pos_of_ne_nil (encodeBytes_ne_nil m)
    unfold encodeList at ih ⊢
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

/-- The datagram carrying `msgs` as one bundle. -/
def encodeBundle (msgs : List ByteString) : ByteString :=
  252 :: encodeList msgs

/-- Parse a bundle.  The empty bundle does not parse: `[252]` is an ordinary
payload, so delivering it is an ordinary delivery. -/
def decodeBundle (p : ByteString) : Option (List ByteString) :=
  match p with
  | [] => none
  | b :: r =>
    if b = 252 then
      (decodeList (r.length + 1) r).bind fun comps =>
        match comps with
        | [] => none
        | _ :: _ => some comps
    else none

theorem decodeBundle_encodeBundle {msgs : List ByteString} (h : msgs ≠ []) :
    decodeBundle (encodeBundle msgs) = some msgs := by
  cases msgs with
  | nil => exact absurd rfl h
  | cons m msgs =>
    have hdec := decodeList_encodeList (m :: msgs) ((encodeList (m :: msgs)).length + 1)
      (by have hlen := length_encodeList (m :: msgs); omega)
    simp [decodeBundle, encodeBundle, hdec]

theorem decodeBundle_ne_nil {p : ByteString} {comps : List ByteString}
    (h : decodeBundle p = some comps) : comps ≠ [] := by
  cases p with
  | nil => simp [decodeBundle] at h
  | cons b r =>
    simp only [decodeBundle] at h
    split_ifs at h
    · cases hd : decodeList (r.length + 1) r with
      | none => simp [hd] at h
      | some cs =>
        cases cs with
        | nil => simp [hd] at h
        | cons c cs =>
          simp only [hd, Option.bind_some] at h
          rw [← Option.some.inj h]
          exact List.cons_ne_nil c cs

/-- Coalesce the payloads of one `send` step into at most one datagram. -/
def bundleSend (msgs : List ByteString) : List ByteString :=
  match msgs with
  | [] => []
  | [m] => if (decodeBundle m).isSome then [encodeBundle [m]] else [m]
  | _ => [encodeBundle msgs]

/-! ### The bundled protocol -/

section Impl

variable [ConsensusInputConfig]

/-- The protocol `I` with the payloads of each `send` step bundled into a
single datagram.  All other handlers are those of `I`. -/
def impl (I : MvaImpl) : MvaImpl where
  NodeState := I.NodeState
  nodeInit := I.nodeInit
  addValidVote := I.addValidVote
  propose := I.propose
  handleMsg nid msg s :=
    match decodeBundle msg.2 with
    | some comps => comps.foldl (fun s c => I.handleMsg nid (msg.1, c) s) s
    | none => I.handleMsg nid msg s
  localStep := I.localStep
  localStep_valid := I.localStep_valid
  send nid s := ((I.send nid s).1, bundleSend (I.send nid s).2)
  asksActivate := I.asksActivate
  asksDeal := I.asksDeal
  asksReconstruct := I.asksReconstruct
  asksCallEval := I.asksCallEval
  crhCallEval := I.crhCallEval
  asksHandleDelivDeal := I.asksHandleDelivDeal
  asksHandleDelivEval := I.asksHandleDelivEval
  crhHandleDelivEval := I.crhHandleDelivEval
  tryReturn := I.tryReturn
  markReturned := I.markReturned

/-- The messages a sent message expands to: the components of a bundle, or
the message itself. -/
def expandMsg (msg : Message) : List Message :=
  match decodeBundle msg.2 with
  | some comps => comps.map (msg.1, ·)
  | none => [msg]

/-- The delivery records a delivery expands to.  Components are reversed:
delivering them one by one prepends each record, so the last component's
record ends up first. -/
def expandDelivered (d : Delivery) : List Delivery :=
  match decodeBundle d.2.2 with
  | some comps => (comps.map fun c => (d.1, (d.2.1, c))).reverse
  | none => [d]

/-- Expand every sent and delivered bundle in a state into its components.
Node states, functionality states and ghost counters are unchanged. -/
def expand (I : MvaImpl) (st : (impl I).State) : I.State :=
  { st with
    sent := st.sent.flatMap expandMsg
    delivered := st.delivered.flatMap expandDelivered }

variable {I : MvaImpl}

theorem expandMsg_encodeBundle (src : ℕ) {msgs : List ByteString} (h : msgs ≠ []) :
    expandMsg (src, encodeBundle msgs) = msgs.map (src, ·) := by
  simp [expandMsg, decodeBundle_encodeBundle h]

theorem expandSend (nid : ℕ) (msgs : List ByteString) :
    ((bundleSend msgs).map (nid, ·)).flatMap expandMsg = msgs.map (nid, ·) := by
  cases msgs with
  | nil => rfl
  | cons m msgs =>
    cases msgs with
    | nil =>
      by_cases hm : (decodeBundle m).isSome
      · have hsend : bundleSend [m] = [encodeBundle [m]] := by
          unfold bundleSend
          simp [hm]
        rw [hsend]
        simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        exact expandMsg_encodeBundle nid (by simp)
      · have hsend : bundleSend [m] = [m] := by
          unfold bundleSend
          simp [hm]
        rw [hsend]
        have hdec : decodeBundle m = none := by
          cases hd : decodeBundle m with
          | none => rfl
          | some comps => simp [hd] at hm
        simp [expandMsg, hdec]
    | cons m2 ms =>
      have hsend : bundleSend (m :: m2 :: ms) = [encodeBundle (m :: m2 :: ms)] := rfl
      rw [hsend]
      simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      exact expandMsg_encodeBundle nid (by simp)

theorem node_expand (st : (impl I).State) (nid : ℕ) :
    I.node (expand I st) nid = (impl I).node st nid := rfl

theorem expand_init : expand I (impl I).init = I.init := rfl

/-! #### Expansion commutes with the handlers that do not touch `sent` -/

theorem expand_doAddValidVote (nid : ℕ) (v : ConsensusVal) (st : (impl I).State) :
    expand I ((impl I).doAddValidVote nid v st) = I.doAddValidVote nid v (expand I st) := rfl

theorem expand_doPropose (nid : ℕ) (v : ConsensusVal) (st : (impl I).State) :
    expand I ((impl I).doPropose nid v st) = I.doPropose nid v (expand I st) := rfl

theorem expand_doReturn (nid : ℕ) (st : (impl I).State) :
    expand I ((impl I).doReturn nid st) = I.doReturn nid (expand I st) := rfl

theorem expand_doPollReturn (nid : ℕ) (st : (impl I).State) :
    expand I ((impl I).doPollReturn nid st) = I.doPollReturn nid (expand I st) := rfl

theorem expand_doLocalStep (nid : ℕ) (s : I.NodeState) (st : (impl I).State) :
    expand I ((impl I).doLocalStep nid s st) = I.doLocalStep nid s (expand I st) := rfl

theorem expand_doAsksActivate (nid : ℕ) (st : (impl I).State) :
    expand I ((impl I).doAsksActivate nid st) = I.doAsksActivate nid (expand I st) := rfl

theorem expand_doAsksDeal (nid : ℕ) (st : (impl I).State) :
    expand I ((impl I).doAsksDeal nid st) = I.doAsksDeal nid (expand I st) := rfl

theorem expand_doAsksReconstruct (nid : ℕ) (st : (impl I).State) :
    expand I ((impl I).doAsksReconstruct nid st) =
      I.doAsksReconstruct nid (expand I st) := rfl

theorem expand_doAsksCallEval (nid : ℕ) (st : (impl I).State) :
    expand I ((impl I).doAsksCallEval nid st) = I.doAsksCallEval nid (expand I st) := rfl

theorem expand_doCrhCallEval (nid : ℕ) (st : (impl I).State) :
    expand I ((impl I).doCrhCallEval nid st) = I.doCrhCallEval nid (expand I st) := rfl

theorem expand_doAsksDelivDeal (nid : ℕ) (d : DealId) (st : (impl I).State) :
    expand I ((impl I).doAsksDelivDeal nid d st) =
      I.doAsksDelivDeal nid d (expand I st) := rfl

theorem expand_doAsksDelivEval (nid : ℕ) (e : EvalId) (v : ℕ) (st : (impl I).State) :
    expand I ((impl I).doAsksDelivEval nid e v st) =
      I.doAsksDelivEval nid e v (expand I st) := rfl

theorem expand_doCrhDelivEval (nid : ℕ) (str : ByteString) (h : Digest)
    (st : (impl I).State) :
    expand I ((impl I).doCrhDelivEval nid str h st) =
      I.doCrhDelivEval nid str h (expand I st) := rfl

theorem expand_doSend (nid : ℕ) (st : (impl I).State) :
    expand I ((impl I).doSend nid st) = I.doSend nid (expand I st) := by
  show expand I ((impl I).doSend nid st) = _
  unfold expand MvaImpl.doSend
  simp only [impl, List.flatMap_append, expandSend]
  rfl

/-! #### Delivering a bundle is delivering its components in order -/

theorem foldl_doDeliver_eq {nid src : ℕ}
    (base : Finmap fun _ : ℕ => I.NodeState) :
    ∀ (comps : List ByteString) (st : I.State) (s : I.NodeState)
      (dl : List Delivery),
      st.nodes = base.insert nid s → st.delivered = dl →
      comps.foldl (fun st c => I.doDeliver nid (src, c) st) st =
        { st with
          nodes := base.insert nid
            (comps.foldl (fun s c => I.handleMsg nid (src, c) s) s)
          delivered := (comps.map fun c => (nid, (src, c))).reverse ++ dl } := by
  intro comps
  induction comps with
  | nil =>
    intro st s dl hnodes hdl
    cases st with
    | mk net asks crh =>
      cases net
      simp only [List.foldl_nil, List.map_nil, List.reverse_nil, List.nil_append]
      simp [← hnodes, ← hdl]
  | cons c cs ih =>
    intro st s dl hnodes hdl
    have hnode : I.node st nid = s := by
      simp [MvaImpl.node, hnodes]
    have hstep_nodes : (I.doDeliver nid (src, c) st).nodes =
        base.insert nid (I.handleMsg nid (src, c) s) := by
      show (st.nodes.insert nid (I.handleMsg nid (src, c) (I.node st nid))) = _
      rw [hnode, hnodes, Finmap.insert_insert]
    have hstep_dl : (I.doDeliver nid (src, c) st).delivered = (nid, (src, c)) :: dl := by
      show (nid, (src, c)) :: st.delivered = _
      rw [hdl]
    rw [List.foldl_cons, ih _ _ _ hstep_nodes hstep_dl]
    cases st with
    | mk net asks crh =>
      cases net
      simp [MvaImpl.doDeliver, MvaImpl.updateNode, MvaImpl.setNode,
        List.foldl_cons, List.reverse_cons, List.append_assoc]

theorem expand_doDeliver {nid : ℕ} {msg : Message} (st : (impl I).State) :
    expand I ((impl I).doDeliver nid msg st) =
      match decodeBundle msg.2 with
      | some comps =>
        comps.foldl (fun st c => I.doDeliver nid (msg.1, c) st) (expand I st)
      | none => I.doDeliver nid msg (expand I st) := by
  cases hd : decodeBundle msg.2 with
  | none =>
    show expand I ((impl I).doDeliver nid msg st) = I.doDeliver nid msg (expand I st)
    unfold expand MvaImpl.doDeliver
    simp only [impl, hd, expandDelivered, List.flatMap_cons]
    rfl
  | some comps =>
    have hne : comps ≠ [] := decodeBundle_ne_nil hd
    cases comps with
    | nil => exact absurd rfl hne
    | cons c cs =>
      show expand I ((impl I).doDeliver nid msg st) =
        (c :: cs).foldl (fun st c => I.doDeliver nid (msg.1, c) st) (expand I st)
      rw [List.foldl_cons]
      have h1 : expand I ((impl I).doDeliver nid msg st) =
          { expand I st with
            nodes := st.nodes.insert nid
              ((c :: cs).foldl (fun s c => I.handleMsg nid (msg.1, c) s)
                ((impl I).node st nid))
            delivered := ((c :: cs).map fun c => (nid, (msg.1, c))).reverse ++
              st.delivered.flatMap expandDelivered } := by
        unfold expand MvaImpl.doDeliver
        simp only [impl, hd, expandDelivered, List.flatMap_cons]
        rfl
      rw [h1]
      have hstep_nodes : (I.doDeliver nid (msg.1, c) (expand I st)).nodes =
          st.nodes.insert nid (I.handleMsg nid (msg.1, c) ((impl I).node st nid)) := by
        show ((expand I st).nodes.insert nid
          (I.handleMsg nid (msg.1, c) (I.node (expand I st) nid))) = _
        rfl
      have hstep_dl : (I.doDeliver nid (msg.1, c) (expand I st)).delivered =
          (nid, (msg.1, c)) :: st.delivered.flatMap expandDelivered := rfl
      have hfold : (c :: cs).foldl (fun s c => I.handleMsg nid (msg.1, c) s)
            ((impl I).node st nid) =
          cs.foldl (fun s c => I.handleMsg nid (msg.1, c) s)
            (I.handleMsg nid (msg.1, c) ((impl I).node st nid)) :=
        List.foldl_cons
      have hdel : (((c :: cs).map fun c => (nid, (msg.1, c))).reverse ++
            st.delivered.flatMap expandDelivered) =
          ((cs.map fun c => (nid, (msg.1, c))).reverse ++
            (nid, (msg.1, c)) :: st.delivered.flatMap expandDelivered) := by
        simp [List.map_cons, List.reverse_cons, List.append_assoc]
      rw [foldl_doDeliver_eq (I := I) st.nodes cs _ _ _ hstep_nodes hstep_dl,
        hfold, hdel]
      rfl

theorem expand_doByzSend (nid : ℕ) (p : ByteString) (st : (impl I).State) :
    expand I ((impl I).doByzSend nid p st) =
      match decodeBundle p with
      | some comps =>
        comps.reverse.foldl (fun st c => I.doByzSend nid c st) (expand I st)
      | none => I.doByzSend nid p (expand I st) := by
  cases hd : decodeBundle p with
  | none =>
    show expand I ((impl I).doByzSend nid p st) = I.doByzSend nid p (expand I st)
    unfold expand MvaImpl.doByzSend
    simp only [expandMsg, hd, List.flatMap_cons]
    rfl
  | some comps =>
    have hfold : ∀ (cs : List ByteString) (st : I.State),
        cs.reverse.foldl (fun st c => I.doByzSend nid c st) st =
          { st with sent := cs.map (nid, ·) ++ st.sent } := by
      intro cs
      induction cs with
      | nil => intro st; rfl
      | cons c cs ih =>
        intro st
        rw [List.reverse_cons, List.foldl_append, ih]
        simp [MvaImpl.doByzSend]
    show expand I ((impl I).doByzSend nid p st) =
      comps.reverse.foldl (fun st c => I.doByzSend nid c st) (expand I st)
    rw [hfold]
    unfold expand MvaImpl.doByzSend
    simp only [expandMsg, hd, List.flatMap_cons]

theorem expand_doDeliver_of_none {nid : ℕ} {msg : Message} (st : (impl I).State)
    (hd : decodeBundle msg.2 = none) :
    expand I ((impl I).doDeliver nid msg st) = I.doDeliver nid msg (expand I st) := by
  rw [expand_doDeliver, hd]

theorem expand_doDeliver_of_some {nid : ℕ} {msg : Message} {comps : List ByteString}
    (st : (impl I).State) (hd : decodeBundle msg.2 = some comps) :
    expand I ((impl I).doDeliver nid msg st) =
      comps.foldl (fun st c => I.doDeliver nid (msg.1, c) st) (expand I st) := by
  rw [expand_doDeliver, hd]

theorem expand_doByzSend_of_none {nid : ℕ} {p : ByteString} (st : (impl I).State)
    (hd : decodeBundle p = none) :
    expand I ((impl I).doByzSend nid p st) = I.doByzSend nid p (expand I st) := by
  rw [expand_doByzSend, hd]

theorem expand_doByzSend_of_some {nid : ℕ} {p : ByteString}
    {comps : List ByteString} (st : (impl I).State)
    (hd : decodeBundle p = some comps) :
    expand I ((impl I).doByzSend nid p st) =
      comps.reverse.foldl (fun st c => I.doByzSend nid c st) (expand I st) := by
  rw [expand_doByzSend, hd]

section Steps

variable [ConsensusParticipant] [ConsensusParticipantIsByz] [AsksConfig]

theorem mem_expand_sent {msg : Message} {st : (impl I).State}
    (h : msg ∈ st.sent) : ∀ c ∈ expandMsg msg, c ∈ (expand I st).sent :=
  fun c hc => List.mem_flatMap.2 ⟨msg, h, hc⟩

theorem reachable_foldl_doDeliver {nid src : ℕ} (comps : List ByteString)
    (st : I.State) (hnid : nid ∈ participants) (hbyz : nodeIsByz nid = false)
    (hmem : ∀ c ∈ comps, (src, c) ∈ st.sent) :
    I.sem.Reachable st
      (comps.foldl (fun st c => I.doDeliver nid (src, c) st) st) := by
  induction comps generalizing st with
  | nil => exact .refl
  | cons c cs ih =>
    rw [List.foldl_cons]
    refine Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single (MvaImpl.Step.ofLocal
        (e := (I.doDeliver nid (src, c) st, 1))
        (MvaImpl.LocalProbStep.deliver hnid hbyz (hmem c (by simp))) (List.mem_singleton_self _))) ?_
    refine ih _ (fun c' hc' => ?_)
    have := hmem c' (List.mem_cons_of_mem c hc')
    exact this

theorem reachable_foldl_doByzSend {nid : ℕ} (comps : List ByteString)
    (st : I.State) (hnid : nid ∈ participants) (hbyz : nodeIsByz nid = true) :
    I.sem.Reachable st
      (comps.foldl (fun st c => I.doByzSend nid c st) st) := by
  induction comps generalizing st with
  | nil => exact .refl
  | cons c cs ih =>
    rw [List.foldl_cons]
    refine Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single (MvaImpl.Step.ofLocal
        (e := (I.doByzSend nid c st, 1))
        (MvaImpl.LocalProbStep.byzSend (payload := c) hnid hbyz) (List.mem_singleton_self _))) ?_
    exact ih _

/-- Every bundled step expands to a (possibly empty) sequence of steps of
`I` between the expanded states. -/
theorem reachable_expand_of_step {st st' : (impl I).State}
    (h : (impl I).Step st st') :
    I.sem.Reachable (expand I st) (expand I st') := by
  cases h with
  | addValidVote hnid hbyz =>
    rw [expand_doAddValidVote]
    exact .single (.addValidVote hnid hbyz)
  | propose hnid hbyz =>
    rw [expand_doPropose]
    exact .single (.propose hnid hbyz)
  | «return» hnid hbyz hret =>
    rw [expand_doReturn]
    exact .single (.return hnid hbyz hret)
  | ofLocal hstep he =>
    cases hstep with
    | deliver hnid hbyz hmem =>
      rename_i nid msg
      obtain rfl := List.mem_singleton.1 he
      cases hd : decodeBundle msg.2 with
      | none =>
        rw [expand_doDeliver_of_none st hd]
        refine .single (.ofLocal (e := (I.doDeliver nid msg (expand I st), 1))
          (.deliver hnid hbyz ?_) (List.mem_singleton_self _))
        exact mem_expand_sent hmem _ (by simp [expandMsg, hd])
      | some comps =>
        rw [expand_doDeliver_of_some st hd]
        refine reachable_foldl_doDeliver comps _ hnid hbyz (fun c hc => ?_)
        exact mem_expand_sent hmem _ (by simp [expandMsg, hd, hc])
    | localStep hnid hbyz =>
      rename_i nid
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
      show I.sem.Reachable (expand I st) (expand I ((impl I).doLocalStep nid e0.1 st))
      rw [expand_doLocalStep (I := I) nid e0.1 st]
      refine .single (.ofLocal (e := (I.doLocalStep nid e0.1 (expand I st), e0.2))
        (.localStep hnid hbyz) ?_)
      exact List.mem_map.2 ⟨e0, he0, rfl⟩
    | send hnid hbyz =>
      obtain rfl := List.mem_singleton.1 he
      rw [expand_doSend]
      exact .single (show I.Step (expand I st) _ from .ofLocal (.send hnid hbyz) (List.mem_singleton_self _))
    | asksActivate hnid hbyz =>
      obtain rfl := List.mem_singleton.1 he
      rw [expand_doAsksActivate]
      exact .single (show I.Step (expand I st) _ from .ofLocal (.asksActivate hnid hbyz) (List.mem_singleton_self _))
    | asksDeal hnid hbyz =>
      obtain rfl := List.mem_singleton.1 he
      rw [expand_doAsksDeal]
      exact .single (show I.Step (expand I st) _ from .ofLocal (.asksDeal hnid hbyz) (List.mem_singleton_self _))
    | asksReconstruct hnid hbyz =>
      obtain rfl := List.mem_singleton.1 he
      rw [expand_doAsksReconstruct]
      exact .single (show I.Step (expand I st) _ from .ofLocal (.asksReconstruct hnid hbyz) (List.mem_singleton_self _))
    | asksCallEval hnid hbyz =>
      obtain rfl := List.mem_singleton.1 he
      rw [expand_doAsksCallEval]
      exact .single (show I.Step (expand I st) _ from .ofLocal (.asksCallEval hnid hbyz) (List.mem_singleton_self _))
    | crhCallEval hnid hbyz =>
      obtain rfl := List.mem_singleton.1 he
      rw [expand_doCrhCallEval]
      exact .single (show I.Step (expand I st) _ from .ofLocal (.crhCallEval hnid hbyz) (List.mem_singleton_self _))
    | asksDelivDeal hnid hbyz h1 h2 =>
      rename_i nid d
      obtain rfl := List.mem_singleton.1 he
      rw [expand_doAsksDelivDeal]
      exact .single (show I.Step (expand I st) _ from .ofLocal
        (e := (I.doAsksDelivDeal nid d (expand I st), 1))
        (.asksDelivDeal hnid hbyz h1 h2) (List.mem_singleton_self _))
    | asksDelivEval hnid hbyz h1 h2 =>
      rename_i nid e v
      obtain rfl := List.mem_singleton.1 he
      rw [expand_doAsksDelivEval]
      exact .single (show I.Step (expand I st) _ from .ofLocal
        (e := (I.doAsksDelivEval nid e v (expand I st), 1))
        (.asksDelivEval hnid hbyz h1 h2) (List.mem_singleton_self _))
    | crhDelivEval hnid hbyz h1 h2 =>
      rename_i nid str h
      obtain rfl := List.mem_singleton.1 he
      rw [expand_doCrhDelivEval]
      exact .single (show I.Step (expand I st) _ from .ofLocal
        (e := (I.doCrhDelivEval nid str h (expand I st), 1))
        (.crhDelivEval hnid hbyz h1 h2) (List.mem_singleton_self _))
    | byzSend hnid hbyz =>
      rename_i nid payload
      obtain rfl := List.mem_singleton.1 he
      cases hd : decodeBundle payload with
      | none =>
        rw [expand_doByzSend_of_none st hd]
        exact .single (.ofLocal (e := (I.doByzSend nid payload (expand I st), 1))
          (.byzSend hnid hbyz) (List.mem_singleton_self _))
      | some comps =>
        rw [expand_doByzSend_of_some st hd]
        exact reachable_foldl_doByzSend comps.reverse _ hnid hbyz
    | asksAdversary hadv =>
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
      show I.sem.Reachable (expand I st) (expand I { st with asks := e0.1 })
      refine .single (.ofLocal (e := ({ expand I st with asks := e0.1 }, e0.2))
        (.asksAdversary hadv) ?_)
      exact List.mem_map.2 ⟨e0, he0, rfl⟩
    | crhByzCall hnid hbyz =>
      rename_i nid str
      obtain rfl := List.mem_singleton.1 he
      show I.sem.Reachable (expand I st) (I.doCrhByzCall nid str (expand I st))
      exact .single (show I.Step (expand I st) _ from .ofLocal
        (e := (I.doCrhByzCall nid str (expand I st), 1))
        (.crhByzCall hnid hbyz) (List.mem_singleton_self _))
    | crhFix hfix =>
      rename_i str h
      obtain rfl := List.mem_singleton.1 he
      show I.sem.Reachable (expand I st) (I.doCrhFix str h (expand I st))
      exact .single (show I.Step (expand I st) _ from .ofLocal
        (e := (I.doCrhFix str h (expand I st), 1))
        (.crhFix hfix) (List.mem_singleton_self _))
    | pollReturn hnid hbyz hret =>
      rename_i nid
      obtain rfl := List.mem_singleton.1 he
      rw [expand_doPollReturn]
      exact .single (show I.Step (expand I st) _ from .ofLocal
        (e := (I.doPollReturn nid (expand I st), 1))
        (.pollReturn hnid hbyz hret) (List.mem_singleton_self _))

theorem valid_expand {st : (impl I).State} (h : (impl I).sem.ValidState st) :
    I.sem.ValidState (expand I st) := by
  induction h with
  | init =>
    show I.sem.ValidState (expand I (impl I).init)
    rw [expand_init]; exact .init
  | step _ hstep ih => exact valid_reach_valid ih (reachable_expand_of_step hstep)

end Steps

end Impl


/-! ### Refinement transfer -/

section Refinement

variable [ConsensusInputConfig] [ConsensusParticipant] [ConsensusParticipantIsByz]
  [AsksConfig] {I : MvaImpl} (R : MvaRefinement I)

theorem forall₂_comp {α β γ : Type*} {R₁ : α → β → Prop} {R₂ : β → γ → Prop}
    {R₃ : α → γ → Prop} {l₁ : List α} {l₂ : List β} {l₃ : List γ}
    (h₁₂ : List.Forall₂ R₁ l₁ l₂) (h₂₃ : List.Forall₂ R₂ l₂ l₃)
    (himp : ∀ a b c, R₁ a b → R₂ b c → R₃ a c) : List.Forall₂ R₃ l₁ l₃ := by
  induction h₁₂ generalizing l₃ with
  | nil => cases h₂₃; exact .nil
  | cons h₁ h₁₂ ih =>
    cases h₂₃ with
    | cons h₂ h₂₃ => exact .cons (himp _ _ _ h₁ h₂) (ih h₂₃)

theorem refines_of_expand {st_mva : MvaState} {D D₀ : Dist I.State}
    (h : RefinesLocalSteps R.refine st_mva D₀)
    (hD : List.Forall₂ (fun e e₀ => expand I e.1 = e₀.1 ∧ e.2 = e₀.2) D D₀) :
    RefinesLocalSteps (fun st => R.refine (expand I st)) st_mva D := by
  obtain ⟨D', hreach, hforall⟩ := h
  refine ⟨D', hreach, forall₂_comp hD hforall (fun e e₀ e' h₁ h₂ => ⟨?_, h₁.2.trans h₂.2⟩)⟩
  show R.refine (expand I e.1) e'.1
  rw [h₁.1]; exact h₂.1

theorem refines_singleton {st_mva : MvaState} {st : (impl I).State} {st₀ : I.State}
    (h : RefinesLocalSteps R.refine st_mva [(st₀, 1)]) (heq : expand I st = st₀) :
    RefinesLocalSteps (fun st => R.refine (expand I st)) st_mva [(st, 1)] :=
  refines_of_expand R h (List.Forall₂.cons ⟨heq, rfl⟩ .nil)

theorem refines_trans_single {st_mva : MvaState} {st₁ st₂ : I.State}
    (hvalid : mvaSem.ValidState st_mva)
    (h₁ : RefinesLocalSteps R.refine st_mva [(st₁, 1)])
    (h₂ : ∀ st_mva', mvaSem.ValidState st_mva' → R.refine st₁ st_mva' →
      RefinesLocalSteps R.refine st_mva' [(st₂, 1)]) :
    RefinesLocalSteps R.refine st_mva [(st₂, 1)] := by
  obtain ⟨D', hreach, hforall⟩ := h₁
  obtain ⟨e', rfl⟩ : ∃ e', D' = [e'] := by
    have hlen := hforall.length_eq
    cases D' with
    | nil => simp at hlen
    | cons e' D' =>
      cases D' with
      | nil => exact ⟨e', rfl⟩
      | cons _ _ => simp at hlen
  cases hforall with
  | cons hhead htail =>
    cases htail
    have hvalid' : mvaSem.ValidState e'.1 :=
      ProbSemantics.reachable_dist_state_valid (fun e he => by
        rw [List.mem_singleton.1 he]; exact hvalid) hreach e' (by simp)
    obtain ⟨D'', hreach₂, hforall₂⟩ := h₂ e'.1 hvalid' hhead.1
    have he' : e' = (e'.1, 1) := Prod.ext rfl hhead.2.symm
    rw [he'] at hreach
    exact ⟨D'', hreach.trans hreach₂, hforall₂⟩

theorem refines_foldl_doDeliver {nid src : ℕ} (comps : List ByteString)
    (st : I.State) (st_mva : MvaState)
    (hvalid : I.sem.ValidState st) (hvalid_mva : mvaSem.ValidState st_mva)
    (href : R.refine st st_mva) (hnid : nid ∈ participants)
    (hbyz : nodeIsByz nid = false) (hmem : ∀ c ∈ comps, (src, c) ∈ st.sent) :
    RefinesLocalSteps R.refine st_mva
      [(comps.foldl (fun st c => I.doDeliver nid (src, c) st) st, 1)] := by
  induction comps generalizing st st_mva with
  | nil =>
    exact ⟨[(st_mva, 1)], .refl, List.Forall₂.cons ⟨href, rfl⟩ .nil⟩
  | cons c cs ih =>
    rw [List.foldl_cons]
    refine refines_trans_single R hvalid_mva
      (R.refine_local st st_mva _ hvalid hvalid_mva href
        (.deliver hnid hbyz (hmem c (by simp)))) (fun st_mva' hvalid' href' => ?_)
    refine ih _ _ ?_ hvalid' href' (fun c' hc' => hmem c' (List.mem_cons_of_mem c hc'))
    exact valid_reach_valid hvalid
      (.single (.ofLocal (e := (I.doDeliver nid (src, c) st, 1))
        (.deliver hnid hbyz (hmem c (by simp))) (List.mem_singleton_self _)))

theorem refines_foldl_doByzSend {nid : ℕ} (comps : List ByteString)
    (st : I.State) (st_mva : MvaState)
    (hvalid : I.sem.ValidState st) (hvalid_mva : mvaSem.ValidState st_mva)
    (href : R.refine st st_mva) (hnid : nid ∈ participants)
    (hbyz : nodeIsByz nid = true) :
    RefinesLocalSteps R.refine st_mva
      [(comps.foldl (fun st c => I.doByzSend nid c st) st, 1)] := by
  induction comps generalizing st st_mva with
  | nil =>
    exact ⟨[(st_mva, 1)], .refl, List.Forall₂.cons ⟨href, rfl⟩ .nil⟩
  | cons c cs ih =>
    rw [List.foldl_cons]
    refine refines_trans_single R hvalid_mva
      (R.refine_local st st_mva [(I.doByzSend nid c st, 1)] hvalid hvalid_mva href
        (.byzSend hnid hbyz)) (fun st_mva' hvalid' href' => ?_)
    refine ih _ _ ?_ hvalid' href'
    exact valid_reach_valid hvalid
      (.single (.ofLocal (e := (I.doByzSend nid c st, 1))
        (.byzSend (payload := c) hnid hbyz) (List.mem_singleton_self _)))

/-- A refinement of `I` to MVA is a refinement of the bundled protocol,
via expansion of bundles into their components. -/
def refinement : MvaRefinement (impl I) where
  refine st st_mva := R.refine (expand I st) st_mva
  refine_init := by rw [expand_init]; exact R.refine_init
  refine_add_valid_vote nid v st st_mva hvalid hvalid_mva href hnid hbyz := by
    rw [expand_doAddValidVote]
    exact R.refine_add_valid_vote nid v _ st_mva (valid_expand hvalid) hvalid_mva href
      hnid hbyz
  refine_propose nid v st st_mva hvalid hvalid_mva href hnid hbyz := by
    rw [expand_doPropose]
    exact R.refine_propose nid v _ st_mva (valid_expand hvalid) hvalid_mva href hnid hbyz
  refine_local st st_mva D hvalid hvalid_mva href hstep := by
    have hvalid₀ := valid_expand hvalid
    cases hstep with
    | deliver hnid hbyz hmem =>
      rename_i nid msg
      cases hd : decodeBundle msg.2 with
      | none =>
        refine refines_singleton R ?_ (expand_doDeliver_of_none st hd)
        exact R.refine_local _ st_mva _ hvalid₀ hvalid_mva href
          (.deliver hnid hbyz (mem_expand_sent hmem _ (by simp [expandMsg, hd])))
      | some comps =>
        refine refines_singleton R ?_ (expand_doDeliver_of_some st hd)
        exact refines_foldl_doDeliver R comps _ st_mva hvalid₀ hvalid_mva href hnid hbyz
          (fun c hc => mem_expand_sent hmem (msg.1, c) (by simp [expandMsg, hd, hc]))
    | localStep hnid hbyz =>
      rename_i nid
      refine refines_of_expand R
        (R.refine_local _ st_mva _ hvalid₀ hvalid_mva href (.localStep hnid hbyz)) ?_
      show List.Forall₂ _ ((impl I).localStepDist nid st) (I.localStepDist nid (expand I st))
      unfold MvaImpl.localStepDist
      have hgen : ∀ L : Dist I.NodeState,
          List.Forall₂ (fun e e₀ => expand I e.1 = e₀.1 ∧ e.2 = e₀.2)
            (L.map fun e => ((impl I).doLocalStep nid e.1 st, e.2))
            (L.map fun e => (I.doLocalStep nid e.1 (expand I st), e.2)) := by
        intro L
        induction L with
        | nil => exact .nil
        | cons e es ih =>
          refine List.Forall₂.cons ⟨?_, rfl⟩ ih
          show expand I ((impl I).doLocalStep nid e.1 st) =
            I.doLocalStep nid e.1 (expand I st)
          exact expand_doLocalStep nid e.1 st
      exact hgen _
    | send hnid hbyz =>
      exact refines_singleton R
        (R.refine_local _ st_mva _ hvalid₀ hvalid_mva href (.send hnid hbyz))
        (expand_doSend _ st)
    | asksActivate hnid hbyz =>
      exact refines_singleton R
        (R.refine_local _ st_mva _ hvalid₀ hvalid_mva href (.asksActivate hnid hbyz))
        (expand_doAsksActivate _ st)
    | asksDeal hnid hbyz =>
      exact refines_singleton R
        (R.refine_local _ st_mva _ hvalid₀ hvalid_mva href (.asksDeal hnid hbyz))
        (expand_doAsksDeal _ st)
    | asksReconstruct hnid hbyz =>
      exact refines_singleton R
        (R.refine_local _ st_mva _ hvalid₀ hvalid_mva href (.asksReconstruct hnid hbyz))
        (expand_doAsksReconstruct _ st)
    | asksCallEval hnid hbyz =>
      exact refines_singleton R
        (R.refine_local _ st_mva _ hvalid₀ hvalid_mva href (.asksCallEval hnid hbyz))
        (expand_doAsksCallEval _ st)
    | crhCallEval hnid hbyz =>
      exact refines_singleton R
        (R.refine_local _ st_mva _ hvalid₀ hvalid_mva href (.crhCallEval hnid hbyz))
        (expand_doCrhCallEval _ st)
    | asksDelivDeal hnid hbyz h1 h2 =>
      exact refines_singleton R
        (R.refine_local _ st_mva _ hvalid₀ hvalid_mva href
          (.asksDelivDeal hnid hbyz h1 h2))
        (expand_doAsksDelivDeal _ _ st)
    | asksDelivEval hnid hbyz h1 h2 =>
      exact refines_singleton R
        (R.refine_local _ st_mva _ hvalid₀ hvalid_mva href
          (.asksDelivEval hnid hbyz h1 h2))
        (expand_doAsksDelivEval _ _ _ st)
    | crhDelivEval hnid hbyz h1 h2 =>
      exact refines_singleton R
        (R.refine_local _ st_mva _ hvalid₀ hvalid_mva href
          (.crhDelivEval hnid hbyz h1 h2))
        (expand_doCrhDelivEval _ _ _ st)
    | byzSend hnid hbyz =>
      rename_i nid payload
      cases hd : decodeBundle payload with
      | none =>
        refine refines_singleton R ?_ (expand_doByzSend_of_none st hd)
        exact R.refine_local _ st_mva [(I.doByzSend nid payload (expand I st), 1)]
          hvalid₀ hvalid_mva href (.byzSend hnid hbyz)
      | some comps =>
        refine refines_singleton R ?_ (expand_doByzSend_of_some st hd)
        exact refines_foldl_doByzSend R comps.reverse _ st_mva hvalid₀ hvalid_mva href
          hnid hbyz
    | asksAdversary hadv =>
      refine refines_of_expand R
        (R.refine_local _ st_mva _ hvalid₀ hvalid_mva href (.asksAdversary hadv)) ?_
      show List.Forall₂ _ ((impl I).asksAdversaryDist _ st)
        (I.asksAdversaryDist _ (expand I st))
      unfold MvaImpl.asksAdversaryDist
      have hgen : ∀ D₀ : Dist AsksState,
          List.Forall₂ (fun e e₀ => expand I e.1 = e₀.1 ∧ e.2 = e₀.2)
            (D₀.map fun e => ({ st with asks := e.1 }, e.2))
            (D₀.map fun e => ({ expand I st with asks := e.1 }, e.2)) := by
        intro D₀
        induction D₀ with
        | nil => exact .nil
        | cons e es ih => exact List.Forall₂.cons ⟨rfl, rfl⟩ ih
      exact hgen _
    | crhByzCall hnid hbyz =>
      exact refines_singleton R
        (R.refine_local _ st_mva _ hvalid₀ hvalid_mva href (.crhByzCall hnid hbyz)) rfl
    | crhFix hfix =>
      exact refines_singleton R
        (R.refine_local _ st_mva _ hvalid₀ hvalid_mva href (.crhFix hfix)) rfl
    | pollReturn hnid hbyz hret =>
      exact refines_singleton R
        (R.refine_local _ st_mva _ hvalid₀ hvalid_mva href
          (.pollReturn hnid hbyz hret))
        (expand_doPollReturn _ st)
  refine_try_return nid v st st_mva hvalid hvalid_mva href hnid hbyz hret := by
    have h := R.refine_try_return nid v _ st_mva (valid_expand hvalid) hvalid_mva href
      hnid hbyz hret
    refine ⟨h.1, h.2.1, ?_⟩
    rw [expand_doReturn]
    exact h.2.2

end Refinement


/-! ### Fair trace and termination transfer -/

section Termination

variable [ConsensusInputConfig] [ConsensusParticipant] [ConsensusNodeAssump]
  [AsksConfig] {I : MvaImpl} (R : MvaRefinement I)

theorem reachable_single_transition {st₀ : I.State} {D₀ : Dist I.State}
    (h : I.ProbStep st₀ D₀) (p : ℚ) :
    I.probSem.Reachable [(st₀, p)] (D₀.map fun e => (e.1, e.2 * p)) := by
  refine .single ?_
  have ht : I.probSem.transition st₀ D₀ := h
  simpa using ProbSemantics.Step.action (P := I.probSem) (d1 := []) (d2 := [])
    (s := (st₀, p)) (s' := D₀) rfl ht

theorem reachable_foldl_doDeliver_dist {nid src : ℕ} (comps : List ByteString)
    (st : I.State) (p : ℚ) (hnid : nid ∈ participants)
    (hbyz : nodeIsByz nid = false) (hmem : ∀ c ∈ comps, (src, c) ∈ st.sent) :
    I.probSem.Reachable [(st, p)]
      [(comps.foldl (fun st c => I.doDeliver nid (src, c) st) st, p)] := by
  induction comps generalizing st with
  | nil => exact .refl
  | cons c cs ih =>
    rw [List.foldl_cons]
    refine Relation.ReflTransGen.trans ?_
      (ih _ (fun c' hc' => hmem c' (List.mem_cons_of_mem c hc')))
    have h := reachable_single_transition (I := I)
      (MvaImpl.ProbStep.ofLocal (.deliver hnid hbyz (hmem c (by simp)))) p
    simpa using h

theorem reachable_foldl_doByzSend_dist {nid : ℕ} (comps : List ByteString)
    (st : I.State) (p : ℚ) (hnid : nid ∈ participants)
    (hbyz : nodeIsByz nid = true) :
    I.probSem.Reachable [(st, p)]
      [(comps.foldl (fun st c => I.doByzSend nid c st) st, p)] := by
  induction comps generalizing st with
  | nil => exact .refl
  | cons c cs ih =>
    rw [List.foldl_cons]
    refine Relation.ReflTransGen.trans ?_ (ih _)
    have h := reachable_single_transition (I := I)
      (show I.ProbStep st _ from .ofLocal (.byzSend (payload := c) hnid hbyz)) p
    simpa using h

/-- A bundled probabilistic transition expands to a reachable distribution
of `I`, with probabilities scaled by `p`. -/
theorem transition_expand {st : (impl I).State} {D : Dist (impl I).State}
    (h : (impl I).ProbStep st D) (p : ℚ) :
    I.probSem.Reachable [(expand I st, p)]
      (D.map fun e => (expand I e.1, e.2 * p)) := by
  cases h with
  | addValidVote hnid hbyz =>
    rename_i nid v
    have h' := reachable_single_transition (I := I)
      (show I.ProbStep (expand I st) [(I.doAddValidVote nid v (expand I st), 1)] from .addValidVote hnid hbyz) p
    simpa [expand_doAddValidVote] using h'
  | propose hnid hbyz =>
    rename_i nid v
    have h' := reachable_single_transition (I := I)
      (show I.ProbStep (expand I st) [(I.doPropose nid v (expand I st), 1)] from .propose hnid hbyz) p
    simpa [expand_doPropose] using h'
  | «return» hnid hbyz hret =>
    rename_i nid v
    have h' := reachable_single_transition (I := I)
      (show I.ProbStep (expand I st) [(I.doReturn nid (expand I st), 1)] from .return hnid hbyz hret) p
    simpa [expand_doReturn] using h'
  | ofLocal hstep =>
    cases hstep with
    | deliver hnid hbyz hmem =>
      rename_i nid msg
      cases hd : decodeBundle msg.2 with
      | none =>
        have h' := reachable_single_transition (I := I)
          (show I.ProbStep (expand I st) _ from .ofLocal
            (.deliver hnid hbyz (mem_expand_sent hmem msg (by simp [expandMsg, hd])))) p
        simpa [expand_doDeliver_of_none st hd] using h'
      | some comps =>
        have h' := reachable_foldl_doDeliver_dist comps (expand I st) p hnid hbyz
          (fun c hc => mem_expand_sent hmem (msg.1, c) (by simp [expandMsg, hd, hc]))
        simpa [expand_doDeliver_of_some st hd] using h'
    | localStep hnid hbyz =>
      rename_i nid
      have heq : ((impl I).localStepDist nid st).map (fun e => (expand I e.1, e.2 * p)) =
          (I.localStepDist nid (expand I st)).map (fun e => (e.1, e.2 * p)) := by
        unfold MvaImpl.localStepDist
        rw [List.map_map, List.map_map]
        apply List.map_congr_left
        intro e _
        show (expand I ((impl I).doLocalStep nid e.1 st), e.2 * p) =
          (I.doLocalStep nid e.1 (expand I st), e.2 * p)
        exact congrArg (fun x => (x, e.2 * p)) (expand_doLocalStep nid e.1 st)
      rw [heq]
      exact reachable_single_transition (I := I)
        (show I.ProbStep (expand I st) (I.localStepDist nid (expand I st))
          from .ofLocal (.localStep hnid hbyz)) p
    | send hnid hbyz =>
      rename_i nid
      have h' := reachable_single_transition (I := I)
        (show I.ProbStep (expand I st) [(I.doSend nid (expand I st), 1)] from .ofLocal (.send hnid hbyz)) p
      simpa [expand_doSend] using h'
    | asksActivate hnid hbyz =>
      rename_i nid
      have h' := reachable_single_transition (I := I)
        (show I.ProbStep (expand I st) [(I.doAsksActivate nid (expand I st), 1)] from .ofLocal (.asksActivate hnid hbyz)) p
      simpa [expand_doAsksActivate] using h'
    | asksDeal hnid hbyz =>
      rename_i nid
      have h' := reachable_single_transition (I := I)
        (show I.ProbStep (expand I st) [(I.doAsksDeal nid (expand I st), 1)] from .ofLocal (.asksDeal hnid hbyz)) p
      simpa [expand_doAsksDeal] using h'
    | asksReconstruct hnid hbyz =>
      rename_i nid
      have h' := reachable_single_transition (I := I)
        (show I.ProbStep (expand I st) [(I.doAsksReconstruct nid (expand I st), 1)] from .ofLocal (.asksReconstruct hnid hbyz)) p
      simpa [expand_doAsksReconstruct] using h'
    | asksCallEval hnid hbyz =>
      rename_i nid
      have h' := reachable_single_transition (I := I)
        (show I.ProbStep (expand I st) [(I.doAsksCallEval nid (expand I st), 1)] from .ofLocal (.asksCallEval hnid hbyz)) p
      simpa [expand_doAsksCallEval] using h'
    | crhCallEval hnid hbyz =>
      rename_i nid
      have h' := reachable_single_transition (I := I)
        (show I.ProbStep (expand I st) [(I.doCrhCallEval nid (expand I st), 1)] from .ofLocal (.crhCallEval hnid hbyz)) p
      simpa [expand_doCrhCallEval] using h'
    | asksDelivDeal hnid hbyz h1 h2 =>
      rename_i nid d
      have h' := reachable_single_transition (I := I)
        (show I.ProbStep (expand I st) [(I.doAsksDelivDeal nid d (expand I st), 1)]
          from .ofLocal (.asksDelivDeal hnid hbyz h1 h2)) p
      simpa [expand_doAsksDelivDeal] using h'
    | asksDelivEval hnid hbyz h1 h2 =>
      rename_i nid e v
      have h' := reachable_single_transition (I := I)
        (show I.ProbStep (expand I st) [(I.doAsksDelivEval nid e v (expand I st), 1)]
          from .ofLocal (.asksDelivEval hnid hbyz h1 h2)) p
      simpa [expand_doAsksDelivEval] using h'
    | crhDelivEval hnid hbyz h1 h2 =>
      rename_i nid str h
      have h' := reachable_single_transition (I := I)
        (show I.ProbStep (expand I st) [(I.doCrhDelivEval nid str h (expand I st), 1)]
          from .ofLocal (.crhDelivEval hnid hbyz h1 h2)) p
      simpa [expand_doCrhDelivEval] using h'
    | byzSend hnid hbyz =>
      rename_i nid payload
      cases hd : decodeBundle payload with
      | none =>
        have h' := reachable_single_transition (I := I)
          (show I.ProbStep (expand I st) _ from .ofLocal
            (.byzSend (payload := payload) hnid hbyz)) p
        simpa [expand_doByzSend_of_none st hd] using h'
      | some comps =>
        have h' := reachable_foldl_doByzSend_dist comps.reverse (expand I st) p hnid hbyz
        simpa [expand_doByzSend_of_some st hd] using h'
    | asksAdversary hadv =>
      rename_i D
      have heq : ((impl I).asksAdversaryDist D st).map
            (fun e => (expand I e.1, e.2 * p)) =
          (I.asksAdversaryDist D (expand I st)).map (fun e => (e.1, e.2 * p)) := by
        unfold MvaImpl.asksAdversaryDist
        rw [List.map_map, List.map_map]
        apply List.map_congr_left
        intro e _
        rfl
      rw [heq]
      exact reachable_single_transition (I := I)
        (show I.ProbStep (expand I st) (I.asksAdversaryDist D (expand I st))
          from .ofLocal (.asksAdversary hadv)) p
    | crhByzCall hnid hbyz =>
      rename_i nid str
      have h' := reachable_single_transition (I := I)
        (show I.ProbStep (expand I st) [(I.doCrhByzCall nid str (expand I st), 1)]
          from .ofLocal (.crhByzCall hnid hbyz)) p
      exact h'
    | crhFix hfix =>
      rename_i str h
      have h' := reachable_single_transition (I := I)
        (show I.ProbStep (expand I st) [(I.doCrhFix str h (expand I st), 1)]
          from .ofLocal (.crhFix hfix)) p
      exact h'
    | pollReturn hnid hbyz hret =>
      rename_i nid
      have h' := reachable_single_transition (I := I)
        (show I.ProbStep (expand I st) [(I.doPollReturn nid (expand I st), 1)]
          from .ofLocal (.pollReturn hnid hbyz hret)) p
      simpa [expand_doPollReturn] using h'

theorem step_expand {d d' : Dist (impl I).State}
    (h : (impl I).probSem.Step d d') :
    I.probSem.Reachable (d.map fun e => (expand I e.1, e.2))
      (d'.map fun e => (expand I e.1, e.2)) := by
  cases h with
  | split hdecomp hl hsum =>
    rename_i d1 d2 s l
    subst hdecomp
    refine .single ?_
    have h : I.probSem.Step
        ((d1.map fun e => (expand I e.1, e.2)) ++ (expand I s.1, s.2) ::
          d2.map fun e => (expand I e.1, e.2))
        ((d1.map fun e => (expand I e.1, e.2)) ++
          ((l.map fun x => (expand I s.1, x * s.2)) ++
          d2.map fun e => (expand I e.1, e.2))) :=
      ProbSemantics.Step.split rfl hl hsum
    simpa only [List.map_append, List.map_cons, List.map_map, Function.comp_def,
      List.append_assoc] using h
  | action hdecomp ht =>
    rename_i d1 d2 s s'
    subst hdecomp
    have hmid := transition_expand (I := I) ht s.2
    simp only [List.map_append, List.map_cons, List.map_map, Function.comp_def]
    exact ProbSemantics.reachable_dist_app .refl
      (ProbSemantics.reachable_dist_app hmid .refl)
  | perm hp =>
    exact .single (.perm (hp.map _))

theorem reachable_expand_dist {e : (impl I).State × ℚ} {x : Dist (impl I).State}
    (h : (impl I).probSem.Reachable [e] x) :
    I.probSem.Reachable [(expand I e.1, e.2)] (x.map fun e => (expand I e.1, e.2)) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.trans (step_expand hstep)

/-- Expand every state in a segmented trace. -/
def expandTrace (m : ℕ → List (Dist (impl I).State)) : ℕ → List (Dist I.State) :=
  fun k => (m k).map fun D => D.map fun e => (expand I e.1, e.2)

theorem forall₂_map_map {α β γ δ : Type*} {R₁ : α → β → Prop} {R₂ : γ → δ → Prop}
    {f : α → γ} {g : β → δ} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R₁ l₁ l₂) (himp : ∀ a b, R₁ a b → R₂ (f a) (g b)) :
    List.Forall₂ R₂ (l₁.map f) (l₂.map g) := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih => exact .cons (himp _ _ hab) ih

theorem flatten_expandTrace (m : ℕ → List (Dist (impl I).State)) (k : ℕ) :
    (expandTrace m k).flatten =
      (m k).flatten.map fun e => (expand I e.1, e.2) := by
  show ((m k).map fun D => D.map fun e => (expand I e.1, e.2)).flatten =
    (m k).flatten.map fun e => (expand I e.1, e.2)
  induction (m k) with
  | nil => rfl
  | cons D Ds ih => simp only [List.map_cons, List.flatten_cons, List.map_append, ih]

theorem segmentTrace_expand {m : ℕ → List (Dist (impl I).State)}
    (h : SegmentTrace (impl I).probSem m) :
    SegmentTrace I.probSem (expandTrace m) where
  init_prob_valid e he := by
    rw [flatten_expandTrace] at he
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 he
    exact h.init_prob_valid e₀ he₀
  init_state_valid e he := by
    rw [flatten_expandTrace] at he
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 he
    exact valid_expand (h.init_state_valid e₀ he₀)
  step_valid k := by
    rw [flatten_expandTrace]
    show ValidTimeStep I.probSem _ (expandTrace m (k + 1))
    unfold expandTrace
    exact forall₂_map_map (h.step_valid k) (fun e x hx => reachable_expand_dist hx)

theorem sgtRefinement_expandTrace (m : ℕ → List (Dist (impl I).State)) :
    SgtRefinement m (expandTrace m) (fun st st₀ => expand I st = st₀) := by
  intro k
  unfold expandTrace
  induction (m k) with
  | nil => exact .nil
  | cons D Ds ih =>
    refine List.Forall₂.cons ?_ ih
    induction D with
    | nil => exact .nil
    | cons e es ih' => exact List.Forall₂.cons ⟨rfl, rfl⟩ ih'

theorem countOf_expand (c : NetCounter) (st : (impl I).State) (nid : ℕ) :
    c.countOf (expand I st).toNetState nid = c.countOf st.toNetState nid := by
  cases c <;> rfl

theorem expandMsg_sender {msg x : Message} (h : x ∈ expandMsg msg) : x.1 = msg.1 := by
  unfold expandMsg at h
  cases hd : decodeBundle msg.2 with
  | none =>
    rw [hd, List.mem_singleton] at h
    rw [h]
  | some comps =>
    rw [hd] at h
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 h
    rfl

theorem fair_expand {m : ℕ → List (Dist (impl I).State)} {bigStep smallStep : ℕ}
    (h : FairNetworkTrace (impl I) m bigStep smallStep) :
    FairNetworkTrace I (expandTrace m) bigStep smallStep where
  sgt := segmentTrace_expand h.sgt
  progress c nid hnid hbyz := by
    refine bounded_eventual_refine h.sgt (segmentTrace_expand h.sgt)
      (sgtRefinement_expandTrace m) (fun s₁ s₁' s₂ s₂' _ _ hA _ _ hr hr' => ?_)
      (h.progress c nid hnid hbyz)
    subst hr; subst hr'
    rwa [countOf_expand, countOf_expand]
  delivery := by
    refine bounded_eventual_refine h.sgt (segmentTrace_expand h.sgt)
      (sgtRefinement_expandTrace m) (fun s₁ s₁' s₂ s₂' _ _ hA _ _ hr hr' => ?_)
      h.delivery
    subst hr; subst hr'
    intro msg hmsg hpart hbyz nid hnid hbyz'
    obtain ⟨B, hB, hmsgB⟩ := List.mem_flatMap.1 hmsg
    have hsender : B.1 = msg.1 := (expandMsg_sender hmsgB).symm
    have hdel := hA B hB (hsender.symm ▸ hpart) (hsender.symm ▸ hbyz) nid hnid hbyz'
    refine List.mem_flatMap.2 ⟨(nid, B), hdel, ?_⟩
    unfold expandMsg at hmsgB
    unfold expandDelivered
    cases hd : decodeBundle B.2 with
    | none =>
      rw [hd] at hmsgB
      rw [List.mem_singleton.1 hmsgB]
      simp [hd]
    | some comps =>
      rw [hd] at hmsgB
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hmsgB
      exact List.mem_reverse.2 (List.mem_map.2 ⟨c, hc, rfl⟩)
  asksEval := by
    refine bounded_eventual_refine h.sgt (segmentTrace_expand h.sgt)
      (sgtRefinement_expandTrace m) (fun s₁ s₁' s₂ s₂' _ _ hA _ _ hr hr' => ?_)
      h.asksEval
    subst hr; subst hr'
    obtain ⟨rfl, hP⟩ := hA
    exact ⟨rfl, hP⟩
  crhEval := by
    refine bounded_eventual_refine h.sgt (segmentTrace_expand h.sgt)
      (sgtRefinement_expandTrace m) (fun s₁ s₁' s₂ s₂' _ _ hA _ _ hr hr' => ?_)
      h.crhEval
    subst hr; subst hr'
    obtain ⟨rfl, hP⟩ := hA
    exact ⟨rfl, hP⟩
  dealDelivery := by
    refine bounded_eventual_refine h.sgt (segmentTrace_expand h.sgt)
      (sgtRefinement_expandTrace m) (fun s₁ s₁' s₂ s₂' _ _ hA _ _ hr hr' => ?_)
      h.dealDelivery
    subst hr; subst hr'
    exact hA
  crhByzBound := by
    refine bounded_eventual_refine h.sgt (segmentTrace_expand h.sgt)
      (sgtRefinement_expandTrace m) (fun s₁ s₁' s₂ s₂' _ _ hA _ _ hr hr' => ?_)
      h.crhByzBound
    subst hr; subst hr'
    obtain ⟨rfl, hP⟩ := hA
    exact ⟨rfl, hP⟩

theorem sgtRefinement_expandTrace_mM {m : ℕ → List (Dist (impl I).State)}
    {mM : ℕ → List (Dist MvaState)}
    (href : SgtRefinement m mM (fun st st_mva => R.refine (expand I st) st_mva)) :
    SgtRefinement (expandTrace m) mM R.refine := by
  intro k
  refine forall₂_comp (List.Forall₂.flip (sgtRefinement_expandTrace m k))
    (href k) (fun D₀ D DM h₁ h₂ => ?_)
  exact forall₂_comp (List.Forall₂.flip h₁) h₂
    (fun e₀ e e' h₁' h₂' => ⟨by rw [← h₁'.1]; exact h₂'.1, h₁'.2.symm.trans h₂'.2⟩)

/-- Termination of `I` (with refinement `R`) gives termination of the
bundled protocol (with the expanded refinement), with the same constants:
fair traces expand, and the MVA trace is unchanged. -/
theorem termination (hterm : Consensus.Termination I R) :
    Consensus.Termination (impl I) (refinement R) := by
  intro m bigStep smallStep hfair mM sgtM hrefM voteDelay hspread ε hε
  exact hterm (expandTrace m) bigStep smallStep (fair_expand hfair) mM sgtM
    (sgtRefinement_expandTrace_mM R hrefM) voteDelay hspread ε hε

end Termination

end Bundle
