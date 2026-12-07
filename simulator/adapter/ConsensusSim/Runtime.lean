import Consensus.Protocol
import ConsensusSim.Parameters

/-!
Organizer-owned runtime of the simulator ABI, adapted to BFT_simulator.

This module imports no candidate code. Nothing a candidate declares exists when it is elaborated:
no name that could shadow one written here, no instance, no notation. The sampler and the ABI
wrappers below therefore mean what this file says, whatever the submission contains.

The candidate protocol enters only as the argument of `sessionOf`. `ConsensusSim.Adapter`, the one
organizer module elaborated after candidate code, supplies it through
`consensus_sim_bind_candidate_protocol`.

The six-argument session ABI and owned-reference convention match upstream. Each session runs one
protocol at public byte-string parameters. The source proof concerns abstract executions; the
compiler, ABI glue and scheduler remain part of the documented execution trust boundary.
-/
open Byzantine
namespace ConsensusSim.Runtime

structure Session where
  impl : @MvaImpl ConsensusSim.valueConfig

/-- Largest number of branches of a `localStep` distribution (see the adapter README). -/
def maxBranches : ℕ := 65536

/-- Node ids leave Lean as `UInt64`. Ids that do not fit are mapped to the largest value, which is
never a participant, instead of wrapping around onto a real node. -/
def idOut (i : ℕ) : UInt64 := if i < UInt64.size then i.toUInt64 else (UInt64.size - 1).toUInt64

def bytesOut (l : ByteString) : ByteArray := l.toByteArray

def dealOut (d : DealId) : UInt64 × ByteArray := (idOut d.1, bytesOut d.2)

def evalOut (e : EvalId) : (UInt64 × ByteArray) × ByteArray := (dealOut e.1, bytesOut e.2)

/-- A 32-byte digest from the bytes C passes. Missing bytes read as zero, extra bytes are
ignored. -/
def digestIn (b : ByteArray) : Digest := Vector.ofFn fun i : Fin 32 => b.data.getD i.val 0

/-- Walk the distribution until the cumulative probability exceeds `u`. `last` is returned if that
never happens, which a valid distribution (`localStep_valid`) excludes for `u < 1`. -/
def sampleFrom {σ : Type} : Dist σ → ℚ → ℚ → σ → σ
  | [], _, _, last => last
  | (x, p) :: rest, u, acc, _ => if u < acc + p then x else sampleFrom rest u (acc + p) x

/-- Sample a finite distribution with the number `rand`, read as `rand / 2^64 ∈ [0, 1)`. A point
distribution, the common case, is returned without arithmetic. An empty one leaves the state
unchanged. -/
def sample {σ : Type} (d : Dist σ) (current : σ) (rand : UInt64) : σ :=
  match d with
  | [] => current
  | [e] => e.1
  | _ => sampleFrom d ((rand.toNat : ℚ) / (UInt64.size : ℚ)) 0 current

/-- The session of `protocol` at the public parameters of a scenario. Parameters are checked by the
organizer wrapper before the ABI call that reaches this function. Sampled committees are outside the
certified standard configuration. -/
def sessionOf (protocol : Consensus.Submission) (n q w m samples : UInt64) : Session :=
  letI : Inhabited Session := ⟨⟨protocol (parameters 1 2 (by decide))⟩⟩
  let f := (n.toNat - 1) / 3
  if samples != 0 then
    panic! "sampled committees are not supported by the certified challenge adapter"
  else if h : n.toNat = 3 * f + 1 ∧ q.toNat = 2 * f + 1 ∧ w.toNat = f + 1 ∧ 2 ≤ m.toNat then
    { impl := protocol (parameters f m.toNat h.2.2.2) }
  else
    panic! "unsupported consensus parameters"

/-! ### Exported functions

`sim_session_new` is the only function of the ABI that is not exported here: it is the binding of
the candidate protocol, declared by `consensus_sim_bind_candidate_protocol`. -/

@[export sim_node_init]
def nodeInit (s : Session) (nid : UInt64) : s.impl.NodeState :=
  s.impl.nodeInit nid.toNat

@[export sim_add_valid_vote]
def addValidVote (s : Session) (nid : UInt64) (value : ByteArray)
    (st : s.impl.NodeState) : s.impl.NodeState :=
  s.impl.addValidVote nid.toNat value.toList st

@[export sim_propose]
def propose (s : Session) (nid : UInt64) (value : ByteArray)
    (st : s.impl.NodeState) : s.impl.NodeState :=
  s.impl.propose nid.toNat value.toList st

@[export sim_handle_msg]
def handleMsg (s : Session) (nid sender : UInt64) (payload : ByteArray)
    (st : s.impl.NodeState) : s.impl.NodeState :=
  s.impl.handleMsg nid.toNat (sender.toNat, payload.toList) st

/-- One local step: the distribution returned by `localStep` is sampled with `rand`. A distribution
with more than `maxBranches` branches is a violation of the runtime policy and panics, which the
simulator reports as a protocol failure. -/
@[export sim_local_step]
def localStep (s : Session) (nid : UInt64) (st : s.impl.NodeState) (rand : UInt64) :
    s.impl.NodeState :=
  let d := s.impl.localStep nid.toNat st
  if d.length > maxBranches || !d.all (fun e => decide (0 ≤ e.2) && (e.2 * (UInt64.size : ℚ)).den == 1) then
    letI : Inhabited s.impl.NodeState := ⟨st⟩
    panic! "localStep requires at most 65536 branches with nonnegative probabilities on the 64-bit grid"
  else
    sample d st rand

@[export sim_send]
def send (s : Session) (nid : UInt64) (st : s.impl.NodeState) :
    s.impl.NodeState × Array ByteArray :=
  let r := s.impl.send nid.toNat st
  (r.1, (r.2.map bytesOut).toArray)

@[export sim_asks_activate]
def asksActivate (s : Session) (nid : UInt64) (st : s.impl.NodeState) :
    s.impl.NodeState × Array (UInt64 × ByteArray) :=
  let r := s.impl.asksActivate nid.toNat st
  (r.1, (r.2.map dealOut).toArray)

@[export sim_asks_deal]
def asksDeal (s : Session) (nid : UInt64) (st : s.impl.NodeState) :
    s.impl.NodeState × Array ByteArray :=
  let r := s.impl.asksDeal nid.toNat st
  (r.1, (r.2.map bytesOut).toArray)

@[export sim_asks_reconstruct]
def asksReconstruct (s : Session) (nid : UInt64) (st : s.impl.NodeState) :
    s.impl.NodeState × Array (UInt64 × ByteArray) :=
  let r := s.impl.asksReconstruct nid.toNat st
  (r.1, (r.2.map dealOut).toArray)

@[export sim_asks_call_eval]
def asksCallEval (s : Session) (nid : UInt64) (st : s.impl.NodeState) :
    s.impl.NodeState × Array ((UInt64 × ByteArray) × ByteArray) :=
  let r := s.impl.asksCallEval nid.toNat st
  (r.1, (r.2.map evalOut).toArray)

@[export sim_crh_call_eval]
def crhCallEval (s : Session) (nid : UInt64) (st : s.impl.NodeState) :
    s.impl.NodeState × Array ByteArray :=
  let r := s.impl.crhCallEval nid.toNat st
  (r.1, (r.2.map bytesOut).toArray)

@[export sim_asks_deliv_deal]
def asksDelivDeal (s : Session) (nid dealer : UInt64) (tag : ByteArray)
    (st : s.impl.NodeState) : s.impl.NodeState :=
  s.impl.asksHandleDelivDeal nid.toNat (dealer.toNat, tag.toList) st

@[export sim_asks_deliv_eval]
def asksDelivEval (s : Session) (nid dealer : UInt64) (tag data : ByteArray)
    (value : UInt64) (st : s.impl.NodeState) : s.impl.NodeState :=
  s.impl.asksHandleDelivEval nid.toNat ((dealer.toNat, tag.toList), data.toList) value.toNat st

@[export sim_crh_deliv_eval]
def crhDelivEval (s : Session) (nid : UInt64) (str digest : ByteArray)
    (st : s.impl.NodeState) : s.impl.NodeState :=
  s.impl.crhHandleDelivEval nid.toNat str.toList (digestIn digest) st

@[export sim_try_return]
def tryReturn (s : Session) (nid : UInt64) (st : s.impl.NodeState) : Option ByteArray :=
  (s.impl.tryReturn nid.toNat st).map bytesOut

@[export sim_mark_returned]
def markReturned (s : Session) (nid : UInt64) (st : s.impl.NodeState) : s.impl.NodeState :=
  s.impl.markReturned nid.toNat st

/-- Declares `ConsensusSim.Adapter.sessionNew`, the `sim_session_new` of the simulator ABI, as
`sessionOf` applied to the root constant `ConsensusCandidate.protocol`.

The declaration is written here, as syntax, and not as source text of the module that imports the
candidate. Its identifiers are resolved in this module; the candidate protocol alone is named from
the root, because it does not exist yet. Where the command runs, no text is parsed and no name is
looked up in an environment the candidate has extended: a declaration of the candidate that shadows
a name, a notation or an instance cannot change what `sim_session_new` runs. -/
macro "consensus_sim_bind_candidate_protocol" : command =>
  `(@[export $(Lean.mkIdent `sim_session_new):ident]
    def $(Lean.mkIdent `ConsensusSim.Adapter.sessionNew) (n q w m samples _seed : UInt64) : Session :=
      sessionOf $(Lean.mkIdent `_root_.ConsensusCandidate.protocol) n q w m samples)

end ConsensusSim.Runtime
