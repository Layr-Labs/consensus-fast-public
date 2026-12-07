import Consensus.Model.ConfigByzantine
import Consensus.Model.SegmentTrace
import Consensus.Protocol.Interface

/-!
# Fair network traces

Liveness properties of an MVA implementation (`MvaImpl`) only hold on traces where the scheduler,
which is controlled by the adversary, lets honest nodes make progress. This file defines such
traces, as segmented traces (`Consensus.Model.SegmentTrace`) of the implementation, in a byzantine
configuration. A *fair network trace* with constants `bigStep` and `smallStep` satisfies:
1. Over each period of `smallStep` time steps, every counter of `NetState` of every honest node
   increases: each honest node takes local steps, sends its messages, calls the secret sharing and
   hash functionalities, and is polled for returning (`NetCounter`).
2. Over each period of `bigStep` time steps, every message sent by an honest node is delivered to
   every honest node (including the sender itself).
3. At every time point, pending hash evaluations of the secret sharing functionality requested by
   honest nodes have been completed, as soon as the secret may be revealed (`AsksRevealable`).
   Hashes of secrets are computed locally once the secret is known, and a trace can always be
   extended to complete these calls without affecting the other conditions.
4. At every time point, pending evaluations of the hash function requested by honest nodes have been
   completed, unless the hash functionality is stuck (`CrhStuck`) and the digest is not fixed yet.
   The rationale is the same as above.
5. Over each period of `bigStep` time steps, every deal of the secret sharing functionality whose
   dealer is honest, or that some honest node has already learned of, is learned of by every honest
   node that has activated it. Reliable sharing of a deal is a protocol over the network, so it is
   subject to the same delay as message delivery.
6. At every time point, the byzantine nodes have evaluated the hash function at most `2^128` times
   in total (`CrhState.byzCalls`). Otherwise the byzantine nodes could drive the hash
   functionality to the stuck state (`CrhStuck`, all `2^256` digests used) by themselves, which
   would break the liveness of every protocol using it. With this bound, honest nodes only need to
   keep the number of their own evaluations bounded. A protocol that does not terminate within a
   bounded number of rounds (which should happen with negligible probability) can fall back to a
   protocol that does not use the hash function.

Conditions 1, 2 and 5 are stated with `BoundedEventual`, conditions 3, 4 and 6 with `Always`.
-/

open Byzantine

/-- The ghost counters of `NetState`. -/
inductive NetCounter
  | localStep
  | send
  | asksActivate
  | asksDeal
  | asksReconstruct
  | asksCallEval
  | crhCallEval
  | tryReturn
  deriving DecidableEq, Repr

/-- The value of counter `c` of node `nid`. -/
def NetCounter.countOf {NodeState : Type} : NetCounter → NetState NodeState → ℕ → ℕ
  | .localStep => NetState.localStepCountOf
  | .send => NetState.sendCountOf
  | .asksActivate => NetState.asksActivateCountOf
  | .asksDeal => NetState.asksDealCountOf
  | .asksReconstruct => NetState.asksReconstructCountOf
  | .asksCallEval => NetState.asksCallEvalCountOf
  | .crhCallEval => NetState.crhCallEvalCountOf
  | .tryReturn => NetState.tryReturnCountOf

section NetworkFairness

variable [ConsensusInputConfig] [ConsensusParticipant] [ConsensusNodeAssump] [AsksConfig]

/-- A fair network trace of the implementation `I`: a segmented trace `m` of `I` satisfying the
fairness conditions with constants `bigStep` and `smallStep` (see the module documentation). -/
structure FairNetworkTrace (I : MvaImpl) (m : ℕ → List (Dist I.State)) (bigStep smallStep : ℕ) :
    Prop where
  sgt : SegmentTrace I.probSem m
  /-- Over each period of `smallStep`, every counter of every honest node increases. -/
  progress : ∀ (c : NetCounter) (nid : ℕ), nid ∈ participants → nodeIsByz nid = false →
    BoundedEventual m (fun st st' =>
      c.countOf st.toNetState nid < c.countOf st'.toNetState nid) smallStep
  /-- Over each period of `bigStep`, the messages sent by honest nodes are delivered to all honest
  nodes. -/
  delivery : BoundedEventual m (fun st st' =>
    ∀ msg ∈ st.sent, msg.1 ∈ participants → nodeIsByz msg.1 = false →
      ∀ nid, nid ∈ participants → nodeIsByz nid = false → (nid, msg) ∈ st'.delivered) bigStep
  /-- Pending hash evaluations of secrets by honest nodes are completed as soon as the secret may
  be revealed. In valid states, this includes the hashes whose value has already been fixed
  (`asks_eval_has_recons`). -/
  asksEval : Always m fun st =>
    ∀ nid e, nid ∈ participants → nodeIsByz nid = false → (nid, e) ∈ st.asks.evalCalls →
      AsksRevealable st.asks e → (nid, e) ∈ st.asks.evalDelivs
  /-- Pending hash evaluations by honest nodes are completed, unless the hash functionality is stuck
  and the digest has not been fixed. -/
  crhEval : Always m fun st =>
    ∀ nid str, nid ∈ participants → nodeIsByz nid = false → (nid, str) ∈ st.crh.evalCalls →
      (st.crh.evalOf str ≠ none ∨ ¬ CrhStuck st.crh) → (nid, str) ∈ st.crh.evalDelivs
  /-- Over each period of `bigStep`, the deals whose dealer is honest, or that some honest node has
  learned of, are learned of by the honest nodes that have activated them. -/
  dealDelivery : BoundedEventual m (fun st st' =>
    ∀ d ∈ st.asks.deals, (nodeIsByz d.1 = false ∨
        ∃ n, n ∈ participants ∧ nodeIsByz n = false ∧ (n, d) ∈ st.asks.delivDeals) →
      ∀ nid, nid ∈ participants → nodeIsByz nid = false → (nid, d) ∈ st.asks.activations →
        (nid, d) ∈ st'.asks.delivDeals) bigStep
  /-- The byzantine nodes evaluate the hash function at most `2^128` times in total. -/
  crhByzBound : Always m fun st => st.crh.byzCalls.length ≤ 2 ^ 128

end NetworkFairness
