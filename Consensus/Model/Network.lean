import Mathlib.Data.Finmap

/-!
# Message-passing networks

Messages, delivery records, and the global state of a message-passing implementation.
-/

/-- Message payloads. -/
abbrev ByteString := List UInt8

/-- A message `(sender, payload)`. All messages are broadcast: a message intended for a specific
receiver may encode the receiver in its payload, but can still be delivered to every node. -/
abbrev Message := ℕ × ByteString

/-- A delivery record `(receiver, message)`. -/
abbrev Delivery := ℕ × Message

/-- The global state of a message-passing implementation: the local state of each node, the list
of sent messages, the list of delivery records, and (as ghost state) the number of local steps,
of sends, of calls to the secret sharing and hash functionalities, and of polls of `tryReturn`
executed by each node. A node missing from `nodes` is in its initial state. -/
structure NetState (NodeState : Type) where
  nodes : Finmap fun _ : ℕ => NodeState
  sent : List Message
  delivered : List Delivery
  /-- Ghost state: the number of local steps executed by each node, used to keep track of local
  steps in liveness proofs. -/
  localStepCount : Finmap fun _ : ℕ => ℕ
  /-- Ghost state: the number of times each node has sent its messages (with `send`), used to keep
  track of sending in liveness proofs. -/
  sendCount : Finmap fun _ : ℕ => ℕ
  /-- Ghost state: the number of times each node has activated deals of the secret sharing
  functionality (with `asksActivate`), used in liveness proofs. -/
  asksActivateCount : Finmap fun _ : ℕ => ℕ
  /-- Ghost state: the number of times each node has dealt secrets (with `asksDeal`), used in
  liveness proofs. -/
  asksDealCount : Finmap fun _ : ℕ => ℕ
  /-- Ghost state: the number of times each node has requested reconstructions (with
  `asksReconstruct`), used in liveness proofs. -/
  asksReconstructCount : Finmap fun _ : ℕ => ℕ
  /-- Ghost state: the number of times each node has requested hashes of secrets (with
  `asksCallEval`), used in liveness proofs. -/
  asksCallEvalCount : Finmap fun _ : ℕ => ℕ
  /-- Ghost state: the number of times each node has requested digests of the hash function (with
  `crhCallEval`), used in liveness proofs. -/
  crhCallEvalCount : Finmap fun _ : ℕ => ℕ
  /-- Ghost state: the number of times each node has been polled to see whether it is ready to
  return (by returning, or by a poll that finds it not ready), used in liveness proofs. -/
  tryReturnCount : Finmap fun _ : ℕ => ℕ

/-- The number of local steps executed by node `nid` (`0` if `nid` is missing from the map). -/
def NetState.localStepCountOf {NodeState : Type} (st : NetState NodeState) (nid : ℕ) : ℕ :=
  (st.localStepCount.lookup nid).getD 0

/-- The number of times node `nid` has sent its messages (`0` if `nid` is missing from the map). -/
def NetState.sendCountOf {NodeState : Type} (st : NetState NodeState) (nid : ℕ) : ℕ :=
  (st.sendCount.lookup nid).getD 0

/-- The number of times node `nid` has activated deals (`0` if `nid` is missing from the map). -/
def NetState.asksActivateCountOf {NodeState : Type} (st : NetState NodeState) (nid : ℕ) : ℕ :=
  (st.asksActivateCount.lookup nid).getD 0

/-- The number of times node `nid` has dealt secrets (`0` if `nid` is missing from the map). -/
def NetState.asksDealCountOf {NodeState : Type} (st : NetState NodeState) (nid : ℕ) : ℕ :=
  (st.asksDealCount.lookup nid).getD 0

/-- The number of times node `nid` has requested reconstructions (`0` if `nid` is missing from the
map). -/
def NetState.asksReconstructCountOf {NodeState : Type} (st : NetState NodeState) (nid : ℕ) : ℕ :=
  (st.asksReconstructCount.lookup nid).getD 0

/-- The number of times node `nid` has requested hashes of secrets (`0` if `nid` is missing from the
map). -/
def NetState.asksCallEvalCountOf {NodeState : Type} (st : NetState NodeState) (nid : ℕ) : ℕ :=
  (st.asksCallEvalCount.lookup nid).getD 0

/-- The number of times node `nid` has requested digests (`0` if `nid` is missing from the map). -/
def NetState.crhCallEvalCountOf {NodeState : Type} (st : NetState NodeState) (nid : ℕ) : ℕ :=
  (st.crhCallEvalCount.lookup nid).getD 0

/-- The number of times node `nid` has been polled for returning (`0` if `nid` is missing from the
map). -/
def NetState.tryReturnCountOf {NodeState : Type} (st : NetState NodeState) (nid : ℕ) : ℕ :=
  (st.tryReturnCount.lookup nid).getD 0
