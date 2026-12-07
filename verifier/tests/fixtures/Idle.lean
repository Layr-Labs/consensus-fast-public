-- A real protocol interface with no outputs, for negative acceptance fixtures.
def idleProtocol : Consensus.Submission := fun p =>
  letI := p.input
  { NodeState := Unit
    nodeInit := fun _ => ()
    addValidVote := fun _ _ s => s
    propose := fun _ _ s => s
    handleMsg := fun _ _ s => s
    localStep := fun _ s => [(s, 1)]
    localStep_valid := by intro n s; constructor <;> simp [DistProbValid]
    send := fun _ s => (s, [])
    asksActivate := fun _ s => (s, [])
    asksDeal := fun _ s => (s, [])
    asksReconstruct := fun _ s => (s, [])
    asksCallEval := fun _ s => (s, [])
    crhCallEval := fun _ s => (s, [])
    asksHandleDelivDeal := fun _ _ s => s
    asksHandleDelivEval := fun _ _ _ s => s
    crhHandleDelivEval := fun _ _ _ s => s
    tryReturn := fun _ _ => none
    markReturned := fun _ s => s }
