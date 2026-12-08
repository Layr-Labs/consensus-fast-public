import ConsensusCandidate.Specs.DasSafety2

/-!
# Lock quorums

A node records, as a lock `(j, v)`, that it has sent `Ready(v)` in the round-`0` RBC2 instance of
`j` (`Node.recvLock`, called by the reliable broadcast layer through `rbcHandlePeek`). Then the value
of that instance is `v` (`das_locks_correct`). If a node holds locks for `v` from a quorum of senders
(`Node.LockReady`), every honest decision of round `0`, hence of every round, is `committed v` or
`maybeCommitted v` (`das_lockReady_decision`, `das_lock_safety`), and `v` agrees with a value
voted for or chosen by all participants (`das_lock_unanimous`, `das_lock_ready`) and with other
lock quorums (`das_lock_lock`).
-/

open Semantics Byzantine

attribute [local instance_reducible] Das.impl

namespace Das

section Lock

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [AsksConfig] [TroConfig] {f : ℕ} [StandardConfig f]

omit [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] [StandardConfig f] in
theorem Node.mem_lockSenders {s : Node} {v : ConsensusVal} {j : ℕ} :
    j ∈ s.lockSenders v ↔ j ∈ participants ∧ (j, v) ∈ s.fast.locks := by
  unfold Node.lockSenders
  simp only [List.mem_filter, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    bytesEqual_eq, encode_inj_iff]
  constructor
  · rintro ⟨hj, m, hm, rfl, rfl⟩
    exact ⟨hj, hm⟩
  · rintro ⟨hj, hm⟩
    exact ⟨hj, _, hm, rfl, rfl⟩

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig]
  [StandardConfig f] in
theorem Node.mem_recvLock {s : Node} {i : RbcId} {p : ByteString} {e : ℕ × ConsensusVal}
    (h : e ∈ (s.recvLock i p).fast.locks) :
    e ∈ s.fast.locks ∨ (i = rbc2Id e.1 0 ∧ ConsensusValSerial.decode p = some e.2) := by
  unfold Node.recvLock at h
  split_ifs at h with hi
  · split at h
    · next v hv =>
      rcases List.mem_cons.1 h with rfl | h
      · rw [bytesEqual_eq, decide_eq_true_eq] at hi
        exact .inr ⟨Prod.ext rfl hi, hv⟩
      · exact .inl h
    · exact .inl h
  · exact .inl h

omit [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] [StandardConfig f] in
theorem Node.handleMsg_locks (msg : Message) (s : Node) :
    (s.handleMsg msg).fast.locks = s.fast.locks := by
  unfold Node.handleMsg
  split
  · rfl
  · simp only [Fast.recv]
    all_goals (try split)
    all_goals (try split)
    all_goals (try split)
    all_goals (try unfold Fast.recvInput)
    all_goals (try unfold Fast.recvVote)
    all_goals (try split_ifs)
    all_goals rfl

omit [ConsensusNodeAssump] [AsksConfig] [TroConfig] [StandardConfig f] in
theorem Node.fastSend_locks (nid : ℕ) (s : Node) :
    (s.fastSend nid).1.fast.locks = s.fast.locks := by
  have h1 : ∀ (votes : List ConsensusVal) (F : Fast), (F.sendSupport nid votes).1.locks = F.locks := by
    intro votes F
    unfold Fast.sendSupport
    dsimp only
    split_ifs <;> rfl
  have h2 : ∀ (votes : List ConsensusVal) (b : Bool) (F : Fast),
      (F.castVote nid votes b).1.locks = F.locks := by
    intro votes b F
    unfold Fast.castVote
    split
    · rfl
    · dsimp only
      split_ifs <;> rfl
  have h3 : ∀ (o : Option ConsensusVal) (F : Fast), (F.sendInput o).1.locks = F.locks := by
    intro o F
    unfold Fast.sendInput
    split <;> rfl
  have h4 : ∀ (votes : List ConsensusVal) (F : Fast), (F.choose votes).locks = F.locks := by
    intro votes F
    unfold Fast.choose
    split
    · dsimp only
      split_ifs <;> rfl
    · rfl
  have h0 : ∀ (b : Bool) (F : Fast), (F.sendChoice b).1.locks = F.locks := by
    intro b F
    unfold Fast.sendChoice
    split
    · split_ifs <;> rfl
    · rfl
  show (((((s.fast.choose s.validVotes).sendInput s.proposal).1.castVote nid s.validVotes
    _).1.sendSupport nid s.validVotes).1.sendChoice _).1.locks = _
  rw [h0, h1, h2, h3, h4]

/-- How a step changes the locks of a node. -/
theorem step_locks {st st' : (impl f).State} (hstep : (impl f).sem.step st st') (n : ℕ) :
    ((impl f).node st' n).fast.locks = ((impl f).node st n).fast.locks ∨
      ∃ i p, st.1.2.valueOf i = some p ∧
        (impl f).node st' n = ((impl f).node st n).recvLock i p := by
  cases step_cases hstep with
  | stutter hn | rbcActivate _ _ hn | rbcBroadcast _ _ hn | rbcByz _ _ _ hn
  | troActivate _ _ hn | troVote _ _ hn | troPropose _ _ hn | troAdversary _ hn =>
    rw [hn]
    exact .inl rfl
  | @act m _ _ _ _ _ _ hn hn' _ _ _ hms =>
    by_cases e : n = m
    · subst e
      rcases hms with ⟨-, hF⟩ | ⟨msg, -, h⟩ | ⟨-, i, p, hv, h⟩
      · refine .inl ?_
        rw [hn, hF]
        exact Node.fastSend_locks _ _
      · refine .inl ?_
        rw [h]
        exact Node.handleMsg_locks _ _
      · exact .inr ⟨i, p, hv, h⟩
    · rw [hn' _ e]
      exact .inl rfl
  | @addValidVote m _ _ _ hn hn' _ _ | @propose m _ _ _ hn hn' _ _ | @decide m _ _ hn hn' _ _
  | @«return» m _ _ _ _ hn hn' _ _ | @rbcDeliver m _ _ _ _ _ _ hn hn' _ _
  | @troDeliver m _ _ _ _ _ _ _ _ _ hn hn' _ _ =>
    refine .inl ?_
    by_cases e : n = m
    · subst e
      rw [hn]
      first
      | rfl
      | (split_ifs <;> rfl)
      | (obtain ⟨ds, e'⟩ := Node.decideAll_eq ((impl f).node st n)
         rw [e'])
      | (unfold Node.recvRbcOutput; split <;> (try split_ifs) <;> rfl)
    · rw [hn' _ e]

/-- A lock `(j, v)` of a node: the value of the round-`0` RBC2 instance of `j` is `v`. -/
theorem das_locks_correct {st : (impl f).State} (hval : (impl f).sem.ValidState st) (n j : ℕ)
    (v : ConsensusVal) (h : (j, v) ∈ ((impl f).node st n).fast.locks) :
    rbcValue st.1.2 (rbc2Id j 0) = some v := by
  induction hval with
  | init => simp [node_init, Node.init] at h
  | @step s0 s1 hv hstep ih =>
    rcases step_locks hstep n with e | ⟨i, p, hip, e⟩
    · rw [e] at h
      exact step_rbcValue hstep (ih h)
    · rw [e] at h
      rcases Node.mem_recvLock h with h | ⟨rfl, hp⟩
      · exact step_rbcValue hstep (ih h)
      · exact step_rbcValue hstep (by simp [rbcValue, hip, hp])

/-- Locks are kept. -/
theorem das_lockReady_mono {st st' : (impl f).State} (hreach : (impl f).sem.Reachable st st')
    {n : ℕ} {v : ConsensusVal} (h : ((impl f).node st n).LockReady v) :
    ((impl f).node st' n).LockReady v := by
  induction hreach with
  | refl => exact h
  | @tail s1 s2 _ hstep ih =>
    obtain ⟨q, hq, hsub⟩ := ih
    refine ⟨q, hq, fun j hj => ?_⟩
    obtain ⟨hjp, hjl⟩ := Node.mem_lockSenders.1 (hsub hj)
    refine Node.mem_lockSenders.2 ⟨hjp, ?_⟩
    rcases step_locks hstep n with e | ⟨i, p, -, e⟩
    · rw [e]
      exact hjl
    · rw [e]
      unfold Node.recvLock
      split_ifs
      · split
        · exact List.mem_cons_of_mem _ hjl
        · exact hjl
      · exact hjl

variable [ConsensusAssump]

/-- If a node holds a lock quorum for `v`, round `0` is undecided, committed to `v` or maybe
committed to `v` at every node (as `das_honest_rbc2_equal_commit_decision`). -/
theorem das_lockReady_decision {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {n : ℕ} {v : ConsensusVal} (h : ((impl f).node st n).LockReady v) (nid : ℕ) :
    ((impl f).node st nid).decision 0 = .undecided ∨
      ((impl f).node st nid).decision 0 = .committed v ∨
      ((impl f).node st nid).decision 0 = .maybeCommitted v := by
  have hagree : ∀ x y, x ∈ ((impl f).node st n).lockSenders v →
      ((impl f).node st nid).rbc2Outputs.lookup (0, x) = some y → y = v := fun x y hx hy => by
    have h1 := das_node_rbc2_outputs_correct hval 0 nid x y hy
    rw [das_locks_correct hval n x v (Node.mem_lockSenders.1 hx).2] at h1
    exact (Option.some.inj h1).symm
  rcases hd : ((impl f).node st nid).decision 0 with _ | _ | w | w
  · exact .inl rfl
  · exfalso
    obtain ⟨x, hx1, hx2⟩ := quorum_weak_quorum_overlap h
      ((das_uncommitted_prop hval 0 nid hd).2 v)
    simp only [List.mem_filter, decide_eq_true_eq] at hx2
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hx2.2.1
    rw [hy, hagree x y hx1 hy] at hx2
    exact hx2.2.2 rfl
  · obtain ⟨x, hx1, hx2⟩ := quorum_weak_quorum_overlap h
      (das_maybecommit_weak_quorum' hval 0 nid w hd)
    simp only [List.mem_filter, decide_eq_true_eq] at hx2
    rw [hagree x w hx1 hx2.2]
    exact .inr (.inr rfl)
  · have hc := das_committed_prop hval 0 nid w hd
    rw [Node.commitPre_iff] at hc
    obtain ⟨x, hx1, hx2, -⟩ := quorum_overlap_exists_honest h hc
    simp only [List.mem_filter, decide_eq_true_eq] at hx2
    rw [hagree x w hx1 hx2.2]
    exact .inr (.inl rfl)

/-- A lock quorum agrees with every commit. -/
theorem das_lock_safety {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {n r nid : ℕ} {v v' : ConsensusVal} (h : ((impl f).node st n).LockReady v)
    (hc : ((impl f).node st nid).decision r = .committed v') : v = v' := by
  have := das_honest_commit_decision_chain hval 0 v (das_lockReady_decision hval h) r
    (Nat.zero_le r) nid
  rw [hc] at this
  rcases this with h | h | h <;> cases h
  rfl

/-- If all participants voted for `v`, the round-`0` RBC2 value of an honest participant is `v`
(as in `das_unanimous_decision`). -/
theorem das_unanimous_rbc2 {st : (impl f).State} (hval : (impl f).sem.ValidState st) {m : ℕ}
    {v : ConsensusVal} (h : ((impl f).node st m).fast.unanimous = some v) {n : ℕ}
    (hn : n ∈ participants) (hh : nodeAssump n = .honest) {w : ConsensusVal}
    (hx : rbcValue st.1.2 (rbc2Id n 0) = some w) : w = v := by
  have hvote : ∀ n ∈ participants, nodeAssump n = .honest →
      ((impl f).node st n).fast.vote = some (some v) := fun n hn hh =>
    (das_fastInv hval).voteRecv m _ (Fast.unanimous_spec h n hn) ((node_is_byz_false n).2 hh)
  rcases das_rbc2_vote hval n w v hh hx (hvote n hn hh) with rfl | ha
  · rfl
  · exfalso
    obtain ⟨j, hj, hjh⟩ := weak_quorum_exists_honest ha
    obtain ⟨hjp, o, ho, hne⟩ := Fast.mem_voters.1 hj
    have h1 := (das_fastInv hval).voteRecv n _ ho ((node_is_byz_false j).2 hjh)
    rw [hvote j hjp hjh] at h1
    have h2 : o = some v := (Option.some.inj h1).symm
    rw [h2, isVoteFor_iff.2 rfl] at hne
    cases hne

/-- A lock quorum agrees with a value voted for by all participants. -/
theorem das_lock_unanimous {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {n n' : ℕ} {v v' : ConsensusVal} (h : ((impl f).node st n).LockReady v)
    (h' : ((impl f).node st n').fast.unanimous = some v') : v = v' := by
  obtain ⟨j, hj, hjh⟩ := quorum_exists_honest h
  obtain ⟨hjp, hjl⟩ := Node.mem_lockSenders.1 hj
  exact das_unanimous_rbc2 hval h' hjp hjh (das_locks_correct hval n j v hjl)

/-- A lock quorum agrees with a value chosen by all participants. -/
theorem das_lock_ready {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {n n' : ℕ} {v v' : ConsensusVal} (h : ((impl f).node st n).LockReady v)
    (h' : ((impl f).node st n').fast.Ready v') : v = v' := by
  obtain ⟨j, hj, hjh⟩ := quorum_exists_honest h
  obtain ⟨hjp, hjl⟩ := Node.mem_lockSenders.1 hj
  exact ((das_choiceInv hval).recv n' (j, v') (h' j hjp) ((node_is_byz_false j).2 hjh)).2 v
    (das_locks_correct hval n j v hjl)

/-- Two lock quorums agree. -/
theorem das_lock_lock {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {n n' : ℕ} {v v' : ConsensusVal} (h : ((impl f).node st n).LockReady v)
    (h' : ((impl f).node st n').LockReady v') : v = v' := by
  obtain ⟨j, hj, hj', -⟩ := quorum_overlap_exists_honest h h'
  have h1 := das_locks_correct hval n j v (Node.mem_lockSenders.1 hj).2
  rw [das_locks_correct hval n' j v' (Node.mem_lockSenders.1 hj').2] at h1
  exact (Option.some.inj h1).symm

end Lock

end Das
