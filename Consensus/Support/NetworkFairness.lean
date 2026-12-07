import Consensus.Requirements.Fairness
import Consensus.Support.MVA

open Byzantine

/-! ### Sending -/

namespace MvaImpl

variable [ConsensusInputConfig] [ConsensusParticipant] [ConsensusParticipantIsByz] [AsksConfig]
variable (I : MvaImpl)

/-- A step either keeps the send count of node `n`, or is a send by `n`. -/
theorem sendCountOf_step {st st' : I.State} (h : I.sem.step st st') (n : ℕ) :
    st'.sendCountOf n = st.sendCountOf n ∨
      (st' = I.doSend n st ∧ n ∈ participants ∧ nodeIsByz n = false) := by
  cases h with
  | addValidVote => exact .inl rfl
  | propose => exact .inl rfl
  | «return» => exact .inl rfl
  | ofLocal h he =>
    cases h with
    | @send nid _ h1 h2 =>
      rw [List.mem_singleton.1 he]
      by_cases hn : n = nid
      · subst hn
        exact .inr ⟨rfl, h1, h2⟩
      · left
        simp [doSend, NetState.sendCountOf, Finmap.lookup_insert_of_ne _ hn]
    | localStep =>
      obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
      exact .inl rfl
    | asksAdversary =>
      obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
      exact .inl rfl
    | _ => rw [List.mem_singleton.1 he]; exact .inl rfl

/-- If the send count of node `n` increases, then `n` has sent in between. -/
theorem exists_send_of_sendCountOf_lt {s s' : I.State} (h : I.sem.Reachable s s') {n : ℕ}
    (hlt : s.sendCountOf n < s'.sendCountOf n) :
    ∃ t, I.sem.Reachable s t ∧ n ∈ participants ∧ nodeIsByz n = false ∧
      I.sem.Reachable (I.doSend n t) s' := by
  induction h with
  | refl => exact absurd hlt (lt_irrefl _)
  | @tail mid s' hreach hstep ih =>
    rcases I.sendCountOf_step hstep n with heq | ⟨rfl, h1, h2⟩
    · obtain ⟨t, ht, h1, h2, ht'⟩ := ih (heq ▸ hlt)
      exact ⟨t, ht, h1, h2, ht'.tail hstep⟩
    · exact ⟨mid, hreach, h1, h2, .refl⟩

/-- A step either keeps the local step count of node `n`, or is a local step of `n`. -/
theorem localStepCountOf_step {st st' : I.State} (h : I.sem.step st st') (n : ℕ) :
    st'.localStepCountOf n = st.localStepCountOf n ∨
      ((∃ e ∈ I.localStep n (I.node st n), st' = I.doLocalStep n e.1 st) ∧
        n ∈ participants ∧ nodeIsByz n = false) := by
  cases h with
  | addValidVote => exact .inl rfl
  | propose => exact .inl rfl
  | «return» => exact .inl rfl
  | ofLocal h he =>
    cases h with
    | @localStep nid _ h1 h2 =>
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
      by_cases hn : n = nid
      · subst hn
        exact .inr ⟨⟨e0, he0, rfl⟩, h1, h2⟩
      · left
        simp [doLocalStep, NetState.localStepCountOf, Finmap.lookup_insert_of_ne _ hn]
    | asksAdversary =>
      obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
      exact .inl rfl
    | _ => rw [List.mem_singleton.1 he]; exact .inl rfl

/-- If the local step count of node `n` increases, then `n` has taken a local step in between. -/
theorem exists_localStep_of_localStepCountOf_lt {s s' : I.State} (h : I.sem.Reachable s s')
    {n : ℕ} (hlt : s.localStepCountOf n < s'.localStepCountOf n) :
    ∃ t, ∃ e ∈ I.localStep n (I.node t n), I.sem.Reachable s t ∧ n ∈ participants ∧
      nodeIsByz n = false ∧ I.sem.Reachable (I.doLocalStep n e.1 t) s' := by
  induction h with
  | refl => exact absurd hlt (lt_irrefl _)
  | @tail mid s' hreach hstep ih =>
    rcases I.localStepCountOf_step hstep n with heq | ⟨⟨e, he, rfl⟩, h1, h2⟩
    · obtain ⟨t, e, he, ht, h1, h2, ht'⟩ := ih (heq ▸ hlt)
      exact ⟨t, e, he, ht, h1, h2, ht'.tail hstep⟩
    · exact ⟨mid, e, he, hreach, h1, h2, .refl⟩

/-- Delivered messages stay delivered. -/
theorem delivered_step {st st' : I.State} (h : I.sem.step st st') :
    st.delivered ⊆ st'.delivered := by
  cases h with
  | addValidVote => exact List.Subset.refl _
  | propose => exact List.Subset.refl _
  | «return» => exact List.Subset.refl _
  | ofLocal h he =>
    cases h with
    | deliver =>
      rw [List.mem_singleton.1 he]
      exact List.subset_cons_self _ _
    | localStep =>
      obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
      exact List.Subset.refl _
    | asksAdversary =>
      obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
      exact List.Subset.refl _
    | _ => rw [List.mem_singleton.1 he]; exact List.Subset.refl _

theorem delivered_reach {st st' : I.State} (h : I.sem.Reachable st st') :
    st.delivered ⊆ st'.delivered := by
  induction h with
  | refl => exact List.Subset.refl _
  | tail _ hstep ih => exact List.Subset.trans ih (I.delivered_step hstep)

/-- A step either keeps the secret sharing activation count of node `n`, or is a secret sharing
activation call of `n`. -/
theorem asksActivateCountOf_step {st st' : I.State} (h : I.sem.step st st') (n : ℕ) :
    st'.asksActivateCountOf n = st.asksActivateCountOf n ∨
      (st' = I.doAsksActivate n st ∧ n ∈ participants ∧ nodeIsByz n = false) := by
  cases h with
  | addValidVote => exact .inl rfl
  | propose => exact .inl rfl
  | «return» => exact .inl rfl
  | ofLocal h he =>
    cases h with
    | @asksActivate nid _ h1 h2 =>
      rw [List.mem_singleton.1 he]
      by_cases hn : n = nid
      · subst hn
        exact .inr ⟨rfl, h1, h2⟩
      · left
        simp [doAsksActivate, doCall, setNode, NetState.asksActivateCountOf,
            Finmap.lookup_insert_of_ne _ hn]
    | localStep =>
      obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
      exact .inl rfl
    | asksAdversary =>
      obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
      exact .inl rfl
    | _ => rw [List.mem_singleton.1 he]; exact .inl rfl

/-- If the secret sharing activation count of node `n` increases, then `n` has made such a call in
between. -/
theorem exists_asksActivate_of_lt {s s' : I.State} (h : I.sem.Reachable s s') {n : ℕ}
    (hlt : s.asksActivateCountOf n < s'.asksActivateCountOf n) :
    ∃ t, I.sem.Reachable s t ∧ n ∈ participants ∧ nodeIsByz n = false ∧
      I.sem.Reachable (I.doAsksActivate n t) s' := by
  induction h with
  | refl => exact absurd hlt (lt_irrefl _)
  | @tail mid s' hreach hstep ih =>
    rcases I.asksActivateCountOf_step hstep n with heq | ⟨rfl, h1, h2⟩
    · obtain ⟨t, ht, h1, h2, ht'⟩ := ih (heq ▸ hlt)
      exact ⟨t, ht, h1, h2, ht'.tail hstep⟩
    · exact ⟨mid, hreach, h1, h2, .refl⟩

/-- A step either keeps the secret sharing deal count of node `n`, or is a secret sharing deal
call of `n`. -/
theorem asksDealCountOf_step {st st' : I.State} (h : I.sem.step st st') (n : ℕ) :
    st'.asksDealCountOf n = st.asksDealCountOf n ∨
      (st' = I.doAsksDeal n st ∧ n ∈ participants ∧ nodeIsByz n = false) := by
  cases h with
  | addValidVote => exact .inl rfl
  | propose => exact .inl rfl
  | «return» => exact .inl rfl
  | ofLocal h he =>
    cases h with
    | @asksDeal nid _ h1 h2 =>
      rw [List.mem_singleton.1 he]
      by_cases hn : n = nid
      · subst hn
        exact .inr ⟨rfl, h1, h2⟩
      · left
        simp [doAsksDeal, doCall, setNode, NetState.asksDealCountOf, Finmap.lookup_insert_of_ne _
            hn]
    | localStep =>
      obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
      exact .inl rfl
    | asksAdversary =>
      obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
      exact .inl rfl
    | _ => rw [List.mem_singleton.1 he]; exact .inl rfl

/-- If the secret sharing deal count of node `n` increases, then `n` has made such a call in
between. -/
theorem exists_asksDeal_of_lt {s s' : I.State} (h : I.sem.Reachable s s') {n : ℕ}
    (hlt : s.asksDealCountOf n < s'.asksDealCountOf n) :
    ∃ t, I.sem.Reachable s t ∧ n ∈ participants ∧ nodeIsByz n = false ∧
      I.sem.Reachable (I.doAsksDeal n t) s' := by
  induction h with
  | refl => exact absurd hlt (lt_irrefl _)
  | @tail mid s' hreach hstep ih =>
    rcases I.asksDealCountOf_step hstep n with heq | ⟨rfl, h1, h2⟩
    · obtain ⟨t, ht, h1, h2, ht'⟩ := ih (heq ▸ hlt)
      exact ⟨t, ht, h1, h2, ht'.tail hstep⟩
    · exact ⟨mid, hreach, h1, h2, .refl⟩

/-- A step either keeps the reconstruction count of node `n`, or is a reconstruction call of `n`. -/
theorem asksReconstructCountOf_step {st st' : I.State} (h : I.sem.step st st') (n : ℕ) :
    st'.asksReconstructCountOf n = st.asksReconstructCountOf n ∨
      (st' = I.doAsksReconstruct n st ∧ n ∈ participants ∧ nodeIsByz n = false) := by
  cases h with
  | addValidVote => exact .inl rfl
  | propose => exact .inl rfl
  | «return» => exact .inl rfl
  | ofLocal h he =>
    cases h with
    | @asksReconstruct nid _ h1 h2 =>
      rw [List.mem_singleton.1 he]
      by_cases hn : n = nid
      · subst hn
        exact .inr ⟨rfl, h1, h2⟩
      · left
        simp [doAsksReconstruct, doCall, setNode, NetState.asksReconstructCountOf,
            Finmap.lookup_insert_of_ne _ hn]
    | localStep =>
      obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
      exact .inl rfl
    | asksAdversary =>
      obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
      exact .inl rfl
    | _ => rw [List.mem_singleton.1 he]; exact .inl rfl

/-- If the reconstruction count of node `n` increases, then `n` has made such a call in between. -/
theorem exists_asksReconstruct_of_lt {s s' : I.State} (h : I.sem.Reachable s s') {n : ℕ}
    (hlt : s.asksReconstructCountOf n < s'.asksReconstructCountOf n) :
    ∃ t, I.sem.Reachable s t ∧ n ∈ participants ∧ nodeIsByz n = false ∧
      I.sem.Reachable (I.doAsksReconstruct n t) s' := by
  induction h with
  | refl => exact absurd hlt (lt_irrefl _)
  | @tail mid s' hreach hstep ih =>
    rcases I.asksReconstructCountOf_step hstep n with heq | ⟨rfl, h1, h2⟩
    · obtain ⟨t, ht, h1, h2, ht'⟩ := ih (heq ▸ hlt)
      exact ⟨t, ht, h1, h2, ht'.tail hstep⟩
    · exact ⟨mid, hreach, h1, h2, .refl⟩

/-- A step either keeps the hash evaluation count of node `n`, or is a hash evaluation call of
`n`. -/
theorem asksCallEvalCountOf_step {st st' : I.State} (h : I.sem.step st st') (n : ℕ) :
    st'.asksCallEvalCountOf n = st.asksCallEvalCountOf n ∨
      (st' = I.doAsksCallEval n st ∧ n ∈ participants ∧ nodeIsByz n = false) := by
  cases h with
  | addValidVote => exact .inl rfl
  | propose => exact .inl rfl
  | «return» => exact .inl rfl
  | ofLocal h he =>
    cases h with
    | @asksCallEval nid _ h1 h2 =>
      rw [List.mem_singleton.1 he]
      by_cases hn : n = nid
      · subst hn
        exact .inr ⟨rfl, h1, h2⟩
      · left
        simp [doAsksCallEval, doCall, setNode, NetState.asksCallEvalCountOf,
            Finmap.lookup_insert_of_ne _ hn]
    | localStep =>
      obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
      exact .inl rfl
    | asksAdversary =>
      obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
      exact .inl rfl
    | _ => rw [List.mem_singleton.1 he]; exact .inl rfl

/-- If the hash evaluation count of node `n` increases, then `n` has made such a call in between. -/
theorem exists_asksCallEval_of_lt {s s' : I.State} (h : I.sem.Reachable s s') {n : ℕ}
    (hlt : s.asksCallEvalCountOf n < s'.asksCallEvalCountOf n) :
    ∃ t, I.sem.Reachable s t ∧ n ∈ participants ∧ nodeIsByz n = false ∧
      I.sem.Reachable (I.doAsksCallEval n t) s' := by
  induction h with
  | refl => exact absurd hlt (lt_irrefl _)
  | @tail mid s' hreach hstep ih =>
    rcases I.asksCallEvalCountOf_step hstep n with heq | ⟨rfl, h1, h2⟩
    · obtain ⟨t, ht, h1, h2, ht'⟩ := ih (heq ▸ hlt)
      exact ⟨t, ht, h1, h2, ht'.tail hstep⟩
    · exact ⟨mid, hreach, h1, h2, .refl⟩

/-- A step either keeps the return poll count of node `n`, or is a return or a poll of `n`. -/
theorem tryReturnCountOf_step {st st' : I.State} (h : I.sem.step st st') (n : ℕ) :
    st'.tryReturnCountOf n = st.tryReturnCountOf n ∨
      ((∃ v, I.tryReturn n (I.node st n) = some v) ∧ st' = I.doReturn n st) ∨
      (I.tryReturn n (I.node st n) = none ∧ st' = I.doPollReturn n st) := by
  cases h with
  | addValidVote => exact .inl rfl
  | propose => exact .inl rfl
  | @«return» nid v _ h1 h2 h3 =>
    by_cases hn : n = nid
    · subst hn
      exact .inr (.inl ⟨⟨v, h3⟩, rfl⟩)
    · left
      simp [doReturn, NetState.tryReturnCountOf, Finmap.lookup_insert_of_ne _ hn]
  | ofLocal h he =>
    cases h with
    | @pollReturn nid _ h1 h2 h3 =>
      rw [List.mem_singleton.1 he]
      by_cases hn : n = nid
      · subst hn
        exact .inr (.inr ⟨h3, rfl⟩)
      · left
        simp [doPollReturn, NetState.tryReturnCountOf, Finmap.lookup_insert_of_ne _ hn]
    | localStep =>
      obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
      exact .inl rfl
    | asksAdversary =>
      obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
      exact .inl rfl
    | _ => rw [List.mem_singleton.1 he]; exact .inl rfl

/-- If the return poll count of node `n` increases, then `n` has returned or has been polled
without being ready in between. -/
theorem exists_return_of_lt {s s' : I.State} (h : I.sem.Reachable s s') {n : ℕ}
    (hlt : s.tryReturnCountOf n < s'.tryReturnCountOf n) :
    ∃ t, I.sem.Reachable s t ∧
      (((∃ v, I.tryReturn n (I.node t n) = some v) ∧ I.sem.Reachable (I.doReturn n t) s') ∨
        (I.tryReturn n (I.node t n) = none ∧ I.sem.Reachable (I.doPollReturn n t) s')) := by
  induction h with
  | refl => exact absurd hlt (lt_irrefl _)
  | @tail mid s' hreach hstep ih =>
    rcases I.tryReturnCountOf_step hstep n with heq | ⟨hv, rfl⟩ | ⟨hv, rfl⟩
    · obtain ⟨t, ht, h'⟩ := ih (heq ▸ hlt)
      refine ⟨t, ht, ?_⟩
      rcases h' with ⟨a, b⟩ | ⟨a, b⟩
      · exact .inl ⟨a, b.tail hstep⟩
      · exact .inr ⟨a, b.tail hstep⟩
    · exact ⟨mid, hreach, .inl ⟨hv, .refl⟩⟩
    · exact ⟨mid, hreach, .inr ⟨hv, .refl⟩⟩

end MvaImpl

/-! ### Rounds -/

section Rounds

open Semantics

variable [ConsensusInputConfig] [ConsensusParticipant] [ConsensusNodeAssump] [AsksConfig]
  {I : MvaImpl} {m : ℕ → List (Dist I.State)} {bigStep smallStep : ℕ}

/-- Within `smallStep`, each honest node sends. -/
theorem eventually_send (hfair : FairNetworkTrace I m bigStep smallStep) :
    BoundedEventual m (fun s s' => ∀ n, n ∈ participants → nodeIsByz n = false →
      ∃ t, I.sem.Reachable s t ∧ I.sem.Reachable (I.doSend n t) s') smallStep := by
  refine bounded_eventual_imp hfair.sgt ?_
    ((bounded_eventual_forall_with_cond
      (A := fun n (s s' : I.State) => s.sendCountOf n < s'.sendCountOf n)
      (F := fun n => n ∈ participants ∧ nodeIsByz n = false)).1
      fun n hn => hfair.progress .send n hn.1 hn.2)
  intro s s' _ hr h n hn1 hn2
  obtain ⟨t, ht, -, -, ht'⟩ := I.exists_send_of_sendCountOf_lt hr (h n ⟨hn1, hn2⟩)
  exact ⟨t, ht, ht'⟩

/-- Within `smallStep`, each honest node takes a local step. -/
theorem eventually_localStep (hfair : FairNetworkTrace I m bigStep smallStep) :
    BoundedEventual m (fun s s' => ∀ n, n ∈ participants → nodeIsByz n = false →
      ∃ t, ∃ e ∈ I.localStep n (I.node t n), I.sem.Reachable s t ∧
        I.sem.Reachable (I.doLocalStep n e.1 t) s') smallStep := by
  refine bounded_eventual_imp hfair.sgt ?_
    ((bounded_eventual_forall_with_cond
      (A := fun n (s s' : I.State) => s.localStepCountOf n < s'.localStepCountOf n)
      (F := fun n => n ∈ participants ∧ nodeIsByz n = false)).1
      fun n hn => hfair.progress .localStep n hn.1 hn.2)
  intro s s' _ hr h n hn1 hn2
  obtain ⟨t, e, he, ht, -, -, ht'⟩ := I.exists_localStep_of_localStepCountOf_lt hr (h n ⟨hn1, hn2⟩)
  exact ⟨t, e, he, ht, ht'⟩

/-- Within `bigStep + smallStep`, each honest node sends after the messages sent by honest nodes at
the start have been delivered to it. -/
theorem round_send (hfair : FairNetworkTrace I m bigStep smallStep) :
    BoundedEventual m (fun s s'' => ∀ n, n ∈ participants → nodeIsByz n = false →
      ∃ t, I.sem.Reachable s t ∧ I.sem.Reachable (I.doSend n t) s'' ∧
        ∀ msg ∈ s.sent, msg.1 ∈ participants → nodeIsByz msg.1 = false →
          (n, msg) ∈ t.delivered) (bigStep + smallStep) := by
  refine bounded_eventual_bounded_eventual hfair.sgt ?_ hfair.delivery (eventually_send hfair)
  intro s s' s'' _ hr1 _ hdel hsend n hn1 hn2
  obtain ⟨t, ht, ht'⟩ := hsend n hn1 hn2
  exact ⟨t, hr1.trans ht, ht', fun msg hmsg h1 h2 =>
    I.delivered_reach ht (hdel msg hmsg h1 h2 n hn1 hn2)⟩

/-- Within `bigStep + smallStep`, each honest node takes a local step after the messages sent by
honest nodes at the start have been delivered to it. -/
theorem round_localStep (hfair : FairNetworkTrace I m bigStep smallStep) :
    BoundedEventual m (fun s s'' => ∀ n, n ∈ participants → nodeIsByz n = false →
      ∃ t, ∃ e ∈ I.localStep n (I.node t n), I.sem.Reachable s t ∧
        I.sem.Reachable (I.doLocalStep n e.1 t) s'' ∧
        ∀ msg ∈ s.sent, msg.1 ∈ participants → nodeIsByz msg.1 = false →
          (n, msg) ∈ t.delivered) (bigStep + smallStep) := by
  refine bounded_eventual_bounded_eventual hfair.sgt ?_ hfair.delivery
    (eventually_localStep hfair)
  intro s s' s'' _ hr1 _ hdel hloc n hn1 hn2
  obtain ⟨t, e, he, ht, ht'⟩ := hloc n hn1 hn2
  exact ⟨t, e, he, hr1.trans ht, ht', fun msg hmsg h1 h2 =>
    I.delivered_reach ht (hdel msg hmsg h1 h2 n hn1 hn2)⟩

/-- Within `smallStep`, each honest node makes a secret sharing activation call. -/
theorem eventually_asksActivate (hfair : FairNetworkTrace I m bigStep smallStep) :
    BoundedEventual m (fun s s' => ∀ n, n ∈ participants → nodeIsByz n = false →
      ∃ t, I.sem.Reachable s t ∧ I.sem.Reachable (I.doAsksActivate n t) s') smallStep := by
  refine bounded_eventual_imp hfair.sgt ?_
    ((bounded_eventual_forall_with_cond
      (A := fun n (s s' : I.State) => s.asksActivateCountOf n < s'.asksActivateCountOf n)
      (F := fun n => n ∈ participants ∧ nodeIsByz n = false)).1
      fun n hn => hfair.progress .asksActivate n hn.1 hn.2)
  intro s s' _ hr h n hn1 hn2
  obtain ⟨t, ht, -, -, ht'⟩ := I.exists_asksActivate_of_lt hr (h n ⟨hn1, hn2⟩)
  exact ⟨t, ht, ht'⟩

/-- Within `smallStep`, each honest node makes a secret sharing deal call. -/
theorem eventually_asksDeal (hfair : FairNetworkTrace I m bigStep smallStep) :
    BoundedEventual m (fun s s' => ∀ n, n ∈ participants → nodeIsByz n = false →
      ∃ t, I.sem.Reachable s t ∧ I.sem.Reachable (I.doAsksDeal n t) s') smallStep := by
  refine bounded_eventual_imp hfair.sgt ?_
    ((bounded_eventual_forall_with_cond
      (A := fun n (s s' : I.State) => s.asksDealCountOf n < s'.asksDealCountOf n)
      (F := fun n => n ∈ participants ∧ nodeIsByz n = false)).1
      fun n hn => hfair.progress .asksDeal n hn.1 hn.2)
  intro s s' _ hr h n hn1 hn2
  obtain ⟨t, ht, -, -, ht'⟩ := I.exists_asksDeal_of_lt hr (h n ⟨hn1, hn2⟩)
  exact ⟨t, ht, ht'⟩

/-- Within `smallStep`, each honest node makes a reconstruction call. -/
theorem eventually_asksReconstruct (hfair : FairNetworkTrace I m bigStep smallStep) :
    BoundedEventual m (fun s s' => ∀ n, n ∈ participants → nodeIsByz n = false →
      ∃ t, I.sem.Reachable s t ∧ I.sem.Reachable (I.doAsksReconstruct n t) s') smallStep := by
  refine bounded_eventual_imp hfair.sgt ?_
    ((bounded_eventual_forall_with_cond
      (A := fun n (s s' : I.State) => s.asksReconstructCountOf n < s'.asksReconstructCountOf n)
      (F := fun n => n ∈ participants ∧ nodeIsByz n = false)).1
      fun n hn => hfair.progress .asksReconstruct n hn.1 hn.2)
  intro s s' _ hr h n hn1 hn2
  obtain ⟨t, ht, -, -, ht'⟩ := I.exists_asksReconstruct_of_lt hr (h n ⟨hn1, hn2⟩)
  exact ⟨t, ht, ht'⟩

/-- Within `smallStep`, each honest node makes a hash evaluation call. -/
theorem eventually_asksCallEval (hfair : FairNetworkTrace I m bigStep smallStep) :
    BoundedEventual m (fun s s' => ∀ n, n ∈ participants → nodeIsByz n = false →
      ∃ t, I.sem.Reachable s t ∧ I.sem.Reachable (I.doAsksCallEval n t) s') smallStep := by
  refine bounded_eventual_imp hfair.sgt ?_
    ((bounded_eventual_forall_with_cond
      (A := fun n (s s' : I.State) => s.asksCallEvalCountOf n < s'.asksCallEvalCountOf n)
      (F := fun n => n ∈ participants ∧ nodeIsByz n = false)).1
      fun n hn => hfair.progress .asksCallEval n hn.1 hn.2)
  intro s s' _ hr h n hn1 hn2
  obtain ⟨t, ht, -, -, ht'⟩ := I.exists_asksCallEval_of_lt hr (h n ⟨hn1, hn2⟩)
  exact ⟨t, ht, ht'⟩

/-- Within `smallStep`, each honest node is polled for returning. -/
theorem eventually_return (hfair : FairNetworkTrace I m bigStep smallStep) :
    BoundedEventual m (fun s s' => ∀ n, n ∈ participants → nodeIsByz n = false →
      ∃ t, I.sem.Reachable s t ∧
        (((∃ v, I.tryReturn n (I.node t n) = some v) ∧ I.sem.Reachable (I.doReturn n t) s') ∨
          (I.tryReturn n (I.node t n) = none ∧ I.sem.Reachable (I.doPollReturn n t) s')))
      smallStep := by
  refine bounded_eventual_imp hfair.sgt ?_
    ((bounded_eventual_forall_with_cond
      (A := fun n (s s' : I.State) => s.tryReturnCountOf n < s'.tryReturnCountOf n)
      (F := fun n => n ∈ participants ∧ nodeIsByz n = false)).1
      fun n hn => hfair.progress .tryReturn n hn.1 hn.2)
  intro s s' _ hr h n hn1 hn2
  exact I.exists_return_of_lt hr (h n ⟨hn1, hn2⟩)

end Rounds
