import Consensus.Support.NetworkFairness

/-!
# Existence of fair network traces

The liveness theorems assume a fair network trace (`FairNetworkTrace`). This file shows that the
assumption is consistent: for every implementation `I` and all positive constants `bigStep` and
`smallStep`, there is a fair network trace of `I` (`MvaImpl.exists_fairNetworkTrace`). This does not
show that the assumption is realistic, only that it is not contradictory.

The trace is built from a scheduler that, in every time step, applies one round (`MvaImpl.round`):
1. every honest node takes a local step, sends, calls the secret sharing and hash functionalities,
   and is polled for returning;
2. every message sent so far is delivered to every honest node;
3. every deal is delivered to every honest node that has activated it;
4. every pending hash evaluation of a secret requested by an honest node is revealed (if allowed and
   not yet fixed) and delivered;
5. every pending evaluation of the hash function requested by an honest node is fixed (unless the
   functionality is stuck) and delivered. The byzantine nodes never evaluate the hash function
   (`CrhInv`), within the bound of `crhByzBound`.
Every operation is guarded by its precondition, so it is always a valid step of the probabilistic
semantics. The value of a revealed hash is sampled by the functionality, so the round branches.
-/

open Byzantine Semantics

set_option linter.unusedSectionVars false

noncomputable section

namespace FairTrace

/-! ### Sequencing probabilistic operations -/

section Seq

variable {S : Type*}

/-- Run `f` on every outcome of `d`. -/
def dbind (d : Dist S) (f : S → Dist S) : Dist S :=
  d.flatMap fun e => (f e.1).map fun x => (x.1, x.2 * e.2)

/-- Run the operations `ops` in sequence. -/
def dseq : List (S → Dist S) → S → Dist S
  | [], s => [(s, 1)]
  | op :: ops, s => dbind (op s) (dseq ops)

/-- The states of a distribution. -/
abbrev supp (d : Dist S) : List S := d.map Prod.fst

theorem mem_supp_dbind {d : Dist S} {f : S → Dist S} {x : S} :
    x ∈ supp (dbind d f) ↔ ∃ y ∈ supp d, x ∈ supp (f y) := by
  simp only [supp, dbind, List.mem_map, List.mem_flatMap]
  constructor
  · rintro ⟨_, ⟨e, he, w, hw, rfl⟩, rfl⟩
    exact ⟨e.1, ⟨e, he, rfl⟩, w, hw, rfl⟩
  · rintro ⟨_, ⟨e, he, rfl⟩, w, hw, rfl⟩
    exact ⟨_, ⟨e, he, w, hw, rfl⟩, rfl⟩

@[simp] theorem supp_dseq_nil (s : S) : supp (dseq [] s) = [s] := rfl

theorem mem_supp_dseq_cons {op : S → Dist S} {ops : List (S → Dist S)} {s x : S} :
    x ∈ supp (dseq (op :: ops) s) ↔ ∃ y ∈ supp (op s), x ∈ supp (dseq ops y) :=
  mem_supp_dbind

/-- An outcome of a sequence of operations passes through every operation of the sequence. -/
theorem mem_supp_dseq_append {l1 l2 : List (S → Dist S)} {s x : S}
    (hx : x ∈ supp (dseq (l1 ++ l2) s)) : ∃ y ∈ supp (dseq l1 s), x ∈ supp (dseq l2 y) := by
  induction l1 generalizing s with
  | nil => exact ⟨s, List.mem_singleton_self s, hx⟩
  | cons op l1 ih =>
    obtain ⟨y, hy, hx⟩ := mem_supp_dseq_cons.1 hx
    obtain ⟨z, hz, hx⟩ := ih hx
    exact ⟨z, mem_supp_dseq_cons.2 ⟨y, hy, hz⟩, hx⟩

theorem mem_supp_dseq_split {l1 l2 : List (S → Dist S)} {op : S → Dist S} {s x : S}
    (hx : x ∈ supp (dseq (l1 ++ op :: l2) s)) :
    ∃ u ∈ supp (dseq l1 s), ∃ w ∈ supp (op u), x ∈ supp (dseq l2 w) := by
  obtain ⟨u, hu, hx⟩ := mem_supp_dseq_append hx
  obtain ⟨w, hw, hx⟩ := mem_supp_dseq_cons.1 hx
  exact ⟨u, hu, w, hw, hx⟩

/-- A predicate preserved by every operation is preserved by their sequence. -/
theorem dseq_preserves (Q : S → Prop) :
    ∀ (ops : List (S → Dist S)), (∀ op ∈ ops, ∀ s, Q s → ∀ x ∈ supp (op s), Q x) →
      ∀ s, Q s → ∀ x ∈ supp (dseq ops s), Q x
  | [], _, s, hs, x, hx => by
    rw [supp_dseq_nil] at hx
    rw [List.mem_singleton.1 hx]
    exact hs
  | op :: ops, h, s, hs, x, hx => by
    obtain ⟨y, hy, hx⟩ := mem_supp_dseq_cons.1 hx
    exact dseq_preserves Q ops (fun o ho => h o (List.mem_cons_of_mem _ ho)) y
      (h op List.mem_cons_self s hs y hy) x hx

variable {sem : Semantics S} {P : ProbSemantics sem}

/-- A single transition, as a reachability from a point mass. -/
theorem single_reach {a : S} {d : Dist S} (h : P.transition a d) : P.Reachable [(a, 1)] d := by
  have := ProbSemantics.Step.action (P := P) (d := [(a, 1)]) (d1 := []) (d2 := []) (s := (a, 1))
    rfl h
  simpa using Relation.ReflTransGen.single this

theorem flatten_map_singleton {α : Type*} : ∀ d : List α, (d.map fun x => [x]).flatten = d
  | [] => rfl
  | a :: d => by simp [flatten_map_singleton d]

theorem reach_dbind {d : Dist S} {f : S → Dist S}
    (h : ∀ e ∈ d, P.Reachable [(e.1, 1)] (f e.1)) : P.Reachable d (dbind d f) := by
  have := ProbSemantics.reachable_dist_concat (P := P)
    (d.map fun e => ([e], (f e.1).map fun x => (x.1, x.2 * e.2))) fun x hx => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      have := ProbSemantics.reachable_dist_scaling (P := P) e.2 (h e he)
      simpa using this
  simp only [List.map_map, Function.comp_def, flatten_map_singleton] at this
  simpa [dbind, List.flatMap] using this

theorem reach_dseq : ∀ (ops : List (S → Dist S)), (∀ op ∈ ops, ∀ s, P.Reachable [(s, 1)] (op s)) →
    ∀ s, P.Reachable [(s, 1)] (dseq ops s)
  | [], _, _ => .refl
  | op :: ops, h, s =>
    (h op List.mem_cons_self s).trans (reach_dbind fun e _ =>
      reach_dseq ops (fun o ho => h o (List.mem_cons_of_mem _ ho)) e.1)

theorem reach_supp {s : S} {d : Dist S} (h : P.Reachable [(s, 1)] d) :
    ∀ x ∈ supp d, sem.Reachable s x := fun x hx => by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  exact ProbSemantics.reachable_dist_single_root h e he

end Seq

end FairTrace

/-! ### Monotonicity of the network state -/

namespace AsksState

@[simp] theorem activateAll_deals (nid : ℕ) (ds : List DealId) (st : AsksState) :
    (st.activateAll nid ds).deals = st.deals ∧ (st.activateAll nid ds).delivDeals = st.delivDeals ∧
      (st.activateAll nid ds).evalDelivs = st.evalDelivs ∧
      (st.activateAll nid ds).evalCalls = st.evalCalls := by
  induction ds generalizing st with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons d ds ih => exact ih _

theorem dealAll_fields (nid : ℕ) (tags : List ByteString) (st : AsksState) :
    st.deals ⊆ (st.dealAll nid tags).deals ∧ (st.dealAll nid tags).delivDeals = st.delivDeals ∧
      (st.dealAll nid tags).evalDelivs = st.evalDelivs := by
  induction tags generalizing st with
  | nil => exact ⟨List.Subset.refl _, rfl, rfl⟩
  | cons t tags ih =>
    change st.deals ⊆ (dealAll nid tags _).deals ∧ (dealAll nid tags _).delivDeals = _ ∧
      (dealAll nid tags _).evalDelivs = _
    dsimp only
    split_ifs
    · obtain ⟨h1, h2, h3⟩ := ih (st.deal (nid, t))
      exact ⟨List.Subset.trans (List.subset_cons_self _ _) h1, h2, h3⟩
    · exact ih st

theorem reconstructAll_fields (nid : ℕ) (ds : List DealId) (st : AsksState) :
    (st.reconstructAll nid ds).deals = st.deals ∧
      (st.reconstructAll nid ds).delivDeals = st.delivDeals ∧
      (st.reconstructAll nid ds).evalDelivs = st.evalDelivs := by
  induction ds generalizing st with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons d ds ih =>
    change (reconstructAll nid ds _).deals = _ ∧ (reconstructAll nid ds _).delivDeals = _ ∧
      (reconstructAll nid ds _).evalDelivs = _
    dsimp only
    split_ifs
    · exact ih _
    · exact ih st

theorem callEvalAll_fields (nid : ℕ) (es : List EvalId) (st : AsksState) :
    (st.callEvalAll nid es).deals = st.deals ∧
      (st.callEvalAll nid es).delivDeals = st.delivDeals ∧
      (st.callEvalAll nid es).evalDelivs = st.evalDelivs := by
  induction es generalizing st with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons e es ih =>
    change (callEvalAll nid es _).deals = _ ∧ (callEvalAll nid es _).delivDeals = _ ∧
      (callEvalAll nid es _).evalDelivs = _
    dsimp only
    split_ifs
    · exact ih _
    · exact ih st

theorem activateAll_act (nid : ℕ) (ds : List DealId) (st : AsksState) :
    st.activations ⊆ (st.activateAll nid ds).activations := by
  induction ds generalizing st with
  | nil => exact List.Subset.refl _
  | cons d ds ih => exact List.Subset.trans (List.subset_cons_self _ _) (ih (st.activate nid d))

theorem dealAll_act (nid : ℕ) (tags : List ByteString) (st : AsksState) :
    (st.dealAll nid tags).activations = st.activations := by
  induction tags generalizing st with
  | nil => rfl
  | cons t tags ih =>
    change (dealAll nid tags _).activations = _
    dsimp only
    split_ifs
    · exact ih _
    · exact ih st

theorem reconstructAll_act (nid : ℕ) (ds : List DealId) (st : AsksState) :
    (st.reconstructAll nid ds).activations = st.activations := by
  induction ds generalizing st with
  | nil => rfl
  | cons d ds ih =>
    change (reconstructAll nid ds _).activations = _
    dsimp only
    split_ifs
    · exact ih _
    · exact ih st

theorem callEvalAll_act (nid : ℕ) (es : List EvalId) (st : AsksState) :
    (st.callEvalAll nid es).activations = st.activations := by
  induction es generalizing st with
  | nil => rfl
  | cons e es ih =>
    change (callEvalAll nid es _).activations = _
    dsimp only
    split_ifs
    · exact ih _
    · exact ih st

end AsksState

theorem CrhState.callEvalAll_fields (nid : ℕ) (strs : List ByteString) (st : CrhState) :
    (st.callEvalAll nid strs).table = st.table ∧
      (st.callEvalAll nid strs).evalDelivs = st.evalDelivs := by
  induction strs generalizing st with
  | nil => exact ⟨rfl, rfl⟩
  | cons s strs ih => exact ih _

theorem Finmap.getD_insert_le (m : Finmap fun _ : ℕ => ℕ) (a n : ℕ) :
    (m.lookup n).getD 0 ≤ ((m.insert a ((m.lookup a).getD 0 + 1)).lookup n).getD 0 := by
  by_cases h : n = a
  · subst h
    simp
  · rw [Finmap.lookup_insert_of_ne _ h]

namespace MvaImpl

variable [ConsensusInputConfig] [ConsensusParticipant] [ConsensusNodeAssump] [AsksConfig]
variable (I : MvaImpl)

/-- The parts of the network state that only grow. -/
structure Grows (st st' : I.State) : Prop where
  count : ∀ (c : NetCounter) n, c.countOf st.toNetState n ≤ c.countOf st'.toNetState n
  sent : st.sent ⊆ st'.sent
  delivered : st.delivered ⊆ st'.delivered
  deals : st.asks.deals ⊆ st'.asks.deals
  delivDeals : st.asks.delivDeals ⊆ st'.asks.delivDeals
  evalDelivs : st.asks.evalDelivs ⊆ st'.asks.evalDelivs
  crhDelivs : st.crh.evalDelivs ⊆ st'.crh.evalDelivs
  crhEval : ∀ str h, st.crh.evalOf str = some h → st'.crh.evalOf str = some h
  act : st.asks.activations ⊆ st'.asks.activations

variable {I}

omit [ConsensusParticipant] [AsksConfig] in
theorem Grows.refl (st : I.State) : I.Grows st st :=
  ⟨fun _ _ => le_rfl, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _,
    List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, fun _ _ h => h,
    List.Subset.refl _⟩

omit [ConsensusParticipant] [AsksConfig] in
theorem Grows.trans {a b c : I.State} (h1 : I.Grows a b) (h2 : I.Grows b c) : I.Grows a c :=
  ⟨fun c n => (h1.count c n).trans (h2.count c n), List.Subset.trans h1.sent h2.sent,
    List.Subset.trans h1.delivered h2.delivered, List.Subset.trans h1.deals h2.deals,
    List.Subset.trans h1.delivDeals h2.delivDeals, List.Subset.trans h1.evalDelivs h2.evalDelivs,
    List.Subset.trans h1.crhDelivs h2.crhDelivs,
    fun s h h' => h2.crhEval s h (h1.crhEval s h h'), List.Subset.trans h1.act h2.act⟩

/-- The counters only grow: the counter of the acting node is incremented, or unchanged. -/
macro "grow_count" : tactic =>
  `(tactic| (intro c n; cases c <;> first | exact le_rfl | exact Finmap.getD_insert_le _ _ _))

variable (I) in
theorem grows_step {st st' : I.State} (h : I.sem.step st st') : I.Grows st st' := by
  have rfl' : ∀ {α : Type} (l : List α), l ⊆ l := fun l => List.Subset.refl l
  have esub : ∀ {α : Type} {a b : List α}, a = b → a ⊆ b := fun h => h ▸ List.Subset.refl _
  cases h with
  | addValidVote =>
    exact ⟨by grow_count, rfl' _, rfl' _, rfl' _, rfl' _, rfl' _, rfl' _, fun _ _ h => h, rfl' _⟩
  | propose =>
    exact ⟨by grow_count, rfl' _, rfl' _, rfl' _, rfl' _, rfl' _, rfl' _, fun _ _ h => h, rfl' _⟩
  | «return» =>
    exact ⟨by grow_count, rfl' _, rfl' _, rfl' _, rfl' _, rfl' _, rfl' _, fun _ _ h => h, rfl' _⟩
  | ofLocal hl he =>
    cases hl with
    | deliver =>
      rw [List.mem_singleton.1 he]
      exact ⟨by grow_count, rfl' _, List.subset_cons_self _ _, rfl' _, rfl' _, rfl' _, rfl' _,
        fun _ _ h => h, rfl' _⟩
    | localStep =>
      obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
      exact ⟨by grow_count, rfl' _, rfl' _, rfl' _, rfl' _, rfl' _, rfl' _, fun _ _ h => h, rfl' _⟩
    | send =>
      rw [List.mem_singleton.1 he]
      exact ⟨by grow_count, List.subset_append_right _ _, rfl' _, rfl' _, rfl' _, rfl' _, rfl' _,
        fun _ _ h => h, rfl' _⟩
    | asksActivate =>
      rw [List.mem_singleton.1 he]
      exact ⟨by grow_count, rfl' _, rfl' _, esub (AsksState.activateAll_deals _ _ _).1.symm,
        esub (AsksState.activateAll_deals _ _ _).2.1.symm,
        esub (AsksState.activateAll_deals _ _ _).2.2.1.symm, rfl' _, fun _ _ h => h,
        AsksState.activateAll_act _ _ _⟩
    | asksDeal =>
      rw [List.mem_singleton.1 he]
      exact ⟨by grow_count, rfl' _, rfl' _, (AsksState.dealAll_fields _ _ _).1,
        esub (AsksState.dealAll_fields _ _ _).2.1.symm,
        esub (AsksState.dealAll_fields _ _ _).2.2.symm, rfl' _, fun _ _ h => h,
        esub (AsksState.dealAll_act _ _ _).symm⟩
    | asksReconstruct =>
      rw [List.mem_singleton.1 he]
      exact ⟨by grow_count, rfl' _, rfl' _, esub (AsksState.reconstructAll_fields _ _ _).1.symm,
        esub (AsksState.reconstructAll_fields _ _ _).2.1.symm,
        esub (AsksState.reconstructAll_fields _ _ _).2.2.symm, rfl' _, fun _ _ h => h,
        esub (AsksState.reconstructAll_act _ _ _).symm⟩
    | asksCallEval =>
      rw [List.mem_singleton.1 he]
      exact ⟨by grow_count, rfl' _, rfl' _, esub (AsksState.callEvalAll_fields _ _ _).1.symm,
        esub (AsksState.callEvalAll_fields _ _ _).2.1.symm,
        esub (AsksState.callEvalAll_fields _ _ _).2.2.symm, rfl' _, fun _ _ h => h,
        esub (AsksState.callEvalAll_act _ _ _).symm⟩
    | crhCallEval =>
      rw [List.mem_singleton.1 he]
      refine ⟨by grow_count, rfl' _, rfl' _, rfl' _, rfl' _, rfl' _,
        esub (CrhState.callEvalAll_fields _ _ _).2.symm, fun str h hs => ?_, rfl' _⟩
      change (CrhState.callEvalAll _ _ _).table.lookup str = some h
      rw [(CrhState.callEvalAll_fields _ _ _).1]
      exact hs
    | asksDelivDeal =>
      rw [List.mem_singleton.1 he]
      exact ⟨by grow_count, rfl' _, rfl' _, rfl' _, List.subset_cons_self _ _, rfl' _, rfl' _,
        fun _ _ h => h, rfl' _⟩
    | asksDelivEval =>
      rw [List.mem_singleton.1 he]
      exact ⟨by grow_count, rfl' _, rfl' _, rfl' _, rfl' _, List.subset_cons_self _ _, rfl' _,
        fun _ _ h => h, rfl' _⟩
    | crhDelivEval =>
      rw [List.mem_singleton.1 he]
      exact ⟨by grow_count, rfl' _, rfl' _, rfl' _, rfl' _, rfl' _, List.subset_cons_self _ _,
        fun _ _ h => h, rfl' _⟩
    | byzSend =>
      rw [List.mem_singleton.1 he]
      exact ⟨by grow_count, List.subset_cons_self _ _, rfl' _, rfl' _, rfl' _, rfl' _, rfl' _,
        fun _ _ h => h, rfl' _⟩
    | asksAdversary ha =>
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
      cases ha with
      | dealByz =>
        rw [List.mem_singleton.1 he0]
        exact ⟨by grow_count, rfl' _, rfl' _, List.subset_cons_self _ _, rfl' _, rfl' _, rfl' _,
          fun _ _ h => h, rfl' _⟩
      | reconsByz =>
        rw [List.mem_singleton.1 he0]
        exact ⟨by grow_count, rfl' _, rfl' _, rfl' _, rfl' _, rfl' _, rfl' _, fun _ _ h => h,
          rfl' _⟩
      | reveal =>
        obtain ⟨r, -, rfl⟩ := List.mem_map.1 he0
        exact ⟨by grow_count, rfl' _, rfl' _, rfl' _, rfl' _, rfl' _, rfl' _, fun _ _ h => h,
          rfl' _⟩
    | crhByzCall =>
      rw [List.mem_singleton.1 he]
      exact ⟨by grow_count, rfl' _, rfl' _, rfl' _, rfl' _, rfl' _, rfl' _, fun _ _ h => h,
        rfl' _⟩
    | @crhFix str h0 _ hfix =>
      rw [List.mem_singleton.1 he]
      refine ⟨by grow_count, rfl' _, rfl' _, rfl' _, rfl' _, rfl' _, rfl' _, fun str' h hs => ?_,
        rfl' _⟩
      change (st.crh.fix str h0).evalOf str' = some h
      rw [CrhState.evalOf_fix, ite_eq_right fun he' => by rw [he', hfix.1] at hs; cases hs]
      exact hs
    | pollReturn =>
      rw [List.mem_singleton.1 he]
      exact ⟨by grow_count, rfl' _, rfl' _, rfl' _, rfl' _, rfl' _, rfl' _, fun _ _ h => h, rfl' _⟩

theorem grows_reach {st st' : I.State} (h : I.sem.Reachable st st') : I.Grows st st' := by
  induction h with
  | refl => exact Grows.refl _
  | tail _ hs ih => exact ih.trans (grows_step I hs)

/-! ### The scheduler -/

open FairTrace

/-- The honest participants. -/
def honestNodes : List ℕ := participants.filter fun n => nodeIsByz n = false

omit [ConsensusInputConfig] [AsksConfig] in
theorem mem_honestNodes {n : ℕ} : n ∈ honestNodes ↔ n ∈ participants ∧ nodeIsByz n = false := by
  simp [honestNodes]

/-- An operation of the scheduler. -/
abbrev Op := I.State → Dist I.State

omit [ConsensusInputConfig] [ConsensusParticipant] [AsksConfig] in
theorem crh_unused {st : CrhState} (h : ¬ CrhStuck st) :
    ∃ d : Digest, ∀ str, st.evalOf str ≠ some d := by
  by_contra hc
  exact h fun d => by
    by_contra hd
    exact hc ⟨d, fun str hs => hd ⟨str, hs⟩⟩

section Ops

variable (I)

open Classical in
/-- The operation `op` of node `n`, if `n` is an honest participant. -/
def guarded (n : ℕ) (op : I.Op) : I.Op := fun s =>
  if n ∈ participants ∧ nodeIsByz n = false then op s else [(s, 1)]

def opLocal (n : ℕ) : I.Op := I.guarded n (I.localStepDist n)
def opSend (n : ℕ) : I.Op := I.guarded n fun s => [(I.doSend n s, 1)]
def opActivate (n : ℕ) : I.Op := I.guarded n fun s => [(I.doAsksActivate n s, 1)]
def opDeal (n : ℕ) : I.Op := I.guarded n fun s => [(I.doAsksDeal n s, 1)]
def opRecons (n : ℕ) : I.Op := I.guarded n fun s => [(I.doAsksReconstruct n s, 1)]
def opCallEval (n : ℕ) : I.Op := I.guarded n fun s => [(I.doAsksCallEval n s, 1)]
def opCrhCall (n : ℕ) : I.Op := I.guarded n fun s => [(I.doCrhCallEval n s, 1)]
def opReturn (n : ℕ) : I.Op := I.guarded n fun s =>
  if (I.tryReturn n (I.node s n)).isSome then [(I.doReturn n s, 1)] else [(I.doPollReturn n s, 1)]

/-- The operation of node `n` incrementing counter `c`. -/
def opFor : NetCounter → ℕ → I.Op
  | .localStep => I.opLocal
  | .send => I.opSend
  | .asksActivate => I.opActivate
  | .asksDeal => I.opDeal
  | .asksReconstruct => I.opRecons
  | .asksCallEval => I.opCallEval
  | .crhCallEval => I.opCrhCall
  | .tryReturn => I.opReturn

def nodeOps (n : ℕ) : List I.Op :=
  [I.opLocal n, I.opSend n, I.opActivate n, I.opDeal n, I.opRecons n, I.opCallEval n,
    I.opCrhCall n, I.opReturn n]

open Classical in
def opDeliver (n : ℕ) (msg : Message) : I.Op := fun s =>
  if n ∈ participants ∧ nodeIsByz n = false ∧ msg ∈ s.sent then [(I.doDeliver n msg s, 1)]
  else [(s, 1)]

open Classical in
def opDelivDeal (n : ℕ) (d : DealId) : I.Op := fun s =>
  if n ∈ participants ∧ nodeIsByz n = false ∧ (n, d) ∈ s.asks.activations ∧ d ∈ s.asks.deals then
    [(I.doAsksDelivDeal n d s, 1)]
  else [(s, 1)]

open Classical in
def opReveal (e : EvalId) : I.Op := fun s =>
  if AsksRevealable s.asks e ∧ s.asks.evalOf e = none then
    I.asksAdversaryDist (asksRevealDist e s.asks) s
  else [(s, 1)]

open Classical in
def opDelivEval (n : ℕ) (e : EvalId) : I.Op := fun s =>
  if h : n ∈ participants ∧ nodeIsByz n = false ∧ (n, e) ∈ s.asks.evalCalls ∧
      (s.asks.evalOf e).isSome then
    [(I.doAsksDelivEval n e ((s.asks.evalOf e).get h.2.2.2) s, 1)]
  else [(s, 1)]

open Classical in
def opFix (str : ByteString) : I.Op := fun s =>
  if h : s.crh.evalOf str = none ∧ ¬ CrhStuck s.crh ∧
      ∃ n, nodeIsByz n = false ∧ (n, str) ∈ s.crh.evalCalls then
    [(I.doCrhFix str (Classical.choose (crh_unused h.2.1)) s, 1)]
  else [(s, 1)]

open Classical in
def opCrhDeliv (n : ℕ) (str : ByteString) : I.Op := fun s =>
  if h : n ∈ participants ∧ nodeIsByz n = false ∧ (n, str) ∈ s.crh.evalCalls ∧
      (s.crh.evalOf str).isSome then
    [(I.doCrhDelivEval n str ((s.crh.evalOf str).get h.2.2.2) s, 1)]
  else [(s, 1)]

/-- Phase A: every honest node acts. -/
def phaseA : List I.Op := honestNodes.flatMap I.nodeOps

/-- Phase B: every message sent is delivered to every honest node. -/
def phaseB : I.Op := fun s =>
  dseq (s.sent.flatMap fun msg => honestNodes.map fun n => I.opDeliver n msg) s

/-- Phase C: every deal is delivered to every honest node that has activated it. -/
def phaseC : I.Op := fun s =>
  dseq (s.asks.deals.flatMap fun d => honestNodes.map fun n => I.opDelivDeal n d) s

/-- Phase D: the pending hash evaluations of secrets are revealed and delivered. -/
def phaseD : I.Op := fun s =>
  dseq (s.asks.evalCalls.flatMap fun c => [I.opReveal c.2, I.opDelivEval c.1 c.2]) s

/-- Phase E: the pending evaluations of the hash function are fixed and delivered. -/
def phaseE : I.Op := fun s =>
  dseq (s.crh.evalCalls.flatMap fun c => [I.opFix c.2, I.opCrhDeliv c.1 c.2]) s

/-- One round of the scheduler. -/
def round : I.Op := fun s =>
  dbind (dbind (dbind (dbind (dseq I.phaseA s) I.phaseB) I.phaseC) I.phaseD) I.phaseE

end Ops

/-! #### Every operation is a valid step -/

theorem guarded_reach {n : ℕ} {op : I.Op}
    (h : n ∈ participants → nodeIsByz n = false → ∀ s, I.probSem.Reachable [(s, 1)] (op s))
    (s : I.State) : I.probSem.Reachable [(s, 1)] (I.guarded n op s) := by
  unfold guarded
  split_ifs with hn
  · exact h hn.1 hn.2 s
  · exact .refl

theorem nodeOps_reach {n : ℕ} : ∀ op ∈ I.nodeOps n, ∀ s, I.probSem.Reachable [(s, 1)] (op s) := by
  intro op hop s
  simp only [nodeOps, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine guarded_reach (fun h1 h2 s => ?_) s
  · exact single_reach (.ofLocal (.localStep h1 h2))
  · exact single_reach (.ofLocal (.send h1 h2))
  · exact single_reach (.ofLocal (.asksActivate h1 h2))
  · exact single_reach (.ofLocal (.asksDeal h1 h2))
  · exact single_reach (.ofLocal (.asksReconstruct h1 h2))
  · exact single_reach (.ofLocal (.asksCallEval h1 h2))
  · exact single_reach (.ofLocal (.crhCallEval h1 h2))
  · split_ifs with hr
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hr
      exact single_reach (.return h1 h2 hv)
    · exact single_reach (.ofLocal (.pollReturn h1 h2 (Option.not_isSome_iff_eq_none.1 hr)))

theorem phaseA_reach : ∀ op ∈ I.phaseA, ∀ s, I.probSem.Reachable [(s, 1)] (op s) := by
  intro op hop
  obtain ⟨n, -, hn⟩ := List.mem_flatMap.1 hop
  exact nodeOps_reach op hn

theorem opDeliver_reach (n : ℕ) (msg : Message) (s : I.State) :
    I.probSem.Reachable [(s, 1)] (I.opDeliver n msg s) := by
  unfold opDeliver
  split_ifs with h
  · exact single_reach (.ofLocal (.deliver h.1 h.2.1 h.2.2))
  · exact .refl

theorem opDelivDeal_reach (n : ℕ) (d : DealId) (s : I.State) :
    I.probSem.Reachable [(s, 1)] (I.opDelivDeal n d s) := by
  unfold opDelivDeal
  split_ifs with h
  · exact single_reach (.ofLocal (.asksDelivDeal h.1 h.2.1 h.2.2.1 h.2.2.2))
  · exact .refl

theorem opReveal_reach (e : EvalId) (s : I.State) :
    I.probSem.Reachable [(s, 1)] (I.opReveal e s) := by
  unfold opReveal
  split_ifs with h
  · exact single_reach (.ofLocal (.asksAdversary (.reveal h.1 h.2)))
  · exact .refl

theorem opDelivEval_reach (n : ℕ) (e : EvalId) (s : I.State) :
    I.probSem.Reachable [(s, 1)] (I.opDelivEval n e s) := by
  unfold opDelivEval
  split_ifs with h
  · exact single_reach (.ofLocal (.asksDelivEval h.1 h.2.1 h.2.2.1 (Option.some_get _).symm))
  · exact .refl

theorem opFix_reach (str : ByteString) (s : I.State) :
    I.probSem.Reachable [(s, 1)] (I.opFix str s) := by
  unfold opFix
  split_ifs with h
  · obtain ⟨n, -, hc⟩ := h.2.2
    exact single_reach (.ofLocal (.crhFix ⟨h.1, Classical.choose_spec (crh_unused h.2.1),
      .inl ⟨n, hc⟩⟩))
  · exact .refl

theorem opCrhDeliv_reach (n : ℕ) (str : ByteString) (s : I.State) :
    I.probSem.Reachable [(s, 1)] (I.opCrhDeliv n str s) := by
  unfold opCrhDeliv
  split_ifs with h
  · exact single_reach (.ofLocal (.crhDelivEval h.1 h.2.1 h.2.2.1 (Option.some_get _).symm))
  · exact .refl

theorem phaseB_reach (s : I.State) : I.probSem.Reachable [(s, 1)] (I.phaseB s) :=
  reach_dseq _ (fun op hop s => by
    obtain ⟨_, -, hop⟩ := List.mem_flatMap.1 hop
    obtain ⟨n, -, rfl⟩ := List.mem_map.1 hop
    exact opDeliver_reach _ _ s) s

theorem phaseC_reach (s : I.State) : I.probSem.Reachable [(s, 1)] (I.phaseC s) :=
  reach_dseq _ (fun op hop s => by
    obtain ⟨_, -, hop⟩ := List.mem_flatMap.1 hop
    obtain ⟨n, -, rfl⟩ := List.mem_map.1 hop
    exact opDelivDeal_reach _ _ s) s

theorem phaseD_ops_reach (L : List (ℕ × EvalId)) :
    ∀ op ∈ L.flatMap (fun c => [I.opReveal c.2, I.opDelivEval c.1 c.2]), ∀ s,
      I.probSem.Reachable [(s, 1)] (op s) := fun op hop s => by
  obtain ⟨_, -, hop⟩ := List.mem_flatMap.1 hop
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl
  · exact opReveal_reach _ s
  · exact opDelivEval_reach _ _ s

theorem phaseE_ops_reach (L : List (ℕ × ByteString)) :
    ∀ op ∈ L.flatMap (fun c => [I.opFix c.2, I.opCrhDeliv c.1 c.2]), ∀ s,
      I.probSem.Reachable [(s, 1)] (op s) := fun op hop s => by
  obtain ⟨_, -, hop⟩ := List.mem_flatMap.1 hop
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl
  · exact opFix_reach _ s
  · exact opCrhDeliv_reach _ _ s

theorem phaseD_reach (s : I.State) : I.probSem.Reachable [(s, 1)] (I.phaseD s) :=
  reach_dseq _ (phaseD_ops_reach _) s

theorem phaseE_reach (s : I.State) : I.probSem.Reachable [(s, 1)] (I.phaseE s) :=
  reach_dseq _ (phaseE_ops_reach _) s

theorem round_reach (s : I.State) : I.probSem.Reachable [(s, 1)] (I.round s) :=
  ((((reach_dseq _ phaseA_reach s).trans (reach_dbind fun e _ => phaseB_reach e.1)).trans
    (reach_dbind fun e _ => phaseC_reach e.1)).trans
    (reach_dbind fun e _ => phaseD_reach e.1)).trans
    (reach_dbind fun e _ => phaseE_reach e.1)

/-! #### Facts on the operations -/

theorem grows_of_reach {op : I.Op} (h : ∀ s, I.probSem.Reachable [(s, 1)] (op s)) (s : I.State) :
    ∀ x ∈ supp (op s), I.Grows s x := fun x hx => grows_reach (reach_supp (h s) x hx)

theorem grows_dseq {ops : List I.Op} (h : ∀ op ∈ ops, ∀ s, I.probSem.Reachable [(s, 1)] (op s))
    (s : I.State) : ∀ x ∈ supp (dseq ops s), I.Grows s x :=
  grows_of_reach (reach_dseq ops h) s

theorem mem_supp_single {s x : I.State} (h : x ∈ supp [(s, (1 : ℚ))]) : x = s := by
  simpa using h

theorem opFor_mem (c : NetCounter) (n : ℕ) : I.opFor c n ∈ I.nodeOps n := by
  cases c <;> simp [opFor, nodeOps]

theorem guarded_pos {n : ℕ} (hn : n ∈ participants ∧ nodeIsByz n = false) (op : I.Op)
    (s : I.State) : I.guarded n op s = op s := by
  simp [guarded, hn]

/-- The operation of node `n` for counter `c` increments it. -/
theorem opFor_incr (c : NetCounter) {n : ℕ} (hn : n ∈ participants ∧ nodeIsByz n = false)
    (s : I.State) :
    ∀ x ∈ supp (I.opFor c n s), c.countOf s.toNetState n < c.countOf x.toNetState n := by
  intro x hx
  cases c <;> simp only [opFor, opLocal, opSend, opActivate, opDeal, opRecons, opCallEval,
    opCrhCall, opReturn] at hx <;> rw [guarded_pos hn] at hx
  · simp only [supp, localStepDist, List.map_map, Function.comp_def, List.mem_map] at hx
    obtain ⟨e, -, rfl⟩ := hx
    simp [NetCounter.countOf, NetState.localStepCountOf, doLocalStep, setNode]
  all_goals first
    | (rw [mem_supp_single hx]
       simp [NetCounter.countOf, NetState.sendCountOf, NetState.asksActivateCountOf,
        NetState.asksDealCountOf, NetState.asksReconstructCountOf, NetState.asksCallEvalCountOf,
        NetState.crhCallEvalCountOf, doSend, doAsksActivate, doAsksDeal, doAsksReconstruct,
        doAsksCallEval, doCrhCallEval, doCall, setNode])
    | (split_ifs at hx <;> rw [mem_supp_single hx] <;>
        simp [NetCounter.countOf, NetState.tryReturnCountOf, doReturn, doPollReturn, updateNode,
          setNode])

/-! #### Frame conditions of phases C, D and E -/

variable (I) in
/-- Phases C, D and E do not change the activations, deals, reconstructions and evaluation calls. -/
structure Frame (s x : I.State) : Prop where
  act : x.asks.activations = s.asks.activations
  calls : x.asks.evalCalls = s.asks.evalCalls
  deals : x.asks.deals = s.asks.deals
  recons : x.asks.recons = s.asks.recons
  crhCalls : x.crh.evalCalls = s.crh.evalCalls

theorem Frame.refl (s : I.State) : I.Frame s s := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem Frame.trans {a b c : I.State} (h1 : I.Frame a b) (h2 : I.Frame b c) : I.Frame a c :=
  ⟨h2.act.trans h1.act, h2.calls.trans h1.calls, h2.deals.trans h1.deals,
    h2.recons.trans h1.recons, h2.crhCalls.trans h1.crhCalls⟩

theorem Frame.revealable {s x : I.State} (h : I.Frame s x) (e : EvalId) :
    AsksRevealable x.asks e ↔ AsksRevealable s.asks e := by
  unfold AsksRevealable AsksState.reconstructors
  rw [h.deals, h.recons]

/-- The operations that keep the frame. -/
def Framing (op : I.Op) : Prop := ∀ s, ∀ x ∈ supp (op s), I.Frame s x

theorem dseq_frame {ops : List I.Op} (h : ∀ op ∈ ops, Framing op) (s : I.State) :
    ∀ x ∈ supp (dseq ops s), I.Frame s x :=
  dseq_preserves (I.Frame s) ops (fun op hop y hy x hx => hy.trans (h op hop y x hx)) s
    (Frame.refl s)

theorem opDelivDeal_framing (n : ℕ) (d : DealId) : Framing (I.opDelivDeal n d) := by
  intro s x hx
  unfold opDelivDeal at hx
  split_ifs at hx <;> rw [mem_supp_single hx] <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem opReveal_framing (e : EvalId) : Framing (I.opReveal e) := by
  intro s x hx
  unfold opReveal at hx
  split_ifs at hx
  · simp only [supp, asksAdversaryDist, asksRevealDist, List.map_map, Function.comp_def,
      List.mem_map] at hx
    obtain ⟨r, -, rfl⟩ := hx
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rw [mem_supp_single hx]
    exact Frame.refl s

theorem opDelivEval_framing (n : ℕ) (e : EvalId) : Framing (I.opDelivEval n e) := by
  intro s x hx
  unfold opDelivEval at hx
  split_ifs at hx <;> rw [mem_supp_single hx] <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem opFix_framing (str : ByteString) : Framing (I.opFix str) := by
  intro s x hx
  unfold opFix at hx
  split_ifs at hx <;> rw [mem_supp_single hx] <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem opCrhDeliv_framing (n : ℕ) (str : ByteString) : Framing (I.opCrhDeliv n str) := by
  intro s x hx
  unfold opCrhDeliv at hx
  split_ifs at hx <;> rw [mem_supp_single hx] <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem phaseD_ops_framing (L : List (ℕ × EvalId)) :
    ∀ op ∈ L.flatMap (fun c => [I.opReveal c.2, I.opDelivEval c.1 c.2]), Framing op :=
  fun op hop => by
    obtain ⟨_, -, hop⟩ := List.mem_flatMap.1 hop
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl
    · exact opReveal_framing _
    · exact opDelivEval_framing _ _

theorem phaseE_ops_framing (L : List (ℕ × ByteString)) :
    ∀ op ∈ L.flatMap (fun c => [I.opFix c.2, I.opCrhDeliv c.1 c.2]), Framing op :=
  fun op hop => by
    obtain ⟨_, -, hop⟩ := List.mem_flatMap.1 hop
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl
    · exact opFix_framing _
    · exact opCrhDeliv_framing _ _

theorem phaseC_ops_framing (s : I.State) :
    ∀ op ∈ s.asks.deals.flatMap (fun d => honestNodes.map fun n => I.opDelivDeal n d),
      Framing op := fun op hop => by
  obtain ⟨_, -, hop⟩ := List.mem_flatMap.1 hop
  obtain ⟨n, -, rfl⟩ := List.mem_map.1 hop
  exact opDelivDeal_framing _ _

theorem phaseC_frame (s : I.State) : ∀ x ∈ supp (I.phaseC s), I.Frame s x :=
  dseq_frame (phaseC_ops_framing s) s

theorem phaseD_frame (s : I.State) : ∀ x ∈ supp (I.phaseD s), I.Frame s x :=
  dseq_frame (phaseD_ops_framing _) s

theorem phaseE_frame (s : I.State) : ∀ x ∈ supp (I.phaseE s), I.Frame s x :=
  dseq_frame (phaseE_ops_framing _) s

/-! #### The guarantees of a round -/

theorem round_supp {s x : I.State} (hx : x ∈ supp (I.round s)) :
    ∃ a ∈ supp (dseq I.phaseA s), ∃ b ∈ supp (I.phaseB a), ∃ c ∈ supp (I.phaseC b),
      ∃ d ∈ supp (I.phaseD c), x ∈ supp (I.phaseE d) := by
  unfold round at hx
  obtain ⟨d, hd, hx⟩ := mem_supp_dbind.1 hx
  obtain ⟨c, hc, hd⟩ := mem_supp_dbind.1 hd
  obtain ⟨b, hb, hc⟩ := mem_supp_dbind.1 hc
  obtain ⟨a, ha, hb⟩ := mem_supp_dbind.1 hb
  exact ⟨a, ha, b, hb, c, hc, d, hd, hx⟩

theorem sub_reach {ops l1 l2 : List I.Op} {op : I.Op} (hl : ops = l1 ++ op :: l2)
    (h : ∀ op ∈ ops, ∀ s, I.probSem.Reachable [(s, 1)] (op s)) :
    (∀ o ∈ l1, ∀ s, I.probSem.Reachable [(s, 1)] (o s)) ∧
      (∀ s, I.probSem.Reachable [(s, 1)] (op s)) ∧
      (∀ o ∈ l2, ∀ s, I.probSem.Reachable [(s, 1)] (o s)) := by
  subst hl
  exact ⟨fun o ho => h o (by simp [ho]), h op (by simp), fun o ho => h o (by simp [ho])⟩

/-- Every counter of every honest node is incremented in a round. -/
theorem round_count (c : NetCounter) {n : ℕ} (hn : n ∈ participants ∧ nodeIsByz n = false)
    {s x : I.State} (hx : x ∈ supp (I.round s)) :
    c.countOf s.toNetState n < c.countOf x.toNetState n := by
  obtain ⟨a, ha, b, hb, c', hc, d, hd, hx⟩ := round_supp hx
  obtain ⟨l1, l2, hl⟩ : ∃ l1 l2, I.phaseA = l1 ++ I.opFor c n :: l2 := List.append_of_mem
    (List.mem_flatMap.2 ⟨n, mem_honestNodes.2 hn, opFor_mem c n⟩ : I.opFor c n ∈ I.phaseA)
  obtain ⟨r1, -, r2⟩ := sub_reach hl phaseA_reach
  rw [hl] at ha
  obtain ⟨u, hu, w, hw, ha⟩ := mem_supp_dseq_split ha
  have g := ((((grows_dseq r2 w a ha).trans (grows_of_reach phaseB_reach a b hb)).trans
    (grows_of_reach phaseC_reach b c' hc)).trans (grows_of_reach phaseD_reach c' d hd)).trans
    (grows_of_reach phaseE_reach d x hx)
  exact lt_of_le_of_lt ((grows_dseq r1 s u hu).count c n)
    (lt_of_lt_of_le (opFor_incr c hn u w hw) (g.count c n))

/-- The messages sent before a round are delivered to every honest node in the round. -/
theorem round_delivery {s x : I.State} (hx : x ∈ supp (I.round s)) :
    ∀ msg ∈ s.sent, ∀ n, n ∈ participants → nodeIsByz n = false → (n, msg) ∈ x.delivered := by
  intro msg hmsg n hn1 hn2
  obtain ⟨a, ha, b, hb, c', hc, d, hd, hx⟩ := round_supp hx
  have hma : msg ∈ a.sent := (grows_dseq phaseA_reach s a ha).sent hmsg
  have hreach : ∀ op ∈ a.sent.flatMap (fun msg => honestNodes.map fun n => I.opDeliver n msg),
      ∀ s, I.probSem.Reachable [(s, 1)] (op s) := fun op hop s => by
    obtain ⟨_, -, hop⟩ := List.mem_flatMap.1 hop
    obtain ⟨n, -, rfl⟩ := List.mem_map.1 hop
    exact opDeliver_reach _ _ s
  obtain ⟨l1, l2, hl⟩ := List.append_of_mem (List.mem_flatMap.2 ⟨msg, hma,
    List.mem_map.2 ⟨n, mem_honestNodes.2 ⟨hn1, hn2⟩, rfl⟩⟩ :
      I.opDeliver n msg ∈ a.sent.flatMap fun msg => honestNodes.map fun n => I.opDeliver n msg)
  obtain ⟨r1, -, r2⟩ := sub_reach hl hreach
  change b ∈ supp (dseq _ a) at hb
  rw [hl] at hb
  obtain ⟨u, hu, w, hw, hb⟩ := mem_supp_dseq_split hb
  have hmu : msg ∈ u.sent := (grows_dseq r1 a u hu).sent hma
  unfold opDeliver at hw
  rw [ite_eq_left ⟨hn1, hn2, hmu⟩, mem_supp_single hw] at *
  have g := (((grows_dseq r2 _ b hb).trans (grows_of_reach phaseC_reach b c' hc)).trans
    (grows_of_reach phaseD_reach c' d hd)).trans (grows_of_reach phaseE_reach d x hx)
  exact g.delivered List.mem_cons_self

/-- In a round, every deal made before the round is delivered to every honest node that has
activated it. -/
theorem round_deal {s x : I.State} (hx : x ∈ supp (I.round s)) :
    ∀ d ∈ s.asks.deals, ∀ n, n ∈ participants → nodeIsByz n = false →
      (n, d) ∈ x.asks.activations → (n, d) ∈ x.asks.delivDeals := by
  intro dl hdl n hn1 hn2 hact
  obtain ⟨a, ha, b, hb, c', hc, d, hd, hx⟩ := round_supp hx
  have hdb : dl ∈ b.asks.deals :=
    ((grows_dseq phaseA_reach s a ha).trans (grows_of_reach phaseB_reach a b hb)).deals hdl
  have hreach : ∀ op ∈ b.asks.deals.flatMap (fun d => honestNodes.map fun n => I.opDelivDeal n d),
      ∀ s, I.probSem.Reachable [(s, 1)] (op s) := fun op hop s => by
    obtain ⟨_, -, hop⟩ := List.mem_flatMap.1 hop
    obtain ⟨n, -, rfl⟩ := List.mem_map.1 hop
    exact opDelivDeal_reach _ _ s
  have hmem : I.opDelivDeal n dl ∈
      b.asks.deals.flatMap fun d => honestNodes.map fun n => I.opDelivDeal n d :=
    List.mem_flatMap.2 ⟨dl, hdb, List.mem_map.2 ⟨n, mem_honestNodes.2 ⟨hn1, hn2⟩, rfl⟩⟩
  obtain ⟨l1, l2, hl⟩ := List.append_of_mem hmem
  obtain ⟨r1, -, r2⟩ := sub_reach hl hreach
  have hf : ∀ op ∈ l2, Framing op := fun op hop =>
    phaseC_ops_framing b op (by rw [hl]; simp [hop])
  change c' ∈ supp (dseq _ b) at hc
  rw [hl] at hc
  obtain ⟨u, hu, w, hw, hc⟩ := mem_supp_dseq_split hc
  have fr : I.Frame u x := ((opDelivDeal_framing n dl u w hw).trans (dseq_frame hf w c' hc)).trans
    ((phaseD_frame c' d hd).trans (phaseE_frame d x hx))
  have hau : (n, dl) ∈ u.asks.activations := fr.act ▸ hact
  have hdu : dl ∈ u.asks.deals := (grows_dseq r1 b u hu).deals hdb
  unfold opDelivDeal at hw
  rw [ite_eq_left ⟨hn1, hn2, hau, hdu⟩, mem_supp_single hw] at *
  have g := ((grows_dseq r2 _ c' hc).trans (grows_of_reach phaseD_reach c' d hd)).trans
    (grows_of_reach phaseE_reach d x hx)
  exact g.delivDeals List.mem_cons_self

/-- At the end of a round, the pending hash evaluations of revealable secrets requested by honest
nodes are delivered. -/
theorem round_asksEval {s x : I.State} (hx : x ∈ supp (I.round s)) :
    ∀ n e, n ∈ participants → nodeIsByz n = false → (n, e) ∈ x.asks.evalCalls →
      AsksRevealable x.asks e → (n, e) ∈ x.asks.evalDelivs := by
  intro n e hn1 hn2 hcall hrev
  obtain ⟨a, ha, b, hb, c', hc, d, hd, hx⟩ := round_supp hx
  have fx : I.Frame c' x := (phaseD_frame c' d hd).trans (phaseE_frame d x hx)
  have hcall' : (n, e) ∈ c'.asks.evalCalls := fx.calls ▸ hcall
  obtain ⟨L1, L2, hL⟩ := List.append_of_mem hcall'
  let fD : ℕ × EvalId → List I.Op := fun c => [I.opReveal c.2, I.opDelivEval c.1 c.2]
  have hsplit : c'.asks.evalCalls.flatMap fD =
      L1.flatMap fD ++ I.opReveal e :: I.opDelivEval n e :: L2.flatMap fD := by
    rw [hL]
    simp [fD, List.flatMap_append]
  change d ∈ supp (dseq (c'.asks.evalCalls.flatMap fD) c') at hd
  rw [hsplit] at hd
  obtain ⟨u, hu, w, hw, hd⟩ := mem_supp_dseq_split hd
  obtain ⟨w2, hw2, hd⟩ := mem_supp_dseq_cons.1 hd
  have fu : I.Frame c' u := dseq_frame (phaseD_ops_framing L1) c' u hu
  have frw : I.Frame u w := opReveal_framing e u w hw
  have hrevu : AsksRevealable u.asks e :=
    ((fu.revealable e).2 ((fx.revealable e).1 hrev))
  -- after the reveal, the hash has a value
  have hsome : (w.asks.evalOf e).isSome := by
    unfold opReveal at hw
    split_ifs at hw with h
    · simp only [supp, asksAdversaryDist, asksRevealDist, List.map_map, Function.comp_def,
        List.mem_map] at hw
      obtain ⟨r, -, rfl⟩ := hw
      simp [AsksState.evalOf_reveal]
    · rw [mem_supp_single hw]
      rcases hv : u.asks.evalOf e with _ | v
      · exact absurd ⟨hrevu, hv⟩ h
      · rfl
  have hcw : (n, e) ∈ w.asks.evalCalls := by
    rw [frw.calls, fu.calls]
    exact hcall'
  unfold opDelivEval at hw2
  split_ifs at hw2 with hg
  swap
  · exact absurd ⟨hn1, hn2, hcw, hsome⟩ hg
  rw [mem_supp_single hw2] at hd
  have g := (grows_dseq (phaseD_ops_reach L2) _ d hd).trans (grows_of_reach phaseE_reach d x hx)
  exact g.evalDelivs List.mem_cons_self

/-- At the end of a round, the pending evaluations of the hash function requested by honest nodes
are delivered, unless the functionality is stuck and the digest is not fixed. -/
theorem round_crhEval {s x : I.State} (hx : x ∈ supp (I.round s)) :
    ∀ n str, n ∈ participants → nodeIsByz n = false → (n, str) ∈ x.crh.evalCalls →
      (x.crh.evalOf str ≠ none ∨ ¬ CrhStuck x.crh) → (n, str) ∈ x.crh.evalDelivs := by
  intro n str hn1 hn2 hcall hok
  obtain ⟨a, ha, b, hb, c', hc, d, hd, hx⟩ := round_supp hx
  have fx : I.Frame d x := phaseE_frame d x hx
  have hcall' : (n, str) ∈ d.crh.evalCalls := fx.crhCalls ▸ hcall
  obtain ⟨L1, L2, hL⟩ := List.append_of_mem hcall'
  let fE : ℕ × ByteString → List I.Op := fun c => [I.opFix c.2, I.opCrhDeliv c.1 c.2]
  have hsplit : d.crh.evalCalls.flatMap fE =
      L1.flatMap fE ++ I.opFix str :: I.opCrhDeliv n str :: L2.flatMap fE := by
    rw [hL]
    simp [fE, List.flatMap_append]
  change x ∈ supp (dseq (d.crh.evalCalls.flatMap fE) d) at hx
  rw [hsplit] at hx
  obtain ⟨u, hu, w, hw, hx⟩ := mem_supp_dseq_split hx
  obtain ⟨w2, hw2, hx⟩ := mem_supp_dseq_cons.1 hx
  have fu : I.Frame d u := dseq_frame (phaseE_ops_framing L1) d u hu
  have frw : I.Frame u w := opFix_framing str u w hw
  have hcw : (n, str) ∈ w.crh.evalCalls := by
    rw [frw.crhCalls, fu.crhCalls]
    exact hcall'
  -- delivering, once the digest is fixed
  have hdeliv : (w.crh.evalOf str).isSome → (n, str) ∈ x.crh.evalDelivs := fun hsome => by
    unfold opCrhDeliv at hw2
    split_ifs at hw2 with hg
    swap
    · exact absurd ⟨hn1, hn2, hcw, hsome⟩ hg
    rw [mem_supp_single hw2] at hx
    exact (grows_dseq (phaseE_ops_reach L2) _ x hx).crhDelivs List.mem_cons_self
  unfold opFix at hw
  split_ifs at hw with hfix
  · refine hdeliv ?_
    rw [mem_supp_single hw]
    simp [CrhState.evalOf_fix, doCrhFix]
  · rw [mem_supp_single hw] at hdeliv hw2
    rcases hsome : u.crh.evalOf str with _ | v
    · -- the functionality is stuck: no digest is fixed until the end of the round
      have hst : CrhStuck u.crh := by
        by_contra h
        exact hfix ⟨hsome, h, n, hn2, (mem_supp_single hw) ▸ hcw⟩
      have hw2u : w2 = u := by
        unfold opCrhDeliv at hw2
        split_ifs at hw2 with hg
        · simp [hsome] at hg
        · exact mem_supp_single hw2
      subst hw2u
      have hQ := dseq_preserves (fun z : I.State => CrhStuck z.crh ∧ z.crh.table = w2.crh.table)
        (L2.flatMap fE) (fun op hop z hz y hy => by
          obtain ⟨_, -, hop⟩ := List.mem_flatMap.1 hop
          simp only [fE, List.mem_cons, List.not_mem_nil, or_false] at hop
          rcases hop with rfl | rfl
          · unfold opFix at hy
            split_ifs at hy with hg
            · exact absurd hz.1 hg.2.1
            · rw [mem_supp_single hy]
              exact hz
          · unfold opCrhDeliv at hy
            split_ifs at hy <;> rw [mem_supp_single hy] <;> exact hz) w2 ⟨hst, rfl⟩ x hx
      exfalso
      have hxs : x.crh.evalOf str = none := by
        change x.crh.table.lookup str = none
        rw [hQ.2]
        exact hsome
      rcases hok with h | h
      · exact h hxs
      · exact h hQ.1
    · exact hdeliv (by simp [hsome])

/-! #### The byzantine nodes never evaluate the hash function -/

/-- No byzantine node has evaluated the hash function. -/
def CrhInv (c : CrhState) : Prop := c.byzCalls = []

/-- The operations of the scheduler keep the invariant. -/
def KeepsInv (op : I.Op) : Prop := ∀ s, CrhInv s.crh → ∀ x ∈ supp (op s), CrhInv x.crh

theorem keepsInv_of_frame {op : I.Op}
    (h : ∀ s, ∀ x ∈ supp (op s), x.crh.byzCalls = s.crh.byzCalls) :
    KeepsInv op := fun s hs x hx => (h s x hx).trans hs

theorem keepsInv_guarded {n : ℕ} {op : I.Op} (h : KeepsInv op) : KeepsInv (I.guarded n op) :=
  fun s hs x hx => by
    unfold guarded at hx
    split_ifs at hx
    · exact h s hs x hx
    · rw [mem_supp_single hx]
      exact hs

theorem keepsInv_single {f : I.State → I.State} (h : ∀ s, (f s).crh.byzCalls = s.crh.byzCalls) :
    KeepsInv fun s => [(f s, 1)] :=
  keepsInv_of_frame fun s x hx => by rw [mem_supp_single hx]; exact h s

theorem CrhState.callEvalAll_byzCalls (nid : ℕ) (strs : List ByteString) (st : CrhState) :
    (st.callEvalAll nid strs).byzCalls = st.byzCalls := by
  induction strs generalizing st with
  | nil => rfl
  | cons t strs ih => exact ih (st.callEval nid t)

theorem nodeOps_keepsInv {n : ℕ} : ∀ op ∈ I.nodeOps n, KeepsInv op := by
  intro op hop
  simp only [nodeOps, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine keepsInv_guarded ?_
  · refine keepsInv_of_frame fun s x hx => ?_
    simp only [supp, localStepDist, List.map_map, Function.comp_def, List.mem_map] at hx
    obtain ⟨e, -, rfl⟩ := hx
    rfl
  all_goals try exact keepsInv_single fun _ => rfl
  · exact keepsInv_single fun s => CrhState.callEvalAll_byzCalls _ _ _
  · refine keepsInv_of_frame fun s x hx => ?_
    beta_reduce at hx
    split_ifs at hx <;> (rw [mem_supp_single hx]; try rfl)

theorem opDeliver_keepsInv (n : ℕ) (msg : Message) : KeepsInv (I.opDeliver n msg) :=
  keepsInv_of_frame fun s x hx => by
    unfold opDeliver at hx
    split_ifs at hx <;> (rw [mem_supp_single hx]; try rfl)

theorem opDelivDeal_keepsInv (n : ℕ) (d : DealId) : KeepsInv (I.opDelivDeal n d) :=
  keepsInv_of_frame fun s x hx => by
    unfold opDelivDeal at hx
    split_ifs at hx <;> (rw [mem_supp_single hx]; try rfl)

theorem opReveal_keepsInv (e : EvalId) : KeepsInv (I.opReveal e) :=
  keepsInv_of_frame fun s x hx => by
    unfold opReveal at hx
    split_ifs at hx
    · simp only [supp, asksAdversaryDist, asksRevealDist, List.map_map, Function.comp_def,
        List.mem_map] at hx
      obtain ⟨r, -, rfl⟩ := hx
      rfl
    · rw [mem_supp_single hx]

theorem opDelivEval_keepsInv (n : ℕ) (e : EvalId) : KeepsInv (I.opDelivEval n e) :=
  keepsInv_of_frame fun s x hx => by
    unfold opDelivEval at hx
    split_ifs at hx <;> (rw [mem_supp_single hx]; try rfl)

theorem opCrhDeliv_keepsInv (n : ℕ) (str : ByteString) : KeepsInv (I.opCrhDeliv n str) :=
  keepsInv_of_frame fun s x hx => by
    unfold opCrhDeliv at hx
    split_ifs at hx <;> (rw [mem_supp_single hx]; try rfl)

theorem opFix_keepsInv (str : ByteString) : KeepsInv (I.opFix str) :=
  keepsInv_of_frame fun s x hx => by
    unfold opFix at hx
    split_ifs at hx <;> (rw [mem_supp_single hx]; try rfl)

theorem dseq_keepsInv {ops : List I.Op} (h : ∀ op ∈ ops, KeepsInv op) (s : I.State)
    (hs : CrhInv s.crh) : ∀ x ∈ supp (dseq ops s), CrhInv x.crh :=
  dseq_preserves (fun z : I.State => CrhInv z.crh) ops (fun op hop => h op hop) s hs

theorem round_keepsInv : KeepsInv I.round := by
  intro s hs x hx
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hx⟩ := round_supp hx
  have hA := dseq_keepsInv (fun op hop => by
    obtain ⟨n, -, hn⟩ := List.mem_flatMap.1 hop
    exact nodeOps_keepsInv op hn) s hs a ha
  have hB := dseq_keepsInv (fun op hop => by
    obtain ⟨_, -, hop⟩ := List.mem_flatMap.1 hop
    obtain ⟨n, -, rfl⟩ := List.mem_map.1 hop
    exact opDeliver_keepsInv _ _) a hA b hb
  have hC := dseq_keepsInv (fun op hop => by
    obtain ⟨_, -, hop⟩ := List.mem_flatMap.1 hop
    obtain ⟨n, -, rfl⟩ := List.mem_map.1 hop
    exact opDelivDeal_keepsInv _ _) b hB c hc
  have hD := dseq_keepsInv (fun op hop => by
    obtain ⟨_, -, hop⟩ := List.mem_flatMap.1 hop
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl
    · exact opReveal_keepsInv _
    · exact opDelivEval_keepsInv _ _) c hC d hd
  exact dseq_keepsInv (fun op hop => by
    obtain ⟨_, -, hop⟩ := List.mem_flatMap.1 hop
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl
    · exact opFix_keepsInv _
    · exact opCrhDeliv_keepsInv _ _) d hD x hx

/-! ### The fair network trace -/

variable (I) in
/-- The trace of the scheduler: in every time step, every element runs a round. -/
def fairTrace : ℕ → List (Dist I.State)
  | 0 => [[(I.init, 1)]]
  | k + 1 => (fairTrace k).flatten.map fun e => (I.round e.1).map fun x => (x.1, x.2 * e.2)

theorem fairTrace_sgt : SegmentTrace I.probSem (I.fairTrace) := by
  refine ⟨fun e he => ?_, fun e he => ?_, fun k => ?_⟩
  · simp only [fairTrace, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.mem_singleton] at he
    rw [he]
    norm_num
  · simp only [fairTrace, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.mem_singleton] at he
    rw [he]
    exact .init
  · change ValidTimeStep _ _ ((I.fairTrace k).flatten.map _)
    refine List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun e _ => ?_)
    have := ProbSemantics.reachable_dist_scaling (P := I.probSem) e.2 (round_reach e.1)
    simpa using this

theorem extract_map {α β : Type*} (f : α → β) (l : List α) (i j : ℕ) :
    (l.map f).extract i j = (l.extract i j).map f := by
  simp [List.extract_eq_take_drop, List.map_drop, List.map_take]

/-- After one time step, the subtree of an element is the outcome of a round. -/
theorem fairTrace_subtree_one {k i : ℕ} {e : I.State × ℚ}
    (he : (I.fairTrace k).flatten.extract i (i + 1) = [e]) :
    segmentTraceSubtree I.fairTrace k i 1 = (I.round e.1).map fun x => (x.1, x.2 * e.2) := by
  unfold segmentTraceSubtree
  simp only [segmentTraceConcatRangeStart]
  rw [flatten_extract_concat_range_start]
  change (((I.fairTrace k).flatten.map _).extract i (i + 1)).flatten = _
  rw [extract_map, he]
  simp

/-- The states reached after `t + 1` time steps are outcomes of a round from a reachable state. -/
theorem fairTrace_last {k i t : ℕ} {e : I.State × ℚ}
    (he : (I.fairTrace k).flatten.extract i (i + 1) = [e]) :
    ∀ e' ∈ segmentTraceSubtree I.fairTrace k i (t + 1),
      ∃ y, I.sem.Reachable e.1 y ∧ e'.1 ∈ supp (I.round y) := by
  intro e' he'
  obtain ⟨R, h1, h2, h3⟩ := segment_trace_subtree_split I.fairTrace k i t 1
    (List.lt_length_of_extract_succ_eq_singleton he)
  rw [h3] at he'
  obtain ⟨blk, hblk, he'⟩ := List.mem_flatten.1 he'
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hblk
  rw [fairTrace_subtree_one (h2 r hr)] at he'
  refine ⟨r.2.1, segment_trace_subtree_single_root (t := t) fairTrace_sgt he _ ?_, ?_⟩
  · rw [h1]
    exact List.mem_map_of_mem hr
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he'
    exact List.mem_map.2 ⟨x, hx, rfl⟩

/-- The states of the trace are the initial state or outcomes of a round. -/
theorem fairTrace_elem : ∀ {k : ℕ} {e : I.State × ℚ}, e ∈ (I.fairTrace k).flatten →
    e.1 = I.init ∨ ∃ y, e.1 ∈ supp (I.round y) := by
  intro k e he
  cases k with
  | zero =>
    left
    simp only [fairTrace, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.mem_singleton] at he
    rw [he]
  | succ k =>
    right
    change e ∈ ((I.fairTrace k).flatten.map _).flatten at he
    obtain ⟨blk, hblk, he⟩ := List.mem_flatten.1 he
    obtain ⟨e0, -, rfl⟩ := List.mem_map.1 hblk
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    exact ⟨e0.1, List.mem_map.2 ⟨x, hx, rfl⟩⟩

theorem fairTrace_always {A : I.State → Prop} (hinit : A I.init)
    (hround : ∀ y, ∀ x ∈ supp (I.round y), A x) : Always I.fairTrace A := by
  intro k i e he e' he'
  have h0 : segmentTraceSubtree I.fairTrace k i 0 = [e] := he
  rw [h0, List.mem_singleton] at he'
  refine ⟨by rw [he'], ?_⟩
  rcases fairTrace_elem (List.mem_of_mem_extract (he ▸ List.mem_singleton_self e)) with h | ⟨y, hy⟩
  · rw [h]
    exact hinit
  · exact hround y _ hy

theorem fairTrace_crhInv : ∀ k, ∀ e ∈ (I.fairTrace k).flatten, CrhInv e.1.crh
  | 0, e, he => by
    simp only [fairTrace, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.mem_singleton] at he
    rw [he]
    rfl
  | k + 1, e, he => by
    change e ∈ ((I.fairTrace k).flatten.map _).flatten at he
    obtain ⟨blk, hblk, he⟩ := List.mem_flatten.1 he
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 hblk
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    exact round_keepsInv e0.1 (fairTrace_crhInv k e0 he0) x.1 (List.mem_map.2 ⟨x, hx, rfl⟩)

variable (I) in
/-- Fair network traces exist, for all positive constants: the assumptions of the liveness theorems
are consistent. -/
theorem exists_fairNetworkTrace {bigStep smallStep : ℕ} (hb : 0 < bigStep) (hs : 0 < smallStep) :
    ∃ m, FairNetworkTrace I m bigStep smallStep := by
  obtain ⟨b, rfl⟩ : ∃ b, bigStep = b + 1 := ⟨bigStep - 1, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, smallStep = t + 1 := ⟨smallStep - 1, by omega⟩
  refine ⟨I.fairTrace, fairTrace_sgt, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c n hn1 hn2 k i e he e' he'
    obtain ⟨y, hy, hx⟩ := fairTrace_last he e' he'
    exact lt_of_le_of_lt ((grows_reach hy).count c n) (round_count c ⟨hn1, hn2⟩ hx)
  · intro k i e he e' he' msg hmsg _ _ n hn1 hn2
    obtain ⟨y, hy, hx⟩ := fairTrace_last he e' he'
    exact round_delivery hx msg ((grows_reach hy).sent hmsg) n hn1 hn2
  · refine fairTrace_always (fun _ _ _ _ h => by simp [init, AsksState.init] at h) ?_
    exact fun y x hx => round_asksEval hx
  · refine fairTrace_always (fun _ _ _ _ h => by simp [init, CrhState.init] at h) ?_
    exact fun y x hx => round_crhEval hx
  · intro k i e he e' he' dl hdl _ n hn1 hn2 hact
    obtain ⟨y, hy, hx⟩ := fairTrace_last he e' he'
    have hxr : I.sem.Reachable y e'.1 := reach_supp (round_reach y) _ hx
    exact round_deal hx dl ((grows_reach hy).deals hdl) n hn1 hn2
      ((grows_reach (hy.trans hxr)).act hact)
  · intro k i e he e' he'
    have h0 : segmentTraceSubtree I.fairTrace k i 0 = [e] := he
    rw [h0, List.mem_singleton] at he'
    refine ⟨by rw [he'], ?_⟩
    change e.1.crh.byzCalls.length ≤ 2 ^ 128
    rw [fairTrace_crhInv k e (List.mem_of_mem_extract (he ▸ List.mem_singleton_self e))]
    simp

end MvaImpl
