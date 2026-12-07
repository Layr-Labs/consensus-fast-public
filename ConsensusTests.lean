import Consensus
import Consensus.Support.Safety
import Consensus.Support.FairTraceFrom

/-! Organizer sanity checks, independent of the distributed candidate. -/
namespace ConsensusTests
open Semantics Byzantine

instance input : ConsensusInputConfig := ⟨Unit, inferInstance⟩
instance serial : ConsensusValSerial := ⟨fun _ => [], fun _ => some (), fun _ => rfl⟩
instance : ConsensusParticipant := standardParticipant 0
instance : ConsensusCommittee := standardCommittee 0
instance : ConsensusNodeAssump := ⟨fun _ => .honest⟩
instance asks : AsksConfig where
  asksIntMax := 2
  asksIntMax_pos := by decide
  IsReconsQuorum q := 0 ∈ q
  isReconsQuorum_superset h hs := hs h

def parameters : Consensus.Parameters where
  f := 0
  input := input
  serialization := serial
  asks := asks
  randomRange := by decide
  reconstructionWeak q h := ⟨[0], by decide, by simpa [IsReconsQuorum, asks] using h⟩
  quorumReconstruction q h := by
    obtain ⟨r, hr, hsub⟩ := h
    have : r = [0] := by simpa [quorums, standardCommittee] using hr
    subst r
    exact hsub (by simp)

def faults : Consensus.Faults parameters := ⟨inferInstance, rfl⟩

/-- A populated abstract state: the honest party has proposed and validated its input. -/
def ready : MvaState := (MvaState.init.propose 0 ()).addValidVote 0 ()

theorem ready_valid : mvaSem.ValidState ready :=
  .step (.step .init (.propose (by decide) (by simp [mvaSem, MvaState.init]))) (.addValidVote (by decide))

theorem ready_proposed : Consensus.AllProposed ready := by
  intro n hn _
  have : n = 0 := by simpa [participants, standardParticipant] using hn
  subst n
  exact ⟨(), by simp [ready, MvaState.addValidVote, MvaState.propose]⟩

theorem ready_not_returned : ¬ Consensus.AllReturned ready := by
  intro h
  have := h 0 (by decide) rfl
  simp [ready, MvaState.addValidVote, MvaState.propose, MvaState.init] at this

/-- With one honest party and one input value, input propagation holds on every
abstract continuation of `ready`, without requiring the protocol to return. -/
theorem ready_spread {s s' : MvaState} (hs' : mvaSem.Reachable ready s') :
    Consensus.ValidationSpread s s' := by
  intro h n v _ _ hn _ _
  have : n = 0 := by simpa [participants, standardParticipant] using hn
  subst n
  cases v
  exact mva_vote_mono hs' (by simp [ready, MvaState.addValidVote])

def seed (I : MvaImpl) : I.State := I.doAddValidVote 0 () (I.doPropose 0 () I.init)

theorem seed_valid (I : MvaImpl) : I.sem.ValidState (seed I) :=
  .step (.step .init (.propose (by decide) rfl)) (.addValidVote (by decide) rfl)

theorem seed_refines {I : MvaImpl} (R : MvaRefinement I) : R.refine (seed I) ready := by
  apply R.refine_add_valid_vote _ _ _ _ (.step .init (.propose (by decide) rfl))
    (.step .init (.propose (by decide) (by simp [mvaSem, MvaState.init]))) _ (by decide) rfl
  simpa [mvaSem, MvaImpl.sem, MvaState.init] using R.refine_propose 0 () I.init MvaState.init .init .init
    R.refine_init (by decide) rfl

/-- A concrete fair execution exists after honest inputs and validation have been supplied. -/
theorem seeded_fair (I : MvaImpl) :
    FairNetworkTrace I (I.fairTraceFrom (seed I)) 1 1 :=
  I.fairNetworkTrace_from (seed_valid I) rfl rfl rfl (by decide) (by decide)

/-- Every refinable protocol has a related fair, input-ready execution satisfying
validation propagation. This checks the conjunction of the environment premises. -/
theorem input_execution {I : MvaImpl} (R : MvaRefinement I) :
    ∃ m mM, m 0 = [[(seed I, 1)]] ∧ FairNetworkTrace I m 1 1 ∧ SegmentTrace mvaProbSem mM ∧
      SgtRefinement m mM R.refine ∧
      Always mM Consensus.AllProposed ∧ BoundedEventual mM Consensus.ValidationSpread 0 := by
  let m := I.fairTraceFrom (seed I)
  have hf := seeded_fair I
  obtain ⟨mM, hm, hr⟩ := sgt_lift_initial hf.sgt
    (fun a b => R.refine a b ∧ mvaSem.Reachable ready b)
    (by
      intro e he
      have : e = (seed I, 1) := by simpa [MvaImpl.fairTraceFrom] using he
      subst e
      exact ⟨ready, ready_valid, seed_refines R, .refl⟩)
    (by
      rintro a b da ha hb ⟨hr, hready⟩ ht
      obtain ⟨db, hd, hdb⟩ := R.prob_sim ha hb hr ht
      refine ⟨db, hd, forall₂_imp_mem hdb fun x _ y hy hxy => ?_⟩
      exact ⟨⟨hxy.1, hready.trans (ProbSemantics.reachable_dist_single_root hd y hy)⟩, hxy.2⟩)
  have reaches : ∀ k e, e ∈ (mM k).flatten → mvaSem.Reachable ready e.1 := by
    intro k e he
    obtain ⟨a, _, ha⟩ := forall₂_mem_right (forall₂_flatten (hr k)) he
    exact ha.1.1.2
  refine ⟨m, mM, rfl, hf, hm, sgt_refinement_imp hr (fun _ _ h => h.1.1), ?_, ?_⟩
  · intro k i e he e' he'
    change e' ∈ (mM k).flatten.extract i (i + 1) at he'
    rw [he, List.mem_singleton] at he'
    subst e'
    refine ⟨rfl, fun n hn hh => ?_⟩
    obtain ⟨v, hv⟩ := ready_proposed n hn hh
    exact ⟨v, mva_proposal_mono (reaches k e (List.mem_of_mem_extract (he ▸ List.mem_singleton_self e))) hv⟩
  · intro k i e he e' he'
    change e' ∈ (mM k).flatten.extract i (i + 1) at he'
    exact ready_spread (reaches k e' (List.mem_of_mem_extract he'))

private theorem preserves {S : Type*} {sem : Semantics S} (P : ProbSemantics sem)
    (A : S → Prop) (ht : ∀ s d, A s → P.transition s d → ∀ e ∈ d, A e.1)
    {d d' : Dist S} (hval : ∀ e ∈ d, A e.1) (h : P.Reachable d d') : ∀ e ∈ d', A e.1 := by
  induction h with
  | refl => exact hval
  | tail _ hs ih =>
    cases hs with
    | @split d1 d2 s l h _ _ =>
      subst h
      have hs := ih s (by simp)
      simp only [List.mem_append, List.mem_cons, List.mem_map] at ih ⊢
      rintro e (he | ⟨x, _, rfl⟩ | he)
      · exact ih e (Or.inl he)
      · exact hs
      · exact ih e (Or.inr (Or.inr he))
    | @action d1 d2 s s' h hstep =>
      subst h
      have hs := ht _ _ (ih s (by simp)) hstep
      simp only [List.mem_append, List.mem_cons, List.mem_map] at ih ⊢
      rintro e (he | ⟨x, hx, rfl⟩ | he)
      · exact ih e (Or.inl he)
      · exact hs x hx
      · exact ih e (Or.inr (Or.inr he))
    | perm hp => exact fun e he => ih e (hp.mem_iff.2 he)

/-- Refinement cannot invent a return on an execution of a never-returning protocol. -/
def noReturnsRefinement {I : MvaImpl} (R : MvaRefinement I)
    (hnever : ∀ n s, I.tryReturn n s = none) : MvaRefinement I where
  refine a b := R.refine a b ∧ b.returns = []
  refine_init := ⟨R.refine_init, rfl⟩
  refine_add_valid_vote n v a b ha hb hr hn hh :=
    ⟨R.refine_add_valid_vote n v a b ha hb hr.1 hn hh, hr.2⟩
  refine_propose n v a b ha hb hr hn hh := by
    refine ⟨R.refine_propose n v a b ha hb hr.1 hn hh, ?_⟩
    split_ifs <;> exact hr.2
  refine_local a b d ha hb hr ht := by
    obtain ⟨db, hd, hdb⟩ := R.refine_local a b d ha hb hr.1 ht
    have hp : ∀ e ∈ db, e.1.returns = [] :=
      preserves mvaProbLSem (fun b => b.returns = [])
        (by intro s d h ht; cases ht <;> simpa [MvaState.setValue, MvaState.propose] using h)
        (by intro e he; simpa using (List.mem_singleton.1 he ▸ hr.2)) hd
    exact ⟨db, hd, forall₂_imp_mem hdb (fun x _ y hy hxy => ⟨⟨hxy.1, hp y hy⟩, hxy.2⟩)⟩
  refine_try_return n v a b ha hb hr hn hh hret := by
    rw [hnever] at hret
    cases hret

/-- A never-returning implementation fails the fixed termination requirement for
EVERY refinement witness, even though it can satisfy agreement vacuously. -/
theorem never_return_fails {I : MvaImpl} (R : MvaRefinement I)
    (hnever : ∀ n s, I.tryReturn n s = none) : ¬ Consensus.Termination I R := by
  let R' := noReturnsRefinement R hnever
  obtain ⟨m, mM, h0, hf, hm, hr, hp, hv⟩ := input_execution R'
  intro ht
  obtain ⟨t, hterm⟩ := ht m 1 1 hf mM hm
    (sgt_refinement_imp hr (fun _ _ h => h.1)) 0 hv (1/2) (by norm_num)
  have hi := hr 0
  rw [h0] at hi
  obtain ⟨root, hroot⟩ : ∃ root : MvaState, mM 0 = [[(root, 1)]] := by
    obtain ⟨l, tail, hinner, hnil, heq⟩ := List.forall₂_cons_left_iff.mp hi
    have hnil' : tail = [] := List.forall₂_nil_left_iff.mp hnil
    obtain ⟨e, rest, hpair, hnil, heq'⟩ := List.forall₂_cons_left_iff.mp hinner
    have hnil'' : rest = [] := List.forall₂_nil_left_iff.mp hnil
    refine ⟨e.1, ?_⟩
    rw [heq, hnil', heq', hnil'']
    congr 3
    exact Prod.ext rfl hpair.2.symm
  have he : (mM 0).flatten.extract 0 (0 + 1) = [(root, 1)] := by simp [hroot]
  have proposed : Consensus.AllProposed root :=
    (hp 0 0 (root, 1) he (root, 1) (by change (root, (1 : ℚ)) ∈ (mM 0).flatten.extract 0 1; rw [he]; simp)).2
  obtain ⟨d, hd, hall, hmass⟩ := hterm 0 0 (root, 1) he
  have hempty : d = [] := by
    apply List.eq_nil_iff_forall_not_mem.2
    intro e he
    have hout := hall e he proposed 0 (by decide) rfl
    have hmem : e ∈ (mM (0 + t)).flatten := List.mem_of_mem_extract (hd.subset he)
    obtain ⟨a, _, hrel⟩ := forall₂_mem_right (forall₂_flatten (hr (0 + t))) hmem
    have hn : e.1.returns = [] := hrel.1.2
    rw [hn] at hout
    cases hout
  norm_num [hempty] at hmass

namespace F1

/-! A second example with `f = 1`: four participants, participant 3 Byzantine, Boolean
values, and both values proposed by honest participants. The instances below are local to
this namespace and take priority over the global instances above, which stay in scope. -/

local instance (priority := high) input : ConsensusInputConfig := ⟨Bool, inferInstance⟩
local instance (priority := high) part : ConsensusParticipant := standardParticipant 1
local instance (priority := high) committee : ConsensusCommittee := standardCommittee 1
local instance (priority := high) assump : ConsensusNodeAssump :=
  ⟨fun n => if n = 3 then .byzantine else .honest⟩
local instance (priority := high) asks : AsksConfig where
  asksIntMax := 2
  asksIntMax_pos := by decide
  IsReconsQuorum := IsWeakQuorum
  isReconsQuorum_superset := is_weak_quorum_superset

local instance (priority := high) serial : ConsensusValSerial :=
  ⟨fun v => cond v [1] [], fun s => some (!s.isEmpty), fun v => by cases v <;> rfl⟩

-- Guards: the instances that Lean selects here are the local ones.
example : (ConsensusVal : Type) = Bool := rfl
example : participants = [0, 1, 2, 3] := by decide
theorem honest0 : nodeIsByz 0 = false := by decide
theorem honest1 : nodeIsByz 1 = false := by decide
theorem honest2 : nodeIsByz 2 = false := by decide
theorem byz3 : nodeIsByz 3 = true := by decide

/-- A quorum of the standard committee is a weak quorum. Copy of `ConsensusSim.quorumWeak`. -/
theorem quorum_weak (f : ℕ) (q : List ℕ) :
    @IsQuorum (standardCommittee f) q → @IsWeakQuorum (standardCommittee f) q := by
  let _ := standardParticipant f
  let _ := standardCommittee f
  rintro ⟨s, hs, hsub⟩
  apply is_weak_quorum_superset (voters := s) _ hsub
  apply (byzantine_weak_quorum_iff f s (quorum_valid f hs) (quorum_nodup f hs)).2
  rw [quorum_len f hs]
  omega

def parameters : Consensus.Parameters where
  f := 1
  input := input
  serialization := serial
  asks := asks
  randomRange := by decide
  reconstructionWeak := fun _ h => h
  quorumReconstruction := quorum_weak 1

def faults : Consensus.Faults parameters := ⟨assump, rfl⟩

/-- As long as no value is agreed, local MVA steps make ANY value the agreed one, whatever
the honest participants proposed: the Byzantine participant proposes the value, then it is
set. A refinement may insert local steps (`refine_local`). So with `f ≥ 1` the condition
"the returned value was proposed" does not exclude any value in the specification. -/
theorem any_value_can_be_chosen (st : MvaState) (h : st.value = none) (v : ConsensusVal) :
    mvaProbLSem.Reachable [(st, 1)] [((st.propose 3 v).setValue v, 1)] :=
  (single_reach mvaProbLSem (.byzPropose (nid := 3) (v := v) (st := st) (by decide) byz3)).trans
    (single_reach mvaProbLSem (.setValue h (by simp [MvaState.propose])))

/-- The honest participants are 0, 1 and 2. -/
theorem honest_cases {n : ℕ} (hn : n ∈ participants) (hh : nodeIsByz n = false) :
    n = 0 ∨ n = 1 ∨ n = 2 := by
  have h4 : n < 3 * 1 + 1 := List.mem_range.1 hn
  have h3 : n ≠ 3 := fun h => by rw [h, byz3] at hh; cases hh
  omega

/-- One honest participant proposes `v` and validates both values. -/
def supplyM (n : ℕ) (v : ConsensusVal) (st : MvaState) : MvaState :=
  ((st.propose n v).addValidVote n true).addValidVote n false

/-- A populated abstract state: the honest participants 0, 1 and 2 have proposed `true`,
`false` and `true`, and each of them has validated both values. -/
def ready : MvaState := supplyM 2 true (supplyM 1 false (supplyM 0 true MvaState.init))

-- Two different values are in play, both proposed by honest participants.
example : (0, true) ∈ ready.proposals ∧ (1, false) ∈ ready.proposals := by decide

theorem ready_proposed : Consensus.AllProposed ready := by
  intro n hn hh
  rcases honest_cases hn hh with rfl | rfl | rfl
  · exact ⟨true, by decide⟩
  · exact ⟨false, by decide⟩
  · exact ⟨true, by decide⟩

theorem ready_not_returned : ¬ Consensus.AllReturned ready := by
  intro h
  have := h 0 (by decide) honest0
  simp [ready, supplyM, MvaState.addValidVote, MvaState.propose, MvaState.init] at this

theorem ready_votes {n : ℕ} (hn : n ∈ participants) (hh : nodeIsByz n = false)
    (v : ConsensusVal) : (n, v) ∈ ready.validVotes := by
  rcases honest_cases hn hh with rfl | rfl | rfl <;> cases v <;> decide

/-- Every honest participant has validated both values in `ready`, so input propagation
holds on every abstract continuation of `ready`, without requiring the protocol to return. -/
theorem ready_spread {s s' : MvaState} (hs' : mvaSem.Reachable ready s') :
    Consensus.ValidationSpread s s' := by
  intro h n v _ _ hn hh _
  exact mva_vote_mono hs' (ready_votes hn hh v)

/-- The concrete counterpart of `supplyM`. -/
def supply (I : MvaImpl) (n : ℕ) (v : ConsensusVal) (st : I.State) : I.State :=
  I.doAddValidVote n false (I.doAddValidVote n true (I.doPropose n v st))

def seed (I : MvaImpl) : I.State := supply I 2 true (supply I 1 false (supply I 0 true I.init))

/-- Supplying the input of one honest participant keeps both states reachable and related. -/
theorem supply_related {I : MvaImpl} (R : MvaRefinement I) {n : ℕ} (v : ConsensusVal)
    {a : I.State} {b : MvaState} (hn : n ∈ participants) (hh : nodeIsByz n = false)
    (hnew : n ∉ b.proposals.map Prod.fst)
    (h : I.sem.ValidState a ∧ mvaSem.ValidState b ∧ R.refine a b) :
    I.sem.ValidState (supply I n v a) ∧ mvaSem.ValidState (supplyM n v b) ∧
      R.refine (supply I n v a) (supplyM n v b) := by
  obtain ⟨ha, hb, hr⟩ := h
  have ha1 : I.sem.ValidState (I.doPropose n v a) := .step ha (.propose hn hh)
  have hb1 : mvaSem.ValidState (b.propose n v) := .step hb (.propose hn fun _ => hnew)
  have hr1 : R.refine (I.doPropose n v a) (b.propose n v) := by
    simpa [hnew] using R.refine_propose n v a b ha hb hr hn hh
  have ha2 : I.sem.ValidState (I.doAddValidVote n true (I.doPropose n v a)) :=
    .step ha1 (.addValidVote hn hh)
  have hb2 : mvaSem.ValidState ((b.propose n v).addValidVote n true) :=
    .step hb1 (.addValidVote hn)
  have hr2 := R.refine_add_valid_vote n true _ _ ha1 hb1 hr1 hn hh
  exact ⟨.step ha2 (.addValidVote hn hh), .step hb2 (.addValidVote hn),
    R.refine_add_valid_vote n false _ _ ha2 hb2 hr2 hn hh⟩

/-- The seed is reachable, `ready` is reachable, and every refinement relates the two. -/
theorem seed_ready {I : MvaImpl} (R : MvaRefinement I) :
    I.sem.ValidState (seed I) ∧ mvaSem.ValidState ready ∧ R.refine (seed I) ready :=
  supply_related R true (by decide) honest2 (by decide)
    (supply_related R false (by decide) honest1 (by decide)
      (supply_related R true (by decide) honest0 (by decide) ⟨.init, .init, R.refine_init⟩))

/-- A concrete fair execution exists after honest inputs and validation have been supplied. -/
theorem seeded_fair {I : MvaImpl} (R : MvaRefinement I) :
    FairNetworkTrace I (I.fairTraceFrom (seed I)) 1 1 :=
  I.fairNetworkTrace_from (seed_ready R).1 rfl rfl rfl (by decide) (by decide)

/-- Every refinable protocol has a related fair, input-ready execution on which validation
propagation holds for every delay. This checks the conjunction of the environment premises
with a Byzantine participant and two proposed values. -/
theorem input_execution {I : MvaImpl} (R : MvaRefinement I) :
    ∃ m mM, m 0 = [[(seed I, 1)]] ∧ FairNetworkTrace I m 1 1 ∧ SegmentTrace mvaProbSem mM ∧
      SgtRefinement m mM R.refine ∧
      Always mM Consensus.AllProposed ∧ ∀ d, BoundedEventual mM Consensus.ValidationSpread d := by
  let m := I.fairTraceFrom (seed I)
  have hf := seeded_fair R
  obtain ⟨mM, hm, hr⟩ := sgt_lift_initial hf.sgt
    (fun a b => R.refine a b ∧ mvaSem.Reachable ready b)
    (by
      intro e he
      have : e = (seed I, 1) := by simpa [MvaImpl.fairTraceFrom] using he
      subst e
      exact ⟨ready, (seed_ready R).2.1, (seed_ready R).2.2, .refl⟩)
    (by
      rintro a b da ha hb ⟨hr, hready⟩ ht
      obtain ⟨db, hd, hdb⟩ := R.prob_sim ha hb hr ht
      refine ⟨db, hd, forall₂_imp_mem hdb fun x _ y hy hxy => ?_⟩
      exact ⟨⟨hxy.1, hready.trans (ProbSemantics.reachable_dist_single_root hd y hy)⟩, hxy.2⟩)
  have reaches : ∀ k e, e ∈ (mM k).flatten → mvaSem.Reachable ready e.1 := by
    intro k e he
    obtain ⟨a, _, ha⟩ := forall₂_mem_right (forall₂_flatten (hr k)) he
    exact ha.1.1.2
  refine ⟨m, mM, rfl, hf, hm, sgt_refinement_imp hr (fun _ _ h => h.1.1), ?_, ?_⟩
  · intro k i e he e' he'
    change e' ∈ (mM k).flatten.extract i (i + 1) at he'
    rw [he, List.mem_singleton] at he'
    subst e'
    refine ⟨rfl, fun n hn hh => ?_⟩
    obtain ⟨v, hv⟩ := ready_proposed n hn hh
    exact ⟨v, mva_proposal_mono
      (reaches k e (List.mem_of_mem_extract (he ▸ List.mem_singleton_self e))) hv⟩
  · intro d k i e he e' he'
    have hmem : e' ∈ (mM (k + d)).flatten := List.mem_of_mem_extract he'
    exact ready_spread (reaches (k + d) e' hmem)

/-- Refinement cannot invent a return on an execution of a never-returning protocol. -/
def noReturnsRefinement {I : MvaImpl} (R : MvaRefinement I)
    (hnever : ∀ n s, I.tryReturn n s = none) : MvaRefinement I where
  refine a b := R.refine a b ∧ b.returns = []
  refine_init := ⟨R.refine_init, rfl⟩
  refine_add_valid_vote n v a b ha hb hr hn hh :=
    ⟨R.refine_add_valid_vote n v a b ha hb hr.1 hn hh, hr.2⟩
  refine_propose n v a b ha hb hr hn hh := by
    refine ⟨R.refine_propose n v a b ha hb hr.1 hn hh, ?_⟩
    split_ifs <;> exact hr.2
  refine_local a b d ha hb hr ht := by
    obtain ⟨db, hd, hdb⟩ := R.refine_local a b d ha hb hr.1 ht
    have hp : ∀ e ∈ db, e.1.returns = [] :=
      preserves mvaProbLSem (fun b => b.returns = [])
        (by intro s d h ht; cases ht <;> simpa [MvaState.setValue, MvaState.propose] using h)
        (by intro e he; simpa using (List.mem_singleton.1 he ▸ hr.2)) hd
    exact ⟨db, hd, forall₂_imp_mem hdb (fun x _ y hy hxy => ⟨⟨hxy.1, hp y hy⟩, hxy.2⟩)⟩
  refine_try_return n v a b ha hb hr hn hh hret := by
    rw [hnever] at hret
    cases hret

/-- A never-returning implementation fails the fixed termination requirement for
EVERY refinement witness, also with a Byzantine participant and two proposed values. -/
theorem never_return_fails {I : MvaImpl} (R : MvaRefinement I)
    (hnever : ∀ n s, I.tryReturn n s = none) : ¬ Consensus.Termination I R := by
  let R' := noReturnsRefinement R hnever
  obtain ⟨m, mM, h0, hf, hm, hr, hp, hv⟩ := input_execution R'
  intro ht
  obtain ⟨t, hterm⟩ := ht m 1 1 hf mM hm
    (sgt_refinement_imp hr (fun _ _ h => h.1)) 0 (hv 0) (1/2) (by norm_num)
  have hi := hr 0
  rw [h0] at hi
  obtain ⟨root, hroot⟩ : ∃ root : MvaState, mM 0 = [[(root, 1)]] := by
    obtain ⟨l, tail, hinner, hnil, heq⟩ := List.forall₂_cons_left_iff.mp hi
    have hnil' : tail = [] := List.forall₂_nil_left_iff.mp hnil
    obtain ⟨e, rest, hpair, hnil, heq'⟩ := List.forall₂_cons_left_iff.mp hinner
    have hnil'' : rest = [] := List.forall₂_nil_left_iff.mp hnil
    refine ⟨e.1, ?_⟩
    rw [heq, hnil', heq', hnil'']
    congr 3
    exact Prod.ext rfl hpair.2.symm
  have he : (mM 0).flatten.extract 0 (0 + 1) = [(root, 1)] := by simp [hroot]
  have proposed : Consensus.AllProposed root :=
    (hp 0 0 (root, 1) he (root, 1)
      (by change (root, (1 : ℚ)) ∈ (mM 0).flatten.extract 0 1; rw [he]; simp)).2
  obtain ⟨d, hd, hall, hmass⟩ := hterm 0 0 (root, 1) he
  have hempty : d = [] := by
    apply List.eq_nil_iff_forall_not_mem.2
    intro e he
    have hout := hall e he proposed 0 (by decide) honest0
    have hmem : e ∈ (mM (0 + t)).flatten := List.mem_of_mem_extract (hd.subset he)
    obtain ⟨a, _, hrel⟩ := forall₂_mem_right (forall₂_flatten (hr (0 + t))) hmem
    have hn : e.1.returns = [] := hrel.1.2
    rw [hn] at hout
    cases hout
  norm_num [hempty] at hmass

/-- A protocol that exchanges no message. Its state is its own proposal, and `ret` says
what it returns. -/
def toy (ret : ℕ → Option ConsensusVal → Option ConsensusVal) : MvaImpl where
  NodeState := Option ConsensusVal
  nodeInit _ := none
  addValidVote _ _ s := s
  propose _ v _ := some v
  handleMsg _ _ s := s
  localStep _ s := [(s, 1)]
  localStep_valid _ s := dist_prob_valid_single s
  send _ s := (s, [])
  asksActivate _ s := (s, [])
  asksDeal _ s := (s, [])
  asksReconstruct _ s := (s, [])
  asksCallEval _ s := (s, [])
  crhCallEval _ s := (s, [])
  asksHandleDelivDeal _ _ s := s
  asksHandleDelivEval _ _ _ s := s
  crhHandleDelivEval _ _ _ s := s
  tryReturn := ret
  markReturned _ s := s

/-- Never returns. -/
def silent : MvaImpl := toy fun _ _ => none

/-- Returns its own proposal at once. -/
def echo : MvaImpl := toy fun _ s => s

/-- Returns `true` at once, whatever was proposed or validated. -/
def stubborn : MvaImpl := toy fun _ _ => some true

/-- With two values agreement is a real requirement: returning one's own proposal violates it. -/
theorem echo_disagrees : ¬ Consensus.Agreement echo := by
  intro h
  have hv : echo.sem.ValidState (echo.doPropose 1 false (echo.doPropose 0 true echo.init)) :=
    .step (.step .init (.propose (by decide) honest0)) (.propose (by decide) honest1)
  have := h _ _ hv .refl 0 1 true false (by decide) honest0 (by decide) honest1
    (by simp [MvaImpl.node_doPropose, echo, toy]) (by simp [MvaImpl.node_doPropose, echo, toy])
  cases this

/-- So `echo` has no refinement witness: every refinement implies agreement. -/
theorem echo_has_no_refinement : MvaRefinement echo → False :=
  fun R => echo_disagrees R.agreement

/-- `stubborn` satisfies agreement: every return is `true`. -/
theorem stubborn_agrees : Consensus.Agreement stubborn := by
  intro st st' _ _ n n' v v' _ _ _ _ h h'
  exact Option.some.inj (h.symm.trans h')

/-- Agreement is not enough. `stubborn` agrees and returns at once. It returns in the
initial state, where no value is agreed, so it has no refinement witness. -/
theorem stubborn_has_no_refinement : MvaRefinement stubborn → False := by
  intro R
  have h := (R.refine_try_return 0 true stubborn.init MvaState.init .init .init R.refine_init
    (by decide) honest0 rfl).1
  simp [MvaState.init] at h

/-- The never-returning protocol has a refinement: the relation that relates every pair of
states. -/
def silentRefinement : MvaRefinement silent where
  refine _ _ := True
  refine_init := trivial
  refine_add_valid_vote _ _ _ _ _ _ _ _ _ := trivial
  refine_propose _ _ _ _ _ _ _ _ _ := trivial
  refine_local _ b D _ _ _ hD := by
    refine ⟨D.map fun e => (b, e.2), ?_, ?_⟩
    · refine (ProbSemantics.reachable_single_iff mvaProbLSem
        (by intro s d h; cases h <;> exact ⟨_, rfl⟩) _ _).2
        ⟨dist_prob_valid_map_fst (fun _ => b) (silent.localProbStep_valid hD), fun e he => ?_⟩
      obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
      exact .refl
    · exact List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun _ _ => ⟨trivial, rfl⟩)
  refine_try_return _ _ _ _ _ _ _ _ _ hret := by cases hret

/-- A protocol, a refinement, a fair trace and a related MVA trace satisfy every premise of
`Consensus.Termination` together, with a Byzantine participant and two proposed values. On
this trace all honest participants have proposed at every point. -/
theorem premises_satisfiable :
    ∃ (I : MvaImpl) (R : MvaRefinement I) (m : ℕ → List (Dist I.State))
      (mM : ℕ → List (Dist MvaState)),
      FairNetworkTrace I m 1 1 ∧ SegmentTrace mvaProbSem mM ∧ SgtRefinement m mM R.refine ∧
      Always mM Consensus.AllProposed ∧ ∀ d, BoundedEventual mM Consensus.ValidationSpread d := by
  obtain ⟨m, mM, -, hf, hm, hr, hp, hv⟩ := input_execution silentRefinement
  exact ⟨silent, silentRefinement, m, mM, hf, hm, hr, hp, hv⟩

/-- The never-returning protocol is safe and refinable; only termination rejects it. -/
theorem silent_safe_not_live :
    Consensus.Agreement silent ∧ Consensus.Validity silent silentRefinement ∧
      ¬ Consensus.Termination silent silentRefinement :=
  ⟨silentRefinement.agreement, silentRefinement.validity,
    never_return_fails silentRefinement fun _ _ => rfl⟩

/-- The instance is one that `Consensus.Certificate` quantifies over: a submission that
never returns at these parameters has no certificate. -/
theorem no_certificate_of_never_return (submission : Consensus.Submission)
    (hnever : ∀ n s, @MvaImpl.tryReturn parameters.input (submission parameters) n s = none) :
    ¬ Consensus.Certificate submission := by
  intro h
  obtain ⟨R, -, -, hterm⟩ := h parameters faults
  exact never_return_fails R hnever hterm

end F1

end ConsensusTests
