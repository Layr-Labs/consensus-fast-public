import Consensus.Model.Distributions
import Consensus.Model.Config
import Consensus.Model.Network

/-!
# Collision-resistant hash functions

An ideal functionality for a collision-resistant hash function `H`, mapping arbitrary byte strings
to 256-bit digests. Since `H` is cryptographic, we leave it as a black box.

The state keeps track of the digests fixed so far. Honest nodes and byzantine nodes can request the
evaluation of `H(str)`; the requests of byzantine nodes (`byzCalls`) are the evaluations of `H` by
the adversary, which are recorded so that their number can be bounded. Once `H(str)` has been
requested, if it has not been fixed yet, the adversary chooses its value, under the only constraint
that it differs from all the digests fixed so far: no collision can ever be found. Once `H(str)` is
fixed, the evaluation requests of honest nodes for `str` can be fulfilled (the adversary sees the
whole state, so byzantine requests need no answer).

The functionality gets stuck once all `2^256` digests have been used (`CrhStuck`); liveness
properties assume that this does not happen.
-/

open Semantics

/-- A 256-bit digest. -/
abbrev Digest := Vector UInt8 32

structure CrhState where
  /-- The digests fixed so far. -/
  table : Finmap fun _ : ByteString => Digest
  /-- `(nid, str)`: honest node `nid` has requested the evaluation of `H(str)`. -/
  evalCalls : List (ℕ × ByteString)
  /-- Evaluation requests that have been fulfilled. -/
  evalDelivs : List (ℕ × ByteString)
  /-- `(nid, str)`: byzantine node `nid` has requested the evaluation of `H(str)`. -/
  byzCalls : List (ℕ × ByteString)

namespace CrhState

def init : CrhState := ⟨∅, [], [], []⟩

/-- The value of `H(str)`, if it has been fixed. -/
def evalOf (st : CrhState) (str : ByteString) : Option Digest := st.table.lookup str

def callEval (nid : ℕ) (str : ByteString) (st : CrhState) : CrhState :=
  { st with evalCalls := (nid, str) :: st.evalCalls }

/-- Byzantine node `nid` requests the evaluation of `H(str)`. -/
def byzCall (nid : ℕ) (str : ByteString) (st : CrhState) : CrhState :=
  { st with byzCalls := (nid, str) :: st.byzCalls }

/-- `H(str)` has been requested, by an honest or a byzantine node. -/
def Requested (st : CrhState) (str : ByteString) : Prop :=
  (∃ nid, (nid, str) ∈ st.evalCalls) ∨ ∃ nid, (nid, str) ∈ st.byzCalls

/-- Fix the value of `H(str)` to `h`. -/
def fix (str : ByteString) (h : Digest) (st : CrhState) : CrhState :=
  { st with table := st.table.insert str h }

def delivEval (nid : ℕ) (str : ByteString) (st : CrhState) : CrhState :=
  { st with evalDelivs := (nid, str) :: st.evalDelivs }

theorem evalOf_fix (st : CrhState) (str : ByteString) (h : Digest) (str' : ByteString) :
    (st.fix str h).evalOf str' = if str' = str then some h else st.evalOf str' := by
  simp only [evalOf, fix]
  split_ifs with heq
  · rw [heq, Finmap.lookup_insert]
  · rw [Finmap.lookup_insert_of_ne _ heq]

/-- Node `nid` requests the evaluation of the hashes of `strs` (batched requests, as issued by an
implementation). -/
def callEvalAll (nid : ℕ) (strs : List ByteString) (st : CrhState) : CrhState :=
  strs.foldl (fun st str => st.callEval nid str) st

end CrhState

section CRHSpec

variable [ConsensusParticipant] [ConsensusParticipantIsByz]

/-- `H(str)` may be fixed to `h`: it has not been fixed yet, `h` is not the digest of any other
string, and `H(str)` has been requested. -/
def CrhFixable (st : CrhState) (str : ByteString) (h : Digest) : Prop :=
  st.evalOf str = none ∧ (∀ str', st.evalOf str' ≠ some h) ∧ st.Requested str

/-- The functionality is stuck: every digest has already been used, so no new value can be fixed.
This needs `2^256` evaluations, by which point collision resistance would have long been broken in
practice. Liveness properties assume that the functionality is not stuck. -/
def CrhStuck (st : CrhState) : Prop := ∀ h : Digest, ∃ str, st.evalOf str = some h

inductive CrhStep : CrhState → CrhState → Prop
  | callEval {nid str st} : nid ∈ participants → nodeIsByz nid = false →
      CrhStep st (st.callEval nid str)
  | byzCall {nid str st} : nid ∈ participants → nodeIsByz nid = true →
      CrhStep st (st.byzCall nid str)
  | fix {str h st} : CrhFixable st str h → CrhStep st (st.fix str h)
  | delivEval {nid str st} : (nid, str) ∈ st.evalCalls → st.evalOf str ≠ none →
      CrhStep st (st.delivEval nid str)

def crhSem : Semantics CrhState := ⟨CrhState.init, CrhStep⟩

/-- All steps of the hash functionality, with probability `1`. -/
inductive CrhProbStep : CrhState → Dist CrhState → Prop
  | det {st st'} : CrhStep st st' → CrhProbStep st [(st', 1)]

def crhProbSem : ProbSemantics crhSem where
  transition := CrhProbStep
  transition_valid st d h := by
    cases h with
    | det h => exact (single_transition_valid (sem := crhSem) h).1
  transition_reachable st d h := by
    cases h with
    | det h => exact (single_transition_valid (sem := crhSem) h).2

/-- The local (adversary-controlled) steps of the hash functionality: evaluating the hash function
by byzantine nodes, and fixing digests. -/
inductive CrhProbLStep : CrhState → Dist CrhState → Prop
  | byzCall {nid str st} : nid ∈ participants → nodeIsByz nid = true →
      CrhProbLStep st [(st.byzCall nid str, 1)]
  | fix {str h st} : CrhFixable st str h → CrhProbLStep st [(st.fix str h, 1)]

def crhProbLSem : ProbSemantics crhSem where
  transition := CrhProbLStep
  transition_valid st d h := by
    cases h with
    | byzCall h1 h2 => exact (single_transition_valid (sem := crhSem) (.byzCall h1 h2)).1
    | fix h => exact (single_transition_valid (sem := crhSem) (.fix h)).1
  transition_reachable st d h := by
    cases h with
    | byzCall h1 h2 => exact (single_transition_valid (sem := crhSem) (.byzCall h1 h2)).2
    | fix h => exact (single_transition_valid (sem := crhSem) (.fix h)).2

end CRHSpec

/-! ### Properties of the hash functionality -/

section CRHProps

variable [ConsensusParticipant] [ConsensusParticipantIsByz]

/-- Collision resistance: distinct strings have distinct digests. -/
theorem crh_injective {st : CrhState} (hval : crhSem.ValidState st) :
    ∀ str str' h, st.evalOf str = some h → st.evalOf str' = some h → str = str' := by
  induction hval with
  | init => simp [crhSem, CrhState.init, CrhState.evalOf]
  | step _ hstep ih =>
    cases hstep with
    | fix hfix =>
      obtain ⟨_, hfresh, -⟩ := hfix
      intro str str' h hs hs'
      rw [CrhState.evalOf_fix] at hs hs'
      split_ifs at hs hs' with h1 h2 h2
      · rw [h1, h2]
      · cases hs
        exact absurd hs' (hfresh str')
      · cases hs'
        exact absurd hs (hfresh str)
      · exact ih str str' h hs hs'
    | callEval => exact ih
    | byzCall => exact ih
    | delivEval => exact ih

/-- Once fixed, digests never change. -/
theorem crh_eval_mono {st st' : CrhState} (hreach : crhSem.Reachable st st') :
    ∀ str h, st.evalOf str = some h → st'.evalOf str = some h := by
  induction hreach with
  | refl => exact fun _ _ h => h
  | tail _ hstep ih =>
    intro str h hs
    have := ih str h hs
    cases hstep with
    | fix hfix =>
      rw [CrhState.evalOf_fix, ite_eq_right]
      · exact this
      · rintro rfl
        rw [hfix.1] at this
        cases this
    | callEval => exact this
    | byzCall => exact this
    | delivEval => exact this

/-- Stuckness is stable. Equivalently, if the functionality is not stuck in some state, then it was
not stuck in any earlier state. -/
theorem crh_stuck_mono {st st' : CrhState} (hreach : crhSem.Reachable st st') :
    CrhStuck st → CrhStuck st' := fun hstuck h =>
  let ⟨str, hs⟩ := hstuck h
  ⟨str, crh_eval_mono hreach str h hs⟩

omit [ConsensusParticipant] [ConsensusParticipantIsByz] in
/-- If the functionality is not stuck, then any requested digest not fixed yet can be fixed. -/
theorem crh_fixable_of_not_stuck {st : CrhState} (hns : ¬ CrhStuck st) {str : ByteString}
    (hstr : st.evalOf str = none) (hreq : st.Requested str) : ∃ h, CrhFixable st str h := by
  simp only [CrhStuck, not_forall, not_exists] at hns
  obtain ⟨h, hh⟩ := hns
  exact ⟨h, hstr, hh, hreq⟩

/-- If the functionality is not stuck, then every evaluation request can be fulfilled. -/
theorem crh_eval_deliverable {st : CrhState} (hns : ¬ CrhStuck st) {nid : ℕ} {str : ByteString}
    (hcall : (nid, str) ∈ st.evalCalls) :
    ∃ st', crhSem.Reachable st st' ∧ (nid, str) ∈ st'.evalDelivs := by
  cases hs : st.evalOf str with
  | some h =>
    exact ⟨_, .single (CrhStep.delivEval hcall (by simp [hs])), List.mem_cons_self⟩
  | none =>
    obtain ⟨h, hfix⟩ := crh_fixable_of_not_stuck hns hs (.inl ⟨nid, hcall⟩)
    refine ⟨(st.fix str h).delivEval nid str,
      (Relation.ReflTransGen.single (CrhStep.fix hfix)).tail (CrhStep.delivEval hcall ?_),
      List.mem_cons_self⟩
    simp [CrhState.evalOf_fix]

theorem crh_eval_call_valid {st : CrhState} (hval : crhSem.ValidState st) :
    ∀ nid str, (nid, str) ∈ st.evalCalls → nid ∈ participants ∧ nodeIsByz nid = false := by
  induction hval with
  | init => simp [crhSem, CrhState.init]
  | step _ hstep ih =>
    cases hstep with
    | callEval h1 h2 =>
      intro nid str hc
      rcases List.mem_cons.1 hc with h' | hc
      · cases h'
        exact ⟨h1, h2⟩
      · exact ih nid str hc
    | byzCall => exact ih
    | fix => exact ih
    | delivEval => exact ih

theorem crh_eval_call_mono {st st' : CrhState} (hreach : crhSem.Reachable st st') :
    st.evalCalls ⊆ st'.evalCalls := by
  induction hreach with
  | refl => exact List.Subset.refl _
  | tail _ hstep ih =>
    refine List.Subset.trans ih ?_
    cases hstep with
    | callEval => exact List.subset_cons_self _ _
    | _ => exact List.Subset.refl _

theorem crh_eval_deliv_valid {st : CrhState} (hval : crhSem.ValidState st) :
    ∀ nid str, (nid, str) ∈ st.evalDelivs → (nid, str) ∈ st.evalCalls ∧ st.evalOf str ≠ none := by
  induction hval with
  | init => simp [crhSem, CrhState.init]
  | @step st _ hval hstep ih =>
    cases hstep with
    | callEval =>
      intro nid str hd
      obtain ⟨h1, h2⟩ := ih nid str hd
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩
    | byzCall => exact ih
    | fix =>
      intro nid str hd
      obtain ⟨h1, h2⟩ := ih nid str hd
      refine ⟨h1, ?_⟩
      obtain ⟨h, hh⟩ := Option.ne_none_iff_exists'.1 h2
      rw [crh_eval_mono (Relation.ReflTransGen.single (CrhStep.fix ‹_›)) str h hh]
      simp
    | delivEval h1 h2 =>
      intro nid str hd
      rcases List.mem_cons.1 hd with h' | hd
      · cases h'
        exact ⟨h1, h2⟩
      · exact ih nid str hd

theorem crh_eval_deliv_mono {st st' : CrhState} (hreach : crhSem.Reachable st st') :
    st.evalDelivs ⊆ st'.evalDelivs := by
  induction hreach with
  | refl => exact List.Subset.refl _
  | tail _ hstep ih =>
    refine List.Subset.trans ih ?_
    cases hstep with
    | delivEval => exact List.subset_cons_self _ _
    | _ => exact List.Subset.refl _

theorem CrhState.callEvalAll_reachable {nid : ℕ} (hnid : nid ∈ participants)
    (hhonest : nodeIsByz nid = false) (strs : List ByteString) (st : CrhState) :
    crhSem.Reachable st (st.callEvalAll nid strs) := by
  induction strs generalizing st with
  | nil => exact .refl
  | cons str strs ih =>
    exact (Relation.ReflTransGen.single (CrhStep.callEval hnid hhonest)).trans (ih _)

end CRHProps
