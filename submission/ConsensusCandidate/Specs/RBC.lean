import Consensus.Model.Distributions
import Consensus.Model.Config
import Consensus.Model.Network

/-!
# Reliable broadcast

A generalization of `specs/das/ReliableBroadcastSpec.v`. Since we do not verify the implementation
of reliable broadcast, we leave it as a black box (an ideal functionality).

Every node may start any number of broadcast instances. An instance is identified by an `RbcId`:
its sender and an arbitrary byte string. The sender of an instance broadcasts (at most) one value,
and every honest node that has activated the instance can then deliver that value. Hence all honest
nodes deliver the same value (agreement), and if the sender is honest, the value it broadcast
(validity). An honest node only participates in an instance (broadcasts in it, or delivers its
value) after explicitly activating it.

Differences from the Rocq development (besides the generalization of the identifiers):
* The broadcast values are byte strings instead of a configurable type.
* The `activate` operation is new.
* Byzantine senders broadcast through a separate, adversarial step (`broadcastByz`).
* The `rbc_impl` record is not ported, since the functionality is treated as a black box.
-/

open Semantics

/-- A broadcast instance is identified by its sender and an arbitrary byte string. -/
abbrev RbcId := ℕ × ByteString

structure RbcState where
  /-- `(nid, i)`: honest node `nid` has activated (decided to participate in) instance `i`. -/
  activations : List (ℕ × RbcId)
  /-- The values broadcast so far, by instance. -/
  inputs : Finmap fun _ : RbcId => ByteString
  /-- `(nid, i)`: honest node `nid` has delivered the value of instance `i`. -/
  delivs : List (ℕ × RbcId)

namespace RbcState

def init : RbcState := ⟨[], ∅, []⟩

/-- Node `nid` activates instance `i`: it will participate in it. -/
def activate (nid : ℕ) (i : RbcId) (st : RbcState) : RbcState :=
  { st with activations := (nid, i) :: st.activations }

/-- The sender of instance `i` broadcasts `v`. -/
def broadcast (i : RbcId) (v : ByteString) (st : RbcState) : RbcState :=
  { st with inputs := st.inputs.insert i v }

def deliver (nid : ℕ) (i : RbcId) (st : RbcState) : RbcState :=
  { st with delivs := (nid, i) :: st.delivs }

/-- The value broadcast in instance `i`, if any. -/
def valueOf (st : RbcState) (i : RbcId) : Option ByteString := st.inputs.lookup i

theorem valueOf_broadcast (st : RbcState) (i : RbcId) (v : ByteString) (i' : RbcId) :
    (st.broadcast i v).valueOf i' = if i' = i then some v else st.valueOf i' := by
  simp only [valueOf, broadcast]
  split_ifs with h
  · rw [h, Finmap.lookup_insert]
  · rw [Finmap.lookup_insert_of_ne _ h]

/-! Batched requests of node `nid`, as issued by an implementation. Requests whose precondition does
not hold are dropped. -/

/-- Node `nid` activates the instances `is`. -/
def activateAll (nid : ℕ) (is : List RbcId) (st : RbcState) : RbcState :=
  is.foldl (fun st i => st.activate nid i) st

/-- Node `nid` broadcasts, for each `(tag, v)` in `bs`, the value `v` in instance `(nid, tag)`, if
it has activated the instance and has not broadcast in it yet. -/
def broadcastAll (nid : ℕ) (bs : List (ByteString × ByteString)) (st : RbcState) : RbcState :=
  bs.foldl (fun st b =>
    if (nid, (nid, b.1)) ∈ st.activations ∧ st.valueOf (nid, b.1) = none then
      st.broadcast (nid, b.1) b.2
    else st) st

end RbcState

section RBCSpec

variable [ConsensusParticipant] [ConsensusParticipantIsByz]

/-- The steps of reliable broadcast. An honest node only takes part in (broadcasts in, or delivers
the value of) an instance after activating it. -/
inductive RbcStep : RbcState → RbcState → Prop
  | activate {nid i st} : nid ∈ participants → nodeIsByz nid = false →
      RbcStep st (st.activate nid i)
  | broadcast {nid tag v st} : nid ∈ participants → nodeIsByz nid = false →
      (nid, (nid, tag)) ∈ st.activations → st.valueOf (nid, tag) = none →
      RbcStep st (st.broadcast (nid, tag) v)
  | broadcastByz {nid tag v st} : nid ∈ participants → nodeIsByz nid = true →
      st.valueOf (nid, tag) = none → RbcStep st (st.broadcast (nid, tag) v)
  | deliver {nid i st} : nid ∈ participants → nodeIsByz nid = false →
      (nid, i) ∈ st.activations → st.valueOf i ≠ none → RbcStep st (st.deliver nid i)

def rbcSem : Semantics RbcState := ⟨RbcState.init, RbcStep⟩

/-- All steps of reliable broadcast, with probability `1`. -/
inductive RbcProbStep : RbcState → Dist RbcState → Prop
  | det {st st'} : RbcStep st st' → RbcProbStep st [(st', 1)]

def rbcProbSem : ProbSemantics rbcSem where
  transition := RbcProbStep
  transition_valid st d h := by
    cases h with
    | det h => exact (single_transition_valid (sem := rbcSem) h).1
  transition_reachable st d h := by
    cases h with
    | det h => exact (single_transition_valid (sem := rbcSem) h).2

/-- The local (adversary-controlled) steps of reliable broadcast: broadcasts of byzantine
senders. -/
inductive RbcProbLStep : RbcState → Dist RbcState → Prop
  | broadcastByz {nid tag v st} : nid ∈ participants → nodeIsByz nid = true →
      st.valueOf (nid, tag) = none → RbcProbLStep st [(st.broadcast (nid, tag) v, 1)]

def rbcProbLSem : ProbSemantics rbcSem where
  transition := RbcProbLStep
  transition_valid st d h := by
    cases h with
    | broadcastByz h1 h2 h3 =>
      exact (single_transition_valid (sem := rbcSem) (.broadcastByz h1 h2 h3)).1
  transition_reachable st d h := by
    cases h with
    | broadcastByz h1 h2 h3 =>
      exact (single_transition_valid (sem := rbcSem) (.broadcastByz h1 h2 h3)).2

end RBCSpec

/-! ### Properties of reliable broadcast -/

section RBCProps

variable [ConsensusParticipant] [ConsensusParticipantIsByz]

theorem rbc_activation_valid {st : RbcState} (hval : rbcSem.ValidState st) :
    ∀ nid i, (nid, i) ∈ st.activations → nid ∈ participants ∧ nodeIsByz nid = false := by
  induction hval with
  | init => simp [rbcSem, RbcState.init]
  | step _ hstep ih =>
    cases hstep with
    | activate h1 h2 =>
      intro nid i ha
      rcases List.mem_cons.1 ha with h' | ha
      · cases h'
        exact ⟨h1, h2⟩
      · exact ih nid i ha
    | _ => exact ih

theorem rbc_activation_mono {st st' : RbcState} (hreach : rbcSem.Reachable st st') :
    st.activations ⊆ st'.activations := by
  induction hreach with
  | refl => exact List.Subset.refl _
  | tail _ hstep ih =>
    refine List.Subset.trans ih ?_
    cases hstep with
    | activate => exact List.subset_cons_self _ _
    | _ => exact List.Subset.refl _

/-- Only participants broadcast, and honest senders only broadcast in instances they activated. -/
theorem rbc_input_valid {st : RbcState} (hval : rbcSem.ValidState st) :
    ∀ i, st.valueOf i ≠ none →
      i.1 ∈ participants ∧ (nodeIsByz i.1 = false → (i.1, i) ∈ st.activations) := by
  induction hval with
  | init => simp [rbcSem, RbcState.init, RbcState.valueOf]
  | step _ hstep ih =>
    cases hstep with
    | activate =>
      intro i hi
      obtain ⟨h1, h2⟩ := ih i hi
      exact ⟨h1, fun h => List.mem_cons_of_mem _ (h2 h)⟩
    | broadcast h1 _ h3 =>
      intro i hi
      rw [RbcState.valueOf_broadcast] at hi
      split_ifs at hi with h
      · subst h
        exact ⟨h1, fun _ => h3⟩
      · exact ih i hi
    | broadcastByz h1 h2 =>
      intro i hi
      rw [RbcState.valueOf_broadcast] at hi
      split_ifs at hi with h
      · subst h
        exact ⟨h1, fun h => by simp [h] at h2⟩
      · exact ih i hi
    | deliver => exact ih

/-- Once broadcast, values never change. -/
theorem rbc_input_mono {st st' : RbcState} (hreach : rbcSem.Reachable st st') :
    ∀ i v, st.valueOf i = some v → st'.valueOf i = some v := by
  induction hreach with
  | refl => exact fun _ _ h => h
  | tail _ hstep ih =>
    intro i v hi
    have := ih i v hi
    cases hstep with
    | broadcast _ _ _ hnone | broadcastByz _ _ hnone =>
      rw [RbcState.valueOf_broadcast, ite_eq_right]
      · exact this
      · rintro rfl
        rw [hnone] at this
        cases this
    | activate => exact this
    | deliver => exact this

theorem rbc_deliv_valid {st : RbcState} (hval : rbcSem.ValidState st) :
    ∀ nid i, (nid, i) ∈ st.delivs →
      nid ∈ participants ∧ nodeIsByz nid = false ∧ (nid, i) ∈ st.activations ∧
        st.valueOf i ≠ none := by
  induction hval with
  | init => simp [rbcSem, RbcState.init]
  | @step st st' hval hstep ih =>
    have hreach : rbcSem.Reachable st st' := .single hstep
    intro nid i hd
    have lift : (nid, i) ∈ st.delivs → nid ∈ participants ∧ nodeIsByz nid = false ∧
        (nid, i) ∈ st'.activations ∧ st'.valueOf i ≠ none := fun hd => by
      obtain ⟨h1, h2, h3, h4⟩ := ih nid i hd
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 h4
      exact ⟨h1, h2, rbc_activation_mono hreach h3, by simp [rbc_input_mono hreach i v hv]⟩
    cases hstep with
    | deliver h1 h2 h3 h4 =>
      rcases List.mem_cons.1 hd with h' | hd
      · cases h'
        exact ⟨h1, h2, h3, h4⟩
      · exact lift hd
    | activate => exact lift hd
    | broadcast => exact lift hd
    | broadcastByz => exact lift hd

theorem rbc_deliv_mono {st st' : RbcState} (hreach : rbcSem.Reachable st st') :
    st.delivs ⊆ st'.delivs := by
  induction hreach with
  | refl => exact List.Subset.refl _
  | tail _ hstep ih =>
    refine List.Subset.trans ih ?_
    cases hstep with
    | deliver => exact List.subset_cons_self _ _
    | _ => exact List.Subset.refl _

section Batched

variable {nid : ℕ} (hnid : nid ∈ participants) (hhonest : nodeIsByz nid = false)
include hnid hhonest

theorem RbcState.activateAll_reachable (is : List RbcId) (st : RbcState) :
    rbcSem.Reachable st (st.activateAll nid is) := by
  induction is generalizing st with
  | nil => exact .refl
  | cons i is ih =>
    exact (Relation.ReflTransGen.single (RbcStep.activate hnid hhonest)).trans (ih _)

theorem RbcState.broadcastAll_reachable (bs : List (ByteString × ByteString)) (st : RbcState) :
    rbcSem.Reachable st (st.broadcastAll nid bs) := by
  induction bs generalizing st with
  | nil => exact .refl
  | cons b bs ih =>
    simp only [RbcState.broadcastAll, List.foldl_cons]
    split_ifs with h
    · exact (Relation.ReflTransGen.single (RbcStep.broadcast hnid hhonest h.1 h.2)).trans (ih _)
    · exact ih _

end Batched

end RBCProps
