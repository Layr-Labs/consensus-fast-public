import Consensus.Model.Distributions
import Consensus.Model.Config
import Consensus.Model.Network
import Mathlib.Tactic.FieldSimp

/-!
# Asynchronous secret key sharing

A generalization of `specs/das/ASKSSpec.v`. Since ASKS is cryptographic, we leave it as a black box
(an ideal functionality) and do not verify its implementation.

Every node may deal any number of secrets. A deal is identified by a `DealId`: the dealer and an
arbitrary byte string. Nodes can learn that a deal was made, request its reconstruction, and
evaluate the hash `H(s || data)` of its secret `s` concatenated with arbitrary `data`.
An honest node only participates in a deal (deals it, learns of it, reconstructs it, and hence
evaluates hashes of it) after explicitly activating it.

We model `H` as a random oracle: the value of `H(s || data)` is sampled uniformly in
`[0, asksIntMax)` (the `reveal` step) the first time it is needed. If the dealer is honest, no one
(including the adversary) can compute `H(s || data)` before a reconstruction quorum
(`IsReconsQuorum`, e.g. a weak quorum) has requested the
reconstruction of `s`. If the dealer is byzantine, the adversary may choose the values of
`H(s || data)` for a finite set of `data` when committing to `s`: byzantine dealers may try many
secrets before committing to one. The values not fixed at that point are still sampled randomly
later, so the adversary cannot adaptively choose them based on hash values it sees later on.

Differences from the Rocq development (besides the generalization of the identifiers):
* The `activate` operation is new.
* The TRO configuration derived from an ASKS configuration is not ported yet.
-/

open Semantics

/-- A deal is identified by its dealer and an arbitrary byte string. -/
abbrev DealId := ℕ × ByteString

/-- A hash evaluation request `H(s || data)` is identified by the deal of `s` and `data`. -/
abbrev EvalId := DealId × ByteString

class AsksConfig where
  asksIntMax : ℕ
  asksIntMax_pos : 0 < asksIntMax
  /-- The sets of nodes whose reconstruction requests allow a secret of an honest dealer to be
  revealed. In the byzantine configuration, these are the weak quorums (`IsWeakQuorum`). -/
  IsReconsQuorum : List ℕ → Prop
  isReconsQuorum_superset {l l' : List ℕ} : IsReconsQuorum l → l ⊆ l' → IsReconsQuorum l'

export AsksConfig (asksIntMax asksIntMax_pos IsReconsQuorum isReconsQuorum_superset)

structure AsksState where
  /-- `(nid, d)`: honest node `nid` has activated (decided to participate in) deal `d`. -/
  activations : List (ℕ × DealId)
  /-- Deals that have been committed to. -/
  deals : List DealId
  /-- `(nid, d)`: node `nid` has learned that deal `d` has been reliably shared. -/
  delivDeals : List (ℕ × DealId)
  /-- `(nid, d)`: node `nid` has requested the reconstruction of deal `d`. -/
  recons : List (ℕ × DealId)
  /-- `(nid, e)`: node `nid` has requested the evaluation of the hash `e`. -/
  evalCalls : List (ℕ × EvalId)
  /-- `evals d data`: the value of `H(s || data)`, where `s` is the secret of deal `d`, if it has
  already been fixed. -/
  evals : Finmap fun _ : DealId => Finmap fun _ : ByteString => ℕ
  /-- Evaluation requests that have been fulfilled. -/
  evalDelivs : List (ℕ × EvalId)

namespace AsksState

def init : AsksState := ⟨[], [], [], [], [], ∅, []⟩

/-- Node `nid` activates deal `d`: it will participate in it. -/
def activate (nid : ℕ) (d : DealId) (st : AsksState) : AsksState :=
  { st with activations := (nid, d) :: st.activations }

def deal (d : DealId) (st : AsksState) : AsksState :=
  { st with deals := d :: st.deals }

/-- A byzantine dealer commits to deal `d`, fixing the hash values in `vmap`. -/
def dealByz (d : DealId) (vmap : Finmap fun _ : ByteString => ℕ) (st : AsksState) : AsksState :=
  { st with deals := d :: st.deals, evals := st.evals.insert d vmap }

def delivDeal (nid : ℕ) (d : DealId) (st : AsksState) : AsksState :=
  { st with delivDeals := (nid, d) :: st.delivDeals }

def reconstruct (nid : ℕ) (d : DealId) (st : AsksState) : AsksState :=
  { st with recons := (nid, d) :: st.recons }

def callEval (nid : ℕ) (e : EvalId) (st : AsksState) : AsksState :=
  { st with evalCalls := (nid, e) :: st.evalCalls }

/-- The hash values of deal `d` fixed so far. -/
def valMap (st : AsksState) (d : DealId) : Finmap fun _ : ByteString => ℕ :=
  (st.evals.lookup d).getD ∅

/-- The value of the hash `e`, if it has been fixed. -/
def evalOf (st : AsksState) (e : EvalId) : Option ℕ := (st.valMap e.1).lookup e.2

/-- Fix the value of the hash `e` to `val`. -/
def reveal (e : EvalId) (val : ℕ) (st : AsksState) : AsksState :=
  { st with evals := st.evals.insert e.1 ((st.valMap e.1).insert e.2 val) }

def delivEval (nid : ℕ) (e : EvalId) (st : AsksState) : AsksState :=
  { st with evalDelivs := (nid, e) :: st.evalDelivs }

/-- The nodes that have requested the reconstruction of deal `d`. -/
def reconstructors (st : AsksState) (d : DealId) : List ℕ :=
  (st.recons.filter fun r => r.2 = d).map Prod.fst

theorem evalOf_dealByz (st : AsksState) (d : DealId) (vmap) (e : EvalId) :
    (st.dealByz d vmap).evalOf e = if e.1 = d then vmap.lookup e.2 else st.evalOf e := by
  simp only [AsksState.evalOf, AsksState.valMap, AsksState.dealByz]
  split_ifs with h
  · rw [h, Finmap.lookup_insert]
    rfl
  · rw [Finmap.lookup_insert_of_ne _ h]

theorem evalOf_reveal (st : AsksState) (e' : EvalId) (val : ℕ) (e : EvalId) :
    (st.reveal e' val).evalOf e = if e = e' then some val else st.evalOf e := by
  simp only [AsksState.evalOf, AsksState.valMap, AsksState.reveal]
  by_cases h1 : e.1 = e'.1
  · rw [h1, Finmap.lookup_insert, Option.getD_some]
    by_cases h2 : e.2 = e'.2
    · rw [h2, Finmap.lookup_insert, ite_eq_left (Prod.ext h1 h2)]
    · rw [Finmap.lookup_insert_of_ne _ h2, ite_eq_right fun h => h2 (congrArg Prod.snd h)]
  · rw [Finmap.lookup_insert_of_ne _ h1, ite_eq_right fun h => h1 (congrArg Prod.fst h)]

/-! Batched requests of node `nid`, as issued by an implementation. Requests whose precondition does
not hold are dropped. -/

/-- Node `nid` activates the deals `ds`. -/
def activateAll (nid : ℕ) (ds : List DealId) (st : AsksState) : AsksState :=
  ds.foldl (fun st d => st.activate nid d) st

/-- Node `nid` deals the deals with tags `tags`, if it has activated them and they are new. -/
def dealAll (nid : ℕ) (tags : List ByteString) (st : AsksState) : AsksState :=
  tags.foldl (fun st tag =>
    if (nid, (nid, tag)) ∈ st.activations ∧ (nid, tag) ∉ st.deals then st.deal (nid, tag) else st)
    st

/-- Node `nid` requests the reconstruction of the deals `ds`, if it has activated them and learned
of them. -/
def reconstructAll (nid : ℕ) (ds : List DealId) (st : AsksState) : AsksState :=
  ds.foldl (fun st d =>
    if (nid, d) ∈ st.activations ∧ (nid, d) ∈ st.delivDeals then st.reconstruct nid d else st) st

/-- Node `nid` requests the evaluation of the hashes `es`, if it has requested the reconstruction
of the corresponding deals. -/
def callEvalAll (nid : ℕ) (es : List EvalId) (st : AsksState) : AsksState :=
  es.foldl (fun st e => if (nid, e.1) ∈ st.recons then st.callEval nid e else st) st

end AsksState

section ASKSSpec

variable [ConsensusParticipant] [ConsensusParticipantIsByz] [AsksConfig]

/-- The hash `e` may be revealed: the deal has been made, and either its dealer is byzantine, or a
reconstruction quorum has requested its reconstruction. -/
def AsksRevealable (st : AsksState) (e : EvalId) : Prop :=
  e.1 ∈ st.deals ∧ (nodeIsByz e.1.1 = true ∨ IsReconsQuorum (st.reconstructors e.1))

/-- The steps of ASKS. An honest node only takes part in (deals, learns of, or reconstructs) a deal
after activating it. -/
inductive AsksStep : AsksState → AsksState → Prop
  | activate {nid d st} : nid ∈ participants → nodeIsByz nid = false →
      AsksStep st (st.activate nid d)
  | deal {nid tag st} : nid ∈ participants → nodeIsByz nid = false →
      (nid, (nid, tag)) ∈ st.activations → (nid, tag) ∉ st.deals →
      AsksStep st (st.deal (nid, tag))
  | dealByz {nid tag vmap st} : nid ∈ participants → nodeIsByz nid = true →
      (nid, tag) ∉ st.deals → (∀ data v, vmap.lookup data = some v → v < asksIntMax) →
      AsksStep st (st.dealByz (nid, tag) vmap)
  | delivDeal {nid d st} : nid ∈ participants → nodeIsByz nid = false →
      (nid, d) ∈ st.activations → d ∈ st.deals → AsksStep st (st.delivDeal nid d)
  | recons {nid d st} : (nid, d) ∈ st.activations → (nid, d) ∈ st.delivDeals →
      AsksStep st (st.reconstruct nid d)
  | reconsByz {nid d st} : nid ∈ participants → nodeIsByz nid = true →
      d.1 ∈ participants → AsksStep st (st.reconstruct nid d)
  | callEval {nid d data st} : nid ∈ participants → nodeIsByz nid = false →
      (nid, d) ∈ st.recons → AsksStep st (st.callEval nid (d, data))
  | delivEval {nid e st} : (nid, e) ∈ st.evalCalls → st.evalOf e ≠ none →
      AsksStep st (st.delivEval nid e)
  | reveal {e val st} : AsksRevealable st e → val < asksIntMax → st.evalOf e = none →
      AsksStep st (st.reveal e val)

def asksSem : Semantics AsksState := ⟨AsksState.init, AsksStep⟩

/-- Revealing a hash value samples it uniformly in `[0, asksIntMax)`. -/
def asksRevealDist (e : EvalId) (st : AsksState) : Dist AsksState :=
  (List.range asksIntMax).map fun r => (st.reveal e r, 1 / (asksIntMax : ℚ))

omit [ConsensusParticipant] [ConsensusParticipantIsByz] in
theorem asks_reveal_dist_valid (e : EvalId) (st : AsksState) :
    DistProbValid (asksRevealDist e st) := by
  have hpos : (0 : ℚ) < asksIntMax := by exact_mod_cast asksIntMax_pos
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
    exact div_nonneg zero_le_one hpos.le
  · simp only [asksRevealDist, List.map_map, Function.comp_def, List.map_const',
      List.length_range, List.sum_replicate, nsmul_eq_mul]
    field_simp

theorem asks_reveal_dist_reachable {e : EvalId} {st : AsksState} (h1 : AsksRevealable st e)
    (h2 : st.evalOf e = none) : ∀ x ∈ asksRevealDist e st, asksSem.Reachable st x.1 := by
  intro x hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
  exact Relation.ReflTransGen.single (AsksStep.reveal h1 (List.mem_range.1 hr) h2)

/-- The probabilistic steps of ASKS: all deterministic steps (with probability `1`), and the
random revelation of hash values. -/
inductive AsksProbStep : AsksState → Dist AsksState → Prop
  | det {st st'} : AsksStep st st' → AsksProbStep st [(st', 1)]
  | reveal {e st} : AsksRevealable st e → st.evalOf e = none →
      AsksProbStep st (asksRevealDist e st)

def asksProbSem : ProbSemantics asksSem where
  transition := AsksProbStep
  transition_valid st d h := by
    cases h with
    | det h => exact (single_transition_valid (sem := asksSem) h).1
    | reveal => exact asks_reveal_dist_valid _ _
  transition_reachable st d h := by
    cases h with
    | det h => exact (single_transition_valid (sem := asksSem) h).2
    | reveal h1 h2 => exact asks_reveal_dist_reachable h1 h2

/-- The local (adversary-controlled) probabilistic steps of ASKS. -/
inductive AsksProbLStep : AsksState → Dist AsksState → Prop
  | dealByz {nid tag vmap st} : nid ∈ participants → nodeIsByz nid = true →
      (nid, tag) ∉ st.deals → (∀ data v, vmap.lookup data = some v → v < asksIntMax) →
      AsksProbLStep st [(st.dealByz (nid, tag) vmap, 1)]
  | reconsByz {nid d st} : nid ∈ participants → nodeIsByz nid = true →
      d.1 ∈ participants → AsksProbLStep st [(st.reconstruct nid d, 1)]
  | reveal {e st} : AsksRevealable st e → st.evalOf e = none →
      AsksProbLStep st (asksRevealDist e st)

def asksProbLSem : ProbSemantics asksSem where
  transition := AsksProbLStep
  transition_valid st d h := by
    cases h with
    | dealByz h1 h2 h3 h4 =>
      exact (single_transition_valid (sem := asksSem) (.dealByz h1 h2 h3 h4)).1
    | reconsByz h1 h2 h3 => exact (single_transition_valid (sem := asksSem) (.reconsByz h1 h2 h3)).1
    | reveal => exact asks_reveal_dist_valid _ _
  transition_reachable st d h := by
    cases h with
    | dealByz h1 h2 h3 h4 =>
      exact (single_transition_valid (sem := asksSem) (.dealByz h1 h2 h3 h4)).2
    | reconsByz h1 h2 h3 => exact (single_transition_valid (sem := asksSem) (.reconsByz h1 h2 h3)).2
    | reveal h1 h2 => exact asks_reveal_dist_reachable h1 h2

end ASKSSpec

/-! ### Properties of ASKS -/

section ASKSProps

variable [ConsensusParticipant] [ConsensusParticipantIsByz] [AsksConfig]

theorem asks_activation_valid {st : AsksState} (hval : asksSem.ValidState st) :
    ∀ nid d, (nid, d) ∈ st.activations → nid ∈ participants ∧ nodeIsByz nid = false := by
  induction hval with
  | init => simp [asksSem, AsksState.init]
  | step _ hstep ih =>
    cases hstep with
    | activate h1 h2 =>
      intro nid d hd
      rcases List.mem_cons.1 hd with h' | hd
      · cases h'
        exact ⟨h1, h2⟩
      · exact ih nid d hd
    | _ => exact ih

theorem asks_activation_mono {st st' : AsksState} (hreach : asksSem.Reachable st st') :
    st.activations ⊆ st'.activations := by
  induction hreach with
  | refl => exact List.Subset.refl _
  | tail _ hstep ih =>
    refine List.Subset.trans ih ?_
    cases hstep with
    | activate => exact List.subset_cons_self _ _
    | _ => exact List.Subset.refl _

/-- An honest dealer has activated its deals. -/
theorem asks_deal_activated {st : AsksState} (hval : asksSem.ValidState st) :
    ∀ d ∈ st.deals, nodeIsByz d.1 = false → (d.1, d) ∈ st.activations := by
  induction hval with
  | init => simp [asksSem, AsksState.init]
  | step _ hstep ih =>
    cases hstep with
    | activate =>
      intro d hd hh
      exact List.mem_cons_of_mem _ (ih d hd hh)
    | deal _ _ h3 =>
      intro d hd hh
      rcases List.mem_cons.1 hd with rfl | hd
      · exact h3
      · exact ih d hd hh
    | dealByz _ h2 =>
      intro d hd hh
      rcases List.mem_cons.1 hd with rfl | hd
      · rw [h2] at hh
        cases hh
      · exact ih d hd hh
    | _ => exact ih

/-- A node only learns of the deals it has activated. -/
theorem asks_deliv_deal_activated {st : AsksState} (hval : asksSem.ValidState st) :
    ∀ nid d, (nid, d) ∈ st.delivDeals → (nid, d) ∈ st.activations := by
  induction hval with
  | init => simp [asksSem, AsksState.init]
  | step _ hstep ih =>
    cases hstep with
    | activate =>
      intro nid d hd
      exact List.mem_cons_of_mem _ (ih nid d hd)
    | delivDeal _ _ h3 =>
      intro nid d hd
      rcases List.mem_cons.1 hd with h' | hd
      · cases h'
        exact h3
      · exact ih nid d hd
    | _ => exact ih

/-- An honest node only reconstructs the deals it has activated. -/
theorem asks_recons_activated {st : AsksState} (hval : asksSem.ValidState st) :
    ∀ nid d, (nid, d) ∈ st.recons → nodeIsByz nid = false → (nid, d) ∈ st.activations := by
  induction hval with
  | init => simp [asksSem, AsksState.init]
  | step _ hstep ih =>
    cases hstep with
    | activate =>
      intro nid d hd hh
      exact List.mem_cons_of_mem _ (ih nid d hd hh)
    | recons h1 =>
      intro nid d hd hh
      rcases List.mem_cons.1 hd with h' | hd
      · cases h'
        exact h1
      · exact ih nid d hd hh
    | reconsByz _ h2 =>
      intro nid d hd hh
      rcases List.mem_cons.1 hd with h' | hd
      · cases h'
        rw [h2] at hh
        cases hh
      · exact ih nid d hd hh
    | _ => exact ih

theorem asks_deal_valid {st : AsksState} (hval : asksSem.ValidState st) :
    ∀ d ∈ st.deals, d.1 ∈ participants := by
  induction hval with
  | init => simp [asksSem, AsksState.init]
  | step _ hstep ih =>
    cases hstep with
    | deal h1 =>
      intro d hd
      rcases List.mem_cons.1 hd with rfl | hd
      · exact h1
      · exact ih d hd
    | dealByz h1 =>
      intro d hd
      rcases List.mem_cons.1 hd with rfl | hd
      · exact h1
      · exact ih d hd
    | _ => exact ih

theorem asks_deal_mono {st st' : AsksState} (hreach : asksSem.Reachable st st') :
    st.deals ⊆ st'.deals := by
  induction hreach with
  | refl => exact List.Subset.refl _
  | tail _ hstep ih =>
    refine List.Subset.trans ih ?_
    cases hstep with
    | deal => exact List.subset_cons_self _ _
    | dealByz => exact List.subset_cons_self _ _
    | _ => exact List.Subset.refl _

theorem asks_deliv_deal_valid {st : AsksState} (hval : asksSem.ValidState st) :
    ∀ nid d, (nid, d) ∈ st.delivDeals →
      nid ∈ participants ∧ nodeIsByz nid = false ∧ d ∈ st.deals := by
  induction hval with
  | init => simp [asksSem, AsksState.init]
  | step _ hstep ih =>
    cases hstep with
    | deal =>
      intro nid d hd
      obtain ⟨h1, h2, h3⟩ := ih nid d hd
      exact ⟨h1, h2, List.mem_cons_of_mem _ h3⟩
    | dealByz =>
      intro nid d hd
      obtain ⟨h1, h2, h3⟩ := ih nid d hd
      exact ⟨h1, h2, List.mem_cons_of_mem _ h3⟩
    | delivDeal h1 h2 _ h3 =>
      intro nid d hd
      rcases List.mem_cons.1 hd with h | hd
      · cases h
        exact ⟨h1, h2, h3⟩
      · exact ih nid d hd
    | _ => exact ih

theorem asks_deliv_deal_mono {st st' : AsksState} (hreach : asksSem.Reachable st st') :
    st.delivDeals ⊆ st'.delivDeals := by
  induction hreach with
  | refl => exact List.Subset.refl _
  | tail _ hstep ih =>
    refine List.Subset.trans ih ?_
    cases hstep with
    | delivDeal => exact List.subset_cons_self _ _
    | _ => exact List.Subset.refl _

theorem asks_recons_valid {st : AsksState} (hval : asksSem.ValidState st) :
    ∀ nid d, (nid, d) ∈ st.recons → nid ∈ participants ∧ d.1 ∈ participants := by
  induction hval with
  | init => simp [asksSem, AsksState.init]
  | @step st _ hval hstep ih =>
    cases hstep with
    | recons _ h =>
      intro nid d hd
      rcases List.mem_cons.1 hd with h' | hd
      · cases h'
        obtain ⟨h1, -, h3⟩ := asks_deliv_deal_valid hval _ _ h
        exact ⟨h1, asks_deal_valid hval _ h3⟩
      · exact ih nid d hd
    | reconsByz h1 _ h3 =>
      intro nid d hd
      rcases List.mem_cons.1 hd with h' | hd
      · cases h'
        exact ⟨h1, h3⟩
      · exact ih nid d hd
    | activate => exact ih
    | deal => exact ih
    | dealByz => exact ih
    | delivDeal => exact ih
    | callEval => exact ih
    | delivEval => exact ih
    | reveal => exact ih

theorem asks_recons_has_deal {st : AsksState} (hval : asksSem.ValidState st) :
    ∀ nid d, (nid, d) ∈ st.recons → nodeIsByz nid = false → (nid, d) ∈ st.delivDeals := by
  induction hval with
  | init => simp [asksSem, AsksState.init]
  | step _ hstep ih =>
    cases hstep with
    | delivDeal =>
      intro nid d hd hh
      exact List.mem_cons_of_mem _ (ih nid d hd hh)
    | recons _ h =>
      intro nid d hd hh
      rcases List.mem_cons.1 hd with h' | hd
      · cases h'
        exact h
      · exact ih nid d hd hh
    | reconsByz _ h2 =>
      intro nid d hd hh
      rcases List.mem_cons.1 hd with h' | hd
      · cases h'
        rw [h2] at hh
        cases hh
      · exact ih nid d hd hh
    | activate => exact ih
    | deal => exact ih
    | dealByz => exact ih
    | callEval => exact ih
    | delivEval => exact ih
    | reveal => exact ih

theorem asks_recons_mono {st st' : AsksState} (hreach : asksSem.Reachable st st') :
    st.recons ⊆ st'.recons := by
  induction hreach with
  | refl => exact List.Subset.refl _
  | tail _ hstep ih =>
    refine List.Subset.trans ih ?_
    cases hstep with
    | recons => exact List.subset_cons_self _ _
    | reconsByz => exact List.subset_cons_self _ _
    | _ => exact List.Subset.refl _

theorem asks_eval_call_valid {st : AsksState} (hval : asksSem.ValidState st) :
    ∀ nid d data, (nid, (d, data)) ∈ st.evalCalls →
      nid ∈ participants ∧ nodeIsByz nid = false ∧
        (nid, d) ∈ st.recons := by
  induction hval with
  | init => simp [asksSem, AsksState.init]
  | step _ hstep ih =>
    cases hstep with
    | recons =>
      intro nid d data hd
      obtain ⟨h1, h2, h3⟩ := ih nid d data hd
      exact ⟨h1, h2, List.mem_cons_of_mem _ h3⟩
    | reconsByz =>
      intro nid d data hd
      obtain ⟨h1, h2, h3⟩ := ih nid d data hd
      exact ⟨h1, h2, List.mem_cons_of_mem _ h3⟩
    | callEval h1 h2 h3 =>
      intro nid d data hd
      rcases List.mem_cons.1 hd with h' | hd
      · cases h'
        exact ⟨h1, h2, h3⟩
      · exact ih nid d data hd
    | activate => exact ih
    | deal => exact ih
    | dealByz => exact ih
    | delivDeal => exact ih
    | delivEval => exact ih
    | reveal => exact ih

theorem asks_eval_call_mono {st st' : AsksState} (hreach : asksSem.Reachable st st') :
    st.evalCalls ⊆ st'.evalCalls := by
  induction hreach with
  | refl => exact List.Subset.refl _
  | tail _ hstep ih =>
    refine List.Subset.trans ih ?_
    cases hstep with
    | callEval => exact List.subset_cons_self _ _
    | _ => exact List.Subset.refl _

theorem asks_eval_lim {st : AsksState} (hval : asksSem.ValidState st) :
    ∀ e v, st.evalOf e = some v → v < asksIntMax := by
  induction hval with
  | init => simp [asksSem, AsksState.init, AsksState.evalOf, AsksState.valMap]
  | step _ hstep ih =>
    cases hstep with
    | dealByz _ _ _ h4 =>
      intro e v he
      rw [AsksState.evalOf_dealByz] at he
      split_ifs at he
      · exact h4 _ _ he
      · exact ih e v he
    | reveal _ h2 =>
      intro e v he
      rw [AsksState.evalOf_reveal] at he
      split_ifs at he
      · cases he
        exact h2
      · exact ih e v he
    | _ => exact ih

theorem asks_reconstructors_mono_of_step {st st' : AsksState} (hstep : asksSem.step st st')
    (d : DealId) : st.reconstructors d ⊆ st'.reconstructors d := by
  cases hstep with
  | recons =>
    intro x hx
    simp only [AsksState.reconstructors, AsksState.reconstruct, List.filter_cons] at hx ⊢
    split_ifs <;> simp [hx]
  | reconsByz =>
    intro x hx
    simp only [AsksState.reconstructors, AsksState.reconstruct, List.filter_cons] at hx ⊢
    split_ifs <;> simp [hx]
  | _ => exact List.Subset.refl _

theorem asks_eval_has_recons {st : AsksState} (hval : asksSem.ValidState st) :
    ∀ e, st.evalOf e ≠ none → AsksRevealable st e := by
  induction hval with
  | init => simp [asksSem, AsksState.init, AsksState.evalOf, AsksState.valMap]
  | @step st st' _ hstep ih =>
    -- revealability is preserved by every step
    have hmono : ∀ e, AsksRevealable st e → AsksRevealable st' e := by
      rintro e ⟨h1, h2⟩
      refine ⟨asks_deal_mono (Relation.ReflTransGen.single hstep) h1, ?_⟩
      exact h2.imp_right fun h =>
        isReconsQuorum_superset h (asks_reconstructors_mono_of_step hstep _)
    cases hstep with
    | dealByz _ h2 =>
      intro e he
      rw [AsksState.evalOf_dealByz] at he
      split_ifs at he with h
      · refine ⟨h ▸ List.mem_cons_self, Or.inl ?_⟩
        rw [h]
        exact h2
      · exact hmono e (ih e he)
    | reveal h1 =>
      intro e he
      rw [AsksState.evalOf_reveal] at he
      split_ifs at he with h
      · exact hmono e (h ▸ h1)
      · exact hmono e (ih e he)
    | activate => exact fun e he => hmono e (ih e he)
    | deal => exact fun e he => hmono e (ih e he)
    | delivDeal => exact fun e he => hmono e (ih e he)
    | recons => exact fun e he => hmono e (ih e he)
    | reconsByz => exact fun e he => hmono e (ih e he)
    | callEval => exact fun e he => hmono e (ih e he)
    | delivEval => exact fun e he => hmono e (ih e he)

/-- Once fixed, hash values never change. -/
theorem asks_eval_mono {st st' : AsksState} (hval : asksSem.ValidState st)
    (hreach : asksSem.Reachable st st') :
    ∀ e, st.evalOf e ≠ none → st'.evalOf e = st.evalOf e := by
  induction hreach with
  | refl => exact fun _ _ => rfl
  | @tail st1 st2 hreach hstep ih =>
    intro e he
    have hval1 := valid_reach_valid hval hreach
    have he1 : st1.evalOf e ≠ none := by rw [ih e he]; exact he
    rw [← ih e he]
    cases hstep with
    | dealByz _ _ h3 =>
      rw [AsksState.evalOf_dealByz, ite_eq_right]
      intro h
      exact h3 (h ▸ (asks_eval_has_recons hval1 e he1).1)
    | reveal _ _ h3 =>
      rw [AsksState.evalOf_reveal, ite_eq_right]
      rintro rfl
      exact he1 h3
    | _ => rfl

theorem asks_eval_deliv_valid {st : AsksState} (hval : asksSem.ValidState st) :
    ∀ nid e, (nid, e) ∈ st.evalDelivs → (nid, e) ∈ st.evalCalls ∧ st.evalOf e ≠ none := by
  induction hval with
  | init => simp [asksSem, AsksState.init]
  | @step st _ hval hstep ih =>
    cases hstep with
    | dealByz _ _ h3 =>
      intro nid e he
      obtain ⟨h1, h2⟩ := ih nid e he
      refine ⟨h1, ?_⟩
      rw [AsksState.evalOf_dealByz, ite_eq_right]
      · exact h2
      · intro h
        exact h3 (h ▸ (asks_eval_has_recons hval e h2).1)
    | reveal =>
      intro nid e he
      obtain ⟨h1, h2⟩ := ih nid e he
      refine ⟨h1, ?_⟩
      rw [AsksState.evalOf_reveal]
      split_ifs
      · simp
      · exact h2
    | callEval =>
      intro nid e he
      obtain ⟨h1, h2⟩ := ih nid e he
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩
    | delivEval h1 h2 =>
      intro nid e he
      rcases List.mem_cons.1 he with h' | he
      · cases h'
        exact ⟨h1, h2⟩
      · exact ih nid e he
    | activate => exact ih
    | deal => exact ih
    | delivDeal => exact ih
    | recons => exact ih
    | reconsByz => exact ih

theorem asks_eval_deliv_mono {st st' : AsksState} (hreach : asksSem.Reachable st st') :
    st.evalDelivs ⊆ st'.evalDelivs := by
  induction hreach with
  | refl => exact List.Subset.refl _
  | tail _ hstep ih =>
    refine List.Subset.trans ih ?_
    cases hstep with
    | delivEval => exact List.subset_cons_self _ _
    | _ => exact List.Subset.refl _

/-! ### Batched requests are valid -/

section Batched

variable {nid : ℕ} (hnid : nid ∈ participants) (hhonest : nodeIsByz nid = false)
include hnid hhonest

theorem AsksState.activateAll_reachable (ds : List DealId) (st : AsksState) :
    asksSem.Reachable st (st.activateAll nid ds) := by
  induction ds generalizing st with
  | nil => exact .refl
  | cons d ds ih =>
    exact (Relation.ReflTransGen.single (AsksStep.activate hnid hhonest)).trans (ih _)

theorem AsksState.dealAll_reachable (tags : List ByteString) (st : AsksState) :
    asksSem.Reachable st (st.dealAll nid tags) := by
  induction tags generalizing st with
  | nil => exact .refl
  | cons tag tags ih =>
    by_cases h : (nid, (nid, tag)) ∈ st.activations ∧ (nid, tag) ∉ st.deals
    · have := ih (st.deal (nid, tag))
      simp only [AsksState.dealAll, List.foldl_cons, ite_eq_left h] at this ⊢
      exact (Relation.ReflTransGen.single (AsksStep.deal hnid hhonest h.1 h.2)).trans this
    · have := ih st
      simp only [AsksState.dealAll, List.foldl_cons, ite_eq_right h] at this ⊢
      exact this

omit hnid hhonest in
theorem AsksState.reconstructAll_reachable (ds : List DealId) (st : AsksState) :
    asksSem.Reachable st (st.reconstructAll nid ds) := by
  induction ds generalizing st with
  | nil => exact .refl
  | cons d ds ih =>
    by_cases h : (nid, d) ∈ st.activations ∧ (nid, d) ∈ st.delivDeals
    · have := ih (st.reconstruct nid d)
      simp only [AsksState.reconstructAll, List.foldl_cons, ite_eq_left h] at this ⊢
      exact (Relation.ReflTransGen.single (AsksStep.recons h.1 h.2)).trans this
    · have := ih st
      simp only [AsksState.reconstructAll, List.foldl_cons, ite_eq_right h] at this ⊢
      exact this

theorem AsksState.callEvalAll_reachable (es : List EvalId) (st : AsksState) :
    asksSem.Reachable st (st.callEvalAll nid es) := by
  induction es generalizing st with
  | nil => exact .refl
  | cons e es ih =>
    by_cases h : (nid, e.1) ∈ st.recons
    · have := ih (st.callEval nid e)
      simp only [AsksState.callEvalAll, List.foldl_cons, ite_eq_left h] at this ⊢
      exact (Relation.ReflTransGen.single
        (AsksStep.callEval (data := e.2) hnid hhonest h)).trans this
    · have := ih st
      simp only [AsksState.callEvalAll, List.foldl_cons, ite_eq_right h] at this ⊢
      exact this

end Batched

end ASKSProps
