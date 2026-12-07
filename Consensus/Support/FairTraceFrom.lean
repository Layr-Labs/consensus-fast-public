import Consensus.Support.FairTraceExists

/-! Extension of the upstream scheduler to reachable seeds. This does not change fairness. -/
noncomputable section
namespace MvaImpl
open Semantics Byzantine FairTrace
variable [ConsensusInputConfig] [ConsensusParticipant] [ConsensusNodeAssump] [AsksConfig]
variable {I : MvaImpl}

variable (I) in
/-- The trace of the scheduler: in every time step, every element runs a round. -/
def fairTraceFrom (seed : I.State) : ℕ → List (Dist I.State)
  | 0 => [[(seed, 1)]]
  | k + 1 => (fairTraceFrom seed k).flatten.map fun e => (I.round e.1).map fun x => (x.1, x.2 * e.2)

variable {seed : I.State}

theorem fairTraceFrom_sgt (hseed : I.sem.ValidState seed) : SegmentTrace I.probSem ((I.fairTraceFrom seed)) := by
  refine ⟨fun e he => ?_, fun e he => ?_, fun k => ?_⟩
  · simp only [fairTraceFrom, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.mem_singleton] at he
    rw [he]
    norm_num
  · simp only [fairTraceFrom, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.mem_singleton] at he
    rw [he]
    exact hseed
  · change ValidTimeStep _ _ (((I.fairTraceFrom seed) k).flatten.map _)
    refine List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun e _ => ?_)
    have := ProbSemantics.reachable_dist_scaling (P := I.probSem) e.2 (round_reach e.1)
    simpa using this

/-- After one time step, the subtree of an element is the outcome of a round. -/
theorem fairTraceFrom_subtree_one {k i : ℕ} {e : I.State × ℚ}
    (he : ((I.fairTraceFrom seed) k).flatten.extract i (i + 1) = [e]) :
    segmentTraceSubtree (I.fairTraceFrom seed) k i 1 = (I.round e.1).map fun x => (x.1, x.2 * e.2) := by
  unfold segmentTraceSubtree
  simp only [segmentTraceConcatRangeStart]
  rw [flatten_extract_concat_range_start]
  change ((((I.fairTraceFrom seed) k).flatten.map _).extract i (i + 1)).flatten = _
  rw [extract_map, he]
  simp

/-- The states reached after `t + 1` time steps are outcomes of a round from a reachable state. -/
theorem fairTraceFrom_last (hseed : I.sem.ValidState seed) {k i t : ℕ} {e : I.State × ℚ}
    (he : ((I.fairTraceFrom seed) k).flatten.extract i (i + 1) = [e]) :
    ∀ e' ∈ segmentTraceSubtree (I.fairTraceFrom seed) k i (t + 1),
      ∃ y, I.sem.Reachable e.1 y ∧ e'.1 ∈ supp (I.round y) := by
  intro e' he'
  obtain ⟨R, h1, h2, h3⟩ := segment_trace_subtree_split (I.fairTraceFrom seed) k i t 1
    (List.lt_length_of_extract_succ_eq_singleton he)
  rw [h3] at he'
  obtain ⟨blk, hblk, he'⟩ := List.mem_flatten.1 he'
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hblk
  rw [fairTraceFrom_subtree_one (h2 r hr)] at he'
  refine ⟨r.2.1, segment_trace_subtree_single_root (t := t) (fairTraceFrom_sgt hseed) he _ ?_, ?_⟩
  · rw [h1]
    exact List.mem_map_of_mem hr
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he'
    exact List.mem_map.2 ⟨x, hx, rfl⟩

/-- The states of the trace are the initial state or outcomes of a round. -/
theorem fairTraceFrom_elem : ∀ {k : ℕ} {e : I.State × ℚ}, e ∈ ((I.fairTraceFrom seed) k).flatten →
    e.1 = seed ∨ ∃ y, e.1 ∈ supp (I.round y) := by
  intro k e he
  cases k with
  | zero =>
    left
    simp only [fairTraceFrom, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.mem_singleton] at he
    rw [he]
  | succ k =>
    right
    change e ∈ (((I.fairTraceFrom seed) k).flatten.map _).flatten at he
    obtain ⟨blk, hblk, he⟩ := List.mem_flatten.1 he
    obtain ⟨e0, -, rfl⟩ := List.mem_map.1 hblk
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    exact ⟨e0.1, List.mem_map.2 ⟨x, hx, rfl⟩⟩

theorem fairTraceFrom_always {A : I.State → Prop} (hinit : A seed)
    (hround : ∀ y, ∀ x ∈ supp (I.round y), A x) : Always (I.fairTraceFrom seed) A := by
  intro k i e he e' he'
  have h0 : segmentTraceSubtree (I.fairTraceFrom seed) k i 0 = [e] := he
  rw [h0, List.mem_singleton] at he'
  refine ⟨by rw [he'], ?_⟩
  rcases fairTraceFrom_elem (List.mem_of_mem_extract (he ▸ List.mem_singleton_self e)) with h | ⟨y, hy⟩
  · rw [h]
    exact hinit
  · exact hround y _ hy

theorem fairTraceFrom_crhInv (hseed : CrhInv seed.crh) :
    ∀ k, ∀ e ∈ (I.fairTraceFrom seed k).flatten, CrhInv e.1.crh
  | 0, e, he => by
    simp only [fairTraceFrom, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.mem_singleton] at he
    rw [he]
    exact hseed
  | k + 1, e, he => by
    change e ∈ ((I.fairTraceFrom seed k).flatten.map _).flatten at he
    obtain ⟨blk, hblk, he⟩ := List.mem_flatten.1 he
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 hblk
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    exact round_keepsInv e0.1 (fairTraceFrom_crhInv hseed k e0 he0) x.1
      (List.mem_map.2 ⟨x, hx, rfl⟩)

variable (I) in
/-- The upstream scheduler also runs from an input-ready reachable state with no pending
hash calls and no prior Byzantine hash calls. The scheduler adds no Byzantine calls. -/
theorem fairNetworkTrace_from (hseed : I.sem.ValidState seed)
    (hasks : seed.asks.evalCalls = []) (hcrh : seed.crh.evalCalls = [])
    (hbyz : CrhInv seed.crh) {bigStep smallStep : ℕ} (hb : 0 < bigStep) (hs : 0 < smallStep) :
    FairNetworkTrace I (I.fairTraceFrom seed) bigStep smallStep := by
  obtain ⟨b, rfl⟩ : ∃ b, bigStep = b + 1 := ⟨bigStep - 1, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, smallStep = t + 1 := ⟨smallStep - 1, by omega⟩
  refine ⟨fairTraceFrom_sgt hseed, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c n hn1 hn2 k i e he e' he'
    obtain ⟨y, hy, hx⟩ := fairTraceFrom_last hseed he e' he'
    exact lt_of_le_of_lt ((grows_reach hy).count c n) (round_count c ⟨hn1, hn2⟩ hx)
  · intro k i e he e' he' msg hmsg _ _ n hn1 hn2
    obtain ⟨y, hy, hx⟩ := fairTraceFrom_last hseed he e' he'
    exact round_delivery hx msg ((grows_reach hy).sent hmsg) n hn1 hn2
  · refine fairTraceFrom_always (fun _ _ _ _ h => by simp [hasks] at h) ?_
    exact fun y x hx => round_asksEval hx
  · refine fairTraceFrom_always (fun _ _ _ _ h => by simp [hcrh] at h) ?_
    exact fun y x hx => round_crhEval hx
  · intro k i e he e' he' dl hdl _ n hn1 hn2 hact
    obtain ⟨y, hy, hx⟩ := fairTraceFrom_last hseed he e' he'
    have hxr : I.sem.Reachable y e'.1 := reach_supp (round_reach y) _ hx
    exact round_deal hx dl ((grows_reach hy).deals hdl) n hn1 hn2
      ((grows_reach (hy.trans hxr)).act hact)
  · intro k i e he e' he'
    have h0 : segmentTraceSubtree (I.fairTraceFrom seed) k i 0 = [e] := he
    rw [h0, List.mem_singleton] at he'
    refine ⟨by rw [he'], ?_⟩
    change e.1.crh.byzCalls.length ≤ 2 ^ 128
    rw [fairTraceFrom_crhInv hbyz k e (List.mem_of_mem_extract (he ▸ List.mem_singleton_self e))]
    simp


end MvaImpl
