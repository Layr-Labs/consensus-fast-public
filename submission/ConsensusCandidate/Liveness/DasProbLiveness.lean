import ConsensusCandidate.Liveness.DasLiveness
import ConsensusCandidate.Liveness.TroHope
import ConsensusCandidate.Support.Indicators

/-!
# Liveness of Das: probabilistic termination

The probabilistic part of the liveness of `Das.impl`, following `liveness/Das.v`
(`das_prob_termination`).

The hope of a TRO instance (`troHope`) is a submartingale, is `≈ (2f + 1) / (3f + 1)` in an
instance in which no honest node has proposed, and once the ranks of the cover are revealed, it is
`0`, or `1` with a core proposer of unique maximal rank, in which case every honest node broadcasts
the value of this proposer in RBC2. The hope of a window of `k` rounds (`Das.dasHope`) combines the
hopes of its instances with `indListAtLeastTTrue 1`: it is the probability that at least one of the
`k` instances converges, assuming that they are independent. It is a submartingale since every
probabilistic step changes at most one instance, and `indListAtLeastTTrue` is affine in each entry.

Starting from a state in which every honest node has proposed, let `c` be its current round. No
honest node has proposed in the rounds `r ≥ c`, so the hope of the window `[c, c + k)` is the
uniform lower bound `indListAtLeastTTrueLowerBound 1 k dasHopeInit = 1 - (1 - dasHopeInit) ^ k`.
The deterministic part (`window_net`) shows that, unless some honest node commits, the rounds of the
window are done: every honest node receives the RBC2 outputs of every honest node, then decides.
The RBC2 inputs of honest nodes come from TRO outputs, which contain the core with its ranks. So if
the hope of a done round is positive, a core proposer has the unique maximal rank among the revealed
ranks of the cover (`tro_hope_pos_revealed`); the unrevealed ranks are in no honest output, so every
honest node broadcasts the value of this proposer in RBC2 (`das_tro_converge_revealed`) and some
honest node commits. Hence at the end of the window, some honest node has committed or the hope is
`0`, and the submartingale property gives the probability bound (`prob_of_hope`). Once an honest
node has committed, every honest node returns (`phase_term`). Unlike the Rocq proof, no assumption
on the revelation of the ranks is needed.
-/

open Byzantine Semantics

namespace Das

open MvaImplWithRbcTro

attribute [local instance_reducible] impl

/-! ### The rounds of a window, on the fair network trace -/

section Window

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusNodeAssump]
  [ConsensusCommittee] [ConsensusAssump] [AsksConfig] [TroConfig] {f : ℕ} [StandardConfig f]
  (RT : TroRefinement (DasRound.impl f))
  (hRT : ∀ st stTro, RT.refine st stTro → DasRound.DasRoundRefineTro f st stTro)
  {m : ℕ → List (Dist (Net f).State)} {bigStep smallStep : ℕ}

variable (f) in
/-- Every honest node is ready to play round `r`: it has activated round `r`, received the TRO
output of round `r - 1` and decided the rounds before. -/
def RS (r : ℕ) (s : (Net f).State) : Prop :=
  ∀ n, n ∈ participants → nodeIsByz n = false →
    r ≤ (dnode f s n).actRound ∧ (∀ ρ, r = ρ + 1 → (dnode f s n).troOutputs.lookup ρ ≠ none) ∧
    ∀ ρ, ρ + 2 ≤ r → (dnode f s n).decision ρ ≠ .undecided

include RT in
theorem RS.reach {r : ℕ} {s s' : (Net f).State} (hv : (Net f).sem.ValidState s)
    (hr : (Net f).sem.Reachable s s') (h : RS f r s) : RS f r s' := fun n hn1 hn2 =>
  ⟨le_trans (h n hn1 hn2).1 (dnode_mono RT hv hr n).2.2.2.1,
    fun ρ hρ => dnode_tro_mono RT hv hr ((h n hn1 hn2).2.1 ρ hρ),
    fun ρ hρ => (dnode_mono RT hv hr n).2.2.2.2.2.1 ρ ((h n hn1 hn2).2.2 ρ hρ)⟩

variable (f) in
/-- Round `r` is done: every honest node has received the RBC2 outputs of every honest node in round
`r`, and if they are all `v`, then some honest node has committed. -/
def Done (r : ℕ) (s : (Net f).State) : Prop :=
  (∀ n j, n ∈ participants → nodeIsByz n = false → j ∈ participants → nodeIsByz j = false →
    (dnode f s n).rbc2Outputs.lookup (r, j) ≠ none) ∧
  ∀ v, (∀ n j, n ∈ participants → nodeIsByz n = false → j ∈ participants → nodeIsByz j = false →
    (dnode f s n).rbc2Outputs.lookup (r, j) = some v) → Comm (f := f) s

include RT in
theorem Done.reach {r : ℕ} {s s' : (Net f).State} (hv : (Net f).sem.ValidState s)
    (hr : (Net f).sem.Reachable s s') (h : Done f r s) : Done f r s' := by
  refine ⟨fun n j hn1 hn2 hj1 hj2 => ?_, fun v hall => ?_⟩
  · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (h.1 n j hn1 hn2 hj1 hj2)
    rw [(dnode_mono RT hv hr n).2.1 r j y hy]
    simp
  · refine Comm.reach RT hv hr (h.2 v fun n j hn1 hn2 hj1 hj2 => ?_)
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (h.1 n j hn1 hn2 hj1 hj2)
    have := (dnode_mono RT hv hr n).2.1 r j y hy
    rw [hall n j hn1 hn2 hj1 hj2] at this
    rw [hy]
    exact this.symm

include RT in
/-- Committing: once every honest node has decided the earlier rounds and has received the RBC2
outputs of every honest node in round `r`, all equal to `v`, some honest node commits. -/
theorem phase_decide_commit (hfair : FairNetworkTrace (Net f) m bigStep smallStep)
    (hsim : Always m (MvaImplWithRBC.SimOK (J :=
        ((impl f).troX f).withIcg IndexCoverGather.impl))) :
    BoundedEventual m (fun s s' => ∀ r, (∀ n, n ∈ participants → nodeIsByz n = false →
      r ≤ (dnode f s n).actRound ∧ ∀ ρ, ρ + 1 ≤ r → (dnode f s n).decision ρ ≠ .undecided) →
      ∀ v, (∀ n j, n ∈ participants → nodeIsByz n = false → j ∈ participants →
        nodeIsByz j = false → (dnode f s n).rbc2Outputs.lookup (r, j) = some v) →
      Comm (f := f) s')
      (smallStep + 3 * (bigStep + smallStep) + smallStep) := by
  refine bounded_eventual_bounded_eventual hfair.sgt ?_ (phase_views RT hfair hsim)
    (eventually_localStep hfair)
  intro s s1 s2 hv hr1 hr2 hA hB r hR v hall
  obtain ⟨n, hn⟩ := honest_set_nonempty
  obtain ⟨hn1, hn2⟩ := MvaImplWithRbcIcg.mem_honestSet hn
  obtain ⟨t, e, he, hst, hts⟩ := hB n hn1 hn2
  have hv1 := valid_reach_valid hv hr1
  have hvt := valid_reach_valid hv1 hst
  have hrst : (Net f).sem.Reachable s t := hr1.trans hst
  have hRt : r ≤ (dnode f t n).actRound :=
    le_trans (hR n hn1 hn2).1 (dnode_mono RT hv hrst n).2.2.2.1
  have hgate : AllGate f s := fun k hk1 hk2 =>
    dnode_rbc2_gate RT hv (by rw [hall k n hk1 hk2 hn1 hn2]; simp)
  have hincl : ∀ j, j ∈ participants → nodeIsByz j = false → ∀ r' ≤ r,
      Node.ViewIncl r' (dnode f s j) (dnode f t n) := fun j hj1 hj2 r' hr' =>
    (hA r hgate (fun k hk1 hk2 => (hR k hk1 hk2).1) j n hj1 hj2 hn1 hn2 r' hr').trans
      ((dnode_mono RT hv1 hst n).2.1 r')
  have htr : ∀ j, j ∈ participants → nodeIsByz j = false → ∀ r' ≤ r,
      Node.Follows ((dnode f s j).decision r') ((dnode f t n).decideAll.decision r') :=
    fun j hj1 hj2 => Node.decision_transfer f (dnode_ok RT hv j) hRt (hincl j hj1 hj2)
  obtain ⟨u, hu1, -, hu3, hu4⟩ := Node.decideAll_prefix (dnode f t n) hRt
  have hview : ∀ j, j ∈ participants → nodeIsByz j = false →
      u.rbc2Outputs.lookup (r, j) = (dnode f s n).rbc2Outputs.lookup (r, j) := fun j hj1 hj2 => by
    have hy := hall n j hn1 hn2 hj1 hj2
    rw [hu1, hy]
    exact (dnode_mono RT hv hrst n).2.1 r j v hy
  have hdec : ∃ x, (u.decideRound r).decision r = .committed x := by
    -- the previous round is decided
    have hp : u.prevDecided r = true := by
      cases r with
      | zero => rfl
      | succ ρ =>
        obtain ⟨j0, hj0⟩ := honest_set_nonempty
        obtain ⟨hj1, hj2⟩ := MvaImplWithRbcIcg.mem_honestSet hj0
        have := (htr j0 hj1 hj2 ρ (by omega)).ne_undecided ((hR j0 hj1 hj2).2 ρ le_rfl)
        rw [← hu3 ρ (by omega)] at this
        simpa [Node.prevDecided] using this
    cases ha : u.adopted r with
    | none =>
      have e' : u.decideRound r = u.decideRoundFree r := by
        simp [Node.decideRound, Node.decideRoundAdopt, hp, ha]
      rw [e']
      refine ⟨v, Node.decideRoundFree_commit (Node.commitPre_iff_supp.2 ?_)⟩
      exact is_quorum_superset honest_set_quorum fun j hj => by
        obtain ⟨hj1, hj2⟩ := MvaImplWithRbcIcg.mem_honestSet hj
        refine Node.mem_supp.2 ⟨hj1, ?_⟩
        rw [hview j hj1 hj2, hall n j hn1 hn2 hj1 hj2]
    | some x =>
      obtain ⟨ρ, rfl, hx⟩ := Node.adopted_some ha
      rw [hu3 ρ (by omega)] at hx
      -- every honest RBC2 output of round `ρ + 1` is `x`
      have hsupp : IsQuorum (u.supp (ρ + 1) x) :=
          is_quorum_superset honest_set_quorum fun j hj => by
        obtain ⟨hj1, hj2⟩ := MvaImplWithRbcIcg.mem_honestSet hj
        have hy := hall n j hn1 hn2 hj1 hj2
        obtain ⟨hjd, hjy⟩ := rbc2_honest_compat RT hv hj2 hy
        have hf := htr j hj1 hj2 ρ (by omega)
        have hyx : v = x := by
          cases hd : (dnode f s j).decision ρ with
          | undecided => exact absurd hd hjd
          | uncommitted =>
            rw [hd] at hf
            change _ = Decision.uncommitted at hf
            rcases hx with hx | hx <;> rw [hf] at hx <;> cases hx
          | committed w =>
            rw [hd] at hf
            change _ = Decision.committed w at hf
            rw [hjy w (.inl hd)]
            rcases hx with hx | hx <;> rw [hf] at hx <;> cases hx
            rfl
          | maybeCommitted w =>
            rw [hd] at hf
            rw [hjy w (.inr hd)]
            rcases hf with hf | hf | hf <;> rcases hx with hx | hx <;> rw [hf] at hx <;>
              cases hx <;> rfl
        refine Node.mem_supp.2 ⟨hj1, ?_⟩
        rw [hview j hj1 hj2, hy, hyx]
      have e' : u.decideRound (ρ + 1) = u.setDecision (ρ + 1) (.committed x) := by
        simp [Node.decideRound, Node.decideRoundAdopt, hp, ha, Node.commitPre_iff_supp.2 hsupp]
      exact ⟨x, by rw [e', Node.decision_setDecision]⟩
  obtain ⟨x, hx⟩ := hdec
  have hl := dnode_doLocalStep f he
  have hvl := MvaImplWithRbcIcg.valid_doLocalStep (J := (impl f).troX f) hvt hn1 hn2 he
  refine ⟨n, r, x, hn1, hn2, (dnode_mono RT hvl hts n).2.2.2.2.2.2.1 r x ?_⟩
  have : (dnode f ((Net f).doLocalStep n e.1 t) n).decision r =
      (dnode f t n).decideAll.decision r := by
    simp only [Node.decision, hl.1]
  rw [this, hu4]
  exact hx

variable (f) in
/-- The outcome of round `r`: some honest node has committed, or every honest node is ready to play
round `r + 1`, and round `r - 1` is done. -/
def Out (r : ℕ) (s : (Net f).State) : Prop :=
  Comm (f := f) s ∨ (RS f (r + 1) s ∧ ∀ ρ, r = ρ + 1 → Done f ρ s)

include RT in
theorem Out.reach {r : ℕ} {s s' : (Net f).State} (hv : (Net f).sem.ValidState s)
    (hr : (Net f).sem.Reachable s s') (h : Out f r s) : Out f r s' := by
  rcases h with hc | ⟨h1, h3⟩
  · exact .inl (Comm.reach RT hv hr hc)
  · exact .inr ⟨h1.reach RT hv hr, fun ρ hρ => (h3 ρ hρ).reach RT hv hr⟩

include RT hRT in
/-- A round: once every honest node is ready to play round `r`, round `r` is played (`stage_rs`). -/
theorem stage_round (hcore : coreSize = 2 * f + 1)
    (hfair : FairNetworkTrace (Net f) m bigStep smallStep)
    (hsim : Always m (MvaImplWithRBC.SimOK (J := ((impl f).troX f).withIcg IndexCoverGather.impl)))
    {mX : ℕ → List (Dist ((impl f).troX f).State)}
    (sgtX : SegmentTrace ((impl f).troX f).probSem mX)
    (hrefX : SgtRefinement m mX MvaImplWithRbcIcg.RelX)
    (hrecons : ∀ q, IsQuorum q → IsReconsQuorum q)
    {voteDelay : ℕ} (hmva : BoundedEventual m (MvaSpread f) voteDelay) (r : ℕ) :
    BoundedEventual m (fun s s' => AllProp f s → RS f r s → Out f r s')
      (rsDelay bigStep smallStep voteDelay) := by
  have hpo := stage_po RT hRT hfair hsim sgtX hrefX hrecons hmva
  cases r with
  | zero =>
    have c := bounded_eventual_bounded_eventual hfair.sgt
      (C := fun s s' => AllProp f s → RS f 0 s → Out f 0 s')
      (fun s s1 s2 hv hr1 hr2 hA hB hp _ => by
        have hv1 := valid_reach_valid hv hr1
        rcases hA hp (fun n _ _ => ⟨Nat.zero_le _, fun ρ h => absurd h (by omega)⟩) with
          hc | hout
        · exact .inl (Comm.reach RT hv1 hr2 hc)
        · refine .inr ⟨fun n hn1 hn2 => ⟨hB 0 hout n hn1 hn2, fun ρ hρ => ?_,
            fun ρ hρ => absurd hρ (by omega)⟩, fun ρ h => absurd h (by omega)⟩
          obtain rfl : ρ = 0 := by omega
          exact dnode_tro_mono RT hv1 hr2 (hout n hn1 hn2))
      (hpo 0) (phase_advance RT hfair)
    refine bounded_eventual_extension hfair.sgt
      (fun s s' s'' hv hr1 hr2 hA hp hrs => (hA hp hrs).reach RT (valid_reach_valid hv hr1) hr2)
      c ?_
    unfold rsDelay
    omega
  | succ ρ =>
    let Pre : (Net f).State → Prop := fun s => AllProp f s ∧ RS f (ρ + 1) s
    have c1 := bounded_eventual_imp hfair.sgt (B := fun s s1 => Pre s →
        ∀ n j, n ∈ participants → nodeIsByz n = false → j ∈ participants →
          nodeIsByz j = false → (dnode f s1 n).rbc2Outputs.lookup (ρ, j) ≠ none)
      (fun s s1 hv hr hA ⟨_, hpre⟩ => hA ρ fun n hn1 hn2 =>
        ⟨le_trans (Nat.le_succ ρ) (hpre n hn1 hn2).1, (hpre n hn1 hn2).2.1 ρ rfl⟩)
      (phase_rbc2_all RT hcore hfair hsim hmva)
    have c2 := bounded_eventual_bounded_eventual hfair.sgt
      (C := fun s s2 => Pre s → (∀ n, n ∈ participants → nodeIsByz n = false →
        (dnode f s2 n).decision ρ ≠ .undecided) ∧ Done f ρ s2)
      (fun s s1 s2 hv hr1 hr2 hA hB hpre => by
        have hv1 := valid_reach_valid hv hr1
        have hout := hA hpre
        have hR : ∀ n, n ∈ participants → nodeIsByz n = false →
            ρ ≤ (dnode f s1 n).actRound ∧ ∀ ρ', ρ' + 1 ≤ ρ →
              (dnode f s1 n).decision ρ' ≠ .undecided := fun n hn1 hn2 =>
          ⟨le_trans (Nat.le_succ ρ) (le_trans (hpre.2 n hn1 hn2).1
            (dnode_mono RT hv hr1 n).2.2.2.1),
            fun ρ' hρ' => (dnode_mono RT hv hr1 n).2.2.2.2.2.1 ρ'
              ((hpre.2 n hn1 hn2).2.2 ρ' (by omega))⟩
        refine ⟨hB.1 ρ hR hout, fun n j hn1 hn2 hj1 hj2 => ?_, fun v hall =>
          hB.2 ρ hR v fun n j hn1 hn2 hj1 hj2 => ?_⟩
        · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (hout n j hn1 hn2 hj1 hj2)
          rw [(dnode_mono RT hv1 hr2 n).2.1 ρ j y hy]
          simp
        · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (hout n j hn1 hn2 hj1 hj2)
          have := (dnode_mono RT hv1 hr2 n).2.1 ρ j y hy
          rw [hall n j hn1 hn2 hj1 hj2] at this
          rw [hy]
          exact this.symm)
      c1 (be_and (phase_decide RT hfair hsim) (phase_decide_commit RT hfair hsim))
    have c3 := bounded_eventual_bounded_eventual hfair.sgt
      (C := fun s s3 => Pre s → Comm (f := f) s3 ∨ (
        (∀ n, n ∈ participants → nodeIsByz n = false →
          (dnode f s3 n).troOutputs.lookup (ρ + 1) ≠ none) ∧ Done f ρ s3 ∧
        ∀ n, n ∈ participants → nodeIsByz n = false → ∀ ρ' ≤ ρ,
          (dnode f s3 n).decision ρ' ≠ .undecided))
      (fun s s2 s3 hv hr1 hr2 hA hB hpre => by
        have hv2 := valid_reach_valid hv hr1
        obtain ⟨hdec, hdone⟩ := hA hpre
        have hdec' : ∀ n, n ∈ participants → nodeIsByz n = false → ∀ ρ' ≤ ρ,
            (dnode f s2 n).decision ρ' ≠ .undecided := fun n hn1 hn2 ρ' hρ' => by
          rcases Nat.lt_or_eq_of_le hρ' with hlt | rfl
          · exact (dnode_mono RT hv hr1 n).2.2.2.2.2.1 ρ' ((hpre.2 n hn1 hn2).2.2 ρ' (by omega))
          · exact hdec n hn1 hn2
        rcases hB (hpre.1.reach RT hv hr1) (fun n hn1 hn2 =>
            ⟨le_trans (hpre.2 n hn1 hn2).1 (dnode_mono RT hv hr1 n).2.2.2.1, fun ρ' hρ' => by
              obtain rfl : ρ' = ρ := by omega
              exact hdec n hn1 hn2⟩) with hc | hout
        · exact .inl hc
        · exact .inr ⟨hout, hdone.reach RT hv2 hr2, fun n hn1 hn2 ρ' hρ' =>
            (dnode_mono RT hv2 hr2 n).2.2.2.2.2.1 ρ' (hdec' n hn1 hn2 ρ' hρ')⟩)
      c2 (hpo (ρ + 1))
    have c4 := bounded_eventual_bounded_eventual hfair.sgt
      (C := fun s s4 => Pre s → Out f (ρ + 1) s4)
      (fun s s3 s4 hv hr1 hr2 hA hB hpre => by
        have hv3 := valid_reach_valid hv hr1
        rcases hA hpre with hc | ⟨hout, hdone, hdec⟩
        · exact .inl (Comm.reach RT hv3 hr2 hc)
        · refine .inr ⟨fun n hn1 hn2 => ⟨hB (ρ + 1) hout n hn1 hn2, fun ρ' hρ' => ?_,
            fun ρ' hρ' => (dnode_mono RT hv3 hr2 n).2.2.2.2.2.1 ρ'
              (hdec n hn1 hn2 ρ' (by omega))⟩, fun ρ' hρ' => ?_⟩
          · obtain rfl : ρ' = ρ + 1 := by omega
            exact dnode_tro_mono RT hv3 hr2 (hout n hn1 hn2)
          · obtain rfl : ρ' = ρ := by omega
            exact hdone.reach RT hv3 hr2)
      c3 (phase_advance RT hfair)
    have e : lockDelay bigStep smallStep voteDelay + (smallStep + 3 * (bigStep + smallStep)) +
        (smallStep + 3 * (bigStep + smallStep) + smallStep) + poDelay bigStep smallStep voteDelay +
        smallStep = rsDelay bigStep smallStep voteDelay := rfl
    rw [e] at c4
    exact bounded_eventual_imp hfair.sgt (fun s s' _ _ h hp hrs => h ⟨hp, hrs⟩) c4

include RT hRT in
/-- `j` rounds, from round `R`. -/
theorem stage_iter (hcore : coreSize = 2 * f + 1)
    (hfair : FairNetworkTrace (Net f) m bigStep smallStep)
    (hsim : Always m (MvaImplWithRBC.SimOK (J := ((impl f).troX f).withIcg IndexCoverGather.impl)))
    {mX : ℕ → List (Dist ((impl f).troX f).State)}
    (sgtX : SegmentTrace ((impl f).troX f).probSem mX)
    (hrefX : SgtRefinement m mX MvaImplWithRbcIcg.RelX)
    (hrecons : ∀ q, IsQuorum q → IsReconsQuorum q)
    {voteDelay : ℕ} (hmva : BoundedEventual m (MvaSpread f) voteDelay) (j R : ℕ) :
    BoundedEventual m (fun s s' => AllProp f s → RS f R s → Comm (f := f) s' ∨
      (RS f (R + j) s' ∧ ∀ i < j, ∀ ρ, R + i = ρ + 1 → Done f ρ s'))
      (j * rsDelay bigStep smallStep voteDelay) := by
  induction j with
  | zero =>
    exact bounded_eventual_imp hfair.sgt
      (fun s s' hv hr _ _ hrs => .inr ⟨hrs.reach RT hv hr, fun i hi => absurd hi (by omega)⟩)
      (be_true _)
  | succ j ih =>
    rw [Nat.succ_mul]
    refine bounded_eventual_bounded_eventual hfair.sgt ?_ ih
      (stage_round RT hRT hcore hfair hsim sgtX hrefX hrecons hmva (R + j))
    intro s s1 s2 hv hr1 hr2 hA hB hp hrs
    have hv1 := valid_reach_valid hv hr1
    rcases hA hp hrs with hc | ⟨hrs1, hall⟩
    · exact .inl (Comm.reach RT hv1 hr2 hc)
    rcases hB (hp.reach RT hv hr1) hrs1 with hc | ⟨hrs2, hdone⟩
    · exact .inl hc
    refine .inr ⟨hrs2, fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact fun ρ hρ => (hall i hlt ρ hρ).reach RT hv1 hr2
    · exact hdone

include RT hRT in
/-- Catching up (`stage_cu`): once some honest node has received the TRO output of round `ρ`, every
honest node is ready to play round `ρ + 1`, unless some honest node commits. -/
theorem stage_catch (hcore : coreSize = 2 * f + 1)
    (hfair : FairNetworkTrace (Net f) m bigStep smallStep)
    (hsim : Always m (MvaImplWithRBC.SimOK (J := ((impl f).troX f).withIcg IndexCoverGather.impl)))
    {mX : ℕ → List (Dist ((impl f).troX f).State)}
    (sgtX : SegmentTrace ((impl f).troX f).probSem mX)
    (hrefX : SgtRefinement m mX MvaImplWithRbcIcg.RelX)
    (hrecons : ∀ q, IsQuorum q → IsReconsQuorum q)
    {voteDelay : ℕ} (hmva : BoundedEventual m (MvaSpread f) voteDelay) (ρ : ℕ) :
    BoundedEventual m (fun s s' => AllProp f s → (∃ k, k ∈ participants ∧ nodeIsByz k = false ∧
      (dnode f s k).troOutputs.lookup ρ ≠ none) → Comm (f := f) s' ∨ RS f (ρ + 1) s')
      (cuDelay bigStep smallStep voteDelay) := by
  let Dec : (Net f).State → Prop := fun s => ∀ n, n ∈ participants → nodeIsByz n = false →
    ∀ ρ', ρ = ρ' + 1 → ∀ ρ'' ≤ ρ', (dnode f s n).decision ρ'' ≠ .undecided
  have cact := bounded_eventual_imp hfair.sgt (B := fun s s1 => AllProp f s →
      (∃ k, k ∈ participants ∧ nodeIsByz k = false ∧ (dnode f s k).troOutputs.lookup ρ ≠ none) →
      (∀ n, n ∈ participants → nodeIsByz n = false → ρ ≤ (dnode f s1 n).actRound) ∧
      ∃ p, p ∈ participants ∧ nodeIsByz p = false ∧ ∀ ρ', ρ = ρ' + 1 → ∀ ρ'' ≤ ρ',
        (dnode f s1 p).decision ρ'' ≠ .undecided)
    (fun s s1 hv hr hA _ ⟨k, _, hk2, hk⟩ => by
      obtain ⟨wq, hwq, hwp⟩ := tro_core_facts RT hv hcore hk2 hk
      obtain ⟨p, hp, -⟩ := weak_quorum_exists_honest hwq
      obtain ⟨hp1, hp2, -, hp4⟩ := hwp p hp
      exact ⟨hA ρ ⟨wq, hwq, fun q hq => ⟨(hwp q hq).1, (hwp q hq).2.1, (hwp q hq).2.2.1⟩⟩,
        p, hp1, hp2, fun ρ' hρ ρ'' hle => (dnode_mono RT hv hr p).2.2.2.2.2.1 ρ''
          ((dnode_ok RT hv p).decided_le (hp4 ρ' hρ) hle)⟩)
    (phase_act RT hfair)
  have c1 := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s1 => AllProp f s →
      (∃ k, k ∈ participants ∧ nodeIsByz k = false ∧ (dnode f s k).troOutputs.lookup ρ ≠ none) →
      AllGate f s1 ∧
      (∀ n, n ∈ participants → nodeIsByz n = false → ρ ≤ (dnode f s1 n).actRound) ∧
      ∃ p, p ∈ participants ∧ nodeIsByz p = false ∧ ∀ ρ', ρ = ρ' + 1 → ∀ ρ'' ≤ ρ',
        (dnode f s1 p).decision ρ'' ≠ .undecided)
    (fun s s0 s1 hv hr0 hr1 hA hB hp hk => by
      have hv0 := valid_reach_valid hv hr0
      refine ⟨(hA hp).reach RT hv0 hr1, hB (hp.reach RT hv hr0) ?_⟩
      obtain ⟨k, hk1, hk2, hout⟩ := hk
      exact ⟨k, hk1, hk2, dnode_tro_mono RT hv hr0 hout⟩)
    (phase_bootstrap RT hfair hmva) cact
  have c2 := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s2 => AllProp f s →
      (∃ k, k ∈ participants ∧ nodeIsByz k = false ∧ (dnode f s k).troOutputs.lookup ρ ≠ none) →
      (∀ n, n ∈ participants → nodeIsByz n = false → ρ ≤ (dnode f s2 n).actRound) ∧ Dec s2)
    (fun s s1 s2 hv hr1 hr2 hA hB hp hk => by
      obtain ⟨hgate, hact, p, hp1, hp2, hdec⟩ := hA hp hk
      have hv1 := valid_reach_valid hv hr1
      refine ⟨fun n hn1 hn2 => le_trans (hact n hn1 hn2) (dnode_mono RT hv1 hr2 n).2.2.2.1,
        fun n hn1 hn2 ρ' hρ ρ'' hle => ?_⟩
      exact (hB (ρ - 1) hgate (fun k hk1 hk2 => le_trans (Nat.sub_le ρ 1) (hact k hk1 hk2)) p n hp1
        hp2 hn1 hn2 ρ'' (by omega)).ne_undecided (hdec ρ' hρ ρ'' hle))
    c1 (phase_follows RT hfair hsim)
  have c3 := bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s3 => AllProp f s →
      (∃ k, k ∈ participants ∧ nodeIsByz k = false ∧ (dnode f s k).troOutputs.lookup ρ ≠ none) →
      (Comm (f := f) s3 ∨ ∀ n, n ∈ participants → nodeIsByz n = false →
        (dnode f s3 n).troOutputs.lookup ρ ≠ none) ∧ Dec s3)
    (fun s s2 s3 hv hr1 hr2 hA hB hp hk => by
      obtain ⟨hact, hdec⟩ := hA hp hk
      have hv2 := valid_reach_valid hv hr1
      refine ⟨hB (hp.reach RT hv hr1) fun n hn1 hn2 => ⟨hact n hn1 hn2, fun ρ' hρ' =>
        hdec n hn1 hn2 ρ' hρ' ρ' le_rfl⟩, fun n hn1 hn2 ρ' hρ ρ'' hle =>
        (dnode_mono RT hv2 hr2 n).2.2.2.2.2.1 ρ'' (hdec n hn1 hn2 ρ' hρ ρ'' hle)⟩)
    c2 (stage_po RT hRT hfair hsim sgtX hrefX hrecons hmva ρ)
  exact bounded_eventual_bounded_eventual hfair.sgt
    (C := fun s s4 => AllProp f s →
      (∃ k, k ∈ participants ∧ nodeIsByz k = false ∧ (dnode f s k).troOutputs.lookup ρ ≠ none) →
      Comm (f := f) s4 ∨ RS f (ρ + 1) s4)
    (fun s s3 s4 hv hr1 hr2 hA hB hp hk => by
      obtain ⟨hout, hdec⟩ := hA hp hk
      have hv3 := valid_reach_valid hv hr1
      rcases hout with hc | hout
      · exact .inl (Comm.reach RT hv3 hr2 hc)
      · refine .inr fun n hn1 hn2 => ⟨hB ρ hout n hn1 hn2, fun ρ' hρ' => ?_, fun ρ'' hρ'' => ?_⟩
        · obtain rfl : ρ' = ρ := by omega
          exact dnode_tro_mono RT hv3 hr2 (hout n hn1 hn2)
        · exact (dnode_mono RT hv3 hr2 n).2.2.2.2.2.1 ρ''
            (hdec n hn1 hn2 (ρ - 1) (by omega) ρ'' (by omega)))
    c3 (phase_advance RT hfair)

include RT hRT in
/-- The start of a window: within `cuDelay`, some honest node commits, or every honest node is
ready to play a round `R` with `maxAct ≤ R ≤ maxAct + 1`. -/
theorem stage_start (hcore : coreSize = 2 * f + 1)
    (hfair : FairNetworkTrace (Net f) m bigStep smallStep)
    (hsim : Always m (MvaImplWithRBC.SimOK (J := ((impl f).troX f).withIcg IndexCoverGather.impl)))
    {mX : ℕ → List (Dist ((impl f).troX f).State)}
    (sgtX : SegmentTrace ((impl f).troX f).probSem mX)
    (hrefX : SgtRefinement m mX MvaImplWithRbcIcg.RelX)
    (hrecons : ∀ q, IsQuorum q → IsReconsQuorum q)
    {voteDelay : ℕ} (hmva : BoundedEventual m (MvaSpread f) voteDelay) :
    BoundedEventual m (fun s s' => AllProp f s → Comm (f := f) s' ∨
      ∃ R, maxAct f s ≤ R ∧ R ≤ maxAct f s + 1 ∧ RS f R s')
      (cuDelay bigStep smallStep voteDelay) := by
  refine bounded_eventual_imp hfair.sgt ?_
    (be_forall fun ρ => stage_catch RT hRT hcore hfair hsim sgtX hrefX hrecons hmva ρ)
  intro s s' hv hr h hp
  have hz : maxAct f s = 0 → Comm (f := f) s' ∨
      ∃ R, maxAct f s ≤ R ∧ R ≤ maxAct f s + 1 ∧ RS f R s' := fun h0 =>
    .inr ⟨0, by omega, by omega, fun n _ _ => ⟨Nat.zero_le _, fun ρ h => absurd h (by omega),
      fun ρ h => absurd h (by omega)⟩⟩
  rcases maxAct_cases s with hm | ⟨a, ha, hma⟩
  · exact hz hm
  obtain ⟨ha1, ha2⟩ := MvaImplWithRbcIcg.mem_honestSet ha
  rcases dnode_just RT hv ha2 with h0 | ⟨k, hk1, hk2, hk, hout⟩
  · exact hz (by omega)
  rw [hma] at hk
  by_cases h0 : maxAct f s = 0
  · exact hz h0
  -- the TRO output of round `troMaxRound - 1` was proposed by honest nodes, which activated it
  obtain ⟨wq, hwq, hwp⟩ := tro_core_facts RT hv hcore hk2 hout
  obtain ⟨p, hpw, -⟩ := weak_quorum_exists_honest hwq
  have hub := le_trans (hwp p hpw).2.2.1 (le_maxAct (s := s)
    ((honest_set_correct p).2 ⟨(hwp p hpw).1, (node_is_byz_false p).1 (hwp p hpw).2.1⟩))
  rcases h _ hp ⟨k, hk1, hk2, hout⟩ with hc | hrs
  · exact .inl hc
  · exact .inr ⟨_, by omega, by omega, hrs⟩

/-- The time of a window of `k` rounds. -/
def windowDelay (bigStep smallStep voteDelay k : ℕ) : ℕ :=
  cuDelay bigStep smallStep voteDelay + (k + 2) * rsDelay bigStep smallStep voteDelay

include RT hRT in
/-- A window of `k` rounds: within `windowDelay`, some honest node commits, or the rounds
`maxAct + 1 ≤ x < maxAct + 1 + k` are done. -/
theorem window_net (hcore : coreSize = 2 * f + 1)
    (hfair : FairNetworkTrace (Net f) m bigStep smallStep)
    (hsim : Always m (MvaImplWithRBC.SimOK (J := ((impl f).troX f).withIcg IndexCoverGather.impl)))
    {mX : ℕ → List (Dist ((impl f).troX f).State)}
    (sgtX : SegmentTrace ((impl f).troX f).probSem mX)
    (hrefX : SgtRefinement m mX MvaImplWithRbcIcg.RelX)
    (hrecons : ∀ q, IsQuorum q → IsReconsQuorum q)
    {voteDelay : ℕ} (hmva : BoundedEventual m (MvaSpread f) voteDelay) (k : ℕ) :
    BoundedEventual m (fun s s' => AllProp f s → Comm (f := f) s' ∨
      ∀ x, maxAct f s + 1 ≤ x → x < maxAct f s + 1 + k → Done f x s')
      (windowDelay bigStep smallStep voteDelay k) := by
  refine bounded_eventual_bounded_eventual hfair.sgt ?_
    (stage_start RT hRT hcore hfair hsim sgtX hrefX hrecons hmva)
    (be_forall fun R => stage_iter RT hRT hcore hfair hsim sgtX hrefX hrecons hmva (k + 2) R)
  intro s s1 s2 hv hr1 hr2 hA hB hp
  have hv1 := valid_reach_valid hv hr1
  rcases hA hp with hc | ⟨R, hR1, hR2, hrs⟩
  · exact .inl (Comm.reach RT hv1 hr2 hc)
  rcases hB R (hp.reach RT hv hr1) hrs with hc | ⟨-, hall⟩
  · exact .inl hc
  exact .inr fun x hx1 hx2 => hall (x + 1 - R) (by omega) x (by omega)

end Window

/-! ### Probabilistic lemmas -/

section ProbLemmas

/-- The expectation of `F ≤ 1` is at most the probability of `F ≠ 0`. -/
theorem sum_le_sum_filter_ne_zero {State : Type*} (F : State → ℚ) :
    ∀ d : Dist State, (∀ x ∈ d, 0 ≤ x.2 ∧ F x.1 ≤ 1) →
      (d.map fun x => F x.1 * x.2).sum ≤
        ((d.filter fun x => decide (F x.1 ≠ 0)).map Prod.snd).sum
  | [] => fun _ => by simp
  | a :: d => fun h => by
    have ih := sum_le_sum_filter_ne_zero F d fun x hx => h x (List.mem_cons_of_mem a hx)
    obtain ⟨ha1, ha2⟩ := h a List.mem_cons_self
    by_cases hF : F a.1 = 0
    · simp only [List.map_cons, List.sum_cons, List.filter_cons, hF, ne_eq, not_true_eq_false,
        decide_false, Bool.false_eq_true, ite_false, zero_mul, zero_add]
      exact ih
    · simp only [List.map_cons, List.sum_cons, List.filter_cons, hF, ne_eq, not_false_eq_true,
        decide_true, ite_true]
      nlinarith

/-- A probabilistic lower bound from a submartingale `F s` (the hope, relative to the start state
`s`) bounded by `1`: if `p ≤ F s s` initially, and deterministically the states reached in `t`
time steps satisfy `Q` or have hope `0`, then `Q` holds with probability at least `p`. -/
theorem prob_of_hope {State : Type*} {sem : Semantics State} {P : ProbSemantics sem}
    {m : ℕ → List (Dist State)} (sgt : SegmentTrace P m) {Pre Q : State → Prop}
    (F : State → State → ℚ) {p : ℚ} {t : ℕ}
    (hsm : ∀ s st D, sem.ValidState st → P.transition st D →
      F s st ≤ (D.map fun e => F s e.1 * e.2).sum)
    (hle : ∀ s st, sem.ValidState st → F s st ≤ 1)
    (hlow : ∀ s, sem.ValidState s → Pre s → p ≤ F s s) (hp1 : p ≤ 1)
    (hdet : BoundedEventual m (fun s s' => Pre s → Q s' ∨ F s s' = 0) t) :
    BoundedProbEventual m (fun s s' => Pre s → Q s') p t := by
  intro k i e he
  obtain ⟨hv, hw⟩ := segment_trace_elem_valid sgt he
  have hreach := segment_trace_subtree_reachable (t := t) sgt he
  have hpos := ProbSemantics.reachable_dist_nonneg (P := P) (fun x hx => by
    rw [List.mem_singleton.1 hx]; exact hw) hreach
  have hval := ProbSemantics.reachable_dist_state_valid (P := P) (fun x hx => by
    rw [List.mem_singleton.1 hx]; exact hv) hreach
  by_cases hpre : Pre e.1
  · refine ⟨(segmentTraceSubtree m k i t).filter fun x => decide (F e.1 x.1 ≠ 0),
      List.filter_sublist, fun x hx _ => ?_, ?_⟩
    · obtain ⟨hxd, hxF⟩ := List.mem_filter.1 hx
      rcases hdet k i e he x hxd hpre with h | h
      · exact h
      · simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true,
          decide_eq_false_iff_not] at hxF
        exact absurd h hxF
    · have hmono := ProbSemantics.reachable_dist_submartingale_mono' (P := P) (F e.1)
        (fun st D hv h => hsm e.1 st D hv h)
        (fun x hx => by rw [List.mem_singleton.1 hx]; exact hw)
        (fun x hx => by rw [List.mem_singleton.1 hx]; exact hv) hreach
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hmono
      calc p * e.2 ≤ F e.1 e.1 * e.2 := mul_le_mul_of_nonneg_right (hlow _ hv hpre) hw
        _ ≤ _ := hmono
        _ ≤ _ := sum_le_sum_filter_ne_zero (F e.1) _ fun x hx =>
          ⟨hpos x hx, hle _ _ (hval x hx)⟩
  · refine ⟨segmentTraceSubtree m k i t, List.Sublist.refl _, fun x _ h => absurd h hpre, ?_⟩
    rw [segment_trace_subtree_prob_sum sgt he]
    nlinarith

theorem sum_affine {α : Type*} (D : List (α × ℚ)) (a : α → ℚ) (X Y : ℚ) :
    (D.map fun e => (a e.1 * X + (1 - a e.1) * Y) * e.2).sum =
      (X - Y) * (D.map fun e => a e.1 * e.2).sum + Y * (D.map Prod.snd).sum := by
  induction D with
  | nil => simp
  | cons x D ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- `indListAtLeastTTrue` of a list of hopes, of which the step changes at most the one of index
`R`, is a submartingale. -/
theorem ind_list_submartingale {α : Type*} (t : ℕ) (L : List ℕ) (hL : L.Nodup) (R : ℕ)
    (g : ℕ → ℚ) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) (D : List (α × ℚ)) (G : α → ℕ → ℚ)
    (hG : ∀ e ∈ D, ∀ i, i ≠ R → G e.1 i = g i) (hsum : (D.map Prod.snd).sum = 1)
    (hsub : g R ≤ (D.map fun e => G e.1 R * e.2).sum) :
    indListAtLeastTTrue t (L.map g) ≤
      (D.map fun e => indListAtLeastTTrue t (L.map (G e.1)) * e.2).sum := by
  by_cases hR : R ∈ L
  · obtain ⟨A, B, rfl⟩ := List.append_of_mem hR
    have hnR : R ∉ A ++ B := (List.nodup_cons.1 (List.nodup_middle.1 hL)).1
    have hmap : ∀ h : ℕ → ℚ, (A ++ R :: B).map h = A.map h ++ [h R] ++ B.map h := by
      intro h; simp
    have hlin : ∀ h : ℕ → ℚ, (∀ i ∈ A ++ B, h i = g i) →
        indListAtLeastTTrue t ((A ++ R :: B).map h) =
          h R * indListAtLeastTTrue (t - 1) ((A ++ B).map g) +
            (1 - h R) * indListAtLeastTTrue t ((A ++ B).map g) := by
      intro h hh
      rw [hmap, ind_list_at_least_t_true_linear, ← List.map_append, List.map_congr_left hh]
    have hX := ind_list_at_least_t_true_mono (t - 1) t ((A ++ B).map g) (by omega)
      (fun q hq => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hq; exact hg i)
    rw [hlin g fun _ _ => rfl]
    rw [List.map_congr_left (l := D) (g := fun e => (G e.1 R *
        indListAtLeastTTrue (t - 1) ((A ++ B).map g) +
        (1 - G e.1 R) * indListAtLeastTTrue t ((A ++ B).map g)) * e.2)
      (fun e he => by
        rw [hlin (G e.1) fun i hi => hG e he i fun h => hnR (h ▸ hi)])]
    rw [sum_affine D (fun a => G a R), hsum]
    nlinarith
  · have : ∀ e ∈ D, L.map (G e.1) = L.map g := fun e he =>
      List.map_congr_left fun i hi => hG e he i fun h => hR (h ▸ hi)
    rw [List.map_congr_left (l := D) (g := fun e => indListAtLeastTTrue t (L.map g) * e.2)
      (fun e he => by rw [this e he]), List.sum_map_mul_left, hsum, mul_one]

theorem ind_list_zero (t : ℕ) : ∀ l : List ℚ, (∀ q ∈ l, q = 0) → indListAtLeastTTrue (t + 1) l = 0
  | [] => fun _ => rfl
  | q :: l => fun h => by
    rw [ind_list_at_least_t_true_cons', h q List.mem_cons_self,
      ind_list_zero t l fun x hx => h x (List.mem_cons_of_mem q hx)]
    ring

end ProbLemmas

/-! ### The hope of a window of rounds -/

section Hope

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusNodeAssump]
  [ConsensusCommittee] [ConsensusAssump] [AsksConfig] [TroConfig] {f : ℕ} [StandardConfig f]

/-- The hope of a TRO instance in which no honest node has proposed (`das_hope_initial_value`). -/
def dasHopeInit : ℚ := hopeG rankLim coreSize (participants.dedup.length - coreSize) 0

omit [ConsensusValSerial] [ConsensusNodeAssump] [ConsensusCommittee] [ConsensusAssump] [AsksConfig]
  [StandardConfig f] in
theorem troHope_init : troHope TroInst.init = dasHopeInit := rfl

omit [ConsensusInputConfig] [ConsensusValSerial] [ConsensusNodeAssump] [ConsensusAssump]
  [AsksConfig] in
/-- With a core of size `2f + 1` among `3f + 1` participants, the initial hope is `g(2f + 1, f, 0)`,
which is `≈ (2f + 1) / (3f + 1)`. -/
theorem dasHopeInit_eq (hcore : coreSize = 2 * f + 1) :
    (dasHopeInit : ℚ) = hopeG rankLim (2 * f + 1) f 0 := by
  unfold dasHopeInit
  rw [List.Nodup.dedup (byzantine_participant_nodup f), byzantine_participant_len f, hcore]
  congr 1
  omega

omit [ConsensusValSerial] [ConsensusCommittee] [ConsensusAssump] [AsksConfig]
  [StandardConfig f] in
theorem dasHopeInit_bounds : 0 ≤ (dasHopeInit : ℚ) ∧ (dasHopeInit : ℚ) ≤ 1 := by
  rw [← troHope_init]
  exact ⟨tro_hope_ge_0 _, tro_hope_le_1 _ .init⟩

omit [ConsensusValSerial] [ConsensusNodeAssump] [ConsensusCommittee] [ConsensusAssump] [AsksConfig]
  [StandardConfig f] in
/-- The hope of a TRO instance depends only on its core, cover and ranks. -/
theorem troHope_congr {a b : TroInst} (h1 : a.core = b.core) (h2 : a.cover = b.cover)
    (h3 : a.ranks = b.ranks) : troHope a = troHope b := by
  unfold troHope
  rw [h1, h2, h3]

omit [ConsensusValSerial] [ConsensusNodeAssump] [ConsensusCommittee] [ConsensusAssump] [AsksConfig]
  [StandardConfig f] in
theorem troHope_update {st : TroState} {r : TroId} {i : TroInst}
    (h : troHope i = troHope (st.inst r)) (r' : TroId) :
    troHope ((st.update r i).inst r') = troHope (st.inst r') := by
  by_cases hr : r' = r
  · subst hr
    rw [TroState.inst_update_eq, h]
  · rw [TroState.inst_update_ne _ _ _ _ hr]

omit [ConsensusValSerial] [ConsensusNodeAssump] [ConsensusCommittee] [ConsensusAssump] [AsksConfig]
  [StandardConfig f] in
theorem troHope_voteAll (nid : ℕ) (reqs : List (TroId × ConsensusVal)) :
    ∀ (st : TroState) (r' : TroId),
      troHope ((st.voteAll nid reqs).inst r') = troHope (st.inst r') := by
  induction reqs with
  | nil => exact fun _ _ => rfl
  | cons q reqs ih =>
    intro st r'
    change troHope ((TroState.voteAll nid reqs _).inst r') = _
    rw [ih]
    dsimp only
    split_ifs
    · exact troHope_update (st := st) (r := q.1) (i := (st.inst q.1).addValidVote nid q.2)
        (troHope_congr rfl rfl rfl) r'
    · rfl

omit [ConsensusValSerial] [ConsensusNodeAssump] [ConsensusCommittee] [ConsensusAssump] [AsksConfig]
  [StandardConfig f] in
theorem troHope_proposeAll (nid : ℕ) (reqs : List (TroId × ConsensusVal)) :
    ∀ (st : TroState) (r' : TroId),
      troHope ((st.proposeAll nid reqs).inst r') = troHope (st.inst r') := by
  induction reqs with
  | nil => exact fun _ _ => rfl
  | cons q reqs ih =>
    intro st r'
    change troHope ((TroState.proposeAll nid reqs _).inst r') = _
    rw [ih]
    dsimp only
    split_ifs
    · exact troHope_update (st := st) (r := q.1) (i := (st.inst q.1).propose nid q.2)
        (troHope_congr rfl rfl rfl) r'
    · rfl

variable (f) in
/-- The hope of the window of rounds `[N, N + k)` (`das_hope 1`): the probability that at least one
of the TRO instances of the window converges. -/
def dasHope (N k : ℕ) (st : (impl f).State) : ℚ :=
  indListAtLeastTTrue 1 ((List.range' N k).map fun r => troHope (st.2.inst r))

omit [ConsensusAssump] in
theorem troHope_bounds {st : (impl f).State} (hval : (impl f).sem.ValidState st) (r : TroId) :
    0 ≤ troHope (st.2.inst r) ∧ troHope (st.2.inst r) ≤ 1 :=
  ⟨tro_hope_ge_0 _, tro_hope_le_1 _ (tro_state_valid_inst ((impl f).tro_valid_of_valid hval) r)⟩

omit [ConsensusAssump] in
theorem dasHope_bounds {st : (impl f).State} (hval : (impl f).sem.ValidState st) (N k : ℕ) :
    0 ≤ dasHope f N k st ∧ dasHope f N k st ≤ 1 :=
  ind_list_at_least_t_true_pos _ _ fun q hq => by
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hq
    exact troHope_bounds hval r

omit [ConsensusAssump] in
/-- The hope of a window is a submartingale (`das_hope_submartingale`): every probabilistic step
changes the hope of at most one TRO instance, whose hope is a submartingale. -/
theorem dasHope_submartingale (N k : ℕ) {st : (impl f).State} {D : Dist (impl f).State}
    (hval : (impl f).sem.ValidState st) (hstep : (impl f).probSem.transition st D) :
    dasHope f N k st ≤ (D.map fun e => dasHope f N k e.1 * e.2).sum := by
  suffices h : ∃ R, (∀ e ∈ D, ∀ i, i ≠ R → troHope (e.1.2.inst i) = troHope (st.2.inst i)) ∧
      (D.map Prod.snd).sum = 1 ∧
      troHope (st.2.inst R) ≤ (D.map fun e => troHope (e.1.2.inst R) * e.2).sum by
    obtain ⟨R, h1, h2, h3⟩ := h
    exact ind_list_submartingale 1 _ List.nodup_range' R (fun i => troHope (st.2.inst i))
      (troHope_bounds hval) D (fun x i => troHope (x.2.inst i)) h1 h2 h3
  have hsame : ∀ D : Dist (impl f).State, (D.map Prod.snd).sum = 1 →
      (∀ e ∈ D, ∀ i, troHope (e.1.2.inst i) = troHope (st.2.inst i)) →
      ∃ R, (∀ e ∈ D, ∀ i, i ≠ R → troHope (e.1.2.inst i) = troHope (st.2.inst i)) ∧
        (D.map Prod.snd).sum = 1 ∧
        troHope (st.2.inst R) ≤ (D.map fun e => troHope (e.1.2.inst R) * e.2).sum :=
    fun D hs he => ⟨0, fun e he' i _ => he e he' i, hs, by
      rw [List.map_congr_left (g := fun e => troHope (st.2.inst 0) * e.2)
        (fun e he' => by rw [he e he' 0]), List.sum_map_mul_left, hs, mul_one]⟩
  have hsingle : ∀ st' : (impl f).State, (∀ i, troHope (st'.2.inst i) = troHope (st.2.inst i)) →
      ∃ R, (∀ e ∈ [(st', (1 : ℚ))], ∀ i, i ≠ R →
          troHope (e.1.2.inst i) = troHope (st.2.inst i)) ∧
        ([(st', (1 : ℚ))].map Prod.snd).sum = 1 ∧
        troHope (st.2.inst R) ≤ ([(st', (1 : ℚ))].map fun e => troHope (e.1.2.inst R) * e.2).sum :=
    fun st' h => hsame _ (by simp) fun e he i => by rw [List.mem_singleton.1 he]; exact h i
  change (impl f).ProbStep st D at hstep
  cases hstep with
  | addValidVote => exact hsingle _ fun _ => rfl
  | propose => exact hsingle _ fun _ => rfl
  | «return» => exact hsingle _ fun _ => rfl
  | ofLocal h =>
    have hD := (impl f).localProbStep_valid h
    cases h with
    | base h =>
      exact hsame _ hD.2 fun e he i => by
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 he
        rfl
    | troActivate =>
      exact hsingle _ fun i => congrArg troHope (TroState.inst_activateAll _ _ _ i)
    | troVote => exact hsingle _ fun i => troHope_voteAll _ _ _ i
    | troPropose => exact hsingle _ fun i => troHope_proposeAll _ _ _ i
    | @troDeliver nid r core cover out =>
      exact hsingle _ fun i => troHope_update (st := st.2) (r := r)
        (i := (st.2.inst r).deliver nid out) (troHope_congr rfl rfl rfl) i
    | troAdversary h =>
      cases h with
      | @inst r d hl =>
        refine ⟨r, fun e he i hi => ?_, hD.2, ?_⟩
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
          obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
          exact congrArg troHope (TroState.inst_update_ne _ _ _ _ hi)
        · simp only [MvaImplWithRbcTro.troAdversaryDist, List.map_map, Function.comp_def,
            TroState.inst_update_eq]
          exact tro_hope_submartingale _ d
            (tro_state_valid_inst ((impl f).tro_valid_of_valid hval) r) (.internal hl)

omit [ConsensusAssump] [TroConfig] in
theorem le_maxActJ {st : (impl f).State} {n : ℕ} (hn : n ∈ honestSet) :
    ((impl f).node st n).actRound ≤ maxActJ f st :=
  le_foldr_max 0 (List.mem_map.2 ⟨n, hn, rfl⟩)

omit [ConsensusInputConfig] [ConsensusValSerial] [AsksConfig] [TroConfig] in
/-- The honest nodes are at least `2f + 1`. -/
theorem honest_set_len : 2 * f + 1 ≤ (honestSet : List ℕ).length := by
  obtain ⟨q, hq, hsub⟩ := (honest_set_quorum : IsQuorum honestSet)
  rw [← quorum_len f hq]
  exact (quorum_nodup f hq).length_le_of_subset hsub

/-- The hope of the window of `k` rounds from the current round is the uniform lower bound
(`das_hope_lower_bound`): no honest node has proposed in these rounds. -/
theorem dasHope_initial (hcore : coreSize = 2 * f + 1) {st : (impl f).State}
    (hval : (impl f).sem.ValidState st) (k : ℕ) :
    dasHope f (curRound f st) k st = indListAtLeastTTrueLowerBound 1 k dasHopeInit := by
  rw [← ind_list_uniform_lower_bound]
  unfold dasHope
  congr 1
  refine List.eq_replicate_iff.2 ⟨by simp, fun b hb => ?_⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hb
  have hr1 := (List.mem_range'_1.1 hr).1
  have hvt := (impl f).tro_valid_of_valid hval
  refine tro_hope_initial _ (tro_state_valid_inst hvt r) honestSet
    ((byzantine_participant_nodup f).filter _) (fun x hx => (List.mem_filter.1 hx).1) ?_ ?_
  · rw [List.Nodup.dedup (byzantine_participant_nodup f), byzantine_participant_len f, hcore]
    rw [show 3 * f + 1 - (2 * f + 1) = f by omega]
    have := honest_set_len (f := f)
    omega
  · intro nid hnid hmem
    obtain ⟨⟨n', v⟩, hp, rfl⟩ := List.mem_map.1 hmem
    simp only at hnid
    obtain ⟨-, hbyz⟩ := MvaImplWithRbcIcg.mem_honestSet hnid
    have := das_tro_act_round hval (tro_propose_activated hvt r n' v hbyz hp)
    have := le_maxActJ (st := st) hnid
    unfold curRound at hr1
    omega

/-! ### The outcome of a window, at the level of Das -/

variable (f) in
/-- Some honest node has committed. -/
def CommJ (st : (impl f).State) : Prop :=
  ∃ n ρ x, n ∈ participants ∧ nodeIsByz n = false ∧ ((impl f).node st n).decision ρ = .committed x

theorem CommJ.reach {st st' : (impl f).State} (hv : (impl f).sem.ValidState st)
    (hr : (impl f).sem.Reachable st st') (h : CommJ f st) : CommJ f st' := by
  obtain ⟨n, ρ, x, h1, h2, h3⟩ := h
  exact ⟨n, ρ, x, h1, h2, das_committed_mono hv hr ρ n x h3⟩

variable (f) in
/-- Round `r` is done: every honest node has broadcast in RBC2 in round `r`, and if they all
broadcast `v`, then some honest node has committed. -/
def DoneJ (r : ℕ) (st : (impl f).State) : Prop :=
  (∀ j, j ∈ participants → nodeIsByz j = false → rbcValue st.1.2 (rbc2Id j r) ≠ none) ∧
  ∀ v, (∀ j, j ∈ participants → nodeIsByz j = false → rbcValue st.1.2 (rbc2Id j r) = some v) →
    CommJ f st

theorem DoneJ.reach {r : ℕ} {st st' : (impl f).State} (hv : (impl f).sem.ValidState st)
    (hr : (impl f).sem.Reachable st st') (h : DoneJ f r st) : DoneJ f r st' := by
  have hR := (impl f).reachable_rbc_reachable hr
  refine ⟨fun j hj1 hj2 => ?_, fun v hall => (h.2 v fun j hj1 hj2 => ?_).reach hv hr⟩
  · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (h.1 j hj1 hj2)
    rw [rbcValue_mono hR hy]
    simp
  · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (h.1 j hj1 hj2)
    have := rbcValue_mono hR hy
    rw [hall j hj1 hj2] at this
    rw [hy]
    exact this.symm

/-- Once the rounds of a window are done, some honest node has committed or the hope of the window
is `0`. The honest RBC2 inputs of a done round come from TRO outputs, which contain the core with
its ranks (the window starts after round `0`, where the fast choice may be used instead); if the hope of the round is positive, a core proposer has the unique maximal rank among
the revealed ranks of the cover, so every honest node broadcasts its value in RBC2, and some honest
node commits. -/
theorem hope_final {st : (impl f).State} (hval : (impl f).sem.ValidState st) (N k : ℕ)
    (hN : 1 ≤ N) (h : ∀ x, N ≤ x → x < N + k → DoneJ f x st) :
    CommJ f st ∨ dasHope f N k st = 0 := by
  by_cases hc : CommJ f st
  · exact .inl hc
  refine .inr (ind_list_zero 0 _ fun q hq => ?_)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq
  obtain ⟨hx1, hx2⟩ := List.mem_range'_1.1 hx
  have hdone := h x hx1 hx2
  have hx0 : x ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le hN hx1)
  have hvt := tro_state_valid_inst ((impl f).tro_valid_of_valid hval) x
  -- an honest node has a TRO output in round `x`, so the core and cover are set, and the ranks of
  -- the core are revealed
  obtain ⟨j0, hj0⟩ := honest_set_nonempty
  obtain ⟨hj1, hj2⟩ := MvaImplWithRbcIcg.mem_honestSet hj0
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (hdone.1 j0 hj1 hj2)
  obtain ⟨out, hout, -⟩ := das_tro_rbc2_input_inv hval x j0 y hx0 ((node_is_byz_false j0).1 hj2) hy
  rw [das_node_tro_outputs_correct hval] at hout
  obtain ⟨hcore', hcover'⟩ := tro_output_has_core_cover hvt j0 (by rw [hout]; simp)
  obtain ⟨core, hcore⟩ := Option.ne_none_iff_exists'.1 hcore'
  obtain ⟨cover, hcov⟩ := Option.ne_none_iff_exists'.1 hcover'
  have hrev : ∀ nid ∈ core.map Prod.fst, (st.2.inst x).ranks.lookup nid ≠ none :=
      fun nid hnid => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hnid
    obtain ⟨e, he, hec⟩ := List.mem_map.1 (tro_output_incl_core hvt core j0 out hcore hout hc)
    rw [tro_output_rank_correct hvt j0 out e c.1 hout he (by rw [← hec])]
    simp
  rcases (tro_hope_ge_0 (st.2.inst x)).eq_or_lt with h0 | hpos
  · exact h0.symm
  exfalso
  apply hc
  obtain ⟨nid, rank, hnid, hrank, hmax⟩ :=
    tro_hope_pos_revealed _ hvt core cover hcore hcov hrev hpos
  obtain ⟨⟨nid', v⟩, hin, rfl⟩ := List.mem_map.1 hnid
  refine hdone.2 v fun j hj1 hj2 => ?_
  rcases das_tro_converge_revealed hval x hx0 core cover nid' rank v hcore hcov hin hrank hmax j
    ((node_is_byz_false j).1 hj2) with h | h
  · exact absurd h (hdone.1 j hj1 hj2)
  · exact h

end Hope

/-! ### Probabilistic termination of Das -/

section Main

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusNodeAssump]
  [ConsensusCommittee] [ConsensusAssump] [AsksConfig] [TroConfig] {f : ℕ} [StandardConfig f]
  (RT : TroRefinement (DasRound.impl f))
  (hRT : ∀ st stTro, RT.refine st stTro → DasRound.DasRoundRefineTro f st stTro)
  {m : ℕ → List (Dist (Net f).State)} {bigStep smallStep : ℕ}
  (hfair : FairNetworkTrace (Net f) m bigStep smallStep)
  {mW : ℕ → List (Dist (((impl f).troX f).withIcg IndexCoverGather.impl).State)}
  (sgtW : SegmentTrace (((impl f).troX f).withIcg IndexCoverGather.impl).probSem mW)
  (hrefW : SgtRefinement m mW MvaImplWithRBC.Sim)
  {mX : ℕ → List (Dist ((impl f).troX f).State)}
  (sgtX : SegmentTrace ((impl f).troX f).probSem mX)
  (hrefX : SgtRefinement mW mX fun sW sX =>
    ∃ σ, MvaImplWithRbcIcg.IcgSim (J := (impl f).troX f) IndexCoverGather.refinement sW sX σ)
  {mJ : ℕ → List (Dist (impl f).State)} (sgtJ : SegmentTrace (impl f).probSem mJ)
  (hrefJ : SgtRefinement mX mJ fun sX sJ => ∃ σ, TroSim RT sX sJ σ)
  {voteDelay : ℕ} (hmva : BoundedEventual mJ (MvaSpreadJ f) voteDelay)

include hfair sgtW hrefW sgtX hrefX sgtJ hrefJ hmva in
/-- The refinements of the fair network trace, and the propagation of valid votes on it. -/
theorem das_refs : SgtRefinement m mJ (RelT f RT) ∧ SgtRefinement m mX MvaImplWithRbcIcg.RelX ∧
    BoundedEventual m (MvaSpread f) voteDelay := by
  have hrefX' : SgtRefinement m mX fun s sX =>
      MvaImplWithRbcIcg.RelX s sX ∧ ((impl f).troX f).sem.ValidState sX :=
    sgt_refinement_trans hfair.sgt sgtW sgtX hrefW hrefX
      fun _ st' _ _ _ hv'' h1 h2 => ⟨⟨st', h1, h2⟩, hv''⟩
  have href : SgtRefinement m mJ (RelT f RT) :=
    sgt_refinement_trans hfair.sgt sgtX sgtJ hrefX' hrefJ
      fun _ sX _ _ _ hvJ h1 ⟨σ, h2⟩ => ⟨sX, σ, h1.1, h1.2, hvJ, h2⟩
  refine ⟨href, sgt_refinement_trans hfair.sgt sgtW sgtX hrefW hrefX
    fun _ st' _ _ _ _ h1 h2 => ⟨st', h1, h2⟩, ?_⟩
  refine bounded_eventual_refine sgtJ hfair.sgt (sgt_refinement_sym.1 href) ?_ hmva
  intro sJ sJ' s s' _ _ hA _ _ ⟨sX, σ, hc⟩ ⟨sX', σ', hc'⟩ h n v hh1 hh2 hn1 hn2 hv
  rw [chain_dnode hc] at hv
  rw [chain_dnode hc']
  exact hA h n v hh1 hh2 hn1 hn2 hv

theorem maxAct_chain {s : (Net f).State} {sX : ((impl f).troX f).State} {sJ : (impl f).State}
    {σ : TroId → (DasRound.impl f).State} (hc : Chain f RT s sX sJ σ) :
    maxAct f s = maxActJ f sJ := by
  unfold maxAct maxActJ
  congr 2
  funext n
  rw [chain_dnode hc]

include hRT hfair sgtW hrefW sgtX hrefX sgtJ hrefJ hmva in
/-- A window of `k` rounds, at the level of Das: within `windowDelay`, some honest node commits, or
every round of the window from the current round is done. -/
theorem das_window (hcore : coreSize = 2 * f + 1) (hrecons : ∀ q, IsQuorum q → IsReconsQuorum q)
    (k : ℕ) :
    BoundedEventual mJ (fun st st' =>
      (∀ n, n ∈ participants → nodeIsByz n = false → ((impl f).node st n).proposal ≠ none) →
      CommJ f st' ∨ ∀ x, curRound f st ≤ x → x < curRound f st + k → DoneJ f x st')
      (windowDelay bigStep smallStep voteDelay k) := by
  obtain ⟨href, hrefX0, hmva'⟩ := das_refs RT hfair sgtW hrefW sgtX hrefX sgtJ hrefJ hmva
  refine bounded_eventual_refine hfair.sgt sgtJ href ?_
    (window_net RT hRT hcore hfair (always_of_sgt_refinement hrefW) sgtX hrefX0 hrecons hmva' k)
  intro s s' sJ sJ' _ _ hA _ _ ⟨sX, σ, hc⟩ ⟨sX', σ', hc'⟩ hp
  have hvJ' := hc'.2.2.1
  rcases hA (fun n hn1 hn2 => by rw [chain_dnode hc]; exact hp n hn1 hn2) with
    ⟨n, ρ, x, h1, h2, h3⟩ | hall
  · exact .inl ⟨n, ρ, x, h1, h2, by rw [← chain_dnode hc']; exact h3⟩
  refine .inr fun x hx1 hx2 => ?_
  have e := maxAct_chain RT hc
  unfold curRound at hx1 hx2
  have hdone := hall x (by omega) (by omega)
  refine ⟨fun j hj1 hj2 => ?_, fun v hv => ?_⟩
  · obtain ⟨n0, hn0⟩ := honest_set_nonempty
    obtain ⟨hn1, hn2⟩ := MvaImplWithRbcIcg.mem_honestSet hn0
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (hdone.1 n0 j hn1 hn2 hj1 hj2)
    rw [chain_dnode hc'] at hy
    rw [das_node_rbc2_outputs_correct hvJ' x n0 j y hy]
    simp
  · obtain ⟨n, ρ, x', h1, h2, h3⟩ := hdone.2 v fun n j hn1 hn2 hj1 hj2 => by
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (hdone.1 n j hn1 hn2 hj1 hj2)
      have hy' := hy
      rw [chain_dnode hc'] at hy'
      have := das_node_rbc2_outputs_correct hvJ' x n j y hy'
      rw [hv j hj1 hj2] at this
      rw [hy]
      exact this.symm
    exact ⟨n, ρ, x', h1, h2, by rw [← chain_dnode hc']; exact h3⟩

include hfair sgtW hrefW sgtX hrefX sgtJ hrefJ hmva in
/-- Termination at the level of Das (`phase_term`): after all honest nodes have proposed, an
honest commitment leads to every honest return within `termDelay`. -/
theorem das_term :
    BoundedEventual mJ (fun st st' =>
      (∀ n, n ∈ participants → nodeIsByz n = false → ((impl f).node st n).proposal ≠ none) →
      CommJ f st →
      ∀ n, n ∈ participants → nodeIsByz n = false → ((impl f).node st' n).returned = true)
      (termDelay bigStep smallStep voteDelay) := by
  obtain ⟨href, -, hmva'⟩ := das_refs RT hfair sgtW hrefW sgtX hrefX sgtJ hrefJ hmva
  refine bounded_eventual_refine hfair.sgt sgtJ href ?_
    (phase_term RT hfair (always_of_sgt_refinement hrefW) hmva')
  intro s s' sJ sJ' _ _ hA _ _ ⟨sX, σ, hc⟩ ⟨sX', σ', hc'⟩ hp ⟨n0, ρ, x, h1, h2, h3⟩ n hn1 hn2
  rw [← chain_dnode hc']
  exact hA (fun k hk1 hk2 => by rw [chain_dnode hc]; exact hp k hk1 hk2) ⟨n0, ρ, x, h1, h2, by rw [chain_dnode hc]; exact h3⟩ n hn1 hn2

include hRT hfair sgtW hrefW sgtX hrefX sgtJ hrefJ hmva in
/-- Probabilistic commitment of Das (`das_prob_termination`). If every honest node has proposed,
then within `windowDelay bigStep smallStep voteDelay k`, some honest node commits with probability
at least `indListAtLeastTTrueLowerBound 1 k dasHopeInit = 1 - (1 - dasHopeInit) ^ k`. -/
theorem das_prob_commit (hcore : coreSize = 2 * f + 1)
    (hrecons : ∀ q, IsQuorum q → IsReconsQuorum q) (k : ℕ) :
    BoundedProbEventual mJ (fun st st' =>
      (∀ n, n ∈ participants → nodeIsByz n = false → ((impl f).node st n).proposal ≠ none) →
      CommJ f st')
      (indListAtLeastTTrueLowerBound 1 k dasHopeInit)
      (windowDelay bigStep smallStep voteDelay k) := by
  have hdet := bounded_eventual_imp sgtJ
    (B := fun st st' =>
      (∀ n, n ∈ participants → nodeIsByz n = false → ((impl f).node st n).proposal ≠ none) →
      CommJ f st' ∨ dasHope f (curRound f st) k st' = 0)
    (fun s s' hv hr hA hp => by
      rcases hA hp with hc | hall
      · exact .inl hc
      · exact hope_final (valid_reach_valid hv hr) _ k (Nat.le_add_left 1 _) hall)
    (das_window RT hRT hfair sgtW hrefW sgtX hrefX sgtJ hrefJ hmva hcore hrecons k)
  refine prob_of_hope sgtJ (fun s st => dasHope f (curRound f s) k st)
    (fun s st D hv h => dasHope_submartingale _ k hv h)
    (fun s st hv => (dasHope_bounds hv _ k).2)
    (fun s hv _ => (dasHope_initial hcore hv k).ge) ?_ hdet
  rw [← ind_list_uniform_lower_bound]
  exact (ind_list_at_least_t_true_pos _ _ fun q hq => by
    rw [List.eq_of_mem_replicate hq]
    exact dasHopeInit_bounds).2

/-- The time bound of the probabilistic termination over `k` rounds. -/
def dasProbDelay (bigStep smallStep voteDelay k : ℕ) : ℕ :=
  windowDelay bigStep smallStep voteDelay k + termDelay bigStep smallStep voteDelay

include hRT hfair sgtW hrefW sgtX hrefX sgtJ hrefJ hmva in
/-- Probabilistic termination of Das (`das_liveness_prob_return`). Under the assumptions of the
progress of Das (`das_progress`): if every honest node has proposed, then within
`dasProbDelay bigStep smallStep voteDelay k`, every honest node returns with probability at least
`1 - (1 - dasHopeInit) ^ k`, where `dasHopeInit = hopeG rankLim (2f + 1) f 0 ≈ (2f + 1) / (3f + 1)`
(`dasHopeInit_eq`) is the probability that a TRO instance converges. -/
theorem das_prob_return (hcore : coreSize = 2 * f + 1)
    (hrecons : ∀ q, IsQuorum q → IsReconsQuorum q) (k : ℕ) :
    BoundedProbEventual mJ (fun st st' =>
      (∀ n, n ∈ participants → nodeIsByz n = false → ((impl f).node st n).proposal ≠ none) →
      ∀ n, n ∈ participants → nodeIsByz n = false → ((impl f).node st' n).returned = true)
      (1 - (1 - dasHopeInit) ^ k) (dasProbDelay bigStep smallStep voteDelay k) := by
  rw [← ind_list_at_least_t_true_lower_bound_one]
  exact bounded_prob_eventual_bounded_eventual sgtJ
    (fun s s1 s2 hv hr1 hr2 hA hB hp => hB
      (fun n hn1 hn2 => by
        rw [← das_propose_mono hr1 n (hp n hn1 hn2)]
        exact hp n hn1 hn2)
      (hA hp))
    (das_prob_commit RT hRT hfair sgtW hrefW sgtX hrefX sgtJ hrefJ hmva hcore hrecons k)
    (das_term RT hfair sgtW hrefW sgtX hrefX sgtJ hrefJ hmva)

end Main

end Das
