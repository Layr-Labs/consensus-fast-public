import Consensus.Support.TraceLifting
import Consensus.Requirements.Inputs
import ConsensusCandidate.Liveness.DasProbLiveness
import ConsensusCandidate.Specs.DasLink

/-!
# End-to-end probabilistic liveness of Das

The probabilistic termination of Das (`Das.das_prob_return`) is stated on segmented traces of every
layer of the implementation (`Das.impl f`, its implementation with one Das round per TRO instance,
the implementation of ICG, and the fair network trace with Bracha's algorithm), related by the
simulation relations of the layers. This file removes these intermediate traces.

A segmented trace is lifted along a forward simulation, using choice (`sgt_lift`): every
probabilistic transition of the concrete system from a state is matched, from any related abstract
state, by a reachable abstract distribution related element by element. The simulations of the
three layers are `MvaImplWithRBC.probSim`, `MvaImplWithRbcIcg.probSim` and
`MvaImplWithRbcTro.probSim`; the last one matches distributions only up to permutation, which is a
step of the distribution-level semantics (`ProbSemantics.Step.perm`).

The final theorem (`Das.das_mva_prob_return`): in the standard configuration, for every fair network
trace of the complete Das protocol (`Das.fullImpl f`) and every segmented trace of MVA related to it
by the refinement relation of `Das.fullRefinement`, if the valid votes of MVA spread among honest
nodes within `voteDelay`, then from every state in which every honest node has proposed, every
honest node returns within `dasProbDelay` with probability at least `1 - (1 - g(2f + 1, f, 0)) ^ k`.
-/

open Byzantine Semantics

/-! ### Probabilistic simulations of the layers -/

namespace MvaImplWithRBC

variable [ConsensusInputConfig] [ConsensusParticipant] [ConsensusNodeAssump] [ConsensusCommittee]
  [ConsensusAssump] [AsksConfig] {J : MvaImplWithRBC}

omit [ConsensusCommittee] [ConsensusAssump] in
theorem detSteps_probReach {a b : J.State} (h : Relation.ReflTransGen J.DetStep a b) :
    J.probSem.Reachable [(a, 1)] [(b, 1)] := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.trans (single_reach J.probSem (.ofLocal hs))

/-- A probabilistic step of `J.withBracha` is simulated by a reachable distribution of `J`. -/
theorem probSim {st : J.withBracha.State} {sJ : J.State} {D : Dist J.withBracha.State}
    (hs : Sim st sJ) (hstep : J.withBracha.probSem.transition st D) :
    ∃ DJ, J.probSem.Reachable [(sJ, 1)] DJ ∧
      List.Forall₂ (fun e e' => Sim e.1 e'.1 ∧ e.2 = e'.2) D DJ := by
  change J.withBracha.ProbStep st D at hstep
  cases hstep with
  | @addValidVote nid v _ h1 h2 =>
    refine ⟨[(J.doAddValidVote nid v sJ, 1)], single_reach _ (.addValidVote h1 h2),
      .cons ⟨?_, rfl⟩ .nil⟩
    refine hs.step_node (J.withBracha.node_eq_of_nodes rfl) (J.base.node_eq_of_nodes rfl) ?_ rfl
      rfl (List.Subset.refl _) rfl hs.asks hs.crh
    change J.addValidVote nid v (J.withBracha.node st nid).1 = _
    rw [hs.node]
  | @propose nid v _ h1 h2 =>
    refine ⟨[(J.doPropose nid v sJ, 1)], single_reach _ (.propose h1 h2), .cons ⟨?_, rfl⟩ .nil⟩
    refine hs.step_node (J.withBracha.node_eq_of_nodes rfl) (J.base.node_eq_of_nodes rfl) ?_ rfl
      rfl (List.Subset.refl _) rfl hs.asks hs.crh
    change J.propose nid v (J.withBracha.node st nid).1 = _
    rw [hs.node]
  | @«return» nid v _ h1 h2 hret =>
    have hret' : J.tryReturn nid (J.node sJ nid) = some v := by
      rw [← hs.node]
      exact hret
    refine ⟨[(J.doReturn nid sJ, 1)], single_reach _ (.return h1 h2 hret'), .cons ⟨?_, rfl⟩ .nil⟩
    refine hs.step_node (J.withBracha.node_eq_of_nodes rfl) (J.base.node_eq_of_nodes rfl) ?_ rfl
      rfl (List.Subset.refl _) rfl hs.asks hs.crh
    change J.markReturned nid (J.withBracha.node st nid).1 = _
    rw [hs.node]
  | ofLocal hl =>
    obtain ⟨sJ', D_J, hc, hfin, hF⟩ := sim_local hs hl
    refine ⟨D_J, (detSteps_probReach hc).trans ?_, hF⟩
    rcases hfin with rfl | hstep
    · exact .refl
    · exact single_reach _ (.ofLocal hstep)

end MvaImplWithRBC

namespace MvaImplWithRbcIcg

variable [ConsensusInputConfig] [ConsensusParticipant] [ConsensusNodeAssump] [ConsensusCommittee]
  [AsksConfig] {J : MvaImplWithRbcIcg} {I : IcgImpl} {RI : IcgRefinement I}

theorem local_probReach {a : J.State} {D : Dist J.State}
    (h : J.localProbSem.Reachable [(a, 1)] D) : J.probSem.Reachable [(a, 1)] D := by
  have := ProbSemantics.reachable_dist_subsystem (P := J.localProbSem) (P' := J.probSem) id
    (fun _ st' ht => by simpa using single_reach J.probSem (.ofLocal ht)) h
  simpa using this

/-- A probabilistic step of `J.withIcg I` is simulated by a reachable distribution of `J`. -/
theorem probSim {st : (J.withIcg I).State} {stJ : J.State} {σ : IcgId → I.State}
    {D : Dist (J.withIcg I).State} (hv : J.sem.ValidState stJ) (h : IcgSim RI st stJ σ)
    (hstep : (J.withIcg I).probSem.transition st D) :
    ∃ DJ, J.probSem.Reachable [(stJ, 1)] DJ ∧
      List.Forall₂ (fun e e' => (∃ σ', IcgSim RI e.1 e'.1 σ') ∧ e.2 = e'.2) D DJ := by
  change (J.withIcg I).ProbStep st D at hstep
  cases hstep with
  | @addValidVote nid v _ h1 h2 =>
    refine ⟨[(J.doAddValidVote nid v stJ, 1)], single_reach _ (.addValidVote h1 h2),
      .cons ⟨⟨σ, h.jstep (fun n => ?_) rfl h.asks h.crh h.rbc (List.Subset.refl _) rfl⟩, rfl⟩ .nil⟩
    change (J.withIcg I).base.node ((J.withIcg I).base.doAddValidVote nid v st.1) n =
      (J.base.node (J.base.doAddValidVote nid v stJ.1.1) n, _)
    rw [MvaImpl.node_doAddValidVote, MvaImpl.node_doAddValidVote]
    split_ifs with hn
    · subst hn
      exact Prod.ext (congrArg (J.addValidVote n v) (h.node n)) rfl
    · exact Prod.ext (h.node n) rfl
  | @propose nid v _ h1 h2 =>
    refine ⟨[(J.doPropose nid v stJ, 1)], single_reach _ (.propose h1 h2),
      .cons ⟨⟨σ, h.jstep (fun n => ?_) rfl h.asks h.crh h.rbc (List.Subset.refl _) rfl⟩, rfl⟩ .nil⟩
    change (J.withIcg I).base.node ((J.withIcg I).base.doPropose nid v st.1) n =
      (J.base.node (J.base.doPropose nid v stJ.1.1) n, _)
    rw [MvaImpl.node_doPropose, MvaImpl.node_doPropose]
    split_ifs with hn
    · subst hn
      exact Prod.ext (congrArg (J.propose n v) (h.node n)) rfl
    · exact Prod.ext (h.node n) rfl
  | @«return» nid v _ h1 h2 hret =>
    have hret' : J.tryReturn nid (J.node stJ nid) = some v := by
      rw [← h.node]
      exact hret
    refine ⟨[(J.doReturn nid stJ, 1)], single_reach _ (.return h1 h2 hret'),
      .cons ⟨⟨σ, h.jstep (fun n => ?_) rfl h.asks h.crh h.rbc (List.Subset.refl _) rfl⟩, rfl⟩ .nil⟩
    change (J.withIcg I).base.node ((J.withIcg I).base.doReturn nid st.1) n =
      (J.base.node (J.base.doReturn nid stJ.1.1) n, _)
    rw [MvaImpl.node_doReturn, MvaImpl.node_doReturn]
    split_ifs with hn
    · subst hn
      exact Prod.ext (congrArg (J.markReturned n) (h.node n)) rfl
    · exact Prod.ext (h.node n) rfl
  | ofLocal hl =>
    obtain ⟨DJ, hreach, hF⟩ := sim_local h hv hl
    exact ⟨DJ, local_probReach hreach, hF⟩

end MvaImplWithRbcIcg

namespace MvaImplWithRbcTro

variable [ConsensusInputConfig] [ConsensusParticipant] [ConsensusNodeAssump] [ConsensusCommittee]
  [AsksConfig] [TroConfig] {J : MvaImplWithRbcTro} {T : TroImpl} {RT : TroRefinement T}

omit [ConsensusCommittee] in
theorem local_probReach {a : J.State} {D : Dist J.State}
    (h : J.localProbSem.Reachable [(a, 1)] D) : J.probSem.Reachable [(a, 1)] D := by
  have := ProbSemantics.reachable_dist_subsystem (P := J.localProbSem) (P' := J.probSem) id
    (fun _ st' ht => by simpa using single_reach J.probSem (.ofLocal ht)) h
  simpa using this

/-- A probabilistic step of `J.withTro T` is simulated by a reachable distribution of `J` (the
simulation of the instances of TRO matches the distributions up to permutation). -/
theorem probSim {st : (J.withTro T).State} {stJ : J.State} {σ : TroId → T.State}
    {D : Dist (J.withTro T).State} (hv : J.sem.ValidState stJ) (h : TroSim RT st stJ σ)
    (hstep : (J.withTro T).probSem.transition st D) :
    ∃ DJ, J.probSem.Reachable [(stJ, 1)] DJ ∧
      List.Forall₂ (fun e e' => (∃ σ', TroSim RT e.1 e'.1 σ') ∧ e.2 = e'.2) D DJ := by
  change (J.withTro T).ProbStep st D at hstep
  cases hstep with
  | @addValidVote nid v _ h1 h2 =>
    refine ⟨[(J.doAddValidVote nid v stJ, 1)], single_reach _ (.addValidVote h1 h2),
      .cons ⟨⟨σ, h.jstep (fun n => ?_) (fun m hm => h.sent m hm) h.crh rfl rfl rfl rfl rfl rfl⟩,
        rfl⟩ .nil⟩
    change (J.withTro T).base.node ((J.withTro T).base.doAddValidVote nid v st.1.1) n =
      (J.base.node (J.base.doAddValidVote nid v stJ.1.1) n, _)
    rw [MvaImpl.node_doAddValidVote, MvaImpl.node_doAddValidVote]
    split_ifs with hn
    · subst hn
      exact Prod.ext (congrArg (J.addValidVote n v) (h.node n)) rfl
    · exact Prod.ext (h.node n) rfl
  | @propose nid v _ h1 h2 =>
    refine ⟨[(J.doPropose nid v stJ, 1)], single_reach _ (.propose h1 h2),
      .cons ⟨⟨σ, h.jstep (fun n => ?_) (fun m hm => h.sent m hm) h.crh rfl rfl rfl rfl rfl rfl⟩,
        rfl⟩ .nil⟩
    change (J.withTro T).base.node ((J.withTro T).base.doPropose nid v st.1.1) n =
      (J.base.node (J.base.doPropose nid v stJ.1.1) n, _)
    rw [MvaImpl.node_doPropose, MvaImpl.node_doPropose]
    split_ifs with hn
    · subst hn
      exact Prod.ext (congrArg (J.propose n v) (h.node n)) rfl
    · exact Prod.ext (h.node n) rfl
  | @«return» nid v _ h1 h2 hret =>
    have hret' : J.tryReturn nid (J.node stJ nid) = some v := by
      rw [← h.node]
      exact hret
    refine ⟨[(J.doReturn nid stJ, 1)], single_reach _ (.return h1 h2 hret'),
      .cons ⟨⟨σ, h.jstep (fun n => ?_) (fun m hm => h.sent m hm) h.crh rfl rfl rfl rfl rfl rfl⟩,
        rfl⟩ .nil⟩
    change (J.withTro T).base.node ((J.withTro T).base.doReturn nid st.1.1) n =
      (J.base.node (J.base.doReturn nid stJ.1.1) n, _)
    rw [MvaImpl.node_doReturn, MvaImpl.node_doReturn]
    split_ifs with hn
    · subst hn
      exact Prod.ext (congrArg (J.markReturned n) (h.node n)) rfl
    · exact Prod.ext (h.node n) rfl
  | ofLocal hl =>
    obtain ⟨DJ0, DJ, hreach, hp, hF⟩ := sim_local h hv hl
    exact ⟨DJ, (local_probReach hreach).tail (.perm hp), hF⟩

end MvaImplWithRbcTro

/-! ### End-to-end probabilistic termination -/

namespace Das

open MvaImplWithRbcTro

section Link

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [AsksConfig]

/-- End-to-end probabilistic termination of Das. In the standard configuration (`3f + 1`
participants, exactly `2f + 1` of them honest), assume that the reconstruction quorums of secret
sharing are exactly those containing a weak quorum, in the sense that they are weak quorums
(`hquorums`, for safety) and that quorums are reconstruction quorums (`hrecons`, for liveness).
Let `m` be a fair network trace of the complete Das protocol and `mM` a segmented trace of MVA
related to it by the refinement relation of `Das.fullRefinement`. If the valid votes of MVA spread
among honest nodes within `voteDelay`, then from every state of `mM` in which every honest node has
proposed,
every honest node returns within `dasProbDelay bigStep smallStep voteDelay k` with probability at
least `1 - (1 - g(2f + 1, f, 0)) ^ k`, where `g(2f + 1, f, 0) = hopeG asksIntMax (2f + 1) f 0
≈ (2f + 1) / (3f + 1)` is the probability that a round converges. -/
theorem das_mva_prob_return (f : ℕ) [StandardConfig f]
    (h2f : (participants.filter (nodeAssump · = .honest)).length = 2 * f + 1)
    (hquorums : DasRound.ReconstructionQuorumsAreWeak)
    (hrecons : ∀ q, IsQuorum q → IsReconsQuorum q)
    {m : ℕ → List (Dist (fullImpl f).State)} {bigStep smallStep : ℕ}
    (hfair : FairNetworkTrace (fullImpl f) m bigStep smallStep)
    {mM : ℕ → List (Dist MvaState)} (sgtM : SegmentTrace mvaProbSem mM)
    (hrefM : SgtRefinement m mM (fullRefinement f h2f hquorums).refine)
    {voteDelay : ℕ} (hmva : BoundedEventual mM Consensus.ValidationSpread voteDelay) (k : ℕ) :
    BoundedProbEventual mM (fun sM sM' =>
      (∀ n, n ∈ participants → nodeIsByz n = false → ∃ v, (n, v) ∈ sM.proposals) →
      ∀ n, n ∈ participants → nodeIsByz n = false → n ∈ sM'.returns)
      (1 - (1 - hopeG asksIntMax (2 * f + 1) f 0) ^ k)
      (dasProbDelay bigStep smallStep voteDelay k) := by
  let _ : TroConfig := Das.troConfig f
  let _ : ConsensusAssump := standard_assump f h2f
  let RT : TroRefinement (DasRound.impl f) := DasRound.dasRoundRefinement f h2f hquorums
  have hRT : ∀ st stTro, RT.refine st stTro → DasRound.DasRoundRefineTro f st stTro :=
    fun _ _ h => h
  have hfair' : FairNetworkTrace (Net f) m bigStep smallStep := hfair
  -- the trace of the implementation of ICG
  obtain ⟨mW, sgtW, hrefW⟩ := sgt_lift (PB := (((impl f).troX f).withIcg
      IndexCoverGather.impl).probSem) hfair'.sgt MvaImplWithRBC.Sim
    (fun s hv => by
      obtain ⟨sW, hr, hs⟩ := MvaImplWithRBC.sim_reach MvaImplWithRBC.sim_init
        (valid_init_reachable.1 hv)
      exact ⟨sW, valid_init_reachable.2 hr, hs⟩)
    (fun _ _ _ _ _ hs ht => MvaImplWithRBC.probSim hs ht)
  -- the trace of the implementation of TRO
  obtain ⟨mX, sgtX, hrefX⟩ := sgt_lift (PB := ((impl f).troX f).probSem) sgtW
    (fun sW sX => ∃ σ, MvaImplWithRbcIcg.IcgSim (J := (impl f).troX f)
      IndexCoverGather.refinement sW sX σ)
    (fun sW hv => by
      obtain ⟨sX, σ, hr, hs⟩ := MvaImplWithRbcIcg.icgSim_reach .init
        MvaImplWithRbcIcg.sim_init (valid_init_reachable.1 hv)
      exact ⟨sX, valid_init_reachable.2 hr, σ, hs⟩)
    (fun _ _ _ _ hvb ⟨_, hs⟩ ht => MvaImplWithRbcIcg.probSim hvb hs ht)
  -- the trace of Das
  obtain ⟨mJ, sgtJ, hrefJ⟩ := sgt_lift (PB := (impl f).probSem) sgtX
    (fun sX sJ => ∃ σ, TroSim RT sX sJ σ)
    (fun sX hv => by
      obtain ⟨sJ, σ, hr, hs⟩ := troSim_reach .init sim_init (valid_init_reachable.1 hv)
      exact ⟨sJ, valid_init_reachable.2 hr, σ, hs⟩)
    (fun _ _ _ _ hvb ⟨_, hs⟩ ht => probSim hvb hs ht)
  have hrefW' := sgt_refinement_imp hrefW fun _ _ h => h.1
  have hrefX' := sgt_refinement_imp hrefX fun _ _ h => h.1
  have hrefJ' := sgt_refinement_imp hrefJ fun _ _ h => h.1
  -- the relation between the fair network trace and the trace of Das
  have hrefXv : SgtRefinement m mX fun s sX =>
      MvaImplWithRbcIcg.RelX s sX ∧ ((impl f).troX f).sem.ValidState sX :=
    sgt_refinement_trans hfair'.sgt sgtW sgtX hrefW' hrefX'
      fun _ st' _ _ _ hv'' h1 h2 => ⟨⟨st', h1, h2⟩, hv''⟩
  have href : SgtRefinement m mJ (RelT f RT) :=
    sgt_refinement_trans hfair'.sgt sgtX sgtJ hrefXv hrefJ'
      fun _ sX _ _ _ hvJ h1 ⟨σ, h2⟩ => ⟨sX, σ, h1.1, h1.2, hvJ, h2⟩
  -- the nodes of Das related to an MVA state are those of the fair network trace
  have hnode : ∀ {s : (Net f).State} {sM : MvaState} {sJ : (impl f).State},
      (fullRefinement f h2f hquorums).refine s sM → RelT f RT s sJ →
      ∃ sJ', DasRefineMva f sJ' sM ∧ ∀ n, (impl f).node sJ' n = (impl f).node sJ n := by
    intro s sM sJ h ⟨sX, σ, hc⟩
    obtain ⟨sW, -, hS, sX', σI, hvX, hI, sJ', σ', hvJ, hT, hD⟩ := h
    have hc' : Chain f RT s sX' sJ' σ' := ⟨⟨sW, hS, σI, hI⟩, hvX, hvJ, hT⟩
    exact ⟨sJ', hD, fun n => by rw [← chain_dnode hc', chain_dnode hc]⟩
  -- the relation between the trace of MVA and the trace of Das
  have hrefMJ : SgtRefinement mM mJ fun sM sJ =>
      ∃ s, (fullRefinement f h2f hquorums).refine s sM ∧ RelT f RT s sJ :=
    sgt_refinement_trans sgtM hfair'.sgt sgtJ (sgt_refinement_sym.1 hrefM) href
      fun _ s _ _ _ _ h1 h2 => ⟨s, h1, h2⟩
  -- the propagation of valid votes, at the level of Das
  have hmvaJ : BoundedEventual mJ (MvaSpreadJ f) voteDelay := by
    refine bounded_eventual_refine sgtM sgtJ hrefMJ ?_ hmva
    intro sM sM' sJ sJ' _ _ hA _ _ ⟨s, h1, h2⟩ ⟨s', h1', h2'⟩ h n v hh1 hh2 hn1 hn2 hv
    obtain ⟨sJ1, hD1, he1⟩ := hnode h1 h2
    obtain ⟨sJ2, hD2, he2⟩ := hnode h1' h2'
    rw [← he2, hD2.valid_vote]
    rw [← he1] at hv
    refine hA h n v hh1 hh2 hn1 hn2 ?_
    rcases hv with hv | hv
    · exact .inl ((hD1.valid_vote h v).1 hv)
    · exact .inr ((hD1.proposal_honest h v ((node_is_byz_false h).1 hh2)).1 hv)
  have hmain :=
    das_prob_return RT hRT hfair' sgtW hrefW' sgtX hrefX' sgtJ hrefJ' hmvaJ rfl hrecons k
  rw [dasHopeInit_eq rfl] at hmain
  refine bounded_prob_eventual_refine sgtJ sgtM (sgt_refinement_sym.1 hrefMJ) ?_ hmain
  intro sJ sJ' sM sM' _ _ hA _ _ ⟨s, h1, h2⟩ ⟨s', h1', h2'⟩ hp n hn1 hn2
  obtain ⟨sJ1, hD1, he1⟩ := hnode h1 h2
  obtain ⟨sJ2, hD2, he2⟩ := hnode h1' h2'
  refine (hD2.return n).1 ?_
  rw [he2]
  refine hA (fun j hj1 hj2 => ?_) n hn1 hn2
  obtain ⟨v, hv⟩ := hp j hj1 hj2
  rw [← he1, (hD1.proposal_honest j v ((node_is_byz_false j).1 hj2)).2 hv]
  simp

end Link

end Das
