import ConsensusCandidate.ProposalSelection.TrialAction

namespace ConsensusCandidate.ProposalSelection

open Semantics Byzantine

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig]

private abbrev J (f : ℕ) := withReliableBroadcast f

attribute [local instance_reducible] withReliableBroadcast

private def outcomeState {f : ℕ} (s : (J f).State) (actor : ℕ) (out : Node) : (J f).State :=
  (J f).lift s ((J f).base.doLocalStep actor out s.1)

private theorem outcome_node {f : ℕ} (s : (J f).State) (actor : ℕ) (out : Node) (n : ℕ) :
    (J f).node (outcomeState s actor out) n = if n = actor then out else (J f).node s n :=
  MvaImpl.node_doLocalStep _ _ _ _ _

private theorem local_reachable {f : ℕ} {s : (J f).State} {actor : ℕ}
    (hp : actor ∈ participants) (hh : nodeIsByz actor = false) {e : Node × ℚ}
    (he : e ∈ (((J f).node s actor).advance (List.range (3 * f + 1)) f).outcomes) :
    (J f).sem.Reachable s (outcomeState s actor e.1) := by
  let q := e.2
  have hlocal : (J f).base.LocalProbStep s.1 ((J f).base.localStepDist actor s.1) := .localStep hp hh
  have hm : ((J f).base.doLocalStep actor e.1 s.1, q) ∈ (J f).base.localStepDist actor s.1 :=
    List.mem_map_of_mem he
  have hstep := MvaImplWithRBC.Step.ofLocal (MvaImplWithRBC.LocalProbStep.base hlocal)
    (List.mem_map_of_mem hm)
  exact .single hstep

private theorem outcome_no_new {f owner round actor : ℕ} {s : (J f).State} {out : Node}
    (h : NoNew ((J f).node s actor) out owner round) :
    ∀ n ∈ participants, nodeIsByz n = false → ∀ b,
      EstimateAuthored f (outcomeState s actor out) n owner (round + 1) b →
      EstimateAuthored f s n owner (round + 1) b := by
  intro n hn hh b hb
  unfold EstimateAuthored at hb ⊢
  rw [outcome_node] at hb
  split at hb
  · subst n
    exact h b hb
  · exact hb

private theorem outcome_only_adds {f owner round actor : ℕ} {s : (J f).State} {out : Node}
    {target : Bool} (h : MayAdd ((J f).node s actor) out owner round target) :
    ∀ n ∈ participants, nodeIsByz n = false → ∀ b,
      EstimateAuthored f (outcomeState s actor out) n owner (round + 1) b →
      EstimateAuthored f s n owner (round + 1) b ∨ (n = actor ∧ b = target) := by
  intro n hn hh b hb
  unfold EstimateAuthored at hb ⊢
  rw [outcome_node] at hb
  split at hb
  · subst n
    exact (h b hb).imp id (fun he => ⟨rfl, he⟩)
  · exact .inl hb

private theorem outcome_authored {f owner round actor : ℕ} {s : (J f).State} {out : Node}
    {b : Bool} (h : nodeAuthored out owner (round + 1) b) :
    EstimateAuthored f (outcomeState s actor out) actor owner (round + 1) b := by
  unfold EstimateAuthored
  rw [outcome_node, if_pos rfl]
  exact h

/-- Whether or not a previous sender has already picked a target, a ready
source-round view provides a persistent snapshot for the trial. -/
private theorem select_target {f owner round : ℕ} {s : (J f).State}
    (good : TrialGood f owner round s) {votes : RoundVotes}
    (obs : RoundObservation s.2.valueOf owner round votes)
    (ready : hasQuorum f (voters (List.range (3 * f + 1))
      (votes.eligibleFinalVotes (List.range (3 * f + 1)) f) fun _ => true) = true) :
    ∃ bit, PreferenceSnapshot s.2.valueOf (List.range (3 * f + 1)) f owner round bit ∧
      ∀ n ∈ participants, nodeIsByz n = false → ∀ b,
        EstimateAuthored f s n owner (round + 1) b → b = bit := by
  rcases good with quiet | aligned
  · obtain ⟨bit, snapshot⟩ := PreferenceSnapshot.of_finish List.nodup_range obs ready
    exact ⟨bit, snapshot, fun n hn hh b hb => (quiet n hn hh b hb).elim⟩
  · exact aligned

/-- In the designated round, fixing all favorable local coin outcomes
preserves trial goodness and costs one bit of probability per author. -/
theorem trial_local_submartingale {f owner round : ℕ} [StandardConfig f] {s : (J f).State}
    (valid : (J f).sem.ValidState s) (actor : ℕ) (hp : actor ∈ participants) (hh : nodeIsByz actor = false) :
    coinPotential (TrialGood f owner round) (trialRemaining f owner round) s ≤
      (((((J f).node s actor).advance (List.range (3 * f + 1)) f).outcomes).map fun e =>
        coinPotential (TrialGood f owner round) (trialRemaining f owner round)
          (outcomeState s actor e.1) * e.2).sum := by
  classical
  let W := coinPotential (TrialGood f owner round) (trialRemaining f owner round)
  have nonnegative (t : (J f).State) : 0 ≤ W t := coinPotential_nonneg _ _ _
  change W s ≤ ((((J f).node s actor).advance (List.range (3 * f + 1)) f).outcomes.map
    fun e => W (outcomeState s actor e.1) * e.2).sum
  generalize hA : ((J f).node s actor).advance (List.range (3 * f + 1)) f = A
  have reach (e : Node × ℚ) (he : e ∈ A.outcomes) : (J f).sem.Reachable s (outcomeState s actor e.1) :=
    local_reachable hp hh (by rwa [hA])
  have pos := A.outcomes_valid.1
  by_cases hs : TrialGood f owner round s
  · have profile : TrialAction s.2.valueOf f owner round ((J f).node s actor) A :=
      hA ▸ TrialAction.advance (reachable_node_observation f valid actor) (reachable_estimate_levels f valid actor)
    cases profile with
    | quiet unchanged =>
      have per (e : Node × ℚ) (he : e ∈ A.outcomes) : W s ≤ W (outcomeState s actor e.1) := by
        have hr := reach e he
        exact coinPotential_mono _ _ hs (hs.preserved_without_author hr (outcome_no_new (unchanged e he)))
          (trialRemaining_mono hr)
      have weighted (L : List (Node × ℚ)) (sub : L ⊆ A.outcomes) :
          W s * (L.map Prod.snd).sum ≤ (L.map fun e => W (outcomeState s actor e.1) * e.2).sum := by
        induction L with
        | nil => simp
        | cons e L ih =>
          have he := sub List.mem_cons_self
          have hhead := mul_le_mul_of_nonneg_right (per e he) (pos e he)
          have htail := ih (fun _ hx => sub (List.mem_cons_of_mem _ hx))
          simpa only [List.map_cons, List.sum_cons, mul_add] using add_le_add hhead htail
      simpa [A.outcomes_valid.2] using weighted A.outcomes (List.Subset.refl _)
    | fixed next bit votes obs carry added =>
      have hc : Carries (finishAction (List.range (3 * f + 1)) f
          (votes.eligibleFinalVotes (List.range (3 * f + 1)) f)) bit := by
        rcases carry with hd | ha
        · exact hd.symm ▸ Carries.decided bit
        · exact ha.symm ▸ Carries.adopted bit
      obtain ⟨target, snapshot, halign⟩ := select_target hs obs (finishing_has_quorum hc)
      have matchBit : bit = target := by
        rcases snapshot.carry_or_sample obs List.length_range List.nodup_range hc with h | h
        · exact h
        · rcases carry with he | he <;> rw [he] at h <;> cases h
      subst bit
      have hreach := reach (next, 1) List.mem_cons_self
      have g := trialGood_add_matching snapshot halign hreach (outcome_only_adds added)
      simpa [LocalAction.outcomes] using
        coinPotential_mono _ _ hs g (trialRemaining_mono hreach)
    | coin zero one votes obs sample absent zeroNew oneNew zeroOut oneOut =>
      have hfinish := finishing_has_quorum (sample.symm ▸ Carries.sampled false)
      obtain ⟨target, snapshot, halign⟩ := select_target hs obs hfinish
      have hre0 := reach (zero, 1 / 2) List.mem_cons_self
      have hre1 := reach (one, 1 / 2)
        (List.mem_cons_of_mem _ List.mem_cons_self)
      cases target with
      | false =>
        have good0 := trialGood_add_matching snapshot halign hre0 (outcome_only_adds zeroNew)
        have spend := trialRemaining_spent hre0 hp ((node_is_byz_false actor).1 hh) absent
          (outcome_authored zeroOut)
        simpa [LocalAction.outcomes] using coinPotential_coin _ _
          (u := outcomeState s actor one) good0 spend
      | true =>
        have good1 := trialGood_add_matching snapshot halign hre1 (outcome_only_adds oneNew)
        have spend := trialRemaining_spent hre1 hp ((node_is_byz_false actor).1 hh) absent
          (outcome_authored oneOut)
        simpa [LocalAction.outcomes, add_comm] using coinPotential_coin _ _
          (u := outcomeState s actor zero) good1 spend
  · have hz : W s = 0 := by simp [W, coinPotential, hs]
    rw [hz]
    apply List.sum_nonneg
    intro q hq
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hq
    exact mul_nonneg (nonnegative _) (pos e he)

private theorem trial_unchanged_step {f owner round : ℕ} [StandardConfig f] {s : (J f).State}
    (D : Dist (J f).State) (dist : DistProbValid D)
    (evidence : ∀ e ∈ D, (J f).sem.Reachable s e.1 ∧
      ∀ n ∈ participants, nodeIsByz n = false → ∀ b,
        EstimateAuthored f e.1 n owner (round + 1) b → EstimateAuthored f s n owner (round + 1) b) :
    coinPotential (TrialGood f owner round) (trialRemaining f owner round) s ≤
      (D.map fun e => coinPotential (TrialGood f owner round) (trialRemaining f owner round) e.1 * e.2).sum := by
  classical
  let W := coinPotential (TrialGood f owner round) (trialRemaining f owner round)
  change W s ≤ (D.map fun e => W e.1 * e.2).sum
  have pointwise : ∀ e ∈ D, W s ≤ W e.1 := by
    intro e he
    by_cases hs : TrialGood f owner round s
    · obtain ⟨hr, unchanged⟩ := evidence e he
      exact coinPotential_mono _ _ hs (hs.preserved_without_author hr unchanged) (trialRemaining_mono hr)
    · have hz : W s = 0 := by simp [W, coinPotential, hs]
      rw [hz]
      exact coinPotential_nonneg _ _ _
  have weighted : ∀ L : Dist (J f).State, L ⊆ D →
      W s * (L.map Prod.snd).sum ≤ (L.map fun e => W e.1 * e.2).sum := by
    intro L
    induction L with
    | nil => simp
    | cons e L ih =>
      intro sub
      have he := sub List.mem_cons_self
      have head := mul_le_mul_of_nonneg_right (pointwise e he) (dist.1 e he)
      have tail := ih (fun _ hm => sub (List.mem_cons_of_mem _ hm))
      simpa only [List.map_cons, List.sum_cons, mul_add] using add_le_add head tail
  simpa [dist.2] using weighted D (List.Subset.refl _)

/-- The trial potential survives an adversary's full logical schedule. Only
honest local actions that author the designated estimate use the coin budget. -/
theorem trial_transition_submartingale {f owner round : ℕ} [StandardConfig f] {s : (J f).State}
    (valid : (J f).sem.ValidState s) {D : Dist (J f).State} (h : (J f).probSem.transition s D) :
    coinPotential (TrialGood f owner round) (trialRemaining f owner round) s ≤
      (D.map fun e => coinPotential (TrialGood f owner round) (trialRemaining f owner round) e.1 * e.2).sum := by
  have noAuthor (unchanged : ∀ e ∈ D, ∀ n, ((J f).node e.1 n).outgoing = ((J f).node s n).outgoing) :
      coinPotential (TrialGood f owner round) (trialRemaining f owner round) s ≤
        (D.map fun e => coinPotential (TrialGood f owner round) (trialRemaining f owner round) e.1 * e.2).sum :=
    trial_unchanged_step D ((J f).probSem.transition_valid _ _ h) (fun e he =>
        ⟨(J f).probSem.transition_reachable _ _ h e he, fun n hn hh b hb => by
          unfold EstimateAuthored at hb ⊢
          rwa [unchanged e he n] at hb⟩)
  cases h with
  | addValidVote =>
    apply noAuthor
    intro e he n
    rw [List.mem_singleton.1 he, MvaImplWithRBC.doAddValidVote]
    change ((J f).base.node ((J f).base.doAddValidVote _ _ s.1) n).outgoing = _
    rw [MvaImpl.node_doAddValidVote]
    split <;> (first | subst n | skip) <;> rfl
  | propose =>
    apply noAuthor
    intro e he n
    rw [List.mem_singleton.1 he, MvaImplWithRBC.doPropose]
    change ((J f).base.node ((J f).base.doPropose _ _ s.1) n).outgoing = _
    rw [MvaImpl.node_doPropose]
    split <;> (first | subst n | skip) <;> rfl
  | «return» =>
    apply noAuthor
    intro e he n
    rw [List.mem_singleton.1 he, MvaImplWithRBC.doReturn]
    change ((J f).base.node ((J f).base.doReturn _ s.1) n).outgoing = _
    rw [MvaImpl.node_doReturn]
    split <;> (first | subst n | skip) <;> rfl
  | ofLocal h =>
    cases h with
    | @base _ _ hb =>
      cases hb with
      | @localStep actor _ hp hh =>
        simp only [MvaImpl.localStepDist, List.map_map, Function.comp_def]
        exact trial_local_submartingale (owner := owner) (round := round) valid actor hp hh
      | @deliver actor msg _ _ _ _ =>
        apply noAuthor
        intro e he n
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
        rw [List.mem_singleton.1 ha]
        change ((J f).base.node ((J f).base.doDeliver actor msg s.1) n).outgoing = _
        rw [MvaImpl.node_doDeliver]
        split
        · subst n
          exact receiveProgress_outgoing _ _ _
        · rfl
      | asksAdversary =>
        apply noAuthor
        intro e he _
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha
        rfl
      | _ =>
        apply noAuthor
        intro e he n
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
        rw [List.mem_singleton.1 ha]
        first
        | rfl
        | simp only [MvaImplWithRBC.lift, MvaImplWithRBC.node, Prod.fst, MvaImpl.node_doSend,
            MvaImpl.node_doAsksActivate, MvaImpl.node_doAsksDeal, MvaImpl.node_doAsksReconstruct,
            MvaImpl.node_doAsksCallEval, MvaImpl.node_doCrhCallEval, MvaImpl.node_doAsksDelivDeal,
            MvaImpl.node_doAsksDelivEval, MvaImpl.node_doCrhDelivEval]
          split <;> (first | subst n | skip) <;> rfl
    | @rbcDeliver actor id payload _ _ _ _ _ =>
      apply noAuthor
      intro e he n
      rw [List.mem_singleton.1 he, MvaImplWithRBC.node_doRbcDeliver]
      split
      · subst n
        exact deliver_outgoing _ _ _ _
      · rfl
    | rbcActivate _ _ =>
      apply noAuthor
      intro e he n
      rw [List.mem_singleton.1 he, MvaImplWithRBC.node_doRbcActivate]
      split <;> (first | subst n | skip) <;> rfl
    | rbcBroadcast _ _ =>
      apply noAuthor
      intro e he n
      rw [List.mem_singleton.1 he, MvaImplWithRBC.node_doRbcBroadcast]
      split <;> (first | subst n | skip) <;> rfl
    | rbcAdversary _ =>
      apply noAuthor
      intro e he _
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 he
      rfl

theorem trial_survives_schedule {f owner round : ℕ} [StandardConfig f]
    {s : (J f).State} {q : ℚ} {D : Dist (J f).State}
    (valid : (J f).sem.ValidState s) (weight : 0 ≤ q) (good : TrialGood f owner round s)
    (execution : (J f).probSem.Reachable [(s, q)] D) :
    SatisfyProbLowerBound (TrialGood f owner round) D
      ((1 / 2 : ℚ) ^ trialRemaining f owner round s * q) :=
  coin_budget_reachable _ _ (fun _ _ hv h => trial_transition_submartingale hv h) valid weight good execution

/-- The next estimate index above a fixed finite frontier has no authors at
the start of the trial. -/
theorem trial_good_at_frontier {f owner round : ℕ} {s : (J f).State}
    (valid : (J f).sem.ValidState s)
    (bound : ∀ n ∈ participants, nodeIsByz n = false → ∀ i,
      ((J f).node s n).instances.lookup owner = some i → i.round ≤ round) :
    TrialGood f owner round s := by
  refine .inl ?_
  intro n hn hh b ha
  obtain ⟨i, hi, he⟩ := reachable_estimate_levels f valid n owner (round + 1) b ha
  have hle := bound n hn hh i hi
  omega

/-- From a quiet frontier, a trial remains aligned with a fixed positive
probability over any finite scheduler continuation. -/
theorem good_trial_mass_at_frontier {f owner round : ℕ} [StandardConfig f]
    {s : (J f).State} {q : ℚ} {D : Dist (J f).State}
    (valid : (J f).sem.ValidState s) (weight : 0 ≤ q)
    (bound : ∀ n ∈ participants, nodeIsByz n = false → ∀ i,
      ((J f).node s n).instances.lookup owner = some i → i.round ≤ round)
    (execution : (J f).probSem.Reachable [(s, q)] D) :
    SatisfyProbLowerBound (TrialGood f owner round) D ((1 / 2 : ℚ) ^ (3 * f + 1) * q) := by
  classical
  apply satisfy_prob_lower_bound_weaken
    (trial_survives_schedule valid weight (trial_good_at_frontier valid bound) execution)
  apply mul_le_mul_of_nonneg_right _ weight
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  exact (List.length_filter_le _ _).trans (byzantine_participant_len f).le

end ConsensusCandidate.ProposalSelection
