import ConsensusCandidate.Specs.DasSafety

/-!
# Safety of the Das protocol

Port of `specs/das/Das.v` (section `DasProps`, lines 1472–2074: from `das_rbc1_input_inv` to
`das_safety`), continuing `ConsensusCandidate.Specs.DasSafety`.

The inputs of honest nodes to RBC1, RBC2 and TRO in round `r + 1` are justified by their decision
in round `r` (`das_rbc1_input_inv_commit`, `das_tro_vote_inv_commit`, `das_tro_rbc2_input_inv`).
Hence, if no node has made a decision other than `committed v` or `maybeCommitted v` in round `r`,
the same holds in every later round (`das_honest_commit_decision_chain`). Since a commit of `v` in
round `r` forbids other decisions in round `r` (`das_committed_maybecommitted`), two honest nodes
that commit, in any rounds, commit the same value (`das_safety`).

Differences from the Rocq development (in addition to those of `ConsensusCandidate.Specs.DasSafety`):
* As there, Rocq's `NatMap_find nid (rbc_inputs ...) = Some val` / `= None` for RBC1 or RBC2 of
  round `r` is `rbcValue st.1.2 (rbc1Id nid r) = some val` / `= none` (`rbc2Id` for RBC2).
* The new-value case analysis of the Rocq proofs (which step broadcast an RBC value, voted or
  proposed in TRO) is factored into `step_rbc1_new`, `step_rbc2_new`, `step_tro_vote_new` and
  `step_tro_proposal_new`; the decision-step cases of `das_rbc1_input_inv_commit` and
  `das_tro_vote_inv_commit` share `step_commit_decision`.
* `das_tro_rbc2_input_inv`: Rocq's `match ... with None => False | Some l => Exists ... l end` is
  `∃ out, lookup r = some out ∧ ∃ e ∈ out, ...`.
* `das_tro_vote_inv` and `das_safety` keep the honesty hypotheses of the Rocq statements, which
  their Lean proofs do not use: only honest nodes vote in TRO, and the decisions of byzantine nodes
  stay `undecided`.
-/

open Semantics Byzantine

attribute [local instance_reducible] Das.impl

namespace Das

/-! ### What a step adds -/

section StepNew

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [AsksConfig] [TroConfig] {f : ℕ} [StandardConfig f]

/-- A new RBC value is broadcast by an honest sender through `rbcBroadcast`, or by a byzantine
sender. -/
theorem step_rbc_new_value {st st' : (impl f).State} (hstep : (impl f).sem.step st st')
    {i : RbcId} {p : ByteString} (h : st'.1.2.valueOf i = some p) :
    st.1.2.valueOf i = some p ∨
      ((i.2, p) ∈ ((impl f).rbcBroadcast i.1 ((impl f).node st i.1)).2 ∧
        ∀ n, (impl f).node st' n = (impl f).node st n) ∨
      nodeIsByz i.1 = true := by
  cases step_cases hstep with
  | stutter _ hr | addValidVote _ _ _ _ _ hr | propose _ _ _ _ _ hr | decide _ _ _ _ hr
  | act _ _ _ _ _ _ _ _ hr
  | @«return» _ _ _ _ _ _ _ hr _ | troActivate _ _ _ hr | troVote _ _ _ hr | troPropose _ _ _ hr
  | troDeliver _ _ _ _ _ _ _ hr | troAdversary _ _ hr
  | rbcDeliver _ _ _ _ _ _ hr =>
    rw [hr] at h
    exact .inl h
  | rbcActivate _ _ _ hr =>
    rw [hr, RbcState.valueOf_activateAll] at h
    exact .inl h
  | @rbcBroadcast m _ _ hn hr =>
    rw [hr] at h
    rcases RbcState.valueOf_broadcastAll h with h | ⟨h1, h2⟩
    · exact .inl h
    · subst h1
      exact .inr (.inl ⟨h2, hn⟩)
  | @rbcByz m tag q _ hb _ _ hr =>
    rw [hr, RbcState.valueOf_broadcast] at h
    split_ifs at h with hi
    · subst hi
      exact .inr (.inr hb)
    · exact .inl h

theorem step_rbc1_new {st st' : (impl f).State} (hstep : (impl f).sem.step st st') {nid r : ℕ}
    {v : ConsensusVal} (hh : nodeAssump nid = .honest)
    (h : rbcValue st'.1.2 (rbc1Id nid r) = some v) :
    rbcValue st.1.2 (rbc1Id nid r) = some v ∨
      (((impl f).node st nid).rbc1Input r = some v ∧
        ∀ n, (impl f).node st' n = (impl f).node st n) := by
  obtain ⟨p, hp, hd⟩ := rbcValue_eq_some.1 h
  rcases step_rbc_new_value hstep hp with h0 | ⟨hb, hn⟩ | hb
  · exact .inl (rbcValue_eq_some.2 ⟨p, h0, hd⟩)
  · obtain ⟨r', w, ⟨ht, hw⟩ | ⟨ht, -⟩, hpw⟩ := mem_rbcBroadcast hb
    · have ht' : r = r' := (rbc1Id_tag_inj (s := nid) (s' := nid)).1 ht
      have hpw' : p = ConsensusValSerial.encode w := hpw
      subst ht' hpw'
      rw [ConsensusValSerial.decode_encode, Option.some.injEq] at hd
      subst hd
      exact .inr ⟨hw, hn⟩
    · exact (rbc1Id_tag_ne_rbc2Id (s := nid) (s' := nid) ht).elim
  · rw [rbc1Id_fst, node_is_byz_true, hh] at hb
    cases hb

theorem step_rbc2_new {st st' : (impl f).State} (hstep : (impl f).sem.step st st') {nid r : ℕ}
    {v : ConsensusVal} (hh : nodeAssump nid = .honest)
    (h : rbcValue st'.1.2 (rbc2Id nid r) = some v) :
    rbcValue st.1.2 (rbc2Id nid r) = some v ∨
      (((impl f).node st nid).rbc2Input r = some v ∧
        ∀ n, (impl f).node st' n = (impl f).node st n) := by
  obtain ⟨p, hp, hd⟩ := rbcValue_eq_some.1 h
  rcases step_rbc_new_value hstep hp with h0 | ⟨hb, hn⟩ | hb
  · exact .inl (rbcValue_eq_some.2 ⟨p, h0, hd⟩)
  · obtain ⟨r', w, ⟨ht, -⟩ | ⟨ht, hw⟩, hpw⟩ := mem_rbcBroadcast hb
    · exact (rbc1Id_tag_ne_rbc2Id (s := nid) (s' := nid) ht.symm).elim
    · have ht' : r = r' := (rbc2Id_tag_inj (s := nid) (s' := nid)).1 ht
      have hpw' : p = ConsensusValSerial.encode w := hpw
      subst ht' hpw'
      rw [ConsensusValSerial.decode_encode, Option.some.injEq] at hd
      subst hd
      exact .inr ⟨hw, hn⟩
  · rw [rbc2Id_fst, node_is_byz_true, hh] at hb
    cases hb

/-- A new TRO vote of a node comes from its `troAddValidVote` handler. -/
theorem step_tro_vote_new {st st' : (impl f).State} (hstep : (impl f).sem.step st st')
    {n r : ℕ} {v : ConsensusVal} (h : (n, v) ∈ (st'.2.inst r).validVotes) :
    (n, v) ∈ (st.2.inst r).validVotes ∨
      (((impl f).node st n).AddValidVotePre r v ∧
        ∀ k, (impl f).node st' k = (impl f).node st k) := by
  cases step_cases hstep with
  | stutter _ _ ht | addValidVote _ _ _ _ _ _ ht | propose _ _ _ _ _ _ ht | decide _ _ _ _ _ ht
  | act _ _ _ _ _ _ _ _ _ ht
  | @«return» _ _ _ _ _ _ _ _ ht | rbcActivate _ _ _ _ ht | rbcBroadcast _ _ _ _ ht
  | rbcDeliver _ _ _ _ _ _ _ ht
  | rbcByz _ _ _ _ _ ht =>
    rw [ht] at h
    exact .inl h
  | troActivate _ _ _ _ hi =>
    rw [hi] at h
    exact .inl h
  | @troVote m _ _ hn _ ht =>
    rw [ht, (TroState.voteAll_inst _ _ _ _).2.2] at h
    rcases h with ⟨rfl, h, -⟩ | h
    · exact .inr ⟨mem_troAddValidVote h, hn⟩
    · exact .inl h
  | troPropose _ _ _ _ ht =>
    rw [ht, (TroState.proposeAll_inst _ _ _ _).1] at h
    exact .inl h
  | @troDeliver m r' _ _ _ _ _ _ _ _ _ _ _ ht =>
    rw [ht] at h
    by_cases hr : r = r'
    · subst hr
      rw [TroState.inst_update_eq] at h
      exact .inl h
    · rw [TroState.inst_update_ne _ _ _ _ hr] at h
      exact .inl h
  | @troAdversary r' i' hl _ _ ht =>
    rw [ht] at h
    by_cases hr : r = r'
    · subst hr
      rw [TroState.inst_update_eq, hl.fields.1] at h
      exact .inl h
    · rw [TroState.inst_update_ne _ _ _ _ hr] at h
      exact .inl h

/-- A new TRO proposal of an honest node is the value output by its RBC1 instance. -/
theorem step_tro_proposal_new {st st' : (impl f).State} (hstep : (impl f).sem.step st st')
    {n r : ℕ} {v : ConsensusVal} (h : (n, v) ∈ (st'.2.inst r).proposals) :
    (n, v) ∈ (st.2.inst r).proposals ∨
      ((impl f).node st n).rbc1Outputs.lookup (r, n) = some v ∨ nodeIsByz n = true := by
  cases step_cases hstep with
  | stutter _ _ ht | addValidVote _ _ _ _ _ _ ht | propose _ _ _ _ _ _ ht | decide _ _ _ _ _ ht
  | act _ _ _ _ _ _ _ _ _ ht
  | @«return» _ _ _ _ _ _ _ _ ht | rbcActivate _ _ _ _ ht | rbcBroadcast _ _ _ _ ht
  | rbcDeliver _ _ _ _ _ _ _ ht
  | rbcByz _ _ _ _ _ ht =>
    rw [ht] at h
    exact .inl h
  | troActivate _ _ _ _ hi =>
    rw [hi] at h
    exact .inl h
  | troVote _ _ _ _ ht =>
    rw [ht, (TroState.voteAll_inst _ _ _ _).1] at h
    exact .inl h
  | @troPropose m _ _ _ _ ht =>
    rw [ht] at h
    rcases (TroState.proposeAll_inst _ _ _ _).2.2 n v h with ⟨rfl, h⟩ | h
    · exact .inr (.inl (mem_troPropose h))
    · exact .inl h
  | @troDeliver m r' _ _ _ _ _ _ _ _ _ _ _ ht =>
    rw [ht] at h
    by_cases hr : r = r'
    · subst hr
      rw [TroState.inst_update_eq] at h
      exact .inl h
    · rw [TroState.inst_update_ne _ _ _ _ hr] at h
      exact .inl h
  | @troAdversary r' i' hl _ _ ht =>
    rw [ht] at h
    by_cases hr : r = r'
    · subst hr
      rw [TroState.inst_update_eq] at h
      rcases hl.fields.2.2 n v h with h | h
      · exact .inl h
      · exact .inr (.inr h)
    · rw [TroState.inst_update_ne _ _ _ _ hr] at h
      exact .inl h

/-- The TRO output of a round, once received by a node, does not change. -/
theorem step_troOutputs_mono {st st' : (impl f).State} (hval : (impl f).sem.ValidState st)
    (hstep : (impl f).sem.step st st') {n r : ℕ} {out : TroOutput}
    (h : ((impl f).node st n).troOutputs.lookup r = some out) :
    ((impl f).node st' n).troOutputs.lookup r = some out := by
  cases step_cases hstep with
  | stutter hn | rbcActivate _ _ hn | rbcBroadcast _ _ hn | rbcByz _ _ _ hn
  | troActivate _ _ hn | troVote _ _ hn
  | troPropose _ _ hn | troAdversary _ hn => rw [hn]; exact h
  | @addValidVote m _ _ _ hn hn' | @propose m _ _ _ hn hn' | @decide m _ _ hn hn'
  | @«return» m _ _ _ _ hn hn' _ _ | @rbcDeliver m _ _ _ _ _ _ hn hn' | @act m _ _ _ _ _ _ hn hn' =>
    by_cases e : n = m
    · subst e
      rw [hn]
      simpa [Node.propose_ite, Node.addValidVote, Node.setReturned] using h
    · rw [hn' _ e]
      exact h
  | @troDeliver m r' _ _ out' _ _ _ _ hpre hn hn' =>
    by_cases e : n = m
    · subst e
      rw [hn]
      by_cases hr : r = r'
      · subst hr
        rw [das_node_tro_outputs_correct hval, hpre.1] at h
        cases h
      · simpa [Node.recvTroOutput, Finmap.lookup_insert_of_ne _ hr] using h
    · rw [hn' _ e]
      exact h

end StepNew

/-- If a node had made a decision in round `r`, and commits or maybe commits `v` in round `r`
after a step, then it had committed or maybe committed `v` (the decision steps from a decided
round). -/
theorem step_commit_decision [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant]
    [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] [ConsensusAssump] {f : ℕ}
    [StandardConfig f] {st st' : (impl f).State} (hval : (impl f).sem.ValidState st)
    (hstep : (impl f).sem.step st st') {nid r : ℕ} {v : ConsensusVal}
    (hnu : ((impl f).node st nid).decision r ≠ .undecided)
    (h : ((impl f).node st' nid).decision r = .committed v ∨
      ((impl f).node st' nid).decision r = .maybeCommitted v) :
    ((impl f).node st nid).decision r = .committed v ∨
      ((impl f).node st nid).decision r = .maybeCommitted v := by
  rcases step_decision hstep nid with e | e
  · rwa [e] at h
  · rw [e] at h
    rcases Node.decideAll_decision_cases _ r with
      e' | ⟨w, h1, e'⟩ | ⟨w, h1, h2, e'⟩ | ⟨-, e'⟩ <;> rw [e'] at h
    · exact h
    · rcases h with h | h <;> cases h
      rcases hd : ((impl f).node st nid).decision r with _ | _ | x | x
      · exact absurd hd hnu
      · exact absurd h1 (das_uncommitted_no_commit' hval r nid _ hd)
      · rw [das_maybecommitted_uniq_3 hval hd h1]
        exact .inr rfl
      · rw [das_commit_implies_commit (das_committed_prop hval r nid x hd) h1]
        exact .inl rfl
    · rcases h with h | h <;> cases h
      rcases hd : ((impl f).node st nid).decision r with _ | _ | x | x
      · exact absurd hd hnu
      · exact absurd h1 (das_uncommitted_no_maybecommit' hval r nid _ hd)
      · rw [das_maybecommitted_uniq_2 hval hd h1]
        exact .inr rfl
      · rw [das_commit_implies_maybecommit' f (das_committed_prop hval r nid x hd) h1]
        exact .inl rfl
    · rcases h with h | h <;> cases h

/-! #### Inputs of honest nodes, and the chain of decisions -/

section Chain

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [AsksConfig] [TroConfig] [ConsensusAssump] {f : ℕ} [StandardConfig f]

/-- Port of `das_rbc1_input_inv` (`Das.v:1472`). -/
theorem das_rbc1_input_inv {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    (r nid : ℕ) (v : ConsensusVal) (hh : nodeAssump nid = .honest)
    (h : rbcValue st.1.2 (rbc1Id nid (r + 1)) = some v) :
    ((impl f).node st nid).proposal = some v ∨
      ∃ nid', nodeAssump nid' = .honest ∧ rbcValue st.1.2 (rbc2Id nid' r) = some v := by
  induction hval with
  | init => simp [rbcValue, RbcState.valueOf, MvaImplWithRbcTro.sem, MvaImplWithRbcTro.init,
      MvaImplWithRBC.init, RbcState.init] at h
  | @step s0 s1 hv hstep ih =>
    rcases step_rbc1_new hstep hh h with h0 | ⟨hin, hn⟩
    · rcases ih h0 with h1 | ⟨n', h1, h2⟩
      · left
        rw [← das_propose_mono (.single hstep) nid (by simp [h1])]
        exact h1
      · exact .inr ⟨n', h1, step_rbcValue hstep h2⟩
    · rw [hn]
      simp only [Node.rbc1Input] at hin
      rcases hd : ((impl f).node s0 nid).decision r with _ | _ | w | w <;> rw [hd] at hin
      · cases hin
      · exact .inl hin
      · cases hin
        right
        have hq := das_maybecommit_weak_quorum' hv r nid _ hd
        obtain ⟨x, hx, hxh⟩ := weak_quorum_exists_honest hq
        simp only [List.mem_filter, decide_eq_true_eq] at hx
        exact ⟨x, hxh, step_rbcValue hstep (das_node_rbc2_outputs_correct hv r nid x _ hx.2)⟩
      · cases hin
        right
        have hq := das_committed_prop hv r nid _ hd
        rw [Node.commitPre_iff] at hq
        obtain ⟨x, hx, hxh⟩ := quorum_exists_honest hq
        simp only [List.mem_filter, decide_eq_true_eq] at hx
        exact ⟨x, hxh, step_rbcValue hstep (das_node_rbc2_outputs_correct hv r nid x _ hx.2)⟩

omit [ConsensusAssump] in
/-- Port of `das_rbc1_input_undecided` (`Das.v:1533`). -/
theorem das_rbc1_input_undecided {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    (r nid : ℕ) (hh : nodeAssump nid = .honest)
    (h : ((impl f).node st nid).decision r = .undecided) :
    rbcValue st.1.2 (rbc1Id nid (r + 1)) = none := by
  induction hval with
  | init => rfl
  | @step s0 s1 hv hstep ih =>
    have hd0 : ((impl f).node s0 nid).decision r = .undecided := by
      by_contra hne
      exact das_undecided_mono (.single hstep) r nid hne h
    rcases hx : rbcValue s1.1.2 (rbc1Id nid (r + 1)) with _ | v
    · rfl
    · exfalso
      rcases step_rbc1_new hstep hh hx with h0 | ⟨hin, -⟩
      · rw [ih hd0] at h0
        cases h0
      · simp [Node.rbc1Input, hd0] at hin

omit [ConsensusAssump] in
/-- Port of `das_rbc1_input_undecided'` (`Das.v:1555`). -/
theorem das_rbc1_input_undecided' {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    (r nid : ℕ) (hh : nodeAssump nid = .honest) (h : rbcValue st.1.2 (rbc1Id nid (r + 1)) ≠ none) :
    ((impl f).node st nid).decision r ≠ .undecided :=
  fun h' => h (das_rbc1_input_undecided hval r nid hh h')

/-- Port of `das_rbc1_input_inv_commit` (`Das.v:1567`). -/
theorem das_rbc1_input_inv_commit {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    (r nid : ℕ) (v : ConsensusVal) (hh : nodeAssump nid = .honest)
    (h : ((impl f).node st nid).decision r = .committed v ∨
      ((impl f).node st nid).decision r = .maybeCommitted v) :
    rbcValue st.1.2 (rbc1Id nid (r + 1)) = none ∨
      rbcValue st.1.2 (rbc1Id nid (r + 1)) = some v := by
  induction hval with
  | init => exact .inl rfl
  | @step s0 s1 hv hstep ih =>
    rcases hx : rbcValue s1.1.2 (rbc1Id nid (r + 1)) with _ | w
    · exact .inl rfl
    · right
      rcases step_rbc1_new hstep hh hx with h0 | ⟨hin, hn⟩
      · have hnu := das_rbc1_input_undecided' hv r nid hh (by rw [h0]; simp)
        rcases ih (step_commit_decision hv hstep hnu h) with h1 | h1 <;> rw [h1] at h0
        · cases h0
        · exact h0.symm
      · rw [hn] at h
        simp only [Node.rbc1Input] at hin
        rcases h with h | h <;> rw [h] at hin <;> exact hin.symm ▸ rfl

-- The honesty hypothesis is not needed: only honest nodes vote in TRO.
set_option linter.unusedVariables false in
omit [ConsensusAssump] in
/-- Port of `das_tro_vote_inv` (`Das.v:1638`). -/
theorem das_tro_vote_inv {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    (r nid : ℕ) (v : ConsensusVal) (hh : nodeAssump nid = .honest)
    (h : (nid, v) ∈ (st.2.inst r).validVotes) : v ∈ ((impl f).node st nid).validVotes := by
  induction hval with
  | init => simp [MvaImplWithRbcTro.sem, MvaImplWithRbcTro.init, TroState.init, TroState.inst,
      TroInst.init] at h
  | @step s0 s1 hv hstep ih =>
    rcases step_tro_vote_new hstep h with h0 | ⟨hpre, hn⟩
    · exact das_valid_vote_mono (.single hstep) nid (ih h0)
    · rw [hn]
      unfold Node.AddValidVotePre at hpre
      split at hpre
      · exact hpre.1
      · exact hpre.1

omit [ConsensusAssump] in
/-- Port of `das_tro_vote_undecided` (`Das.v:1658`). -/
theorem das_tro_vote_undecided {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    (r nid : ℕ) (hh : nodeAssump nid = .honest)
    (h : ((impl f).node st nid).decision r = .undecided) :
    nid ∉ (st.2.inst (r + 1)).validVotes.map Prod.fst := by
  induction hval with
  | init => simp [MvaImplWithRbcTro.sem, MvaImplWithRbcTro.init, TroState.init, TroState.inst,
      TroInst.init]
  | @step s0 s1 hv hstep ih =>
    have hd0 : ((impl f).node s0 nid).decision r = .undecided := by
      by_contra hne
      exact das_undecided_mono (.single hstep) r nid hne h
    intro hm
    obtain ⟨⟨n, v⟩, hv', rfl⟩ := List.mem_map.1 hm
    rcases step_tro_vote_new hstep hv' with h0 | ⟨hpre, -⟩
    · exact ih hd0 (List.mem_map_of_mem h0)
    · simp only [Node.AddValidVotePre, hd0] at hpre
      simp at hpre

omit [ConsensusAssump] in
/-- Port of `das_tro_vote_undecided'` (`Das.v:1679`). -/
theorem das_tro_vote_undecided' {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    (r nid : ℕ) (hh : nodeAssump nid = .honest)
    (h : nid ∈ (st.2.inst (r + 1)).validVotes.map Prod.fst) :
    ((impl f).node st nid).decision r ≠ .undecided :=
  fun h' => das_tro_vote_undecided hval r nid hh h' h

/-- Port of `das_tro_vote_inv_commit` (`Das.v:1690`). -/
theorem das_tro_vote_inv_commit {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    (r nid : ℕ) (v v' : ConsensusVal) (hh : nodeAssump nid = .honest)
    (h : ((impl f).node st nid).decision r = .committed v ∨
      ((impl f).node st nid).decision r = .maybeCommitted v)
    (hv : (nid, v') ∈ (st.2.inst (r + 1)).validVotes) : v = v' := by
  induction hval with
  | init => simp [MvaImplWithRbcTro.sem, MvaImplWithRbcTro.init, TroState.init, TroState.inst,
      TroInst.init] at hv
  | @step s0 s1 hval hstep ih =>
    rcases step_tro_vote_new hstep hv with h0 | ⟨hpre, hn⟩
    · have hnu := das_tro_vote_undecided' hval r nid hh (List.mem_map_of_mem (f := Prod.fst) h0)
      exact ih (step_commit_decision hval hstep hnu h) h0
    · rw [hn] at h
      simp only [Node.AddValidVotePre] at hpre
      rcases h with h | h <;> rw [h] at hpre <;> simpa [eq_comm] using hpre.2.2

omit [ConsensusAssump] in
/-- Port of `das_tro_propose_inv` (`Das.v:1744`). -/
theorem das_tro_propose_inv {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    (r nid : ℕ) (v : ConsensusVal) (hh : nodeAssump nid = .honest)
    (h : (nid, v) ∈ (st.2.inst r).proposals) : rbcValue st.1.2 (rbc1Id nid r) = some v := by
  induction hval with
  | init => simp [MvaImplWithRbcTro.sem, MvaImplWithRbcTro.init, TroState.init, TroState.inst,
      TroInst.init] at h
  | @step s0 s1 hv hstep ih =>
    rcases step_tro_proposal_new hstep h with h0 | h0 | h0
    · exact step_rbcValue hstep (ih h0)
    · exact step_rbcValue hstep (das_node_rbc1_outputs_correct hv r nid nid v h0)
    · rw [node_is_byz_true, hh] at h0
      cases h0

/-! #### The lock of round `0` -/

/-- Where the candidate `v` comes from: the commit of the node; or `v` is backed by a weak quorum, and no
commit to another value can be decided. If none can be decided, it can also be the vote of the node, or its
TRO output of round `0` if it has cast a blank vote. -/
def Node.CandFrom (v : ConsensusVal) (s : Node) : Prop :=
  (∃ b, s.fast.grp.state = some (some b) ∧ b.2 = v) ∨
    (v ∈ s.validVotes ∧ IsWeakQuorum (s.fast.backers v) ∧
      ∀ c : Ballot, IsQuorum c.1 → c.2 ≠ v → s.fast.grp.Dead c) ∨
    ((∀ c : Ballot, IsQuorum c.1 → s.fast.grp.Dead c) ∧
      (s.fast.vote = some (some v) ∨ (s.fast.vote = some none ∧ s.troInput 0 = some v)))

/-- A candidate is still unset before the full state is broadcast, and a node that broadcast a full
positive commit has its committed value as candidate. -/
def Fast.CommitCandidate (F : Fast) : Prop :=
  match F.grp.state, F.grp.stateSent with
  | some (some b), true => F.lock.cand = some b.2
  | some none, _ => True
  | _, _ => F.lock.cand = none

omit [ConsensusAssump] in
theorem commitCandidate_of_valid {st : (impl f).State} (hv : (impl f).sem.ValidState st) (n : ℕ) :
    ((impl f).node st n).fast.CommitCandidate := by
  induction hv with
  | init => rfl
  | @step st st' hv0 hstep ih =>
    rcases step_fast hstep n with e | ⟨-, e | ⟨msg, -, e⟩⟩
    · rwa [e]
    · rw [e]
      let s := (impl f).node st n
      change (s.fastSend n).1.fast.CommitCandidate
      change s.fast.CommitCandidate at ih
      have hm (o : Option Ballot) (h : s.fast.grp.state = some o) :
          (s.fastSend n).1.fast.grp.state = some o := by
        rw [(Node.fastSend_fast n s).2.2.2.2]
        exact Fast.fix_mono h
      have hms (h : s.fast.grp.stateSent = true) :
          (s.fastSend n).1.fast.grp.stateSent = true := by
        rw [(Node.fastSend_fast n s).2.2.2.2]
        exact Fast.fix_stateSent_mono h
      unfold Fast.CommitCandidate at ih ⊢
      cases hs : s.fast.grp.state with
      | some o =>
        rw [hm o hs]
        cases o with
        | none => simp
        | some b =>
          cases hst : s.fast.grp.stateSent with
          | true =>
            rw [hms hst]
            rw [hs, hst] at ih
            exact ((Node.fastSend_lock n s).1 ▸ Lock.send_cand_mono ih)
          | false =>
            rw [hs, hst] at ih
            cases hst' : (s.fastSend n).1.fast.grp.stateSent with
            | true =>
              rw [(Node.fastSend_lock n s).1, (Lock.send_fields _ _ _).2.2.1]
              simp [Node.candInput, hm (some b) hs, hst', Lock.sendCand, ih]
            | false =>
              rw [(Node.fastSend_lock n s).1, (Lock.send_fields _ _ _).2.2.1]
              simp [Node.candInput, hm (some b) hs, hst', Lock.sendCand, ih]
      | none =>
        rw [hs] at ih
        cases hg : (s.fastSend n).1.fast.grp.state with
        | none =>
          rw [(Node.fastSend_lock n s).1, (Lock.send_fields _ _ _).2.2.1]
          cases hst' : (s.fastSend n).1.fast.grp.stateSent <;>
            simp [Node.candInput, hg, hst', Lock.sendCand, ih]
        | some o =>
          cases o with
          | none => simp
          | some b =>
            rw [(Node.fastSend_lock n s).1, (Lock.send_fields _ _ _).2.2.1]
            cases hst' : (s.fastSend n).1.fast.grp.stateSent <;>
              simp [Node.candInput, hg, hst', Lock.sendCand, ih]
    · rw [e]
      unfold Fast.CommitCandidate
      rw [(handleMsg_grp_own msg _).2.1, (handleMsg_grp_own msg _).2.2]
      rcases Node.handleMsg_lock msg ((impl f).node st n) with hl | hl
      · rwa [hl]
      · rw [hl, (Lock.recv_fields _ _ _ _).1]
        exact ih

/-- Invariants of the lock. Honest nodes send their candidate and their mark, and the recorded
candidates and marks of honest nodes are theirs. A marked value is the candidate of a quorum. A locked
value is marked by the node; or there is a quorum of marks against each other value, and it is the
candidate of the node or of a weak quorum. -/
structure LockInv (st : (impl f).State) : Prop where
  candSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ q, msg.2 = 253 :: 5 :: q →
    ∃ v, ((impl f).node st msg.1).fast.lock.cand = some v ∧ q = ConsensusValSerial.encode v
  candRecv : ∀ n, ∀ e ∈ ((impl f).node st n).fast.lock.candMsgs, nodeIsByz e.1 = false →
    ((impl f).node st e.1).fast.lock.cand = some e.2
  blankSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → msg.2 = [253, 6] →
    ((impl f).node st msg.1).fast.lock.mark = some none
  markSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ q, msg.2 = 253 :: 7 :: q →
    ∃ v, ((impl f).node st msg.1).fast.lock.mark = some (some v) ∧ q = ConsensusValSerial.encode v
  markRecv : ∀ n, ∀ e ∈ ((impl f).node st n).fast.lock.markMsgs, nodeIsByz e.1 = false →
    ((impl f).node st e.1).fast.lock.mark = some e.2
  cand : ∀ n v, ((impl f).node st n).fast.lock.cand = some v →
    n ∈ participants ∧ ((impl f).node st n).CandFrom v
  mark : ∀ n v, ((impl f).node st n).fast.lock.mark = some (some v) →
    IsQuorum (((impl f).node st n).fast.lock.For v)
  value : ∀ n u, ((impl f).node st n).fast.lock.value = some u →
    ((impl f).node st n).fast.lock.mark = some (some u) ∨
      ((((impl f).node st n).fast.lock.cand = some u ∨
        IsWeakQuorum (((impl f).node st n).fast.lock.For u)) ∧
      ∀ w, w ≠ u → IsQuorum (((impl f).node st n).fast.lock.Against w))

omit [ConsensusAssump] in
theorem das_lockInv {st : (impl f).State} (hval : (impl f).sem.ValidState st) : LockInv st := by
  induction hval with
  | init =>
    refine ⟨fun msg hm => ?_, fun n e h => ?_, fun msg hm => ?_, fun msg hm => ?_, fun n e h => ?_,
      fun n v h => ?_, fun n v h => ?_, fun n v h => ?_⟩
    all_goals first
      | simp [MvaImplWithRbcTro.sem, MvaImplWithRbcTro.init, MvaImplWithRBC.init,
          MvaImpl.init] at hm
      | simp [node_init, Node.init] at h
  | @step st st' hv0 hstep ih =>
    have M := step_lock_mono hstep
    refine ⟨fun msg hm hh q hq => ?_, fun n e h hh => ?_, fun msg hm hh hq => ?_,
      fun msg hm hh q hq => ?_, fun n e h hh => ?_, fun n v h => ?_, fun n v h => ?_,
      fun n v h => ?_⟩
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, hv, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ |
          ⟨S, v, L, -, -, -, he⟩ | ⟨o, -, -, he⟩ | ⟨b, -, he⟩ |
          ⟨S'', late, -, -, hvH, he⟩ | ⟨pre, fresh, -, he⟩ | ⟨vK, kK, hvK, hkK, heK⟩ | hpn
      rotate_right
      · exact absurd hq (hpn.ne_253 (by decide))
      rotate_right
      · rw [hq] at heK; exact absurd heK.symm (encodeHintVote_ne_253 (by decide))
      · obtain ⟨v, h1, h2⟩ := ih.candSent msg hm hh q hq
        exact ⟨v, (M _).1 _ h1, h2⟩
      · rw [hh] at hb; cases hb
      · rw [hq] at he; simp [encodeActivated] at he
      · rw [hq] at he; exact absurd he.symm (encodeInput_ne_253_ne (by decide))
      · rw [hq] at he; simp [encodePing] at he
      · rw [hq] at he; exact absurd he.symm (encodeVote_ne_253 (by decide) (by decide))
      · rw [hq] at he; exact absurd he.symm encodeVoteOwnFor_ne_253
      · rw [hq] at he
        simp only [encodeCand, List.cons.injEq, true_and] at he
        exact ⟨v, hv, he⟩
      · rw [hq] at he; cases o <;> simp [encodeMark] at he
      · rw [hq] at he; exact absurd he.symm (encodeRow_ne_253 (by decide) (by decide) (by decide) (by decide) (by decide))
      · rw [hq] at he; exact absurd he.symm (encodeCastOwn_ne_253 (by decide) (by decide) (by decide))
      · rw [hq] at he
        cases o with
        | none => simp [encodeState] at he
        | some b => exact absurd he.symm (encodeBallot_ne_253 (by decide) (by decide))
      · rcases he with he | ⟨-, he⟩
        · rw [hq] at he; exact absurd he.symm (encodeAck_ne_253 (by decide) (by decide))
        · rw [hq] at he; exact absurd he.symm encodeRowAckFor_ne_253
      · rw [hq] at he; exact absurd he.symm (encodeHintRow_ne_253 (by decide))
      · rw [hq] at he; rcases pre with ⟨isF, preL⟩; cases isF <;> simp [encodeHint] at he
    · have hold : e ∈ ((impl f).node st n).fast.lock.candMsgs →
          ((impl f).node st' e.1).fast.lock.cand = some e.2 := fun h =>
        (M _).1 _ (ih.candRecv n e h hh)
      rcases step_lock hstep n with e1 | ⟨-, ⟨-, e1⟩ | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · rw [e1, (Lock.send_fields _ _ _).1] at h; exact hold h
      · rw [e1] at h
        rcases Lock.recv_candMsgs h with h | ⟨q, h1, h2, hd⟩ | ⟨b, h1, hd, hb⟩
        · exact hold h
        · obtain ⟨v, h3, rfl⟩ := ih.candSent msg hm (h1 ▸ hh) q h2
          rw [ConsensusValSerial.decode_encode] at hd
          rw [← hd, ← h1]
          exact (M _).1 _ h3
        · have G := das_groupInv hv0
          obtain ⟨c, hc, hcs, hmsg⟩ := G.stateSent msg hm (h1 ▸ hh) b hd
          rw [hmsg, decodeBallot_encodeBallot (G.commit _ _ hc).2.1] at hd
          cases hd
          have hCand := commitCandidate_of_valid hv0 msg.1
          unfold Fast.CommitCandidate at hCand
          rw [hc, hcs] at hCand
          rw [← h1, ← hb]
          exact (M _).1 _ hCand
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, ho, he⟩ | ⟨b, -, -, he⟩ |
          ⟨S, v, L, -, -, -, he⟩ | ⟨o, -, -, he⟩ | ⟨b, -, he⟩ |
          ⟨S'', late, -, -, hvH, he⟩ | ⟨pre, fresh, -, he⟩ | ⟨vK, kK, hvK, hkK, heK⟩ | hpn
      rotate_right
      · exact absurd hq (hpn.ne_253 (by decide))
      rotate_right
      · rw [hq] at heK; exact absurd heK.symm (encodeHintVote_ne_253 (by decide))
      · exact (M _).2.1 _ (ih.blankSent msg hm hh hq)
      · rw [hh] at hb; cases hb
      · rw [hq] at he; simp [encodeActivated] at he
      · rw [hq] at he; exact absurd he.symm (encodeInput_ne_253_ne (by decide))
      · rw [hq] at he; simp [encodePing] at he
      · rw [hq] at he; exact absurd he.symm (encodeVote_ne_253 (by decide) (by decide))
      · rw [hq] at he; exact absurd he.symm encodeVoteOwnFor_ne_253
      · rw [hq] at he; simp [encodeCand] at he
      · rw [hq] at he
        cases o with
        | none => exact ho
        | some v => simp [encodeMark] at he
      · rw [hq] at he; exact absurd he.symm (encodeRow_ne_253 (by decide) (by decide) (by decide) (by decide) (by decide))
      · rw [hq] at he; exact absurd he.symm (encodeCastOwn_ne_253 (by decide) (by decide) (by decide))
      · rw [hq] at he
        cases o with
        | none => simp [encodeState] at he
        | some b => exact absurd he.symm (encodeBallot_ne_253 (by decide) (by decide))
      · rcases he with he | ⟨-, he⟩
        · rw [hq] at he; exact absurd he.symm (encodeAck_ne_253 (by decide) (by decide))
        · rw [hq] at he; exact absurd he.symm encodeRowAckFor_ne_253
      · rw [hq] at he; exact absurd he.symm (encodeHintRow_ne_253 (by decide))
      · rw [hq] at he; rcases pre with ⟨isF, preL⟩; cases isF <;> simp [encodeHint] at he
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, ho, he⟩ | ⟨b, -, -, he⟩ |
          ⟨S, v, L, -, -, -, he⟩ | ⟨o, -, -, he⟩ | ⟨b, -, he⟩ |
          ⟨S'', late, -, -, hvH, he⟩ | ⟨pre, fresh, -, he⟩ | ⟨vK, kK, hvK, hkK, heK⟩ | hpn
      rotate_right
      · exact absurd hq (hpn.ne_253 (by decide))
      rotate_right
      · rw [hq] at heK; exact absurd heK.symm (encodeHintVote_ne_253 (by decide))
      · obtain ⟨v, h1, h2⟩ := ih.markSent msg hm hh q hq
        exact ⟨v, (M _).2.1 _ h1, h2⟩
      · rw [hh] at hb; cases hb
      · rw [hq] at he; simp [encodeActivated] at he
      · rw [hq] at he; exact absurd he.symm (encodeInput_ne_253_ne (by decide))
      · rw [hq] at he; simp [encodePing] at he
      · rw [hq] at he; exact absurd he.symm (encodeVote_ne_253 (by decide) (by decide))
      · rw [hq] at he; exact absurd he.symm encodeVoteOwnFor_ne_253
      · rw [hq] at he; simp [encodeCand] at he
      · rw [hq] at he
        cases o with
        | none => simp [encodeMark] at he
        | some v =>
          simp only [encodeMark, List.cons.injEq, true_and] at he
          exact ⟨v, ho, he⟩
      · rw [hq] at he; exact absurd he.symm (encodeRow_ne_253 (by decide) (by decide) (by decide) (by decide) (by decide))
      · rw [hq] at he; exact absurd he.symm (encodeCastOwn_ne_253 (by decide) (by decide) (by decide))
      · rw [hq] at he
        cases o with
        | none => simp [encodeState] at he
        | some b => exact absurd he.symm (encodeBallot_ne_253 (by decide) (by decide))
      · rcases he with he | ⟨-, he⟩
        · rw [hq] at he; exact absurd he.symm (encodeAck_ne_253 (by decide) (by decide))
        · rw [hq] at he; exact absurd he.symm encodeRowAckFor_ne_253
      · rw [hq] at he; exact absurd he.symm (encodeHintRow_ne_253 (by decide))
      · rw [hq] at he; rcases pre with ⟨isF, preL⟩; cases isF <;> simp [encodeHint] at he
    · have hold : e ∈ ((impl f).node st n).fast.lock.markMsgs →
          ((impl f).node st' e.1).fast.lock.mark = some e.2 := fun h =>
        (M _).2.1 _ (ih.markRecv n e h hh)
      rcases step_lock hstep n with e1 | ⟨-, ⟨-, e1⟩ | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h
        exact hold h
      · rw [e1, (Lock.send_fields _ _ _).2.1] at h
        exact hold h
      · rw [e1] at h
        rcases Lock.recv_markMsgs h with h | ⟨h1, h2, hd⟩ | ⟨q, v, h1, h2, hd, hv⟩
        · exact hold h
        · rw [hd, ← h1]
          exact (M _).2.1 _ (ih.blankSent msg hm (h1 ▸ hh) h2)
        · obtain ⟨w, h3, rfl⟩ := ih.markSent msg hm (h1 ▸ hh) q h2
          rw [ConsensusValSerial.decode_encode] at hd
          rw [hv, ← hd, ← h1]
          exact (M _).2.1 _ h3
    · have htro : ∀ {x}, ((impl f).node st n).troInput 0 = some x →
          ((impl f).node st' n).troInput 0 = some x := fun {x} hx => by
        unfold Node.troInput at hx ⊢
        obtain ⟨out, ho, hx⟩ := Option.bind_eq_some_iff.1 hx
        rw [step_troOutputs_mono hv0 hstep ho]
        exact hx
      have M' := step_grp_mono hstep n fun b hb => by
        rw [((das_groupInv hv0).row n b hb).1]
        simp
      have hold : ((impl f).node st n).fast.lock.cand = some v →
          n ∈ participants ∧ ((impl f).node st' n).CandFrom v := fun h => by
        refine ⟨(ih.cand n v h).1, ?_⟩
        rcases (ih.cand n v h).2 with ⟨b, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h1, h2⟩
        · exact .inl ⟨b, M'.2.1 _ h1, h2⟩
        · exact .inr (.inl ⟨das_valid_vote_mono (.single hstep) n h0, is_weak_quorum_superset h1
            (Fast.backers_mono (step_voteMsgs_mono hstep n) M'.2.2.1 v),
            fun c hc hne => (h2 c hc hne).mono M'.2.2.2.1⟩)
        · exact .inr (.inr ⟨fun c hc => (h1 c hc).mono M'.2.2.2.1,
            h2.imp (step_vote_mono hstep) fun ht => ⟨step_vote_mono hstep ht.1, htro ht.2⟩⟩)
      rcases step_lock hstep n with e1 | ⟨hn, ⟨e0, e1⟩ | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h
        exact hold h
      · rw [e1] at h
        rcases Lock.send_cand h with h | ⟨-, h⟩
        · exact hold h
        · refine ⟨hn, ?_⟩
          unfold Node.CandFrom
          rw [e0]
          rcases Node.candInput_spec h with h | h | ⟨h0, h | ⟨h1, h2⟩⟩
          · exact .inl h
          · exact .inr (.inl ⟨das_valid_vote_mono (.single hstep) n h.1, h.2⟩)
          · exact .inr (.inr ⟨h0, .inl h⟩)
          · have h3 : ((impl f).node st n).troInput 0 = some v := h2
            refine .inr (.inr ⟨h0, .inr ⟨?_, htro h3⟩⟩)
            have h4 : (((impl f).node st n).troOutputs.lookup 0).isSome = true := by
              unfold Node.troInput at h3
              obtain ⟨out, ho, -⟩ := Option.bind_eq_some_iff.1 h3
              rw [ho]
              rfl
            obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 (Node.fastSend_vote_tro (nid := n) h4).1
            cases o with
            | none => exact ho
            | some w => exact absurd ho (h1 w)
      · rw [e1, (Lock.recv_fields _ _ _ _).1] at h
        exact hold h
    · have hold : IsQuorum (((impl f).node st n).fast.lock.For v) →
          IsQuorum (((impl f).node st' n).fast.lock.For v) := fun h =>
        is_quorum_superset h (Lock.cands_mono (M n).2.2.2.1 _)
      rcases step_lock hstep n with e1 | ⟨hn, ⟨-, e1⟩ | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h
        exact hold (ih.mark n v h)
      · rw [e1] at h
        rcases Lock.send_mark h with h | h
        · exact hold (ih.mark n v h)
        · exact hold h
      · rw [e1, (Lock.recv_fields _ _ _ _).2.1] at h
        exact hold (ih.mark n v h)
    · have hold : ((impl f).node st n).fast.lock.value = some v →
          ((impl f).node st' n).fast.lock.mark = some (some v) ∨
            ((((impl f).node st' n).fast.lock.cand = some v ∨
              IsWeakQuorum (((impl f).node st' n).fast.lock.For v)) ∧
            ∀ w, w ≠ v → IsQuorum (((impl f).node st' n).fast.lock.Against w)) := fun h =>
        (ih.value n v h).imp ((M n).2.1 _) fun h =>
          ⟨h.1.imp ((M n).1 _) fun h => is_weak_quorum_superset h (Lock.cands_mono (M n).2.2.2.1 _),
            fun w hw => is_quorum_superset (h.2 w hw) (Lock.marks_mono (M n).2.2.2.2 _)⟩
      rcases step_lock hstep n with e1 | ⟨hn, ⟨-, e1⟩ | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h
        exact hold h
      · rw [e1] at h
        rcases Lock.send_value h with h | h
        · exact hold h
        · rw [e1]
          exact Lock.choice_spec h
      · rw [e1, (Lock.recv_fields _ _ _ _).2.2.1] at h
        exact hold h

/-- The honest nodes that have marked a value have marked the same one. -/
theorem das_mark_uniq {st : (impl f).State} (hval : (impl f).sem.ValidState st) {n n' : ℕ}
    {v v' : ConsensusVal} (h : ((impl f).node st n).fast.lock.mark = some (some v))
    (h' : ((impl f).node st n').fast.lock.mark = some (some v')) : v = v' := by
  have L := das_lockInv hval
  obtain ⟨k, h1, h2, hk⟩ := quorum_overlap_exists_honest (L.mark n v h) (L.mark n' v' h')
  obtain ⟨-, w, h3, h4⟩ := Lock.mem_cands.1 h1
  obtain ⟨-, w', h5, h6⟩ := Lock.mem_cands.1 h2
  have hb := (node_is_byz_false k).2 hk
  have e1 := L.candRecv n _ h3 hb
  have e2 := L.candRecv n' _ h5 hb
  have e3 := Option.some.inj (e1.symm.trans e2)
  have e4 := Option.some.inj (isVoteFor_iff.1 h4)
  have e5 := Option.some.inj (isVoteFor_iff.1 h6)
  dsimp only at e3
  rw [← e4, ← e5, e3]

/-- A value that is the candidate of a weak quorum, as far as a node knows, is the candidate of an
honest node. -/
theorem das_cand_honest {st : (impl f).State} (hval : (impl f).sem.ValidState st) {n : ℕ}
    {v : ConsensusVal} (h : IsWeakQuorum (((impl f).node st n).fast.lock.For v)) :
    ∃ k, nodeAssump k = .honest ∧ ((impl f).node st k).fast.lock.cand = some v := by
  obtain ⟨k, h1, hk⟩ := weak_quorum_exists_honest h
  obtain ⟨-, w, h2, h3⟩ := Lock.mem_cands.1 h1
  have e := (das_lockInv hval).candRecv n _ h2 ((node_is_byz_false k).2 hk)
  rw [isVoteFor_iff.1 h3] at e
  exact ⟨k, hk, e⟩

/-- A locked value is the candidate of an honest node. -/
theorem das_value_cand {st : (impl f).State} (hval : (impl f).sem.ValidState st) {n : ℕ}
    {u : ConsensusVal} (hh : nodeAssump n = .honest)
    (h : ((impl f).node st n).fast.lock.value = some u) :
    ∃ k, nodeAssump k = .honest ∧ ((impl f).node st k).fast.lock.cand = some u := by
  rcases (das_lockInv hval).value n u h with h | ⟨h | h, -⟩
  · exact das_cand_honest hval (quorum_is_weak_quorum ((das_lockInv hval).mark n u h))
  · exact ⟨n, hh, h⟩
  · exact das_cand_honest hval h

/-- The node knows from the lock that `v` is decided: it knows that `v` is the candidate of all
participants, or it knows marks of `v` from a quorum. -/
def _root_.Das.Lock.Sure (v : ConsensusVal) (L : Lock) : Prop :=
  (∀ n ∈ participants, (n, v) ∈ L.candMsgs) ∨ IsQuorum (L.Marked v)

/-- The node knows that `v` is decided: it knows votes for `v` from all participants, a commit to `v` made by
all members of its group, or it knows it from the lock. -/
def Node.Sure (v : ConsensusVal) (s : Node) : Prop :=
  (∀ n ∈ participants, (n, some v) ∈ s.fast.voteMsgs) ∨
    (∃ b, b.2 = v ∧ s.fast.GrpDecided b) ∨ s.fast.lock.Sure v

omit [ConsensusNodeAssump] [AsksConfig] [TroConfig] [ConsensusAssump] in
theorem Node.sure_of_decided {s : Node} {v : ConsensusVal} (h : s.fast.decided = some v) :
    s.Sure v := by
  unfold Fast.decided at h
  rcases hu : s.fast.unanimous with _ | w
  · rw [hu] at h
    change (s.fast.grpDecided.map Prod.snd <|>
      (s.fast.lock.unanimous <|> s.fast.lock.decided)) = some v at h
    rcases hg : s.fast.grpDecided with _ | b
    · rw [hg] at h
      change (s.fast.lock.unanimous <|> s.fast.lock.decided) = some v at h
      rcases hl : s.fast.lock.unanimous with _ | w
      · rw [hl] at h
        exact .inr (.inr (.inr (Lock.decided_spec h)))
      · rw [hl] at h
        cases h
        exact .inr (.inr (.inl (Lock.unanimous_spec hl)))
    · rw [hg] at h
      cases h
      exact .inr (.inl ⟨b, rfl, Fast.grpDecided_spec hg⟩)
  · rw [hu] at h
    cases h
    exact .inl (Fast.unanimous_spec hu)

/-- In a standard configuration, `fullRowSize = f + 2`. -/
theorem das_fullRowSize_eq (f : ℕ) [StandardConfig f] : fullRowSize = f + 2 := by
  unfold fullRowSize
  have hne : weakQuorums ≠ [] := by
    obtain ⟨wq, ⟨w, hw, _⟩, _, _⟩ := quorum_exists_honest_weak_quorum honest_set_quorum
    intro he
    rw [he] at hw
    cases hw
  cases hw : weakQuorums with
  | nil => exact absurd hw hne
  | cons q qs =>
    have hq : q ∈ weakQuorums := by rw [hw]; exact List.mem_cons_self
    simp [weak_quorum_len f hq]

/-- In a standard configuration, `rowKeep S` is a nodup sublist of `List.range (3 * f + 1)` containing
a weak quorum whenever `S` is a quorum. -/
theorem das_rowKeep_props (f : ℕ) [StandardConfig f] {S : List ℕ} (hq : IsQuorum S) :
    (rowKeep S).Sublist (List.range (3 * f + 1)) ∧ (rowKeep S).Nodup ∧
      2 * f + 1 ≤ (canonNodes S).length ∧
      (rowKeep S).length = min (canonNodes S).length (f + 2) := by
  obtain ⟨q, hq1, hq2⟩ := hq
  have hsubC : (canonNodes S).Sublist (List.range (3 * f + 1)) := by
    rw [← StandardConfig.participants_eq (f := f)]
    exact List.filter_sublist
  have hsubR : (rowKeep S).Sublist (List.range (3 * f + 1)) :=
    (rowKeep_sublist_canonNodes S).trans hsubC
  have hnodupR : (rowKeep S).Nodup := List.nodup_range.sublist hsubR
  have hqsub : q ⊆ canonNodes S := fun j hj => by
    refine List.mem_filter.2 ⟨?_, (inNats_iff _ _).2 (hq2 hj)⟩
    exact ConsensusAssump.committee_valid q hq1 j hj
  have hclen : 2 * f + 1 ≤ (canonNodes S).length := by
    have := (quorum_nodup f hq1).length_le_of_subset hqsub
    rw [quorum_len f hq1] at this
    exact this
  have hrlen : (rowKeep S).length = min (canonNodes S).length (f + 2) := by
    unfold rowKeep
    dsimp only
    rw [das_fullRowSize_eq f]
    split_ifs with hc hf5
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, inNats_iff] at hc hf5
      have h5in : 5 ∈ canonNodes S := hf5.1.2
      have hnodupC : (canonNodes S).Nodup := List.nodup_range.sublist hsubC
      have hlen_ne : ∀ (l : List ℕ), l.Nodup → 5 ∈ l →
          (l.filter fun j => decide (j ≠ 5)).length + 1 = l.length := by
        intro l; induction l with
        | nil => intro _ hm; cases hm
        | cons a t ih =>
          intro hnd hm
          obtain ⟨ha, hndt⟩ := List.nodup_cons.1 hnd
          by_cases h5 : a = 5
          · subst h5
            simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
              ↓reduceIte, List.length_cons, Nat.add_right_cancel_iff]
            exact congrArg List.length (List.filter_eq_self.2 fun x hx => decide_eq_true (fun h => ha (h ▸ hx)))
          · have hmt : 5 ∈ t := (List.mem_cons.1 hm).resolve_left (Ne.symm h5)
            have := ih hndt hmt
            simp [h5]
            omega
      have := hlen_ne (canonNodes S) hnodupC h5in
      omega
    · rw [List.length_dropLast]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      omega
    · rw [List.length_drop]
      omega
  exact ⟨hsubR, hnodupR, hclen, hrlen⟩

/-- In a standard configuration, `fullStateSize = f + 1`. -/
theorem das_fullStateSize_eq (f : ℕ) [StandardConfig f] : fullStateSize = f + 1 := by
  unfold fullStateSize
  have hne : weakQuorums ≠ [] := by
    obtain ⟨wq, ⟨w, hw, _⟩, _, _⟩ := quorum_exists_honest_weak_quorum honest_set_quorum
    intro he
    rw [he] at hw
    cases hw
  cases hw : weakQuorums with
  | nil => exact absurd hw hne
  | cons q qs =>
    have hq : q ∈ weakQuorums := by rw [hw]; exact List.mem_cons_self
    simp [weak_quorum_len f hq]

/-- In a standard configuration, `rowFull S` is always a weak quorum when `S` is a quorum. -/
theorem das_rowFull_weak_quorum (f : ℕ) [StandardConfig f] {S : List ℕ} (hq : IsQuorum S) :
    IsWeakQuorum (rowFull S) := by
  obtain ⟨hsubR, -, hclen, hrlen⟩ := das_rowKeep_props f hq
  have hsubF : (rowFull S).Sublist (List.range (3 * f + 1)) :=
    (rowFull_sublist_rowKeep S).trans hsubR
  have hle : f + 1 ≤ (rowFull S).length := by
    unfold rowFull
    dsimp only
    rw [das_fullStateSize_eq f]
    split_ifs with hc _
    · rw [List.length_append, List.length_take, List.length_drop]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      omega
    · rw [List.length_dropLast]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      omega
    · rw [List.length_drop]
      omega
  refine ⟨(rowFull S).take (f + 1), ?_, List.take_subset _ _⟩
  rw [StandardConfig.weak_quorums_eq (f := f), List.mem_sublistsLen]
  exact ⟨(List.take_sublist _ _).trans hsubF, by rw [List.length_take]; omega⟩

/-- In a standard configuration with `1 ≤ f`, `rowKeep S` has an honest member in `rowFull S` and a
distinct honest member in `rowKeep S` whenever `S` is a quorum. -/
theorem das_rowKeep_full_and_other_honest (f : ℕ) [StandardConfig f] (hf : 1 ≤ f) {S : List ℕ}
    (hq : IsQuorum S) :
    ∃ a ∈ rowFull S, ∃ b ∈ rowKeep S, a ≠ b ∧ nodeAssump a = .honest ∧ nodeAssump b = .honest := by
  obtain ⟨hsubR, hnodupR, hclen, hrlen⟩ := das_rowKeep_props f hq
  have hlen : (rowKeep S).length = f + 2 := by omega
  obtain ⟨a, ha, hah⟩ := weak_quorum_exists_honest (das_rowFull_weak_quorum f hq)
  have haK : a ∈ rowKeep S := (rowFull_sublist_rowKeep S).subset ha
  let R' := (rowKeep S).erase a
  have hsub' : R'.Sublist (List.range (3 * f + 1)) := (List.erase_sublist).trans hsubR
  have hlen' : R'.length = f + 1 := by
    rw [List.length_erase_of_mem haK, hlen]
    omega
  have hwq' : IsWeakQuorum R' := by
    refine ⟨R', ?_, List.Subset.refl _⟩
    rw [StandardConfig.weak_quorums_eq (f := f), List.mem_sublistsLen]
    exact ⟨hsub', hlen'⟩
  obtain ⟨b, hb, hbh⟩ := weak_quorum_exists_honest hwq'
  have hne : a ≠ b := fun he => by
    subst he
    exact (List.Nodup.not_mem_erase hnodupR) hb
  exact ⟨a, ha, b, List.mem_of_mem_erase hb, hne, hah, hbh⟩

private theorem das_filter_split (p : ℕ → Bool) (l : List ℕ) :
    (l.filter p).length + (l.filter fun x => !p x).length = l.length := by
  induction l with
  | nil => simp
  | cons a t ih => cases hp : p a <;> simp [hp] <;> omega

private theorem das_byz_count_le (f : ℕ) [StandardConfig f] :
    (participants.filter fun j => nodeIsByz j).length ≤ f := by
  by_contra h
  have hlen : f + 1 ≤ (participants.filter fun j => nodeIsByz j).length := by omega
  have hwq : IsWeakQuorum (participants.filter fun j => nodeIsByz j) :=
    (byzantine_weak_quorum_iff f _ List.filter_sublist.subset
      ((byzantine_participant_nodup f).filter _)).2 hlen
  obtain ⟨j, hj, hjh⟩ := weak_quorum_exists_honest hwq
  have hjb := (List.mem_filter.1 hj).2
  rw [(node_is_byz_false j).2 hjh] at hjb
  cases hjb

private theorem das_honest_filter_ge (f : ℕ) [StandardConfig f] {l : List ℕ}
    (hsub : l.Sublist participants) :
    l.length - f ≤ (l.filter fun j => !nodeIsByz j).length := by
  have hnd : l.Nodup := (byzantine_participant_nodup f).sublist hsub
  have hbyz : (l.filter fun j => nodeIsByz j).length ≤ f := by
    refine Nat.le_trans ((hnd.filter _).length_le_of_subset ?_) (das_byz_count_le f)
    intro x hx
    obtain ⟨hx1, hx2⟩ := List.mem_filter.1 hx
    exact List.mem_filter.2 ⟨hsub.subset hx1, hx2⟩
  have hsp := das_filter_split (fun j => nodeIsByz j) l
  omega

private theorem das_two_distinct_of_len_ge {l : List ℕ} (hnd : l.Nodup) (h : 2 ≤ l.length) :
    ∃ a ∈ l, ∃ b ∈ l, a ≠ b := by
  cases l with
  | nil => simp at h
  | cons a t =>
    cases t with
    | nil => simp at h
    | cons b r =>
      obtain ⟨ha, -⟩ := List.nodup_cons.1 hnd
      exact ⟨a, List.mem_cons_self, b, List.mem_cons_of_mem _ List.mem_cons_self,
        fun he => ha (he ▸ List.mem_cons_self)⟩

private theorem das_rowFull_len_ge (f : ℕ) [StandardConfig f] {S : List ℕ} (hq : IsQuorum S) :
    f + 1 ≤ (rowFull S).length := by
  obtain ⟨-, -, hclen, hrlen⟩ := das_rowKeep_props f hq
  unfold rowFull
  dsimp only
  rw [das_fullStateSize_eq f]
  split_ifs with hc _
  · rw [List.length_append, List.length_take, List.length_drop]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    omega
  · rw [List.length_dropLast]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    omega
  · rw [List.length_drop]
    omega

private theorem das_pair_from_rowKeep (f : ℕ) [StandardConfig f] (hn7 : participants.length = 7)
    {S : List ℕ} (hq : IsQuorum S) (hc5 : (canonNodes S).length = 5)
    {l : List ℕ} (hnd : l.Nodup) (hsub : l ⊆ rowKeep S) (hlen : 2 ≤ l.length) :
    ∃ a ∈ l, ∃ b ∈ l, a ≠ b ∧ a ∈ rowFull S ∧ b ∈ rowKeep S := by
  have hf2 : f = 2 := by have := byzantine_participant_len f; omega
  obtain ⟨-, -, -, hrlen⟩ := das_rowKeep_props f hq
  have hrfge := das_rowFull_len_ge f hq
  have hrfnd : (rowFull S).Nodup :=
    (List.nodup_range.sublist ((rowFull_sublist_rowKeep S).trans (das_rowKeep_props f hq).1))
  obtain ⟨a, ha, b, hb, hne⟩ := das_two_distinct_of_len_ge hnd hlen
  by_cases haf : a ∈ rowFull S
  · exact ⟨a, ha, b, hb, hne, haf, hsub hb⟩
  · by_cases hbf : b ∈ rowFull S
    · exact ⟨b, hb, a, ha, Ne.symm hne, hbf, hsub ha⟩
    · have hnd2 : (a :: b :: rowFull S).Nodup := by
        rw [List.nodup_cons, List.nodup_cons]
        exact ⟨fun h => by rcases List.mem_cons.1 h with rfl | h; exact hne rfl; exact haf h, hbf, hrfnd⟩
      have hsub2 : a :: b :: rowFull S ⊆ rowKeep S := fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hsub ha
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact hsub hb
          · exact (rowFull_sublist_rowKeep S).subset hx
      have hle := hnd2.length_le_of_subset hsub2
      simp only [List.length_cons] at hle
      omega

private theorem das_two_in_rowKeep_of_three (f : ℕ) [StandardConfig f] (hn7 : participants.length = 7)
    {S : List ℕ} (hq : IsQuorum S) (hc5 : (canonNodes S).length = 5)
    {l : List ℕ} (hnd : l.Nodup) (hsub : l ⊆ canonNodes S) (hlen : 3 ≤ l.length) :
    ∃ a ∈ l, ∃ b ∈ l, a ≠ b ∧ a ∈ rowFull S ∧ b ∈ rowKeep S := by
  have hf2 : f = 2 := by have := byzantine_participant_len f; omega
  obtain ⟨hsubR, hndR, -, hrlen⟩ := das_rowKeep_props f hq
  let lIn := l.filter fun j => inNats j (rowKeep S)
  let lOut := l.filter fun j => !inNats j (rowKeep S)
  have hsp : lIn.length + lOut.length = l.length := das_filter_split _ l
  have hndOut : (lOut ++ rowKeep S).Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd.filter _, hndR, fun x hx y hy hxy => ?_⟩
    subst hxy
    have hx2 := (List.mem_filter.1 hx).2
    rw [Bool.not_eq_true', Bool.eq_false_iff] at hx2
    exact hx2 ((inNats_iff _ _).2 hy)
  have hsubOut : lOut ++ rowKeep S ⊆ canonNodes S := fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact hsub (List.mem_filter.1 hx).1
    · exact (rowKeep_sublist_canonNodes S).subset hx
  have hleOut := hndOut.length_le_of_subset hsubOut
  rw [List.length_append] at hleOut
  have hInGe : 2 ≤ lIn.length := by omega
  obtain ⟨a, ha, b, hb, hne, haf, hbk⟩ :=
    das_pair_from_rowKeep f hn7 hq hc5 (hnd.filter _)
      (fun x hx => (inNats_iff _ _).1 (List.mem_filter.1 hx).2) hInGe
  exact ⟨a, (List.mem_filter.1 ha).1, b, (List.mem_filter.1 hb).1, hne, haf, hbk⟩

/-- A commit of an honest node is to the vote of an honest participant, or to a value of its full row. -/
theorem das_commit_report {st : (impl f).State} (hval : (impl f).sem.ValidState st) {n : ℕ}
    {b : Ballot} (h : ((impl f).node st n).fast.grp.state = some (some b)) :
    ∃ j ∈ participants, nodeAssump j = .honest ∧
      (((impl f).node st j).fast.vote = some (some b.2) ∨
        ∃ c, ((impl f).node st j).fast.grp.row = some c ∧ ∃ L, c.2 = .full L ∧ b.2 ∈ L) := by
  obtain ⟨-, -, hq, -, hC⟩ := (das_groupInv hval).commit n b h
  rcases hC with hC | hC6 | hC5
  · obtain ⟨j, hj, hjh⟩ := weak_quorum_exists_honest (das_rowFull_weak_quorum f hq)
    exact ⟨j, (mem_rowFull_mem hj).1, hjh, (hC.keep j hj ((node_is_byz_false j).2 hjh)).imp id
      fun ⟨L, h1, h2⟩ => ⟨_, h1, L, rfl, h2⟩⟩
  · obtain ⟨hn7, hc5, Q, hQsub, hQlen, hQrep, -, hQkeep, -, -⟩ := hC6
    have hf2 : f = 2 := by have := byzantine_participant_len f; omega
    let QHon := Q.filter fun j => !nodeIsByz j
    have hQHge : 4 ≤ QHon.length := by
      have := das_honest_filter_ge f hQsub
      dsimp only [QHon]
      omega
    have hQHnd : QHon.Nodup := ((byzantine_participant_nodup f).sublist hQsub).filter _
    by_cases hex : ∃ j ∈ QHon, ((impl f).node st j).fast.vote = some (some b.2) ∨ j ∈ rowFull b.1
    · obtain ⟨j, hj, hcase⟩ := hex
      obtain ⟨hjQ, hjB⟩ := List.mem_filter.1 hj
      have hjbf : nodeIsByz j = false := by cases hb : nodeIsByz j <;> simp [hb] at hjB ⊢
      have hjh : nodeAssump j = .honest := (node_is_byz_false j).1 hjbf
      refine ⟨j, hQsub.subset hjQ, hjh, ?_⟩
      rcases hcase with hv | hjF
      · exact .inl hv
      · exact (hQkeep j hjQ hjF hjbf).imp id fun ⟨L, h1, h2⟩ => ⟨_, h1, L, rfl, h2⟩
    · exfalso
      have hrfnd : (rowFull b.1).Nodup :=
        List.nodup_range.sublist ((rowFull_sublist_rowKeep b.1).trans (das_rowKeep_props f hq).1)
      have hrfge := das_rowFull_len_ge f hq
      have hndU : (QHon ++ rowFull b.1).Nodup := by
        rw [List.nodup_append]
        refine ⟨hQHnd, hrfnd, fun x hx y hy hxy => ?_⟩
        subst hxy
        exact hex ⟨x, hx, .inr hy⟩
      have hsubU : QHon ++ rowFull b.1 ⊆ canonNodes b.1 := fun x hx => by
        rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨hxQ, hxB⟩ := List.mem_filter.1 hx
          have hxbf : nodeIsByz x = false := by cases hb : nodeIsByz x <;> simp [hb] at hxB ⊢
          rcases hQrep x hxQ hxbf with hv | ⟨hxS, -⟩
          · exact absurd ⟨x, hx, .inl hv⟩ hex
          · exact List.mem_filter.2 ⟨hQsub.subset hxQ, (inNats_iff _ _).2 hxS⟩
        · exact (rowKeep_sublist_canonNodes b.1).subset ((rowFull_sublist_rowKeep b.1).subset hx)
      have hle := hndU.length_le_of_subset hsubU
      rw [List.length_append, hc5] at hle
      omega
  · obtain ⟨hn7, -, V, hVsub, hVlen, hVrep, -, -⟩ := hC5
    have hf2 : f = 2 := by have := byzantine_participant_len f; omega
    let VHon := V.filter fun j => !nodeIsByz j
    have hVHge : 2 ≤ VHon.length := by
      have := das_honest_filter_ge f hVsub
      dsimp only [VHon]
      omega
    cases hv : VHon with
    | nil => rw [hv] at hVHge; simp at hVHge
    | cons j rest =>
      have hj : j ∈ VHon := by rw [hv]; exact List.mem_cons_self
      obtain ⟨hjV, hjB⟩ := List.mem_filter.1 hj
      have hjbf : nodeIsByz j = false := by cases hb : nodeIsByz j <;> simp [hb] at hjB ⊢
      exact ⟨j, hVsub.subset hjV, (node_is_byz_false j).1 hjbf, .inl (hVrep j hjV hjbf)⟩

/-- A value backed by a weak quorum, as far as a node knows, is backed by an honest participant that
either voted for it or cast a row. -/
theorem das_backers_report {st : (impl f).State} (hval : (impl f).sem.ValidState st) {n : ℕ}
    {v : ConsensusVal} (h : IsWeakQuorum (((impl f).node st n).fast.backers v)) :
    ∃ j ∈ participants, nodeAssump j = .honest ∧
      (((impl f).node st j).fast.vote = some (some v) ∨
        ∃ c, ((impl f).node st j).fast.grp.row = some c) := by
  obtain ⟨j, hj, hjh⟩ := weak_quorum_exists_honest h
  have hjb := (node_is_byz_false j).2 hjh
  obtain ⟨h1, h2⟩ := Fast.mem_backers.1 hj
  exact ⟨j, h1, hjh, h2.imp (fun h => (das_fastInv hval).voteRecv n _ h hjb)
    fun ⟨b, h3⟩ => ⟨b, (das_groupInv hval).rowRecv n _ h3 hjb⟩⟩

/-- The value of a report of an honest participant is one of its valid votes and has been proposed. -/
theorem das_report_origin {st : (impl f).State} (hval : (impl f).sem.ValidState st) {j : ℕ}
    {v : ConsensusVal} (h : ((impl f).node st j).fast.vote = some (some v) ∨
      ∃ c, ((impl f).node st j).fast.grp.row = some c ∧ ∃ L, c.2 = .full L ∧ v ∈ L) :
    j ∈ participants ∧ v ∈ ((impl f).node st j).validVotes ∧ FastProposed f st v := by
  rcases h with h | ⟨c, h1, L, hL, h2⟩
  · exact (das_fastInv hval).vote j v h
  · obtain ⟨-, -, h3, -, h4, -, -, h5⟩ := (das_groupInv hval).row j c h1
    exact ⟨h3, h4 L hL h2, .inr (.inr h5)⟩

/-- If an honest node knows votes for `v` from all participants, then no honest node has another
candidate. -/
theorem das_cand_of_votes {st : (impl f).State} (hval : (impl f).sem.ValidState st) {m : ℕ}
    {v : ConsensusVal} (h : ∀ n ∈ participants, (n, some v) ∈ ((impl f).node st m).fast.voteMsgs)
    {n : ℕ} {w : ConsensusVal} (hh : nodeAssump n = .honest)
    (hc : ((impl f).node st n).fast.lock.cand = some w) : w = v := by
  have hvote : ∀ n ∈ participants, nodeAssump n = .honest →
      ((impl f).node st n).fast.vote = some (some v) := fun n hn hh =>
    (das_fastInv hval).voteRecv m _ (h n hn) ((node_is_byz_false n).2 hh)
  obtain ⟨hn, hc⟩ := (das_lockInv hval).cand n w hc
  -- a value reported by an honest participant is its vote, since no one has cast a row
  have key : ∀ u, (∃ j ∈ participants, nodeAssump j = .honest ∧
      (((impl f).node st j).fast.vote = some (some u) ∨
        ∃ c, ((impl f).node st j).fast.grp.row = some c)) → u = v := by
    rintro u ⟨j, hj, hjh, h1 | ⟨c, h1⟩⟩
    · rw [hvote j hj hjh] at h1
      exact (Option.some.inj (Option.some.inj h1)).symm
    · have h2 := ((das_groupInv hval).row j c h1).1
      rw [hvote j hj hjh] at h2
      cases h2
  rcases hc with ⟨b, hb, rfl⟩ | ⟨-, hb, -⟩ | ⟨-, hc | ⟨hc, -⟩⟩
  · obtain ⟨j, hj, hjh, h1⟩ := das_commit_report hval hb
    exact key _ ⟨j, hj, hjh, h1.imp id fun ⟨c, hc, _⟩ => ⟨c, hc⟩⟩
  · exact key _ (das_backers_report hval hb)
  · exact key _ ⟨n, hn, hh, .inl hc⟩
  · rw [hvote n hn hh] at hc
    cases hc

/-- A quorum has two honest members if `1 ≤ f`. -/
theorem das_quorum_other_honest (f : ℕ) [StandardConfig f] (hf : 1 ≤ f) {q : List ℕ}
    (hq : IsQuorum q) (j : ℕ) : ∃ k ∈ q, k ≠ j ∧ nodeAssump k = .honest := by
  obtain ⟨wq, ⟨w, hw, hws⟩, hsub, hhon⟩ := quorum_exists_honest_weak_quorum hq
  by_contra hne
  have h1 : w ⊆ [j] := fun k hk => by
    by_contra hkj
    exact hne ⟨k, hsub (hws hk), by simpa using hkj, (hhon k (hws hk)).2⟩
  have h2 := (weak_quorum_nodup f hw).length_le_of_subset h1
  rw [weak_quorum_len f hw, List.length_singleton] at h2
  omega

/-- Two quorums covered by the same EKR 0-byte stub sender `j` omit a common pivot node in the
7-node committee (`5` for `j = 6`, `4` for `j = 5`), so their intersection outside `{j}` has size
at least `3 = f + 1` and forms a weak quorum. -/
theorem das_ekrStub_overlap (f : ℕ) [StandardConfig f] {j : ℕ} {S S' : List ℕ}
    (hS : isEkrStub j S = true) (hS' : isEkrStub j S' = true) :
    IsWeakQuorum (((canonNodes S).filter fun k => inNats k (canonNodes S')).erase j) := by
  have hpart : participants = List.range (3 * f + 1) := StandardConfig.participants_eq (f := f)
  have hsplit : ∀ (p : ℕ → Bool) (l : List ℕ),
      (l.filter p).length + (l.filter fun x => !p x).length = l.length := by
    intro p l; induction l with
    | nil => simp
    | cons a t ih => cases hp : p a <;> simp [hp] <;> omega
  have key : ∀ (piv : ℕ), piv < 7 → participants.length = 7 →
      (canonNodes S).length = 5 → (canonNodes S').length = 5 →
      piv ∉ canonNodes S → piv ∉ canonNodes S' →
      IsWeakQuorum (((canonNodes S).filter fun k => inNats k (canonNodes S')).erase j) := by
    intro piv hpiv hplen hc1 hc2 hnp1 hnp2
    have h7 : 3 * f + 1 = 7 := by rw [hpart, List.length_range] at hplen; exact hplen
    have hf2 : f = 2 := by omega
    have hsub1 : (canonNodes S).Sublist (List.range 7) := by
      rw [← h7, ← hpart]; exact List.filter_sublist
    have hsub2 : (canonNodes S').Sublist (List.range 7) := by
      rw [← h7, ← hpart]; exact List.filter_sublist
    have hnd1 : (canonNodes S).Nodup := List.nodup_range.sublist hsub1
    have hnd2 : (canonNodes S').Nodup := List.nodup_range.sublist hsub2
    let I := (canonNodes S).filter fun k => inNats k (canonNodes S')
    let D := (canonNodes S).filter fun k => !inNats k (canonNodes S')
    have hID : I.length + D.length = 5 := (hsplit _ _).trans hc1
    let U := (List.range 7).erase piv
    have hUlen : U.length = 6 := by
      rw [List.length_erase_of_mem (List.mem_range.2 hpiv), List.length_range]
    have hndDc : (D ++ canonNodes S').Nodup := by
      rw [List.nodup_append]
      refine ⟨hnd1.filter _, hnd2, fun a ha b hb hab => ?_⟩
      subst hab
      have hna := (List.mem_filter.1 ha).2
      rw [Bool.not_eq_true', Bool.eq_false_iff] at hna
      exact hna ((inNats_iff _ _).2 hb)
    have hDcSub : D ++ canonNodes S' ⊆ U := by
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · have hx1 := (List.mem_filter.1 hx).1
        have hne : x ≠ piv := fun h => hnp1 (h ▸ hx1)
        exact (List.mem_erase_of_ne hne).2 (hsub1.subset hx1)
      · have hne : x ≠ piv := fun h => hnp2 (h ▸ hx)
        exact (List.mem_erase_of_ne hne).2 (hsub2.subset hx)
    have hDle : (D ++ canonNodes S').length ≤ U.length := hndDc.length_le_of_subset hDcSub
    rw [List.length_append, hc2, hUlen] at hDle
    have hIge : 4 ≤ I.length := by omega
    have hEge : 3 ≤ (I.erase j).length := by
      by_cases hjI : j ∈ I
      · rw [List.length_erase_of_mem hjI]; omega
      · rw [List.erase_of_not_mem hjI]; omega
    refine ⟨(I.erase j).take (f + 1), ?_, List.take_subset _ _⟩
    rw [StandardConfig.weak_quorums_eq (f := f), List.mem_sublistsLen]
    refine ⟨(List.take_sublist _ _).trans ((List.erase_sublist.trans List.filter_sublist).trans ?_), ?_⟩
    · rw [h7]; exact hsub1
    · rw [List.length_take]; omega
  unfold isEkrStub at hS hS'
  dsimp only at hS hS'
  split_ifs at hS with h1 h5 h4
  · rw [decide_eq_true_eq] at hS; subst hS
    split_ifs at hS' with h1' h5' h4'
    simp only [Bool.and_eq_true, decide_eq_true_eq, inNats_iff] at h1 h1' h5 h5'
    have hnp1 : 5 ∉ canonNodes S := fun hm => by
      have := (inNats_iff 5 (canonNodes S)).2 hm; rw [this] at h5; cases h5.2
    have hnp2 : 5 ∉ canonNodes S' := fun hm => by
      have := (inNats_iff 5 (canonNodes S')).2 hm; rw [this] at h5'; cases h5'.2
    exact key 5 (by decide) h1.1.1 h1.2 h1'.2 hnp1 hnp2
  · rw [decide_eq_true_eq] at hS; subst hS
    split_ifs at hS' with h1' h5' h4'
    simp only [Bool.and_eq_true, decide_eq_true_eq, inNats_iff] at h1 h1' h4 h4'
    have hnp1 : 4 ∉ canonNodes S := fun hm => by
      have := (inNats_iff 4 (canonNodes S)).2 hm; rw [this] at h4; cases h4.2
    have hnp2 : 4 ∉ canonNodes S' := fun hm => by
      have := (inNats_iff 4 (canonNodes S')).2 hm; rw [this] at h4'; cases h4'.2
    exact key 4 (by decide) h1.1.1 h1.2 h1'.2 hnp1 hnp2

/-- If a snapshot `R ⊆ rowMsgs` and `E ⊆ ekrStubMsgs` together with `voteMsgs` at node `m`
certifies `b`, then `b` is certified in the global state. -/
theorem das_certified_of_snapshot {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {m : ℕ} {b : Ballot} {R : List (ℕ × Row)} (hR : R ⊆ ((impl f).node st m).fast.grp.rowMsgs)
    {E : List ℕ} (hE : E ⊆ ((impl f).node st m).fast.grp.ekrStubMsgs)
    (h5 : ∃ Q : List ℕ, IsQuorum Q ∧ rowKeep b.1 ⊆ Q ∧
      ∀ j ∈ Q, (j, some b.2) ∈ ((impl f).node st m).fast.voteMsgs ∨
        ((j ∈ rowKeep b.1 ∨ b.1 ⊆ Q) ∧
          ((∃ body, (j, (b.1, body)) ∈ R) ∨ (j ∈ E ∧ isEkrStub j b.1 = true))))
    (h6 : ∀ j ∈ rowFull b.1, ∀ L, (j, (b.1, .full L)) ∈ R → b.2 ∈ L ∧
      (∀ k ∈ rowFull b.1, j ≠ k → ∀ K, (k, (b.1, .full K)) ∈ R → minVal (common L K) = some b.2) ∧
      (∀ k ∈ rowKeep b.1, k ∉ rowFull b.1 → ∀ P, (k, (b.1, .pref P)) ∈ R →
        minVal (commonPref L P) = some b.2)) :
    Certified st b := by
  have F := das_fastInv hval
  have G := das_groupInv hval
  obtain ⟨Q, hQ, hRK, h5⟩ := h5
  have key : ∀ j ∈ rowKeep b.1, nodeIsByz j = false → ∀ body,
      ((impl f).node st j).fast.grp.row = some (b.1, body) →
      (j, (b.1, body)) ∈ R := fun j hj hh body hL => by
    rcases h5 j (hRK hj) with h7 | ⟨-, ⟨K, h7⟩ | ⟨-, hekr⟩⟩
    · have h8 := F.voteRecv m _ h7 hh
      rw [(G.row j _ hL).1] at h8
      cases h8
    · have h8 := G.rowRecv m _ (hR h7) hh
      rw [hL] at h8
      cases h8
      exact h7
    · exact absurd hj (not_mem_rowKeep_of_isEkrStub f hekr)
  refine .inl ⟨⟨Q, hQ, hRK, fun j hj hh => ?_⟩, fun j hj hh => ?_,
    fun j hj k hk hne hjh hkh L K hL hK => ?_,
    fun j hj k hk hnf hjh hkh L P hL hP => ?_⟩
  · rcases h5 j hj with h7 | ⟨hsub, ⟨body, h7⟩ | ⟨he, hekr⟩⟩
    · exact .inl (F.voteRecv m _ h7 hh)
    · exact .inr ⟨hsub, .inl ⟨body, G.rowRecv m _ (hR h7) hh⟩⟩
    · exact .inr ⟨hsub, .inr ⟨hekr, G.ekrStubRecv m _ (hE he) hh⟩⟩
  · have hjRK := (rowFull_sublist_rowKeep b.1).subset hj
    rcases h5 j (hRK hjRK) with h7 | ⟨-, ⟨body, h7⟩ | ⟨-, hekr⟩⟩
    · exact .inl (F.voteRecv m _ h7 hh)
    · have hr := G.rowRecv m _ (hR h7) hh
      obtain ⟨L, rfl⟩ := (G.row j _ hr).2.2.2.2.2.1 hj
      exact .inr ⟨L, hr, (h6 j hj L h7).1⟩
    · exact absurd hjRK (not_mem_rowKeep_of_isEkrStub f hekr)
  · exact (h6 j hj L (key j ((rowFull_sublist_rowKeep b.1).subset hj) hjh _ hL)).2.1 k hk hne K
      (key k ((rowFull_sublist_rowKeep b.1).subset hk) hkh _ hK)
  · exact (h6 j hj L (key j ((rowFull_sublist_rowKeep b.1).subset hj) hjh _ hL)).2.2 k hk hnf P
      (key k hk hkh _ hP)

/-- Uniqueness of two standard certified ballots. -/
private theorem das_certified_uniq_std {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {b b' : Ballot} (hq : IsQuorum b.1) (_hq' : IsQuorum b'.1)
    (C : CertifiedStd st b) (C' : CertifiedStd st b') : b.2 = b'.2 := by
  have G := das_groupInv hval
  obtain ⟨Q, hQ, hRK, hrep⟩ := C.quorum
  obtain ⟨Q', hQ', hRK', hrep'⟩ := C'.quorum
  have key : ∀ j ∈ Q, j ∈ Q' → nodeIsByz j = false → b.2 = b'.2 ∨
      (∃ L L', ((impl f).node st j).fast.grp.row = some (b.1, L) ∧
        ((impl f).node st j).fast.grp.row = some (b'.1, L')) ∨
      (isEkrStub j b.1 = true ∧ isEkrStub j b'.1 = true ∧ b.1 ⊆ Q ∧ b'.1 ⊆ Q') := fun j hj hj' hb => by
    rcases hrep j hj hb with h1 | ⟨hsub1, ⟨L, h1⟩ | ⟨hekr1, S1, L1, heS1, h1⟩⟩ <;>
      rcases hrep' j hj' hb with h2 | ⟨hsub2, ⟨L', h2⟩ | ⟨hekr2, S2, L2, heS2, h2⟩⟩
    · rw [h1] at h2
      exact .inl (Option.some.inj (Option.some.inj h2))
    · rw [(G.row j _ h2).1] at h1; cases h1
    · rw [(G.row j _ h2).1] at h1; cases h1
    · rw [(G.row j _ h1).1] at h2; cases h2
    · exact .inr (.inl ⟨L, L', h1, h2⟩)
    · have e0 : (b.1, L) = (S2, L2) := Option.some.inj (h1.symm.trans h2)
      have hekr1 : isEkrStub j b.1 = true := (Prod.mk.inj e0).1 ▸ heS2
      exact .inr (.inr ⟨hekr1, hekr2,
        hsub1.resolve_left (not_mem_rowKeep_of_isEkrStub f hekr1),
        hsub2.resolve_left (not_mem_rowKeep_of_isEkrStub f hekr2)⟩)
    · rw [(G.row j _ h1).1] at h2; cases h2
    · have e0 : (S1, L1) = (b'.1, L') := Option.some.inj (h1.symm.trans h2)
      have hekr2 : isEkrStub j b'.1 = true := (Prod.mk.inj e0).1 ▸ heS1
      exact .inr (.inr ⟨hekr1, hekr2,
        hsub1.resolve_left (not_mem_rowKeep_of_isEkrStub f hekr1),
        hsub2.resolve_left (not_mem_rowKeep_of_isEkrStub f hekr2)⟩)
    · exact .inr (.inr ⟨hekr1, hekr2,
        hsub1.resolve_left (not_mem_rowKeep_of_isEkrStub f hekr1),
        hsub2.resolve_left (not_mem_rowKeep_of_isEkrStub f hekr2)⟩)
  have sameGroup : ∀ (hf : 1 ≤ f), b.1 = b'.1 → b.2 = b'.2 := fun hf hS => by
    obtain ⟨a, ha, k, hk, hne, hah, hkh⟩ := das_rowKeep_full_and_other_honest f hf hq
    have hab := (node_is_byz_false a).2 hah
    have hkb := (node_is_byz_false k).2 hkh
    have haRK : a ∈ rowKeep b.1 := (rowFull_sublist_rowKeep b.1).subset ha
    rcases key a (hRK haRK) (hRK' (hS ▸ haRK)) hab with h3 | ⟨Ba, _, h3, _⟩ | ⟨hekr, -⟩
    · exact h3
    · rcases key k (hRK hk) (hRK' (hS ▸ hk)) hkb with h4 | ⟨Bk, _, h4, _⟩ | ⟨hekr, -⟩
      · exact h4
      · obtain ⟨La, rfl⟩ := (G.row a _ h3).2.2.2.2.2.1 ha
        by_cases hkf : k ∈ rowFull b.1
        · obtain ⟨Lk, rfl⟩ := (G.row k _ h4).2.2.2.2.2.1 hkf
          have e1 := C.pairFull a ha k hkf hne hab hkb La Lk h3 h4
          have e2 := C'.pairFull a (hS ▸ ha) k (hS ▸ hkf) hne hab hkb La Lk (hS ▸ h3) (hS ▸ h4)
          exact Option.some.inj (e1.symm.trans e2)
        · obtain ⟨Pk, rfl⟩ := (G.row k _ h4).2.2.2.2.2.2.1 hk hkf
          have e1 := C.pairPref a ha k hk hkf hab hkb La Pk h3 h4
          have e2 := C'.pairPref a (hS ▸ ha) k (hS ▸ hk) (hS ▸ hkf) hab hkb La Pk (hS ▸ h3) (hS ▸ h4)
          exact Option.some.inj (e1.symm.trans e2)
      · exact absurd hk (not_mem_rowKeep_of_isEkrStub f hekr)
    · exact absurd haRK (not_mem_rowKeep_of_isEkrStub f hekr)
  obtain ⟨j, hj, hj', hjh⟩ := quorum_overlap_exists_honest hQ hQ'
  have hjb := (node_is_byz_false j).2 hjh
  rcases key j hj hj' hjb with h1 | ⟨L, L', h1, h2⟩ | ⟨hekr1, hekr2, hbQ, hbQ'⟩
  · exact h1
  · have e0 : (b.1, L) = (b'.1, L') := Option.some.inj (h1.symm.trans h2)
    exact sameGroup (G.row j _ h1).2.2.2.2.2.2.2 (Prod.mk.inj e0).1
  · obtain ⟨j', hj', hj'h⟩ := weak_quorum_exists_honest (das_ekrStub_overlap f hekr1 hekr2)
    have hndC : (canonNodes b.1).Nodup := by
      have hsub : (canonNodes b.1).Sublist (List.range (3 * f + 1)) := by
        rw [← StandardConfig.participants_eq (f := f)]; exact List.filter_sublist
      exact List.nodup_range.sublist hsub
    have hndI : ((canonNodes b.1).filter fun k => inNats k (canonNodes b'.1)).Nodup :=
      hndC.filter _
    have hnej : j' ≠ j := fun heq => by
      subst heq
      exact (List.Nodup.not_mem_erase hndI) hj'
    have hj'I := List.mem_of_mem_erase hj'
    obtain ⟨hj'1, hj'2⟩ := List.mem_filter.1 hj'I
    have hj'b1 : j' ∈ b.1 := (inNats_iff _ _).1 (List.mem_filter.1 hj'1).2
    have hj'b2 : j' ∈ b'.1 := (inNats_iff _ _).1 (List.mem_filter.1 ((inNats_iff _ _).1 hj'2)).2
    have hj'b := (node_is_byz_false j').2 hj'h
    rcases key j' (hbQ hj'b1) (hbQ' hj'b2) hj'b with h1 | ⟨L, L', h1, h2⟩ | ⟨hekr', -⟩
    · exact h1
    · have e0 : (b.1, L) = (b'.1, L') := Option.some.inj (h1.symm.trans h2)
      exact sameGroup (G.row j' _ h1).2.2.2.2.2.2.2 (Prod.mk.inj e0).1
    · exact absurd (isEkrStub_uniq hekr' hekr1) hnej

/-- Uniqueness between a 6-of-7 super-quorum certified ballot and a standard certified ballot. -/
private theorem das_certified_uniq_6_std {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {b b' : Ballot} (hq : IsQuorum b.1) (_hq' : IsQuorum b'.1)
    (C6 : Certified6 st b) (C' : CertifiedStd st b') : b.2 = b'.2 := by
  have G := das_groupInv hval
  obtain ⟨hn7, hc5, Q6, hQ6sub, hQ6len, hQ6rep, hQ6guard, -, hQ6pf, hQ6pp⟩ := C6
  have hf2 : f = 2 := by have := byzantine_participant_len f; omega
  obtain ⟨Q', hQ', hRK', hrep'⟩ := C'.quorum
  have key : ∀ j ∈ Q6, j ∈ Q' → nodeIsByz j = false → b.2 = b'.2 ∨
      b.1 = b'.1 ∨ (isEkrStub j b.1 = true ∧ isEkrStub j b'.1 = true) := fun j hj hj' hb => by
    rcases hQ6rep j hj hb with h1 | ⟨-, ⟨L, h1⟩ | ⟨hekr1, S1, L1, heS1, h1⟩⟩ <;>
      rcases hrep' j hj' hb with h2 | ⟨-, ⟨L', h2⟩ | ⟨hekr2, S2, L2, heS2, h2⟩⟩
    · rw [h1] at h2; exact .inl (Option.some.inj (Option.some.inj h2))
    · rw [(G.row j _ h2).1] at h1; cases h1
    · rw [(G.row j _ h2).1] at h1; cases h1
    · rw [(G.row j _ h1).1] at h2; cases h2
    · exact .inr (.inl (Prod.mk.inj (Option.some.inj (h1.symm.trans h2))).1)
    · have e0 := Option.some.inj (h1.symm.trans h2)
      exact .inr (.inr ⟨(Prod.mk.inj e0).1 ▸ heS2, hekr2⟩)
    · rw [(G.row j _ h1).1] at h2; cases h2
    · have e0 := Option.some.inj (h1.symm.trans h2)
      exact .inr (.inr ⟨hekr1, (Prod.mk.inj e0).1 ▸ heS1⟩)
    · exact .inr (.inr ⟨hekr1, hekr2⟩)
  -- First prove `b.2 = b'.2 ∨ b.1 = b'.1` using ≥ 2 honest nodes in `Q6 ∩ Q'`.
  have hS_or_v : b.2 = b'.2 ∨ b.1 = b'.1 := by
    obtain ⟨wq, ⟨w, hw, hws⟩, hsubQ', hhon⟩ := quorum_exists_honest_weak_quorum hQ'
    have hndW : w.Nodup := weak_quorum_nodup f hw
    have hlenW : w.length = 3 := by rw [weak_quorum_len f hw, hf2]
    let wIn := w.filter fun j => inNats j Q6
    let wOut := w.filter fun j => !inNats j Q6
    have hsp : wIn.length + wOut.length = 3 := (das_filter_split _ w).trans hlenW
    have hndOut : (wOut ++ Q6).Nodup := by
      rw [List.nodup_append]
      refine ⟨hndW.filter _, (byzantine_participant_nodup f).sublist hQ6sub, fun x hx y hy hxy => ?_⟩
      subst hxy
      have hx2 := (List.mem_filter.1 hx).2
      rw [Bool.not_eq_true', Bool.eq_false_iff] at hx2
      exact hx2 ((inNats_iff _ _).2 hy)
    have hsubOut : wOut ++ Q6 ⊆ participants := fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact weak_quorum_valid f hw (List.mem_filter.1 hx).1
      · exact hQ6sub.subset hx
    have hleOut := hndOut.length_le_of_subset hsubOut
    rw [List.length_append, hn7] at hleOut
    have hInGe : 2 ≤ wIn.length := by omega
    obtain ⟨j1, hj1, j2, hj2, hne⟩ := das_two_distinct_of_len_ge (hndW.filter _) hInGe
    obtain ⟨hj1w, hj1q⟩ := List.mem_filter.1 hj1
    obtain ⟨hj2w, hj2q⟩ := List.mem_filter.1 hj2
    have hb1 := (node_is_byz_false j1).2 (hhon j1 (hws hj1w)).2
    have hb2 := (node_is_byz_false j2).2 (hhon j2 (hws hj2w)).2
    rcases key j1 ((inNats_iff _ _).1 hj1q) (hsubQ' (hws hj1w)) hb1 with h | h | ⟨he1, -⟩
    · exact .inl h
    · exact .inr h
    · rcases key j2 ((inNats_iff _ _).1 hj2q) (hsubQ' (hws hj2w)) hb2 with h | h | ⟨he2, -⟩
      · exact .inl h
      · exact .inr h
      · exact absurd (isEkrStub_uniq he1 he2) hne
  rcases hS_or_v with h | hS
  · exact h
  · have honVoter : ∀ h0 ∈ rowKeep b.1, nodeIsByz h0 = false →
        ((impl f).node st h0).fast.vote = some (some b.2) → b.2 = b'.2 := fun h0 h0rk h0b h0v => by
      rcases hrep' h0 (hRK' (hS ▸ h0rk)) h0b with h2 | ⟨_, ⟨_, h2⟩ | ⟨_, _, _, _, h2⟩⟩
      · rw [h0v] at h2; exact Option.some.inj (Option.some.inj h2)
      · rw [(G.row h0 _ h2).1] at h0v; cases h0v
      · rw [(G.row h0 _ h2).1] at h0v; cases h0v
    rcases hQ6guard with ⟨h0, h0rk, h0b, h0v⟩ | ⟨W, hwq, hW⟩ | hnoStub
    · exact honVoter h0 h0rk h0b h0v
    · obtain ⟨h0, hh0, hh0hon⟩ := weak_quorum_exists_honest hwq
      have h0b := (node_is_byz_false h0).2 hh0hon
      exact honVoter h0 (hW h0 hh0).1 h0b ((hW h0 hh0).2 h0b)
    · let QHon := Q6.filter fun j => !nodeIsByz j
      have hQHnd : QHon.Nodup := ((byzantine_participant_nodup f).sublist hQ6sub).filter _
      have hQHge : 4 ≤ QHon.length := by have := das_honest_filter_ge f hQ6sub; dsimp only [QHon]; omega
      obtain ⟨q', hq', hq'sub⟩ := hQ'
      let qIn := QHon.filter fun j => inNats j q'
      let qOut := QHon.filter fun j => !inNats j q'
      have hsp : qIn.length + qOut.length = QHon.length := das_filter_split _ QHon
      have hndOut : (qOut ++ q').Nodup := by
        rw [List.nodup_append]
        refine ⟨hQHnd.filter _, quorum_nodup f hq', fun x hx y hy hxy => ?_⟩
        subst hxy
        have hx2 := (List.mem_filter.1 hx).2
        rw [Bool.not_eq_true', Bool.eq_false_iff] at hx2
        exact hx2 ((inNats_iff _ _).2 hy)
      have hsubOut : qOut ++ q' ⊆ participants := fun x hx => by
        rcases List.mem_append.1 hx with hx | hx
        · exact hQ6sub.subset (List.mem_filter.1 (List.mem_filter.1 hx).1).1
        · exact quorum_valid f hq' hx
      have hleOut := hndOut.length_le_of_subset hsubOut
      rw [List.length_append, quorum_len f hq', hf2, hn7] at hleOut
      have hInGe : 2 ≤ qIn.length := by omega
      by_cases hexV : ∃ j ∈ qIn, ((impl f).node st j).fast.vote = some (some b.2)
      · obtain ⟨j, hj, hjv⟩ := hexV
        obtain ⟨hjH, hjq⟩ := List.mem_filter.1 hj
        obtain ⟨-, hjB⟩ := List.mem_filter.1 hjH
        have hjb : nodeIsByz j = false := by cases hb : nodeIsByz j <;> simp [hb] at hjB ⊢
        rcases hrep' j (hq'sub ((inNats_iff _ _).1 hjq)) hjb with h2 | ⟨_, ⟨_, h2⟩ | ⟨_, _, _, _, h2⟩⟩
        · rw [hjv] at h2; exact Option.some.inj (Option.some.inj h2)
        · rw [(G.row j _ h2).1] at hjv; cases hjv
        · rw [(G.row j _ h2).1] at hjv; cases hjv
      · have hsubRK : qIn ⊆ rowKeep b.1 := fun x hx => by
          obtain ⟨hxH, -⟩ := List.mem_filter.1 hx
          obtain ⟨hxQ, hxB⟩ := List.mem_filter.1 hxH
          have hxbf : nodeIsByz x = false := by cases hb : nodeIsByz x <;> simp [hb] at hxB ⊢
          rcases hnoStub x hxQ hxbf with hv | ⟨hxr, -, -⟩
          · exact absurd ⟨x, hx, hv⟩ hexV
          · exact hxr
        obtain ⟨a, ha, k, hk, hne, haF, hkRK⟩ :=
          das_pair_from_rowKeep f hn7 hq hc5 (hQHnd.filter _) hsubRK hInGe
        obtain ⟨haH, -⟩ := List.mem_filter.1 ha
        obtain ⟨haQ, haB⟩ := List.mem_filter.1 haH
        have hab : nodeIsByz a = false := by cases hb : nodeIsByz a <;> simp [hb] at haB ⊢
        obtain ⟨hkH, -⟩ := List.mem_filter.1 hk
        obtain ⟨hkQ, hkB⟩ := List.mem_filter.1 hkH
        have hkb : nodeIsByz k = false := by cases hb : nodeIsByz k <;> simp [hb] at hkB ⊢
        rcases hnoStub a haQ hab with hv | ⟨-, -, Ba, h3⟩
        · exact absurd ⟨a, ha, hv⟩ hexV
        · rcases hnoStub k hkQ hkb with hv | ⟨-, -, Bk, h4⟩
          · exact absurd ⟨k, hk, hv⟩ hexV
          · obtain ⟨La, rfl⟩ := (G.row a _ h3).2.2.2.2.2.1 haF
            by_cases hkf : k ∈ rowFull b.1
            · obtain ⟨Lk, rfl⟩ := (G.row k _ h4).2.2.2.2.2.1 hkf
              have e1 := hQ6pf a haQ haF k hkQ hkf hne hab hkb La Lk h3 h4
              have e2 := C'.pairFull a (hS ▸ haF) k (hS ▸ hkf) hne hab hkb La Lk (hS ▸ h3) (hS ▸ h4)
              exact Option.some.inj (e1.symm.trans e2)
            · obtain ⟨Pk, rfl⟩ := (G.row k _ h4).2.2.2.2.2.2.1 hkRK hkf
              have e1 := hQ6pp a haQ haF k hkQ hkRK hkf hab hkb La Pk h3 h4
              have e2 := C'.pairPref a (hS ▸ haF) k (hS ▸ hkRK) (hS ▸ hkf) hab hkb La Pk (hS ▸ h3) (hS ▸ h4)
              exact Option.some.inj (e1.symm.trans e2)

/-- Uniqueness of two 6-of-7 super-quorum certified ballots. -/
private theorem das_certified_uniq_6_6 {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {b b' : Ballot} (hq : IsQuorum b.1) (_hq' : IsQuorum b'.1)
    (C6 : Certified6 st b) (C6' : Certified6 st b') : b.2 = b'.2 := by
  have G := das_groupInv hval
  obtain ⟨hn7, hc5, Q6, hQ6sub, hQ6len, hQ6rep, -, -, hQ6pf, hQ6pp⟩ := C6
  obtain ⟨-, -, Q6', hQ6'sub, hQ6'len, hQ6'rep, -, -, hQ6'pf, hQ6'pp⟩ := C6'
  have hf2 : f = 2 := by have := byzantine_participant_len f; omega
  let qIn := Q6.filter fun j => inNats j Q6'
  let qOut := Q6.filter fun j => !inNats j Q6'
  have hsp : qIn.length + qOut.length = Q6.length := das_filter_split _ Q6
  have hndOut : (qOut ++ Q6').Nodup := by
    rw [List.nodup_append]
    refine ⟨((byzantine_participant_nodup f).sublist hQ6sub).filter _,
      (byzantine_participant_nodup f).sublist hQ6'sub, fun x hx y hy hxy => ?_⟩
    subst hxy
    have hx2 := (List.mem_filter.1 hx).2
    rw [Bool.not_eq_true', Bool.eq_false_iff] at hx2
    exact hx2 ((inNats_iff _ _).2 hy)
  have hsubOut : qOut ++ Q6' ⊆ participants := fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact hQ6sub.subset (List.mem_filter.1 hx).1
    · exact hQ6'sub.subset hx
  have hleOut := hndOut.length_le_of_subset hsubOut
  rw [List.length_append, hn7] at hleOut
  have hInGe : 5 ≤ qIn.length := by omega
  let qHon := qIn.filter fun j => !nodeIsByz j
  have hsubIn : qIn.Sublist participants := List.filter_sublist.trans hQ6sub
  have hQHge : 3 ≤ qHon.length := by have := das_honest_filter_ge f hsubIn; dsimp only [qHon]; omega
  have hQHnd : qHon.Nodup := ((byzantine_participant_nodup f).sublist hsubIn).filter _
  by_cases hexV : ∃ j ∈ qHon, ((impl f).node st j).fast.vote = some (some b.2) ∨
      ((impl f).node st j).fast.vote = some (some b'.2)
  · obtain ⟨j, hj, hcase⟩ := hexV
    obtain ⟨hjI, hjB⟩ := List.mem_filter.1 hj
    obtain ⟨hjQ, hjQ'⟩ := List.mem_filter.1 hjI
    have hjb : nodeIsByz j = false := by cases hb : nodeIsByz j <;> simp [hb] at hjB ⊢
    rcases hcase with hv | hv'
    · rcases hQ6'rep j ((inNats_iff _ _).1 hjQ') hjb with h2 | ⟨_, ⟨_, h2⟩ | ⟨_, _, _, _, h2⟩⟩
      · rw [hv] at h2; exact Option.some.inj (Option.some.inj h2)
      · rw [(G.row j _ h2).1] at hv; cases hv
      · rw [(G.row j _ h2).1] at hv; cases hv
    · rcases hQ6rep j hjQ hjb with h1 | ⟨_, ⟨_, h1⟩ | ⟨_, _, _, _, h1⟩⟩
      · rw [hv'] at h1; exact (Option.some.inj (Option.some.inj h1)).symm
      · rw [(G.row j _ h1).1] at hv'; cases hv'
      · rw [(G.row j _ h1).1] at hv'; cases hv'
  · have hrow_pair : ∀ j ∈ qHon, b.1 = b'.1 ∨ (isEkrStub j b.1 = true ∧ isEkrStub j b'.1 = true) := by
      intro j hj
      obtain ⟨hjI, hjB⟩ := List.mem_filter.1 hj
      obtain ⟨hjQ, hjQ'⟩ := List.mem_filter.1 hjI
      have hjb : nodeIsByz j = false := by cases hb : nodeIsByz j <;> simp [hb] at hjB ⊢
      rcases hQ6rep j hjQ hjb with h1 | ⟨-, ⟨L, h1⟩ | ⟨hekr1, S1, L1, heS1, h1⟩⟩
      · exact absurd ⟨j, hj, .inl h1⟩ hexV
      · rcases hQ6'rep j ((inNats_iff _ _).1 hjQ') hjb with h2 | ⟨-, ⟨L', h2⟩ | ⟨hekr2, S2, L2, heS2, h2⟩⟩
        · exact absurd ⟨j, hj, .inr h2⟩ hexV
        · exact .inl (Prod.mk.inj (Option.some.inj (h1.symm.trans h2))).1
        · have e0 := Option.some.inj (h1.symm.trans h2)
          exact .inr ⟨(Prod.mk.inj e0).1 ▸ heS2, hekr2⟩
      · rcases hQ6'rep j ((inNats_iff _ _).1 hjQ') hjb with h2 | ⟨-, ⟨L', h2⟩ | ⟨hekr2, S2, L2, heS2, h2⟩⟩
        · exact absurd ⟨j, hj, .inr h2⟩ hexV
        · have e0 := Option.some.inj (h1.symm.trans h2)
          exact .inr ⟨hekr1, (Prod.mk.inj e0).1 ▸ heS1⟩
        · exact .inr ⟨hekr1, hekr2⟩
    have hS : b.1 = b'.1 := by
      obtain ⟨j1, hj1, j2, hj2, hne⟩ := das_two_distinct_of_len_ge hQHnd (by omega)
      rcases hrow_pair j1 hj1 with h | ⟨he1, -⟩
      · exact h
      · rcases hrow_pair j2 hj2 with h | ⟨he2, -⟩
        · exact h
        · exact absurd (isEkrStub_uniq he1 he2) hne
    have hsubC : qHon ⊆ canonNodes b.1 := fun x hx => by
      obtain ⟨hxI, hxB⟩ := List.mem_filter.1 hx
      obtain ⟨hxQ, -⟩ := List.mem_filter.1 hxI
      have hxb : nodeIsByz x = false := by cases hb : nodeIsByz x <;> simp [hb] at hxB ⊢
      rcases hQ6rep x hxQ hxb with hv | ⟨hxS, -⟩
      · exact absurd ⟨x, hx, .inl hv⟩ hexV
      · exact List.mem_filter.2 ⟨hQ6sub.subset hxQ, (inNats_iff _ _).2 hxS⟩
    obtain ⟨a, ha, k, hk, hne, haF, hkRK⟩ :=
      das_two_in_rowKeep_of_three f hn7 hq hc5 hQHnd hsubC hQHge
    obtain ⟨haI, haB⟩ := List.mem_filter.1 ha
    obtain ⟨haQ, haQ'⟩ := List.mem_filter.1 haI
    have hab : nodeIsByz a = false := by cases hb : nodeIsByz a <;> simp [hb] at haB ⊢
    obtain ⟨hkI, hkB⟩ := List.mem_filter.1 hk
    obtain ⟨hkQ, hkQ'⟩ := List.mem_filter.1 hkI
    have hkb : nodeIsByz k = false := by cases hb : nodeIsByz k <;> simp [hb] at hkB ⊢
    have haRK : a ∈ rowKeep b.1 := (rowFull_sublist_rowKeep b.1).subset haF
    rcases hQ6rep a haQ hab with hv | ⟨-, ⟨Ba, h3⟩ | ⟨hekr, -⟩⟩
    · exact absurd ⟨a, ha, .inl hv⟩ hexV
    · rcases hQ6rep k hkQ hkb with hv | ⟨-, ⟨Bk, h4⟩ | ⟨hekr, -⟩⟩
      · exact absurd ⟨k, hk, .inl hv⟩ hexV
      · obtain ⟨La, rfl⟩ := (G.row a _ h3).2.2.2.2.2.1 haF
        by_cases hkf : k ∈ rowFull b.1
        · obtain ⟨Lk, rfl⟩ := (G.row k _ h4).2.2.2.2.2.1 hkf
          have e1 := hQ6pf a haQ haF k hkQ hkf hne hab hkb La Lk h3 h4
          have e2 := hQ6'pf a ((inNats_iff _ _).1 haQ') (hS ▸ haF)
            k ((inNats_iff _ _).1 hkQ') (hS ▸ hkf) hne hab hkb La Lk (hS ▸ h3) (hS ▸ h4)
          exact Option.some.inj (e1.symm.trans e2)
        · obtain ⟨Pk, rfl⟩ := (G.row k _ h4).2.2.2.2.2.2.1 hkRK hkf
          have e1 := hQ6pp a haQ haF k hkQ hkRK hkf hab hkb La Pk h3 h4
          have e2 := hQ6'pp a ((inNats_iff _ _).1 haQ') (hS ▸ haF)
            k ((inNats_iff _ _).1 hkQ') (hS ▸ hkRK) (hS ▸ hkf) hab hkb La Pk (hS ▸ h3) (hS ▸ h4)
          exact Option.some.inj (e1.symm.trans e2)
      · exact absurd hkRK (not_mem_rowKeep_of_isEkrStub f hekr)
    · exact absurd haRK (not_mem_rowKeep_of_isEkrStub f hekr)

/-- In `n = 7, f = 2`, the first 3 members of `rowKeep S` for a 5-of-7 quorum `S` form a weak quorum. -/
private theorem das_rowKeep_take3_weak_quorum (f : ℕ) [StandardConfig f] {S : List ℕ}
    (hq : IsQuorum S) (hf2 : f = 2) (hc5 : (canonNodes S).length = 5) :
    IsWeakQuorum ((rowKeep S).take 3) := by
  have hRK := das_rowKeep_props f hq
  refine ⟨(rowKeep S).take 3, ?_, List.Subset.refl _⟩
  rw [StandardConfig.weak_quorums_eq (f := f), List.mem_sublistsLen]
  refine ⟨(List.take_sublist 3 _).trans hRK.1, ?_⟩
  rw [List.length_take, hRK.2.2.2, hc5, hf2]
  omega

/-- Every element of `(rowKeep S).take 3` is strictly smaller than any element of `rowKeep S` outside
`(rowKeep S).take 3`. -/
private theorem das_rowKeep_take3_le (f : ℕ) [StandardConfig f] {S : List ℕ}
    (hq : IsQuorum S) {h k : ℕ} (hh : h ∈ rowKeep S) (hhnt : h ∉ (rowKeep S).take 3)
    (hk : k ∈ (rowKeep S).take 3) : k ≤ h := by
  have hpw : (rowKeep S).Pairwise (· < ·) := List.pairwise_lt_range.sublist (das_rowKeep_props f hq).1
  have hpw2 : ((rowKeep S).take 3 ++ (rowKeep S).drop 3).Pairwise (· < ·) := by
    rw [List.take_append_drop]; exact hpw
  have hhdrop : h ∈ (rowKeep S).drop 3 := by
    have h1 : h ∈ (rowKeep S).take 3 ++ (rowKeep S).drop 3 := by rw [List.take_append_drop]; exact hh
    exact (List.mem_append.1 h1).resolve_left hhnt
  exact Nat.le_of_lt ((List.pairwise_append.1 hpw2).2.2 k hk h hhdrop)

/-- Uniqueness between a 5-of-7 voter-dominant certified ballot and a standard certified ballot. -/
private theorem das_certified_uniq_5_std {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {b b' : Ballot} (hq : IsQuorum b.1) (_hq' : IsQuorum b'.1)
    (C5 : Certified5 st b) (C' : CertifiedStd st b') : b.2 = b'.2 := by
  have G := das_groupInv hval
  obtain ⟨hn7, hc5, V, hVsub, hVlen, hVrep, ⟨r, hrC, hrV, hrE, hrRow⟩, hVguard⟩ := C5
  have hf2 : f = 2 := by have := byzantine_participant_len f; omega
  obtain ⟨Q', hQ', hRK', hrep'⟩ := C'.quorum
  have hrP : r ∈ participants := (List.mem_filter.1 hrC).1
  have hnd : (r :: V).Nodup := List.nodup_cons.2 ⟨hrV, (byzantine_participant_nodup f).sublist hVsub⟩
  have hsub : r :: V ⊆ participants := fun x hx =>
    (List.mem_cons.1 hx).elim (fun e => e ▸ hrP) (fun hm => hVsub.subset hm)
  have hQ5 : IsQuorum (r :: V) :=
    (byzantine_quorum_iff f (r :: V) hsub hnd).2 (by rw [List.length_cons]; omega)
  obtain ⟨j, hjQ5, hjQ', hjh⟩ := quorum_overlap_exists_honest hQ5 hQ'
  have hjb := (node_is_byz_false j).2 hjh
  rcases List.mem_cons.1 hjQ5 with rfl | hjV
  · obtain ⟨body, hr⟩ := hrRow hjb
    rcases hrep' j hjQ' hjb with h2 | ⟨-, ⟨body', h2⟩ | ⟨-, S2, body2, heS2, h2⟩⟩
    · rw [(G.row j _ hr).1] at h2; cases h2
    · have hS : b.1 = b'.1 := (Prod.mk.inj (Option.some.inj (hr.symm.trans h2))).1
      have honVoter : ∀ h0 ∈ rowKeep b.1, nodeIsByz h0 = false →
          ((impl f).node st h0).fast.vote = some (some b.2) → b.2 = b'.2 := fun h0 h0rk h0b h0v => by
        rcases hrep' h0 (hRK' (hS ▸ h0rk)) h0b with h3 | ⟨-, ⟨_, h3⟩ | ⟨-, _, _, _, h3⟩⟩
        · rw [h0v] at h3; exact Option.some.inj (Option.some.inj h3)
        · rw [(G.row h0 _ h3).1] at h0v; cases h0v
        · rw [(G.row h0 _ h3).1] at h0v; cases h0v
      rcases hVguard with ⟨h0, h0rk, h0b, h0v, -⟩ | htake
      · exact honVoter h0 h0rk h0b h0v
      · obtain ⟨h0, hh0, hh0h⟩ := weak_quorum_exists_honest (das_rowKeep_take3_weak_quorum f hq hf2 hc5)
        have h0b := (node_is_byz_false h0).2 hh0h
        exact honVoter h0 ((List.take_sublist 3 _).subset hh0) h0b (htake h0 hh0 h0b)
    · have eS : b.1 = S2 := (Prod.mk.inj (Option.some.inj (hr.symm.trans h2))).1
      rw [← eS, hrE] at heS2; cases heS2
  · have hjv := hVrep j hjV hjb
    rcases hrep' j hjQ' hjb with h2 | ⟨-, ⟨_, h2⟩ | ⟨-, _, _, _, h2⟩⟩
    · rw [hjv] at h2; exact Option.some.inj (Option.some.inj h2)
    · rw [(G.row j _ h2).1] at hjv; cases hjv
    · rw [(G.row j _ h2).1] at hjv; cases hjv

/-- Uniqueness between a 5-of-7 voter-dominant certified ballot and a 6-of-7 certified ballot. -/
private theorem das_certified_uniq_5_6 {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {b b' : Ballot} (_hq : IsQuorum b.1) (_hq' : IsQuorum b'.1)
    (C5 : Certified5 st b) (C6' : Certified6 st b') : b.2 = b'.2 := by
  have G := das_groupInv hval
  obtain ⟨hn7, -, V, hVsub, hVlen, hVrep, -, -⟩ := C5
  obtain ⟨-, -, Q6', hQ6'sub, hQ6'len, hQ6'rep, -, -, -, -⟩ := C6'
  have hf2 : f = 2 := by have := byzantine_participant_len f; omega
  let VHon := V.filter fun j => !nodeIsByz j
  have hVHge : 2 ≤ VHon.length := by
    have := das_honest_filter_ge f hVsub
    dsimp only [VHon]
    omega
  have hVHnd : VHon.Nodup := ((byzantine_participant_nodup f).sublist hVsub).filter _
  let vIn := VHon.filter fun j => inNats j Q6'
  let vOut := VHon.filter fun j => !inNats j Q6'
  have hsp : vIn.length + vOut.length = VHon.length := das_filter_split _ VHon
  have hndOut : (vOut ++ Q6').Nodup := by
    rw [List.nodup_append]
    refine ⟨hVHnd.filter _, (byzantine_participant_nodup f).sublist hQ6'sub, fun x hx y hy hxy => ?_⟩
    subst hxy
    have hx2 := (List.mem_filter.1 hx).2
    rw [Bool.not_eq_true', Bool.eq_false_iff] at hx2
    exact hx2 ((inNats_iff _ _).2 hy)
  have hsubOut : vOut ++ Q6' ⊆ participants := fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact hVsub.subset (List.mem_filter.1 (List.mem_filter.1 hx).1).1
    · exact hQ6'sub.subset hx
  have hleOut := hndOut.length_le_of_subset hsubOut
  rw [List.length_append, hn7] at hleOut
  have hInGe : 1 ≤ vIn.length := by omega
  cases hv : vIn with
  | nil => rw [hv] at hInGe; simp at hInGe
  | cons j rest =>
    have hj : j ∈ vIn := by rw [hv]; exact List.mem_cons_self
    obtain ⟨hjH, hjQ'⟩ := List.mem_filter.1 hj
    obtain ⟨hjV, hjB⟩ := List.mem_filter.1 hjH
    have hjb : nodeIsByz j = false := by cases hb : nodeIsByz j <;> simp [hb] at hjB ⊢
    have hjv := hVrep j hjV hjb
    rcases hQ6'rep j ((inNats_iff _ _).1 hjQ') hjb with h2 | ⟨-, ⟨_, h2⟩ | ⟨-, _, _, _, h2⟩⟩
    · rw [hjv] at h2; exact Option.some.inj (Option.some.inj h2)
    · rw [(G.row j _ h2).1] at hjv; cases hjv
    · rw [(G.row j _ h2).1] at hjv; cases hjv

/-- Uniqueness of two 5-of-7 voter-dominant certified ballots. -/
private theorem das_certified_uniq_5_5 {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {b b' : Ballot} (hq : IsQuorum b.1) (_hq' : IsQuorum b'.1)
    (C5 : Certified5 st b) (C5' : Certified5 st b') : b.2 = b'.2 := by
  have G := das_groupInv hval
  obtain ⟨hn7, hc5, V, hVsub, hVlen, hVrep, ⟨r, hrC, hrV, -, hrRow⟩, hVguard⟩ := C5
  obtain ⟨-, -, V', hV'sub, hV'len, hV'rep, ⟨r', hr'C, hr'V, -, hr'Row⟩, hV'guard⟩ := C5'
  have hf2 : f = 2 := by have := byzantine_participant_len f; omega
  have mkQ : ∀ (x : ℕ) (W : List ℕ), x ∈ participants → W.Sublist participants → x ∉ W →
      4 ≤ W.length → IsQuorum (x :: W) := fun x W hxP hWsub hxW hWlen =>
    (byzantine_quorum_iff f (x :: W)
      (fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ hxP) (fun hm => hWsub.subset hm))
      (List.nodup_cons.2 ⟨hxW, (byzantine_participant_nodup f).sublist hWsub⟩)).2
      (by rw [List.length_cons]; omega)
  have hQ5 := mkQ r V (List.mem_filter.1 hrC).1 hVsub hrV hVlen
  have hQ5' := mkQ r' V' (List.mem_filter.1 hr'C).1 hV'sub hr'V hV'len
  obtain ⟨j, hj, hj', hjh⟩ := quorum_overlap_exists_honest hQ5 hQ5'
  have hjb := (node_is_byz_false j).2 hjh
  rcases List.mem_cons.1 hj with rfl | hjV <;> rcases List.mem_cons.1 hj' with hrr | hjV'
  · subst hrr
    obtain ⟨body, hr⟩ := hrRow hjb
    obtain ⟨body', hr'⟩ := hr'Row hjb
    have hS : b.1 = b'.1 := (Prod.mk.inj (Option.some.inj (hr.symm.trans hr'))).1
    rcases hVguard with ⟨h1, h1rk, h1b, h1v, h1le⟩ | htake
    · rcases hV'guard with ⟨h2, h2rk, h2b, h2v, h2le⟩ | htake'
      · by_cases h12 : h1 ≤ h2
        · have h3 := h2le h1 (hS ▸ h1rk) h12 h1b
          rw [h1v] at h3; exact Option.some.inj (Option.some.inj h3)
        · have h21 : h2 ≤ h1 := by omega
          have h3 := h1le h2 (hS ▸ h2rk) h21 h2b
          rw [h2v] at h3; exact (Option.some.inj (Option.some.inj h3)).symm
      · by_cases h1t : h1 ∈ (rowKeep b.1).take 3
        · have h3 := htake' h1 (hS ▸ h1t) h1b
          rw [h1v] at h3; exact Option.some.inj (Option.some.inj h3)
        · obtain ⟨k, hk, hkh⟩ := weak_quorum_exists_honest (das_rowKeep_take3_weak_quorum f hq hf2 hc5)
          have hkb := (node_is_byz_false k).2 hkh
          have h1k := h1le k ((List.take_sublist 3 _).subset hk) (das_rowKeep_take3_le f hq h1rk h1t hk) hkb
          have h2k := htake' k (hS ▸ hk) hkb
          rw [h1k] at h2k; exact Option.some.inj (Option.some.inj h2k)
    · rcases hV'guard with ⟨h2, h2rk, h2b, h2v, h2le⟩ | htake'
      · by_cases h2t : h2 ∈ (rowKeep b.1).take 3
        · have h3 := htake h2 h2t h2b
          rw [h2v] at h3; exact (Option.some.inj (Option.some.inj h3)).symm
        · obtain ⟨k, hk, hkh⟩ := weak_quorum_exists_honest (das_rowKeep_take3_weak_quorum f hq hf2 hc5)
          have hkb := (node_is_byz_false k).2 hkh
          have h1k := htake k hk hkb
          have h2k := h2le k (hS ▸ (List.take_sublist 3 _).subset hk)
            (das_rowKeep_take3_le f hq (hS ▸ h2rk) h2t hk) hkb
          rw [h1k] at h2k; exact Option.some.inj (Option.some.inj h2k)
      · obtain ⟨k, hk, hkh⟩ := weak_quorum_exists_honest (das_rowKeep_take3_weak_quorum f hq hf2 hc5)
        have hkb := (node_is_byz_false k).2 hkh
        have h1k := htake k hk hkb
        have h2k := htake' k (hS ▸ hk) hkb
        rw [h1k] at h2k; exact Option.some.inj (Option.some.inj h2k)
  · obtain ⟨body, hr⟩ := hrRow hjb
    have hv' := hV'rep j hjV' hjb
    rw [(G.row j _ hr).1] at hv'; cases hv'
  · subst hrr
    obtain ⟨body', hr'⟩ := hr'Row hjb
    have hv := hVrep j hjV hjb
    rw [(G.row j _ hr').1] at hv; cases hv
  · have hv := hVrep j hjV hjb
    have hv' := hV'rep j hjV' hjb
    rw [hv] at hv'; exact Option.some.inj (Option.some.inj hv')

/-- Any two certified ballots for quorums certify the same value. -/
theorem das_certified_uniq {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {b b' : Ballot} (hq : IsQuorum b.1) (hq' : IsQuorum b'.1)
    (C : Certified st b) (C' : Certified st b') : b.2 = b'.2 := by
  rcases C with C | C6 | C5 <;> rcases C' with C' | C6' | C5'
  · exact das_certified_uniq_std hval hq hq' C C'
  · exact (das_certified_uniq_6_std hval hq' hq C6' C).symm
  · exact (das_certified_uniq_5_std hval hq' hq C5' C).symm
  · exact das_certified_uniq_6_std hval hq hq' C6 C'
  · exact das_certified_uniq_6_6 hval hq hq' C6 C6'
  · exact (das_certified_uniq_5_6 hval hq' hq C5' C6).symm
  · exact das_certified_uniq_5_std hval hq hq' C5 C'
  · exact das_certified_uniq_5_6 hval hq hq' C5 C6'
  · exact das_certified_uniq_5_5 hval hq hq' C5 C5'

/-- The honest nodes that have committed have committed to the same value. -/
theorem das_commit_uniq {st : (impl f).State} (hval : (impl f).sem.ValidState st) {n n' : ℕ}
    {b b' : Ballot} (h : ((impl f).node st n).fast.grp.state = some (some b))
    (h' : ((impl f).node st n').fast.grp.state = some (some b')) : b.2 = b'.2 := by
  have G := das_groupInv hval
  obtain ⟨-, -, hq, -, C⟩ := G.commit n b h
  obtain ⟨-, -, hq', -, C'⟩ := G.commit n' b' h'
  exact das_certified_uniq hval hq hq' C C'

/-- In a standard configuration, `stateFull S` is a weak quorum whenever `S` is a quorum. -/
theorem das_stateFull_weak_quorum (f : ℕ) [StandardConfig f] {S : List ℕ} (hq : IsQuorum S) :
    IsWeakQuorum (stateFull S) := by
  obtain ⟨q, hq1, hq2⟩ := hq
  have hsubC : (canonNodes S).Sublist (List.range (3 * f + 1)) := by
    rw [← StandardConfig.participants_eq (f := f)]
    exact List.filter_sublist
  have hqsub : q ⊆ canonNodes S := fun j hj =>
    List.mem_filter.2 ⟨ConsensusAssump.committee_valid q hq1 j hj, (inNats_iff _ _).2 (hq2 hj)⟩
  have hclen : 2 * f + 1 ≤ (canonNodes S).length := by
    have := (quorum_nodup f hq1).length_le_of_subset hqsub
    rw [quorum_len f hq1] at this
    exact this
  refine ⟨stateFull S, ?_, List.Subset.refl _⟩
  rw [StandardConfig.weak_quorums_eq (f := f), List.mem_sublistsLen]
  refine ⟨(List.drop_sublist _ _).trans hsubC, ?_⟩
  unfold stateFull
  rw [List.length_drop, das_fullStateSize_eq f]
  omega

/-- If a node knows that `b` is decided, its honest members have committed to `b.2`. -/
theorem das_decided_commit {st : (impl f).State} (hval : (impl f).sem.ValidState st) {m : ℕ}
    {b : Ballot} (h : ((impl f).node st m).fast.GrpDecided b) {j : ℕ} (hj : j ∈ b.1)
    (hh : nodeAssump j = .honest) :
    ∃ c, ((impl f).node st j).fast.grp.state = some (some c) ∧ c.2 = b.2 := by
  have G := das_groupInv hval
  have hjb := (node_is_byz_false j).2 hh
  have hval_of_wq : ∀ (W : List ℕ), IsWeakQuorum W →
      (∀ k ∈ W, (∃ c', (k, some c') ∈ ((impl f).node st m).fast.grp.stateMsgs ∧ IsQuorum c'.1 ∧ c'.2 = b.2) ∨
        ((k, some b.2) ∈ ((impl f).node st m).fast.voteMsgs ∧
          (k ∈ ((impl f).node st m).fast.grp.rowAckMsgs ∨ (k, b.1) ∈ ((impl f).node st m).fast.grp.ackMsgs))) →
      ∃ k c', ((impl f).node st k).fast.grp.state = some (some c') ∧ c'.2 = b.2 := by
    intro W hwq hW
    obtain ⟨k, hk, hkh⟩ := weak_quorum_exists_honest hwq
    have hkb := (node_is_byz_false k).2 hkh
    rcases hW k hk with ⟨c', hst, -, hc2'⟩ | ⟨hv, hra | hack⟩
    · exact ⟨k, c', G.stateRecv m _ hst hkb, hc2'⟩
    · have hkv := (das_fastInv hval).voteRecv m _ hv hkb
      obtain ⟨c', hkc, ⟨r, hr, -⟩ | hkv'⟩ := G.rowAckRecv m _ hra hkb
      · have hvn := (G.row k r hr).1
        rw [hkv] at hvn; cases hvn
      · rw [hkv] at hkv'
        exact ⟨k, c', hkc, (Option.some.inj (Option.some.inj hkv')).symm⟩
    · have hkv := (das_fastInv hval).voteRecv m _ hv hkb
      obtain ⟨c', hkc, -⟩ := G.ackRecv m _ hack hkb
      obtain ⟨-, -, -, hself, -⟩ := G.commit k c' hkc
      rcases hself hkb with hcv | ⟨r, hkr⟩
      · rw [hkv] at hcv
        exact ⟨k, c', hkc, (Option.some.inj (Option.some.inj hcv)).symm⟩
      · rw [(G.row k _ hkr).1] at hkv
        cases hkv
  have hval_eq : ∀ c, ((impl f).node st j).fast.grp.state = some (some c) → c.2 = b.2 := by
    intro c hjs
    rcases h.2.1 with ⟨R, hR, E, hE, h5, h6⟩ | hsf | ⟨W, hwq, hW⟩
    · obtain ⟨-, -, hqc, -, Cc⟩ := G.commit j c hjs
      exact das_certified_uniq hval hqc h.1 Cc (das_certified_of_snapshot hval hR hE h5 h6)
    · obtain ⟨k, c', hkc, hc2'⟩ := hval_of_wq (stateFull b.1) (das_stateFull_weak_quorum f h.1) hsf
      exact (das_commit_uniq hval hjs hkc).trans hc2'
    · obtain ⟨k, c', hkc, hc2'⟩ := hval_of_wq W hwq hW
      exact (das_commit_uniq hval hjs hkc).trans hc2'
  rcases h.2.2 j hj with ⟨c, hs, -, hc2⟩ | ha | hra
  · exact ⟨c, G.stateRecv m _ hs hjb, hc2⟩
  · obtain ⟨c, hjs, -⟩ := G.ackRecv m _ ha hjb
    exact ⟨c, hjs, hval_eq c hjs⟩
  · obtain ⟨c, hjs, -⟩ := G.rowAckRecv m _ hra hjb
    exact ⟨c, hjs, hval_eq c hjs⟩

/-- A commit that is dead, as far as a node knows, has an honest member of its quorum that has not
committed to `b.2`. -/
theorem das_dead {st : (impl f).State} (hval : (impl f).sem.ValidState st) {n : ℕ} {b : Ballot}
    (hq : IsQuorum b.1) (h : ((impl f).node st n).fast.grp.Dead b) :
    ∃ j ∈ b.1, nodeAssump j = .honest ∧
      ∀ c, ((impl f).node st j).fast.grp.state = some (some c) → c.2 ≠ b.2 := by
  obtain ⟨j, hj, hj', hh⟩ := quorum_overlap_exists_honest hq h
  refine ⟨j, hj, hh, fun c hc hc2 => ?_⟩
  obtain ⟨-, o, h1, h2⟩ := Group.mem_states.1 hj'
  have e := (das_groupInv hval).stateRecv n _ h1 ((node_is_byz_false j).2 hh)
  have e' : o = some c := Option.some.inj (e.symm.trans hc)
  have hcq := ((das_groupInv hval).commit j c hc).2.2.1
  rw [e', isCommitVal_iff.2 ⟨c, rfl, hcq, hc2⟩] at h2
  cases h2

/-- If a node knows that the commit `b` is decided, then no honest node has another candidate than the
value of `b`. -/
theorem das_cand_of_group {st : (impl f).State} (hval : (impl f).sem.ValidState st) {m : ℕ}
    {b : Ballot} (h : ((impl f).node st m).fast.GrpDecided b)
    {n : ℕ} {w : ConsensusVal} (_hh : nodeAssump n = .honest)
    (hc : ((impl f).node st n).fast.lock.cand = some w) : w = b.2 := by
  have hdead : ¬ ((impl f).node st n).fast.grp.Dead b := fun hd => by
    obtain ⟨j, hj, hjh, hne⟩ := das_dead hval h.1 hd
    obtain ⟨c, hjs, hc2⟩ := das_decided_commit hval h hj hjh
    exact hne c hjs hc2
  rcases ((das_lockInv hval).cand n w hc).2 with ⟨c, hs, he⟩ | ⟨-, -, hc⟩ | ⟨hc, -⟩
  · obtain ⟨j, hj, hjh⟩ := quorum_exists_honest h.1
    obtain ⟨c', hjs, hc2'⟩ := das_decided_commit hval h hj hjh
    rw [← he, das_commit_uniq hval hs hjs, hc2']
  · by_contra hne
    exact hdead (hc b h.1 (Ne.symm hne))
  · exact absurd (hc b h.1) hdead

/-- If an honest node knows that `v` is the candidate of all participants, then no honest node has another
candidate. -/
theorem das_cand_of_cands {st : (impl f).State} (hval : (impl f).sem.ValidState st) {m : ℕ}
    {v : ConsensusVal} (h : ∀ n ∈ participants, (n, v) ∈ ((impl f).node st m).fast.lock.candMsgs)
    {n : ℕ} {w : ConsensusVal} (hh : nodeAssump n = .honest)
    (hc : ((impl f).node st n).fast.lock.cand = some w) : w = v := by
  have L := das_lockInv hval
  have e := L.candRecv m _ (h n (L.cand n w hc).1) ((node_is_byz_false n).2 hh)
  exact Option.some.inj (hc.symm.trans e)

/-- A value marked by a quorum is the mark of an honest node. -/
theorem das_marked_honest {st : (impl f).State} (hval : (impl f).sem.ValidState st) {m : ℕ}
    {v : ConsensusVal} {q : List ℕ} (hq : IsQuorum q)
    (h : IsQuorum (((impl f).node st m).fast.lock.Marked v)) :
    ∃ k ∈ q, nodeAssump k = .honest ∧ ((impl f).node st k).fast.lock.mark = some (some v) := by
  obtain ⟨k, h1, h2, hk⟩ := quorum_overlap_exists_honest hq h
  obtain ⟨-, o, h3, h4⟩ := Lock.mem_marks.1 h2
  have e := (das_lockInv hval).markRecv m _ h3 ((node_is_byz_false k).2 hk)
  rw [isVoteFor_iff.1 h4] at e
  exact ⟨k, h1, hk, e⟩

/-- If some node knows from the lock that `v` is decided, then `v` is the candidate of an honest node. -/
theorem das_sure_cand {st : (impl f).State} (hval : (impl f).sem.ValidState st) {m : ℕ}
    {v : ConsensusVal} (h : ((impl f).node st m).fast.lock.Sure v) :
    ∃ k, nodeAssump k = .honest ∧ ((impl f).node st k).fast.lock.cand = some v := by
  rcases h with h | h
  · obtain ⟨n, hn, hh⟩ := quorum_exists_honest honest_set_quorum
    rw [honest_set_correct] at hn
    exact ⟨n, hh, (das_lockInv hval).candRecv m _ (h n hn.1) ((node_is_byz_false n).2 hh)⟩
  obtain ⟨k, -, -, hm⟩ := das_marked_honest hval h h
  exact das_cand_honest hval (quorum_is_weak_quorum ((das_lockInv hval).mark k v hm))

/-- If some node knows that `v` is decided, then no honest node locks another value. -/
theorem das_sure_value {st : (impl f).State} (hval : (impl f).sem.ValidState st) {m : ℕ}
    {v : ConsensusVal} (h : ((impl f).node st m).Sure v) {n : ℕ} {u : ConsensusVal}
    (hh : nodeAssump n = .honest) (hu : ((impl f).node st n).fast.lock.value = some u) : u = v := by
  rcases h with h | ⟨b, rfl, h⟩ | h | h
  · obtain ⟨k, hk, hc⟩ := das_value_cand hval hh hu
    exact das_cand_of_votes hval h hk hc
  · obtain ⟨k, hk, hc⟩ := das_value_cand hval hh hu
    exact das_cand_of_group hval h hk hc
  · obtain ⟨k, hk, hc⟩ := das_value_cand hval hh hu
    exact das_cand_of_cands hval h hk hc
  · rcases (das_lockInv hval).value n u hu with hu | ⟨-, hu⟩
    · obtain ⟨k, -, -, hm⟩ := das_marked_honest hval h h
      exact das_mark_uniq hval hu hm
    · by_contra hne
      have hq := hu v (Ne.symm hne)
      obtain ⟨k, h1, hk, hm⟩ := das_marked_honest hval hq h
      obtain ⟨-, o, h3, h4⟩ := Lock.mem_marks.1 h1
      have e := (das_lockInv hval).markRecv n _ h3 ((node_is_byz_false k).2 hk)
      rw [hm] at e
      have e' : o = some v := (Option.some.inj e).symm
      rw [e', isVoteFor_iff.2 rfl] at h4
      cases h4

/-- An honest node that has sent its candidate and its mark, and has received those of all honest
nodes, has a value to lock. -/
theorem das_choice_ne_none {st : (impl f).State} (hval : (impl f).sem.ValidState st) {n : ℕ}
    (hc : ((impl f).node st n).fast.lock.cand ≠ none)
    (hm : ((impl f).node st n).fast.lock.mark ≠ none)
    (hcs : ∀ k ∈ participants, nodeIsByz k = false →
      ∃ w, (k, w) ∈ ((impl f).node st n).fast.lock.candMsgs)
    (hms : ∀ k ∈ participants, nodeIsByz k = false →
      ∃ o, (k, o) ∈ ((impl f).node st n).fast.lock.markMsgs) :
    ((impl f).node st n).fast.lock.choice ≠ none := by
  have I := das_lockInv hval
  -- an open value is marked by an honest node
  have hopen : ∀ w ∈ ((impl f).node st n).fast.lock.open,
      ∃ k, ((impl f).node st k).fast.lock.mark = some (some w) := fun w hw => by
    by_contra hne
    have h1 := (List.mem_filter.1 hw).2
    rw [isQuorumB_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h1
    refine h1 (is_quorum_superset honest_set_quorum fun k hk => ?_)
    obtain ⟨hk1, hk2⟩ := (honest_set_correct k).1 hk
    obtain ⟨o, ho⟩ := hms k hk1 ((node_is_byz_false k).2 hk2)
    refine Lock.mem_marks.2 ⟨hk1, o, ho, ?_⟩
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro hv
    have h2 := I.markRecv n _ ho ((node_is_byz_false k).2 hk2)
    rw [isVoteFor_iff.1 hv] at h2
    exact hne ⟨k, h2⟩
  unfold Lock.choice
  split
  · next h0 => exact absurd h0 hm
  · simp
  · rw [if_pos]
    swap
    · rw [isQuorumB_eq, decide_eq_true_iff]
      refine is_quorum_superset honest_set_quorum fun k hk => ?_
      obtain ⟨hk1, hk2⟩ := (honest_set_correct k).1 hk
      obtain ⟨o, ho⟩ := hms k hk1 ((node_is_byz_false k).2 hk2)
      exact Lock.mem_marks.2 ⟨hk1, o, ho, rfl⟩
    split
    · exact hc
    · next u l ho =>
      rw [ho] at hopen
      obtain ⟨k, hk⟩ := hopen u List.mem_cons_self
      rw [if_pos]
      · simp
      rw [Bool.and_eq_true, List.all_eq_true, isWeakQuorumB_eq, decide_eq_true_iff]
      refine ⟨fun w hw => ?_, ?_⟩
      · obtain ⟨k', hk'⟩ := hopen w (List.mem_cons_of_mem _ hw)
        rw [das_mark_uniq hval hk hk']
        exact isVoteFor_iff.2 rfl
      · obtain ⟨wq, hwq, hsub, hhon⟩ := quorum_exists_honest_weak_quorum (I.mark k u hk)
        refine is_weak_quorum_superset hwq fun j hj => ?_
        obtain ⟨hj1, hj2⟩ := hhon j hj
        have hjb := (node_is_byz_false j).2 hj2
        obtain ⟨-, w, h1, h2⟩ := Lock.mem_cands.1 (hsub hj)
        obtain ⟨w', h3⟩ := hcs j hj1 hjb
        refine Lock.mem_cands.2 ⟨hj1, w', h3, ?_⟩
        have e1 := I.candRecv k _ h1 hjb
        have e2 := I.candRecv n _ h3 hjb
        have e3 : w = w' := Option.some.inj (e1.symm.trans e2)
        rw [← e3]
        exact h2

/-- An honest node that has fixed its state and has the TRO output has a candidate, once it has received
the states of all honest nodes, and the votes for a value or the rows of the honest members of the groups of
their commits. -/
theorem das_candInput_ne_none {st : (impl f).State} (hval : (impl f).sem.ValidState st) {n : ℕ}
    (hs : ((impl f).node st n).fast.grp.state ≠ none)
    (hssent : ((impl f).node st n).fast.grp.stateSent = true)
    (ht : ((impl f).node st n).troInput 0 ≠ none)
    (hss : ∀ k ∈ participants, nodeIsByz k = false →
      ∃ o, (k, o) ∈ ((impl f).node st n).fast.grp.stateMsgs)
    (hvv : ∀ j b, nodeIsByz j = false → ((impl f).node st j).fast.grp.state = some (some b) →
      b.2 ∈ ((impl f).node st n).validVotes)
    (hbs : ∀ k ∈ participants, nodeIsByz k = false →
      (∃ o, (k, o) ∈ ((impl f).node st n).fast.voteMsgs) ∧
        ∀ r, ((impl f).node st k).fast.grp.row = some r →
          ∃ c, (k, c) ∈ ((impl f).node st n).fast.grp.rowMsgs) :
    ((impl f).node st n).candInput ≠ none := by
  have G := das_groupInv hval
  -- an open commit has its value committed by an honest node
  have hopen : ∀ b ∈ ((impl f).node st n).fast.grp.open,
      ∃ k c, nodeIsByz k = false ∧ ((impl f).node st k).fast.grp.state = some (some c) ∧
        c.2 = b.2 := fun b hb => by
    by_contra hne
    have h1 := (List.mem_filter.1 hb).2
    rw [Bool.and_eq_true, isQuorumB_eq, isQuorumB_eq, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_iff] at h1
    refine h1.2 (is_quorum_superset honest_set_quorum fun k hk => ?_)
    obtain ⟨hk1, hk2⟩ := (honest_set_correct k).1 hk
    have hkb := (node_is_byz_false k).2 hk2
    obtain ⟨o, ho⟩ := hss k hk1 hkb
    refine Group.mem_states.2 ⟨hk1, o, ho, ?_⟩
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro hv
    obtain ⟨c, rfl, -, hc2⟩ := isCommitVal_iff.1 hv
    have h2 := G.stateRecv n _ ho hkb
    exact hne ⟨k, c, hkb, h2, hc2⟩
  unfold Node.candInput
  split
  · simp
  · rw [if_pos]
    swap
    · rw [isQuorumB_eq, decide_eq_true_iff]
      refine is_quorum_superset honest_set_quorum fun k hk => ?_
      obtain ⟨hk1, hk2⟩ := (honest_set_correct k).1 hk
      obtain ⟨o, ho⟩ := hss k hk1 ((node_is_byz_false k).2 hk2)
      exact Group.mem_states.2 ⟨hk1, o, ho, rfl⟩
    split
    · unfold Node.fallback
      split
      · obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 ht
        rw [hw]
        simp
      · exact ht
    · next b l ho =>
      rw [ho] at hopen
      obtain ⟨k, c0, hkb, hk, hc0⟩ := hopen b List.mem_cons_self
      rw [if_pos]
      · simp
      rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, isWeakQuorumB_eq, decide_eq_true_iff]
      refine ⟨⟨isValid_iff.2 (hc0 ▸ hvv k c0 hkb hk), fun c hc => ?_⟩, ?_⟩
      · obtain ⟨k', c', -, hk', hc'⟩ := hopen c (List.mem_cons_of_mem _ hc)
        rw [← hc', das_commit_uniq hval hk' hk, hc0]
        exact isVoteFor_iff.2 rfl
      · obtain ⟨-, -, -, -, C⟩ := G.commit k c0 hk
        have hQback : ∃ Q : List ℕ, IsQuorum Q ∧ ∀ j ∈ Q, nodeIsByz j = false →
            ((impl f).node st j).fast.vote = some (some c0.2) ∨
              ∃ r, ((impl f).node st j).fast.grp.row = some r := by
          rcases C with C | C6 | C5
          · obtain ⟨Q, hQ, -, hQrep⟩ := C.quorum
            refine ⟨Q, hQ, fun j hj hjb => ?_⟩
            rcases hQrep j hj hjb with h2 | ⟨-, ⟨L, h2⟩ | ⟨-, S, L, -, h2⟩⟩
            · exact .inl h2
            · exact .inr ⟨_, h2⟩
            · exact .inr ⟨_, h2⟩
          · obtain ⟨hn7, -, Q6, hQ6sub, hQ6len, hQ6rep, -, -, -, -⟩ := C6
            have hf2 : f = 2 := by have := byzantine_participant_len f; omega
            have hQ6 : IsQuorum Q6 :=
              (byzantine_quorum_iff f Q6 hQ6sub.subset ((byzantine_participant_nodup f).sublist hQ6sub)).2
                (by omega)
            refine ⟨Q6, hQ6, fun j hj hjb => ?_⟩
            rcases hQ6rep j hj hjb with h2 | ⟨-, ⟨L, h2⟩ | ⟨-, S, L, -, h2⟩⟩
            · exact .inl h2
            · exact .inr ⟨_, h2⟩
            · exact .inr ⟨_, h2⟩
          · obtain ⟨hn7, -, V, hVsub, hVlen, hVrep, ⟨r, hrC, hrV, -, hrRow⟩, -⟩ := C5
            have hf2 : f = 2 := by have := byzantine_participant_len f; omega
            have hrP : r ∈ participants := (List.mem_filter.1 hrC).1
            have hQ5 : IsQuorum (r :: V) :=
              (byzantine_quorum_iff f (r :: V)
                (fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ hrP) (fun hm => hVsub.subset hm))
                (List.nodup_cons.2 ⟨hrV, (byzantine_participant_nodup f).sublist hVsub⟩)).2
                (by rw [List.length_cons]; omega)
            refine ⟨r :: V, hQ5, fun j hj hjb => ?_⟩
            rcases List.mem_cons.1 hj with rfl | hjV
            · obtain ⟨body, hr⟩ := hrRow hjb
              exact .inr ⟨_, hr⟩
            · exact .inl (hVrep j hjV hjb)
        obtain ⟨Q, hQ, hQrep⟩ := hQback
        obtain ⟨wq, hwq, hsub, hhon⟩ := quorum_exists_honest_weak_quorum hQ
        refine is_weak_quorum_superset hwq fun j hj => ?_
        obtain ⟨hj1, hj2⟩ := hhon j hj
        have hjb := (node_is_byz_false j).2 hj2
        refine Fast.mem_backers.2 ⟨hj1, ?_⟩
        rcases hQrep j (hsub hj) hjb with h2 | ⟨r, h2⟩
        · obtain ⟨o, ho⟩ := (hbs j hj1 hjb).1
          have e := (das_fastInv hval).voteRecv n _ ho hjb
          rw [h2] at e
          have eo : o = some c0.2 := (Option.some.inj e).symm
          rw [eo, hc0] at ho
          exact .inl ho
        · exact .inr ((hbs j hj1 hjb).2 _ h2)
  · next hne1 hne2 =>
    cases hst : ((impl f).node st n).fast.grp.state with
    | none => exact absurd hst hs
    | some o =>
      cases o with
      | none => exact absurd hst (by simp at hne1; exact hne1)
      | some b => exact absurd hssent (hne2 b hst)

/-- The nodes that know that a value is decided know the same one. -/
theorem das_sure_uniq {st : (impl f).State} (hval : (impl f).sem.ValidState st) {m m' : ℕ}
    {v v' : ConsensusVal} (h : ((impl f).node st m).Sure v)
    (h' : ((impl f).node st m').Sure v') : v = v' := by
  have hvg : ∀ {m m' : ℕ} {v : ConsensusVal} {b : Ballot},
      (∀ j ∈ participants, (j, some v) ∈ ((impl f).node st m).fast.voteMsgs) →
      ((impl f).node st m').fast.GrpDecided b → v = b.2 := by
    intro m m' v b hv hb
    obtain ⟨i, hi, hih⟩ := quorum_exists_honest hb.1
    obtain ⟨c0, hjs, hc0⟩ := das_decided_commit hval hb hi hih
    obtain ⟨j, hj, hjh, h1⟩ := das_commit_report hval hjs
    have h2 := (das_fastInv hval).voteRecv m _ (hv j hj) ((node_is_byz_false j).2 hjh)
    rcases h1 with h1 | ⟨c, h1, -⟩
    · rw [h1, hc0] at h2
      exact (Option.some.inj (Option.some.inj h2)).symm
    · rw [((das_groupInv hval).row j c h1).1] at h2
      cases h2
  rcases h with h | ⟨b, rfl, h⟩ | h <;> rcases h' with h' | ⟨b', rfl, h'⟩ | h'
  · obtain ⟨n, hn, hh⟩ := quorum_exists_honest honest_set_quorum
    rw [honest_set_correct] at hn
    have h1 := (das_fastInv hval).voteRecv m _ (h n hn.1) ((node_is_byz_false n).2 hh)
    have h2 := (das_fastInv hval).voteRecv m' _ (h' n hn.1) ((node_is_byz_false n).2 hh)
    rw [h1] at h2
    exact Option.some.inj (Option.some.inj h2)
  · exact hvg h h'
  · obtain ⟨k, hk, hc⟩ := das_sure_cand hval h'
    exact (das_cand_of_votes hval h hk hc).symm
  · exact (hvg h' h).symm
  · obtain ⟨j, hj, hjh⟩ := quorum_exists_honest h.1
    obtain ⟨j', hj', hjh'⟩ := quorum_exists_honest h'.1
    obtain ⟨c, hjs, hc⟩ := das_decided_commit hval h hj hjh
    obtain ⟨c', hjs', hc'⟩ := das_decided_commit hval h' hj' hjh'
    rw [← hc, ← hc']
    exact das_commit_uniq hval hjs hjs'
  · obtain ⟨k, hk, hc⟩ := das_sure_cand hval h'
    exact (das_cand_of_group hval h hk hc).symm
  · obtain ⟨k, hk, hc⟩ := das_sure_cand hval h
    exact das_cand_of_votes hval h' hk hc
  · obtain ⟨k, hk, hc⟩ := das_sure_cand hval h
    exact das_cand_of_group hval h' hk hc
  · rcases h with h | h
    · obtain ⟨k, hk, hc⟩ := das_sure_cand hval h'
      exact (das_cand_of_cands hval h hk hc).symm
    rcases h' with h' | h'
    · obtain ⟨k, hk, hc⟩ := das_sure_cand hval (.inr h)
      exact das_cand_of_cands hval h' hk hc
    obtain ⟨k, -, -, h1⟩ := das_marked_honest hval h h
    obtain ⟨k', -, -, h2⟩ := das_marked_honest hval h' h'
    exact das_mark_uniq hval h1 h2

omit [ConsensusAssump] in
/-- The RBC2 value of an honest node comes from its TRO output, or in round `0` from its lock. -/
theorem das_rbc2_input_inv {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    (r nid : ℕ) (v : ConsensusVal) (hh : nodeAssump nid = .honest)
    (h : rbcValue st.1.2 (rbc2Id nid r) = some v) :
    (r ≠ 0 ∧ ((impl f).node st nid).troInput r = some v) ∨
    (r = 0 ∧ ((impl f).node st nid).fast.lock.value = some v) := by
  induction hval with
  | init => simp [rbcValue, RbcState.valueOf, MvaImplWithRbcTro.sem, MvaImplWithRbcTro.init,
      MvaImplWithRBC.init, RbcState.init] at h
  | @step s0 s1 hv hstep ih =>
    rcases step_rbc2_new hstep hh h with h0 | ⟨hin, hn⟩
    · rcases ih h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine .inl ⟨h1, ?_⟩
        unfold Node.troInput at h2 ⊢
        obtain ⟨out, ho, h2⟩ := Option.bind_eq_some_iff.1 h2
        rw [step_troOutputs_mono hv hstep ho]
        exact h2
      · exact .inr ⟨h1, (step_lock_mono hstep nid).2.2.1 _ h2⟩
    · rw [hn]
      cases r with
      | zero => exact .inr ⟨rfl, hin⟩
      | succ r => exact .inl ⟨Nat.succ_ne_zero r, hin⟩

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig]
  [ConsensusAssump] [ConsensusValSerial] in
/-- The value given by a TRO output is that of an entry of maximal rank. -/
theorem Node.troInput_spec {s : Node} {r : ℕ} {v : ConsensusVal} (h : s.troInput r = some v) :
    ∃ out, s.troOutputs.lookup r = some out ∧
      ∃ e ∈ out, e.2.1 = v ∧ ∀ e' ∈ out, e'.2.2 ≤ e.2.2 := by
  simp only [Node.troInput, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨out, hout, e, he, rfl⟩ := h
  refine ⟨out, hout, e, List.mem_of_find?_eq_some he, rfl, fun e' he' => ?_⟩
  have := List.find?_some he
  simp only [List.all_eq_true, decide_eq_true_eq] at this
  exact this e' he'

/-- Where a candidate of an honest node comes from: the TRO output of round `0` or the valid votes of an
honest node. -/
theorem das_cand_origin {st : (impl f).State} (hval : (impl f).sem.ValidState st) {n : ℕ}
    {v : ConsensusVal} (hh : nodeAssump n = .honest)
    (h : ((impl f).node st n).fast.lock.cand = some v) :
    ∃ k, nodeAssump k = .honest ∧ ((∃ out, ((impl f).node st k).troOutputs.lookup 0 = some out ∧
      ∃ e ∈ out, e.2.1 = v ∧ ∀ e' ∈ out, e'.2.2 ≤ e.2.2) ∨
    (k ∈ participants ∧ v ∈ ((impl f).node st k).validVotes ∧ FastProposed f st v)) := by
  obtain ⟨hn, hc⟩ := (das_lockInv hval).cand n v h
  rcases hc with ⟨b, hs, rfl⟩ | ⟨hv, hb, -⟩ | ⟨-, h | ⟨-, h⟩⟩
  · obtain ⟨j, -, hjh, h1⟩ := das_commit_report hval hs
    exact ⟨j, hjh, .inr (das_report_origin hval h1)⟩
  · obtain ⟨j, -, -, h1⟩ := das_backers_report hval hb
    have hfp : FastProposed f st v := by
      rcases h1 with h1 | ⟨c, h1⟩
      · exact ((das_fastInv hval).vote j v h1).2.2
      · exact .inr (.inr ((das_groupInv hval).row j c h1).2.2.2.2.2.2.2)
    exact ⟨n, hh, .inr ⟨hn, hv, hfp⟩⟩
  · exact ⟨n, hh, .inr (das_report_origin hval (.inl h))⟩
  · exact ⟨n, hh, .inl (Node.troInput_spec h)⟩

/-- The RBC2 value of an honest node comes from the TRO output of an honest node, its own after round
`0`, or in round `0` from the valid votes of an honest node. -/
theorem das_rbc2_origin {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    (r nid : ℕ) (v : ConsensusVal) (hh : nodeAssump nid = .honest)
    (h : rbcValue st.1.2 (rbc2Id nid r) = some v) :
    ∃ k, nodeAssump k = .honest ∧ (r ≠ 0 → k = nid) ∧
      ((∃ out, ((impl f).node st k).troOutputs.lookup r = some out ∧
        ∃ e ∈ out, e.2.1 = v ∧ ∀ e' ∈ out, e'.2.2 ≤ e.2.2) ∨
      (k ∈ participants ∧ v ∈ ((impl f).node st k).validVotes ∧ FastProposed f st v)) := by
  rcases das_rbc2_input_inv hval r nid v hh h with ⟨-, h1⟩ | ⟨rfl, h1⟩
  · exact ⟨nid, hh, fun _ => rfl, .inl (Node.troInput_spec h1)⟩
  · obtain ⟨k, hk, hc⟩ := das_value_cand hval hh h1
    obtain ⟨k', hk', ho⟩ := das_cand_origin hval hk hc
    exact ⟨k', hk', fun h => absurd rfl h, ho⟩

omit [ConsensusAssump] in
/-- Port of `das_tro_rbc2_input_inv` (`Das.v:1772`), for the rounds after the first one. -/
theorem das_tro_rbc2_input_inv {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    (r nid : ℕ) (v : ConsensusVal) (hr : r ≠ 0) (hh : nodeAssump nid = .honest)
    (h : rbcValue st.1.2 (rbc2Id nid r) = some v) :
    ∃ out, ((impl f).node st nid).troOutputs.lookup r = some out ∧
      ∃ e ∈ out, e.2.1 = v ∧ ∀ e' ∈ out, e'.2.2 ≤ e.2.2 :=
  Node.troInput_spec
    ((das_rbc2_input_inv hval r nid v hh h).resolve_right fun h => hr h.1).2

omit [ConsensusAssump] in
/-- If the proposer `nid` of an element of the core has the unique maximal rank among the revealed
ranks of the cover, then all honest nodes broadcast its value `v` in RBC2. The unrevealed ranks do
not matter: the outputs of honest nodes only contain proposers of revealed ranks. -/
theorem das_tro_converge_revealed {st : (impl f).State}
    (hval : (impl f).sem.ValidState st) (r : ℕ) (hr0 : r ≠ 0) (core cover : List (ℕ × ConsensusVal))
    (nid rank : ℕ) (v : ConsensusVal) (hcore : (st.2.inst r).core = some core)
    (hcover : (st.2.inst r).cover = some cover) (hin : (nid, v) ∈ core)
    (hrank : (st.2.inst r).ranks.lookup nid = some rank)
    (hmax : ∀ nid' ∈ cover.map Prod.fst, ∀ rank', (st.2.inst r).ranks.lookup nid' = some rank' →
      rank' ≤ rank ∧ (rank' = rank → nid' = nid))
    (nid' : ℕ) (hh : nodeAssump nid' = .honest) :
    rbcValue st.1.2 (rbc2Id nid' r) = none ∨ rbcValue st.1.2 (rbc2Id nid' r) = some v := by
  rcases hx : rbcValue st.1.2 (rbc2Id nid' r) with _ | w
  · exact .inl rfl
  · right
    obtain ⟨out, hout, e, he, rfl, hmaxe⟩ := das_tro_rbc2_input_inv hval r nid' w hr0 hh hx
    rw [das_node_tro_outputs_correct hval] at hout
    have hvt := tro_state_valid_inst ((impl f).tro_valid_of_valid hval) r
    have hincl1 := tro_cover_incl_output hvt cover nid' out hcover hout
    have hincl2 := tro_output_incl_core hvt core nid' out hcore hout
    obtain ⟨e0, he0, he0'⟩ := List.mem_map.1 (hincl2 hin)
    simp only [Prod.mk.injEq] at he0'
    obtain ⟨rfl, rfl⟩ := he0'
    have hr0 := tro_output_rank_correct hvt nid' out e0 e0.1 hout he0 rfl
    rw [hrank, Option.some.injEq] at hr0
    have hecov : (e.1, e.2.1) ∈ cover := hincl1 (List.mem_map_of_mem he)
    have hre := tro_output_rank_correct hvt nid' out e e.1 hout he rfl
    obtain ⟨hr2, hr3⟩ := hmax e.1 (List.mem_map_of_mem (f := Prod.fst) hecov) e.2.2 hre
    have hle := hmaxe e0 he0
    rw [← hr0] at hle
    have heq := hr3 (le_antisymm hr2 hle)
    have hprop := tro_proposal_incl_cover hvt cover hcover
    have h1 : (e0.1, e.2.1) ∈ (st.2.inst r).proposals := heq ▸ hprop hecov
    have h2 : (e0.1, e0.2.1) ∈ (st.2.inst r).proposals := hprop (hincl1 (List.mem_map_of_mem he0))
    rw [tro_propose_uniq hvt _ _ _ h1 h2]

omit [ConsensusAssump] in
/-- Port of `das_tro_converge_honest_rbc2_equal` (`Das.v:1799`): if the proposer `nid` of an
element of the core has the unique maximal rank among the cover, then all honest nodes broadcast
its value `v` in RBC2. -/
theorem das_tro_converge_honest_rbc2_equal {st : (impl f).State}
    (hval : (impl f).sem.ValidState st) (r : ℕ) (hr0 : r ≠ 0) (core cover : List (ℕ × ConsensusVal))
    (nid rank : ℕ) (v : ConsensusVal) (hcore : (st.2.inst r).core = some core)
    (hcover : (st.2.inst r).cover = some cover) (hin : (nid, v) ∈ core)
    (hrank : (st.2.inst r).ranks.lookup nid = some rank)
    (hmax : ∀ nid' ∈ cover.map Prod.fst, ∃ rank', (st.2.inst r).ranks.lookup nid' = some rank' ∧
      rank' ≤ rank ∧ (rank' = rank → nid' = nid))
    (nid' : ℕ) (hh : nodeAssump nid' = .honest) :
    rbcValue st.1.2 (rbc2Id nid' r) = none ∨ rbcValue st.1.2 (rbc2Id nid' r) = some v :=
  das_tro_converge_revealed hval r hr0 core cover nid rank v hcore hcover hin hrank
    (fun n hn r' hr' => by
      obtain ⟨r'', h1, h2, h3⟩ := hmax n hn
      rw [hr', Option.some.injEq] at h1
      subst h1
      exact ⟨h2, h3⟩) nid' hh

/-- Port of `das_honest_rbc2_equal_commit_decision` (`Das.v:1846`). -/
theorem das_honest_rbc2_equal_commit_decision {st : (impl f).State}
    (hval : (impl f).sem.ValidState st) (r : ℕ) (v : ConsensusVal)
    (heq : ∀ nid ∈ participants, nodeAssump nid = .honest →
      rbcValue st.1.2 (rbc2Id nid r) = none ∨ rbcValue st.1.2 (rbc2Id nid r) = some v)
    (nid : ℕ) :
    ((impl f).node st nid).decision r = .undecided ∨
      ((impl f).node st nid).decision r = .committed v ∨
      ((impl f).node st nid).decision r = .maybeCommitted v := by
  have hagree : ∀ x y, x ∈ participants → nodeAssump x = .honest →
      ((impl f).node st nid).rbc2Outputs.lookup (r, x) = some y → y = v := by
    intro x y hxp hx hy
    rcases heq x hxp hx with h | h <;> rw [das_node_rbc2_outputs_correct hval r nid x y hy] at h
    · cases h
    · exact Option.some.inj h
  rcases hd : ((impl f).node st nid).decision r with _ | _ | w | w
  · exact .inl rfl
  · exfalso
    obtain ⟨x, hx1, hx2⟩ := quorum_weak_quorum_overlap honest_set_quorum
      ((das_uncommitted_prop hval r nid hd).2 v)
    rw [honest_set_correct] at hx1
    simp only [List.mem_filter, decide_eq_true_eq] at hx2
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hx2.2.1
    rw [hy, hagree x y hx1.1 hx1.2 hy] at hx2
    exact hx2.2.2 rfl
  · obtain ⟨x, hx1, hx2⟩ := quorum_weak_quorum_overlap honest_set_quorum
      (das_maybecommit_weak_quorum' hval r nid w hd)
    rw [honest_set_correct] at hx1
    simp only [List.mem_filter, decide_eq_true_eq] at hx2
    rw [hagree x w hx1.1 hx1.2 hx2.2]
    exact .inr (.inr rfl)
  · have hc := das_committed_prop hval r nid w hd
    rw [Node.commitPre_iff] at hc
    obtain ⟨x, hx1, hx2, -⟩ := quorum_overlap_exists_honest honest_set_quorum hc
    rw [honest_set_correct] at hx1
    simp only [List.mem_filter, decide_eq_true_eq] at hx2
    rw [hagree x w hx1.1 hx1.2 hx2.2]
    exact .inr (.inl rfl)

/-- Port of `das_honest_commit_decision_valid_vote` (`Das.v:1908`). -/
theorem das_honest_commit_decision_valid_vote {st : (impl f).State}
    (hval : (impl f).sem.ValidState st) (r : ℕ) (v : ConsensusVal)
    (heq : ∀ nid, ((impl f).node st nid).decision r = .undecided ∨
      ((impl f).node st nid).decision r = .committed v ∨
      ((impl f).node st nid).decision r = .maybeCommitted v)
    (nid : ℕ) (v' : ConsensusVal) (hh : nodeAssump nid = .honest)
    (hv : (nid, v') ∈ (st.2.inst (r + 1)).validVotes) : v = v' := by
  have hnu := das_tro_vote_undecided' hval r nid hh (List.mem_map_of_mem (f := Prod.fst) hv)
  rcases heq nid with h | h
  · exact absurd h hnu
  · exact das_tro_vote_inv_commit hval r nid v v' hh h hv

/-- Port of `das_honest_commit_decision_rbc1_input` (`Das.v:1928`). -/
theorem das_honest_commit_decision_rbc1_input {st : (impl f).State}
    (hval : (impl f).sem.ValidState st) (r : ℕ) (v : ConsensusVal)
    (heq : ∀ nid, ((impl f).node st nid).decision r = .undecided ∨
      ((impl f).node st nid).decision r = .committed v ∨
      ((impl f).node st nid).decision r = .maybeCommitted v)
    (nid : ℕ) (hh : nodeAssump nid = .honest) :
    rbcValue st.1.2 (rbc1Id nid (r + 1)) = none ∨
      rbcValue st.1.2 (rbc1Id nid (r + 1)) = some v := by
  rcases hx : rbcValue st.1.2 (rbc1Id nid (r + 1)) with _ | w
  · exact .inl rfl
  · have hnu := das_rbc1_input_undecided' hval r nid hh (by rw [hx]; simp)
    rcases heq nid with h | h
    · exact absurd h hnu
    · rw [← hx]
      exact das_rbc1_input_inv_commit hval r nid v hh h

/-- Port of `das_honest_commit_decision_proposal` (`Das.v:1951`). -/
theorem das_honest_commit_decision_proposal {st : (impl f).State}
    (hval : (impl f).sem.ValidState st) (r : ℕ) (v : ConsensusVal)
    (heq : ∀ nid, ((impl f).node st nid).decision r = .undecided ∨
      ((impl f).node st nid).decision r = .committed v ∨
      ((impl f).node st nid).decision r = .maybeCommitted v)
    (nid : ℕ) (v' : ConsensusVal) (hh : nodeAssump nid = .honest)
    (hv : (nid, v') ∈ (st.2.inst (r + 1)).proposals) : v = v' := by
  have h1 := das_tro_propose_inv hval (r + 1) nid v' hh hv
  rcases das_honest_commit_decision_rbc1_input hval r v heq nid hh with h2 | h2 <;> rw [h1] at h2
  · cases h2
  · exact (Option.some.inj h2).symm

/-- Port of `das_honest_commit_decision_tro_output_equal` (`Das.v:1970`). -/
theorem das_honest_commit_decision_tro_output_equal {st : (impl f).State}
    (hval : (impl f).sem.ValidState st) (r : ℕ) (v : ConsensusVal)
    (heq : ∀ nid, ((impl f).node st nid).decision r = .undecided ∨
      ((impl f).node st nid).decision r = .committed v ∨
      ((impl f).node st nid).decision r = .maybeCommitted v)
    (nid : ℕ) (out : TroOutput) (hh : nodeAssump nid = .honest)
    (hout : (st.2.inst (r + 1)).outputs.lookup nid = some out) : ∀ e ∈ out, e.2.1 = v := by
  intro e he
  have hvt := tro_state_valid_inst ((impl f).tro_valid_of_valid hval) (r + 1)
  exact (das_honest_commit_decision_valid_vote hval r v heq nid _ hh
    (tro_output_voted hvt nid out hout e he)).symm

/-- Port of `das_honest_commit_decision_rbc2_equal` (`Das.v:1990`). -/
theorem das_honest_commit_decision_rbc2_equal {st : (impl f).State}
    (hval : (impl f).sem.ValidState st) (r : ℕ) (v : ConsensusVal)
    (heq : ∀ nid, ((impl f).node st nid).decision r = .undecided ∨
      ((impl f).node st nid).decision r = .committed v ∨
      ((impl f).node st nid).decision r = .maybeCommitted v)
    (nid : ℕ) (hh : nodeAssump nid = .honest) :
    rbcValue st.1.2 (rbc2Id nid (r + 1)) = none ∨
      rbcValue st.1.2 (rbc2Id nid (r + 1)) = some v := by
  rcases hx : rbcValue st.1.2 (rbc2Id nid (r + 1)) with _ | w
  · exact .inl rfl
  · obtain ⟨out, hout, e, he, rfl, -⟩ := das_tro_rbc2_input_inv hval (r + 1) nid w r.succ_ne_zero hh hx
    rw [das_node_tro_outputs_correct hval] at hout
    rw [das_honest_commit_decision_tro_output_equal hval r v heq nid out hh hout e he]
    exact .inr rfl

/-- Port of `das_honest_commit_decision_chain'` (`Das.v:2015`). -/
theorem das_honest_commit_decision_chain' {st : (impl f).State}
    (hval : (impl f).sem.ValidState st) (r : ℕ) (v : ConsensusVal)
    (heq : ∀ nid, ((impl f).node st nid).decision r = .undecided ∨
      ((impl f).node st nid).decision r = .committed v ∨
      ((impl f).node st nid).decision r = .maybeCommitted v)
    (nid : ℕ) :
    ((impl f).node st nid).decision (r + 1) = .undecided ∨
      ((impl f).node st nid).decision (r + 1) = .committed v ∨
      ((impl f).node st nid).decision (r + 1) = .maybeCommitted v :=
  das_honest_rbc2_equal_commit_decision hval (r + 1) v
    (fun n _ => das_honest_commit_decision_rbc2_equal hval r v heq n) nid

/-- Port of `das_honest_commit_decision_chain` (`Das.v:2032`). -/
theorem das_honest_commit_decision_chain {st : (impl f).State}
    (hval : (impl f).sem.ValidState st) (r : ℕ) (v : ConsensusVal)
    (heq : ∀ nid, ((impl f).node st nid).decision r = .undecided ∨
      ((impl f).node st nid).decision r = .committed v ∨
      ((impl f).node st nid).decision r = .maybeCommitted v)
    (r' : ℕ) (hr : r ≤ r') (nid : ℕ) :
    ((impl f).node st nid).decision r' = .undecided ∨
      ((impl f).node st nid).decision r' = .committed v ∨
      ((impl f).node st nid).decision r' = .maybeCommitted v := by
  induction r', hr using Nat.le_induction generalizing nid with
  | base => exact heq nid
  | succ r' _ ih => exact das_honest_commit_decision_chain' hval r' v ih nid

-- The honesty hypotheses are not needed: the decisions of byzantine nodes stay undecided.
set_option linter.unusedVariables false in
/-- Port of `das_safety` (`Das.v:2053`): two honest nodes that commit, in any rounds, commit the
same value. -/
theorem das_safety {st} (hval : (Das.impl f).sem.ValidState st) {r nid v r' nid' v'}
    (h1 : nodeAssump nid = .honest) (h2 : nodeAssump nid' = .honest)
    (hc : ((Das.impl f).node st nid).decision r = .committed v)
    (hc' : ((Das.impl f).node st nid').decision r' = .committed v') : v = v' := by
  rcases le_total r r' with hr | hr
  · have := das_honest_commit_decision_chain hval r v
      (fun n => das_committed_maybecommitted hval r nid n v hc) r' hr nid'
    rw [hc'] at this
    rcases this with h | h | h <;> cases h
    rfl
  · have := das_honest_commit_decision_chain hval r' v'
      (fun n => das_committed_maybecommitted hval r' nid' n v' hc') r hr nid
    rw [hc] at this
    rcases this with h | h | h <;> cases h
    rfl

/-- If a node knows that `v` is decided, then no node makes a decision other than `committed v` or
`maybeCommitted v` in any round. -/
theorem das_sure_decision {st : (impl f).State} (hval : (impl f).sem.ValidState st) {m : ℕ}
    {v : ConsensusVal} (h : ((impl f).node st m).Sure v) (r nid : ℕ) :
    ((impl f).node st nid).decision r = .undecided ∨
      ((impl f).node st nid).decision r = .committed v ∨
      ((impl f).node st nid).decision r = .maybeCommitted v := by
  refine das_honest_commit_decision_chain hval 0 v
    (das_honest_rbc2_equal_commit_decision hval 0 v fun n hn hh => ?_) r (Nat.zero_le r) nid
  rcases hx : rbcValue st.1.2 (rbc2Id n 0) with _ | w
  · exact .inl rfl
  · have h1 := ((das_rbc2_input_inv hval 0 n w hh hx).resolve_left fun h => h.1 rfl).2
    rw [das_sure_value hval h hh h1]
    exact .inr rfl

end Chain

end Das
