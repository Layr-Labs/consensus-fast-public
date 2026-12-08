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
      (i.1 ∈ participants ∧ (i.2, p) ∈ ((impl f).rbcBroadcast i.1 ((impl f).node st i.1)).2 ∧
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
  | @rbcBroadcast m hm _ hn hr =>
    rw [hr] at h
    rcases RbcState.valueOf_broadcastAll h with h | ⟨h1, h2⟩
    · exact .inl h
    · subst h1
      exact .inr (.inl ⟨hm, h2, hn⟩)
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
  rcases step_rbc_new_value hstep hp with h0 | ⟨-, hb, hn⟩ | hb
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
      (nid ∈ participants ∧ ((impl f).node st nid).rbc2Input r = some v ∧
        ∀ n, (impl f).node st' n = (impl f).node st n) := by
  obtain ⟨p, hp, hd⟩ := rbcValue_eq_some.1 h
  rcases step_rbc_new_value hstep hp with h0 | ⟨hm, hb, hn⟩ | hb
  · exact .inl (rbcValue_eq_some.2 ⟨p, h0, hd⟩)
  · obtain ⟨r', w, ⟨ht, -⟩ | ⟨ht, hw⟩, hpw⟩ := mem_rbcBroadcast hb
    · exact (rbc1Id_tag_ne_rbc2Id (s := nid) (s' := nid) ht.symm).elim
    · have ht' : r = r' := (rbc2Id_tag_inj (s := nid) (s' := nid)).1 ht
      have hpw' : p = ConsensusValSerial.encode w := hpw
      subst ht' hpw'
      rw [ConsensusValSerial.decode_encode, Option.some.injEq] at hd
      subst hd
      exact .inr ⟨hm, hw, hn⟩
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

omit [ConsensusAssump] in
/-- The RBC2 value of an honest node comes from its TRO output, or in round `0` from its fast
choice or Bosco vote. -/
theorem das_rbc2_input_inv {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    (r nid : ℕ) (v : ConsensusVal) (hh : nodeAssump nid = .honest)
    (h : rbcValue st.1.2 (rbc2Id nid r) = some v) :
    nid ∈ participants ∧
      ((∃ out, ((impl f).node st nid).troOutputs.lookup r = some out ∧
          (r = 0 → ((impl f).node st nid).fast.boscoSent = none) ∧
          ∃ e ∈ out, e.2.1 = v ∧ ∀ e' ∈ out, e'.2.2 ≤ e.2.2) ∨
        (r = 0 ∧ (((impl f).node st nid).fast.pick = some v ∨
          ((impl f).node st nid).fast.boscoSent = some v))) := by
  induction hval with
  | init => simp [rbcValue, RbcState.valueOf, MvaImplWithRbcTro.sem, MvaImplWithRbcTro.init,
      MvaImplWithRBC.init, RbcState.init] at h
  | @step s0 s1 hv hstep ih =>
    rcases step_rbc2_new hstep hh h with h0 | ⟨hm, hin, hn⟩
    · obtain ⟨hmem, hi⟩ := ih h0
      refine ⟨hmem, ?_⟩
      rcases hi with ⟨out, h1, hnone, h2⟩ | ⟨h1, h2 | h2⟩
      · refine .inl ⟨out, step_troOutputs_mono hv hstep h1, fun hr => ?_, h2⟩
        subst hr
        exact step_boscoSent_none_of_tro0 hstep (by rw [h1]; simp) (hnone rfl)
      · exact .inr ⟨h1, .inl (step_pick_mono hstep h2)⟩
      · exact .inr ⟨h1, .inr (step_boscoSent_mono hstep h2)⟩
    · refine ⟨hm, ?_⟩
      rw [hn]
      unfold Node.rbc2Input at hin
      cases r with
      | zero =>
        simp only at hin
        cases hp : ((impl f).node s0 nid).fast.pick with
        | some w =>
          rw [hp] at hin
          cases hin
          exact .inr ⟨rfl, .inl rfl⟩
        | none =>
          rw [hp] at hin
          cases ht : ((impl f).node s0 nid).troInput 0 with
          | none => rw [ht] at hin; cases hin
          | some w =>
            rw [ht] at hin
            cases hb : ((impl f).node s0 nid).fast.boscoSent with
            | some b =>
              rw [hb] at hin
              cases hin
              exact .inr ⟨rfl, .inr rfl⟩
            | none =>
              rw [hb] at hin
              cases hin
              simp only [Node.troInput, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
              obtain ⟨out, hout, e, he, rfl⟩ := ht
              refine .inl ⟨out, hout, fun _ => rfl, e, List.mem_of_find?_eq_some he, rfl,
                fun e' he' => ?_⟩
              have := List.find?_some he
              simp only [List.all_eq_true, decide_eq_true_eq] at this
              exact this e' he'
      | succ r' =>
        simp only [Node.troInput, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hin
        obtain ⟨out, hout, e, he, rfl⟩ := hin
        refine .inl ⟨out, hout, (fun h0 => by cases h0), e, List.mem_of_find?_eq_some he, rfl,
          fun e' he' => ?_⟩
        have := List.find?_some he
        simp only [List.all_eq_true, decide_eq_true_eq] at this
        exact this e' he'

omit [ConsensusAssump] in
/-- Port of `das_tro_rbc2_input_inv` (`Das.v:1772`), for the rounds after the first one. -/
theorem das_tro_rbc2_input_inv {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    (r nid : ℕ) (v : ConsensusVal) (hr : r ≠ 0) (hh : nodeAssump nid = .honest)
    (h : rbcValue st.1.2 (rbc2Id nid r) = some v) :
    ∃ out, ((impl f).node st nid).troOutputs.lookup r = some out ∧
      ∃ e ∈ out, e.2.1 = v ∧ ∀ e' ∈ out, e'.2.2 ≤ e.2.2 := by
  obtain ⟨out, h1, -, h2⟩ := (das_rbc2_input_inv hval r nid v hh h).2.resolve_right fun h => hr h.1
  exact ⟨out, h1, h2⟩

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
    (heq : ∀ nid, nodeAssump nid = .honest →
      rbcValue st.1.2 (rbc2Id nid r) = none ∨ rbcValue st.1.2 (rbc2Id nid r) = some v)
    (nid : ℕ) :
    ((impl f).node st nid).decision r = .undecided ∨
      ((impl f).node st nid).decision r = .committed v ∨
      ((impl f).node st nid).decision r = .maybeCommitted v := by
  have hagree : ∀ x y, nodeAssump x = .honest →
      ((impl f).node st nid).rbc2Outputs.lookup (r, x) = some y → y = v := by
    intro x y hx hy
    rcases heq x hx with h | h <;> rw [das_node_rbc2_outputs_correct hval r nid x y hy] at h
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
    rw [hy, hagree x y hx1.2 hy] at hx2
    exact hx2.2.2 rfl
  · obtain ⟨x, hx1, hx2⟩ := quorum_weak_quorum_overlap honest_set_quorum
      (das_maybecommit_weak_quorum' hval r nid w hd)
    rw [honest_set_correct] at hx1
    simp only [List.mem_filter, decide_eq_true_eq] at hx2
    rw [hagree x w hx1.2 hx2.2]
    exact .inr (.inr rfl)
  · have hc := das_committed_prop hval r nid w hd
    rw [Node.commitPre_iff] at hc
    obtain ⟨x, hx1, hx2, -⟩ := quorum_overlap_exists_honest honest_set_quorum hc
    rw [honest_set_correct] at hx1
    simp only [List.mem_filter, decide_eq_true_eq] at hx2
    rw [hagree x w hx1.2 hx2.2]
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
    (das_honest_commit_decision_rbc2_equal hval r v heq) nid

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

/-- If every honest participant sent Bosco vote `v`, then any `pick = some w` equals `v`. -/
theorem das_pick_eq_of_all_bosco {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {v : ConsensusVal}
    (hall : ∀ h ∈ participants, nodeIsByz h = false → ((impl f).node st h).fast.boscoSent = some v)
    {n : ℕ} {w : ConsensusVal} (hp : ((impl f).node st n).fast.pick = some w) : w = v := by
  obtain ⟨L, hq, hL, hcase⟩ := (das_fastInv hval).pickLock n w hp
  have hno_ne : ¬ IsWeakQuorum ((L.filter fun e => decide (v ≠ e.2)).map Prod.fst) := by
    intro hwq
    obtain ⟨x, hx, hxh⟩ := weak_quorum_exists_honest hwq
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    obtain ⟨he1, he2⟩ := List.mem_filter.1 he
    simp only [decide_eq_true_eq] at he2
    have h1 := (hL e he1).2 ((node_is_byz_false e.1).2 hxh)
    have h2 := hall e.1 (hL e he1).1 ((node_is_byz_false e.1).2 hxh)
    rw [h1, Option.some.injEq] at h2
    exact he2 h2.symm
  have hlock : ¬ IsWeakQuorum ((L.filter fun e => decide (w ≠ e.2)).map Prod.fst) :=
    hcase.resolve_right fun h => hno_ne (h v)
  have hsplit : IsQuorum
      (((L.filter fun e => decide (w = e.2)).map Prod.fst) ++
       ((L.filter fun e => decide (w ≠ e.2)).map Prod.fst)) := by
    refine is_quorum_superset hq fun x hx => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    by_cases hew : w = e.2
    · exact List.mem_append_left _ (List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, decide_eq_true hew⟩, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, decide_eq_true hew⟩, rfl⟩)
  have hwq := (quorum_split_weak_quorum (f := f) _ _ hsplit).resolve_right hlock
  obtain ⟨x, hx, hxh⟩ := weak_quorum_exists_honest hwq
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  obtain ⟨he1, he2⟩ := List.mem_filter.1 he
  simp only [decide_eq_true_eq] at he2
  have h1 := (hL e he1).2 ((node_is_byz_false e.1).2 hxh)
  have h2 := hall e.1 (hL e he1).1 ((node_is_byz_false e.1).2 hxh)
  rw [h1, Option.some.injEq] at h2
  exact he2.trans h2

/-- If some node reached a unanimous Bosco fast commit for `v`, then every honest node's round-`0`
RBC2 value is either `none` or `some v`. -/
theorem das_fastCommit_rbc2_equal {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {n0 : ℕ} {v : ConsensusVal} (hfc : ((impl f).node st n0).fast.fastCommit = some v)
    (nid : ℕ) (hh : nodeAssump nid = .honest) :
    rbcValue st.1.2 (rbc2Id nid 0) = none ∨ rbcValue st.1.2 (rbc2Id nid 0) = some v := by
  rcases hx : rbcValue st.1.2 (rbc2Id nid 0) with _ | w
  · exact .inl rfl
  · right
    have hall := ((das_fastInv hval).fastCommit n0 v hfc).2.2.2
    obtain ⟨hmem, hinv⟩ := das_rbc2_input_inv hval 0 nid w hh hx
    have hnid : ((impl f).node st nid).fast.boscoSent = some v :=
      hall nid hmem ((node_is_byz_false nid).2 hh)
    rcases hinv with ⟨-, -, hnone, -⟩ | ⟨-, hp | hb⟩
    · rw [hnone rfl] at hnid; cases hnid
    · rw [das_pick_eq_of_all_bosco hval hall hp]
    · rw [hb, Option.some.injEq] at hnid; rw [hnid]

/-- A unanimous Bosco fast commit agrees with every round commit. -/
theorem das_fastCommit_decision_safety {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {n0 nid r : ℕ} {v v' : ConsensusVal}
    (hfc : ((impl f).node st n0).fast.fastCommit = some v)
    (hc : ((impl f).node st nid).decision r = .committed v') : v = v' := by
  have h0 : ∀ n, ((impl f).node st n).decision 0 = .undecided ∨
      ((impl f).node st n).decision 0 = .committed v ∨
      ((impl f).node st n).decision 0 = .maybeCommitted v :=
    das_honest_rbc2_equal_commit_decision hval 0 v (das_fastCommit_rbc2_equal hval hfc)
  have hr := das_honest_commit_decision_chain hval 0 v h0 r (Nat.zero_le r) nid
  rw [hc] at hr
  rcases hr with h | h | h <;> cases h
  rfl

/-- Two unanimous Bosco fast commits agree. -/
theorem das_fastCommit_uniq {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {n1 n2 : ℕ} {v1 v2 : ConsensusVal}
    (h1 : ((impl f).node st n1).fast.fastCommit = some v1)
    (h2 : ((impl f).node st n2).fast.fastCommit = some v2) : v1 = v2 := by
  obtain ⟨h, hh⟩ := honest_set_nonempty
  obtain ⟨hh1, hh2⟩ := (honest_set_correct h).1 hh
  have hhb := (node_is_byz_false h).2 hh2
  have e1 := ((das_fastInv hval).fastCommit n1 v1 h1).2.2.2 h hh1 hhb
  have e2 := ((das_fastInv hval).fastCommit n2 v2 h2).2.2.2 h hh1 hhb
  rw [e1, Option.some.injEq] at e2
  exact e2

/-- A node has committed `v`, either in some round or via the unanimous Bosco fast commit. -/
def Node.HasCommitted (s : Node) (v : ConsensusVal) : Prop :=
  (∃ r, s.decision r = .committed v) ∨ s.fast.fastCommit = some v

theorem das_hasCommitted_mono {st st' : (impl f).State} (hval : (impl f).sem.ValidState st)
    (hreach : (impl f).sem.Reachable st st') {nid : ℕ} {v : ConsensusVal}
    (h : ((impl f).node st nid).HasCommitted v) : ((impl f).node st' nid).HasCommitted v := by
  rcases h with ⟨r, hr⟩ | hfc
  · exact .inl ⟨r, das_committed_mono hval hreach r nid v hr⟩
  · exact .inr (reach_fastCommit_mono hreach hfc)

theorem das_hasCommitted_safety {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {nid nid' : ℕ} {v v' : ConsensusVal}
    (h1 : nodeAssump nid = .honest) (h2 : nodeAssump nid' = .honest)
    (hc : ((impl f).node st nid).HasCommitted v)
    (hc' : ((impl f).node st nid').HasCommitted v') : v = v' := by
  rcases hc with ⟨r, hr⟩ | hfc
  · rcases hc' with ⟨r', hr'⟩ | hfc'
    · exact das_safety hval h1 h2 hr hr'
    · exact (das_fastCommit_decision_safety hval hfc' hr).symm
  · rcases hc' with ⟨r', hr'⟩ | hfc'
    · exact das_fastCommit_decision_safety hval hfc hr'
    · exact das_fastCommit_uniq hval hfc hfc'

end Chain

end Das
