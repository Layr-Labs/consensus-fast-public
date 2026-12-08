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

/-- Where the candidate `v` comes from: the ballot to which the node has committed, the choice of the
node, the value of every ballot that can be decided, or a ballot cast by a weak quorum if no other ballot can be decided. If none can be decided, it can
also be the vote of the node, or its TRO output of round `0` if it has cast a blank vote. -/
def Node.CandFrom (v : ConsensusVal) (s : Node) : Prop :=
  (∃ b, s.fast.grp.state = some (some b) ∧ b.2 = v) ∨ s.fast.pick = some v ∨ s.fast.Follow v ∨
    (∃ b, b.2 = v ∧ IsWeakQuorum (s.fast.grp.casters fun c => c.same b) ∧
      ∀ c : Ballot, IsQuorum c.1 → c ≠ b → s.fast.grp.Dead c) ∨
    ((∀ c : Ballot, IsQuorum c.1 → s.fast.grp.Dead c) ∧
      (s.fast.early = some v ∨ s.fast.vote = some (some v) ∨
        (s.fast.early = none ∧ s.fast.vote = some none ∧ s.troInput 0 = some v)))

/-- Invariants of the lock. Honest nodes send their candidate and their mark, and the recorded
candidates and marks of honest nodes are theirs. A marked value is the candidate of a quorum. A locked
value is marked by the node; or there is a quorum of marks against each other value, and it is the
candidate of the node or of a weak quorum. -/
structure LockInv (st : (impl f).State) : Prop where
  candSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ q, msg.2 = 5 :: q →
    ∃ v, ((impl f).node st msg.1).fast.lock.cand = some v ∧ q = ConsensusValSerial.encode v
  candEarlySent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → (msg.2 = [15] ∨ msg.2 = [21]) →
    ∃ v, ((impl f).node st msg.1).fast.early = some v ∧
      ((impl f).node st msg.1).fast.lock.cand = some v
  candEarlyRecv : ∀ n x, x ∈ ((impl f).node st n).fast.lock.candEarlyMsgs → nodeIsByz x = false →
    ∃ v, ((impl f).node st x).fast.early = some v ∧
      ((impl f).node st x).fast.lock.cand = some v
  candBallotSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → msg.2 = [16] →
    ∃ b, ((impl f).node st msg.1).fast.grp.ballot = some b ∧
      ((impl f).node st msg.1).fast.lock.cand = some b.2
  candBallotRecv : ∀ n x, x ∈ ((impl f).node st n).fast.lock.candBallotMsgs → nodeIsByz x = false →
    ∃ b, ((impl f).node st x).fast.grp.ballot = some b ∧
      ((impl f).node st x).fast.lock.cand = some b.2
  candSelfSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → msg.2 = [20] →
    ∃ v, ((impl f).node st msg.1).proposal = some v ∧
      ((impl f).node st msg.1).fast.lock.cand = some v
  candSelfRecv : ∀ n x, x ∈ ((impl f).node st n).fast.lock.candSelfMsgs → nodeIsByz x = false →
    ∃ v, ((impl f).node st x).proposal = some v ∧
      ((impl f).node st x).fast.lock.cand = some v
  candRecv : ∀ n, ∀ e ∈ ((impl f).node st n).fast.lock.candMsgs, nodeIsByz e.1 = false →
    ((impl f).node st e.1).fast.lock.cand = some e.2
  blankSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → msg.2 = [6] →
    ((impl f).node st msg.1).fast.lock.mark = some none
  markSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ q, msg.2 = 7 :: q →
    ∃ v, ((impl f).node st msg.1).fast.lock.mark = some (some v) ∧ q = ConsensusValSerial.encode v
  markSelfSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → msg.2 = [12] →
    ∃ v, ((impl f).node st msg.1).fast.lock.cand = some v ∧
      ((impl f).node st msg.1).fast.lock.mark = some (some v)
  markSelfRecv : ∀ n x, x ∈ ((impl f).node st n).fast.lock.markSelfMsgs → nodeIsByz x = false →
    ∃ v, ((impl f).node st x).fast.lock.cand = some v ∧
      ((impl f).node st x).fast.lock.mark = some (some v)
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
theorem das_lockInv [ConsensusAssump] {st : (impl f).State} (hval : (impl f).sem.ValidState st) : LockInv st := by
  induction hval with
  | init =>
    refine ⟨fun msg hm => ?_, fun msg hm => ?_, fun n x h => ?_, fun msg hm => ?_, fun n x h => ?_,
      fun msg hm => ?_, fun n x h => ?_, fun n e h => ?_, fun msg hm => ?_, fun msg hm => ?_,
      fun msg hm => ?_, fun n x h => ?_, fun n e h => ?_, fun n v h => ?_, fun n v h => ?_,
      fun n v h => ?_⟩
    all_goals first
      | simp [MvaImplWithRbcTro.sem, MvaImplWithRbcTro.init, MvaImplWithRBC.init,
          MvaImpl.init] at hm
      | simp [node_init, Node.init] at h
  | @step st st' hv0 hstep ih =>
    have M := step_lock_mono hstep
    have F' := das_fastInv (ValidState.step hv0 hstep)
    have G' := das_groupInv (ValidState.step hv0 hstep)
    have MG := fun n => step_grp_mono hstep n fun b hb => by
      rw [((das_groupInv hv0).ballot n b hb).1]; simp
    have hpm : ∀ j v, ((impl f).node st j).proposal = some v →
        ((impl f).node st' j).proposal = some v := fun j v h => by
      rw [← das_propose_mono (.single hstep) j (by simp [h])]
      exact h
    have hcandEarlyRecv' : ∀ n x, x ∈ ((impl f).node st' n).fast.lock.candEarlyMsgs →
        nodeIsByz x = false →
        ∃ v, ((impl f).node st' x).fast.early = some v ∧
          ((impl f).node st' x).fast.lock.cand = some v := by
      intro n x h hh
      have hold : x ∈ ((impl f).node st n).fast.lock.candEarlyMsgs →
          ∃ v, ((impl f).node st' x).fast.early = some v ∧
            ((impl f).node st' x).fast.lock.cand = some v := fun h => by
        obtain ⟨v, h1, h2⟩ := ih.candEarlyRecv n x h hh
        exact ⟨v, step_early_mono hstep h1, (M _).1 _ h2⟩
      rcases step_lock hstep n with e1 | ⟨-, ⟨-, e1⟩ | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · have hce : ((((impl f).node st n).fast.lock.send
            (((impl f).node st n).fastSend n).1.candInput
            (((impl f).node st n).troOutputs.lookup 0).isSome).1).candEarlyMsgs =
            ((impl f).node st n).fast.lock.candEarlyMsgs := by
          unfold Lock.send; dsimp only; rw [Lock.close_fields, Lock.sendMark_fields, Lock.sendCand_fields]
        rw [e1, hce] at h; exact hold h
      · rw [e1] at h
        rcases (Node.handleMsg_lock msg _).2.2.2.2.2.2.2.2.2.2.2.1 x h with h | hq | hq
        · exact hold h
        · obtain ⟨v, h1, h2⟩ := ih.candEarlySent msg hm (by simpa [hq] using hh) (.inl (by simp [hq]))
          have h1' := step_early_mono hstep h1
          have h2' := (M _).1 _ h2
          exact ⟨v, by simpa [hq] using h1', by simpa [hq] using h2'⟩
        · obtain ⟨v, h1, h2⟩ := ih.candEarlySent msg hm (by simpa [hq] using hh) (.inr (by simp [hq]))
          have h1' := step_early_mono hstep h1
          have h2' := (M _).1 _ h2
          exact ⟨v, by simpa [hq] using h1', by simpa [hq] using h2'⟩
    have hcandBallotRecv' : ∀ n x, x ∈ ((impl f).node st' n).fast.lock.candBallotMsgs →
        nodeIsByz x = false →
        ∃ b, ((impl f).node st' x).fast.grp.ballot = some b ∧
          ((impl f).node st' x).fast.lock.cand = some b.2 := by
      intro n x h hh
      have hold : x ∈ ((impl f).node st n).fast.lock.candBallotMsgs →
          ∃ b, ((impl f).node st' x).fast.grp.ballot = some b ∧
            ((impl f).node st' x).fast.lock.cand = some b.2 := fun h => by
        obtain ⟨b, h1, h2⟩ := ih.candBallotRecv n x h hh
        exact ⟨b, (MG _).1 _ h1, (M _).1 _ h2⟩
      rcases step_lock hstep n with e1 | ⟨-, ⟨-, e1⟩ | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · have hcb : ((((impl f).node st n).fast.lock.send
            (((impl f).node st n).fastSend n).1.candInput
            (((impl f).node st n).troOutputs.lookup 0).isSome).1).candBallotMsgs =
            ((impl f).node st n).fast.lock.candBallotMsgs := by
          unfold Lock.send; dsimp only; rw [Lock.close_fields, Lock.sendMark_fields, Lock.sendCand_fields]
        rw [e1, hcb] at h; exact hold h
      · rw [e1] at h
        rcases (Node.handleMsg_lock msg _).2.2.2.2.2.2.2.2.2.2.2.2.1 x h with h | hq
        · exact hold h
        · obtain ⟨b, h1, h2⟩ := ih.candBallotSent msg hm (by simpa [hq] using hh) (by simp [hq])
          have h1' := (MG _).1 _ h1
          have h2' := (M _).1 _ h2
          exact ⟨b, by simpa [hq] using h1', by simpa [hq] using h2'⟩
    have hcandSelfRecv' : ∀ n x, x ∈ ((impl f).node st' n).fast.lock.candSelfMsgs →
        nodeIsByz x = false →
        ∃ v, ((impl f).node st' x).proposal = some v ∧
          ((impl f).node st' x).fast.lock.cand = some v := by
      intro n x h hh
      have hold : x ∈ ((impl f).node st n).fast.lock.candSelfMsgs →
          ∃ v, ((impl f).node st' x).proposal = some v ∧
            ((impl f).node st' x).fast.lock.cand = some v := fun h => by
        obtain ⟨v, h1, h2⟩ := ih.candSelfRecv n x h hh
        exact ⟨v, hpm _ _ h1, (M _).1 _ h2⟩
      rcases step_lock hstep n with e1 | ⟨-, ⟨-, e1⟩ | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · have hcs : ((((impl f).node st n).fast.lock.send
            (((impl f).node st n).fastSend n).1.candInput
            (((impl f).node st n).troOutputs.lookup 0).isSome).1).candSelfMsgs =
            ((impl f).node st n).fast.lock.candSelfMsgs := by
          unfold Lock.send; dsimp only; rw [Lock.close_fields, Lock.sendMark_fields, Lock.sendCand_fields]
        rw [e1, hcs] at h; exact hold h
      · rw [e1] at h
        rcases (Node.handleMsg_lock msg _).2.2.2.2.2.2.2.2.2.2.2.2.2.1 x h with h | hq
        · exact hold h
        · obtain ⟨v, h1, h2⟩ := ih.candSelfSent msg hm (by simpa [hq] using hh) (by simp [hq])
          have h1' := hpm _ _ h1
          have h2' := (M _).1 _ h2
          exact ⟨v, by simpa [hq] using h1', by simpa [hq] using h2'⟩
    have hcandRecv' : ∀ n, ∀ e ∈ ((impl f).node st' n).fast.lock.candMsgs,
        nodeIsByz e.1 = false → ((impl f).node st' e.1).fast.lock.cand = some e.2 := by
      intro n e h hh
      have hold : e ∈ ((impl f).node st n).fast.lock.candMsgs →
          ((impl f).node st' e.1).fast.lock.cand = some e.2 := fun h =>
        (M _).1 _ (ih.candRecv n e h hh)
      rcases step_lock hstep n with e1 | ⟨-, ⟨-, e1⟩ | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · rw [e1, (Lock.send_fields _ _ _).1] at h; exact hold h
      · rw [e1] at h
        rcases (Node.handleMsg_lock msg _).2.2.2.2.2.2.2.2.2.1 e h with
            h | ⟨q, hq, hd⟩ | ⟨hsrc, hce, hev⟩ | ⟨hsrc, hcs, hin⟩ | ⟨hsrc, hcm | hcb, b, hbm, hb2⟩
        · exact hold h
        · have hfst : msg.1 = e.1 := congrArg Prod.fst hq
          have hsnd : msg.2 = 5 :: q := congrArg Prod.snd hq
          obtain ⟨v, h3, rfl⟩ := ih.candSent msg hm (hfst.symm ▸ hh) q hsnd
          rw [ConsensusValSerial.decode_encode] at hd
          rw [← hd, ← hfst]
          exact (M _).1 _ h3
        · rw [← e1] at hce hev
          have hhh : nodeIsByz msg.1 = false := hsrc ▸ hh
          obtain ⟨u, hu1, hu2⟩ := hcandEarlyRecv' n msg.1 hce hhh
          have hu3 := F'.earlyRecv n (msg.1, e.2) hev hhh
          have heq : e.2 = u := Option.some.inj (hu3.symm.trans hu1)
          rw [hsrc, heq]
          exact hu2
        · rw [← e1] at hcs hin
          have hhh : nodeIsByz msg.1 = false := hsrc ▸ hh
          obtain ⟨u, hu1, hu2⟩ := hcandSelfRecv' n msg.1 hcs hhh
          have hu3 := F'.recv n (msg.1, e.2) hin hhh
          have heq : e.2 = u := Option.some.inj (hu3.symm.trans hu1)
          rw [hsrc, heq]
          exact hu2
        · rw [← e1] at hcm hbm
          have hhh : nodeIsByz msg.1 = false := hsrc ▸ hh
          obtain ⟨c, hst, hlc⟩ := G'.confirmRecv n msg.1 hcm hhh
          have hbal1 := (G'.commit msg.1 c hst).2.1
          have hbal2 := G'.castRecv n (msg.1, b) hbm hhh
          have heq : b = c := Option.some.inj (hbal2.symm.trans hbal1)
          rw [hsrc, ← hb2, heq]
          exact hlc
        · rw [← e1] at hcb hbm
          have hhh : nodeIsByz msg.1 = false := hsrc ▸ hh
          obtain ⟨c, hbal1, hlc⟩ := hcandBallotRecv' n msg.1 hcb hhh
          have hbal2 := G'.castRecv n (msg.1, b) hbm hhh
          have heq : b = c := Option.some.inj (hbal2.symm.trans hbal1)
          rw [hsrc, ← hb2, heq]
          exact hlc
    have hmarkSelfSent' : ∀ msg ∈ st'.1.1.sent, nodeIsByz msg.1 = false → msg.2 = [12] →
        ∃ v, ((impl f).node st' msg.1).fast.lock.cand = some v ∧
          ((impl f).node st' msg.1).fast.lock.mark = some (some v) := by
      intro msg hm hh hq
      rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ |
          ⟨v, hc, hm', he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, -, -, he⟩ | ⟨b, -, -, he⟩ | ⟨v, -, -, he⟩ |
          ⟨b, -, -, he⟩ | ⟨b, m, -, -, -, -, -, he⟩ | ⟨b, m, -, -, -, -, -, he⟩ |
          ⟨o, -, he⟩ | ⟨b, -, -, he⟩
      · obtain ⟨v, h1, h2⟩ := ih.markSelfSent msg hm hh hq
        exact ⟨v, (M _).1 _ h1, (M _).2.1 _ h2⟩
      · rw [hh] at hb; cases hb
      · rw [hq] at he; simp [encodeActivated] at he
      · rw [hq] at he; simp [encodeInput] at he
      · rw [hq] at he; simp [encodeFlush] at he
      · rw [hq] at he; cases o <;> simp [encodeVote] at he
      · rw [hq] at he; simp [encodeEarly] at he
      · rw [hq] at he; simp [encodeEarlySelf] at he
      · rw [hq] at he; simp [encodeVoteEarly] at he
      · rw [hq] at he; simp [encodeCand] at he
      · rw [hq] at he; cases o <;> simp [encodeMark] at he
      · exact ⟨v, hc, hm'⟩
      · rw [hq] at he; simp [encodeCandEarly] at he
      · rw [hq] at he; simp [encodeDecEarly] at he
      · rw [hq] at he; simp [encodeCandBallot] at he
      · rw [hq] at he; simp [encodeCandSelf] at he
      · exact absurd (hq ▸ he).symm (encodeCast_ne_head_lt26 _ 12 [] (by decide) (by decide))
      · exact absurd (hq ▸ he).symm (encodeCastEarly_ne_head_lt26 _ 12 [] (by decide) (by decide))
      · exact absurd (hq ▸ he).symm (encodeCastSelf_ne_head_lt26 _ 12 [] (by decide))
      · rw [hq] at he; cases o <;> simp [encodeState] at he
      · rw [hq] at he; simp [encodeStateConfirm] at he
    have hmarkSelfRecv' : ∀ n x, x ∈ ((impl f).node st' n).fast.lock.markSelfMsgs →
        nodeIsByz x = false →
        ∃ v, ((impl f).node st' x).fast.lock.cand = some v ∧
          ((impl f).node st' x).fast.lock.mark = some (some v) := by
      intro n x h hh
      have hold : x ∈ ((impl f).node st n).fast.lock.markSelfMsgs →
          ∃ v, ((impl f).node st' x).fast.lock.cand = some v ∧
            ((impl f).node st' x).fast.lock.mark = some (some v) := fun h => by
        obtain ⟨v, h1, h2⟩ := ih.markSelfRecv n x h hh
        exact ⟨v, (M _).1 _ h1, (M _).2.1 _ h2⟩
      rcases step_lock hstep n with e1 | ⟨-, ⟨-, e1⟩ | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · have hms : ((((impl f).node st n).fast.lock.send
            (((impl f).node st n).fastSend n).1.candInput
            (((impl f).node st n).troOutputs.lookup 0).isSome).1).markSelfMsgs =
            ((impl f).node st n).fast.lock.markSelfMsgs := by
          unfold Lock.send; dsimp only; rw [Lock.close_fields, Lock.sendMark_fields, Lock.sendCand_fields]
        rw [e1, hms] at h; exact hold h
      · rw [e1] at h
        rcases (Node.handleMsg_lock msg _).2.2.2.2.2.2.2.2.2.2.1 x h with h | hq
        · exact hold h
        · obtain ⟨v, h1, h2⟩ := ih.markSelfSent msg hm (by simpa [hq] using hh) (by simp [hq])
          have h1' := (M _).1 _ h1
          have h2' := (M _).2.1 _ h2
          exact ⟨v, by simpa [hq] using h1', by simpa [hq] using h2'⟩
    refine ⟨fun msg hm hh q hq => ?_, fun msg hm hh hq => ?_, hcandEarlyRecv',
      fun msg hm hh hq => ?_, hcandBallotRecv', fun msg hm hh hq => ?_, hcandSelfRecv',
      hcandRecv', fun msg hm hh hq => ?_, fun msg hm hh q hq => ?_, hmarkSelfSent', hmarkSelfRecv',
      fun n e h hh => ?_, fun n v h => ?_, fun n v h => ?_, fun n v h => ?_⟩
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, hv, he⟩ | ⟨o, -, he⟩ |
          ⟨v, -, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, -, -, he⟩ | ⟨b, -, -, he⟩ | ⟨v, -, -, he⟩ |
          ⟨b, -, -, he⟩ | ⟨b, m, -, -, -, -, -, he⟩ | ⟨b, m, -, -, -, -, -, he⟩ |
          ⟨o, -, he⟩ | ⟨b, -, -, he⟩
      · obtain ⟨v, h1, h2⟩ := ih.candSent msg hm hh q hq
        exact ⟨v, (M _).1 _ h1, h2⟩
      · rw [hh] at hb; cases hb
      · rw [hq] at he; simp [encodeActivated] at he
      · rw [hq] at he; simp [encodeInput] at he
      · rw [hq] at he; simp [encodeFlush] at he
      · rw [hq] at he; cases o <;> simp [encodeVote] at he
      · rw [hq] at he; simp [encodeEarly] at he
      · rw [hq] at he; simp [encodeEarlySelf] at he
      · rw [hq] at he; simp [encodeVoteEarly] at he
      · rw [hq] at he
        simp only [encodeCand, List.cons.injEq, true_and] at he
        exact ⟨v, hv, he⟩
      · rw [hq] at he; cases o <;> simp [encodeMark] at he
      · rw [hq] at he; simp [encodeMarkSelf] at he
      · rw [hq] at he; simp [encodeCandEarly] at he
      · rw [hq] at he; simp [encodeDecEarly] at he
      · rw [hq] at he; simp [encodeCandBallot] at he
      · rw [hq] at he; simp [encodeCandSelf] at he
      · exact absurd (hq ▸ he).symm (encodeCast_ne_head_lt26 _ 5 q (by decide) (by decide))
      · exact absurd (hq ▸ he).symm (encodeCastEarly_ne_head_lt26 _ 5 q (by decide) (by decide))
      · exact absurd (hq ▸ he).symm (encodeCastSelf_ne_head_lt26 _ 5 q (by decide))
      · rw [hq] at he; cases o <;> simp [encodeState] at he
      · rw [hq] at he; simp [encodeStateConfirm] at he
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ |
          ⟨v, -, -, he⟩ | ⟨v, hev, hc, he⟩ | ⟨v, hev, -, hc, he⟩ | ⟨b, -, -, he⟩ | ⟨v, -, -, he⟩ |
          ⟨b, -, -, he⟩ | ⟨b, m, -, -, -, -, -, he⟩ | ⟨b, m, -, -, -, -, -, he⟩ |
          ⟨o, -, he⟩ | ⟨b, -, -, he⟩
      · obtain ⟨v, h1, h2⟩ := ih.candEarlySent msg hm hh hq
        exact ⟨v, step_early_mono hstep h1, (M _).1 _ h2⟩
      · rw [hh] at hb; cases hb
      · rcases hq with hq | hq <;> (rw [hq] at he; simp [encodeActivated] at he)
      · rcases hq with hq | hq <;> (rw [hq] at he; simp [encodeInput] at he)
      · rcases hq with hq | hq <;> (rw [hq] at he; simp [encodeFlush] at he)
      · rcases hq with hq | hq <;> (rw [hq] at he; cases o <;> simp [encodeVote] at he)
      · rcases hq with hq | hq <;> (rw [hq] at he; simp [encodeEarly] at he)
      · rcases hq with hq | hq <;> (rw [hq] at he; simp [encodeEarlySelf] at he)
      · rcases hq with hq | hq <;> (rw [hq] at he; simp [encodeVoteEarly] at he)
      · rcases hq with hq | hq <;> (rw [hq] at he; simp [encodeCand] at he)
      · rcases hq with hq | hq <;> (rw [hq] at he; cases o <;> simp [encodeMark] at he)
      · rcases hq with hq | hq <;> (rw [hq] at he; simp [encodeMarkSelf] at he)
      · exact ⟨v, hev, hc⟩
      · exact ⟨v, hev, hc⟩
      · rcases hq with hq | hq <;> (rw [hq] at he; simp [encodeCandBallot] at he)
      · rcases hq with hq | hq <;> (rw [hq] at he; simp [encodeCandSelf] at he)
      · rcases hq with hq | hq
        · exact absurd (hq ▸ he).symm (encodeCast_ne_head_lt26 _ 15 [] (by decide) (by decide))
        · exact absurd (hq ▸ he).symm (encodeCast_ne_head_lt26 _ 21 [] (by decide) (by decide))
      · rcases hq with hq | hq
        · exact absurd (hq ▸ he).symm (encodeCastEarly_ne_head_lt26 _ 15 [] (by decide) (by decide))
        · exact absurd (hq ▸ he).symm (encodeCastEarly_ne_head_lt26 _ 21 [] (by decide) (by decide))
      · rcases hq with hq | hq
        · exact absurd (hq ▸ he).symm (encodeCastSelf_ne_head_lt26 _ 15 [] (by decide))
        · exact absurd (hq ▸ he).symm (encodeCastSelf_ne_head_lt26 _ 21 [] (by decide))
      · rcases hq with hq | hq <;> (rw [hq] at he; cases o <;> simp [encodeState] at he)
      · rcases hq with hq | hq <;> (rw [hq] at he; simp [encodeStateConfirm] at he)
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ |
          ⟨v, -, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, -, -, he⟩ | ⟨b, hb', hc, he⟩ | ⟨v, -, -, he⟩ |
          ⟨b, -, -, he⟩ | ⟨b, m, -, -, -, -, -, he⟩ | ⟨b, m, -, -, -, -, -, he⟩ |
          ⟨o, -, he⟩ | ⟨b, -, -, he⟩
      · obtain ⟨b, h1, h2⟩ := ih.candBallotSent msg hm hh hq
        exact ⟨b, (MG _).1 _ h1, (M _).1 _ h2⟩
      · rw [hh] at hb; cases hb
      · rw [hq] at he; simp [encodeActivated] at he
      · rw [hq] at he; simp [encodeInput] at he
      · rw [hq] at he; simp [encodeFlush] at he
      · rw [hq] at he; cases o <;> simp [encodeVote] at he
      · rw [hq] at he; simp [encodeEarly] at he
      · rw [hq] at he; simp [encodeEarlySelf] at he
      · rw [hq] at he; simp [encodeVoteEarly] at he
      · rw [hq] at he; simp [encodeCand] at he
      · rw [hq] at he; cases o <;> simp [encodeMark] at he
      · rw [hq] at he; simp [encodeMarkSelf] at he
      · rw [hq] at he; simp [encodeCandEarly] at he
      · rw [hq] at he; simp [encodeDecEarly] at he
      · exact ⟨b, hb', hc⟩
      · rw [hq] at he; simp [encodeCandSelf] at he
      · exact absurd (hq ▸ he).symm (encodeCast_ne_head_lt26 _ 16 [] (by decide) (by decide))
      · exact absurd (hq ▸ he).symm (encodeCastEarly_ne_head_lt26 _ 16 [] (by decide) (by decide))
      · exact absurd (hq ▸ he).symm (encodeCastSelf_ne_head_lt26 _ 16 [] (by decide))
      · rw [hq] at he; cases o <;> simp [encodeState] at he
      · rw [hq] at he; simp [encodeStateConfirm] at he
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, -, he⟩ |
          ⟨v, -, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, -, -, he⟩ | ⟨b, -, -, he⟩ | ⟨v, hpr, hc, he⟩ |
          ⟨b, -, -, he⟩ | ⟨b, m, -, -, -, -, -, he⟩ | ⟨b, m, -, -, -, -, -, he⟩ |
          ⟨o, -, he⟩ | ⟨b, -, -, he⟩
      · obtain ⟨v, h1, h2⟩ := ih.candSelfSent msg hm hh hq
        exact ⟨v, hpm _ _ h1, (M _).1 _ h2⟩
      · rw [hh] at hb; cases hb
      · rw [hq] at he; simp [encodeActivated] at he
      · rw [hq] at he; simp [encodeInput] at he
      · rw [hq] at he; simp [encodeFlush] at he
      · rw [hq] at he; cases o <;> simp [encodeVote] at he
      · rw [hq] at he; simp [encodeEarly] at he
      · rw [hq] at he; simp [encodeEarlySelf] at he
      · rw [hq] at he; simp [encodeVoteEarly] at he
      · rw [hq] at he; simp [encodeCand] at he
      · rw [hq] at he; cases o <;> simp [encodeMark] at he
      · rw [hq] at he; simp [encodeMarkSelf] at he
      · rw [hq] at he; simp [encodeCandEarly] at he
      · rw [hq] at he; simp [encodeDecEarly] at he
      · rw [hq] at he; simp [encodeCandBallot] at he
      · exact ⟨v, hpm _ _ hpr, hc⟩
      · exact absurd (hq ▸ he).symm (encodeCast_ne_head_lt26 _ 20 [] (by decide) (by decide))
      · exact absurd (hq ▸ he).symm (encodeCastEarly_ne_head_lt26 _ 20 [] (by decide) (by decide))
      · exact absurd (hq ▸ he).symm (encodeCastSelf_ne_head_lt26 _ 20 [] (by decide))
      · rw [hq] at he; cases o <;> simp [encodeState] at he
      · rw [hq] at he; simp [encodeStateConfirm] at he
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, ho, he⟩ |
          ⟨v, -, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, -, -, he⟩ | ⟨b, -, -, he⟩ | ⟨v, -, -, he⟩ |
          ⟨b, -, -, he⟩ | ⟨b, m, -, -, -, -, -, he⟩ | ⟨b, m, -, -, -, -, -, he⟩ |
          ⟨o, -, he⟩ | ⟨b, -, -, he⟩
      · exact (M _).2.1 _ (ih.blankSent msg hm hh hq)
      · rw [hh] at hb; cases hb
      · rw [hq] at he; simp [encodeActivated] at he
      · rw [hq] at he; simp [encodeInput] at he
      · rw [hq] at he; simp [encodeFlush] at he
      · rw [hq] at he; cases o <;> simp [encodeVote] at he
      · rw [hq] at he; simp [encodeEarly] at he
      · rw [hq] at he; simp [encodeEarlySelf] at he
      · rw [hq] at he; simp [encodeVoteEarly] at he
      · rw [hq] at he; simp [encodeCand] at he
      · rw [hq] at he
        cases o with
        | none => exact ho
        | some v => simp [encodeMark] at he
      · rw [hq] at he; simp [encodeMarkSelf] at he
      · rw [hq] at he; simp [encodeCandEarly] at he
      · rw [hq] at he; simp [encodeDecEarly] at he
      · rw [hq] at he; simp [encodeCandBallot] at he
      · rw [hq] at he; simp [encodeCandSelf] at he
      · exact absurd (hq ▸ he).symm (encodeCast_ne_head_lt26 _ 6 [] (by decide) (by decide))
      · exact absurd (hq ▸ he).symm (encodeCastEarly_ne_head_lt26 _ 6 [] (by decide) (by decide))
      · exact absurd (hq ▸ he).symm (encodeCastSelf_ne_head_lt26 _ 6 [] (by decide))
      · rw [hq] at he; cases o <;> simp [encodeState] at he
      · rw [hq] at he; simp [encodeStateConfirm] at he
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨o, ho, he⟩ |
          ⟨v, -, -, he⟩ | ⟨v, -, -, he⟩ | ⟨v, -, -, -, he⟩ | ⟨b, -, -, he⟩ | ⟨v, -, -, he⟩ |
          ⟨b, -, -, he⟩ | ⟨b, m, -, -, -, -, -, he⟩ | ⟨b, m, -, -, -, -, -, he⟩ |
          ⟨o, -, he⟩ | ⟨b, -, -, he⟩
      · obtain ⟨v, h1, h2⟩ := ih.markSent msg hm hh q hq
        exact ⟨v, (M _).2.1 _ h1, h2⟩
      · rw [hh] at hb; cases hb
      · rw [hq] at he; simp [encodeActivated] at he
      · rw [hq] at he; simp [encodeInput] at he
      · rw [hq] at he; simp [encodeFlush] at he
      · rw [hq] at he; cases o <;> simp [encodeVote] at he
      · rw [hq] at he; simp [encodeEarly] at he
      · rw [hq] at he; simp [encodeEarlySelf] at he
      · rw [hq] at he; simp [encodeVoteEarly] at he
      · rw [hq] at he; simp [encodeCand] at he
      · rw [hq] at he
        cases o with
        | none => simp [encodeMark] at he
        | some v =>
          simp only [encodeMark, List.cons.injEq, true_and] at he
          exact ⟨v, ho, he⟩
      · rw [hq] at he; simp [encodeMarkSelf] at he
      · rw [hq] at he; simp [encodeCandEarly] at he
      · rw [hq] at he; simp [encodeDecEarly] at he
      · rw [hq] at he; simp [encodeCandBallot] at he
      · rw [hq] at he; simp [encodeCandSelf] at he
      · exact absurd (hq ▸ he).symm (encodeCast_ne_head_lt26 _ 7 q (by decide) (by decide))
      · exact absurd (hq ▸ he).symm (encodeCastEarly_ne_head_lt26 _ 7 q (by decide) (by decide))
      · exact absurd (hq ▸ he).symm (encodeCastSelf_ne_head_lt26 _ 7 q (by decide))
      · rw [hq] at he; cases o <;> simp [encodeState] at he
      · rw [hq] at he; simp [encodeStateConfirm] at he
    · have hold : e ∈ ((impl f).node st n).fast.lock.markMsgs →
          ((impl f).node st' e.1).fast.lock.mark = some e.2 := fun h =>
        (M _).2.1 _ (ih.markRecv n e h hh)
      rcases step_lock hstep n with e1 | ⟨-, ⟨-, e1⟩ | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · rw [e1, (Lock.send_fields _ _ _).2.1] at h; exact hold h
      · rw [e1] at h
        rcases (Node.handleMsg_lock msg _).2.2.2.2.2.2.2.2.2.2.2.2.2.2 e h with
            h | ⟨hq, hd⟩ | ⟨q, v, hq, hd, hv⟩ | ⟨hsrc, hms, w, hcm, he2⟩
        · exact hold h
        · have hfst : msg.1 = e.1 := congrArg Prod.fst hq
          have hsnd : msg.2 = [6] := congrArg Prod.snd hq
          rw [hd, ← hfst]
          exact (M _).2.1 _ (ih.blankSent msg hm (hfst.symm ▸ hh) hsnd)
        · have hfst : msg.1 = e.1 := congrArg Prod.fst hq
          have hsnd : msg.2 = 7 :: q := congrArg Prod.snd hq
          obtain ⟨w, h3, rfl⟩ := ih.markSent msg hm (hfst.symm ▸ hh) q hsnd
          rw [ConsensusValSerial.decode_encode] at hd
          rw [hv, ← hd, ← hfst]
          exact (M _).2.1 _ h3
        · rw [← e1] at hms hcm
          have hhh : nodeIsByz msg.1 = false := hsrc ▸ hh
          obtain ⟨v, hcand, hmark⟩ := hmarkSelfRecv' n msg.1 hms hhh
          have hc2 := hcandRecv' n (msg.1, w) hcm hhh
          have heq : w = v := Option.some.inj (hc2.symm.trans hcand)
          rw [hsrc, he2, heq]
          exact hmark
    · have htro : ∀ {x}, ((impl f).node st n).troInput 0 = some x →
          ((impl f).node st' n).troInput 0 = some x := fun {x} hx => by
        unfold Node.troInput at hx ⊢
        obtain ⟨out, ho, hx⟩ := Option.bind_eq_some_iff.1 hx
        rw [step_troOutputs_mono hv0 hstep ho]
        exact hx
      have M' := step_grp_mono hstep n fun b hb => by
        rw [((das_groupInv hv0).ballot n b hb).1]
        simp
      have hearlyNone : ((impl f).node st n).fast.early = none →
          ((impl f).node st n).fast.vote = some none →
          ((impl f).node st' n).fast.early = none := fun he hv => by
        by_contra hne
        obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 hne
        rcases step_fast hstep n with e1 | ⟨-, e1 | ⟨msg, -, e1⟩⟩
        · rw [e1, he] at hu; cases hu
        · rw [e1] at hu
          rcases Node.fastSend_early hu with h1 | ⟨-, hv0, -⟩
          · rw [he] at h1; cases h1
          · rw [hv] at hv0; cases hv0
        · rw [e1, (Node.handleMsg_fast _ _).2.2.2.1, he] at hu; cases hu
      have hold : ((impl f).node st n).fast.lock.cand = some v →
          n ∈ participants ∧ ((impl f).node st' n).CandFrom v := fun h => by
        refine ⟨(ih.cand n v h).1, ?_⟩
        rcases (ih.cand n v h).2 with ⟨b, h1, h2⟩ | h | h | ⟨b, h1, h2, h3⟩ | ⟨h1, h2⟩
        · exact .inl ⟨b, M'.2.1 _ h1, h2⟩
        · exact .inr (.inl (step_pick_mono hstep h))
        · exact .inr (.inr (.inl (h.mono (step_earlyMsgs_mono hstep n) (step_voteMsgs_mono hstep n)
            M'.2.2.1 M'.1)))
        · exact .inr (.inr (.inr (.inl ⟨b, h1, is_weak_quorum_superset h2 (Group.casters_mono M'.2.2.1 _),
            fun c hc hne => (h3 c hc hne).mono M'.2.2.2.1⟩)))
        · exact .inr (.inr (.inr (.inr ⟨fun c hc => (h1 c hc).mono M'.2.2.2.1,
            h2.imp (step_early_mono hstep) (Or.imp (step_vote_mono hstep) fun h =>
              ⟨hearlyNone h.1 h.2.1, step_vote_mono hstep h.2.1, htro h.2.2⟩)⟩)))
      rcases step_lock hstep n with e1 | ⟨hn, ⟨e0, e1⟩ | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · rw [e1] at h
        rcases Lock.send_cand h with h | ⟨-, h⟩
        · exact hold h
        · refine ⟨hn, ?_⟩
          unfold Node.CandFrom
          rw [e0]
          rcases Node.candInput_spec (f := f) h with h | h | h | h | ⟨h0, h | h | ⟨h1, h2, h3⟩⟩
          · exact .inl h
          · exact .inr (.inl h)
          · exact .inr (.inr (.inl h))
          · exact .inr (.inr (.inr (.inl h)))
          · exact .inr (.inr (.inr (.inr ⟨h0, .inl h⟩)))
          · exact .inr (.inr (.inr (.inr ⟨h0, .inr (.inl h)⟩)))
          · have h3' : ((impl f).node st n).troInput 0 = some v := h3
            refine .inr (.inr (.inr (.inr ⟨h0, .inr (.inr ⟨h1, ?_, htro h3'⟩)⟩)))
            have h4 : (((impl f).node st n).troOutputs.lookup 0).isSome = true := by
              unfold Node.troInput at h3'
              obtain ⟨out, ho, -⟩ := Option.bind_eq_some_iff.1 h3'
              rw [ho]
              rfl
            obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 (Node.fastSend_vote_tro (nid := n) h4).1
            cases o with
            | none => exact ho
            | some w => exact absurd ho (h2 w)
      · rw [e1, (Node.handleMsg_lock msg _).1] at h; exact hold h
    · have hold : IsQuorum (((impl f).node st n).fast.lock.For v) →
          IsQuorum (((impl f).node st' n).fast.lock.For v) := fun h =>
        is_quorum_superset h (Lock.cands_mono (M n).2.2.2.1 _)
      rcases step_lock hstep n with e1 | ⟨hn, ⟨-, e1⟩ | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold (ih.mark n v h)
      · rw [e1] at h
        rcases Lock.send_mark h with h | h
        · exact hold (ih.mark n v h)
        · exact hold h
      · rw [e1, (Node.handleMsg_lock msg _).2.1] at h; exact hold (ih.mark n v h)
    · have hold : ((impl f).node st n).fast.lock.value = some v →
          ((impl f).node st' n).fast.lock.mark = some (some v) ∨
            ((((impl f).node st' n).fast.lock.cand = some v ∨
              IsWeakQuorum (((impl f).node st' n).fast.lock.For v)) ∧
            ∀ w, w ≠ v → IsQuorum (((impl f).node st' n).fast.lock.Against w)) := fun h =>
        (ih.value n v h).imp ((M n).2.1 _) fun h =>
          ⟨h.1.imp ((M n).1 _) fun h => is_weak_quorum_superset h (Lock.cands_mono (M n).2.2.2.1 _),
            fun w hw => is_quorum_superset (h.2 w hw) (Lock.marks_mono (M n).2.2.2.2.1 _)⟩
      rcases step_lock hstep n with e1 | ⟨hn, ⟨-, e1⟩ | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h; exact hold h
      · rw [e1] at h
        rcases Lock.send_value h with h | h
        · exact hold h
        · rw [e1]
          exact Lock.choice_spec h
      · rw [e1, (Node.handleMsg_lock msg _).2.2.1] at h; exact hold h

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

/-- The node knows that `v` is decided: it knows early votes or ordinary votes for `v` from all
participants, a ballot for `v` to which all members have committed, or it knows it from the lock. -/
def Node.Sure (v : ConsensusVal) (s : Node) : Prop :=
  (∀ n ∈ participants, (n, v) ∈ s.fast.earlyMsgs) ∨
    (∀ n ∈ participants, (n, some v) ∈ s.fast.voteMsgs) ∨
    (∃ b, b.2 = v ∧ s.fast.grp.Decided b) ∨ s.fast.lock.Sure v

theorem _root_.Das.Fast.decidedEarlyFwd_spec {F : Fast} {v : ConsensusVal}
    (h : F.decidedEarlyFwd = some v) :
    IsWeakQuorum (participants.filter fun n =>
      inNats n F.decEarlyMsgs && F.earlyMsgs.any fun m => decide (m.1 = n) && isVoteFor v (some m.2)) := by
  have h1 := List.find?_some h
  rwa [isWeakQuorumB_eq, decide_eq_true_iff] at h1

/-- If an honest node's `fast.decided` returns `v`, then some honest node is `Sure v`. -/
theorem das_sure_of_decided {st : (impl f).State} (hval : (impl f).sem.ValidState st) {n : ℕ}
    {v : ConsensusVal} (hh : nodeAssump n = .honest)
    (h : ((impl f).node st n).fast.decided = some v) :
    ∃ k, nodeAssump k = .honest ∧ ((impl f).node st k).Sure v := by
  unfold Fast.decided at h
  rcases heu : ((impl f).node st n).fast.earlyUnanimous with _ | w
  · rw [heu] at h
    change (((impl f).node st n).fast.decidedEarlyFwd <|>
      (((impl f).node st n).fast.unanimous <|>
        (((impl f).node st n).fast.grp.decided.map Prod.snd <|>
          (((impl f).node st n).fast.lock.unanimous <|>
            ((impl f).node st n).fast.lock.decided)))) = some v at h
    rcases hdef : ((impl f).node st n).fast.decidedEarlyFwd with _ | w
    · rw [hdef] at h
      change (((impl f).node st n).fast.unanimous <|>
        (((impl f).node st n).fast.grp.decided.map Prod.snd <|>
          (((impl f).node st n).fast.lock.unanimous <|>
            ((impl f).node st n).fast.lock.decided))) = some v at h
      rcases hu : ((impl f).node st n).fast.unanimous with _ | w
      · rw [hu] at h
        change (((impl f).node st n).fast.grp.decided.map Prod.snd <|>
          (((impl f).node st n).fast.lock.unanimous <|>
            ((impl f).node st n).fast.lock.decided)) = some v at h
        rcases hg : ((impl f).node st n).fast.grp.decided with _ | b
        · rw [hg] at h
          change (((impl f).node st n).fast.lock.unanimous <|>
            ((impl f).node st n).fast.lock.decided) = some v at h
          rcases hl : ((impl f).node st n).fast.lock.unanimous with _ | w
          · rw [hl] at h
            exact ⟨n, hh, .inr (.inr (.inr (.inr (Lock.decided_spec h))))⟩
          · rw [hl] at h
            cases h
            exact ⟨n, hh, .inr (.inr (.inr (.inl (Lock.unanimous_spec hl))))⟩
        · rw [hg] at h
          cases h
          exact ⟨n, hh, .inr (.inr (.inl ⟨b, rfl, Group.decided_spec hg⟩))⟩
      · rw [hu] at h
        cases h
        exact ⟨n, hh, .inr (.inl (Fast.unanimous_spec hu))⟩
    · rw [hdef] at h
      cases h
      obtain ⟨k, hk, hkh⟩ := weak_quorum_exists_honest (Fast.decidedEarlyFwd_spec hdef)
      simp only [List.mem_filter, Bool.and_eq_true, inNats_iff, List.any_eq_true,
        decide_eq_true_eq] at hk
      obtain ⟨-, hdec, ⟨a, u⟩, hem, hka, hvf⟩ := hk
      dsimp only at hka hvf
      subst a
      have huv : u = v := Option.some.inj (isVoteFor_iff.1 hvf)
      have hkb := (node_is_byz_false k).2 hkh
      have F := das_fastInv hval
      have he1 := F.earlyRecv n (k, u) hem hkb
      obtain ⟨u', hu1, hu2⟩ := F.decEarlyRecv n k hdec hkb
      have heq : u' = v := huv ▸ Option.some.inj (hu1.symm.trans he1)
      exact ⟨k, hkh, .inl (heq ▸ hu2)⟩
  · rw [heu] at h
    cases h
    exact ⟨n, hh, .inl (Fast.earlyUnanimous_spec heu)⟩

/-- If an honest node knows early votes for `v` from all participants, then no honest node has
another candidate. -/
theorem das_cand_of_early {st : (impl f).State} (hval : (impl f).sem.ValidState st) {m : ℕ}
    {v : ConsensusVal} (h : ∀ n ∈ participants, (n, v) ∈ ((impl f).node st m).fast.earlyMsgs)
    {n : ℕ} {w : ConsensusVal} (hh : nodeAssump n = .honest)
    (hc : ((impl f).node st n).fast.lock.cand = some w) : w = v := by
  have F := das_fastInv hval
  have G := das_groupInv hval
  have hearly : ∀ k ∈ participants, nodeAssump k = .honest →
      ((impl f).node st k).fast.early = some v := fun k hk hkh =>
    F.earlyRecv m _ (h k hk) ((node_is_byz_false k).2 hkh)
  obtain ⟨hn, hc⟩ := (das_lockInv hval).cand n w hc
  have hev := hearly n hn hh
  rcases hc with ⟨b, hb, rfl⟩ | hc | hf | ⟨b, rfl, hb, -⟩ | ⟨-, hc | hc | ⟨hc, -⟩⟩
  · exact G.earlyBallot n v b hev (G.commit n b hb).2.1
  · rcases F.pickEarly n w hc v hev with rfl | hea
    · rfl
    · exfalso
      obtain ⟨j, hj, hjh⟩ := weak_quorum_exists_honest hea
      obtain ⟨hjp, ⟨u, hu, hne⟩ | ⟨u, hu, hne⟩ | ⟨b, hb, hne⟩⟩ := Fast.mem_earlyAgainst.1 hj
      · have h1 := F.earlyRecv n _ hu ((node_is_byz_false j).2 hjh)
        rw [hearly j hjp hjh] at h1
        exact hne (Option.some.inj h1).symm
      · have h1 := F.voteRecv n _ hu ((node_is_byz_false j).2 hjh)
        exact hne (F.earlyVote j v u (hearly j hjp hjh) h1)
      · have h1 := G.castRecv n _ hb ((node_is_byz_false j).2 hjh)
        exact hne (G.earlyBallot j v b (hearly j hjp hjh) h1)
  · rcases hf with hq | hf
    · obtain ⟨j, hj, hjh⟩ := quorum_exists_honest hq
      obtain ⟨hjp, hjm⟩ := Fast.mem_earlyVoters.1 hj
      have h1 := F.earlyRecv n _ hjm ((node_is_byz_false j).2 hjh)
      rw [hearly j hjp hjh] at h1
      exact (Option.some.inj h1).symm
    rcases hf.1 with ⟨b, hb, rfl⟩ | hw
    · exact G.earlyBallot n v b hev hb
    obtain ⟨j, hj, hjh⟩ := weak_quorum_exists_honest hw
    obtain ⟨hjp, c, h1, h2⟩ := Group.mem_casters.1 hj
    have hbal := G.castRecv n _ h1 ((node_is_byz_false j).2 hjh)
    have hcv := G.earlyBallot j v c (hearly j hjp hjh) hbal
    have hcw : c.2 = w := Option.some.inj (isVoteFor_iff.1 h2)
    rw [← hcw, hcv]
  · obtain ⟨j, hj, hjh⟩ := weak_quorum_exists_honest hb
    obtain ⟨hjp, c, h1, h2⟩ := Group.mem_casters.1 hj
    have hbal := G.castRecv n _ h1 ((node_is_byz_false j).2 hjh)
    rw [Ballot.same_iff.1 h2] at hbal
    exact G.earlyBallot j v b (hearly j hjp hjh) hbal
  · rw [hev] at hc
    exact (Option.some.inj hc).symm
  · exact F.earlyVote n v w hev hc
  · rw [hev] at hc
    cases hc

/-- If an honest node knows votes for `v` from all participants, then no honest node has another
candidate. -/
theorem das_cand_of_votes {st : (impl f).State} (hval : (impl f).sem.ValidState st) {m : ℕ}
    {v : ConsensusVal} (h : ∀ n ∈ participants, (n, some v) ∈ ((impl f).node st m).fast.voteMsgs)
    {n : ℕ} {w : ConsensusVal} (hh : nodeAssump n = .honest)
    (hc : ((impl f).node st n).fast.lock.cand = some w) : w = v := by
  have F := das_fastInv hval
  have hvote : ∀ n ∈ participants, nodeAssump n = .honest →
      ((impl f).node st n).fast.vote = some (some v) := fun n hn hh =>
    F.voteRecv m _ (h n hn) ((node_is_byz_false n).2 hh)
  obtain ⟨hn, hc⟩ := (das_lockInv hval).cand n w hc
  have hv := hvote n hn hh
  have G := das_groupInv hval
  -- no honest participant has cast a ballot
  have hcast : ∀ n b, nodeAssump n = .honest → ((impl f).node st n).fast.grp.ballot ≠ some b :=
    fun n b hh hb => by
      obtain ⟨h1, -, h2, -⟩ := G.ballot n b hb
      rw [hvote n h2 hh] at h1
      cases h1
  rcases hc with ⟨b, hb, -⟩ | hc | hf | ⟨b, -, hb, -⟩ | ⟨-, hc | hc | ⟨-, hc, -⟩⟩
  · exact absurd (G.commit n b hb).2.1 (hcast n b hh)
  · obtain ⟨o, ho, hp⟩ := F.pickVote n w hc
    rw [hv] at ho
    rcases hp v (Option.some.inj ho).symm with hp | ha
    · exact hp
    · exfalso
      obtain ⟨j, hj, hjh⟩ := weak_quorum_exists_honest ha
      obtain ⟨hjp, o, ho, hne⟩ := Fast.mem_voters.1 hj
      have h1 := F.voteRecv n _ ho ((node_is_byz_false j).2 hjh)
      rw [hvote j hjp hjh] at h1
      have h2 : o = some v := (Option.some.inj h1).symm
      rw [h2, isVoteFor_iff.2 rfl] at hne
      cases hne
  · rcases hf with hq | hf
    · obtain ⟨j, hj, hjh⟩ := quorum_exists_honest hq
      obtain ⟨hjp, hjm⟩ := Fast.mem_earlyVoters.1 hj
      have h1 := F.earlyRecv n _ hjm ((node_is_byz_false j).2 hjh)
      exact (F.earlyVote j w v h1 (hvote j hjp hjh)).symm
    exfalso
    rcases hf.1 with ⟨b, hb, -⟩ | hw
    · exact hcast n b hh hb
    obtain ⟨j, hj, hjh⟩ := weak_quorum_exists_honest hw
    obtain ⟨-, c, h1, -⟩ := Group.mem_casters.1 hj
    exact hcast j _ hjh (G.castRecv n _ h1 ((node_is_byz_false j).2 hjh))
  · exfalso
    obtain ⟨j, hj, hjh⟩ := weak_quorum_exists_honest hb
    obtain ⟨-, c, h1, -⟩ := Group.mem_casters.1 hj
    exact hcast j _ hjh (G.castRecv n _ h1 ((node_is_byz_false j).2 hjh))
  · exact (F.earlyVote n w v hc hv).symm
  · rw [hv] at hc
    exact (Option.some.inj (Option.some.inj hc)).symm
  · rw [hv] at hc
    cases hc

/-- If a node knows that `b` is decided, its honest members have committed to `b`. -/
theorem das_decided_commit {st : (impl f).State} (hval : (impl f).sem.ValidState st) {m : ℕ}
    {b : Ballot} (h : ((impl f).node st m).fast.grp.Decided b) {j : ℕ} (hj : j ∈ b.1)
    (hh : nodeAssump j = .honest) : ((impl f).node st j).fast.grp.state = some (some b) :=
  (das_groupInv hval).stateRecv m _ (h.2 j hj) ((node_is_byz_false j).2 hh)

/-- The honest nodes that have committed to a ballot have committed to the same one. -/
theorem das_commit_uniq {st : (impl f).State} (hval : (impl f).sem.ValidState st) {n n' : ℕ}
    {b b' : Ballot} (h : ((impl f).node st n).fast.grp.state = some (some b))
    (h' : ((impl f).node st n').fast.grp.state = some (some b')) : b = b' := by
  have G := das_groupInv hval
  obtain ⟨-, -, h1, h2⟩ := G.commit n b h
  obtain ⟨-, -, h3, h4⟩ := G.commit n' b' h'
  obtain ⟨j, hj, hj', hh⟩ := quorum_overlap_exists_honest h1 h3
  have hb := (node_is_byz_false j).2 hh
  have e1 := G.castRecv n _ (h2 j hj) hb
  have e2 := G.castRecv n' _ (h4 j hj') hb
  exact Option.some.inj (e1.symm.trans e2)

/-- A ballot that is never decided, as far as a node knows, has an honest member that has not committed to
it. -/
theorem das_dead {st : (impl f).State} (hval : (impl f).sem.ValidState st) {n : ℕ} {b : Ballot}
    (hq : IsQuorum b.1) (h : ((impl f).node st n).fast.grp.Dead b) :
    ∃ j ∈ b.1, nodeAssump j = .honest ∧ ((impl f).node st j).fast.grp.state ≠ some (some b) := by
  have key : ∀ j, nodeAssump j = .honest →
      j ∈ ((impl f).node st n).fast.grp.states (fun o => !isCommitTo b o) →
      ((impl f).node st j).fast.grp.state ≠ some (some b) := fun j hh hj he => by
    obtain ⟨-, o, h1, h2⟩ := Group.mem_states.1 hj
    have e := (das_groupInv hval).stateRecv n _ h1 ((node_is_byz_false j).2 hh)
    have e' : o = some b := Option.some.inj (e.symm.trans he)
    rw [e', isCommitTo_iff.2 rfl] at h2
    cases h2
  rcases h with h | h
  · obtain ⟨j, hj, hh⟩ := weak_quorum_exists_honest h
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hj
    exact ⟨j, (inNats_iff _ _).1 h2, hh, key j hh h1⟩
  · obtain ⟨j, hj, hj', hh⟩ := quorum_overlap_exists_honest hq h
    exact ⟨j, hj, hh, key j hh hj'⟩

/-- If a node knows that the ballot `b` is decided, then no honest node has another candidate than the
value of `b`. -/
theorem das_cand_of_group {st : (impl f).State} (hval : (impl f).sem.ValidState st) {m : ℕ}
    {b : Ballot} (h : ((impl f).node st m).fast.grp.Decided b)
    {n : ℕ} {w : ConsensusVal} (hh : nodeAssump n = .honest)
    (hc : ((impl f).node st n).fast.lock.cand = some w) : w = b.2 := by
  have G := das_groupInv hval
  have hdead : ¬ ((impl f).node st n).fast.grp.Dead b := fun hd => by
    obtain ⟨j, hj, hjh, hne⟩ := das_dead hval h.1 hd
    exact hne (das_decided_commit hval h hj hjh)
  rcases ((das_lockInv hval).cand n w hc).2 with ⟨c, hs, he⟩ | hc | hf | ⟨c, he, -, hc⟩ | ⟨hc, -⟩
  · obtain ⟨j, hj, hjh⟩ := quorum_exists_honest h.1
    rw [← he, das_commit_uniq hval hs (das_decided_commit hval h hj hjh)]
  · exfalso
    obtain ⟨q, hq, hcl⟩ := G.clear n w hc
    obtain ⟨j, hj, hjq, hjh⟩ := quorum_overlap_exists_honest h.1 hq
    have hjb := (node_is_byz_false j).2 hjh
    have hbal := (G.commit j b (das_decided_commit hval h hj hjh)).2.1
    rcases hcl j hjq with ⟨x, hx⟩ | ⟨c, hc1, hc2⟩
    · have e := (das_fastInv hval).voteRecv n _ hx hjb
      rw [(G.ballot j b hbal).1] at e
      cases e
    · have e := G.castRecv n _ hc1 hjb
      have e' : c = b := Option.some.inj (e.symm.trans hbal)
      rw [e'] at hc2
      have e2 := (G.commit n b (das_decided_commit hval h hc2 hh)).1
      rw [hc] at e2
      cases e2
  · rcases hf with hq | hf
    · obtain ⟨j, hj, hjq, hjh⟩ := quorum_overlap_exists_honest h.1 hq
      obtain ⟨-, hjm⟩ := Fast.mem_earlyVoters.1 hjq
      have hjb := (node_is_byz_false j).2 hjh
      have hbal := (G.commit j b (das_decided_commit hval h hj hjh)).2.1
      have h1 := (das_fastInv hval).earlyRecv n _ hjm hjb
      exact (G.earlyBallot j w b h1 hbal).symm
    obtain ⟨j, hj, hjq, hjh⟩ := quorum_overlap_exists_honest h.1 hf.2
    have hjb := (node_is_byz_false j).2 hjh
    have hbal := (G.commit j b (das_decided_commit hval h hj hjh)).2.1
    rcases Fast.mem_backers hjq with ⟨x, hx⟩ | ⟨c, hc1, hc2⟩
    · have e := (das_fastInv hval).voteRecv n _ hx hjb
      rw [(G.ballot j b hbal).1] at e
      cases e
    · have e := G.castRecv n _ hc1 hjb
      have e' : c = b := Option.some.inj (e.symm.trans hbal)
      rw [← hc2, e']
  · by_contra hne
    exact hdead (hc b h.1 fun e => hne (by rw [← he, e]))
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
  rcases h with h | h | ⟨b, rfl, h⟩ | h | h
  · obtain ⟨k, hk, hc⟩ := das_value_cand hval hh hu
    exact das_cand_of_early hval h hk hc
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
the states of all honest nodes and the ballots to which they have committed. -/
theorem das_candInput_ne_none {st : (impl f).State} (hval : (impl f).sem.ValidState st) {n : ℕ}
    (hs : ((impl f).node st n).fast.grp.state ≠ none) (ht : ((impl f).node st n).troInput 0 ≠ none)
    (hss : ∀ k ∈ participants, nodeIsByz k = false →
      ∃ o, (k, o) ∈ ((impl f).node st n).fast.grp.stateMsgs)
    (hbs : ∀ j b, nodeIsByz j = false → ((impl f).node st j).fast.grp.state = some (some b) →
      ∀ k ∈ b.1, k ∈ participants → nodeIsByz k = false →
        ∃ c, (k, c) ∈ ((impl f).node st n).fast.grp.ballotMsgs) :
    ((impl f).node st n).candInput ≠ none := by
  have G := das_groupInv hval
  -- an honest node has committed to an open ballot
  have hopen : ∀ b ∈ ((impl f).node st n).fast.grp.open,
      ∃ k, nodeIsByz k = false ∧ ((impl f).node st k).fast.grp.state = some (some b) := fun b hb => by
    by_contra hne
    have h1 := (List.mem_filter.1 hb).2
    rw [Bool.and_eq_true, isQuorumB_eq, isWeakQuorumB_eq, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_iff] at h1
    obtain ⟨wq, hwq, hsub, hhon⟩ := quorum_exists_honest_weak_quorum h1.1
    refine h1.2 (is_weak_quorum_superset hwq fun k hk => ?_)
    obtain ⟨hk1, hk2⟩ := hhon k hk
    have hkb := (node_is_byz_false k).2 hk2
    obtain ⟨o, ho⟩ := hss k hk1 hkb
    refine List.mem_filter.2 ⟨Group.mem_states.2 ⟨hk1, o, ho, ?_⟩, (inNats_iff _ _).2 (hsub hk)⟩
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro hv
    have h2 := G.stateRecv n _ ho hkb
    rw [isCommitTo_iff.1 hv] at h2
    exact hne ⟨k, hkb, h2⟩
  unfold Node.candInput
  split
  · simp
  · simp
  · next o hp hne h0 =>
    split
    · simp
    split
    · simp
    have hsome : ((impl f).node st n).fast.grp.state.isSome = true := Option.isSome_iff_ne_none.2 hs
    rw [if_pos]
    swap
    · rw [Bool.and_eq_true, isQuorumB_eq, decide_eq_true_iff]
      refine ⟨hsome, is_quorum_superset honest_set_quorum fun k hk => ?_⟩
      obtain ⟨hk1, hk2⟩ := (honest_set_correct k).1 hk
      obtain ⟨o, ho⟩ := hss k hk1 ((node_is_byz_false k).2 hk2)
      exact Group.mem_states.2 ⟨hk1, o, ho, rfl⟩
    split
    · unfold Node.fallback
      obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 ht
      rw [hw]
      cases ((impl f).node st n).fast.early with
      | some _ => simp
      | none =>
        cases ((impl f).node st n).fast.vote with
        | none => simp
        | some o => cases o <;> simp
    · next b l ho =>
      rw [ho] at hopen
      obtain ⟨k, hkb, hk⟩ := hopen b List.mem_cons_self
      rw [if_pos]
      · simp
      rw [Bool.and_eq_true, List.all_eq_true, isWeakQuorumB_eq, decide_eq_true_iff]
      refine ⟨fun c hc => ?_, ?_⟩
      · obtain ⟨k', -, hk'⟩ := hopen c (List.mem_cons_of_mem _ hc)
        exact Ballot.same_iff.2 (das_commit_uniq hval hk' hk)
      · obtain ⟨-, -, h1, h2⟩ := G.commit k b hk
        obtain ⟨wq, hwq, hsub, hhon⟩ := quorum_exists_honest_weak_quorum h1
        refine is_weak_quorum_superset hwq fun j hj => ?_
        obtain ⟨hj1, hj2⟩ := hhon j hj
        have hjb := (node_is_byz_false j).2 hj2
        obtain ⟨c, hc⟩ := hbs k b hkb hk j (hsub hj) hj1 hjb
        refine Group.mem_casters.2 ⟨hj1, c, hc, Ballot.same_iff.2 ?_⟩
        have e1 := G.castRecv k _ (h2 j (hsub hj)) hjb
        have e2 := G.castRecv n _ hc hjb
        exact Option.some.inj (e2.symm.trans e1)

/-- The nodes that know that a value is decided know the same one. -/
theorem das_sure_uniq {st : (impl f).State} (hval : (impl f).sem.ValidState st) {m m' : ℕ}
    {v v' : ConsensusVal} (h : ((impl f).node st m).Sure v)
    (h' : ((impl f).node st m').Sure v') : v = v' := by
  -- votes of all participants for a value exclude a decided ballot
  have hvg : ∀ {m m' : ℕ} {v : ConsensusVal} {b : Ballot},
      (∀ n ∈ participants, (n, some v) ∈ ((impl f).node st m).fast.voteMsgs) →
      ¬ ((impl f).node st m').fast.grp.Decided b := fun {m m' v b} hv hb => by
    obtain ⟨j, hj, hjh⟩ := quorum_exists_honest hb.1
    have G := das_groupInv hval
    obtain ⟨h1, -, h2, -⟩ := G.ballot j b (G.commit j b (das_decided_commit hval hb hj hjh)).2.1
    have e := (das_fastInv hval).voteRecv m _ (hv j h2) ((node_is_byz_false j).2 hjh)
    rw [h1] at e
    cases e
  have hev : ∀ {m m' : ℕ} {v v' : ConsensusVal},
      (∀ n ∈ participants, (n, v) ∈ ((impl f).node st m).fast.earlyMsgs) →
      (∀ n ∈ participants, (n, some v') ∈ ((impl f).node st m').fast.voteMsgs) → v = v' :=
    fun {m m' v v'} he hv => by
      obtain ⟨n, hn, hh⟩ := quorum_exists_honest honest_set_quorum
      rw [honest_set_correct] at hn
      have hb := (node_is_byz_false n).2 hh
      have h1 := (das_fastInv hval).earlyRecv m _ (he n hn.1) hb
      have h2 := (das_fastInv hval).voteRecv m' _ (hv n hn.1) hb
      exact ((das_fastInv hval).earlyVote n v v' h1 h2).symm
  have heg : ∀ {m m' : ℕ} {v : ConsensusVal} {b : Ballot},
      (∀ n ∈ participants, (n, v) ∈ ((impl f).node st m).fast.earlyMsgs) →
      ((impl f).node st m').fast.grp.Decided b → v = b.2 := fun {m m' v b} he hb => by
    obtain ⟨j, hj, hjh⟩ := quorum_exists_honest hb.1
    have G := das_groupInv hval
    have hbal := (G.commit j b (das_decided_commit hval hb hj hjh)).2.1
    have hjp := (G.ballot j b hbal).2.2.1
    have h1 := (das_fastInv hval).earlyRecv m _ (he j hjp) ((node_is_byz_false j).2 hjh)
    exact (G.earlyBallot j v b h1 hbal).symm
  rcases h with h | h | ⟨b, rfl, h⟩ | h <;> rcases h' with h' | h' | ⟨b', rfl, h'⟩ | h'
  · obtain ⟨n, hn, hh⟩ := quorum_exists_honest honest_set_quorum
    rw [honest_set_correct] at hn
    have hb := (node_is_byz_false n).2 hh
    have h1 := (das_fastInv hval).earlyRecv m _ (h n hn.1) hb
    have h2 := (das_fastInv hval).earlyRecv m' _ (h' n hn.1) hb
    exact Option.some.inj (h1.symm.trans h2)
  · exact hev h h'
  · exact heg h h'
  · obtain ⟨k, hk, hc⟩ := das_sure_cand hval h'
    exact (das_cand_of_early hval h hk hc).symm
  · exact (hev h' h).symm
  · obtain ⟨n, hn, hh⟩ := quorum_exists_honest honest_set_quorum
    rw [honest_set_correct] at hn
    have hb := (node_is_byz_false n).2 hh
    have h1 := (das_fastInv hval).voteRecv m _ (h n hn.1) hb
    have h2 := (das_fastInv hval).voteRecv m' _ (h' n hn.1) hb
    rw [h1] at h2
    exact Option.some.inj (Option.some.inj h2)
  · exact absurd h' (hvg h)
  · obtain ⟨k, hk, hc⟩ := das_sure_cand hval h'
    exact (das_cand_of_votes hval h hk hc).symm
  · exact (heg h' h).symm
  · exact absurd h (hvg h')
  · obtain ⟨j, hj, hjh⟩ := quorum_exists_honest h.1
    obtain ⟨j', hj', hjh'⟩ := quorum_exists_honest h'.1
    rw [das_commit_uniq hval (das_decided_commit hval h hj hjh) (das_decided_commit hval h' hj' hjh')]
  · obtain ⟨k, hk, hc⟩ := das_sure_cand hval h'
    exact (das_cand_of_group hval h hk hc).symm
  · obtain ⟨k, hk, hc⟩ := das_sure_cand hval h
    exact das_cand_of_early hval h' hk hc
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
  have G := das_groupInv hval
  rcases ((das_lockInv hval).cand n v h).2 with ⟨b, hs, he⟩ | h | hf | ⟨b, he, hw, -⟩ | ⟨-, h | h | ⟨-, -, h⟩⟩
  · subst he
    exact ⟨n, hh, .inr (G.ballot n b (G.commit n b hs).2.1).2.2⟩
  · exact ⟨n, hh, .inr ((das_fastInv hval).pick n v h)⟩
  · rcases hf with hq | hf
    · obtain ⟨j, hj, hjh⟩ := quorum_exists_honest hq
      obtain ⟨-, hjm⟩ := Fast.mem_earlyVoters.1 hj
      have h0 := (das_fastInv hval).earlyRecv n _ hjm ((node_is_byz_false j).2 hjh)
      obtain ⟨h1, h2, h3, -⟩ := (das_fastInv hval).early j v h0
      exact ⟨j, hjh, .inr ⟨h1, h2, h3⟩⟩
    rcases hf.1 with ⟨b, hb, rfl⟩ | hw
    · exact ⟨n, hh, .inr (G.ballot n b hb).2.2⟩
    obtain ⟨j, hj, hjh⟩ := weak_quorum_exists_honest hw
    obtain ⟨-, c, h1, h2⟩ := Group.mem_casters.1 hj
    have e := G.castRecv n _ h1 ((node_is_byz_false j).2 hjh)
    have e2 : c.2 = v := Option.some.inj (isVoteFor_iff.1 h2)
    exact ⟨j, hjh, .inr (e2 ▸ (G.ballot j c e).2.2)⟩
  · subst he
    obtain ⟨j, hj, hjh⟩ := weak_quorum_exists_honest hw
    obtain ⟨-, c, h1, h2⟩ := Group.mem_casters.1 hj
    have e := G.castRecv n _ h1 ((node_is_byz_false j).2 hjh)
    rw [Ballot.same_iff.1 h2] at e
    exact ⟨j, hjh, .inr (G.ballot j b e).2.2⟩
  · obtain ⟨h1, h2, h3, -⟩ := (das_fastInv hval).early n v h
    exact ⟨n, hh, .inr ⟨h1, h2, h3⟩⟩
  · exact ⟨n, hh, .inr ((das_fastInv hval).vote n v h)⟩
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
