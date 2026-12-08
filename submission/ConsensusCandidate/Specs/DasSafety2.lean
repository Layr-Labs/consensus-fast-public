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

/-- Where the candidate `v` comes from: the choice of the node, its vote, or its TRO output of round
`0` if it has cast a blank vote. -/
def Node.CandFrom (v : ConsensusVal) (s : Node) : Prop :=
  s.fast.pick = some v ∨ s.fast.vote = some (some v) ∨
    (s.fast.vote = some none ∧ s.troInput 0 = some v)

/-- Invariants of the lock. Honest nodes send their candidate and their mark, and the recorded
candidates and marks of honest nodes are theirs. A marked value is the candidate of a quorum. A locked
value is marked by the node; or there is a quorum of marks against each other value, and it is the
candidate of the node or of a weak quorum. -/
structure LockInv (st : (impl f).State) : Prop where
  candSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ q, msg.2 = 0 :: 5 :: q →
    ∃ v, ((impl f).node st msg.1).fast.lock.cand = some v ∧ q = ConsensusValSerial.encode v
  candRecv : ∀ n, ∀ e ∈ ((impl f).node st n).fast.lock.candMsgs, nodeIsByz e.1 = false →
    ((impl f).node st e.1).fast.lock.cand = some e.2
  blankSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → msg.2 = [0, 6] →
    ((impl f).node st msg.1).fast.lock.mark = some none
  markSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ q, msg.2 = 0 :: 7 :: q →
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
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | ⟨l, he⟩ |
          ⟨o, -, he⟩ | ⟨v, hv, he⟩ | ⟨o, -, he⟩
      · obtain ⟨v, h1, h2⟩ := ih.candSent msg hm hh q hq
        exact ⟨v, (M _).1 _ h1, h2⟩
      · rw [hh] at hb
        cases hb
      · have := decodeActivated_encodeActivated r
        rw [← he, hq] at this
        simp [decodeActivated, Serialize.decodeNat] at this
      · rw [hq] at he
        simp [encodeInput] at he
      · rw [hq] at he
        simp [encodeSupport] at he
      · rw [hq] at he
        cases o <;> simp [encodeVote] at he
      · rw [hq] at he
        simp only [encodeCand, List.cons.injEq, true_and] at he
        exact ⟨v, hv, he⟩
      · rw [hq] at he
        cases o <;> simp [encodeMark] at he
    · have hold : e ∈ ((impl f).node st n).fast.lock.candMsgs →
          ((impl f).node st' e.1).fast.lock.cand = some e.2 := fun h =>
        (M _).1 _ (ih.candRecv n e h hh)
      rcases step_lock hstep n with e1 | ⟨-, ⟨-, e1⟩ | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h
        exact hold h
      · rw [e1, (Lock.send_fields _ _ _).1] at h
        exact hold h
      · rw [e1] at h
        rcases Lock.recv_candMsgs h with h | ⟨q, h1, h2, hd⟩
        · exact hold h
        · obtain ⟨v, h3, rfl⟩ := ih.candSent msg hm (h1 ▸ hh) q h2
          rw [ConsensusValSerial.decode_encode] at hd
          rw [← hd, ← h1]
          exact (M _).1 _ h3
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | ⟨l, he⟩ |
          ⟨o, -, he⟩ | ⟨v, -, he⟩ | ⟨o, ho, he⟩
      · exact (M _).2.1 _ (ih.blankSent msg hm hh hq)
      · rw [hh] at hb
        cases hb
      · have := decodeActivated_encodeActivated r
        rw [← he, hq] at this
        simp [decodeActivated, Serialize.decodeNat] at this
      · rw [hq] at he
        simp [encodeInput] at he
      · rw [hq] at he
        simp [encodeSupport] at he
      · rw [hq] at he
        cases o <;> simp [encodeVote] at he
      · rw [hq] at he
        simp [encodeCand] at he
      · rw [hq] at he
        cases o with
        | none => exact ho
        | some v => simp [encodeMark] at he
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | ⟨l, he⟩ |
          ⟨o, -, he⟩ | ⟨v, -, he⟩ | ⟨o, ho, he⟩
      · obtain ⟨v, h1, h2⟩ := ih.markSent msg hm hh q hq
        exact ⟨v, (M _).2.1 _ h1, h2⟩
      · rw [hh] at hb
        cases hb
      · have := decodeActivated_encodeActivated r
        rw [← he, hq] at this
        simp [decodeActivated, Serialize.decodeNat] at this
      · rw [hq] at he
        simp [encodeInput] at he
      · rw [hq] at he
        simp [encodeSupport] at he
      · rw [hq] at he
        cases o <;> simp [encodeVote] at he
      · rw [hq] at he
        simp [encodeCand] at he
      · rw [hq] at he
        cases o with
        | none => simp [encodeMark] at he
        | some v =>
          simp only [encodeMark, List.cons.injEq, true_and] at he
          exact ⟨v, ho, he⟩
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
      have hold : ((impl f).node st n).fast.lock.cand = some v →
          n ∈ participants ∧ ((impl f).node st' n).CandFrom v := fun h =>
        ⟨(ih.cand n v h).1, (ih.cand n v h).2.imp (step_pick_mono hstep)
          (Or.imp (step_vote_mono hstep) fun h => ⟨step_vote_mono hstep h.1, htro h.2⟩)⟩
      rcases step_lock hstep n with e1 | ⟨hn, ⟨e0, e1⟩ | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h
        exact hold h
      · rw [e1] at h
        rcases Lock.send_cand h with h | ⟨-, h⟩
        · exact hold h
        · refine ⟨hn, ?_⟩
          unfold Node.CandFrom
          rw [e0]
          rcases Node.candInput_spec h with h | h | ⟨h1, h2⟩
          · exact .inl h
          · exact .inr (.inl h)
          · have h3 : ((impl f).node st n).troInput 0 = some v := h2
            refine .inr (.inr ⟨?_, htro h3⟩)
            have h4 : (((impl f).node st n).troOutputs.lookup 0).isSome = true := by
              unfold Node.troInput at h3
              obtain ⟨out, ho, -⟩ := Option.bind_eq_some_iff.1 h3
              rw [ho]
              rfl
            obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 (Node.fastSend_vote_tro (nid := n) h4)
            cases o with
            | none => exact ho
            | some w => exact absurd ho (h1 w)
      · rw [e1, (Lock.recv_fields _ _ _).1] at h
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
      · rw [e1, (Lock.recv_fields _ _ _).2.1] at h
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
      · rw [e1, (Lock.recv_fields _ _ _).2.2.1] at h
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

/-- The node knows that `v` is decided: it knows votes for `v` from all participants, or marks of `v`
from a quorum. -/
def Node.Sure (v : ConsensusVal) (s : Node) : Prop :=
  (∀ n ∈ participants, (n, some v) ∈ s.fast.voteMsgs) ∨ IsQuorum (s.fast.lock.Marked v) ∨
    ∀ n ∈ participants, (n, v) ∈ s.fast.lock.candMsgs

omit [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig] [TroConfig] [ConsensusAssump] in
/-- Unanimous candidates: every participant has sent the candidate `v`. -/
theorem _root_.Das.Lock.candUnanimous_spec {L : Lock} {v : ConsensusVal}
    (h : L.candUnanimous = some v) : ∀ n ∈ participants, (n, v) ∈ L.candMsgs := by
  unfold Lock.candUnanimous at h
  rcases hc : L.cand with _ | w <;> rw [hc] at h
  · cases h
  · dsimp only at h
    split_ifs at h with hall
    cases h
    intro n hn
    rw [List.all_eq_true] at hall
    obtain ⟨m, hm, hmn⟩ := List.any_eq_true.1 (hall n hn)
    rw [Bool.and_eq_true, decide_eq_true_eq] at hmn
    obtain ⟨rfl, he⟩ := hmn
    rw [← Option.some.inj (isVoteFor_iff.1 he)]
    exact hm

omit [ConsensusNodeAssump] [AsksConfig] [TroConfig] [ConsensusAssump] in
theorem Node.sure_of_decided {s : Node} {v : ConsensusVal} (h : s.fast.decided = some v) :
    s.Sure v := by
  unfold Fast.decided at h
  rcases hu : s.fast.unanimous with _ | w
  · rw [hu] at h
    rcases hd : s.fast.lock.decided with _ | w
    · rw [hd] at h
      exact .inr (.inr (Lock.candUnanimous_spec h))
    · rw [hd] at h
      cases h
      exact .inr (.inl (Lock.decided_spec hd))
  · rw [hu] at h
    cases h
    exact .inl (Fast.unanimous_spec hu)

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
  rcases hc with hc | hc | ⟨hc, -⟩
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
  · rw [hv] at hc
    exact (Option.some.inj (Option.some.inj hc)).symm
  · rw [hv] at hc
    cases hc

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

/-- If some node knows that `v` is decided, then `v` is the candidate of an honest node. -/
theorem das_sure_cand {st : (impl f).State} (hval : (impl f).sem.ValidState st) {m : ℕ}
    {v : ConsensusVal} (h : IsQuorum (((impl f).node st m).fast.lock.Marked v)) :
    ∃ k, nodeAssump k = .honest ∧ ((impl f).node st k).fast.lock.cand = some v := by
  obtain ⟨k, -, -, hm⟩ := das_marked_honest hval h h
  exact das_cand_honest hval (quorum_is_weak_quorum ((das_lockInv hval).mark k v hm))

/-- If some node knows that `v` is decided, then no honest node locks another value. -/
theorem das_sure_value {st : (impl f).State} (hval : (impl f).sem.ValidState st) {m : ℕ}
    {v : ConsensusVal} (h : ((impl f).node st m).Sure v) {n : ℕ} {u : ConsensusVal}
    (hh : nodeAssump n = .honest) (hu : ((impl f).node st n).fast.lock.value = some u) : u = v := by
  rcases h with h | h | h
  · obtain ⟨k, hk, hc⟩ := das_value_cand hval hh hu
    exact das_cand_of_votes hval h hk hc
  rotate_left
  · obtain ⟨k, hk, hc⟩ := das_value_cand hval hh hu
    have hkp := ((das_lockInv hval).cand k u hc).1
    have e := (das_lockInv hval).candRecv m _ (h k hkp) ((node_is_byz_false k).2 hk)
    rw [hc] at e
    exact Option.some.inj e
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

/-- The nodes that know that a value is decided know the same one. -/
theorem das_sure_uniq {st : (impl f).State} (hval : (impl f).sem.ValidState st) {m m' : ℕ}
    {v v' : ConsensusVal} (h : ((impl f).node st m).Sure v)
    (h' : ((impl f).node st m').Sure v') : v = v' := by
  -- unanimous candidates: the candidate of every honest participant
  have hcu : ∀ {m : ℕ} {v : ConsensusVal},
      (∀ n ∈ participants, (n, v) ∈ ((impl f).node st m).fast.lock.candMsgs) →
      ∀ k ∈ participants, nodeAssump k = .honest → ((impl f).node st k).fast.lock.cand = some v :=
    fun h k hk hh => (das_lockInv hval).candRecv _ _ (h k hk) ((node_is_byz_false k).2 hh)
  obtain ⟨n0, hn0⟩ := honest_set_nonempty
  rw [honest_set_correct] at hn0
  have hVV : ∀ {m m' : ℕ} {v v' : ConsensusVal},
      (∀ n ∈ participants, (n, some v) ∈ ((impl f).node st m).fast.voteMsgs) →
      (∀ n ∈ participants, (n, some v') ∈ ((impl f).node st m').fast.voteMsgs) → v = v' := by
    intro m m' v v' h h'
    obtain ⟨n, hn, hh⟩ := quorum_exists_honest honest_set_quorum
    rw [honest_set_correct] at hn
    have hb := (node_is_byz_false n).2 hh
    have h1 := (das_fastInv hval).voteRecv m _ (h n hn.1) hb
    have h2 := (das_fastInv hval).voteRecv m' _ (h' n hn.1) hb
    rw [h1] at h2
    exact Option.some.inj (Option.some.inj h2)
  rcases h with h | h | h
  · rcases h' with h' | h' | h'
    · exact hVV h h'
    · obtain ⟨k, hk, hc⟩ := das_sure_cand hval h'
      exact (das_cand_of_votes hval h hk hc).symm
    · exact (das_cand_of_votes hval h hn0.2 (hcu h' n0 hn0.1 hn0.2)).symm
  · rcases h' with h' | h' | h'
    · obtain ⟨k, hk, hc⟩ := das_sure_cand hval h
      exact das_cand_of_votes hval h' hk hc
    · obtain ⟨k, -, -, h1⟩ := das_marked_honest hval h h
      obtain ⟨k', -, -, h2⟩ := das_marked_honest hval h' h'
      exact das_mark_uniq hval h1 h2
    · obtain ⟨k, hk, hc⟩ := das_sure_cand hval h
      have e := hcu h' k ((das_lockInv hval).cand k v hc).1 hk
      rw [hc] at e
      exact Option.some.inj e
  · rcases h' with h' | h' | h'
    · exact das_cand_of_votes hval h' hn0.2 (hcu h n0 hn0.1 hn0.2)
    · obtain ⟨k, hk, hc⟩ := das_sure_cand hval h'
      have e := hcu h k ((das_lockInv hval).cand k v' hc).1 hk
      rw [hc] at e
      exact (Option.some.inj e).symm
    · have e := hcu h n0 hn0.1 hn0.2
      rw [hcu h' n0 hn0.1 hn0.2] at e
      exact (Option.some.inj e).symm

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

omit [ConsensusAssump] in
/-- Where a candidate comes from. -/
theorem das_cand_origin {st : (impl f).State} (hval : (impl f).sem.ValidState st) {k : ℕ}
    {v : ConsensusVal} (h : ((impl f).node st k).fast.lock.cand = some v) :
    (∃ out, ((impl f).node st k).troOutputs.lookup 0 = some out ∧
      ∃ e ∈ out, e.2.1 = v ∧ ∀ e' ∈ out, e'.2.2 ≤ e.2.2) ∨
    (k ∈ participants ∧ v ∈ ((impl f).node st k).validVotes ∧ FastProposed f st v) := by
  rcases ((das_lockInv hval).cand k v h).2 with h | h | ⟨-, h⟩
  · exact .inr ((das_fastInv hval).pick k v h)
  · exact .inr ((das_fastInv hval).vote k v h)
  · exact .inl (Node.troInput_spec h)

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
    exact ⟨k, hk, fun h => absurd rfl h, das_cand_origin hval hc⟩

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
