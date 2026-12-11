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
  s.fast.grp.state = some (some v) ∨
    (v ∈ s.validVotes ∧ IsWeakQuorum (s.fast.backers v) ∧
      ∀ w : ConsensusVal, w ≠ v → s.fast.grp.Dead w) ∨
    ((∀ w : ConsensusVal, s.fast.grp.Dead w) ∧
      (s.fast.vote = some (some v) ∨ (s.fast.vote = some none ∧ s.troInput 0 = some v)))

/-- A candidate is still unset before the full state is broadcast, and a node that broadcast a full
positive commit has its committed value as candidate. -/
def Fast.CommitCandidate (F : Fast) : Prop :=
  match F.grp.state, F.grp.stateSent with
  | some (some v), true => F.lock.cand = some v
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
      have hm (o : Option ConsensusVal) (h : s.fast.grp.state = some o) :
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
      rw [(handleMsg_grp_own msg _).2.1, (handleMsg_grp_own msg _).2.2.1]
      rcases Node.handleMsg_lock msg ((impl f).node st n) with hl | hl
      · rwa [hl]
      · rw [hl, (Lock.recv_fields _ _ _ _).1]
        exact ih

/-- Invariants of the lock. Honest nodes send their candidate and their mark, and the recorded
candidates and marks of honest nodes are theirs. A marked value is the candidate of a quorum. A locked
value is marked by the node; or there is a quorum of marks against each other value, and it is the
candidate of the node or of a weak quorum. -/
structure LockInv (st : (impl f).State) : Prop where
  candSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ q, msg.2 = 236 :: q →
    ∃ v, ((impl f).node st msg.1).fast.lock.cand = some v ∧ q = ConsensusValSerial.encode v
  candRecv : ∀ n, ∀ e ∈ ((impl f).node st n).fast.lock.candMsgs, nodeIsByz e.1 = false →
    ((impl f).node st e.1).fast.lock.cand = some e.2
  blankSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → msg.2 = [237] →
    ((impl f).node st msg.1).fast.lock.mark = some none
  markSent : ∀ msg ∈ st.1.1.sent, nodeIsByz msg.1 = false → ∀ q, msg.2 = 238 :: q →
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
          ⟨o, -, he⟩ | ⟨v, hv, he⟩ | ⟨o, -, he⟩ | ⟨b, -, -, he⟩ | ⟨o, -, -, he⟩ | ⟨b, -, he⟩ |
          ⟨idx, c, -, he⟩ | ⟨S, tail, -, -, he⟩
      · obtain ⟨v, h1, h2⟩ := ih.candSent msg hm hh q hq
        exact ⟨v, (M _).1 _ h1, h2⟩
      · rw [hh] at hb
        cases hb
      · rw [hq] at he
        simp [encodeActivated] at he
      · rw [hq] at he
        simp [encodeInput] at he
      · rw [hq] at he
        simp [encodePing] at he
      · rw [hq] at he
        rcases he with he | ⟨w, -, -, he⟩ | ⟨w, idx, pos, c, -, hi, hp, -, -, he⟩
        · cases o with
          | none => simp [encodeVote] at he
          | some w => exact absurd he.symm (encodeVoteSome_ne_cons w (by decide) (by decide))
        · simp [encodeVoteOwn] at he
        · exact absurd he.symm (encodeChunkVote_ne_cons hi hp (by decide))
      · rw [hq] at he
        simp only [encodeCand, List.cons.injEq, true_and] at he
        exact ⟨v, hv, he⟩
      · rw [hq] at he
        cases o <;> simp [encodeMark] at he
      · rw [hq] at he
        exact absurd he.symm (encodeRow_ne_cons b (by decide))
      · rw [hq] at he
        cases o <;> simp [encodeState] at he
      · rw [hq] at he
        simp [encodeAck] at he
      · rw [hq] at he
        simp only [encodePreRow] at he
        split_ifs at he <;> simp at he
      · rw [hq] at he
        exact absurd he.symm (encodeStreamRow_ne_cons S _ tail (by decide))
    · have hold : e ∈ ((impl f).node st n).fast.lock.candMsgs →
          ((impl f).node st' e.1).fast.lock.cand = some e.2 := fun h =>
        (M _).1 _ (ih.candRecv n e h hh)
      rcases step_lock hstep n with e1 | ⟨-, ⟨-, e1⟩ | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h
        exact hold h
      · rw [e1, (Lock.send_fields _ _ _).1] at h
        exact hold h
      · rw [e1] at h
        rcases Lock.recv_candMsgs h with h | ⟨q, h1, h2, hd⟩ | ⟨q, h1, h2, hd⟩
        · exact hold h
        · obtain ⟨v, h3, rfl⟩ := ih.candSent msg hm (h1 ▸ hh) q h2
          rw [ConsensusValSerial.decode_encode] at hd
          rw [← hd, ← h1]
          exact (M _).1 _ h3
        · have G := das_groupInv hv0
          obtain ⟨v, hc, hcs, rfl⟩ := G.stateSent msg hm (h1 ▸ hh) q h2
          rw [ConsensusValSerial.decode_encode] at hd
          cases hd
          have hCand := commitCandidate_of_valid hv0 msg.1
          unfold Fast.CommitCandidate at hCand
          rw [hc, hcs] at hCand
          rw [← h1]
          exact (M _).1 _ hCand
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, he⟩ | ⟨o, ho, he⟩ | ⟨b, -, -, he⟩ | ⟨o, -, -, he⟩ | ⟨v, -, he⟩ |
          ⟨idx, c, -, he⟩ | ⟨S, tail, -, -, he⟩
      · exact (M _).2.1 _ (ih.blankSent msg hm hh hq)
      · rw [hh] at hb
        cases hb
      · rw [hq] at he
        simp [encodeActivated] at he
      · rw [hq] at he
        simp [encodeInput] at he
      · rw [hq] at he
        simp [encodePing] at he
      · rw [hq] at he
        rcases he with he | ⟨w, -, -, he⟩ | ⟨w, idx, pos, c, -, hi, hp, -, -, he⟩
        · cases o with
          | none => simp [encodeVote] at he
          | some w => exact absurd he.symm (encodeVoteSome_ne_cons w (by decide) (by decide))
        · simp [encodeVoteOwn] at he
        · exact absurd he.symm (encodeChunkVote_ne_cons hi hp (by decide))
      · rw [hq] at he
        simp [encodeCand] at he
      · rw [hq] at he
        cases o with
        | none => exact ho
        | some v => simp [encodeMark] at he
      · rw [hq] at he
        exact absurd he.symm (encodeRow_ne_cons b (by decide))
      · rw [hq] at he
        cases o <;> simp [encodeState] at he
      · rw [hq] at he
        simp [encodeAck] at he
      · rw [hq] at he
        simp only [encodePreRow] at he
        split_ifs at he <;> simp at he
      · rw [hq] at he
        exact absurd he.symm (encodeStreamRow_ne_cons S _ tail (by decide))
    · rcases step_sent hstep msg hm with hm | hb | ⟨r, -, he, -⟩ | ⟨v, -, he⟩ | he |
          ⟨o, -, he⟩ | ⟨v, -, he⟩ | ⟨o, ho, he⟩ | ⟨b, -, -, he⟩ | ⟨o, -, -, he⟩ | ⟨v, -, he⟩ |
          ⟨idx, c, -, he⟩ | ⟨S, tail, -, -, he⟩
      · obtain ⟨v, h1, h2⟩ := ih.markSent msg hm hh q hq
        exact ⟨v, (M _).2.1 _ h1, h2⟩
      · rw [hh] at hb
        cases hb
      · rw [hq] at he
        simp [encodeActivated] at he
      · rw [hq] at he
        simp [encodeInput] at he
      · rw [hq] at he
        simp [encodePing] at he
      · rw [hq] at he
        rcases he with he | ⟨w, -, -, he⟩ | ⟨w, idx, pos, c, -, hi, hp, -, -, he⟩
        · cases o with
          | none => simp [encodeVote] at he
          | some w => exact absurd he.symm (encodeVoteSome_ne_cons w (by decide) (by decide))
        · simp [encodeVoteOwn] at he
        · exact absurd he.symm (encodeChunkVote_ne_cons hi hp (by decide))
      · rw [hq] at he
        simp [encodeCand] at he
      · rw [hq] at he
        cases o with
        | none => simp [encodeMark] at he
        | some v =>
          simp only [encodeMark, List.cons.injEq, true_and] at he
          exact ⟨v, ho, he⟩
      · rw [hq] at he
        exact absurd he.symm (encodeRow_ne_cons b (by decide))
      · rw [hq] at he
        cases o <;> simp [encodeState] at he
      · rw [hq] at he
        simp [encodeAck] at he
      · rw [hq] at he
        simp only [encodePreRow] at he
        split_ifs at he <;> simp at he
      · rw [hq] at he
        exact absurd he.symm (encodeStreamRow_ne_cons S _ tail (by decide))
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
        rcases (ih.cand n v h).2 with h1 | ⟨h0, h1, h2⟩ | ⟨h1, h2⟩
        · exact .inl (M'.2.1 _ h1)
        · exact .inr (.inl ⟨das_valid_vote_mono (.single hstep) n h0, is_weak_quorum_superset h1
            (Fast.backers_mono (step_voteMsgs_mono hstep n) M'.2.2.1 v),
            fun w hne => (h2 w hne).mono M'.2.2.2.1⟩)
        · exact .inr (.inr ⟨fun w => (h1 w).mono M'.2.2.2.1,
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

/-- The node knows that `v` is decided: it knows votes for `v` from all participants, a commit to `v`
decided by the group, or it knows it from the lock. -/
def Node.Sure (v : ConsensusVal) (s : Node) : Prop :=
  (∀ n ∈ participants, (n, some v) ∈ s.fast.voteMsgs) ∨
    s.fast.grp.Decided v ∨ s.fast.lock.Sure v

omit [ConsensusNodeAssump] [AsksConfig] [TroConfig] [ConsensusAssump] in
theorem Node.sure_of_decided {s : Node} {v : ConsensusVal} (h : s.fast.decided = some v) :
    s.Sure v := by
  unfold Fast.decided at h
  rcases hu : s.fast.unanimous with _ | w
  · rw [hu] at h
    change (s.fast.grp.decided <|>
      (s.fast.lock.unanimous <|> s.fast.lock.decided)) = some v at h
    rcases hg : s.fast.grp.decided with _ | w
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
      exact .inr (.inl (Group.decided_spec hg))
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

theorem das_superQuorumSize_eq (f : ℕ) [StandardConfig f] {S : List ℕ} (hq : IsQuorum S) :
    superQuorumSize = (2 * f + 1) + 1 := by
  obtain ⟨q,hq,_⟩ := hq
  unfold superQuorumSize
  cases hs : quorums with
  | nil => rw [hs] at hq; cases hq
  | cons r rs =>
    have hr : r ∈ quorums := by rw [hs]; exact List.mem_cons_self
    simp [quorum_len f hr]

theorem rowKeep_quorum {S : List ℕ} (hq : IsQuorum S) : IsQuorum (rowKeep S) := by
  obtain ⟨q,hq,hs⟩ := hq
  exact ⟨q,hq,fun j hj => List.mem_filter.2
    ⟨ConsensusAssump.committee_valid q hq j hj,(inNats_iff _ _).2 (hs hj)⟩⟩

theorem two_honest_of_full_length (f : ℕ) [StandardConfig f] {A : List ℕ} (hA : A.Sublist participants)
    (hs : fullRowSize ≤ A.length) :
    ∃ j ∈ A, ∃ k ∈ A, j ≠ k ∧ nodeAssump j = .honest ∧ nodeAssump k = .honest := by
  have hn := (byzantine_participant_nodup f).sublist hA
  rw [das_fullRowSize_eq f] at hs
  have hw : IsWeakQuorum A := (byzantine_weak_quorum_iff f A hA.subset hn).2 (by omega)
  obtain ⟨j,hj,hh⟩ := weak_quorum_exists_honest hw
  have he : (A.erase j).Sublist A := List.erase_sublist
  have hl := List.length_erase_of_mem hj
  have hw' : IsWeakQuorum (A.erase j) :=
    (byzantine_weak_quorum_iff f _ (he.trans hA).subset (hn.sublist he)).2 (by omega)
  obtain ⟨k,hk,hkh⟩ := weak_quorum_exists_honest hw'
  exact ⟨j,hj,k,he.subset hk,fun e => by subst k; exact hn.not_mem_erase hk,hh,hkh⟩

theorem das_rowKeep_two_honest (f : ℕ) [StandardConfig f] (hf : 1 ≤ f) {S : List ℕ}
    (hq : IsQuorum S) :
    ∃ a ∈ rowKeep S, ∃ b ∈ rowKeep S, a ≠ b ∧ nodeAssump a = .honest ∧ nodeAssump b = .honest := by
  have hs : (rowKeep S).Sublist participants := List.filter_sublist
  have hl := (byzantine_quorum_iff f _ hs.subset ((byzantine_participant_nodup f).sublist hs)).1
    (rowKeep_quorum hq)
  exact two_honest_of_full_length f hs (by rw [das_fullRowSize_eq f]; omega)

theorem compact_unique {S : List ℕ} {j k : ℕ} (h : j ≠ k) :
    compactReporter S j = false ∨ compactReporter S k = false := by
  by_cases hj : compactReporter S j = true
  · by_cases hk : compactReporter S k = true
    · simp only [compactReporter,Bool.and_eq_true,beq_iff_eq] at hj hk
      exact False.elim (h (Option.some.inj (hj.2.symm.trans hk.2)))
    · exact .inr (by simpa using hk)
  · exact .inl (by simpa using hj)

/-- Authenticated reports in the support of an intermediate commit. A row comparison
uses only full row senders whose reports the observer actually has. -/
structure CommitView (st : (impl f).State) (S : List ℕ) (v : ConsensusVal) (U : List ℕ) : Prop where
  report : ∀ j ∈ U, nodeIsByz j = false → ((impl f).node st j).fast.vote = some (some v) ∨
    ∃ L, ((impl f).node st j).fast.grp.row = some (S,L)
  pair : ∀ j ∈ U, ∀ k ∈ U, j ∈ rowKeep S → k ∈ rowKeep S → j ≠ k →
    nodeIsByz j = false → nodeIsByz k = false → ∀ L K,
      ((impl f).node st j).fast.grp.row = some (S,L) →
      ((impl f).node st k).fast.grp.row = some (S,K) → pairChoice S j L k K = some v

theorem Certified.view {st : (impl f).State} {S : List ℕ} {v : ConsensusVal}
    (C : Certified st (S,v)) : CommitView st S v S :=
  ⟨C.report, fun j _ k _ => fun hj hk => C.pair j hj k hk⟩

theorem mem_mixedSupport {V R : List ℕ} {j : ℕ} :
    j ∈ mixedSupport V R ↔ j ∈ participants ∧ (j ∈ V ∨ j ∈ R) := by
  simp [mixedSupport,canonNodes,inNats_iff]

theorem Fast.mem_mixedVoters {F : Fast} {S : List ℕ} {v : ConsensusVal} {j : ℕ} :
    j ∈ F.mixedVoters S v ↔ j ∈ participants ∧
      (j ∈ F.voters (isVoteFor v) ∨ ∃ L, (j,L) ∈ F.matchingRows S v) := by
  simp only [Fast.mixedVoters,mem_mixedSupport,List.mem_map]
  constructor
  · rintro ⟨hj,hv | ⟨⟨k,L⟩,hm,rfl⟩⟩
    · exact ⟨hj,.inl hv⟩
    · exact ⟨hj,.inr ⟨L,hm⟩⟩
  · rintro ⟨hj,hv | ⟨L,hL⟩⟩
    · exact ⟨hj,.inl hv⟩
    · exact ⟨hj,.inr ⟨(j,L),hL,rfl⟩⟩

theorem Fast.mem_matchingRows {F : Fast} {S : List ℕ} {v : ConsensusVal} {j : ℕ} {L : List ConsensusVal} :
    (j,L) ∈ F.matchingRows S v ↔
      ((j,(S,L)) ∈ F.grp.rowMsgs ∧ j ∈ rowKeep S) ∧ rowMatches S j L v = true := by
  simp only [Fast.matchingRows,List.mem_filter,Fast.mem_lists]

theorem HybridCertified.row_key {st : (impl f).State} {S : List ℕ} {v : ConsensusVal} {F : Fast}
    (C : HybridCertified st (S,v) F) (G : GroupInv st) {j : ℕ} (hj : j ∈ F.mixedVoters S v)
    (hh : nodeIsByz j = false) {L : List ConsensusVal}
    (hL : ((impl f).node st j).fast.grp.row = some (S,L)) : (j,L) ∈ F.matchingRows S v := by
  rcases (Fast.mem_mixedVoters.1 hj).2 with hv | ⟨K,hK⟩
  · have bad := C.voter j hv hh
    rw [(G.row j _ hL).1] at bad
    cases bad
  · have he := C.row j K (Fast.mem_matchingRows.1 hK).1.1 hh
    rw [hL] at he
    cases he
    exact hK

theorem HybridCertified.view {st : (impl f).State} {S : List ℕ} {v : ConsensusVal} {F : Fast}
    (C : HybridCertified st (S,v) F) (G : GroupInv st) : CommitView st S v (F.mixedVoters S v) := by
  refine ⟨?_, ?_⟩
  · intro j hj hh
    rcases (Fast.mem_mixedVoters.1 hj).2 with hv | ⟨L,hL⟩
    · exact .inl (C.voter j hv hh)
    · exact .inr ⟨L,C.row j L (Fast.mem_matchingRows.1 hL).1.1 hh⟩
  · intro j hj k hk _ _ hne hjh hkh L K hL hK
    exact (Fast.hybrid_spec C.checked).2.2 j L (C.row_key G hj hjh hL) k K (C.row_key G hk hkh hK) hne

theorem CommitEvidence.supported {st : (impl f).State} {S : List ℕ} {v : ConsensusVal}
    (G : GroupInv st) (hq : IsQuorum S) (C : CommitEvidence st (S,v)) :
    ∃ U, IsQuorum U ∧ CommitView st S v U := by
  rcases C with C | ⟨F,C⟩
  · exact ⟨S,hq,C.view⟩
  · exact ⟨_,(Fast.hybrid_spec C.checked).1,C.view G⟩

/-- Two support views sharing one honest report either agree or use that sender's same row. -/
theorem CommitView.shared {st : (impl f).State} (G : GroupInv st)
    {S T U W : List ℕ} {v w : ConsensusVal} (C : CommitView st S v U) (B : CommitView st T w W)
    {j : ℕ} (hj : j ∈ U) (hk : j ∈ W) (hh : nodeIsByz j = false) :
    v = w ∨ ∃ L, S = T ∧ ((impl f).node st j).fast.grp.row = some (S,L) := by
  rcases C.report j hj hh with hv | ⟨L,hL⟩ <;> rcases B.report j hk hh with hw | ⟨K,hK⟩
  · rw [hv] at hw
    exact .inl (Option.some.inj (Option.some.inj hw))
  · rw [(G.row j _ hK).1] at hv
    cases hv
  · rw [(G.row j _ hL).1] at hw
    cases hw
  · have he := Option.some.inj (hL.symm.trans hK)
    exact .inr ⟨L,(Prod.mk.inj he).1,hL⟩

/-- After removing any one supporter, a super-quorum still intersects the other quorum honestly. -/
theorem super_overlap_two_honest (f : ℕ) [StandardConfig f] {U W : List ℕ} (hs : U.Sublist participants)
    (hu : IsQuorum U) (hl : superQuorumSize ≤ U.length) (hw : IsQuorum W) :
    ∃ j ∈ U, ∃ k ∈ U, j ∈ W ∧ k ∈ W ∧ j ≠ k ∧
      nodeAssump j = .honest ∧ nodeAssump k = .honest := by
  obtain ⟨j,hj,hjw,hh⟩ := quorum_overlap_exists_honest hu hw
  have hn := (byzantine_participant_nodup f).sublist hs
  have he : (U.erase j).Sublist U := List.erase_sublist
  have hle := List.length_erase_of_mem hj
  rw [das_superQuorumSize_eq f hu] at hl
  have hq : IsQuorum (U.erase j) :=
    (byzantine_quorum_iff f _ (he.trans hs).subset (hn.sublist he)).2 (by omega)
  obtain ⟨k,hk,hkw,hkh⟩ := quorum_overlap_exists_honest hq hw
  exact ⟨j,hj,k,he.subset hk,hjw,hkw,fun e => by subst k; exact hn.not_mem_erase hk,hh,hkh⟩

theorem HybridCertified.eq_view {st : (impl f).State} (G : GroupInv st)
    {S T W : List ℕ} {v w : ConsensusVal} {F : Fast} (C : HybridCertified st (S,v) F)
    (B : CommitView st T w W) (hw : IsQuorum W) : v = w := by
  have ch := Fast.hybrid_spec C.checked
  obtain ⟨j,hj,k,hk,hjw,hkw,hne,hjh,hkh⟩ := super_overlap_two_honest (f := f)
    (show (F.mixedVoters S v).Sublist participants from List.filter_sublist) ch.1 ch.2.1 hw
  have hjb := (node_is_byz_false j).2 hjh
  have hkb := (node_is_byz_false k).2 hkh
  rcases (C.view G).shared G B hj hjw hjb with e | ⟨L,e,hL⟩
  · exact e
  subst T
  rcases (C.view G).shared G B hk hkw hkb with e | ⟨K,_,hK⟩
  · exact e
  have hjr := (Fast.mem_matchingRows.1 (C.row_key G hj hjb hL)).1.2
  have hkr := (Fast.mem_matchingRows.1 (C.row_key G hk hkb hK)).1.2
  exact Option.some.inj (((C.view G).pair j hj k hk hjr hkr hne hjb hkb L K hL hK).symm.trans
    (B.pair j hjw k hkw hjr hkr hne hjb hkb L K hL hK))

/-- Validity requires an honest vote or the original value in an honest full row. -/
theorem das_commit_report {st : (impl f).State} (hval : (impl f).sem.ValidState st) {n : ℕ}
    {v : ConsensusVal} (h : ((impl f).node st n).fast.grp.state = some (some v)) :
    ∃ j ∈ participants, nodeAssump j = .honest ∧
      (((impl f).node st j).fast.vote = some (some v) ∨
        ∃ c, ((impl f).node st j).fast.grp.row = some c ∧ compactReporter c.1 j = false ∧ v ∈ c.2) := by
  have G := das_groupInv hval
  obtain ⟨-, S, hq, C⟩ := G.commit n v h
  rcases C with C | ⟨F,C⟩
  · obtain ⟨i,hi,hh⟩ := quorum_exists_honest (rowKeep_quorum hq)
    rcases C.keep i hi ((node_is_byz_false i).2 hh) with hv | ⟨L,hL,hm⟩
    · exact ⟨i,(mem_rowKeep_mem hi).1,hh,.inl hv⟩
    obtain ⟨j,hj,k,hk,hne,hjh,hkh⟩ := das_rowKeep_two_honest f (G.row i _ hL).2.2.2.2.2 hq
    obtain ⟨a,ha,hah,hf⟩ : ∃ a ∈ rowKeep S, nodeAssump a = .honest ∧ compactReporter S a = false := by
      rcases compact_unique (S := S) hne with hc | hc
      · exact ⟨j,hj,hjh,hc⟩
      · exact ⟨k,hk,hkh,hc⟩
    exact ⟨a,(mem_rowKeep_mem ha).1,hah,(C.keep a ha ((node_is_byz_false a).2 hah)).imp id
      fun ⟨K,hK,hm⟩ => ⟨_,hK,hf,hm hf⟩⟩
  · have ch := Fast.hybrid_spec C.checked
    obtain ⟨j,hj,k,hk,_,_,hne,hjh,hkh⟩ := super_overlap_two_honest (f := f)
      (show (F.mixedVoters S v).Sublist participants from List.filter_sublist) ch.1 ch.2.1 ch.1
    obtain ⟨a,ha,hah,hf⟩ : ∃ a ∈ F.mixedVoters S v, nodeAssump a = .honest ∧ compactReporter S a = false := by
      rcases compact_unique (S := S) hne with hc | hc
      · exact ⟨j,hj,hjh,hc⟩
      · exact ⟨k,hk,hkh,hc⟩
    have hb := (node_is_byz_false a).2 hah
    refine ⟨a,(Fast.mem_mixedVoters.1 ha).1,hah,?_⟩
    rcases (C.view G).report a ha hb with hv | ⟨L,hL⟩
    · exact .inl hv
    · have hm := (Fast.mem_matchingRows.1 (C.row_key G ha hb hL)).2
      exact .inr ⟨_,hL,hf,mem_of_isValid (by simpa [rowMatches,hf] using hm)⟩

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
      ∃ c, ((impl f).node st j).fast.grp.row = some c ∧ compactReporter c.1 j = false ∧ v ∈ c.2) :
    j ∈ participants ∧ v ∈ ((impl f).node st j).validVotes ∧ FastProposed f st v := by
  rcases h with h | ⟨c, h1, hc, h2⟩
  · exact (das_fastInv hval).vote j v h
  · obtain ⟨-, -, h3, -, h4, h5⟩ := (das_groupInv hval).row j c h1
    exact ⟨h3, h4 hc h2, .inr (.inr h5)⟩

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
  rcases hc with hb | ⟨-, hb, -⟩ | ⟨-, hc | ⟨hc, -⟩⟩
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

/-- The honest nodes that have committed have committed to the same value. An honest member of both groups has
voted for both values; or it has cast its only row, so that the groups are the same. Then another honest member
has voted for both values, or the two rows have one smallest common value. -/
theorem das_commit_uniq {st : (impl f).State} (hval : (impl f).sem.ValidState st) {n n' : ℕ}
    {v v' : ConsensusVal} (h : ((impl f).node st n).fast.grp.state = some (some v))
    (h' : ((impl f).node st n').fast.grp.state = some (some v')) : v = v' := by
  have G := das_groupInv hval
  obtain ⟨-, S, hq, C⟩ := G.commit n v h
  obtain ⟨-, S', hq', C'⟩ := G.commit n' v' h'
  rcases C with C | ⟨F,C⟩
  case inr =>
    rcases C' with B | ⟨P,B⟩
    · exact C.eq_view G B.view hq'
    · exact C.eq_view G (B.view G) (Fast.hybrid_spec B.checked).1
  rcases C' with C' | ⟨F,B⟩
  case inr => exact (B.eq_view G C.view hq).symm
  -- a common honest member that has voted has voted for both values
  have key : ∀ j ∈ S, j ∈ S' → nodeIsByz j = false → v = v' ∨
      ∃ L L', ((impl f).node st j).fast.grp.row = some (S, L) ∧
        ((impl f).node st j).fast.grp.row = some (S', L') := fun j hj hj' hb => by
    rcases C.report j hj hb with h1 | ⟨L, h1⟩ <;> rcases C'.report j hj' hb with h2 | ⟨L', h2⟩
    · rw [h1] at h2
      exact .inl (Option.some.inj (Option.some.inj h2))
    · rw [(G.row j _ h2).1] at h1
      cases h1
    · rw [(G.row j _ h1).1] at h2
      cases h2
    · exact .inr ⟨L, L', h1, h2⟩
  obtain ⟨j, hj, hj', hjh⟩ := quorum_overlap_exists_honest hq hq'
  have hjb := (node_is_byz_false j).2 hjh
  rcases key j hj hj' hjb with h1 | ⟨L, L', h1, h2⟩
  · exact h1
  have e0 : (S, L) = (S', L') := Option.some.inj (h1.symm.trans h2)
  have hS : S = S' := (Prod.mk.inj e0).1
  obtain ⟨a, ha, k, hk, hne, hah, hkh⟩ :=
    das_rowKeep_two_honest f (G.row j _ h1).2.2.2.2.2 hq
  have hab := (node_is_byz_false a).2 hah
  have hkb := (node_is_byz_false k).2 hkh
  rcases key a (mem_rowKeep_mem ha).2 (hS ▸ (mem_rowKeep_mem ha).2) hab with h3 | ⟨La, _, h3, _⟩
  · exact h3
  rcases key k (mem_rowKeep_mem hk).2 (hS ▸ (mem_rowKeep_mem hk).2) hkb with h4 | ⟨Lk, _, h4, _⟩
  · exact h4
  subst S'
  have e1 := C.pair a ha k hk hne hab hkb La Lk h3 h4
  have e2 := C'.pair a ha k hk hne hab hkb La Lk h3 h4
  exact Option.some.inj (e1.symm.trans e2)

/-- If a node knows that `v` is decided by the group, some node committed to `v`. -/
theorem das_decided_honest {st : (impl f).State} (hval : (impl f).sem.ValidState st) {m : ℕ}
    {v : ConsensusVal} (h : ((impl f).node st m).fast.grp.Decided v) :
    ∃ k, ((impl f).node st k).fast.grp.state = some (some v) := by
  rcases h.1 with hs | hw
  · exact ⟨m, hs⟩
  · obtain ⟨k, hk, hkh⟩ := weak_quorum_exists_honest hw
    obtain ⟨-, o, h1, h2⟩ := Group.mem_states.1 hk
    have hs := (das_groupInv hval).stateRecv m _ h1 ((node_is_byz_false k).2 hkh)
    rw [isVoteFor_iff.1 h2] at hs
    exact ⟨k, hs⟩

/-- A value decided by the group at some node cannot be dead at any node. -/
theorem das_decided_not_dead {st : (impl f).State} (hval : (impl f).sem.ValidState st) {m n : ℕ}
    {v : ConsensusVal} (h : ((impl f).node st m).fast.grp.Decided v) :
    ¬ ((impl f).node st n).fast.grp.Dead v := by
  intro hd
  have G := das_groupInv hval
  obtain ⟨k0, hk0⟩ := das_decided_honest hval h
  obtain ⟨j, hj1, hj2, hjh⟩ := quorum_overlap_exists_honest h.2 hd
  have hjb := (node_is_byz_false j).2 hjh
  have hjs : ((impl f).node st j).fast.grp.state = some (some v) := by
    have hj1' := (List.mem_filter.1 hj1).2
    rw [Bool.or_eq_true] at hj1'
    rcases hj1' with hs | ha
    · obtain ⟨-, o, h1, h2⟩ := Group.mem_states.1 ((inNats_iff _ _).1 hs)
      have e := G.stateRecv m _ h1 hjb
      rw [isVoteFor_iff.1 h2] at e
      exact e
    · obtain ⟨w, hw⟩ := G.ackRecv m _ ((inNats_iff _ _).1 ha) hjb
      rw [das_commit_uniq hval hw hk0] at hw
      exact hw
  obtain ⟨-, o, h1, h2⟩ := Group.mem_states.1 hj2
  have e := G.stateRecv n _ h1 hjb
  have eo : o = some v := Option.some.inj (e.symm.trans hjs)
  rw [eo, isVoteFor_iff.2 rfl] at h2
  cases h2

/-- If a node knows that `v` is decided by the group, then no honest node has another candidate. -/
theorem das_cand_of_group {st : (impl f).State} (hval : (impl f).sem.ValidState st) {m : ℕ}
    {v : ConsensusVal} (h : ((impl f).node st m).fast.grp.Decided v)
    {n : ℕ} {w : ConsensusVal} (_hh : nodeAssump n = .honest)
    (hc : ((impl f).node st n).fast.lock.cand = some w) : w = v := by
  have hdead := das_decided_not_dead hval (n := n) h
  rcases ((das_lockInv hval).cand n w hc).2 with hs | ⟨-, -, hc⟩ | ⟨hc, -⟩
  · obtain ⟨k, hk⟩ := das_decided_honest hval h
    exact das_commit_uniq hval hs hk
  · by_contra hne
    exact hdead (hc v (Ne.symm hne))
  · exact absurd (hc v) hdead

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
  rcases h with h | h | h | h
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
the states, votes, and rows of all honest nodes. -/
theorem das_candInput_ne_none {st : (impl f).State} (hval : (impl f).sem.ValidState st) {n : ℕ}
    (hs : ((impl f).node st n).fast.grp.state ≠ none)
    (hssent : ((impl f).node st n).fast.grp.stateSent = true)
    (ht : ((impl f).node st n).troInput 0 ≠ none)
    (hss : ∀ k ∈ participants, nodeIsByz k = false →
      ∃ o, (k, o) ∈ ((impl f).node st n).fast.grp.stateMsgs)
    (hvv : ∀ j v, nodeIsByz j = false → ((impl f).node st j).fast.grp.state = some (some v) →
      v ∈ ((impl f).node st n).validVotes)
    (hvs : ∀ k ∈ participants, nodeIsByz k = false →
      ∃ o, (k, o) ∈ ((impl f).node st n).fast.voteMsgs)
    (hrs : ∀ k ∈ participants, nodeIsByz k = false → ∀ r,
      ((impl f).node st k).fast.grp.row = some r →
        ∃ c, (k, c) ∈ ((impl f).node st n).fast.grp.rowMsgs) :
    ((impl f).node st n).candInput ≠ none := by
  have G := das_groupInv hval
  -- an open commit value is that of an honest node
  have hopen : ∀ v ∈ ((impl f).node st n).fast.grp.open,
      ∃ k, nodeIsByz k = false ∧ ((impl f).node st k).fast.grp.state = some (some v) := fun v hv => by
    by_contra hne
    have h1 := (List.mem_filter.1 hv).2
    rw [isQuorumB_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h1
    refine h1 (is_quorum_superset honest_set_quorum fun k hk => ?_)
    obtain ⟨hk1, hk2⟩ := (honest_set_correct k).1 hk
    have hkb := (node_is_byz_false k).2 hk2
    obtain ⟨o, ho⟩ := hss k hk1 hkb
    refine Group.mem_states.2 ⟨hk1, o, ho, ?_⟩
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro hvo
    have h2 := G.stateRecv n _ ho hkb
    rw [isVoteFor_iff.1 hvo] at h2
    exact hne ⟨k, hkb, h2⟩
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
    · next v l ho =>
      rw [ho] at hopen
      obtain ⟨k, hkb, hk⟩ := hopen v List.mem_cons_self
      rw [if_pos]
      · simp
      rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, isWeakQuorumB_eq, decide_eq_true_iff]
      refine ⟨⟨isValid_iff.2 (hvv k v hkb hk), fun w hw => ?_⟩, ?_⟩
      · obtain ⟨k', -, hk'⟩ := hopen w (List.mem_cons_of_mem _ hw)
        rw [das_commit_uniq hval hk' hk]
        exact isVoteFor_iff.2 rfl
      · obtain ⟨-, S, h1, C⟩ := G.commit k v hk
        obtain ⟨U,hU,C⟩ := C.supported G h1
        obtain ⟨wq, hwq, hsub, hhon⟩ := quorum_exists_honest_weak_quorum hU
        refine is_weak_quorum_superset hwq fun j hj => ?_
        obtain ⟨hj1, hj2⟩ := hhon j hj
        have hjb := (node_is_byz_false j).2 hj2
        refine Fast.mem_backers.2 ⟨hj1, ?_⟩
        rcases C.report j (hsub hj) hjb with h2 | ⟨L, h2⟩
        · obtain ⟨o, ho⟩ := hvs j hj1 hjb
          have e := (das_fastInv hval).voteRecv n _ ho hjb
          rw [h2] at e
          cases e
          exact .inl ho
        · exact .inr (hrs j hj1 hjb _ h2)
  · next hne1 hne2 =>
    cases hst : ((impl f).node st n).fast.grp.state with
    | none => exact absurd hst hs
    | some o =>
      cases o with
      | none => exact absurd hst (by simp at hne1; exact hne1)
      | some v => exact absurd hssent (hne2 v hst)

/-- The nodes that know that a value is decided know the same one. -/
theorem das_sure_uniq {st : (impl f).State} (hval : (impl f).sem.ValidState st) {m m' : ℕ}
    {v v' : ConsensusVal} (h : ((impl f).node st m).Sure v)
    (h' : ((impl f).node st m').Sure v') : v = v' := by
  have hvg : ∀ {m m' : ℕ} {v w : ConsensusVal},
      (∀ j ∈ participants, (j, some v) ∈ ((impl f).node st m).fast.voteMsgs) →
      ((impl f).node st m').fast.grp.Decided w → v = w := by
    intro m m' v w hv hw
    obtain ⟨i, hi⟩ := das_decided_honest hval hw
    obtain ⟨j, hj, hjh, h1⟩ := das_commit_report hval hi
    have h2 := (das_fastInv hval).voteRecv m _ (hv j hj) ((node_is_byz_false j).2 hjh)
    rcases h1 with h1 | ⟨c, h1, -⟩
    · rw [h1] at h2
      exact (Option.some.inj (Option.some.inj h2)).symm
    · rw [((das_groupInv hval).row j c h1).1] at h2
      cases h2
  rcases h with h | h | h <;> rcases h' with h' | h' | h'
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
  · obtain ⟨j, hj⟩ := das_decided_honest hval h
    obtain ⟨j', hj'⟩ := das_decided_honest hval h'
    exact das_commit_uniq hval hj hj'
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
  rcases hc with hs | ⟨hv, hb, -⟩ | ⟨-, h | ⟨-, h⟩⟩
  · obtain ⟨j, -, hjh, h1⟩ := das_commit_report hval hs
    exact ⟨j, hjh, .inr (das_report_origin hval h1)⟩
  · obtain ⟨j, -, -, h1⟩ := das_backers_report hval hb
    have hfp : FastProposed f st v := by
      rcases h1 with h1 | ⟨c, h1⟩
      · exact ((das_fastInv hval).vote j v h1).2.2
      · exact .inr (.inr ((das_groupInv hval).row j c h1).2.2.2.2.2)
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
