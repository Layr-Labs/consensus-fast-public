import ConsensusCandidate.Specs.Symbolic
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
    (v ∈ s.validVotes ∧ s.fast.Enough v ∧
      (participants.length = 7 → Symbolic.OpenGate s.fast.signal v) ∧
      ∀ c : Ballot, IsQuorum c.1 → c.2 ≠ v → s.fast.Dead c) ∨
    ((∀ c : Ballot, IsQuorum c.1 → s.fast.Dead c) ∧
      ((s.fast.vote = some (some v) ∧
        (s.fast.endorsements.symbolic = false ∨ Symbolic.Kept s.fast.signal v)) ∨
      (s.fast.vote = some none ∧ s.troInput 0 = some v) ∨ Symbolic.Triple s.fast.signal v))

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
      · rw [hq] at he; exact absurd he.symm encodeHint_ne_253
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
      · rw [hq] at he; exact absurd he.symm encodeHint_ne_253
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
      · rw [hq] at he; exact absurd he.symm encodeHint_ne_253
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
        have hex := Fast.signal_extends (signal_reports_mono hstep n)
        rcases (ih.cand n v h).2 with ⟨b, h1, h2⟩ | ⟨h0, h1, hg, h2⟩ | ⟨h1, h2⟩
        · exact .inl ⟨b, M'.2.1 _ h1, h2⟩
        · exact .inr (.inl ⟨das_valid_vote_mono (.single hstep) n h0, Fast.enough_mono
            (step_voteMsgs_mono hstep n) M'.2.2.1 M'.2.2.2.1 v h1,
            fun h7 => (hg h7).mono hex,
            fun c hc hne => (h2 c hc hne).mono M'.2.2.2.1 (step_closures hstep n)⟩)
        · refine .inr (.inr ⟨fun c hc => (h1 c hc).mono M'.2.2.2.1 (step_closures hstep n), ?_⟩)
          rcases h2 with ⟨hw, hk⟩ | ⟨hb,ht⟩ | ht
          · have hsome : ((impl f).node st n).fast.vote.isSome = true := by rw [hw]; rfl
            exact .inl ⟨step_vote_mono hstep hw, hk.imp
              (fun hno => (step_classification hstep hsome).2.trans hno)
              (fun hkept => hkept.mono hex)⟩
          · exact .inr (.inl ⟨step_vote_mono hstep hb, htro ht⟩)
          · exact .inr (.inr (ht.mono hex))
      rcases step_lock hstep n with e1 | ⟨hn, ⟨e0, e1⟩ | ⟨msg, hm, e1⟩⟩
      · rw [e1] at h
        exact hold h
      · rw [e1] at h
        rcases Lock.send_cand h with h | ⟨-, h⟩
        · exact hold h
        · refine ⟨hn, ?_⟩
          unfold Node.CandFrom
          rw [e0]
          rcases Node.candInput_spec f h with h | h | ⟨h0, h | ⟨h1, h2⟩ | ht⟩
          · exact .inl h
          · exact .inr (.inl ⟨das_valid_vote_mono (.single hstep) n h.1, h.2⟩)
          · exact .inr (.inr ⟨h0, .inl h⟩)
          · have h3 : ((impl f).node st n).troInput 0 = some v := h2
            refine .inr (.inr ⟨h0, .inr (.inl ⟨?_, htro h3⟩)⟩)
            have h4 : (((impl f).node st n).troOutputs.lookup 0).isSome = true := by
              unfold Node.troInput at h3
              obtain ⟨out, ho, -⟩ := Option.bind_eq_some_iff.1 h3
              rw [ho]
              rfl
            obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 (Node.fastSend_vote_tro (nid := n) h4).1
            cases o with
            | none => exact ho
            | some w => exact absurd ho (h1 w)
          · exact .inr (.inr ⟨h0, .inr (.inr ht)⟩)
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

/-- The node knows that `v` is decided: it has a receipt for 4, a relayed switch, a symbolic shortcut, votes for `v` from all participants, a commit to `v` made by
all members of its group, or it knows it from the lock. -/
def Node.Sure (v : ConsensusVal) (s : Node) : Prop :=
  s.fast.OfferedDecision v ∨ s.fast.Relayed v ∨ s.fast.Shortcut v ∨
  (∀ n ∈ participants, (n, some v) ∈ s.fast.voteMsgs) ∨
    (∃ b, b.2 = v ∧ s.fast.GrpDecided b) ∨ s.fast.lock.Sure v

omit [ConsensusNodeAssump] [AsksConfig] [TroConfig] [ConsensusAssump] in
theorem Node.sure_of_decided {s : Node} {v : ConsensusVal} (h : s.fast.decided = some v) :
    s.Sure v := by
  unfold Fast.decided at h
  rcases ho : s.fast.offerChoice with _ | u
  case some =>
    rw [ho] at h
    cases h
    exact .inl (Fast.offerChoice_spec ho)
  rw [ho] at h
  right
  change (s.fast.relay <|> (s.fast.shortcut <|> (s.fast.unanimous <|> (s.fast.grpDecided.map Prod.snd <|>
      (s.fast.lock.unanimous <|> s.fast.lock.decided))))) = some v at h
  rcases hr : s.fast.relay with _ | z
  case some =>
    rw [hr] at h
    cases h
    exact .inl (Fast.relay_spec hr)
  rw [hr] at h
  right
  change (s.fast.shortcut <|> (s.fast.unanimous <|> (s.fast.grpDecided.map Prod.snd <|>
      (s.fast.lock.unanimous <|> s.fast.lock.decided)))) = some v at h
  rcases ht : s.fast.shortcut with _ | x
  · rw [ht] at h
    change (s.fast.unanimous <|> (s.fast.grpDecided.map Prod.snd <|>
      (s.fast.lock.unanimous <|> s.fast.lock.decided))) = some v at h
    right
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
  · rw [ht] at h
    cases h
    exact .inl (Fast.shortcut_spec ht)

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
    split_ifs with hc
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      have hne : canonNodes S ≠ [] := by intro h; rw [h] at hc; simp at hc
      rw [List.length_erase_of_mem (minHintNode_mem hne)]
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
    split_ifs with hc
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      have hne : rowKeep S ≠ [] := by intro h; rw [h] at hc; simp at hc
      rw [List.length_erase_of_mem (minHintNode_mem hne)]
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

/-- In a standard configuration with `participants.length = 7`, `f = 2`. -/
theorem f_eq_two_of_len7 (f : ℕ) [StandardConfig f] (hpar : participants.length = 7) :
    f = 2 := by
  have hp := StandardConfig.participants_eq (f := f)
  rw [hp, List.length_range] at hpar
  omega

/-- Any sublist of `participants` is `Nodup`. -/
private theorem sublist_participants_nodup (f : ℕ) [StandardConfig f] {L : List ℕ}
    (hsub : L.Sublist participants) : L.Nodup := by
  rw [StandardConfig.participants_eq (f := f)] at hsub
  exact List.nodup_range.sublist hsub

/-- Any sublist of `participants` of length at least `f + 1` is a weak quorum. -/
private theorem sublist_isWeakQuorum (f : ℕ) [StandardConfig f] {L : List ℕ}
    (hsub : L.Sublist participants) (hlen : f + 1 ≤ L.length) : IsWeakQuorum L := by
  rw [StandardConfig.participants_eq (f := f)] at hsub
  refine ⟨L.take (f + 1), ?_, List.take_subset _ _⟩
  rw [StandardConfig.weak_quorums_eq (f := f), List.mem_sublistsLen]
  exact ⟨(List.take_sublist _ _).trans hsub, by rw [List.length_take]; omega⟩

/-- Any sublist of `participants` of length at least `2 * f + 1` is a quorum. -/
private theorem sublist_isQuorum (f : ℕ) [StandardConfig f] {L : List ℕ}
    (hsub : L.Sublist participants) (hlen : 2 * f + 1 ≤ L.length) : IsQuorum L := by
  rw [StandardConfig.participants_eq (f := f)] at hsub
  refine ⟨L.take (2 * f + 1), ?_, List.take_subset _ _⟩
  rw [StandardConfig.quorums_eq (f := f), List.mem_sublistsLen]
  exact ⟨(List.take_sublist _ _).trans hsub, by rw [List.length_take]; omega⟩

/-- Inclusion-exclusion lower bound on the intersection of two sublists of `participants`. -/
private theorem sublist_inter_length (f : ℕ) [StandardConfig f] {A B : List ℕ}
    (hA : A.Sublist participants) (hB : B.Sublist participants) :
    A.length + B.length - participants.length ≤ (A.filter fun j => inNats j B).length := by
  have hndA := sublist_participants_nodup f hA
  have hndB := sublist_participants_nodup f hB
  have hsplit : ∀ (p : ℕ → Bool) (l : List ℕ),
      (l.filter p).length + (l.filter fun x => !p x).length = l.length := by
    intro p l; induction l with
    | nil => simp
    | cons a t ih => cases hp : p a <;> simp [hp] <;> omega
  have hpartA := hsplit (fun j => inNats j B) A
  have hpartP := hsplit (fun j => inNats j B) participants
  have hBinP : B.length ≤ (participants.filter fun j => inNats j B).length := by
    refine hndB.length_le_of_subset fun j hj =>
      List.mem_filter.2 ⟨hB.subset hj, (inNats_iff _ _).2 hj⟩
  have hnotSub : (A.filter fun j => !inNats j B).length ≤
      (participants.filter fun j => !inNats j B).length := by
    refine (hndA.filter _).length_le_of_subset fun j hj => ?_
    obtain ⟨hjA, hjn⟩ := List.mem_filter.1 hj
    exact List.mem_filter.2 ⟨hA.subset hjA, hjn⟩
  omega

/-- For `participants.length = 7` (`f = 2`), any quorum `S` satisfies `|rowKeep S| = 4`. -/
private theorem das_rowKeep_len7 (f : ℕ) [StandardConfig f]
    (hpar : participants.length = 7) {S : List ℕ} (hq : IsQuorum S) :
    (rowKeep S).length = 4 := by
  have hf2 := f_eq_two_of_len7 f hpar
  obtain ⟨-, -, hclen, hrlen⟩ := das_rowKeep_props f hq
  omega

/-- The immutable part of the fast path used by the symbolic shortcut.
A row sender is a possible backer. A positive sender can only back its vote. -/
def das_symFacts {st : (impl f).State} (hval : (impl f).sem.ValidState st) :
    Symbolic.Facts ConsensusVal where
  vote i x := ((impl f).node st i).fast.vote = some (some x)
  back i x := ((impl f).node st i).fast.vote = some (some x) ∨
    ∃ r, ((impl f).node st i).fast.grp.row = some r
  mark i o := ((impl f).node st i).fast.vote.isSome = true ∧
    ((impl f).node st i).fast.endorsements.mark = o
  symbol x := ((impl f).node st 1).fast.endorsements.symbolic = true ∧
    ((impl f).node st 1).fast.vote = some (some x)
  advert x := ((impl f).node st 0).fast.endorsements.advertised = some x
  vote_back := by
    intro i x y _ hx hb
    rcases hb with hy | ⟨r, hr⟩
    · exact Option.some.inj (Option.some.inj (hy.symm.trans hx))
    · rw [((das_groupInv hval).row i r hr).1] at hx
      cases hx
  vote_support := fun _ _ _ h => .inl h
  positive := fun i x _ h => ((das_signals hval).positive i x h.2).1
  exclusive := by
    intro i x _ h hn
    have he := h.2.symm.trans hn.2
    cases he
  issued := by
    intro x _ h
    obtain ⟨_, v, hv⟩ := (das_signals hval).symbol 1 h.1
    have hvote := ((das_signals hval).positive 1 v hv).1
    have he : v = x := Option.some.inj (Option.some.inj (hvote.symm.trans h.2))
    subst v
    exact ⟨by simp [h.2], hv⟩
  source := fun i x _ hh hm =>
    das_advertised hval i ((das_signals hval).positive i x hm.2).2
      ((node_is_byz_false 0).2 hh)
  unique := fun _ _ _ hx hy => Option.some.inj (hy.symm.trans hx)

/-- The concrete projection includes the sender's immutable original
row. An alternative interpretation by a receiver is never a change
to that sender's report. -/
def das_strictFacts {st : (impl f).State} (hval : (impl f).sem.ValidState st) :
    Strict.Facts ConsensusVal where
  vote := (das_symFacts hval).vote
  row i u := ∃ d, ((impl f).node st i).fast.grp.row = some (u, d)
  mark := (das_symFacts hval).mark
  advert := (das_symFacts hval).advert
  aux i x := ((impl f).node st i).fast.endorsements.advertised = some x ∧
    x ∈ ((impl f).node st i).validVotes
  aux_unique := fun _ _ _ _ hx hy => Option.some.inj (hx.1.symm.trans hy.1)
  key := strictKey
  vote_unique := fun _ _ _ _ hx hy => Option.some.inj (Option.some.inj (hx.symm.trans hy))
  row_unique := by
    rintro i u v _ ⟨a, ha⟩ ⟨b, hb⟩
    exact congrArg Prod.fst (Option.some.inj (ha.symm.trans hb))
  disjoint := by
    rintro i x u _ hx ⟨d, hd⟩
    have e : ((impl f).node st i).fast.vote = some (some x) := hx
    rw [((das_groupInv hval).row i _ hd).1] at e
    cases e
  positive := (das_symFacts hval).positive
  source := (das_symFacts hval).source
  unique := (das_symFacts hval).unique

/-- The guard for a provisional receipt is checked against the sender's
own vote and two exact row labels. All evidence persists. -/
theorem das_five {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {v : ConsensusVal} (h : ((impl f).node st 5).fast.endorsements.offered = some v) :
    Strict.Restricted4.Five (das_strictFacts hval) v := by
  induction hval with
  | init => simp [node_init, Node.init, Endorsements.init] at h
  | @step st st' hv hs ih =>
    let G := das_groupInv hv
    have M := fun n => step_grp_mono hs n fun b hb => by rw [(G.row n b hb).1]; simp
    suffices he : Strict.Restricted4.Five (das_strictFacts hv) v by
      refine ⟨fun hh => step_vote_mono hs (he.one hh), ?_, ?_,
        fun hh => step_vote_mono hs (he.five hh)⟩
      · intro hh
        obtain ⟨d, hd⟩ := he.two hh
        exact ⟨d, (M 2).1 _ hd⟩
      · intro hh
        obtain ⟨d, hd⟩ := he.three hh
        exact ⟨d, (M 3).1 _ hd⟩
    rcases step_fast hs 5 with he | ⟨-, he | ⟨msg, -, he⟩⟩
    · rw [he] at h; exact ih h
    · rw [he, Node.fastSend_offered] at h
      split at h
      · exact ih h
      · obtain ⟨-, -, -, -, -, h5, h1, ⟨a, h2⟩, ⟨b, h3⟩⟩ := Node.freshOffer_spec h
        exact ⟨fun hh => (das_fastInv hv).voteRecv 5 _ h1 ((node_is_byz_false 1).2 hh),
          fun hh => ⟨a, G.rowRecv 5 _ h2 ((node_is_byz_false 2).2 hh)⟩,
          fun hh => ⟨b, G.rowRecv 5 _ h3 ((node_is_byz_false 3).2 hh)⟩, fun _ => h5⟩
    · rw [he, Node.handleMsg_offered] at h; exact ih h


/-- A local positive or report is recorded only by an honest step. -/
private theorem strict_receiver_honest {st : (impl f).State}
    (hval : (impl f).sem.ValidState st) {n : ℕ} {x : ConsensusVal}
    (h : (n, some x) ∈ ((impl f).node st n).fast.voteMsgs ∨
      ∃ r, ((impl f).node st n).fast.grp.row = some r) : nodeAssump n = .honest := by
  apply (node_is_byz_false n).1
  induction hval with
  | init => simp [node_init, Node.init] at h
  | @step st st' _ hs ih =>
    rcases step_fast_source hs n with e | ⟨_, hn, _⟩
    · rw [e] at h
      exact ih h
    · exact hn

/-- Project an ordinary certificate into the original facts. An honest
symbolic voter supplied the value if 0 is honest. Otherwise 0 is a
fault outside the roster, and the genuine reporters still intersect. -/
theorem das_strict_regular {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {n : ℕ} {b : Ballot} (hq : IsQuorum b.1)
    (h : ((impl f).node st n).fast.StrictRegular n b) :
    Strict.Regular (das_strictFacts hval) b.1 b.2 := by
  have V := das_fastInv hval
  have G := das_groupInv hval
  have S := das_signals hval
  let F := ((impl f).node st n).fast
  have resolve : ∀ i, nodeAssump i = .honest →
      i = 1 ∧ 0 ∉ b.1 ∧ F.endorsements.claim = true ∧ (0, b.2) ∈ F.inMsgs →
      (das_strictFacts hval).vote i b.2 ∨ (i = 1 ∧ 0 ∉ b.1 ∧ nodeAssump 0 ≠ .honest) := by
    rintro _ hh ⟨rfl, absent, claim, advertised⟩
    by_cases h0 : nodeAssump 0 = .honest
    · obtain ⟨_, v, mv⟩ := S.symbol 1 (S.claim n claim ((node_is_byz_false 1).2 hh))
      obtain ⟨hv, hin⟩ := S.positive 1 v mv
      have ok := (node_is_byz_false 0).2 h0
      have ev := das_advertised hval 1 hin ok
      have ex := das_advertised hval n advertised ok
      have e : v = b.2 := Option.some.inj (ev.symm.trans ex)
      rw [e] at hv
      exact .inl hv
    · exact .inr ⟨rfl, absent, h0⟩
  obtain ⟨self, primary, rows, w, hw, hsub, vote⟩ := h
  have honest : nodeAssump n = .honest := by
    rcases self with direct | ⟨_, _, y, _, hv, _⟩
    · exact strict_receiver_honest hval direct
    · exact strict_receiver_honest (x := y) hval (.inl hv)
  refine ⟨hq, fun h0 hh => das_advertised hval n (primary h0) ((node_is_byz_false 0).2 hh),
    fun i hi hh => ?_, w, hw, hsub, fun i hi hh => ?_⟩
  · have hb := (node_is_byz_false i).2 hh
    rcases rows i hi with hv | ⟨u, d, hr, ha⟩ | hs
    · exact .inl (V.voteRecv n _ hv hb)
    · exact .inr (.inl ⟨u, ⟨d, G.rowRecv n _ hr hb⟩,
        ha.map (fun j hv hh' => V.voteRecv n _ hv ((node_is_byz_false j).2 hh'))
          (fun _ e => e.symm ▸ honest)⟩)
    · exact (resolve i hh hs).imp_right (.inr ·)
  · rcases vote i hi with hv | hs | ⟨haux, h0, had, ⟨u, d⟩, hm⟩
    · exact .inl (V.voteRecv n _ hv ((node_is_byz_false i).2 hh))
    · refine (resolve i hh hs).imp_right (fun e => ⟨?_, e.2.1, .inl e.2.2⟩)
      have h1 : 1 ∈ b.1 := e.1 ▸ hsub hi
      simpa only [Strict.auxAt, if_pos h1] using e.1
    · have hb := (node_is_byz_false i).2 hh
      have hy := (das_advertInv hval).recv n (i, b.2) had hb
      have hvalid := V.recv n (i, b.2) had hb
      exact .inr ⟨haux, h0, .inr ⟨⟨hy.1, hvalid.1⟩, u, d, G.rowRecv n _ hm hb⟩⟩

/-- When the symbol cannot be read literally, the two checked lists
leave two genuine supporting members apart from 1. For recovery the
substitute voter must be known by name as well. -/
def AlternativeSupport {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    (x : ConsensusVal) : Prop :=
  ∃ q d y z, IsQuorum q ∧ 0 ∈ q ∧ 1 ∈ q ∧ d ∉ q ∧ d ∈ participants ∧
    IsQuorum (replaceOne q d) ∧ nodeAssump 0 ≠ .honest ∧ nodeAssump 1 = .honest ∧
    (das_symFacts hval).vote 1 y ∧ y ≠ z ∧
    (nodeAssump d = .honest → (das_symFacts hval).vote d z) ∧
    ∀ i ∈ q, i ≠ 1 → nodeAssump i = .honest → (das_symFacts hval).back i x

private theorem projectMask {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {n : ℕ} {q : List ℕ} {P T : ℕ → Prop} (h : ((impl f).node st n).fast.WithMask n q P)
    (hn : nodeAssump n = .honest) (lift : ∀ j, P j → nodeAssump j = .honest → T j)
    (i : ℕ) (hi : i ∈ q) (hh : nodeAssump i = .honest) :
    T i ∨ ∃ u, (das_strictFacts hval).row i u ∧
      Strict.Checked (das_strictFacts hval).key i u q (fun j => nodeAssump j = .honest → T j)
        (fun j => nodeAssump j = .honest) := by
  rcases h i hi with e | ⟨u, r, he, hr⟩
  · exact .inl (lift i e hh)
  exact .inr ⟨u, ⟨r, (das_groupInv hval).rowRecv n _ he ((node_is_byz_false i).2 hh)⟩,
    hr.map lift (fun _ e => e.symm ▸ hn)⟩

/-- Any two genuine row messages have their original labels even
when a faulty peer supplies several choices. No consistency between
messages from a faulty sender is required. -/
private theorem projectRigid {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {n : ℕ} {x : ConsensusVal} (h7 : participants.length = 7)
    (h0 : nodeAssump 0 ≠ .honest)
    (src : ∃ w, IsWeakQuorum w ∧ ∀ i ∈ w,
      i ≠ 1 ∧ (i, some x) ∈ ((impl f).node st n).fast.voteMsgs)
    (h : ((impl f).node st n).fast.PairCover x) :
    Strict.Rigid (das_strictFacts hval) x := by
  have V := das_fastInv hval
  have G := das_groupInv hval
  let F := das_strictFacts hval
  refine ⟨h0, ?_, ?_, ?_⟩
  · obtain ⟨w, hw, raw⟩ := src
    obtain ⟨i, hi, ih⟩ := weak_quorum_exists_honest hw
    have vx := V.voteRecv n _ (raw i hi).2 ((node_is_byz_false i).2 ih)
    have hi0 : i ≠ 0 := by rintro rfl; exact h0 ih
    exact ⟨i, (Strict.followers_mem f h7).2 ⟨(V.vote i _ vx).1, hi0, (raw i hi).1⟩, ih, vx⟩
  · intro i hi ih
    have ib := (node_is_byz_false i).2 ih
    rcases h i hi with hv | ⟨u, b, hr, _⟩
    · exact .inl (V.voteRecv n _ hv ib)
    · exact .inr ⟨u, b, G.rowRecv n _ hr ib⟩
  · intro i hi j hj hn ih jh u v hu hv
    have ib := (node_is_byz_false i).2 ih
    have jb := (node_is_byz_false j).2 jh
    rcases h i hi with hx | ⟨u', c, hr, more⟩
    · exact (F.disjoint i x u ih (V.voteRecv n _ hx ib) hu).elim
    rcases more j hj (Ne.symm hn) with hx | ⟨v', d, hs, apart⟩
    · exact (F.disjoint j x v jh (V.voteRecv n _ hx jb) hv).elim
    have eu := F.row_unique i u u' ih hu ⟨c, G.rowRecv n _ hr ib⟩
    have ev := F.row_unique j v v' jh hv ⟨d, G.rowRecv n _ hs jb⟩
    subst u' v'
    exact apart

/-- An honest primary fixes the symbolic vote, and a faulty symbolic
voter has no projection obligation. Only the other case needs the
second list. Its genuine members can use any literal vote for the
backup appearing in that list, but never the symbol. -/
private theorem projectDouble {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {n : ℕ} {b : Ballot} {z : ConsensusVal} (h7 : participants.length = 7) (hq : IsQuorum b.1)
    (h : ((impl f).node st n).fast.DoubleEvidence n b z) :
    (Strict.Double (das_strictFacts hval) b.1 b.2 ∧
      (Strict.Regular (das_strictFacts hval) b.1 b.2 ∨ AlternativeSupport hval b.2)) ∨
        Strict.Rigid (das_strictFacts hval) b.2 := by
  have V := das_fastInv hval
  have S := das_signals hval
  have honest := strict_receiver_honest hval h.self
  obtain ⟨w, hw, hsub, actual⟩ := h.source
  have literal : ∀ i ∈ w, nodeAssump i = .honest → (das_strictFacts hval).vote i b.2 :=
    fun i hi hh => V.voteRecv n _ (actual i hi).2 ((node_is_byz_false i).2 hh)
  have prim : nodeAssump 0 = .honest → (das_strictFacts hval).advert b.2 :=
    fun h0 => das_advertised hval n h.primary ((node_is_byz_false 0).2 h0)
  have read : nodeAssump 0 = .honest ∨ nodeAssump 1 ≠ .honest →
      Strict.Regular (das_strictFacts hval) b.1 b.2 := by
    intro e
    refine ⟨hq, fun _ h0 => prim h0, fun i hi hh => ?_, w, hw, hsub,
      fun i hi hh => .inl (literal i hi hh)⟩
    refine (projectMask hval (T := fun j => (das_strictFacts hval).vote j b.2)
      h.firstMask honest ?_ i hi hh).imp_right Or.inl
    rintro j (rfl | hv) hj
    · have h0 := e.resolve_right (fun hn => hn hj)
      obtain ⟨_, y, hy⟩ := S.symbol 1 (S.claim n h.claim ((node_is_byz_false 1).2 hj))
      obtain ⟨hv, hin⟩ := S.positive 1 y hy
      have ey := das_advertised hval 1 hin ((node_is_byz_false 0).2 h0)
      have ex : y = b.2 := Option.some.inj (ey.symm.trans (prim h0))
      subst y
      exact hv
    · exact V.voteRecv n _ hv ((node_is_byz_false j).2 hj)
  by_cases h0 : nodeAssump 0 = .honest
  · exact .inl ⟨.direct (read (.inl h0)), .inl (read (.inl h0))⟩
  by_cases h1 : nodeAssump 1 = .honest
  swap
  · exact .inl ⟨.direct (read (.inr h1)), .inl (read (.inr h1))⟩
  rcases h.extra with ⟨d, member, outvote, outside, second, otherMask⟩ | he
  swap
  · exact .inr (projectRigid hval h7 h0 ⟨w, hw, actual⟩ he)
  left
  have hb := (node_is_byz_false 1).2 h1
  have hsym := S.claim n h.claim hb
  obtain ⟨_, y, hy⟩ := S.symbol 1 hsym
  have aux := (das_advertInv hval).recv n (1, z) h.backup hb
  have valid := V.recv n (1, z) h.backup hb
  have hne : y ≠ z := by
    intro he
    subst z
    exact (symbol_different hval hsym).2 y hy aux.1
  have vy := (S.positive 1 y hy).1
  have orig : Strict.Shadow (das_strictFacts hval) b.1
      (fun i => i = 1 ∨ (das_strictFacts hval).vote i b.2) := by
    refine ⟨hq, fun i hi hh => ?_, w, hw, hsub, fun i hi hh => .inl (.inr (literal i hi hh))⟩
    refine (projectMask hval (T := fun j => j = 1 ∨ (das_strictFacts hval).vote j b.2)
      h.firstMask honest ?_ i hi hh).imp_right Or.inl
    exact fun j hv hj => hv.imp_right (fun e => V.voteRecv n (j, some b.2) e ((node_is_byz_false j).2 hj))
  constructor
  · refine .altered z h.distinct h0 h1 ⟨aux.1, valid.1⟩ ⟨y, vy, hne⟩ orig
      ⟨_, second, fun i hi hh => ?_, w, hw, ?_, fun i hi hh => ?_⟩
    · refine (projectMask hval (T := fun j => j ≠ 1 ∧ ((das_strictFacts hval).vote j b.2 ∨ (das_strictFacts hval).vote j z))
      otherMask honest ?_ i hi hh).imp_right Or.inl
      intro j hv hj
      have hjb := (node_is_byz_false j).2 hj
      exact ⟨hv.1, hv.2.imp (fun e => V.voteRecv n (j, some b.2) e hjb)
        (fun e => V.voteRecv n (j, some z) e hjb)⟩
    · intro i hi
      exact List.mem_cons.mpr (.inr (List.mem_filter.mpr ⟨hsub hi, decide_eq_true (actual i hi).1⟩))
    · exact .inl ⟨(actual i hi).1, .inl (literal i hi hh)⟩
  · refine .inr ⟨b.1, d, y, z, hq, h.zero, h.one, outside, member, second, h0, h1, vy, hne,
      fun hh => V.voteRecv n _ outvote ((node_is_byz_false d).2 hh), ?_⟩
    intro i hi hn hh
    rcases orig.support i hi hh with hv | ⟨u, ⟨r, hr⟩, _⟩ | he
    · exact .inl (hv.resolve_left hn)
    · exact .inr ⟨(u, r), hr⟩
    · exact (hn he.1).elim

/-- For a switch, all peers must have endorsed the primary's value. -/
private theorem projectSwitch {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {n : ℕ} {b : Ballot} (hq : IsQuorum b.1)
    (h : ((impl f).node st n).fast.StrictSwitch n b) :
    Strict.Switch (das_strictFacts hval) b.1 n b.2 := by
  have V := das_fastInv hval
  have S := das_signals hval
  obtain ⟨hs, h0, _, _, peers⟩ := h
  refine ⟨hq, h0, hs, ?_⟩
  intro i hi hne hh
  have hb := (node_is_byz_false i).2 hh
  obtain ⟨hv, hm⟩ := peers i hi hne
  have mark : ∃ x, ((impl f).node st i).fast.endorsements.mark = some x := by
    rcases hm with m | ⟨rfl, claim⟩
    · exact S.marked n i m hb
    · exact (S.symbol 1 (S.claim n claim hb)).2
  obtain ⟨v, mv⟩ := mark
  have vx := (S.positive i v mv).1
  have vy := V.voteRecv n _ hv hb
  have e : v = b.2 := Option.some.inj (Option.some.inj (vx.symm.trans vy))
  subst v
  change ((impl f).node st i).fast.vote.isSome = true ∧
    ((impl f).node st i).fast.endorsements.mark = some b.2
  exact ⟨by rw [vx]; rfl, mv⟩

/-- Project a roster-bearing ACK without invoking agreement. The listed
rosters rule out every path except an ordinary certificate, including
the late path itself. Thus this projection has no recursive premise. -/
private theorem anchor_regular {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    (h7 : participants.length = 7) {n i : ℕ} {q : List ℕ}
    (ack : (i, q) ∈ ((impl f).node st n).fast.grp.ackMsgs)
    (hon : nodeAssump i = .honest) (zero : 0 ∈ q) (one : 1 ∉ q)
    (distinct : q ≠ reserveLocal) :
    ∃ x, Strict.Regular (das_strictFacts hval) q x := by
  have G := das_groupInv hval
  obtain ⟨c, hc, he⟩ := G.ackRecv n (i, q) ack ((node_is_byz_false i).2 hon)
  change c.1 = q at he
  subst q
  obtain ⟨_, _, hq, _, ⟨_, _, localProof⟩ | ⟨other, _⟩⟩ := G.commit i c hc
  · rcases localProof with (h | ⟨_, h⟩ | h) | h
    · exact ⟨c.2, das_strict_regular hval hq h⟩
    · exact (one h.one).elim
    · exact (distinct h.1).elim
    · exact (h.2.1 zero).elim
  · exact (other h7).elim

/-- An honest positive in an ordinary roster containing the primary
determines the value, even when its receiver itself is a row sender. -/
private theorem anchor_value {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    (h7 : participants.length = 7) {n i k : ℕ} {q : List ℕ} {x : ConsensusVal}
    (ack : (i, q) ∈ ((impl f).node st n).fast.grp.ackMsgs)
    (hon : nodeAssump i = .honest) (zero : 0 ∈ q) (one : 1 ∉ q)
    (distinct : q ≠ reserveLocal) (mem : k ∈ q) (real : nodeAssump k = .honest)
    (vote : (das_strictFacts hval).vote k x) :
    ∃ r, Strict.Regular (das_strictFacts hval) r x := by
  obtain ⟨v, regular⟩ := anchor_regular hval h7 ack hon zero one distinct
  rcases regular.support k mem real with hv | ⟨u, hu, _⟩ | ⟨_, absent, _⟩
  · have e := (das_strictFacts hval).vote_unique k v x real hv vote
    exact ⟨q, e ▸ regular⟩
  · exact ((das_strictFacts hval).disjoint k x u real vote hu).elim
  · exact (absent zero).elim

/-- If neither named anchor can bind the value, their faulty positions
are vacuous and the local evidence supplies a certificate directly.
Its exact label may differ from the genuine ACK used in the other cases. -/
private theorem late_regular {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {n : ℕ} {b : Ballot} (h7 : participants.length = 7) (hq : IsQuorum b.1)
    (late : b.1 = reserveLocal ∧ ((impl f).node st n).fast.LateEvidence n b.2) :
    ∃ r, Strict.Regular (das_strictFacts hval) r b.2 := by
  have V := das_fastInv hval
  have G := das_groupInv hval
  let D := das_strictFacts hval
  let F := ((impl f).node st n).fast
  obtain ⟨eq, self, advert, v0, v3, _, r6, anchors⟩ := late
  rw [eq] at hq
  have honest : nodeAssump n = .honest :=
    strict_receiver_honest (x := b.2) hval (.inl self)
  have own : D.vote n b.2 := V.voteRecv n _ self ((node_is_byz_false n).2 honest)
  have at0 : nodeAssump 0 = .honest → D.vote 0 b.2 :=
    fun h => V.voteRecv n _ v0 ((node_is_byz_false 0).2 h)
  have at3 : nodeAssump 3 = .honest → D.vote 3 b.2 :=
    fun h => V.voteRecv n _ v3 ((node_is_byz_false 3).2 h)
  have six : nodeAssump 6 = .honest → D.row 6 reserveLocal := by
    intro h6
    change (6, reserveLocal) ∈ F.grp.rowMsgs.map (fun e => (e.1, e.2.1)) at r6
    obtain ⟨⟨i, u, d⟩, hr, same⟩ := List.mem_map.mp r6
    change (i, u) = (6, reserveLocal) at same
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact ⟨d, G.rowRecv n _ hr ((node_is_byz_false 6).2 h6)⟩
  have two := f_eq_two_of_len7 f h7
  have weak : ∀ i, i = 4 ∨ i = 6 → IsWeakQuorum [0, 3, i] := by
    intro i e
    apply sublist_isWeakQuorum f
    · rw [StandardConfig.participants_eq (f := f), two]
      rcases e with rfl | rfl <;> decide
    · simp [two]
  have fallback (bad5 : nodeAssump 5 ≠ .honest)
      (at4 : nodeAssump 4 = .honest → D.vote 4 b.2) :
      ∃ r, Strict.Regular D r b.2 := by
    have positives : ∀ i ∈ [0, 3, 4], nodeAssump i = .honest → D.vote i b.2 := by
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact at0
      · exact at3
      · exact at4
    refine ⟨reserveLocal, hq, fun _ h0 => das_advertised hval n advert ((node_is_byz_false 0).2 h0),
      fun i hi h => ?_, [0, 3, 4], weak 4 (.inl rfl), by decide,
      fun i hi h => .inl (positives i hi h)⟩
    simp only [reserveLocal, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact .inl (at0 h)
    · exact .inl (at3 h)
    · exact .inl (at4 h)
    · exact (bad5 h).elim
    · exact .inr (.inl ⟨reserveLocal, six h,
        .ordinary (.usual (.same (by decide) rfl)) (by decide)⟩)
  rcases anchors with ⟨whereAt, four, five⟩ | ⟨j, sixAck, five⟩
  · have mem : n ∈ reserveFive := by rcases whereAt with rfl | rfl <;> decide
    by_cases h4 : nodeAssump 4 = .honest
    · exact anchor_value hval h7 four h4 (by decide) (by decide) (by decide) mem honest own
    by_cases h5 : nodeAssump 5 = .honest
    · exact anchor_value hval h7 five h5 (by decide) (by decide) (by decide) mem honest own
    exact fallback h5 (fun h => (h4 h).elim)
  · subst n
    by_cases h6 : nodeAssump 6 = .honest
    · exact anchor_value (k := 4) hval h7 sixAck h6 (by decide) (by decide) (by decide)
        (by decide) honest own
    by_cases h5 : nodeAssump 5 = .honest
    swap
    · exact fallback h5 (fun _ => own)
    obtain ⟨i, hi, real⟩ := weak_quorum_exists_honest (weak 6 (.inr rfl))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · rcases five with ha | ha <;>
        exact anchor_value (k := 0) hval h7 ha h5 (by decide) (by decide) (by decide)
          (by decide) real (at0 real)
    · rcases five with ha | ha <;>
        exact anchor_value (k := 3) hval h7 ha h5 (by decide) (by decide) (by decide)
          (by decide) real (at3 real)
    · exact (h6 real).elim

theorem das_strict_commit {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {n : ℕ} {b : Ballot} (h7 : participants.length = 7) (hq : IsQuorum b.1)
    (h : ((impl f).node st n).fast.StrongLocal n b ∨
      ((impl f).node st n).fast.StrictSwitch n b) :
    (∃ q, Strict.Double (das_strictFacts hval) q b.2) ∨
      Strict.Switch (das_strictFacts hval) b.1 n b.2 ∨
        Strict.Rigid (das_strictFacts hval) b.2 := by
  rcases h with (hr | ⟨z, hr⟩ | late) | hs
  · exact .inl ⟨_, .direct (das_strict_regular hval hq hr)⟩
  · exact (projectDouble hval h7 hq hr).imp (fun e => ⟨_, e.1⟩) Or.inr
  · obtain ⟨q, hq⟩ := late_regular hval h7 hq late
    exact .inl ⟨q, .direct hq⟩
  · exact .inr (.inl (projectSwitch hval hq hs))

/-- A recovered state may come from a switcher. It then contributes
a neutral terminal report and the sender cannot be the primary. -/
def PossibleBack {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    (i : ℕ) (x : ConsensusVal) : Prop :=
  (das_symFacts hval).back i x ∨ (i ≠ 0 ∧ (das_symFacts hval).mark i none)

theorem das_state_back {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {n : ℕ} {b : Ballot} (h : ((impl f).node st n).fast.grp.state = some (some b))
    (hh : nodeIsByz n = false) : PossibleBack hval n b.2 := by
  obtain ⟨_, _, _, hold, hc⟩ := (das_groupInv hval).commit n b h
  rcases hc with ⟨_, _, hr | hs⟩ | ⟨hn, _⟩
  · have self : ((impl f).node st n).fast.StrictSelf n b.2 b.1 := by
      rcases hr with direct | ⟨_, double⟩ | late
      · exact direct.1
      · exact .inl double.self
      · exact .inl (.inl late.2.1)
    rcases self with (hv | ⟨r, er⟩) | ⟨_, e, y, cast, _, neutral⟩
    · exact .inl (.inl ((das_fastInv hval).voteRecv n _ hv hh))
    · exact .inl (.inr ⟨r, er⟩)
    · have voted : ((impl f).node st n).fast.vote.isSome = true := by rw [cast]; rfl
      exact .inr ⟨by omega, voted, neutral⟩
  · obtain ⟨hi, h0, ⟨x, hx⟩, hm, _⟩ := hs
    have hn0 : n ≠ 0 := by intro e; subst n; exact h0 hi
    have voted : ((impl f).node st n).fast.vote.isSome = true := by rw [hx]; rfl
    exact .inr ⟨hn0, voted, hm⟩
  · exact .inl (hold hn hh)

/-- A symbolic return requires all nonprimary honest followers to be
positive endorsers. This rules out the neutral exception everywhere. -/
theorem das_short_back {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {i : ℕ} {x y : ConsensusVal} (hs : Symbolic.Short (das_symFacts hval) x)
    (hi : i ∈ participants) (hh : nodeAssump i = .honest)
    (h : PossibleBack hval i y) : (das_symFacts hval).back i y := by
  rcases h with h | ⟨h0, hn⟩
  · exact h
  by_cases h1 : i = 1
  · subst i
    obtain ⟨z, hz⟩ := hs.symbolic hh
    exact ((das_symFacts hval).exclusive 1 z hh ((das_symFacts hval).issued z hh hz) hn).elim
  · exact ((das_symFacts hval).exclusive i x hh (hs.explicit i hi h0 h1 hh) hn).elim


/-- Every actual commitment has a genuine source. A row sender contributes
a value from its validated inputs, either an explicit full-row value or
the authenticated advertisement accompanying its auxiliary row. -/
theorem das_commit_report {st : (impl f).State} (hval : (impl f).sem.ValidState st) {n : ℕ}
    {b : Ballot} (h : ((impl f).node st n).fast.grp.state = some (some b)) :
    ∃ j ∈ participants, nodeAssump j = .honest ∧
      (((impl f).node st j).fast.vote = some (some b.2) ∨
        ∃ c, ((impl f).node st j).fast.grp.row = some c ∧ b.2 ∈ ((impl f).node st j).validVotes) := by
  have valid : ∀ j c, ((impl f).node st j).fast.grp.row = some c →
      ∀ L, c.2 = .full L → L ⊆ ((impl f).node st j).validVotes :=
    fun j c hr => ((das_groupInv hval).row j c hr).2.2.2.2.1
  obtain ⟨-, -, hq, -, hC⟩ := (das_groupInv hval).commit n b h
  rcases hC with ⟨h7, _, hlocal⟩ | ⟨_, hC⟩
  · rcases hlocal with (hr | ⟨z, hr⟩ | late) | hs
    · have C := das_strict_regular hval hq hr
      obtain ⟨i, _, hi, hh, hv | ⟨_, ha, ⟨u, d, hr⟩, _⟩⟩ := C.genuine f h7
      · exact ⟨i, hi, hh, .inl hv⟩
      · exact ⟨i, hi, hh, .inr ⟨(u, d), hr, ha.2⟩⟩
    · obtain ⟨w, hw, _, raw⟩ := hr.source
      obtain ⟨i, hi, hh⟩ := weak_quorum_exists_honest hw
      have hv := (das_fastInv hval).voteRecv n _ (raw i hi).2 ((node_is_byz_false i).2 hh)
      exact ⟨i, ((das_fastInv hval).vote i _ hv).1, hh, .inl hv⟩
    · have honest := strict_receiver_honest (x := b.2) hval (.inl late.2.1)
      have hv := (das_fastInv hval).voteRecv n _ late.2.1 ((node_is_byz_false n).2 honest)
      exact ⟨n, ((das_fastInv hval).vote n _ hv).1, honest, .inl hv⟩
    · have C := projectSwitch hval hq hs
      obtain ⟨i, _, hi, hh, hv⟩ := C.genuine f h7
      exact ⟨i, hi, hh, .inl hv⟩
  rcases hC with hC | hC | hC | hC
  · obtain ⟨j, hj, hjh⟩ := weak_quorum_exists_honest (das_rowFull_weak_quorum f hq)
    exact ⟨j, (mem_rowFull_mem hj).1, hjh, (hC.keep j hj ((node_is_byz_false j).2 hjh)).imp id
      fun ⟨L, h1, h2⟩ => ⟨_, h1, valid j _ h1 L rfl h2⟩⟩
  · have hf2 := f_eq_two_of_len7 f hC.hpar
    obtain ⟨V, R, hVsub, hRsub, hVRlen, hVrep, hRrep, -, -⟩ := hC.witness
    let W := participants.filter fun j => inNats j V || (inNats j R && inNats j (rowFull b.1))
    let C := (canonNodes b.1).filter fun j => !inNats j (rowFull b.1)
    have hWsub : W.Sublist participants := List.filter_sublist
    have hPnd : participants.Nodup := by
      rw [StandardConfig.participants_eq (f := f)]
      exact List.nodup_range
    have hVRnd : (V ++ R).Nodup :=
      List.nodup_append.2 ⟨hPnd.sublist hVsub, hPnd.sublist hRsub,
        fun a haV b' hbR heq => (hRrep b' hbR).2.1 (heq ▸ haV)⟩
    have hClen : C.length ≤ 2 := by
      have hrfLen : (rowFull b.1).length = 3 := by
        have h3 := das_rowKeep_len7 f hC.hpar hq
        have hne : rowKeep b.1 ≠ [] := fun hne => by rw [hne] at h3; simp at h3
        unfold rowFull
        dsimp only
        rw [h3, hC.hfs]
        simp only [show (4 = 3 + 1) by omega, show (2 < 4) by omega, decide_true, Bool.and_self,
          ite_true]
        rw [List.length_erase_of_mem (minHintNode_mem hne), h3]
      have hsplit : ∀ (p : ℕ → Bool) (l : List ℕ),
          l.length = (l.filter p).length + (l.filter fun x => !p x).length := by
        intro p l
        induction l with
        | nil => simp
        | cons a t ih =>
          cases hp : p a <;> simp [hp] <;> omega
      have hsp := hsplit (fun j => inNats j (rowFull b.1)) (canonNodes b.1)
      have hrfSub : (rowFull b.1).Sublist (canonNodes b.1) :=
        (rowFull_sublist_rowKeep b.1).trans (rowKeep_sublist_canonNodes b.1)
      have hrfNd : (rowFull b.1).Nodup := (hPnd.sublist (List.filter_sublist)).sublist hrfSub
      have hge : (rowFull b.1).length ≤ ((canonNodes b.1).filter fun j => inNats j (rowFull b.1)).length :=
        hrfNd.length_le_of_subset fun j hj =>
          List.mem_filter.2 ⟨hrfSub.subset hj, (inNats_iff _ _).2 hj⟩
      have hcl := hC.hclen
      dsimp only [C]
      omega
    have hWlen : f + 1 ≤ W.length := by
      have h1 : (V ++ R).length ≤ (W ++ C).length := hVRnd.length_le_of_subset fun j hj => by
        rcases List.mem_append.1 hj with hjV | hjR
        · exact List.mem_append_left _ (List.mem_filter.2 ⟨hVsub.subset hjV, by simp [(inNats_iff _ _).2 hjV]⟩)
        · by_cases hjRF : j ∈ rowFull b.1
          · exact List.mem_append_left _ (List.mem_filter.2 ⟨hRsub.subset hjR,
              by simp [(inNats_iff _ _).2 hjR, (inNats_iff _ _).2 hjRF]⟩)
          · have hjS : j ∈ b.1 := (hRrep j hjR).1
            have hjC : j ∈ canonNodes b.1 :=
              List.mem_filter.2 ⟨hRsub.subset hjR, (inNats_iff _ _).2 hjS⟩
            have hnf : inNats j (rowFull b.1) = false := by
              cases h : inNats j (rowFull b.1) with
              | false => rfl
              | true => exact absurd ((inNats_iff _ _).1 h) hjRF
            exact List.mem_append_right _ (List.mem_filter.2 ⟨hjC, by simp [hnf]⟩)
      rw [List.length_append, List.length_append] at h1
      omega
    obtain ⟨j, hjW, hjh⟩ := weak_quorum_exists_honest (sublist_isWeakQuorum f hWsub hWlen)
    have hjb := (node_is_byz_false j).2 hjh
    have hjP : j ∈ participants := hWsub.subset hjW
    have hjc := (List.mem_filter.1 hjW).2
    rw [Bool.or_eq_true, Bool.and_eq_true, inNats_iff, inNats_iff, inNats_iff] at hjc
    rcases hjc with hjV | ⟨hjR, hjRF⟩
    · exact ⟨j, hjP, hjh, .inl (hVrep j hjV hjb)⟩
    · obtain ⟨body, hrow, hfull⟩ := (hRrep j hjR).2.2.2 hjb
      obtain ⟨L, rfl, hbL⟩ := hfull hjRF
      exact ⟨j, hjP, hjh, .inr ⟨(b.1, .full L), hrow, valid j _ hrow L rfl hbL⟩⟩
  · have hf2 := f_eq_two_of_len7 f hC.hpar
    obtain ⟨V, R, hVsub, -, -, hVrep, -, hgrd6, -, -⟩ := hC.witness
    have hVlen : f + 1 ≤ V.length := by
      rcases hgrd6 with ⟨h4, -, -⟩ | ⟨h3, -⟩ <;> omega
    obtain ⟨j, hjV, hjh⟩ := weak_quorum_exists_honest (sublist_isWeakQuorum f hVsub hVlen)
    exact ⟨j, hVsub.subset hjV, hjh, .inl (hVrep j hjV ((node_is_byz_false j).2 hjh))⟩
  · obtain ⟨V, hweak, hpos⟩ := hC.origin
    obtain ⟨j, hj, hjh⟩ := weak_quorum_exists_honest hweak
    exact ⟨j, (hpos j hj).1, hjh, .inl ((hpos j hj).2 ((node_is_byz_false j).2 hjh))⟩

/-- A value backed by a weak quorum, as far as a node knows, is backed by an honest participant that
either voted for it or cast a row. -/
theorem das_backer_report {st : (impl f).State} (hval : (impl f).sem.ValidState st) {n j : ℕ}
    {v : ConsensusVal} (hj : j ∈ ((impl f).node st n).fast.backers v) (hjh : nodeAssump j = .honest) :
    ∃ j ∈ participants, nodeAssump j = .honest ∧
      (((impl f).node st j).fast.vote = some (some v) ∨
        ∃ c, ((impl f).node st j).fast.grp.row = some c) := by
  have hjb := (node_is_byz_false j).2 hjh
  obtain ⟨h1, ⟨_, h2⟩ | ⟨c, hs, _, hv⟩⟩ := Fast.mem_backers.1 hj
  · exact ⟨j, h1, hjh, h2.imp (fun h => (das_fastInv hval).voteRecv n _ h hjb)
      fun ⟨b, h3⟩ => ⟨b, (das_groupInv hval).rowRecv n _ h3 hjb⟩⟩
  · obtain ⟨i, hi, hh, hr⟩ := das_commit_report hval ((das_groupInv hval).stateRecv n _ hs hjb)
    rw [← hv]
    exact ⟨i, hi, hh, hr.imp id (fun ⟨r, e, _⟩ => ⟨r, e⟩)⟩

/-- The value of a report of an honest participant is one of its valid votes and has been proposed. -/
theorem das_report_origin {st : (impl f).State} (hval : (impl f).sem.ValidState st) {j : ℕ}
    {v : ConsensusVal} (h : ((impl f).node st j).fast.vote = some (some v) ∨
      ∃ c, ((impl f).node st j).fast.grp.row = some c ∧ v ∈ ((impl f).node st j).validVotes) :
    j ∈ participants ∧ v ∈ ((impl f).node st j).validVotes ∧ FastProposed f st v := by
  rcases h with h | ⟨c, h1, h2⟩
  · exact (das_fastInv hval).vote j v h
  · obtain ⟨-, -, h3, -, -, -, -, h5⟩ := (das_groupInv hval).row j c h1
    exact ⟨h3, h2, .inr (.inr h5)⟩


/-- Honest terminal reports, including neutral ones, match the frozen
classification. No restriction is imposed on records of faulty senders. -/
theorem das_symSound {st : (impl f).State} (hval : (impl f).sem.ValidState st) (n : ℕ) :
    Symbolic.Sound (das_symFacts hval) ((impl f).node st n).fast.signal :=
  fun i o hh ho => (das_signals hval).report n i o ho ((node_is_byz_false i).2 hh)

/-- In a shortcut each explicit endorser has both a mark and a vote.
The two facts refer to a single frozen value at each honest sender. -/
theorem das_symShortcut {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {m : ℕ} {v : ConsensusVal} (h : ((impl f).node st m).fast.Shortcut v) :
    Symbolic.Short (das_symFacts hval) v := by
  obtain ⟨_, ha, hv, hc, he⟩ := h
  have S := das_signals hval
  have V := das_fastInv hval
  constructor
  · intro hh
    have h0 := (node_is_byz_false 0).2 hh
    exact ⟨V.voteRecv m _ hv h0, das_advertised hval m ha h0⟩
  · intro hh
    have hs := S.claim m hc ((node_is_byz_false 1).2 hh)
    obtain ⟨_, y, hy⟩ := S.symbol 1 hs
    exact ⟨y, hs, (S.positive 1 y hy).1⟩
  · intro i hi h0 h1 hh
    have hb := (node_is_byz_false i).2 hh
    obtain ⟨hm, hvi⟩ := he i hi h0 h1
    obtain ⟨w, hw⟩ := S.marked m i hm hb
    have hvw := (S.positive i w hw).1
    have hvv := V.voteRecv m _ hvi hb
    have heq : w = v := Option.some.inj (Option.some.inj (hvw.symm.trans hvv))
    subst w
    change ((impl f).node st i).fast.vote.isSome = true ∧
      ((impl f).node st i).fast.endorsements.mark = some v
    exact ⟨by simp [hvw], hw⟩

/-- The local backing test recovers a real report from each honest member. -/
theorem das_symBack {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {n j : ℕ} {v : ConsensusVal} (h : j ∈ ((impl f).node st n).fast.backers v)
    (hh : nodeAssump j = .honest) :
    j ∈ participants ∧ PossibleBack hval j v := by
  have hjb := (node_is_byz_false j).2 hh
  obtain ⟨hp, ⟨_, hv | ⟨b, hr⟩⟩ | ⟨c, hs, _, he⟩⟩ := Fast.mem_backers.1 h
  · exact ⟨hp, .inl (.inl ((das_fastInv hval).voteRecv n _ hv hjb))⟩
  · exact ⟨hp, .inl (.inr ⟨b, (das_groupInv hval).rowRecv n _ hr hjb⟩)⟩
  · rw [← he]
    exact ⟨hp, das_state_back hval ((das_groupInv hval).stateRecv n _ hs hjb) hjb⟩


/-- The split case has its own consistency argument. Either a genuine
ordinary backer lies outside the two anchors or both anchors and the
named substitute are genuine. In the latter case the substitute has
irrevocably declined to commit and disagrees with sender 1. -/
theorem split_conflict {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {n : ℕ} {v : ConsensusVal} (h : ((impl f).node st n).fast.SplitSupport v) :
    (∃ i ∈ ((impl f).node st n).fast.backers v, i ≠ 1 ∧ nodeAssump i = .honest) ∨
    (nodeAssump 0 = .honest ∧ nodeAssump 1 = .honest ∧
      ∃ d y z, d ∈ participants ∧ d ≠ 1 ∧ nodeAssump d = .honest ∧
        ((impl f).node st d).fast.grp.state = some none ∧
        ((impl f).node st 1).fast.vote = some (some y) ∧
        ((impl f).node st d).fast.vote = some (some z) ∧ y ≠ z) := by
  obtain ⟨_, h0, h1, d, y, z, hp, _, hd, hy, hz, hn, hs, hw⟩ := h
  apply or_iff_not_imp_left.mpr
  intro hnone
  have trueHead : ∀ k, IsWeakQuorum (k :: ((impl f).node st n).fast.otherBacks v) →
      nodeAssump k = .honest := by
    intro k hq
    obtain ⟨i, hi, hh⟩ := weak_quorum_exists_honest hq
    rcases List.mem_cons.mp hi with rfl | e
    · exact hh
    obtain ⟨hb, he⟩ := List.mem_filter.mp e
    exact (hnone ⟨i, hb, (of_decide_eq_true he).2, hh⟩).elim
  have b1 := (node_is_byz_false 1).2 (trueHead _ h1)
  have bd := (node_is_byz_false d).2 (trueHead _ hw)
  exact ⟨trueHead _ h0, trueHead _ h1, d, y, z, hp, hd, trueHead _ hw,
    (das_groupInv hval).stateRecv n _ hs bd, (das_fastInv hval).voteRecv n _ hy b1,
    (das_fastInv hval).voteRecv n _ hz bd, hn⟩

/-- A commitment has a supporting quorum of actual reporters, even
when the roster carried by the commitment uses an alternative row. -/
theorem das_legacy_backers {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    (hn7 : participants.length ≠ 7) {n : ℕ} {b : Ballot} (h : ((impl f).node st n).fast.grp.state = some (some b)) :
    ∃ Q : List ℕ, IsQuorum Q ∧
      ∀ j ∈ Q, nodeIsByz j = false → ((impl f).node st j).fast.vote = some (some b.2) ∨
        ∃ r, ((impl f).node st j).fast.grp.row = some r := by
  obtain ⟨_, _, hqc0, _, C⟩ := (das_groupInv hval).commit n b h
  rcases C with ⟨h7, _⟩ | ⟨_, C⟩
  · exact (hn7 h7).elim
  rcases C with C | C | C | C
  · obtain ⟨Q, hQ, -, hQrep⟩ := C.quorum
    refine ⟨Q, hQ, fun j hj hjb => (hQrep j hj hjb).imp id fun ⟨_, h1⟩ => ?_⟩
    rcases h1 with ⟨L, h2⟩ | ⟨-, S, L, -, h2⟩
    · exact ⟨_, h2⟩
    · exact ⟨_, h2⟩
  · have hf2 := f_eq_two_of_len7 f C.hpar
    obtain ⟨V, R, hVsub, hRsub, hVRlen, hVrep, hRrep, -, -⟩ := C.witness
    let Q5c := participants.filter fun j => inNats j V || inNats j R
    have hQ5s : Q5c.Sublist participants := List.filter_sublist
    have hQ5l : 2 * f + 1 ≤ Q5c.length := by
      have hnd : (V ++ R).Nodup :=
        List.nodup_append.2 ⟨sublist_participants_nodup f hVsub,
          sublist_participants_nodup f hRsub,
          fun a haV b hbR heq => (hRrep b hbR).2.1 (heq ▸ haV)⟩
      have h1 := hnd.length_le_of_subset (l₂ := Q5c) fun j hj => by
        rcases List.mem_append.1 hj with hjV | hjR
        · exact List.mem_filter.2 ⟨hVsub.subset hjV, by simp [(inNats_iff _ _).2 hjV]⟩
        · exact List.mem_filter.2 ⟨hRsub.subset hjR, by simp [(inNats_iff _ _).2 hjR]⟩
      rw [List.length_append] at h1; omega
    refine ⟨Q5c, sublist_isQuorum f hQ5s hQ5l, fun j hj hjb => ?_⟩
    have h2 := (List.mem_filter.1 hj).2
    rw [Bool.or_eq_true, inNats_iff, inNats_iff] at h2
    rcases h2 with hjV | hjR
    · exact .inl (hVrep j hjV hjb)
    · obtain ⟨B, hr, -⟩ := (hRrep j hjR).2.2.2 hjb; exact .inr ⟨_, hr⟩
  · have hf2 := f_eq_two_of_len7 f C.hpar
    obtain ⟨V, R, hVsub, hRsub, hVRlen, hVrep, hRrep, -, -, -⟩ := C.witness
    let Q5c := participants.filter fun j => inNats j V || inNats j R
    have hQ5s : Q5c.Sublist participants := List.filter_sublist
    have hQ5l : 2 * f + 1 ≤ Q5c.length := by
      have hnd : (V ++ R).Nodup :=
        List.nodup_append.2 ⟨sublist_participants_nodup f hVsub,
          sublist_participants_nodup f hRsub,
          fun a haV b hbR heq => (hRrep b hbR).2.1 (heq ▸ haV)⟩
      have h1 := hnd.length_le_of_subset (l₂ := Q5c) fun j hj => by
        rcases List.mem_append.1 hj with hjV | hjR
        · exact List.mem_filter.2 ⟨hVsub.subset hjV, by simp [(inNats_iff _ _).2 hjV]⟩
        · exact List.mem_filter.2 ⟨hRsub.subset hjR, by simp [(inNats_iff _ _).2 hjR]⟩
      rw [List.length_append] at h1; omega
    refine ⟨Q5c, sublist_isQuorum f hQ5s hQ5l, fun j hj hjb => ?_⟩
    have h2 := (List.mem_filter.1 hj).2
    rw [Bool.or_eq_true, inNats_iff, inNats_iff] at h2
    rcases h2 with hjV | hjR
    · exact .inl (hVrep j hjV hjb)
    · obtain ⟨B, hr⟩ := (hRrep j hjR).2.2.2 hjb; exact .inr ⟨_, hr⟩
  · refine ⟨b.1, hqc0, fun j hj hjb => ?_⟩
    rcases C.report j hj hjb with hp | ⟨S, B, hr, -⟩
    · exact .inl hp
    · exact .inr ⟨_, hr⟩

/-- The existential recovery witness may replace the symbolic position
by a primary already known to be faulty. The switcher itself supplies
its committed state and a frozen neutral mark. -/
theorem das_commit_backers {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {n : ℕ} {b : Ballot} (h : ((impl f).node st n).fast.grp.state = some (some b)) :
    (∃ Q : List ℕ, IsQuorum Q ∧ ∀ j ∈ Q, nodeIsByz j = false →
      (das_symFacts hval).back j b.2 ∨
        (j = n ∧ j ≠ 0 ∧ (das_symFacts hval).mark j none)) ∨
      (participants.length = 7 ∧ AlternativeSupport hval b.2) := by
  by_cases h7 : participants.length = 7
  · obtain ⟨_, _, hq, _, hc⟩ := (das_groupInv hval).commit n b h
    rcases hc with ⟨_, _, localProof⟩ | ⟨hn7, _⟩
    · rcases localProof with hr | hs
      · have real : ((∃ r, Strict.Regular (das_strictFacts hval) r b.2) ∨
              Strict.Rigid (das_strictFacts hval) b.2) ∨ AlternativeSupport hval b.2 := by
          rcases hr with hr | ⟨_, hr⟩ | late
          · exact .inl (.inl ⟨_, das_strict_regular hval hq hr⟩)
          · rcases projectDouble hval h7 hq hr with ⟨_, e⟩ | g
            · exact e.imp_left (fun h => .inl ⟨_, h⟩)
            · exact .inl (.inr g)
          · exact .inl (.inl (late_regular hval h7 hq late))
        rcases real with hr | e
        swap
        · exact .inr ⟨h7, e⟩
        left
        obtain ⟨q, hq', back⟩ := hr.elim (fun ⟨_, e⟩ => e.backers f h7) (fun e => e.backers f h7)
        refine ⟨q, hq', ?_⟩
        intro j hj hjb
        rcases back j hj ((node_is_byz_false j).1 hjb) with hv | ⟨u, d, hd⟩
        · exact .inl (.inl hv)
        · exact .inl (.inr ⟨(u, d), hd⟩)
      · refine .inl ⟨b.1, hq, ?_⟩
        intro j hj hjb
        by_cases he : j = n
        · subst j
          have ha := hs.1
          have h0 := hs.2.1
          have hn : n ≠ 0 := by intro e; subst n; exact h0 ha
          obtain ⟨x, hx⟩ := hs.2.2.1
          have voted : ((impl f).node st n).fast.vote.isSome = true := by rw [hx]; rfl
          exact .inr ⟨rfl, hn, voted, hs.2.2.2.1⟩
        · exact .inl (.inl ((das_fastInv hval).voteRecv n _ (hs.2.2.2.2 j hj he).1 hjb))
    · exact (hn7 h7).elim
  · obtain ⟨q, hq, hb⟩ := das_legacy_backers hval h7 h
    exact .inl ⟨q, hq, fun j hj hh => .inl (hb j hj hh)⟩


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
  rcases hc with ⟨b, hb, rfl⟩ | ⟨-, hb, -⟩ | ⟨-, ⟨hc, -⟩ | ⟨hc, -⟩ | ht⟩
  · obtain ⟨j, hj, hjh, h1⟩ := das_commit_report hval hb
    exact key _ ⟨j, hj, hjh, h1.imp id fun ⟨c, hc, _⟩ => ⟨c, hc⟩⟩
  · rcases hb with hb | hb
    · obtain ⟨j, hj, hjh⟩ := weak_quorum_exists_honest hb
      exact key _ (das_backer_report hval hj hjh)
    rcases split_conflict hval hb with ⟨j, hj, _, hjh⟩ |
      ⟨_, h1, d, y, z, hp, _, hd, _, hy, hz, hne⟩
    · exact key _ (das_backer_report hval hj hjh)
    have py := ((das_fastInv hval).vote 1 y hy).1
    have ey : y = v := Option.some.inj (Option.some.inj (hy.symm.trans (hvote 1 py h1)))
    have ez : z = v := Option.some.inj (Option.some.inj (hz.symm.trans (hvote d hp hd)))
    exact (hne (ey.trans ez.symm)).elim
  · exact key _ ⟨n, hn, hh, .inl hc⟩
  · rw [hvote n hn hh] at hc
    cases hc
  · exact Symbolic.eq_triple_of_unanimous (das_symSound hval n) ht hvote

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

/-- A successful compatibility check also covers the original roster. -/
theorem das_supports_own (f : ℕ) [StandardConfig f] {j : ℕ} {U S : List ℕ}
    (h : supportsRoster j U S = true) : supportsRoster j U U = true := by
  simp only [supportsRoster, Bool.and_eq_true] at h ⊢
  exact ⟨⟨h.1.1, h.1.1⟩, h.2⟩

/-- The same authenticated row U is the link between any two
interpretations used by honest receivers. The wire-level compatibility
test checks the required intersection in this particular family. -/
theorem das_ekrStub_overlap (f : ℕ) [StandardConfig f] {j : ℕ} {U S S' : List ℕ}
    (hS : supportsRoster j U S = true) (hS' : supportsRoster j U S' = true) :
    IsWeakQuorum (((canonNodes S).filter fun k => inNats k (canonNodes S')).erase j) := by
  simp only [supportsRoster, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hS hS'
  have hw := hS.2 S hS.1.2 S' hS'.1.2
  rw [isWeakQuorumB_eq, decide_eq_true_iff] at hw
  exact hw

/-- If a snapshot `R ⊆ rowMsgs` and `E ⊆ supportingStubs b.1` together with `voteMsgs` at node `m`
certifies `b`, then `b` is certified in the global state. -/
theorem das_certified_of_snapshot {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {m : ℕ} {b : Ballot} {R : List (ℕ × Row)} (hR : R ⊆ ((impl f).node st m).fast.grp.rowMsgs)
    {E : List ℕ} (hE : E ⊆ ((impl f).node st m).fast.grp.supportingStubs b.1)
    (h5 : ∃ Q : List ℕ, IsQuorum Q ∧ rowKeep b.1 ⊆ Q ∧
      ∀ j ∈ Q, (j, some b.2) ∈ ((impl f).node st m).fast.voteMsgs ∨
        ((j ∈ rowKeep b.1 ∨ b.1 ⊆ Q) ∧
          ((∃ body, (j, (b.1, body)) ∈ R) ∨ (j ∈ E ∧ isEkrStub j b.1 = true))))
    (h6 : ∀ j ∈ rowFull b.1, ∀ L, (j, (b.1, .full L)) ∈ R → b.2 ∈ L ∧
      (∀ k ∈ rowFull b.1, j ≠ k → ∀ K, (k, (b.1, .full K)) ∈ R → minVal (common L K) = some b.2) ∧
      (∀ k ∈ rowKeep b.1, k ∉ rowFull b.1 → ∀ P, (k, (b.1, .pref P)) ∈ R →
        minVal (commonPref L P) = some b.2)) :
    CertifiedStd st b := by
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
  refine ⟨⟨Q, hQ, hRK, fun j hj hh => ?_⟩, fun j hj hh => ?_,
    fun j hj k hk hne hjh hkh L K hL hK => ?_,
    fun j hj k hk hnf hjh hkh L P hL hP => ?_⟩
  · rcases h5 j hj with h7 | ⟨hsub, ⟨body, h7⟩ | ⟨he, hekr⟩⟩
    · exact .inl (F.voteRecv m _ h7 hh)
    · exact .inr ⟨hsub, .inl ⟨body, G.rowRecv m _ (hR h7) hh⟩⟩
    · exact .inr ⟨hsub, .inr ⟨hekr, G.flexibleStubRecv m _ (hE he) hh⟩⟩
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

/-- Any two standard certified ballots for quorums certify the same value. -/
theorem das_certified_uniq_std {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {b b' : Ballot} (hq : IsQuorum b.1) (_hq' : IsQuorum b'.1)
    (C : CertifiedStd st b) (C' : CertifiedStd st b') : b.2 = b'.2 := by
  have G := das_groupInv hval
  obtain ⟨Q, hQ, hRK, hrep⟩ := C.quorum
  obtain ⟨Q', hQ', hRK', hrep'⟩ := C'.quorum
  have key : ∀ j ∈ Q, j ∈ Q' → nodeIsByz j = false → b.2 = b'.2 ∨
      (∃ L L', ((impl f).node st j).fast.grp.row = some (b.1, L) ∧
        ((impl f).node st j).fast.grp.row = some (b'.1, L')) ∨
      (isEkrStub j b.1 = true ∧ isEkrStub j b'.1 = true ∧ b.1 ⊆ Q ∧ b'.1 ⊆ Q' ∧
        IsWeakQuorum (((canonNodes b.1).filter fun k => inNats k (canonNodes b'.1)).erase j)) :=
      fun j hj hj' hb => by
    rcases hrep j hj hb with h1 | ⟨hsub1, ⟨L, h1⟩ | ⟨hekr1, S1, L1, heS1, h1⟩⟩ <;>
      rcases hrep' j hj' hb with h2 | ⟨hsub2, ⟨L', h2⟩ | ⟨hekr2, S2, L2, heS2, h2⟩⟩
    · rw [h1] at h2
      exact .inl (Option.some.inj (Option.some.inj h2))
    · rw [(G.row j _ h2).1] at h1; cases h1
    · rw [(G.row j _ h2).1] at h1; cases h1
    · rw [(G.row j _ h1).1] at h2; cases h2
    · exact .inr (.inl ⟨L, L', h1, h2⟩)
    · have e0 : (b.1, L) = (S2, L2) := Option.some.inj (h1.symm.trans h2)
      have hekr1 : isEkrStub j b.1 = true := (Prod.mk.inj e0).1 ▸ heS2.1
      have ha : supportsRoster j b.1 b'.1 = true := (Prod.mk.inj e0).1 ▸ heS2.2
      exact .inr (.inr ⟨hekr1, hekr2,
        hsub1.resolve_left (not_mem_rowKeep_of_isEkrStub f hekr1),
        hsub2.resolve_left (not_mem_rowKeep_of_isEkrStub f hekr2),
        das_ekrStub_overlap f (das_supports_own f ha) ha⟩)
    · rw [(G.row j _ h1).1] at h2; cases h2
    · have e0 : (S1, L1) = (b'.1, L') := Option.some.inj (h1.symm.trans h2)
      have hekr2 : isEkrStub j b'.1 = true := (Prod.mk.inj e0).1 ▸ heS1.1
      have ha : supportsRoster j b'.1 b.1 = true := (Prod.mk.inj e0).1 ▸ heS1.2
      exact .inr (.inr ⟨hekr1, hekr2,
        hsub1.resolve_left (not_mem_rowKeep_of_isEkrStub f hekr1),
        hsub2.resolve_left (not_mem_rowKeep_of_isEkrStub f hekr2),
        das_ekrStub_overlap f ha (das_supports_own f ha)⟩)
    · have e0 : (S1, L1) = (S2, L2) := Option.some.inj (h1.symm.trans h2)
      have ha : supportsRoster j S1 b'.1 = true := (Prod.mk.inj e0).1 ▸ heS2.2
      exact .inr (.inr ⟨hekr1, hekr2,
        hsub1.resolve_left (not_mem_rowKeep_of_isEkrStub f hekr1),
        hsub2.resolve_left (not_mem_rowKeep_of_isEkrStub f hekr2),
        das_ekrStub_overlap f heS1.2 ha⟩)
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
  rcases key j hj hj' hjb with h1 | ⟨L, L', h1, h2⟩ | ⟨hekr1, _, hbQ, hbQ', hover⟩
  · exact h1
  · have e0 : (b.1, L) = (b'.1, L') := Option.some.inj (h1.symm.trans h2)
    exact sameGroup (G.row j _ h1).2.2.2.2.2.2.2 (Prod.mk.inj e0).1
  · obtain ⟨j', hj', hj'h⟩ := weak_quorum_exists_honest hover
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

/-- Properties of `c5Top3` on a sorted 4-element `rowKeep` sublist of `List.range 7`. -/
private theorem c5Top3_props {rk : List ℕ} (hsub : rk.Sublist (List.range 7)) (hlen : rk.length = 4) :
    (c5Top3 rk).Sublist rk ∧ (c5Top3 rk).length = 3 ∧
      ∀ m ∈ rk, m ∉ c5Top3 rk → ∀ j ∈ c5Top3 rk, c5Rank j ≤ c5Rank m := by
  have hpw : rk.Pairwise (· < ·) := List.pairwise_lt_range.sublist hsub
  have hlt7 : ∀ x ∈ rk, x < 7 := fun x hx => List.mem_range.1 (hsub.subset hx)
  match hrk : rk, hlen, hpw, hlt7 with
  | [x0, x1, x2, x3], _, hpw, hlt7 =>
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hpw
    have hx0 : x0 < 7 := hlt7 x0 (by simp)
    have hx1 : x1 < 7 := hlt7 x1 (by simp)
    have hx2 : x2 < 7 := hlt7 x2 (by simp)
    have hx3 : x3 < 7 := hlt7 x3 (by simp)
    unfold c5Top3
    by_cases h56 : inNats 5 [x0, x1, x2, x3] && inNats 6 [x0, x1, x2, x3]
    · rw [if_pos h56]
      rw [Bool.and_eq_true, inNats_iff, inNats_iff] at h56
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h56
      have hx3e : x3 = 6 := by omega
      have hx2e : x2 = 5 := by omega
      subst hx3e; subst hx2e
      have hfil : ([x0, x1, 5, 6].filter fun j => j != 5) = [x0, x1, 6] := by
        have hne0 : (x0 != 5) = true := by simp; omega
        have hne1 : (x1 != 5) = true := by simp; omega
        simp [hne0, hne1]
      rw [hfil]
      refine ⟨by exact List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons _ (List.Sublist.refl _))),
        rfl, fun m hm hmNT j hjT => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm hmNT hjT
      rcases hm with rfl | rfl | rfl | rfl
      · exact absurd (.inl rfl) hmNT
      · exact absurd (.inr (.inl rfl)) hmNT
      · rcases hjT with rfl | rfl | rfl <;> (unfold c5Rank; split_ifs <;> omega)
      · exact absurd (.inr (.inr rfl)) hmNT
    · rw [if_neg h56]
      have htake : [x0, x1, x2, x3].take 3 = [x0, x1, x2] := rfl
      rw [htake]
      refine ⟨List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.nil_sublist _))),
        rfl, fun m hm hmNT j hjT => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm hmNT hjT
      have hnot56 : ¬(5 ∈ [x0, x1, x2, x3] ∧ 6 ∈ [x0, x1, x2, x3]) := by
        intro ⟨h5, h6⟩
        exact h56 (by simp [(inNats_iff _ _).2 h5, (inNats_iff _ _).2 h6])
      rcases hm with rfl | rfl | rfl | rfl
      · exact absurd (.inl rfl) hmNT
      · exact absurd (.inr (.inl rfl)) hmNT
      · exact absurd (.inr (.inr rfl)) hmNT
      · rcases hjT with rfl | rfl | rfl <;>
        · unfold c5Rank
          split_ifs <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hnot56 <;> omega

/-- Cross-certification agreement: `Certified5` vs `CertifiedStd`. -/
theorem das_certified_uniq_5_std {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {n : ℕ} {b b' : Ballot} (hq : IsQuorum b.1) (_hq' : IsQuorum b'.1)
    (hnb : nodeIsByz n = false) (C : Certified5 st n b) (C' : CertifiedStd st b') : b.2 = b'.2 := by
  have G := das_groupInv hval
  have hf2 := f_eq_two_of_len7 f C.hpar
  obtain ⟨V, R, hVsub, hRsub, hVRlen, hVrep, hRrep, -, -⟩ := C.witness
  obtain ⟨Q', hQ', hRK', hrep'⟩ := C'.quorum
  let Q5c := participants.filter fun j => inNats j V || inNats j R
  have hQ5 : IsQuorum Q5c := by
    have hPnd : participants.Nodup := by
      rw [StandardConfig.participants_eq (f := f)]
      exact List.nodup_range
    have hVRnd : (V ++ R).Nodup :=
      List.nodup_append.2 ⟨hPnd.sublist hVsub, hPnd.sublist hRsub,
        fun a haV b hbR heq => (hRrep b hbR).2.1 (heq ▸ haV)⟩
    have hlen : 2 * f + 1 ≤ Q5c.length := by
      have h1 : (V ++ R).length ≤ Q5c.length := hVRnd.length_le_of_subset fun j hj => by
        rcases List.mem_append.1 hj with hjV | hjR
        · exact List.mem_filter.2 ⟨hVsub.subset hjV, by simp [(inNats_iff _ _).2 hjV]⟩
        · exact List.mem_filter.2 ⟨hRsub.subset hjR, by simp [(inNats_iff _ _).2 hjR]⟩
      rw [List.length_append] at h1; omega
    exact sublist_isQuorum f List.filter_sublist hlen
  have voteInQ' : ∀ j ∈ Q', nodeIsByz j = false →
      ((impl f).node st j).fast.vote = some (some b.2) → b.2 = b'.2 := fun j hj hjb hv => by
    rcases hrep' j hj hjb with h2 | ⟨-, ⟨L', h2⟩ | ⟨-, S', L', -, h2⟩⟩
    · rw [hv] at h2; exact Option.some.inj (Option.some.inj h2)
    · rw [(G.row j _ h2).1] at hv; cases hv
    · rw [(G.row j _ h2).1] at hv; cases hv
  obtain ⟨j, hj5, hj', hjh⟩ := quorum_overlap_exists_honest hQ5 hQ'
  have hjb := (node_is_byz_false j).2 hjh
  have hjVR := (List.mem_filter.1 hj5).2
  rw [Bool.or_eq_true, inNats_iff, inNats_iff] at hjVR
  rcases hjVR with hjV | hjR
  · exact voteInQ' j hj' hjb (hVrep j hjV hjb)
  · obtain ⟨-, -, hrNE, hrRep⟩ := hRrep j hjR
    obtain ⟨Br, hrR, -⟩ := hrRep hjb
    have hS : b.1 = b'.1 := by
      rcases hrep' j hj' hjb with hv | ⟨-, ⟨B', h2⟩ | ⟨-, S', B', heS', h2⟩⟩
      · rw [(G.row j _ hrR).1] at hv; cases hv
      · exact (Prod.mk.inj (Option.some.inj (hrR.symm.trans h2))).1
      · have e0 := Option.some.inj (hrR.symm.trans h2)
        have : isEkrStub j b.1 = true := (Prod.mk.inj e0).1 ▸ heS'.1
        rw [hrNE] at this; cases this
    rcases C.guard with ⟨hnRK, hnv, -⟩ | htake | ⟨r0, hr0RK, -, hall⟩
    · exact voteInQ' n (hRK' (hS ▸ hnRK)) hnb (hnv hnb)
    · obtain ⟨hsubR, -, -, -⟩ := das_rowKeep_props f hq
      have hrkLen := das_rowKeep_len7 f C.hpar hq
      have hsub7 : (rowKeep b.1).Sublist (List.range 7) := by
        have hp : 3 * f + 1 = 7 := by omega
        rw [← hp]; exact hsubR
      obtain ⟨htSubR, htLen, -⟩ := c5Top3_props hsub7 hrkLen
      have htSub : (c5Top3 (rowKeep b.1)).Sublist participants :=
        htSubR.trans (by rw [StandardConfig.participants_eq (f := f)]; exact hsubR)
      obtain ⟨k, hk, hkh⟩ := weak_quorum_exists_honest (sublist_isWeakQuorum f htSub (by omega))
      have hkb := (node_is_byz_false k).2 hkh
      exact voteInQ' k (hRK' (hS ▸ htSubR.subset hk)) hkb (htake k hk hkb)
    · obtain ⟨hsubR, hndR, -, -⟩ := das_rowKeep_props f hq
      have hrkLen := das_rowKeep_len7 f C.hpar hq
      have heSub : ((rowKeep b.1).erase r0).Sublist participants :=
        List.erase_sublist.trans (by rw [StandardConfig.participants_eq (f := f)]; exact hsubR)
      have heLen : f + 1 ≤ ((rowKeep b.1).erase r0).length := by
        rw [List.length_erase_of_mem hr0RK, hrkLen]; omega
      obtain ⟨k, hk, hkh⟩ := weak_quorum_exists_honest (sublist_isWeakQuorum f heSub heLen)
      have hkb := (node_is_byz_false k).2 hkh
      have hne : k ≠ r0 := fun heq => (List.Nodup.not_mem_erase hndR) (heq ▸ hk)
      exact voteInQ' k (hRK' (hS ▸ List.mem_of_mem_erase hk)) hkb (hall k (List.mem_of_mem_erase hk) hne hkb)

/-- Cross-certification agreement: `Certified5` vs `Certified5`. -/
theorem das_certified_uniq_5_5 {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {n n' : ℕ} {b b' : Ballot} (hq : IsQuorum b.1) (_hq' : IsQuorum b'.1)
    (hnb : nodeIsByz n = false) (hnb' : nodeIsByz n' = false)
    (C : Certified5 st n b) (C' : Certified5 st n' b') : b.2 = b'.2 := by
  have G := das_groupInv hval
  have hf2 := f_eq_two_of_len7 f C.hpar
  obtain ⟨V, R, hVsub, hRsub, hVRlen, hVrep, hRrep, -, -⟩ := C.witness
  obtain ⟨V', R', hV'sub, hR'sub, hVR'len, hV'rep, hR'rep, -, -⟩ := C'.witness
  by_cases hVV : ∃ j ∈ V, j ∈ V' ∧ nodeAssump j = .honest
  · obtain ⟨j, hjV, hjV', hjh⟩ := hVV
    have hjb := (node_is_byz_false j).2 hjh
    have h1 := hVrep j hjV hjb
    have h2 := hV'rep j hjV' hjb
    rw [h1] at h2; exact Option.some.inj (Option.some.inj h2)
  have mkQ5 : ∀ (V0 R0 : List ℕ), V0.Sublist participants → R0.Sublist participants →
      5 ≤ V0.length + R0.length → (∀ j ∈ R0, j ∉ V0) →
      ∃ Qc : List ℕ, Qc.Sublist participants ∧ 5 ≤ Qc.length ∧ ∀ j ∈ Qc, j ∈ V0 ∨ j ∈ R0 := by
    intro V0 R0 hV0sub hR0sub hlen hdisj
    refine ⟨participants.filter (fun j => inNats j V0 || inNats j R0), List.filter_sublist, ?_, fun j hj => ?_⟩
    · have hnd : (V0 ++ R0).Nodup :=
        List.nodup_append.2 ⟨sublist_participants_nodup f hV0sub, sublist_participants_nodup f hR0sub,
          fun a haV b hbR heq => hdisj b hbR (heq ▸ haV)⟩
      have h1 := hnd.length_le_of_subset (l₂ := participants.filter (fun j => inNats j V0 || inNats j R0)) fun j hj => by
        rcases List.mem_append.1 hj with hjV | hjR
        · exact List.mem_filter.2 ⟨hV0sub.subset hjV, by simp [(inNats_iff _ _).2 hjV]⟩
        · exact List.mem_filter.2 ⟨hR0sub.subset hjR, by simp [(inNats_iff _ _).2 hjR]⟩
      rw [List.length_append] at h1; omega
    · have h2 := (List.mem_filter.1 hj).2
      rw [Bool.or_eq_true, inNats_iff, inNats_iff] at h2
      exact h2
  obtain ⟨Q5, hQ5s, hQ5l, hQ5m⟩ := mkQ5 V R hVsub hRsub hVRlen fun j hj => (hRrep j hj).2.1
  obtain ⟨Q5', hQ5's, hQ5'l, hQ5'm⟩ := mkQ5 V' R' hV'sub hR'sub hVR'len fun j hj => (hR'rep j hj).2.1
  let I := Q5.filter fun j => inNats j Q5'
  have hIsub : I.Sublist participants := List.filter_sublist.trans hQ5s
  have hIlen : f + 1 ≤ I.length := by
    have h1 : Q5.length + Q5'.length - participants.length ≤ I.length :=
      sublist_inter_length f hQ5s hQ5's
    rw [C.hpar] at h1; omega
  obtain ⟨j, hjI, hjh⟩ := weak_quorum_exists_honest (sublist_isWeakQuorum f hIsub hIlen)
  obtain ⟨hj1, hj2⟩ := List.mem_filter.1 hjI
  have hjb := (node_is_byz_false j).2 hjh
  have hS : b.1 = b'.1 := by
    rcases hQ5m j hj1 with hjV | hjR <;> rcases hQ5'm j ((inNats_iff _ _).1 hj2) with hjV' | hjR'
    · exact absurd ⟨j, hjV, hjV', hjh⟩ hVV
    · obtain ⟨B2, h2, -⟩ := (hR'rep j hjR').2.2.2 hjb
      have hv := hVrep j hjV hjb
      rw [(G.row j _ h2).1] at hv; cases hv
    · obtain ⟨B1, h1, -⟩ := (hRrep j hjR).2.2.2 hjb
      have hv := hV'rep j hjV' hjb
      rw [(G.row j _ h1).1] at hv; cases hv
    · obtain ⟨B1, h1, -⟩ := (hRrep j hjR).2.2.2 hjb
      obtain ⟨B2, h2, -⟩ := (hR'rep j hjR').2.2.2 hjb
      exact (Prod.mk.inj (Option.some.inj (h1.symm.trans h2))).1
  obtain ⟨hsubR, hndR, -, -⟩ := das_rowKeep_props f hq
  have hrkLen := das_rowKeep_len7 f C.hpar hq
  have hsub7 : (rowKeep b.1).Sublist (List.range 7) := by
    have hp : 3 * f + 1 = 7 := by omega
    rw [← hp]; exact hsubR
  obtain ⟨htSubR, htLen, hLeOfNotTake⟩ := c5Top3_props hsub7 hrkLen
  have hTakeWQ : IsWeakQuorum (c5Top3 (rowKeep b.1)) := by
    have htSub : (c5Top3 (rowKeep b.1)).Sublist participants :=
      htSubR.trans (by rw [StandardConfig.participants_eq (f := f)]; exact hsubR)
    exact sublist_isWeakQuorum f htSub (by omega)
  have hRmWQ : ∀ r0 ∈ rowKeep b.1, IsWeakQuorum ((rowKeep b.1).erase r0) := fun r0 hr0 => by
    have heSub : ((rowKeep b.1).erase r0).Sublist participants :=
      List.erase_sublist.trans (by rw [StandardConfig.participants_eq (f := f)]; exact hsubR)
    exact sublist_isWeakQuorum f heSub (by rw [List.length_erase_of_mem hr0, hrkLen]; omega)
  rcases C.guard with ⟨hnRK, hnv, hle⟩ | htake | ⟨r0, hr0RK, hr0R, hall⟩ <;>
    rcases C'.guard with ⟨hn'RK, hn'v, hle'⟩ | htake' | ⟨r0', hr0'RK, hr0'R, hall'⟩
  · rw [← hS] at hn'RK hle'
    rcases Nat.le_total (c5Rank n) (c5Rank n') with hnn' | hn'n
    · have h1 := hnv hnb
      rcases hle' n hnRK hnn' hnb with h2 | ⟨B, hB⟩
      · rw [h1] at h2; exact Option.some.inj (Option.some.inj h2)
      · rw [(G.row n _ hB).1] at h1; cases h1
    · have h2 := hn'v hnb'
      rcases hle n' hn'RK hn'n hnb' with h1 | ⟨B, hB⟩
      · rw [h1] at h2; exact Option.some.inj (Option.some.inj h2)
      · rw [(G.row n' _ hB).1] at h2; cases h2
  · rw [← hS] at htake'
    by_cases hnT : n ∈ c5Top3 (rowKeep b.1)
    · have h1 := hnv hnb
      have h2 := htake' n hnT hnb
      rw [h1] at h2; exact Option.some.inj (Option.some.inj h2)
    · obtain ⟨k, hk, hkh⟩ := weak_quorum_exists_honest hTakeWQ
      have hkb := (node_is_byz_false k).2 hkh
      have h2 := htake' k hk hkb
      rcases hle k (htSubR.subset hk) (hLeOfNotTake n hnRK hnT k hk) hkb with h1 | ⟨B, hB⟩
      · rw [h1] at h2; exact Option.some.inj (Option.some.inj h2)
      · rw [(G.row k _ hB).1] at h2; cases h2
  · rw [← hS] at hr0'RK hall'
    by_cases hnr : n = r0'
    · subst hnr
      obtain ⟨B, hB⟩ := hr0'R hnb
      have h1 := hnv hnb
      rw [(G.row n _ hB).1] at h1; cases h1
    · have h1 := hnv hnb
      have h2 := hall' n hnRK hnr hnb
      rw [h1] at h2; exact Option.some.inj (Option.some.inj h2)
  · rw [← hS] at hn'RK hle'
    by_cases hn'T : n' ∈ c5Top3 (rowKeep b.1)
    · have h1 := htake n' hn'T hnb'
      have h2 := hn'v hnb'
      rw [h1] at h2; exact Option.some.inj (Option.some.inj h2)
    · obtain ⟨k, hk, hkh⟩ := weak_quorum_exists_honest hTakeWQ
      have hkb := (node_is_byz_false k).2 hkh
      have h1 := htake k hk hkb
      rcases hle' k (htSubR.subset hk) (hLeOfNotTake n' hn'RK hn'T k hk) hkb with h2 | ⟨B, hB⟩
      · rw [h1] at h2; exact Option.some.inj (Option.some.inj h2)
      · rw [(G.row k _ hB).1] at h1; cases h1
  · rw [← hS] at htake'
    obtain ⟨k, hk, hkh⟩ := weak_quorum_exists_honest hTakeWQ
    have hkb := (node_is_byz_false k).2 hkh
    have h1 := htake k hk hkb
    have h2 := htake' k hk hkb
    rw [h1] at h2; exact Option.some.inj (Option.some.inj h2)
  · rw [← hS] at hr0'RK hall'
    obtain ⟨k, hk, hkh⟩ := weak_quorum_exists_honest hTakeWQ
    have hkb := (node_is_byz_false k).2 hkh
    by_cases hkr : k = r0'
    · subst hkr
      obtain ⟨B, hB⟩ := hr0'R hkb
      have h1 := htake k hk hkb
      rw [(G.row k _ hB).1] at h1; cases h1
    · have h1 := htake k hk hkb
      have h2 := hall' k (htSubR.subset hk) hkr hkb
      rw [h1] at h2; exact Option.some.inj (Option.some.inj h2)
  · rw [← hS] at hn'RK
    by_cases hnr : n' = r0
    · subst hnr
      obtain ⟨B, hB⟩ := hr0R hnb'
      have h2 := hn'v hnb'
      rw [(G.row n' _ hB).1] at h2; cases h2
    · have h1 := hall n' hn'RK hnr hnb'
      have h2 := hn'v hnb'
      rw [h1] at h2; exact Option.some.inj (Option.some.inj h2)
  · rw [← hS] at htake'
    obtain ⟨k, hk, hkh⟩ := weak_quorum_exists_honest hTakeWQ
    have hkb := (node_is_byz_false k).2 hkh
    by_cases hkr : k = r0
    · subst hkr
      obtain ⟨B, hB⟩ := hr0R hkb
      have h2 := htake' k hk hkb
      rw [(G.row k _ hB).1] at h2; cases h2
    · have h1 := hall k (htSubR.subset hk) hkr hkb
      have h2 := htake' k hk hkb
      rw [h1] at h2; exact Option.some.inj (Option.some.inj h2)
  · rw [← hS] at hr0'RK hall'
    obtain ⟨k, hk, hkh⟩ := weak_quorum_exists_honest (hRmWQ r0 hr0RK)
    have hkb := (node_is_byz_false k).2 hkh
    have hkRK : k ∈ rowKeep b.1 := List.mem_of_mem_erase hk
    have hne0 : k ≠ r0 := fun heq => (List.Nodup.not_mem_erase hndR) (heq ▸ hk)
    by_cases hkr : k = r0'
    · subst hkr
      obtain ⟨B, hB⟩ := hr0'R hkb
      have h1 := hall k hkRK hne0 hkb
      rw [(G.row k _ hB).1] at h1; cases h1
    · have h1 := hall k hkRK hne0 hkb
      have h2 := hall' k hkRK hkr hkb
      rw [h1] at h2; exact Option.some.inj (Option.some.inj h2)

/-- Helper for `Certified6`: given a 5-element participant sublist `Q5'` that shares no honest voter
with `V`, extract two distinct honest `rowKeep b.1` senders in `R ∩ Q5'`, at least one in `rowFull b.1`. -/
private theorem cert6_two_honest_rows {st : (impl f).State} {b : Ballot} (hq : IsQuorum b.1)
    (C : Certified6 st b) {V R Q5' : List ℕ}
    (hVsub : V.Sublist participants) (hRsub : R.Sublist participants)
    (hQ5's : Q5'.Sublist participants) (hQ5'l : 5 ≤ Q5'.length)
    (hdisj : ∀ j ∈ R, j ∉ V)
    (hgrd6 : (4 ≤ V.length ∧ (∃ r ∈ R, r ∈ rowFull b.1) ∧
        2 ≤ (R.filter fun j => inNats j (rowKeep b.1)).length) ∨
      (3 ≤ V.length ∧ 3 ≤ (R.filter fun j => inNats j (rowKeep b.1)).length))
    (hnoHonVQ : ∀ j ∈ V, nodeAssump j = .honest → j ∉ Q5') :
    ∃ r1 ∈ R, ∃ r2 ∈ R, r1 ∈ rowFull b.1 ∧ r2 ∈ rowKeep b.1 ∧ r1 ≠ r2 ∧
      r1 ∈ Q5' ∧ r2 ∈ Q5' ∧ nodeAssump r1 = .honest ∧ nodeAssump r2 = .honest := by
  have hf2 := f_eq_two_of_len7 f C.hpar
  have hPnd : participants.Nodup := by
    rw [StandardConfig.participants_eq (f := f)]
    exact List.nodup_range
  have hVnd : V.Nodup := hPnd.sublist hVsub
  have hRnd : R.Nodup := hPnd.sublist hRsub
  have hQnd : Q5'.Nodup := hPnd.sublist hQ5's
  let U := participants.filter fun j => !inNats j Q5'
  have hUlen : U.length ≤ 2 := by
    have hsplit : ∀ (p : ℕ → Bool) (l : List ℕ),
        (l.filter p).length + (l.filter fun x => !p x).length = l.length := by
      intro p l; induction l with
      | nil => simp
      | cons a t ih => cases hp : p a <;> simp [hp] <;> omega
    have hsp := hsplit (fun j => inNats j Q5') participants
    have hge : Q5'.length ≤ (participants.filter fun j => inNats j Q5').length :=
      hQnd.length_le_of_subset fun j hj => List.mem_filter.2 ⟨hQ5's.subset hj, (inNats_iff _ _).2 hj⟩
    have hpar := C.hpar
    dsimp only [U]
    omega
  have honV_in_U : ∀ j ∈ V, nodeAssump j = .honest → j ∈ U := fun j hjV hjh => by
    refine List.mem_filter.2 ⟨hVsub.subset hjV, ?_⟩
    cases h : inNats j Q5' with
    | false => rfl
    | true => exact absurd ((inNats_iff _ _).1 h) (hnoHonVQ j hjV hjh)
  have two_in_U_cov : ∀ a b0, a ∈ U → b0 ∈ U → a ≠ b0 → ∀ x ∈ participants, x ≠ a → x ≠ b0 → x ∈ Q5' := by
    intro a b0 ha hb0 hab x hxP hxa hxb
    by_contra hxQ
    have hxU : x ∈ U := List.mem_filter.2 ⟨hxP, by
      cases h : inNats x Q5' with
      | false => rfl
      | true => exact absurd ((inNats_iff _ _).1 h) hxQ⟩
    have h3 : ([a, b0, x]).Nodup := by simp [hab, hxa.symm, hxb.symm]
    have hle : ([a, b0, x]).length ≤ U.length :=
      h3.length_le_of_subset fun y hy => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl <;> assumption
    simp only [List.length_cons, List.length_nil] at hle
    omega
  have two_byz_forces_hon : ∀ (B : List ℕ), B.Sublist participants → 2 ≤ B.length →
      (∀ z ∈ B, nodeAssump z ≠ .honest) → ∀ x ∈ participants, x ∉ B → nodeAssump x = .honest := by
    intro B hBs hBl hBbyz x hxP hxNB
    let W := participants.filter fun y => decide (y = x) || inNats y B
    have hWsub : W.Sublist participants := List.filter_sublist
    have hnd : (x :: B).Nodup := List.nodup_cons.2 ⟨hxNB, hPnd.sublist hBs⟩
    have hWlen : f + 1 ≤ W.length := by
      have h1 := hnd.length_le_of_subset (l₂ := W) fun y hy => by
        rcases List.mem_cons.1 hy with rfl | hyB
        · exact List.mem_filter.2 ⟨hxP, by simp⟩
        · exact List.mem_filter.2 ⟨hBs.subset hyB, by simp [(inNats_iff _ _).2 hyB]⟩
      simp only [List.length_cons] at h1; omega
    obtain ⟨w, hwW, hwh⟩ := weak_quorum_exists_honest (sublist_isWeakQuorum f hWsub hWlen)
    have hwc := (List.mem_filter.1 hwW).2
    rw [Bool.or_eq_true, decide_eq_true_eq, inNats_iff] at hwc
    rcases hwc with rfl | hwB
    · exact hwh
    · exact absurd hwh (hBbyz w hwB)
  let RK_R := R.filter fun j => inNats j (rowKeep b.1)
  have hRKR_sub : RK_R.Sublist R := List.filter_sublist
  have hRKR_nd : RK_R.Nodup := hRnd.sublist hRKR_sub
  have liftPair : ∀ a b0, a ∈ RK_R → b0 ∈ RK_R → a ≠ b0 → a ∈ Q5' → b0 ∈ Q5' →
      nodeAssump a = .honest → nodeAssump b0 = .honest →
      ∃ r1 ∈ R, ∃ r2 ∈ R, r1 ∈ rowFull b.1 ∧ r2 ∈ rowKeep b.1 ∧ r1 ≠ r2 ∧
        r1 ∈ Q5' ∧ r2 ∈ Q5' ∧ nodeAssump r1 = .honest ∧ nodeAssump r2 = .honest := by
    intro a b0 ha hb0 hab haQ hbQ hah hbh
    have haR : a ∈ R := (List.mem_filter.1 ha).1
    have hbR : b0 ∈ R := (List.mem_filter.1 hb0).1
    have haRK : a ∈ rowKeep b.1 := (inNats_iff _ _).1 (List.mem_filter.1 ha).2
    have hbRK : b0 ∈ rowKeep b.1 := (inNats_iff _ _).1 (List.mem_filter.1 hb0).2
    by_cases haRF : a ∈ rowFull b.1
    · exact ⟨a, haR, b0, hbR, haRF, hbRK, hab, haQ, hbQ, hah, hbh⟩
    · have hbRF : b0 ∈ rowFull b.1 := by
        have h3 := das_rowKeep_len7 f C.hpar hq
        have hne : rowKeep b.1 ≠ [] := fun hne => by rw [hne] at h3; simp at h3
        unfold rowFull at haRF ⊢
        dsimp only at haRF ⊢
        rw [h3, C.hfs] at haRF ⊢
        simp only [show (4 = 3 + 1) by omega, show (2 < 4) by omega, decide_true, Bool.and_self,
          ite_true] at haRF ⊢
        have haEq : a = minHintNode participants.length false (rowKeep b.1) := by
          by_contra hneM
          exact haRF ((List.Nodup.mem_erase_iff (das_rowKeep_props f hq).2.1).2 ⟨hneM, haRK⟩)
        exact (List.Nodup.mem_erase_iff (das_rowKeep_props f hq).2.1).2 ⟨haEq ▸ hab.symm, hbRK⟩
      exact ⟨b0, hbR, a, haR, hbRF, haRK, hab.symm, hbQ, haQ, hbh, hah⟩
  rcases hgrd6 with ⟨hV4, -, hRK2⟩ | ⟨hV3, hRK3⟩
  · obtain ⟨h1, hh1V, hh1h⟩ := weak_quorum_exists_honest (sublist_isWeakQuorum f hVsub (by omega))
    have hV1sub : (V.erase h1).Sublist participants := List.erase_sublist.trans hVsub
    have hV1len : f + 1 ≤ (V.erase h1).length := by rw [List.length_erase_of_mem hh1V]; omega
    obtain ⟨h2, hh2E, hh2h⟩ := weak_quorum_exists_honest (sublist_isWeakQuorum f hV1sub hV1len)
    have hh2V : h2 ∈ V := List.mem_of_mem_erase hh2E
    have h12 : h1 ≠ h2 := fun he => (List.Nodup.not_mem_erase hVnd) (he ▸ hh2E)
    have hR_in_Q : ∀ x ∈ R, x ∈ Q5' := fun x hxR =>
      two_in_U_cov h1 h2 (honV_in_U h1 hh1V hh1h) (honV_in_U h2 hh2V hh2h) h12
        x (hRsub.subset hxR) (fun he => hdisj x hxR (he ▸ hh1V)) (fun he => hdisj x hxR (he ▸ hh2V))
    let B := (V.erase h1).erase h2
    have hBsub : B.Sublist participants := List.erase_sublist.trans hV1sub
    have hBlen : 2 ≤ B.length := by rw [List.length_erase_of_mem hh2E, List.length_erase_of_mem hh1V]; omega
    have hBbyz : ∀ z ∈ B, nodeAssump z ≠ .honest := fun z hzB hzh => by
      have hzV1 : z ∈ V.erase h1 := List.mem_of_mem_erase hzB
      have hzV : z ∈ V := List.mem_of_mem_erase hzV1
      have hne2 : z ≠ h2 := fun he => (List.Nodup.not_mem_erase (hVnd.erase _)) (he ▸ hzB)
      have hne1 : z ≠ h1 := fun he => (List.Nodup.not_mem_erase hVnd) (he ▸ hzV1)
      exact hnoHonVQ z hzV hzh
        (two_in_U_cov h1 h2 (honV_in_U h1 hh1V hh1h) (honV_in_U h2 hh2V hh2h) h12
          z (hVsub.subset hzV) hne1 hne2)
    have hR_hon : ∀ x ∈ R, nodeAssump x = .honest := fun x hxR =>
      two_byz_forces_hon B hBsub hBlen hBbyz x (hRsub.subset hxR)
        fun hxB => hdisj x hxR (List.mem_of_mem_erase (List.mem_of_mem_erase hxB))
    have hRK2' : 2 ≤ RK_R.length := hRK2
    have hex2 : ∃ a b0 rest, RK_R = a :: b0 :: rest := by
      cases h : RK_R with
      | nil => rw [h] at hRK2'; simp at hRK2'
      | cons a t =>
        cases t with
        | nil => rw [h] at hRK2'; simp at hRK2'
        | cons b0 rest => exact ⟨a, b0, rest, rfl⟩
    obtain ⟨a, b0, rest, hlist⟩ := hex2
    have hnd2 : (a :: b0 :: rest).Nodup := hlist ▸ hRKR_nd
    have hab : a ≠ b0 := fun he => (List.nodup_cons.1 hnd2).1 (he ▸ List.mem_cons_self)
    have ha : a ∈ RK_R := by rw [hlist]; simp
    have hb0 : b0 ∈ RK_R := by rw [hlist]; simp
    exact liftPair a b0 ha hb0 hab (hR_in_Q a (hRKR_sub.subset ha)) (hR_in_Q b0 (hRKR_sub.subset hb0))
      (hR_hon a (hRKR_sub.subset ha)) (hR_hon b0 (hRKR_sub.subset hb0))
  · have hRK3' : 3 ≤ RK_R.length := hRK3
    obtain ⟨h1, hh1V, hh1h⟩ := weak_quorum_exists_honest (sublist_isWeakQuorum f hVsub (by omega))
    by_cases h2ex : ∃ h2 ∈ V.erase h1, nodeAssump h2 = .honest
    · obtain ⟨h2, hh2E, hh2h⟩ := h2ex
      have hh2V : h2 ∈ V := List.mem_of_mem_erase hh2E
      have h12 : h1 ≠ h2 := fun he => (List.Nodup.not_mem_erase hVnd) (he ▸ hh2E)
      have hR_in_Q : ∀ x ∈ R, x ∈ Q5' := fun x hxR =>
        two_in_U_cov h1 h2 (honV_in_U h1 hh1V hh1h) (honV_in_U h2 hh2V hh2h) h12
          x (hRsub.subset hxR) (fun he => hdisj x hxR (he ▸ hh1V)) (fun he => hdisj x hxR (he ▸ hh2V))
      have hBlen1 : 1 ≤ ((V.erase h1).erase h2).length := by
        rw [List.length_erase_of_mem hh2E, List.length_erase_of_mem hh1V]; omega
      obtain ⟨z1, hz1B⟩ := List.length_pos_iff_exists_mem.1 (by omega : 0 < ((V.erase h1).erase h2).length)
      have hz1V1 : z1 ∈ V.erase h1 := List.mem_of_mem_erase hz1B
      have hz1V : z1 ∈ V := List.mem_of_mem_erase hz1V1
      have hz1byz : nodeAssump z1 ≠ .honest := fun hzh =>
        hnoHonVQ z1 hz1V hzh
          (two_in_U_cov h1 h2 (honV_in_U h1 hh1V hh1h) (honV_in_U h2 hh2V hh2h) h12
            z1 (hVsub.subset hz1V) (fun he => (List.Nodup.not_mem_erase hVnd) (he ▸ hz1V1))
            (fun he => (List.Nodup.not_mem_erase (hVnd.erase _)) (he ▸ hz1B)))
      have hRKR_P : RK_R.Sublist participants := hRKR_sub.trans hRsub
      obtain ⟨r1, hr1, hr1h⟩ := weak_quorum_exists_honest (sublist_isWeakQuorum f hRKR_P (by omega))
      let W2 := participants.filter fun y => decide (y = z1) || inNats y (RK_R.erase r1)
      have hW2sub : W2.Sublist participants := List.filter_sublist
      have hz1NR : z1 ∉ RK_R.erase r1 := fun hm =>
        hdisj z1 (hRKR_sub.subset (List.mem_of_mem_erase hm)) hz1V
      have hW2len : f + 1 ≤ W2.length := by
        have hnd2 : (z1 :: RK_R.erase r1).Nodup := List.nodup_cons.2 ⟨hz1NR, hRKR_nd.erase _⟩
        have h1' := hnd2.length_le_of_subset (l₂ := W2) fun y hy => by
          rcases List.mem_cons.1 hy with rfl | hyE
          · exact List.mem_filter.2 ⟨hVsub.subset hz1V, by simp⟩
          · exact List.mem_filter.2 ⟨hRKR_P.subset (List.mem_of_mem_erase hyE), by simp [(inNats_iff _ _).2 hyE]⟩
        simp only [List.length_cons, List.length_erase_of_mem hr1] at h1'
        omega
      obtain ⟨r2, hr2W, hr2h⟩ := weak_quorum_exists_honest (sublist_isWeakQuorum f hW2sub hW2len)
      have hr2c := (List.mem_filter.1 hr2W).2
      rw [Bool.or_eq_true, decide_eq_true_eq, inNats_iff] at hr2c
      rcases hr2c with rfl | hr2E
      · exact absurd hr2h hz1byz
      · have hr2 : r2 ∈ RK_R := List.mem_of_mem_erase hr2E
        have hne12 : r1 ≠ r2 := fun he => (List.Nodup.not_mem_erase hRKR_nd) (he ▸ hr2E)
        exact liftPair r1 r2 hr1 hr2 hne12 (hR_in_Q r1 (hRKR_sub.subset hr1)) (hR_in_Q r2 (hRKR_sub.subset hr2)) hr1h hr2h
    · let B := V.erase h1
      have hBsub : B.Sublist participants := List.erase_sublist.trans hVsub
      have hBlen : 2 ≤ B.length := by rw [List.length_erase_of_mem hh1V]; omega
      have hBbyz : ∀ z ∈ B, nodeAssump z ≠ .honest := fun z hz hzh => h2ex ⟨z, hz, hzh⟩
      have hR_hon : ∀ x ∈ R, nodeAssump x = .honest := fun x hxR =>
        two_byz_forces_hon B hBsub hBlen hBbyz x (hRsub.subset hxR)
          fun hxB => hdisj x hxR (List.mem_of_mem_erase hxB)
      let RQ := RK_R.filter fun j => inNats j Q5'
      have hRQlen : 2 ≤ RQ.length := by
        have hsplit : ∀ (p : ℕ → Bool) (l : List ℕ),
            (l.filter p).length + (l.filter fun x => !p x).length = l.length := by
          intro p l; induction l with
          | nil => simp
          | cons a t ih => cases hp : p a <;> simp [hp] <;> omega
        have hsp := hsplit (fun j => inNats j Q5') RK_R
        have hnotIn : (RK_R.filter fun j => !inNats j Q5').length ≤ 1 := by
          have hh1NR : h1 ∉ RK_R.filter fun j => !inNats j Q5' := fun hm =>
            hdisj h1 (hRKR_sub.subset (List.mem_filter.1 hm).1) hh1V
          have hnd1 : (h1 :: (RK_R.filter fun j => !inNats j Q5')).Nodup :=
            List.nodup_cons.2 ⟨hh1NR, hRKR_nd.filter _⟩
          have hle := hnd1.length_le_of_subset (l₂ := U) fun y hy => by
            rcases List.mem_cons.1 hy with hy1 | hyF
            · rw [hy1]; exact honV_in_U h1 hh1V hh1h
            · obtain ⟨hyRK, hynQ⟩ := List.mem_filter.1 hyF
              exact List.mem_filter.2 ⟨hRsub.subset (hRKR_sub.subset hyRK), hynQ⟩
          simp only [List.length_cons] at hle
          omega
        have hRK3' : 3 ≤ RK_R.length := hRK3
        dsimp only [RQ]
        omega
      have hRQ_nd : RQ.Nodup := hRKR_nd.filter _
      have hex2 : ∃ a b0 rest, RQ = a :: b0 :: rest := by
        cases h : RQ with
        | nil => rw [h] at hRQlen; simp at hRQlen
        | cons a t =>
          cases t with
          | nil => rw [h] at hRQlen; simp at hRQlen
          | cons b0 rest => exact ⟨a, b0, rest, rfl⟩
      obtain ⟨a, b0, rest, hlist⟩ := hex2
      have hnd2 : (a :: b0 :: rest).Nodup := hlist ▸ hRQ_nd
      have hab : a ≠ b0 := fun he => (List.nodup_cons.1 hnd2).1 (he ▸ List.mem_cons_self)
      have ha : a ∈ RQ := by rw [hlist]; simp
      have hb0 : b0 ∈ RQ := by rw [hlist]; simp
      have haRK : a ∈ RK_R := (List.mem_filter.1 ha).1
      have hbRK : b0 ∈ RK_R := (List.mem_filter.1 hb0).1
      have haQ : a ∈ Q5' := (inNats_iff _ _).1 (List.mem_filter.1 ha).2
      have hbQ : b0 ∈ Q5' := (inNats_iff _ _).1 (List.mem_filter.1 hb0).2
      exact liftPair a b0 haRK hbRK hab haQ hbQ (hR_hon a (hRKR_sub.subset haRK)) (hR_hon b0 (hRKR_sub.subset hbRK))

/-- Cross-certification agreement: `Certified6` vs `CertifiedStd`. -/
theorem das_certified_uniq_6_std {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {b b' : Ballot} (hq : IsQuorum b.1) (_hq' : IsQuorum b'.1)
    (C : Certified6 st b) (C' : CertifiedStd st b') : b.2 = b'.2 := by
  have G := das_groupInv hval
  have hf2 := f_eq_two_of_len7 f C.hpar
  obtain ⟨V, R, hVsub, hRsub, -, hVrep, hRrep, hgrd6, hPF, hPP⟩ := C.witness
  obtain ⟨Q', hQ', hRK', hrep'⟩ := C'.quorum
  have voteInQ' : ∀ j ∈ Q', nodeIsByz j = false →
      ((impl f).node st j).fast.vote = some (some b.2) → b.2 = b'.2 := fun j hj hjb hv => by
    rcases hrep' j hj hjb with h2 | ⟨-, ⟨L', h2⟩ | ⟨-, S', L', -, h2⟩⟩
    · rw [hv] at h2; exact Option.some.inj (Option.some.inj h2)
    · rw [(G.row j _ h2).1] at hv; cases hv
    · rw [(G.row j _ h2).1] at hv; cases hv
  obtain ⟨q', hq'mem, hq'sub⟩ := hQ'
  rw [StandardConfig.quorums_eq (f := f), List.mem_sublistsLen] at hq'mem
  have hq'P : q'.Sublist participants := by rw [StandardConfig.participants_eq (f := f)]; exact hq'mem.1
  by_cases hVQ : ∃ j ∈ V, nodeAssump j = .honest ∧ j ∈ q'
  · obtain ⟨j, hjV, hjh, hjq⟩ := hVQ
    have hjb := (node_is_byz_false j).2 hjh
    exact voteInQ' j (hq'sub hjq) hjb (hVrep j hjV hjb)
  · obtain ⟨r1, hr1R, r2, hr2R, hr1RF, hr2RK, hne, hr1q, hr2q, hr1h, hr2h⟩ :=
      cert6_two_honest_rows hq C hVsub hRsub hq'P (by omega)
        (fun j hj => (hRrep j hj).2.1) hgrd6 (fun j hjV hjh hjq => hVQ ⟨j, hjV, hjh, hjq⟩)
    have hr1b := (node_is_byz_false r1).2 hr1h
    have hr2b := (node_is_byz_false r2).2 hr2h
    obtain ⟨B1, hB1⟩ := (hRrep r1 hr1R).2.2.2 hr1b
    obtain ⟨B2, hB2⟩ := (hRrep r2 hr2R).2.2.2 hr2b
    have hS : b.1 = b'.1 := by
      rcases hrep' r1 (hq'sub hr1q) hr1b with hv | ⟨-, ⟨B', h2⟩ | ⟨-, S', B', heS', h2⟩⟩
      · rw [(G.row r1 _ hB1).1] at hv; cases hv
      · exact (Prod.mk.inj (Option.some.inj (hB1.symm.trans h2))).1
      · have e0 := Option.some.inj (hB1.symm.trans h2)
        have : isEkrStub r1 b.1 = true := (Prod.mk.inj e0).1 ▸ heS'.1
        rw [(hRrep r1 hr1R).2.2.1] at this; cases this
    obtain ⟨L1, rfl⟩ := (G.row r1 _ hB1).2.2.2.2.2.1 hr1RF
    by_cases hr2RF : r2 ∈ rowFull b.1
    · obtain ⟨L2, rfl⟩ := (G.row r2 _ hB2).2.2.2.2.2.1 hr2RF
      have h1 := hPF r1 hr1R hr1RF r2 hr2R hr2RF hne hr1b hr2b L1 L2 hB1 hB2
      have h2 := C'.pairFull r1 (hS ▸ hr1RF) r2 (hS ▸ hr2RF) hne hr1b hr2b L1 L2 (hS ▸ hB1) (hS ▸ hB2)
      rw [h1] at h2; exact Option.some.inj h2
    · obtain ⟨P2, rfl⟩ := (G.row r2 _ hB2).2.2.2.2.2.2.1 hr2RK hr2RF
      have h1 := hPP r1 hr1R hr1RF r2 hr2R hr2RK hr2RF hr1b hr2b L1 P2 hB1 hB2
      have h2 := C'.pairPref r1 (hS ▸ hr1RF) r2 (hS ▸ hr2RK) (hS ▸ hr2RF) hr1b hr2b L1 P2 (hS ▸ hB1) (hS ▸ hB2)
      rw [h1] at h2; exact Option.some.inj h2

/-- Helper for `Certified6` vs any `(V', R')` witness (`Certified5` or `Certified6`). -/
private theorem das_certified_uniq_6_vr {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {b b' : Ballot} (hq : IsQuorum b.1) (C : Certified6 st b)
    {V' R' : List ℕ} (hV'sub : V'.Sublist participants) (hR'sub : R'.Sublist participants)
    (hVR'len : 5 ≤ V'.length + R'.length)
    (hV'rep : ∀ j ∈ V', nodeIsByz j = false → ((impl f).node st j).fast.vote = some (some b'.2))
    (hR'rep : ∀ j ∈ R', j ∈ b'.1 ∧ j ∉ V' ∧ isEkrStub j b'.1 = false ∧
      (nodeIsByz j = false → ∃ body, ((impl f).node st j).fast.grp.row = some (b'.1, body)))
    (hPF' : ∀ j ∈ R', j ∈ rowFull b'.1 → ∀ k ∈ R', k ∈ rowFull b'.1 → j ≠ k →
      nodeIsByz j = false → nodeIsByz k = false →
      ∀ L K, ((impl f).node st j).fast.grp.row = some (b'.1, .full L) →
        ((impl f).node st k).fast.grp.row = some (b'.1, .full K) → minVal (common L K) = some b'.2)
    (hPP' : ∀ j ∈ R', j ∈ rowFull b'.1 → ∀ k ∈ R', k ∈ rowKeep b'.1 → k ∉ rowFull b'.1 →
      nodeIsByz j = false → nodeIsByz k = false →
      ∀ L P, ((impl f).node st j).fast.grp.row = some (b'.1, .full L) →
        ((impl f).node st k).fast.grp.row = some (b'.1, .pref P) → minVal (commonPref L P) = some b'.2) :
    b.2 = b'.2 := by
  have G := das_groupInv hval
  obtain ⟨V, R, hVsub, hRsub, -, hVrep, hRrep, hgrd6, hPF, hPP⟩ := C.witness
  let Q5' := participants.filter fun j => inNats j V' || inNats j R'
  have hQ5's : Q5'.Sublist participants := List.filter_sublist
  have hQ5'l : 5 ≤ Q5'.length := by
    have hnd : (V' ++ R').Nodup :=
      List.nodup_append.2 ⟨sublist_participants_nodup f hV'sub, sublist_participants_nodup f hR'sub,
        fun a haV b0 hbR heq => (hR'rep b0 hbR).2.1 (heq ▸ haV)⟩
    have h1 := hnd.length_le_of_subset (l₂ := Q5') fun j hj => by
      rcases List.mem_append.1 hj with hjV | hjR
      · exact List.mem_filter.2 ⟨hV'sub.subset hjV, by simp [(inNats_iff _ _).2 hjV]⟩
      · exact List.mem_filter.2 ⟨hR'sub.subset hjR, by simp [(inNats_iff _ _).2 hjR]⟩
    rw [List.length_append] at h1; omega
  have hQ5'm : ∀ j ∈ Q5', j ∈ V' ∨ j ∈ R' := fun j hj => by
    have h2 := (List.mem_filter.1 hj).2
    rw [Bool.or_eq_true, inNats_iff, inNats_iff] at h2
    exact h2
  by_cases hVQ : ∃ j ∈ V, nodeAssump j = .honest ∧ j ∈ Q5'
  · obtain ⟨j, hjV, hjh, hjQ⟩ := hVQ
    have hjb := (node_is_byz_false j).2 hjh
    have hv := hVrep j hjV hjb
    rcases hQ5'm j hjQ with hjV' | hjR'
    · have hv' := hV'rep j hjV' hjb
      rw [hv] at hv'; exact Option.some.inj (Option.some.inj hv')
    · obtain ⟨B2, hB2⟩ := (hR'rep j hjR').2.2.2 hjb
      rw [(G.row j _ hB2).1] at hv; cases hv
  · obtain ⟨r1, hr1R, r2, hr2R, hr1RF, hr2RK, hne, hr1Q, hr2Q, hr1h, hr2h⟩ :=
      cert6_two_honest_rows hq C hVsub hRsub hQ5's hQ5'l
        (fun j hj => (hRrep j hj).2.1) hgrd6 (fun j hjV hjh hjQ => hVQ ⟨j, hjV, hjh, hjQ⟩)
    have hr1b := (node_is_byz_false r1).2 hr1h
    have hr2b := (node_is_byz_false r2).2 hr2h
    obtain ⟨B1, hB1⟩ := (hRrep r1 hr1R).2.2.2 hr1b
    obtain ⟨B2, hB2⟩ := (hRrep r2 hr2R).2.2.2 hr2b
    have hr1R' : r1 ∈ R' := by
      rcases hQ5'm r1 hr1Q with hv' | hr'
      · have hv := hV'rep r1 hv' hr1b
        rw [(G.row r1 _ hB1).1] at hv; cases hv
      · exact hr'
    have hr2R' : r2 ∈ R' := by
      rcases hQ5'm r2 hr2Q with hv' | hr'
      · have hv := hV'rep r2 hv' hr2b
        rw [(G.row r2 _ hB2).1] at hv; cases hv
      · exact hr'
    have hS : b.1 = b'.1 := by
      obtain ⟨B1', hB1'⟩ := (hR'rep r1 hr1R').2.2.2 hr1b
      exact (Prod.mk.inj (Option.some.inj (hB1.symm.trans hB1'))).1
    obtain ⟨L1, rfl⟩ := (G.row r1 _ hB1).2.2.2.2.2.1 hr1RF
    by_cases hr2RF : r2 ∈ rowFull b.1
    · obtain ⟨L2, rfl⟩ := (G.row r2 _ hB2).2.2.2.2.2.1 hr2RF
      have h1 := hPF r1 hr1R hr1RF r2 hr2R hr2RF hne hr1b hr2b L1 L2 hB1 hB2
      have h2 := hPF' r1 hr1R' (hS ▸ hr1RF) r2 hr2R' (hS ▸ hr2RF) hne hr1b hr2b L1 L2 (hS ▸ hB1) (hS ▸ hB2)
      rw [h1] at h2; exact Option.some.inj h2
    · obtain ⟨P2, rfl⟩ := (G.row r2 _ hB2).2.2.2.2.2.2.1 hr2RK hr2RF
      have h1 := hPP r1 hr1R hr1RF r2 hr2R hr2RK hr2RF hr1b hr2b L1 P2 hB1 hB2
      have h2 := hPP' r1 hr1R' (hS ▸ hr1RF) r2 hr2R' (hS ▸ hr2RK) (hS ▸ hr2RF) hr1b hr2b L1 P2 (hS ▸ hB1) (hS ▸ hB2)
      rw [h1] at h2; exact Option.some.inj h2

/-- A positive in the support of a cross-roster certificate fixes its value. -/
private theorem cross_vote {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {n j : ℕ} {b : Ballot} {x : ConsensusVal} (C : CertifiedCross st n b)
    (hj : j ∈ b.1) (hjb : nodeIsByz j = false)
    (hp : ((impl f).node st j).fast.vote = some (some x)) : x = b.2 := by
  rcases C.report j hj hjb with hv | ⟨S, body, hr, -⟩
  · rw [hp] at hv
    exact Option.some.inj (Option.some.inj hv)
  · rw [((das_groupInv hval).row j _ hr).1] at hp
    cases hp

/-- A common ordinary row fixes its roster, even across two different
support quorums. The positive signer covers its entire rank prefix there. -/
private theorem cross_row {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {n j : ℕ} {b : Ballot} {S : List ℕ} {body : RowBody} (C : CertifiedCross st n b)
    (hj : j ∈ b.1) (hjb : nodeIsByz j = false)
    (hr : ((impl f).node st j).fast.grp.row = some (S, body)) :
    isEkrStub j S = false ∧ n ∈ rowKeep S ∧
    ∀ k ∈ rowKeep S, c5Rank k ≤ c5Rank n → nodeIsByz k = false →
      ((impl f).node st k).fast.vote = some (some b.2) := by
  rcases C.report j hj hjb with hv | ⟨T, B, hrow, hguard⟩
  · rw [((das_groupInv hval).row j _ hr).1] at hv
    cases hv
  · have he : T = S := (Prod.mk.inj (Option.some.inj (hrow.symm.trans hr))).1
    rw [he] at hguard
    exact hguard

/-- The shared ordinary row of a standard certificate cannot be a
flexible stub. Its retained set therefore contains the positive signer. -/
private theorem das_cross_std {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {n : ℕ} {b b' : Ballot} (hq : IsQuorum b.1) (hnb : nodeIsByz n = false)
    (C : CertifiedCross st n b) (C' : CertifiedStd st b') : b.2 = b'.2 := by
  have G := das_groupInv hval
  obtain ⟨Q, hQ, hRK, hrep⟩ := C'.quorum
  have agree : ∀ k ∈ Q, nodeIsByz k = false →
      ((impl f).node st k).fast.vote = some (some b.2) → b.2 = b'.2 := by
    intro k hk hkb hp
    rcases hrep k hk hkb with hv | ⟨-, ⟨B, hr⟩ | ⟨-, S, B, -, hr⟩⟩
    · rw [hp] at hv
      exact Option.some.inj (Option.some.inj hv)
    · rw [(G.row k _ hr).1] at hp
      cases hp
    · rw [(G.row k _ hr).1] at hp
      cases hp
  obtain ⟨j, hj, hj', hjh⟩ := quorum_overlap_exists_honest hq hQ
  have hjb := (node_is_byz_false j).2 hjh
  rcases hrep j hj' hjb with hv | ⟨-, ⟨B, hr⟩ | ⟨-, S, B, hflex, hr⟩⟩
  · exact (cross_vote hval C hj hjb hv).symm
  · have hn := (cross_row hval C hj hjb hr).2.1
    exact agree n (hRK hn) hnb (C.selfVote hnb)
  · have hne := (cross_row hval C hj hjb hr).1
    rw [hflex.1] at hne
    cases hne

/-- Compare the two signers on the roster of any honest shared row. -/
private theorem das_cross_cross {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {n n' : ℕ} {b b' : Ballot} (hq : IsQuorum b.1) (hq' : IsQuorum b'.1)
    (hnb : nodeIsByz n = false) (hnb' : nodeIsByz n' = false)
    (C : CertifiedCross st n b) (C' : CertifiedCross st n' b') : b.2 = b'.2 := by
  obtain ⟨j, hj, hj', hjh⟩ := quorum_overlap_exists_honest hq hq'
  have hjb := (node_is_byz_false j).2 hjh
  rcases C.report j hj hjb with hv | ⟨S, B, hrow, -, hn, hpre⟩
  · exact cross_vote hval C' hj' hjb hv
  · obtain ⟨-, hn', hpre'⟩ := cross_row hval C' hj' hjb hrow
    rcases Nat.le_total (c5Rank n) (c5Rank n') with hle | hle
    · have hp := hpre' n hn hle hnb
      rw [C.selfVote hnb] at hp
      exact Option.some.inj (Option.some.inj hp)
    · have hp := hpre n' hn' hle hnb'
      rw [C'.selfVote hnb'] at hp
      exact (Option.some.inj (Option.some.inj hp)).symm

/-- A shared row forces the five-report certificate onto its named
roster. Each of its three rank guards then determines the value. -/
private theorem das_cross_five {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {n n' : ℕ} {b b' : Ballot} (hq : IsQuorum b.1) (hq' : IsQuorum b'.1)
    (hnb : nodeIsByz n = false) (hnb' : nodeIsByz n' = false)
    (C : CertifiedCross st n b) (C' : Certified5 st n' b') : b.2 = b'.2 := by
  have G := das_groupInv hval
  have hf2 := f_eq_two_of_len7 f C'.hpar
  obtain ⟨V, R, hVsub, hRsub, hVRlen, hVrep, hRrep, -, -⟩ := C'.witness
  let Q := participants.filter fun j => inNats j V || inNats j R
  have hQ : IsQuorum Q := by
    have hnd : (V ++ R).Nodup :=
      List.nodup_append.2 ⟨sublist_participants_nodup f hVsub, sublist_participants_nodup f hRsub,
        fun a ha k hk heq => (hRrep k hk).2.1 (heq ▸ ha)⟩
    have h1 := hnd.length_le_of_subset (l₂ := Q) fun j hj => by
      rcases List.mem_append.1 hj with h | h
      · exact List.mem_filter.2 ⟨hVsub.subset h, by simp [(inNats_iff _ _).2 h]⟩
      · exact List.mem_filter.2 ⟨hRsub.subset h, by simp [(inNats_iff _ _).2 h]⟩
    rw [List.length_append] at h1
    exact sublist_isQuorum f List.filter_sublist (by omega)
  obtain ⟨j, hj, hj', hjh⟩ := quorum_overlap_exists_honest hq hQ
  have hjb := (node_is_byz_false j).2 hjh
  have hjVR := (List.mem_filter.1 hj').2
  rw [Bool.or_eq_true, inNats_iff, inNats_iff] at hjVR
  rcases hjVR with hjV | hjR
  · exact (cross_vote hval C hj hjb (hVrep j hjV hjb)).symm
  · obtain ⟨B, hr, -⟩ := (hRrep j hjR).2.2.2 hjb
    obtain ⟨-, hn, hpre⟩ := cross_row hval C hj hjb hr
    have hp := C.selfVote hnb
    rcases C'.guard with ⟨hn', hv', hpre'⟩ | htop | ⟨r, -, hrow, hrest⟩
    · rcases Nat.le_total (c5Rank n) (c5Rank n') with hle | hle
      · rcases hpre' n hn hle hnb with hv | ⟨D, hD⟩
        · rw [hp] at hv
          exact Option.some.inj (Option.some.inj hv)
        · rw [(G.row n _ hD).1] at hp
          cases hp
      · have hp' := hv' hnb'
        rw [hpre n' hn' hle hnb'] at hp'
        exact Option.some.inj (Option.some.inj hp')
    · by_cases ht : n ∈ c5Top3 (rowKeep b'.1)
      · have hv := htop n ht hnb
        rw [hp] at hv
        exact Option.some.inj (Option.some.inj hv)
      · obtain ⟨hsubR, -, -, -⟩ := das_rowKeep_props f hq'
        have hrkLen := das_rowKeep_len7 f C'.hpar hq'
        have hsub7 : (rowKeep b'.1).Sublist (List.range 7) := by
          have h7 : 3 * f + 1 = 7 := by omega
          rw [← h7]
          exact hsubR
        obtain ⟨htSubR, htLen, horder⟩ := c5Top3_props hsub7 hrkLen
        have htSub : (c5Top3 (rowKeep b'.1)).Sublist participants :=
          htSubR.trans (by rw [StandardConfig.participants_eq (f := f)]; exact hsubR)
        obtain ⟨k, hk, hkh⟩ := weak_quorum_exists_honest (sublist_isWeakQuorum f htSub (by omega))
        have hkb := (node_is_byz_false k).2 hkh
        have hv := htop k hk hkb
        rw [hpre k (htSubR.subset hk) (horder n hn ht k hk) hkb] at hv
        exact Option.some.inj (Option.some.inj hv)
    · by_cases heq : n = r
      · subst r
        obtain ⟨D, hD⟩ := hrow hnb
        rw [(G.row n _ hD).1] at hp
        cases hp
      · have hv := hrest n hn heq hnb
        rw [hp] at hv
        exact Option.some.inj (Option.some.inj hv)

/-- A six-report certificate with no shared honest positive must have
two honest rows for the same roster in the cross support. -/
private theorem das_cross_six {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {n : ℕ} {b b' : Ballot} (hq : IsQuorum b.1) (hq' : IsQuorum b'.1)
    (C : CertifiedCross st n b) (C' : Certified6 st b') : b.2 = b'.2 := by
  have hf2 := f_eq_two_of_len7 f C'.hpar
  obtain ⟨V, R, hVsub, hRsub, -, hVrep, hRrep, hgrd6, -, -⟩ := C'.witness
  obtain ⟨q, hqmem, hsub⟩ := hq
  rw [StandardConfig.quorums_eq (f := f), List.mem_sublistsLen] at hqmem
  have hqP : q.Sublist participants := by
    rw [StandardConfig.participants_eq (f := f)]
    exact hqmem.1
  by_cases hVQ : ∃ j ∈ V, nodeAssump j = .honest ∧ j ∈ q
  · obtain ⟨j, hjV, hjh, hjq⟩ := hVQ
    have hjb := (node_is_byz_false j).2 hjh
    exact (cross_vote hval C (hsub hjq) hjb (hVrep j hjV hjb)).symm
  · obtain ⟨r, hr, s, hs, -, -, hne, hrq, hsq, hrh, hsh⟩ :=
      cert6_two_honest_rows hq' C' hVsub hRsub hqP (by omega)
        (fun j hj => (hRrep j hj).2.1) hgrd6 (fun j hj hjh hjq => hVQ ⟨j, hj, hjh, hjq⟩)
    have hrb := (node_is_byz_false r).2 hrh
    have hsb := (node_is_byz_false s).2 hsh
    obtain ⟨B, hB⟩ := (hRrep r hr).2.2.2 hrb
    obtain ⟨D, hD⟩ := (hRrep s hs).2.2.2 hsb
    exact absurd (C.distinct r (hsub hrq) s (hsub hsq) hrb hsb _ _ _ hB hD) hne

/-- Any two certified ballots at honest nodes certify the same value. -/
theorem das_certified_uniq {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {n n' : ℕ} {b b' : Ballot} (hq : IsQuorum b.1) (hq' : IsQuorum b'.1)
    (hnb : nodeIsByz n = false) (hnb' : nodeIsByz n' = false)
    (C : Certified st n b) (C' : Certified st n' b') : b.2 = b'.2 := by
  rcases C with C | C | C | C <;> rcases C' with C' | C' | C' | C'
  · exact das_certified_uniq_std hval hq hq' C C'
  · exact (das_certified_uniq_5_std hval hq' hq hnb' C' C).symm
  · exact (das_certified_uniq_6_std hval hq' hq C' C).symm
  · exact (das_cross_std hval hq' hnb' C' C).symm
  · exact das_certified_uniq_5_std hval hq hq' hnb C C'
  · exact das_certified_uniq_5_5 hval hq hq' hnb hnb' C C'
  · obtain ⟨V, R, hVsub, hRsub, hVRlen, hVrep, hRrep, hPF, hPP⟩ := C.witness
    exact (das_certified_uniq_6_vr hval hq' C' hVsub hRsub hVRlen hVrep
      (fun j hj => let ⟨a, b0, c, d⟩ := hRrep j hj; ⟨a, b0, c, fun hh => (d hh).imp fun body h => h.1⟩)
      hPF hPP).symm
  · exact (das_cross_five hval hq' hq hnb' hnb C' C).symm
  · exact das_certified_uniq_6_std hval hq hq' C C'
  · obtain ⟨V', R', hV'sub, hR'sub, hVR'len, hV'rep, hR'rep, hPF', hPP'⟩ := C'.witness
    exact das_certified_uniq_6_vr hval hq C hV'sub hR'sub hVR'len hV'rep
      (fun j hj => let ⟨a, b0, c, d⟩ := hR'rep j hj; ⟨a, b0, c, fun hh => (d hh).imp fun body h => h.1⟩)
      hPF' hPP'
  · obtain ⟨V', R', hV'sub, hR'sub, hVR'len, hV'rep, hR'rep, -, hPF', hPP'⟩ := C'.witness
    exact das_certified_uniq_6_vr hval hq C hV'sub hR'sub (by omega) hV'rep hR'rep hPF' hPP'
  · exact (das_cross_six hval hq' hq C' C).symm
  · exact das_cross_std hval hq hnb C C'
  · exact das_cross_five hval hq hq' hnb hnb' C C'
  · exact das_cross_six hval hq hq' C C'
  · exact das_cross_cross hval hq hq' hnb hnb' C C'

/-- Seven-member certificates compare using only evidence of the
senders in each roster. No additional honesty assumption on a
receiver is needed to compare its recorded commitment. -/
private theorem strict_commit_eq {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    (h7 : participants.length = 7) {n n' : ℕ} {b b' : Ballot}
    (h : ((impl f).node st n).fast.grp.state = some (some b))
    (h' : ((impl f).node st n').fast.grp.state = some (some b')) : b.2 = b'.2 := by
  have G := das_groupInv hval
  obtain ⟨-, -, hq, -, ⟨_, _, hc⟩ | ⟨hne, _⟩⟩ := G.commit n b h
  · obtain ⟨-, -, hq', -, ⟨_, _, hc'⟩ | ⟨hne, _⟩⟩ := G.commit n' b' h'
    · rcases das_strict_commit hval h7 hq hc with ⟨_, x⟩ | x | x <;>
        rcases das_strict_commit hval h7 hq' hc' with ⟨_, y⟩ | y | y
      · exact x.eq_double f h7 y
      · exact x.eq_switch f h7 y
      · exact (y.eq_double f h7 x).symm
      · exact x.eq_double f h7 y
      · exact x.eq_switch f h7 y
      · exact (y.eq_switch f h7 x).symm
      · exact x.eq_double f h7 y
      · exact x.eq_switch f h7 y
      · exact x.eq_rigid y
    · exact (hne h7).elim
  · exact (hne h7).elim

/-- The honest nodes that have committed have committed to the same value. -/
theorem das_commit_uniq {st : (impl f).State} (hval : (impl f).sem.ValidState st) {n n' : ℕ}
    {b b' : Ballot} (hnb : nodeIsByz n = false) (hnb' : nodeIsByz n' = false)
    (h : ((impl f).node st n).fast.grp.state = some (some b))
    (h' : ((impl f).node st n').fast.grp.state = some (some b')) : b.2 = b'.2 := by
  have G := das_groupInv hval
  obtain ⟨-, -, hq, -, C⟩ := G.commit n b h
  obtain ⟨-, -, hq', -, C'⟩ := G.commit n' b' h'
  rcases C with ⟨h7, _, hc⟩ | ⟨hn7, C⟩
  · exact strict_commit_eq hval h7 h h'
  · rcases C' with ⟨h7, _⟩ | ⟨_, C'⟩
    · exact (hn7 h7).elim
    · exact das_certified_uniq hval hq hq' hnb hnb' C C'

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
          (k ∈ ((impl f).node st m).fast.grp.rowAckMsgs ∨ participants.length ≠ 7 ∧
            ∃ S, (k, S) ∈ ((impl f).node st m).fast.grp.ackMsgs))) →
      ∃ k c', nodeIsByz k = false ∧ ((impl f).node st k).fast.grp.state = some (some c') ∧ c'.2 = b.2 := by
    intro W hwq hW
    obtain ⟨k, hk, hkh⟩ := weak_quorum_exists_honest hwq
    have hkb := (node_is_byz_false k).2 hkh
    rcases hW k hk with ⟨c', hst, -, hc2'⟩ | ⟨hv, hra | ⟨hn7, S, hack⟩⟩
    · exact ⟨k, c', hkb, G.stateRecv m _ hst hkb, hc2'⟩
    · have hkv := (das_fastInv hval).voteRecv m _ hv hkb
      obtain ⟨c', hkc, ⟨r, hr, -⟩ | ⟨hkv', -⟩⟩ := G.rowAckRecv m _ hra hkb
      · have hvn := (G.row k r hr).1
        rw [hkv] at hvn; cases hvn
      · rw [hkv] at hkv'
        exact ⟨k, c', hkb, hkc, (Option.some.inj (Option.some.inj hkv')).symm⟩
    · have hkv := (das_fastInv hval).voteRecv m _ hv hkb
      obtain ⟨c', hkc, -⟩ := G.ackRecv m _ hack hkb
      obtain ⟨-, -, -, hself, -⟩ := G.commit k c' hkc
      rcases hself hn7 hkb with hcv | ⟨r, hkr⟩
      · rw [hkv] at hcv
        exact ⟨k, c', hkb, hkc, (Option.some.inj (Option.some.inj hcv)).symm⟩
      · rw [(G.row k _ hkr).1] at hkv
        cases hkv
  have hval_eq : ∀ c, ((impl f).node st j).fast.grp.state = some (some c) → c.2 = b.2 := by
    intro c hjs
    rcases h.2.1 with ⟨hn7, S, hSq, R, hR, E, hE, h5, h6⟩ | hsf | ⟨W, hwq, hW⟩ | ⟨h7, S, hlocal⟩
    · obtain ⟨-, -, hqc, -, Cc⟩ := G.commit j c hjs
      rcases Cc with ⟨h7, _⟩ | ⟨_, Cc⟩
      · exact (hn7 h7).elim
      exact das_certified_uniq (b' := (S, b.2)) hval hqc hSq hjb hjb Cc
        (.inl (das_certified_of_snapshot (b := (S, b.2)) hval hR hE h5 h6))
    · obtain ⟨k, c', hkb, hkc, hc2'⟩ := hval_of_wq (stateFull b.1) (das_stateFull_weak_quorum f h.1) hsf
      exact (das_commit_uniq hval hjb hkb hjs hkc).trans hc2'
    · obtain ⟨k, c', hkb, hkc, hc2'⟩ := hval_of_wq W hwq hW
      exact (das_commit_uniq hval hjb hkb hjs hkc).trans hc2'
    · exact strict_commit_eq (b' := (S, b.2)) hval h7 hjs hlocal
  rcases h.2.2 j hj with ⟨c, hs, -, hc2⟩ | ⟨S, ha⟩ | hra | witness
  · exact ⟨c, G.stateRecv m _ hs hjb, hc2⟩
  · obtain ⟨c, hjs, -⟩ := G.ackRecv m _ ha hjb
    exact ⟨c, hjs, hval_eq c hjs⟩
  · obtain ⟨c, hjs, -⟩ := G.rowAckRecv m _ hra hjb
    exact ⟨c, hjs, hval_eq c hjs⟩
  · have e := das_identity hval m witness.2.1
    subst j
    exact ⟨_, witness.2.2.1, rfl⟩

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


/-- A symbolic shortcut forces every genuine group commitment, including
one using a row from an alternative roster, to the same value. -/
theorem das_commit_of_short {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {m : ℕ} {v : ConsensusVal} (h : ((impl f).node st m).fast.Shortcut v)
    {n : ℕ} {b : Ballot}
    (hc : ((impl f).node st n).fast.grp.state = some (some b)) : b.2 = v := by
  haveI : StandardConfig 2 :=
    (f_eq_two_of_len7 f h.1) ▸ (inferInstance : StandardConfig f)
  have hs := das_symShortcut hval h
  rcases das_commit_backers hval hc with ⟨q, hq, hb⟩ |
    ⟨_, q, _, _, _, hq, _, _, _, _, _, _, _, _, _, _, hb⟩
  · apply hs.eq_strong hq
    intro j hj hp hh
    exact das_short_back hval hs hp hh ((hb j hj ((node_is_byz_false j).2 hh)).imp id And.right)
  · obtain ⟨i, hi, hp, hn, hh⟩ := Symbolic.genuine_other hq
    exact (das_symFacts hval).vote_back i v b.2 hh (hs.other_vote hp hn hh) (hb i hi hn hh)

/-- Even the sender of a symbolic vote supplies the shortcut value to
the public lock. The open-state and fallback tests handle distinct cases. -/
theorem das_cand_of_short {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {m : ℕ} {v : ConsensusVal} (h : ((impl f).node st m).fast.Shortcut v)
    {n : ℕ} {w : ConsensusVal} (hh : nodeAssump n = .honest)
    (hc : ((impl f).node st n).fast.lock.cand = some w) : w = v := by
  have hs := das_symShortcut hval h
  obtain ⟨hn, hc⟩ := (das_lockInv hval).cand n w hc
  rcases hc with ⟨b, hb, rfl⟩ | ⟨_, hq, hg, _⟩ |
    ⟨_, ⟨hv, hk⟩ | ⟨hv, _⟩ | ht⟩
  · exact das_commit_of_short hval h hb
  · rcases hq with hq | hq
    · exact hs.eq_open (das_symSound hval n) hq
        (fun _ hj hjh => by
          obtain ⟨hp, hb⟩ := das_symBack hval hj hjh
          exact ⟨hp, das_short_back hval hs hp hjh hb⟩) (hg h.1)
    rcases split_conflict hval hq with ⟨i, hi, hn, hh⟩ |
      ⟨h0, h1, d, y, z, hp, hd1, hd, _, hy, hz, hne⟩
    · obtain ⟨hp, hb⟩ := das_symBack hval hi hh
      exact hs.eq_nonSymbol hp hh (fun he => (hn he).elim) (das_short_back hval hs hp hh hb)
    · obtain ⟨u, hu⟩ := hs.symbolic h1
      have eu : u = v := Classical.byContradiction fun e => hs.dissent h1 hu e h0
      have ey : y = u := Option.some.inj (Option.some.inj (hy.symm.trans hu.2))
      have ez : z = v := Option.some.inj (Option.some.inj (hz.symm.trans (hs.other_vote hp hd1 hd)))
      exact (hne ((ey.trans eu).trans ez.symm)).elim
  · by_cases hn1 : n = 1
    · subst n
      obtain ⟨u, hu⟩ := hs.symbolic hh
      have ht : ((impl f).node st 1).fast.endorsements.symbolic = true := hu.1
      rcases hk with hf | hk
      · rw [hf] at ht
        cases ht
      · exact hs.eq_kept (das_symSound hval 1) hh ⟨ht, hv⟩ hk
    · exact hs.eq_nonSymbol hn hh (fun he => (hn1 he).elim) (.inl hv)
  · by_cases hn1 : n = 1
    · subst n
      obtain ⟨u, hu⟩ := hs.symbolic hh
      have hvu : ((impl f).node st 1).fast.vote = some (some u) := hu.2
      rw [hv] at hvu
      cases hvu
    · have hvv : ((impl f).node st n).fast.vote = some (some v) :=
        hs.other_vote hn hn1 hh
      rw [hv] at hvv
      cases hvv
  · exact hs.eq_triple (das_symSound hval n) ht

/-- If a node knows that the commit `b` is decided, then no honest node has another candidate than the
value of `b`. -/
theorem das_cand_of_group {st : (impl f).State} (hval : (impl f).sem.ValidState st) {m : ℕ}
    {b : Ballot} (h : ((impl f).node st m).fast.GrpDecided b)
    {n : ℕ} {w : ConsensusVal} (hh : nodeAssump n = .honest)
    (hc : ((impl f).node st n).fast.lock.cand = some w) : w = b.2 := by
  have hdead : ¬ ((impl f).node st n).fast.Dead b := fun hd => by
    obtain ⟨j, hj, hjh, hne⟩ := das_dead hval h.1 hd.weaken
    obtain ⟨c, hjs, hc2⟩ := das_decided_commit hval h hj hjh
    exact hne c hjs hc2
  rcases ((das_lockInv hval).cand n w hc).2 with ⟨c, hs, he⟩ | ⟨-, -, -, hc⟩ | ⟨hc, -⟩
  · obtain ⟨j, hj, hjh⟩ := quorum_exists_honest h.1
    obtain ⟨c', hjs, hc2'⟩ := das_decided_commit hval h hj hjh
    rw [← he, das_commit_uniq hval ((node_is_byz_false n).2 hh) ((node_is_byz_false j).2 hjh) hs hjs, hc2']
  · by_contra hne
    exact hdead (hc b h.1 (Ne.symm hne))
  · exact absurd (hc b h.1) hdead

/-- At a receiver, interpret each denial as two separate observations.
An honest positive commitment contradicts an ordinary denial. -/
private def restrictedView (F : Fast) : Strict.Restricted4.View ConsensusVal where
  against i x := i ∈ F.grp.states fun o => !isCommitVal x o
  released x := F.released x = true

private theorem commit_not_against {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {i n : ℕ} {b : Ballot} (hh : nodeIsByz i = false)
    (hc : ((impl f).node st i).fast.grp.state = some (some b)) :
    ¬ (restrictedView ((impl f).node st n).fast).against i b.2 := by
  intro he
  obtain ⟨-, o, hm, hneg⟩ := Group.mem_states.1 he
  have hs := (das_groupInv hval).stateRecv n _ hm hh
  have ho : o = some b := Option.some.inj (hs.symm.trans hc)
  rw [ho, isCommitVal_iff.2 ⟨b, rfl, ((das_groupInv hval).commit i _ hc).2.2.1, rfl⟩] at hneg
  cases hneg

/-- The single recipient has committed locally. At 5 a binding
positive vote and the genuine offer rule out an explicit release. -/
private theorem offer_not_dead {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {m n : ℕ} {v : ConsensusVal} (h : ((impl f).node st m).fast.OfferedDecision v) :
    ¬ ((impl f).node st n).fast.Dead (Strict.Restricted4.via5, v) := by
  obtain ⟨h7, h4, hs, hc, -, hv, ha⟩ := h
  obtain ⟨rfl, h4b⟩ := das_fourth hval h4
  have hq := ((das_groupInv hval).commit _ _ hc).2.2.1
  let A := restrictedView ((impl f).node st n).fast
  have h4n : ¬ A.against 4 v := commit_not_against hval h4b hc
  have signers : ∀ i ∈ Strict.Restricted4.via5, nodeAssump i = .honest →
      (¬ A.against i v) ∨ (i = 5 ∧ ¬ A.released v) := by
    intro i hi hh
    have hb := (node_is_byz_false i).2 hh
    by_cases h5 : i = 5
    · subst i
      refine .inr ⟨rfl, ?_⟩
      intro hr
      obtain ⟨o, ho, hn⟩ := Fast.released_iff.1 hr
      have he := (das_closure hval ho hb).2
      have he' := das_offerSeen hval hs hb
      rw [he] at he'
      cases o with
      | none => cases he'
      | some w =>
        have h5w := (das_five hval he).five hh
        have h5v := (das_fastInv hval).voteRecv _ _ hv hb
        exact hn (Option.some.inj (h5w.symm.trans h5v))
    left
    by_cases h4' : i = 4
    · exact h4'.symm ▸ h4n
    have hi' : i ∈ [1, 2, 3] := by
      simp only [Strict.Restricted4.via5, List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
      tauto
    obtain ⟨b, hcb, -⟩ := (das_groupInv hval).rowAckRecv 4 i (ha i hi') hb
    have he : b.2 = v := das_commit_uniq hval hb h4b hcb hc
    rw [← he]
    exact commit_not_against hval hb hcb
  intro hd
  apply A.not_dead_of_return _ hq v h4n signers
  refine ⟨_, hd, ?_⟩
  intro i hi
  obtain ⟨hi, hx⟩ := Fast.mem_against.mp hi
  exact ⟨hi, hx h7⟩

theorem das_cand_of_offer {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {m : ℕ} {v : ConsensusVal} (h : ((impl f).node st m).fast.OfferedDecision v)
    {n : ℕ} {w : ConsensusVal} (hh : nodeAssump n = .honest)
    (hc : ((impl f).node st n).fast.lock.cand = some w) : w = v := by
  have hm := h.2.2.2.1
  have hq := ((das_groupInv hval).commit _ _ hm).2.2.1
  have hn := offer_not_dead (n := n) hval h
  rcases ((das_lockInv hval).cand n w hc).2 with ⟨b, hb, he⟩ | ⟨-, -, -, hd⟩ | ⟨hd, -⟩
  · exact he.symm.trans (das_commit_uniq hval ((node_is_byz_false n).2 hh)
      (das_fourth hval h.2.1).2 hb hm)
  · by_contra hne
    exact hn (hd _ hq (Ne.symm hne))
  · exact (hn (hd _ hq)).elim


/-- A local vote is produced by an honest transition. The relayed
certificate includes the local vote that preceded the switch. -/
private theorem relay_honest {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {m : ℕ} {y : ConsensusVal}
    (h : ((impl f).node st m).fast.vote = some (some y)) : nodeIsByz m = false := by
  induction hval with
  | init => simp [node_init, Node.init] at h
  | @step st st' _ hs ih =>
    rcases step_fast_source hs m with e | ⟨_, hm, _⟩
    · rw [e] at h
      exact ih h
    · exact hm

/-- On a roster that omits the primary, the neutral ordinary signer
cannot be used. A conflicting positive therefore forces a switch. -/
private theorem relay_switch {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {m : ℕ} {v : ConsensusVal} (h7 : participants.length = 7)
    (hy : ∃ y, ((impl f).node st m).fast.vote = some (some y) ∧ y ≠ v)
    {S : List ℕ} (hc : ((impl f).node st m).fast.grp.state = some (some (S, v)))
    (absent : 0 ∉ S) :
    m ∈ participants ∧ m ∈ S ∧ ((impl f).node st m).fast.endorsements.mark = none := by
  obtain ⟨y, hy, hne⟩ := hy
  have G := das_groupInv hval
  obtain ⟨hp, _, _, _, localProof⟩ := G.commit m _ hc
  rcases localProof with ⟨_, _, hr | hs⟩ | ⟨hn, _⟩
  · have self : (m, some v) ∈ ((impl f).node st m).fast.voteMsgs ∨
        ∃ r, ((impl f).node st m).fast.grp.row = some r := by
      rcases hr with regular | ⟨_, double⟩ | late
      · exact regular.1.resolve_right (fun neutral => absent neutral.1)
      · exact double.self
      · exact .inl late.2.1
    rcases self with hv | ⟨r, hr⟩
    · have e := (das_fastInv hval).voteRecv m _ hv (relay_honest hval hy)
      exact (hne (Option.some.inj (Option.some.inj (hy.symm.trans e)))).elim
    · have e := (G.row m _ hr).1
      rw [hy] at e
      cases e
  · exact ⟨hp, hs.1, hs.2.2.2.1⟩
  · exact (hn h7).elim

/-- If a different candidate remains possible, both augmented
quorums were ruled out by disclosed states. All genuine relays
and the receiver committed v, so the remaining identity is honest. -/
private theorem relay_anchor {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {m n : ℕ} {v : ConsensusVal} {S C : List ℕ} {a : ℕ}
    (hm : nodeIsByz m = false)
    (hc : ((impl f).node st m).fast.grp.state = some (some (S, v)))
    (hack : ∀ j ∈ C, j ∈ ((impl f).node st m).fast.grp.rowAckMsgs)
    (hq : IsQuorum (a :: m :: C)) (hd : ((impl f).node st n).fast.grp.Dead (a :: m :: C, v)) :
    nodeAssump a = .honest := by
  obtain ⟨j, hj, hh, he⟩ := das_dead hval hq hd
  simp only [List.mem_cons] at hj
  rcases hj with rfl | rfl | hj
  · exact hh
  · exact (he _ hc rfl).elim
  · have hb := (node_is_byz_false j).2 hh
    obtain ⟨b, hjc, _⟩ := (das_groupInv hval).rowAckRecv m _ (hack j hj) hb
    have e : b.2 = v := das_commit_uniq hval hb hm hjc hc
    exact (he b hjc e).elim

/-- When recovery can exclude the commitment, a genuine relayer
ties both anchor votes to the same value. Its mark and direct vote
determine the primary advertisement. -/
private theorem relay_votes {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {m n : ℕ} {v : ConsensusVal} (h : ((impl f).node st m).fast.Relayed v)
    (hd : ∀ Q, IsQuorum Q → ((impl f).node st n).fast.grp.Dead (Q, v)) :
    ((impl f).node st m).fast.endorsements.mark = none ∧
      ∀ i ∈ participants, i ≠ m → nodeAssump i = .honest →
        ((impl f).node st i).fast.vote = some (some v) := by
  obtain ⟨h7, hy, ⟨S, hc, hs0, hs1⟩, k, _, _, _, hpos, C, hw, hq0, hq1, hC⟩ := h
  obtain ⟨hp, hs, hneutral⟩ := relay_switch hval h7 hy hc hs0
  obtain ⟨y, hy, hdiff⟩ := hy
  have hm := relay_honest hval hy
  have V := das_fastInv hval
  have G := das_groupInv hval
  have M := das_signals hval
  have hmk : m = k := by
    by_contra hne
    have hm0 : m ≠ 0 := by intro e; subst m; exact hs0 hs
    have hm1 : m ≠ 1 := by intro e; subst m; exact hs1 hs
    have e := V.voteRecv m _ (hpos m hp hm0 hm1 hne).2 hm
    exact hdiff (Option.some.inj (Option.some.inj (hy.symm.trans e)))
  subst k
  have hack : ∀ j ∈ C, j ∈ ((impl f).node st m).fast.grp.rowAckMsgs :=
    fun j hj => (hC j hj).2.2.2.2
  have h0 := relay_anchor hval hm hc hack hq0 (hd _ hq0)
  have h1 := relay_anchor hval hm hc hack hq1 (hd _ hq1)
  obtain ⟨j, hj, hjh⟩ := weak_quorum_exists_honest hw
  have jb := (node_is_byz_false j).2 hjh
  obtain ⟨pj, j0, j1, jm, ja⟩ := hC j hj
  obtain ⟨mj, vj⟩ := hpos j pj j0 j1 jm
  have jv := V.voteRecv m _ vj jb
  obtain ⟨x, mx⟩ := M.marked m j mj jb
  have e : x = v := Option.some.inj (Option.some.inj ((M.positive j x mx).1.symm.trans jv))
  subst x
  obtain ⟨b, hcj, ⟨r, hr, _⟩ | ⟨_, ready⟩⟩ := G.rowAckRecv m _ ja jb
  · have he := (G.row j r hr).1
    rw [jv] at he
    cases he
  have eb : b.2 = v := das_commit_uniq hval jb hm hcj hc
  rw [eb] at ready
  obtain ⟨hv0, hmark⟩ := ready h7 j0 j1 (by rw [mx]; rfl)
  have b0 := (node_is_byz_false 0).2 h0
  have b1 := (node_is_byz_false 1).2 h1
  have hm1 : ∃ u, ((impl f).node st 1).fast.endorsements.mark = some u := by
    rcases hmark with hm1 | hsym
    · exact M.marked j 1 hm1 b1
    · exact (M.symbol 1 (M.claim j hsym b1)).2
  obtain ⟨z, mz⟩ := hm1
  obtain ⟨vz, az⟩ := M.positive 1 z mz
  have ax := (M.positive j v mx).2
  have e : z = v := Option.some.inj ((das_advertised hval 1 az b0).symm.trans
    (das_advertised hval j ax b0))
  subst z
  refine ⟨hneutral, ?_⟩
  intro i pi ine ih
  by_cases hi0 : i = 0
  · subst i
    exact V.voteRecv j _ hv0 b0
  by_cases hi1 : i = 1
  · subst i
    exact vz
  exact V.voteRecv m _ (hpos i pi hi0 hi1 ine).2 ((node_is_byz_false i).2 ih)

/-- An open candidate counts an old positive only with an actual
no-commit disclosure. This rules out the switcher's superseded
vote. A closed candidate from a triple needs an actual mark. -/
theorem das_cand_of_relay {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {m : ℕ} {v : ConsensusVal} (h : ((impl f).node st m).fast.Relayed v)
    {n : ℕ} {w : ConsensusVal} (hh : nodeAssump n = .honest)
    (hc : ((impl f).node st n).fast.lock.cand = some w) : w = v := by
  obtain ⟨_, hy, _⟩ := h.2.1
  obtain ⟨S, hcm, _, _⟩ := h.2.2.1
  have mb := relay_honest hval hy
  have G := das_groupInv hval
  have V := das_fastInv hval
  by_cases hsame : w = v
  · exact hsame
  have hnm : n ≠ m := by
    intro e
    subst n
    have hlocal := commitCandidate_of_valid hval m
    unfold Fast.CommitCandidate at hlocal
    rw [hcm] at hlocal
    cases hs : ((impl f).node st m).fast.grp.stateSent <;>
      rw [hs] at hlocal <;> simp [hc, hsame] at hlocal
  obtain ⟨hn, hfrom⟩ := (das_lockInv hval).cand n w hc
  rcases hfrom with ⟨c, hf, he⟩ | ⟨_, hq, _, hdead⟩ | ⟨hdead, hclosed⟩
  · exact he.symm.trans (das_commit_uniq hval ((node_is_byz_false n).2 hh) mb hf hcm)
  · by_contra hne
    obtain ⟨_, others⟩ := relay_votes hval (n := n) h
      (fun Q hQ => (hdead (Q, v) hQ (Ne.symm hne)).weaken)
    have direct : ∃ j ∈ ((impl f).node st n).fast.backers w, nodeAssump j = .honest := by
      rcases hq with hq | hq
      · exact weak_quorum_exists_honest hq
      rcases split_conflict hval hq with ⟨i, hi, _, hh⟩ |
        ⟨_, h1, d, y, z, hp, _, hd, nd, hy, hz, hn⟩
      · exact ⟨i, hi, hh⟩
      have one : 1 ≠ m := by
        intro e
        obtain ⟨T, htc, ht0, ht1⟩ := h.2.2.1
        exact ht1 (e.symm ▸ (relay_switch hval h.1 h.2.1 htc ht0).2.1)
      have dn : d ≠ m := by
        intro e
        subst d
        rw [hcm] at nd
        cases nd
      have py := (V.vote 1 y hy).1
      have ey : y = v := Option.some.inj (Option.some.inj (hy.symm.trans (others 1 py one h1)))
      have ez : z = v := Option.some.inj (Option.some.inj (hz.symm.trans (others d hp dn hd)))
      exact (hn (ey.trans ez.symm)).elim
    obtain ⟨j, hj, hjh⟩ := direct
    have jb := (node_is_byz_false j).2 hjh
    obtain ⟨jp, ⟨hs, back⟩ | ⟨c, hs, _, he⟩⟩ := Fast.mem_backers.1 hj
    · have est := G.stateRecv n _ hs jb
      have jnm : j ≠ m := by
        intro e
        subst j
        rw [hcm] at est
        cases est
      apply hne
      apply (das_symFacts hval).vote_back j v w hjh (others j jp jnm hjh)
      exact back.imp (fun hv => V.voteRecv n _ hv jb)
        fun ⟨r, hr⟩ => ⟨r, G.rowRecv n _ hr jb⟩
    · exact hne (he.symm.trans (das_commit_uniq hval jb mb (G.stateRecv n _ hs jb) hcm))
  · obtain ⟨hneut, others⟩ := relay_votes hval (n := n) h
      (fun Q hQ => (hdead (Q, v) hQ).weaken)
    have hv := others n hn hnm hh
    rcases hclosed with ⟨hw, _⟩ | ⟨hw, _⟩ | ⟨q, hq, ht⟩
    · exact Option.some.inj (Option.some.inj (hw.symm.trans hv))
    · rw [hw] at hv
      cases hv
    · obtain ⟨j, hj, hjh⟩ := weak_quorum_exists_honest hq
      obtain ⟨jp, _, _, hs⟩ := ht j hj
      have hm := das_symSound hval n j _ hjh hs
      have jnm : j ≠ m := by
        intro e
        subst j
        have he := hneut.symm.trans hm.2
        cases he
      have jv := (das_symFacts hval).positive j w hjh hm
      exact Option.some.inj (Option.some.inj (jv.symm.trans (others j jp jnm hjh)))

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
  rcases h with h | h | h | h | ⟨b, rfl, h⟩ | h | h
  · obtain ⟨k, hk, hc⟩ := das_value_cand hval hh hu
    exact das_cand_of_offer hval h hk hc
  · obtain ⟨k, hk, hc⟩ := das_value_cand hval hh hu
    exact das_cand_of_relay hval h hk hc
  · obtain ⟨k, hk, hc⟩ := das_value_cand hval hh hu
    exact das_cand_of_short hval h hk hc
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

/-- Recover a permissible candidate from a genuine commitment. A
disclosed commitment always counts for its own value. Old votes and
rows count only if their sender has explicitly declined to commit. -/
private theorem open_witness {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {n k : ℕ} {b : Ballot} (hkb : nodeIsByz k = false)
    (hk : ((impl f).node st k).fast.grp.state = some (some b))
    (hss : ∀ j ∈ participants, nodeIsByz j = false →
      ∃ o, (j, o) ∈ ((impl f).node st n).fast.grp.stateMsgs)
    (hbs : ∀ j ∈ participants, nodeIsByz j = false →
      (∃ o, (j, o) ∈ ((impl f).node st n).fast.voteMsgs) ∧
        ∀ r, ((impl f).node st j).fast.grp.row = some r →
          ∃ c, (j, c) ∈ ((impl f).node st n).fast.grp.rowMsgs)
    (hterminal : participants.length = 7 → Symbolic.Complete ((impl f).node st n).fast.signal) :
    ((impl f).node st n).fast.Enough b.2 ∧
      (participants.length = 7 → Symbolic.OpenGate ((impl f).node st n).fast.signal b.2) := by
  let F := ((impl f).node st n).fast
  let T := das_symFacts hval
  have G := das_groupInv hval
  have V := das_fastInv hval
  have delivered : ∀ j ∈ participants, nodeAssump j = .honest →
      ∀ x, T.vote j x → (j, some x) ∈ F.voteMsgs := by
    intro j hp hh x hv
    have jb := (node_is_byz_false j).2 hh
    obtain ⟨o, ho⟩ := (hbs j hp jb).1
    have e : o = some x := Option.some.inj ((V.voteRecv n _ ho jb).symm.trans hv)
    exact e ▸ ho
  have committed : ∀ j ∈ participants, nodeAssump j = .honest →
      ∀ c, (j, some c) ∈ F.grp.stateMsgs → j ∈ F.backers b.2 := by
    intro j hp hh c hc
    have jb := (node_is_byz_false j).2 hh
    have e := G.stateRecv n _ hc jb
    exact Fast.mem_backers.2 ⟨hp, .inr ⟨c, hc, (G.commit j _ e).2.2.1,
      das_commit_uniq hval jb hkb e hk⟩⟩
  have counts : ∀ j ∈ participants, nodeAssump j = .honest →
      T.back j b.2 ∨ j = k → j ∈ F.backers b.2 := by
    intro j hp hh hj
    have jb := (node_is_byz_false j).2 hh
    obtain ⟨o, ho⟩ := hss j hp jb
    cases o with
    | some c => exact committed j hp hh c ho
    | none =>
      refine Fast.mem_backers.2 ⟨hp, .inl ⟨ho, ?_⟩⟩
      rcases hj with (hv | ⟨r, hr⟩) | rfl
      · exact .inl (delivered j hp hh _ hv)
      · exact .inr ((hbs j hp jb).2 _ hr)
      · have e := G.stateRecv n _ ho jb
        rw [hk] at e
        cases e
  rcases das_commit_backers hval hk with ⟨Q, hQ, hQrep⟩ |
    ⟨h7, q, d, y, z, hq, hzero, hone, hout, hdp, hr, h0, h1, hy, hn, hz, hback⟩
  · constructor
    · obtain ⟨w, hw, hsub, hh⟩ := quorum_exists_honest_weak_quorum hQ
      refine .inl (is_weak_quorum_superset hw fun i hi => ?_)
      obtain ⟨hp, ih⟩ := hh i hi
      exact counts i hp ih ((hQrep i (hsub hi) ((node_is_byz_false i).2 ih)).imp id And.left)
    · intro h7
      haveI : StandardConfig 2 := (f_eq_two_of_len7 f h7) ▸ (inferInstance : StandardConfig f)
      exact Symbolic.strong_gate (das_symSound hval n) (hterminal h7) hQ
        (fun i hi _ hih =>
          (hQrep i hi ((node_is_byz_false i).2 hih)).imp id (fun e => e.2.2))
  haveI : StandardConfig 2 := (f_eq_two_of_len7 f h7) ▸ (inferInstance : StandardConfig f)
  obtain ⟨w, hw, hsub, hh⟩ := quorum_exists_honest_weak_quorum hq
  have apart : ¬ (0 ∈ w ∧ 1 ∈ w) := fun e => h0 (hh 0 e.1).2
  have member : ∀ i ∈ q, i ≠ 1 → i ∈ participants → nodeAssump i = .honest →
      i ∈ F.otherBacks b.2 := by
    intro i hi hi1 hp ih
    have hi0 : i ≠ 0 := by rintro rfl; exact h0 ih
    exact List.mem_filter.mpr ⟨counts i hp ih (.inl (hback i hi hi1 ih)), decide_eq_true ⟨hi0, hi1⟩⟩
  constructor
  · have weak1 : IsWeakQuorum (1 :: F.otherBacks b.2) := by
      refine is_weak_quorum_superset hw fun i hi => List.mem_cons.mpr ?_
      by_cases hi1 : i = 1
      · exact .inl hi1
      exact .inr (member i (hsub hi) hi1 (hh i hi).1 (hh i hi).2)
    have weak0 : IsWeakQuorum (0 :: F.otherBacks b.2) := by
      obtain ⟨u, hu, hu'⟩ := Symbolic.two_of_weak hw apart (P := fun i => i ∈ F.otherBacks b.2)
        (fun i hi _ hi1 => member i (hsub hi) hi1 (hh i hi).1 (hh i hi).2)
      exact is_weak_quorum_superset hu fun i hi =>
        List.mem_cons.mpr ((List.mem_cons.mp hi).imp_right (fun hi => (hu' i hi).2.2.2))
    obtain ⟨u, hu, hus, hu'⟩ := quorum_exists_honest_weak_quorum hr
    have peers : ∀ i ∈ u, i ≠ d → i ∈ F.otherBacks b.2 := by
      intro i hi hi'
      have him := (List.mem_cons.mp (hus hi)).resolve_left hi'
      obtain ⟨hit, hi1⟩ := List.mem_filter.mp him
      exact member i hit (of_decide_eq_true hi1) (hu' i hi).1 (hu' i hi).2
    by_cases hd : d ∈ u
    swap
    · exact .inl (is_weak_quorum_superset hu fun i hi =>
        (List.mem_filter.mp (peers i hi (by rintro rfl; exact hd hi))).1)
    have dh := (hu' d hd).2
    obtain ⟨o, ho⟩ := hss d hdp ((node_is_byz_false d).2 dh)
    cases o with
    | some c =>
      refine .inl (is_weak_quorum_superset hu fun i hi => ?_)
      by_cases he : i = d
      · subst i
        exact committed d hdp dh c ho
      exact (List.mem_filter.mp (peers i hi he)).1
    | none =>
      have hd0 : d ≠ 0 := by rintro rfl; exact hout hzero
      have hd1 : d ≠ 1 := by rintro rfl; exact hout hone
      refine .inr ⟨h7, weak0, weak1, d, y, z, hdp, hd0, hd1,
        delivered 1 (V.vote 1 _ hy).1 h1 y hy, delivered d hdp dh z (hz dh), hn, ho,
        is_weak_quorum_superset hu fun i hi => List.mem_cons.mpr ?_⟩
      by_cases he : i = d
      · exact .inl he
      exact .inr (peers i hi he)
  · intro _
    right
    apply Symbolic.two_of_weak hw apart
    intro i hi hi0 hi1
    obtain ⟨hp, ih⟩ := hh i hi
    obtain ⟨o, ho⟩ := hterminal h7 i hp hi0 ih
    cases o with
    | none => exact .inl ho
    | some x =>
      have hv := das_symSound hval n i _ ih ho
      have e := T.vote_back i x b.2 ih (T.positive i x ih hv) (hback i (hsub hi) hi1 ih)
      exact .inr (e.symm ▸ ho)

/-- In a complete view every surviving state has one of two genuine
sources. An offer is needed only when its consumer is faulty. -/
private def RecoverySource (st : (impl f).State) (x : ConsensusVal) : Prop :=
  (∃ k c, nodeIsByz k = false ∧ ((impl f).node st k).fast.grp.state = some (some c) ∧
    c.2 = x) ∨
  (participants.length = 7 ∧ nodeIsByz 5 = false ∧ nodeAssump 4 ≠ .honest ∧
    ((impl f).node st 5).fast.endorsements.offered = some x)

private theorem recovery_source {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {n : ℕ} {b : Ballot}
    (hss : ∀ k ∈ participants, nodeIsByz k = false →
      ∃ o, (k, o) ∈ ((impl f).node st n).fast.grp.stateMsgs)
    (hclosed : participants.length = 7 → nodeIsByz 5 = false →
      ∃ o, o ∈ ((impl f).node st n).fast.endorsements.closures)
    (hb : b ∈ ((impl f).node st n).fast.openStates) :
    RecoverySource st b.2 := by
  by_contra hn
  have against : ∀ j ∈ participants, nodeIsByz j = false →
      j ∈ (((impl f).node st n).fast.grp.states fun o => !isCommitVal b.2 o) := by
    intro j hj hjb
    obtain ⟨o, ho⟩ := hss j hj hjb
    refine Group.mem_states.2 ⟨hj, o, ho, ?_⟩
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro hv
    obtain ⟨c, rfl, -, hc⟩ := isCommitVal_iff.1 hv
    exact hn (.inl ⟨j, c, hjb, (das_groupInv hval).stateRecv n _ ho hjb, hc⟩)
  apply (Fast.mem_openStates.1 hb).2.2
  refine is_quorum_superset honest_set_quorum fun j hj => ?_
  obtain ⟨hp, hh⟩ := (honest_set_correct j).1 hj
  have hjb := (node_is_byz_false j).2 hh
  refine Fast.mem_against.2 ⟨against j hp hjb, ?_⟩
  rintro h7 rfl
  by_cases h4 : nodeAssump 4 = .honest
  · right
    refine against 4 ?_ ((node_is_byz_false 4).2 h4)
    have hf := f_eq_two_of_len7 f h7
    rw [StandardConfig.participants_eq (f := f), List.mem_range]
    omega
  · obtain ⟨o, ho⟩ := hclosed h7 hjb
    have he := (das_closure hval ho hjb).2
    exact .inl (Fast.released_iff.2 ⟨o, ho, fun hx =>
      hn (.inr ⟨h7, hjb, h4, he.trans hx⟩)⟩)

/-- Treating 4 as faulty gives exactly an ordinary strict roster. Hence
the offer agrees even with switching, double and rigid commitments. -/
private theorem five_commit_eq {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {x : ConsensusVal} {k : ℕ} {b : Ballot} (h7 : participants.length = 7)
    (h4 : nodeAssump 4 ≠ .honest)
    (ho : ((impl f).node st 5).fast.endorsements.offered = some x)
    (hc : ((impl f).node st k).fast.grp.state = some (some b)) : x = b.2 := by
  obtain ⟨_, _, hq, _, h⟩ := (das_groupInv hval).commit k b hc
  rcases h with ⟨_, _, h⟩ | ⟨hn, _⟩
  · have r := (das_five hval ho).regular f h7 h4
    rcases das_strict_commit hval h7 hq h with ⟨_, g⟩ | g | g
    · exact r.eq_double f h7 g
    · exact r.eq_switch f h7 g
    · exact (g.eq_regular f h7 r).symm
  · exact (hn h7).elim

private theorem recovery_source_eq {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {x y : ConsensusVal} (hx : RecoverySource st x) (hy : RecoverySource st y) :
    x = y := by
  rcases hx with ⟨k, c, hk, hc, he⟩ | ⟨h7, _, h4, ho⟩ <;>
    rcases hy with ⟨l, d, hl, hd, he'⟩ | ⟨h7', _, h4', ho'⟩
  · exact he.symm.trans ((das_commit_uniq hval hk hl hc hd).trans he')
  · exact he.symm.trans (five_commit_eq hval h7' h4' ho' hc).symm
  · exact (five_commit_eq hval h7 h4 ho hd).trans he'
  · exact Option.some.inj (ho.symm.trans ho')

/-- On a surviving offer the genuine positive at 5 supplies validity.
The three genuine positions may include rows. Count an old report
only after seeing the sender's negative ordinary state. -/
private theorem open_five_witness {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {n : ℕ} {x : ConsensusVal} (h7 : participants.length = 7) (h5 : nodeIsByz 5 = false)
    (h4 : nodeAssump 4 ≠ .honest)
    (ho : ((impl f).node st 5).fast.endorsements.offered = some x)
    (hss : ∀ j ∈ participants, nodeIsByz j = false →
      ∃ o, (j, o) ∈ ((impl f).node st n).fast.grp.stateMsgs)
    (hbs : ∀ j ∈ participants, nodeIsByz j = false →
      (∃ o, (j, o) ∈ ((impl f).node st n).fast.voteMsgs) ∧
        ∀ r, ((impl f).node st j).fast.grp.row = some r →
          ∃ c, (j, c) ∈ ((impl f).node st n).fast.grp.rowMsgs)
    (hterminal : participants.length = 7 → Symbolic.Complete ((impl f).node st n).fast.signal)
    (hvoteValid : ∀ j ∈ participants, nodeIsByz j = false → ∀ y,
      ((impl f).node st j).fast.vote = some (some y) → y ∈ ((impl f).node st n).validVotes) :
    x ∈ ((impl f).node st n).validVotes ∧ ((impl f).node st n).fast.Enough x ∧
      (participants.length = 7 → Symbolic.OpenGate ((impl f).node st n).fast.signal x) := by
  have h := das_five hval ho
  have hv : ((impl f).node st 5).fast.vote = some (some x) :=
    h.five ((node_is_byz_false 5).1 h5)
  have V := das_fastInv hval
  have G := das_groupInv hval
  obtain ⟨w, hw, hsub, hh⟩ := h.backers f h7 h4
  have back : ∀ j ∈ w, (das_symFacts hval).back j x := by
    intro j hj
    rcases (hh j hj).2.2 with hv | ⟨d, hd⟩
    · exact .inl hv
    · exact .inr ⟨_, hd⟩
  refine ⟨hvoteValid 5 (V.vote 5 _ hv).1 h5 x hv, .inl ?_, ?_⟩
  · refine is_weak_quorum_superset hw fun j hj => ?_
    obtain ⟨hp, hhon, _⟩ := hh j hj
    have hjb := (node_is_byz_false j).2 hhon
    obtain ⟨o, hstate⟩ := hss j hp hjb
    refine Fast.mem_backers.2 ⟨hp, ?_⟩
    cases o with
    | some c =>
      have hc := G.stateRecv n _ hstate hjb
      exact .inr ⟨c, hstate, (G.commit j _ hc).2.2.1,
        (five_commit_eq hval h7 h4 ho hc).symm⟩
    | none =>
      refine .inl ⟨hstate, ?_⟩
      rcases back j hj with hvj | ⟨r, hr⟩
      · obtain ⟨o, hm⟩ := (hbs j hp hjb).1
        have he : o = some x := Option.some.inj ((V.voteRecv n _ hm hjb).symm.trans hvj)
        exact .inl (he ▸ hm)
      · exact .inr ((hbs j hp hjb).2 _ hr)
  · intro _
    haveI : StandardConfig 2 := (f_eq_two_of_len7 f h7) ▸ (inferInstance : StandardConfig f)
    right
    have apart : ¬ (0 ∈ w ∧ 1 ∈ w) := fun e =>
      (by decide : 0 ∉ Strict.Restricted4.via5) (hsub e.1)
    apply Symbolic.two_of_weak hw apart
    intro j hj hj0 _
    obtain ⟨hp, hhon, _⟩ := hh j hj
    obtain ⟨o, hm⟩ := hterminal h7 j hp hj0 hhon
    cases o with
    | none => exact .inl hm
    | some y =>
      have hmark := das_symSound hval n j _ hhon hm
      have e := (das_symFacts hval).vote_back j y x hhon
        ((das_symFacts hval).positive j y hhon hmark) (back j hj)
      exact .inr (e.symm ▸ hm)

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
          ∃ c, (k, c) ∈ ((impl f).node st n).fast.grp.rowMsgs)
    (hterminal : participants.length = 7 → Symbolic.Complete ((impl f).node st n).fast.signal)
    (hclosed : participants.length = 7 → nodeIsByz 5 = false →
      ∃ o, o ∈ ((impl f).node st n).fast.endorsements.closures)
    (hvoteValid : ∀ j ∈ participants, nodeIsByz j = false → ∀ x,
      ((impl f).node st j).fast.vote = some (some x) → x ∈ ((impl f).node st n).validVotes) :
    ((impl f).node st n).candInput ≠ none := by
  have hopen : ∀ b ∈ ((impl f).node st n).fast.openStates, RecoverySource st b.2 :=
    fun _ hb => recovery_source hval hss hclosed hb
  unfold Node.candInput
  split
  · simp
  · rw [if_pos]
    swap
    · rw [isQuorumB_eq, decide_eq_true_iff]
      refine is_quorum_superset honest_set_quorum fun k hk => ?_
      obtain ⟨hk1, hk2⟩ := (honest_set_correct k).1 hk
      obtain ⟨o, ho⟩ := hss k hk1 ((node_is_byz_false k).2 hk2)
      refine Fast.mem_readyStates.2 ⟨Group.mem_states.2 ⟨hk1, o, ho, rfl⟩, ?_⟩
      rintro h7 rfl
      obtain ⟨v, hv⟩ := hclosed h7 ((node_is_byz_false 5).2 hk2)
      exact List.ne_nil_of_mem hv
    split
    · unfold Node.fallback
      split
      · next v hv =>
        obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 ht
        rw [hw]
        simp only [Option.bind_some]
        split
        · simp
        · next hg =>
          rw [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hg
          obtain ⟨hh, h7⟩ := das_symbol_member hval hg.1
          have hn := ((das_signals hval).symbol n hg.1).1
          subst n
          haveI : StandardConfig 2 := (f_eq_two_of_len7 f h7) ▸ (inferInstance : StandardConfig f)
          rcases Symbolic.sender_gate (das_symSound hval 1) (hterminal h7)
            ((node_is_byz_false 1).1 hh) (z := v) ⟨hg.1, hv⟩ with hk | ⟨y, hy⟩
          · exact (hg.2 (Fast.keepGate_iff.2 hk)).elim
          · obtain ⟨u, hu⟩ := Fast.triple_exists hy
            rw [hu]
            simp
      · exact ht
    · next b l ho =>
      rw [ho] at hopen
      have hsrc := hopen b List.mem_cons_self
      have hw : b.2 ∈ ((impl f).node st n).validVotes ∧
          ((impl f).node st n).fast.Enough b.2 ∧
          (participants.length = 7 → Symbolic.OpenGate ((impl f).node st n).fast.signal b.2) := by
        rcases hsrc with ⟨k, c, hkb, hk, hc⟩ | ⟨h7, h5, h4, ho⟩
        · exact hc ▸ And.intro (hvv k c hkb hk) (open_witness hval hkb hk hss hbs hterminal)
        · exact open_five_witness hval h7 h5 h4 ho hss hbs hterminal hvoteValid
      rw [if_pos]
      · simp
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true,
        Fast.enoughBacks_iff, Bool.or_eq_true, decide_eq_true_iff, Fast.openGate_iff]
      refine ⟨⟨⟨isValid_iff.2 hw.1, fun c hc => ?_⟩, hw.2.1⟩, ?_⟩
      · have other := hopen c (List.mem_cons_of_mem _ hc)
        exact isVoteFor_iff.2 (congrArg some (recovery_source_eq hval other hsrc))
      · by_cases h7 : participants.length = 7
        · exact .inr (hw.2.2 h7)
        · exact .inl h7
  · next hne1 hne2 =>
    cases hst : ((impl f).node st n).fast.grp.state with
    | none => exact absurd hst hs
    | some o =>
      cases o with
      | none => exact absurd hst (by simp at hne1; exact hne1)
      | some b => exact absurd hssent (hne2 b hst)


/-- A shortcut agrees with every form of evidence for returning a value. -/
theorem das_short_sure {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {m m' : ℕ} {v v' : ConsensusVal} (h : ((impl f).node st m).fast.Shortcut v)
    (h' : ((impl f).node st m').Sure v') : v' = v := by
  haveI : StandardConfig 2 :=
    (f_eq_two_of_len7 f h.1) ▸ (inferInstance : StandardConfig f)
  have hs := das_symShortcut hval h
  rcases h' with ho | hr | ht | hu | ⟨b, rfl, hg⟩ | hl
  · exact das_commit_of_short hval h ho.2.2.2.1
  · obtain ⟨S, hc, _, _⟩ := hr.2.2.1
    exact das_commit_of_short hval h hc
  · exact hs.eq_short (das_symShortcut hval ht)
  · exact hs.eq_unanimous (fun i hi hh =>
      (das_fastInv hval).voteRecv m' _ (hu i hi) ((node_is_byz_false i).2 hh))
  · obtain ⟨j, hj, hh⟩ := quorum_exists_honest hg.1
    obtain ⟨c, hc, he⟩ := das_decided_commit hval hg hj hh
    exact he.symm.trans (das_commit_of_short hval h hc)
  · obtain ⟨k, hk, hc⟩ := das_sure_cand hval hl
    exact das_cand_of_short hval h hk hc

/-- A relay return is consistent with each other form of return. -/
theorem das_relay_sure {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {m m' : ℕ} {v v' : ConsensusVal} (h : ((impl f).node st m).fast.Relayed v)
    (h' : ((impl f).node st m').Sure v') : v' = v := by
  obtain ⟨_, hy, _⟩ := h.2.1
  obtain ⟨S, hcm, _, _⟩ := h.2.2.1
  have mb := relay_honest hval hy
  rcases h' with ho | hr | ht | hu | ⟨b, rfl, hg⟩ | hl
  · exact das_commit_uniq hval (das_fourth hval ho.2.1).2 mb ho.2.2.2.1 hcm
  · obtain ⟨_, hy', _⟩ := hr.2.1
    obtain ⟨_, hcm', _, _⟩ := hr.2.2.1
    exact das_commit_uniq hval (relay_honest hval hy') mb hcm' hcm
  · exact (das_commit_of_short hval ht hcm).symm
  · obtain ⟨j, hj, hjh, hrep⟩ := das_commit_report hval hcm
    have hv := (das_fastInv hval).voteRecv m' _ (hu j hj) ((node_is_byz_false j).2 hjh)
    exact ((das_symFacts hval).vote_back j v' v hjh hv
      (hrep.imp id (fun ⟨r, he, _⟩ => ⟨r, he⟩))).symm
  · obtain ⟨j, hj, hh⟩ := quorum_exists_honest hg.1
    obtain ⟨c, hc, he⟩ := das_decided_commit hval hg hj hh
    exact he.symm.trans (das_commit_uniq hval ((node_is_byz_false j).2 hh) mb hc hcm)
  · obtain ⟨k, hk, hc⟩ := das_sure_cand hval hl
    exact das_cand_of_relay hval h hk hc

/-- Every other certificate agrees with the recipient's ordinary
commitment. Against a lock, use the exclusion of a negative quorum. -/
theorem das_offer_sure {st : (impl f).State} (hval : (impl f).sem.ValidState st)
    {m m' : ℕ} {v v' : ConsensusVal} (h : ((impl f).node st m).fast.OfferedDecision v)
    (h' : ((impl f).node st m').Sure v') : v' = v := by
  have hcm := h.2.2.2.1
  have mb := (das_fourth hval h.2.1).2
  rcases h' with ho | hr | ht | hu | ⟨b, rfl, hg⟩ | hl
  · exact das_commit_uniq hval (das_fourth hval ho.2.1).2 mb ho.2.2.2.1 hcm
  · obtain ⟨_, hy, _⟩ := hr.2.1
    obtain ⟨_, hcm', _, _⟩ := hr.2.2.1
    exact das_commit_uniq hval (relay_honest hval hy) mb hcm' hcm
  · exact (das_commit_of_short hval ht hcm).symm
  · have hm := ((das_groupInv hval).commit _ _ hcm).1
    have hv := (das_fastInv hval).voteRecv _ _ (hu m hm) mb
    exact Option.some.inj (Option.some.inj (hv.symm.trans h.2.2.2.2.1))
  · obtain ⟨j, hj, hh⟩ := quorum_exists_honest hg.1
    obtain ⟨c, hc, he⟩ := das_decided_commit hval hg hj hh
    exact he.symm.trans (das_commit_uniq hval ((node_is_byz_false j).2 hh) mb hc hcm)
  · obtain ⟨k, hk, hc⟩ := das_sure_cand hval hl
    exact das_cand_of_offer hval h hk hc


/-- The nodes that know that a value is decided know the same one. -/
theorem das_sure_uniq {st : (impl f).State} (hval : (impl f).sem.ValidState st) {m m' : ℕ}
    {v v' : ConsensusVal} (h : ((impl f).node st m).Sure v)
    (h' : ((impl f).node st m').Sure v') : v = v' := by
  rcases h with ho | hr | hs | h
  · exact (das_offer_sure hval ho h').symm
  · exact (das_relay_sure hval hr h').symm
  · exact (das_short_sure hval hs h').symm
  rcases h' with ho | hr | hs | h'
  · exact das_offer_sure hval ho (.inr (.inr (.inr h)))
  · exact das_relay_sure hval hr (.inr (.inr (.inr h)))
  · exact das_short_sure hval hs (.inr (.inr (.inr h)))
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
    exact das_commit_uniq hval ((node_is_byz_false j).2 hjh) ((node_is_byz_false j').2 hjh') hjs hjs'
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
  rcases hc with ⟨b, hs, rfl⟩ | ⟨hv, hb, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, h⟩ | ht⟩
  · obtain ⟨j, -, hjh, h1⟩ := das_commit_report hval hs
    exact ⟨j, hjh, .inr (das_report_origin hval h1)⟩
  · rcases hb with hb | hb
    swap
    · have hf := f_eq_two_of_len7 f hb.1
      exact ⟨n, hh, .inr ⟨hn, hv, .inr (.inr (by omega))⟩⟩
    obtain ⟨i, hi, ih⟩ := weak_quorum_exists_honest hb
    obtain ⟨j, -, -, h1⟩ := das_backer_report hval hi ih
    have hfp : FastProposed f st v := by
      rcases h1 with h1 | ⟨c, h1⟩
      · exact ((das_fastInv hval).vote j v h1).2.2
      · exact .inr (.inr ((das_groupInv hval).row j c h1).2.2.2.2.2.2.2)
    exact ⟨n, hh, .inr ⟨hn, hv, hfp⟩⟩
  · exact ⟨n, hh, .inr (das_report_origin hval (.inl h))⟩
  · exact ⟨n, hh, .inl (Node.troInput_spec h)⟩
  · obtain ⟨i, _, hih, hv⟩ := Symbolic.triple_origin (das_symSound hval n) ht
    exact ⟨i, hih, .inr (das_report_origin hval (.inl hv))⟩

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
