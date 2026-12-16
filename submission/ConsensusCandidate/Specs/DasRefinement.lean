import ConsensusCandidate.Specs.DasSafety2

/-!
# Refinement of Das to multi-valued agreement

Port of `refine/Das.v`.

The refinement relates the per-node state of `Das.impl` to the abstract `MvaState`: valid votes
and honest proposals agree exactly, byzantine TRO proposals are represented by MVA proposals,
honest commits determine the MVA value, every MVA value has an honest committing witness, and the
implementation's returned flags agree exactly with `MvaState.returns`.

Differences from the Rocq development:
* The Rocq development fixes the standard participant set; this port is parameterized by `StandardConfig f`.
* The two families of RBC states are represented by one `RbcState`, with `Das.rbc1Id` and
  `Das.rbc2Id` distinguishing their instances.
* `TroState` replaces the Rocq map of TRO states; its round-`r` instance is `st.2.inst r`.
* Honest implementation operations are handlers. The refinement obligations therefore concern
  `MvaImplWithRbcTro.doAddValidVote`, `doPropose`, and the explicit external `doReturn`.
* Local probabilistic steps use `RefinesLocalSteps`. A TRO rank distribution stutters pointwise;
  a byzantine TRO proposal takes the corresponding MVA `byzPropose` step.
* The standard Byzantine assumption and the Das TRO configuration are installed explicitly when
  assembling `dasRefinement`.
* The MVA return contract requires both the agreed value and the returning node's own valid vote.
  Accordingly, `Das.impl.tryReturn` additionally checks that its committed result is locally
  validated, and `das_return_allowed` proves both facts. The supplied Rocq archive checks only
  commitment in `specs/das/Das.v` and `refine/Das.v`; those return preconditions need the same
  local-validation premise to satisfy `specs/MVA.v`.
-/

open Semantics
open Byzantine

namespace Das

attribute [local instance_reducible] Das.impl

/-- The node knows that `v` is final if it has committed `v` in round `r` or its fast path has
certified `v` through a restricted acknowledgment, relays, votes or marks. -/
def Node.Final [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant]
    [ConsensusCommittee] (r : ℕ) (v : ConsensusVal) (s : Node) : Prop :=
  s.decision r = .committed v ∨ s.Sure v

section Relation

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] {f : ℕ} [StandardConfig f] [AsksConfig]

/-- Port of `das_refine_mva` (`refine/Das.v`). -/
structure DasRefineMva (f : ℕ) [StandardConfig f] (st : (Das.impl f).State)
    (st_mva : MvaState) : Prop where
  valid_vote : ∀ nid v,
    v ∈ ((Das.impl f).node st nid).validVotes ↔ (nid, v) ∈ st_mva.validVotes
  proposal_honest : ∀ nid v, nodeAssump nid = .honest →
    (((Das.impl f).node st nid).proposal = some v ↔ (nid, v) ∈ st_mva.proposals)
  proposal_byz : ∀ r nid v, nodeAssump nid = .byzantine →
    (nid, v) ∈ (st.2.inst r).proposals → (nid, v) ∈ st_mva.proposals
  value : ∀ r nid v, nodeAssump nid = .honest →
    ((Das.impl f).node st nid).Final r v → st_mva.value = some v
  value_inv : ∀ v, st_mva.value = some v →
    ∃ r nid, nodeAssump nid = .honest ∧ ((Das.impl f).node st nid).Final r v
  «return» : ∀ nid,
    ((Das.impl f).node st nid).returned = true ↔ nid ∈ st_mva.returns

/-- Port of `das_refine_mva_init` (`refine/Das.v`). -/
theorem das_refine_mva_init [ConsensusAssump] : DasRefineMva f (Das.impl f).init MvaState.init where
  valid_vote nid v := by
    change v ∈ Node.init.validVotes ↔ (nid, v) ∈ MvaState.init.validVotes
    simp [Node.init, MvaState.init]
  proposal_honest nid v _ := by
    change Node.init.proposal = some v ↔ (nid, v) ∈ MvaState.init.proposals
    simp [Node.init, MvaState.init]
  proposal_byz r nid v _ := by
    change (nid, v) ∈ (TroState.init.inst r).proposals → _
    simp [TroState.init, TroState.inst, TroInst.init]
  value r nid v _ := by
    change Node.init.Final r v → MvaState.init.value = some v
    rintro (h | hoff | hrel | ht | h | ⟨b, -, h⟩ | h | h)
    · simp [Node.init, Node.decision] at h
    · have h4 := hoff.2.1
      simp [Node.init, Endorsements.init] at h4
    · obtain ⟨y, hy, -⟩ := hrel.2.1
      simp [Node.init] at hy
    · have ha := ht.2.1
      simp [Node.init] at ha
    · obtain ⟨n, hn, -⟩ := quorum_exists_honest honest_set_quorum
      exact absurd (h n ((honest_set_correct n).1 hn).1) (by simp [Node.init])
    · obtain ⟨n, hn, -⟩ := quorum_exists_honest h.1
      rcases h.2.2 n hn with h0 | h0 <;> simp [Node.init, Fast.LocalWitness] at h0
    · obtain ⟨n, hn, -⟩ := quorum_exists_honest honest_set_quorum
      exact absurd (h n ((honest_set_correct n).1 hn).1) (by simp [Node.init])
    · obtain ⟨n, hn, -⟩ := quorum_exists_honest h
      obtain ⟨-, o, ho, -⟩ := Lock.mem_marks.1 hn
      simp [Node.init] at ho
  value_inv v := by simp [MvaState.init]
  «return» nid := by
    change Node.init.returned = true ↔ nid ∈ MvaState.init.returns
    simp [Node.init, MvaState.init]

end Relation

section Helpers

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [AsksConfig] [TroConfig] [ConsensusAssump]
  {f : ℕ} [StandardConfig f]

/-- Port of `das_rbc1_input_inv_0` (`refine/Das.v`). -/
theorem das_rbc1_input_inv_0 {st : (Das.impl f).State}
    (hval : (Das.impl f).sem.ValidState st) (nid : ℕ) (v : ConsensusVal)
    (hh : nodeAssump nid = .honest)
    (h : rbcValue st.1.2 (rbc1Id nid 0) = some v) :
    ((Das.impl f).node st nid).proposal = some v := by
  induction hval with
  | init =>
      simp [rbcValue, RbcState.valueOf, MvaImplWithRbcTro.sem, MvaImplWithRbcTro.init,
        MvaImplWithRBC.init, RbcState.init] at h
  | @step st st' hval hstep ih =>
      rcases step_rbc1_new hstep hh h with h0 | ⟨hin, hn⟩
      · rw [← das_propose_mono (.single hstep) nid (by simp [ih h0])]
        exact ih h0
      · rw [hn nid]
        exact hin

/-- Port of `das_tro_output_proposed` (`refine/Das.v`). -/
theorem das_tro_output_proposed {st : (Das.impl f).State}
    (hval : (Das.impl f).sem.ValidState st) (r nid : ℕ) (out : TroOutput)
    (e : ℕ × (ConsensusVal × ℕ)) (hout : (st.2.inst r).outputs.lookup nid = some out)
    (he : e ∈ out) : (e.1, e.2.1) ∈ (st.2.inst r).proposals := by
  have htval := tro_state_valid_inst ((Das.impl f).tro_valid_of_valid hval) r
  obtain ⟨cover, hcover⟩ := Option.ne_none_iff_exists'.1
    (tro_output_has_core_cover htval nid (by simp [hout])).2
  exact tro_proposal_incl_cover htval cover hcover
    (tro_cover_incl_output htval cover nid out hcover hout (List.mem_map_of_mem he))

/-- Port of `das_val_proposed` (`refine/Das.v`). A byzantine participant may propose any value at any
time, so its existence is enough. In the standard configuration there is one if `1 ≤ f`. -/
def das_val_proposed (f : ℕ) [StandardConfig f] (st : (Das.impl f).State)
    (v : ConsensusVal) : Prop :=
  (∃ nid, nodeAssump nid = .honest ∧ ((Das.impl f).node st nid).proposal = some v) ∨
  (∃ r nid, nodeAssump nid = .byzantine ∧ (nid, v) ∈ (st.2.inst r).proposals) ∨
  (∃ nid ∈ participants, nodeIsByz nid = true) ∨ 1 ≤ f

omit [ConsensusAssump] in
theorem das_fast_proposed {st : (Das.impl f).State} {v : ConsensusVal} (h : FastProposed f st v) :
    das_val_proposed f st v := by
  rcases h with ⟨j, hj, hp⟩ | hb
  · exact .inl ⟨j, (node_is_byz_false j).1 hj, hp⟩
  · exact .inr (.inr hb)

/-- The values of TRO outputs have been proposed, if the honest RBC1 values have. -/
theorem das_output_proposed {st : (Das.impl f).State}
    (hval : (Das.impl f).sem.ValidState st) (r : ℕ)
    (ih : ∀ nid v, nodeAssump nid = .honest →
      rbcValue st.1.2 (rbc1Id nid r) = some v → das_val_proposed f st v)
    (nid : ℕ) (v : ConsensusVal)
    (h : ∃ out, ((Das.impl f).node st nid).troOutputs.lookup r = some out ∧
      ∃ e ∈ out, e.2.1 = v ∧ ∀ e' ∈ out, e'.2.2 ≤ e.2.2) : das_val_proposed f st v := by
  obtain ⟨out, hout, e, he, hev, -⟩ := h
  have hout' : (st.2.inst r).outputs.lookup nid = some out := by
    rw [← das_node_tro_outputs_correct hval r nid]
    exact hout
  have hp := das_tro_output_proposed hval r nid out e hout' he
  rcases e with ⟨proposer, value, rank⟩
  simp only at hev hp
  subst value
  cases hpa : nodeAssump proposer with
  | honest =>
      exact ih proposer v hpa (das_tro_propose_inv hval r proposer v hpa hp)
  | byzantine =>
      exact .inr (.inl ⟨r, proposer, hpa, hp⟩)

/-- Port of `das_rbc2_input_proposed` (`refine/Das.v`). -/
theorem das_rbc2_input_proposed {st : (Das.impl f).State}
    (hval : (Das.impl f).sem.ValidState st) (r : ℕ)
    (ih : ∀ nid v, nodeAssump nid = .honest →
      rbcValue st.1.2 (rbc1Id nid r) = some v → das_val_proposed f st v)
    (nid : ℕ) (v : ConsensusVal) (hh : nodeAssump nid = .honest)
    (h : rbcValue st.1.2 (rbc2Id nid r) = some v) :
    das_val_proposed f st v := by
  obtain ⟨k, -, -, ho | ⟨-, -, hp⟩⟩ := das_rbc2_origin hval r nid v hh h
  · exact das_output_proposed hval r ih k v ho
  · exact das_fast_proposed hp

/-- Port of `das_rbc1_input_proposed` (`refine/Das.v`). -/
theorem das_rbc1_input_proposed {st : (Das.impl f).State}
    (hval : (Das.impl f).sem.ValidState st) (r nid : ℕ) (v : ConsensusVal)
    (hh : nodeAssump nid = .honest)
    (h : rbcValue st.1.2 (rbc1Id nid r) = some v) :
    das_val_proposed f st v := by
  induction r generalizing nid v with
  | zero =>
      exact .inl ⟨nid, hh, das_rbc1_input_inv_0 hval nid v hh h⟩
  | succ r ih =>
      rcases das_rbc1_input_inv hval r nid v hh h with hp | ⟨nid', hh', hrbc⟩
      · exact .inl ⟨nid, hh, hp⟩
      · exact das_rbc2_input_proposed hval r
          (fun n w hn hw => ih n w hn hw) nid' v hh' hrbc

/-- Port of `das_committed_proposed` (`refine/Das.v`). -/
theorem das_committed_proposed {st : (Das.impl f).State}
    (hval : (Das.impl f).sem.ValidState st) (r nid : ℕ) (v : ConsensusVal)
    (h : ((Das.impl f).node st nid).decision r = .committed v) :
    das_val_proposed f st v := by
  have hq := das_committed_prop hval r nid v h
  rw [Node.commitPre_iff] at hq
  obtain ⟨n, hn, hh⟩ := quorum_exists_honest hq
  simp only [List.mem_filter, decide_eq_true_eq] at hn
  exact das_rbc2_input_proposed hval r
    (fun n' w hn' hw => das_rbc1_input_proposed hval r n' w hn' hw)
    n v hh (das_node_rbc2_outputs_correct hval r nid n v hn.2)

omit [ConsensusAssump] in
/-- The rounds a node acts on only grow. -/
theorem step_actRound_mono {st st' : (Das.impl f).State} (hstep : (Das.impl f).sem.step st st')
    (n : ℕ) : ((Das.impl f).node st n).actRound ≤ ((Das.impl f).node st' n).actRound := by
  cases step_cases hstep with
  | stutter hn | rbcActivate _ _ hn | rbcBroadcast _ _ hn | rbcByz _ _ _ hn
  | troActivate _ _ hn | troVote _ _ hn | troPropose _ _ hn | troAdversary _ hn =>
    rw [hn]
  | @act m _ _ _ _ _ hle hn hn' _ _ =>
    by_cases e : n = m
    · subst e
      rw [hn]
      exact hle
    · rw [hn' _ e]
  | @addValidVote m _ _ _ hn hn' _ _ | @propose m _ _ _ hn hn' _ _ | @decide m _ _ hn hn' _ _
  | @«return» m _ _ _ _ hn hn' _ _ | @rbcDeliver m _ _ _ _ _ _ hn hn' _ _
  | @troDeliver m _ _ _ _ _ _ _ _ _ hn hn' _ _ =>
    by_cases e : n = m
    · subst e
      rw [hn]
      first
      | rfl
      | (rw [Node.propose_ite])
      | simp
      | (unfold Node.recvRbcOutput; split <;> (try split_ifs) <;> exact le_rfl)
    · rw [hn' _ e]

omit [TroConfig] [ConsensusAssump] in
/-- The RBC instances activated by a node are in the rounds `r ≤ actRound`. -/
theorem mem_rbcActivate_round {nid : ℕ} {s : Node} {i : RbcId} {b : UInt8} {r : ℕ}
    (h : i ∈ ((Das.impl f).rbcActivate nid s).2) (hi : decodeTag i.2 = some (b, r)) :
    r ≤ s.actRound := by
  simp only [Das.impl, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false] at h
  obtain ⟨r', hr', s', -, rfl | rfl⟩ := h
  all_goals
    have hrange : r' < s.actRound + 1 := by
      unfold Node.rounds at hr'
      split at hr'
      · exact List.mem_range.1 hr'
      · simp at hr'
  · rw [decodeTag_rbc1Id] at hi
    cases hi
    omega
  · rw [decodeTag_rbc2Id] at hi
    cases hi
    omega

/-- Honest nodes only activate the RBC instances of the rounds `r ≤ actRound`. -/
theorem das_rbc_activation_round {st : (Das.impl f).State}
    (hval : (Das.impl f).sem.ValidState st) (n : ℕ) (i : RbcId) (b : UInt8) (r : ℕ)
    (h : (n, i) ∈ st.1.2.activations) (hi : decodeTag i.2 = some (b, r)) :
    r ≤ ((Das.impl f).node st n).actRound := by
  induction hval with
  | init => simp [MvaImplWithRbcTro.sem, MvaImplWithRbcTro.init, MvaImplWithRBC.init,
      RbcState.init] at h
  | @step st st2 hval hstep ih =>
    refine le_trans ?_ (step_actRound_mono hstep n)
    cases step_cases hstep with
    | rbcActivate _ _ hn hr _ =>
      rw [hr, RbcState.mem_activateAll] at h
      rcases h with ⟨rfl, h⟩ | h
      · exact mem_rbcActivate_round h hi
      · exact ih h
    | rbcBroadcast _ _ _ hr _ =>
      rw [hr, (RbcState.activations_delivs_broadcastAll _ _ _).1] at h
      exact ih h
    | stutter _ hr _ | rbcByz _ _ _ _ hr _ | troActivate _ _ _ hr _ | troVote _ _ _ hr _
    | troPropose _ _ _ hr _ | troAdversary _ _ hr _ | addValidVote _ _ _ _ _ hr _
    | propose _ _ _ _ _ hr _ | «return» _ _ _ _ _ hr _ | decide _ _ _ _ hr _
    | rbcDeliver _ _ _ _ _ _ hr _ | troDeliver _ _ _ _ _ _ _ hr _ | act _ _ _ _ _ _ _ _ hr _ =>
      rw [hr] at h
      exact ih h

/-- Port of `das_rbc2_output_max_round` (`refine/Das.v`): a node only has RBC2 outputs of the rounds
`r ≤ actRound`. -/
theorem das_rbc2_output_max_round {st : (Das.impl f).State}
    (hval : (Das.impl f).sem.ValidState st) (r nid nid2 : ℕ)
    (h : ((Das.impl f).node st nid).rbc2Outputs.lookup (r, nid2) ≠ none) :
    r ≤ ((Das.impl f).node st nid).actRound := by
  induction hval with
  | init =>
      rw [node_init] at h
      simp [Node.init] at h
  | @step st st2 hval hstep ih =>
      refine le_trans ?_ (step_actRound_mono hstep nid)
      cases step_cases hstep with
      | stutter hn | rbcActivate _ _ hn | rbcBroadcast _ _ hn | rbcByz _ _ _ hn
      | troActivate _ _ hn | troVote _ _ hn | troPropose _ _ hn | troAdversary _ hn =>
          rw [hn] at h
          exact ih h
      | @act n _ _ _ _ _ _ hn hnOther =>
          by_cases e : nid = n
          · subst e
            rw [hn] at h
            exact ih h
          · rw [hnOther _ e] at h
            exact ih h
      | @addValidVote n val _ _ hn hnOther =>
          by_cases e : nid = n
          · subst e
            rw [hn] at h
            exact ih (by simpa [Node.addValidVote] using h)
          · rw [hnOther _ e] at h
            exact ih h
      | @propose n val _ _ hn hnOther =>
          by_cases e : nid = n
          · subst e
            rw [hn] at h
            exact ih (by simpa [Node.propose_ite] using h)
          · rw [hnOther _ e] at h
            exact ih h
      | @decide n _ _ hn hnOther =>
          by_cases e : nid = n
          · subst e
            rw [hn, (Node.decideAll_fields _).2.2.2.2.1] at h
            exact ih h
          · rw [hnOther _ e] at h
            exact ih h
      | @«return» n _ _ _ _ hn hnOther _ _ =>
          by_cases e : nid = n
          · subst e
            rw [hn] at h
            exact ih (by simpa [Node.setReturned] using h)
          · rw [hnOther _ e] at h
            exact ih h
      | @troDeliver n round _ _ out _ _ _ _ _ hn hnOther =>
          by_cases e : nid = n
          · subst e
            rw [hn] at h
            exact ih (by simpa [Node.recvTroOutput] using h)
          · rw [hnOther _ e] at h
            exact ih h
      | @rbcDeliver n i p _ _ hact _ hn hnOther =>
          by_cases e : nid = n
          · subst e
            rw [hn] at h
            have hi := das_rbc_activation_das_id hval nid i hact
            rw [Node.recvRbcOutput_rbc2Outputs _ hi p r nid2] at h
            by_cases heq : i = rbc2Id nid2 r
            · subst i
              exact das_rbc_activation_round hval nid _ 2 r hact (decodeTag_rbc2Id _ _)
            · rw [ite_eq_right heq] at h
              exact ih h
          · rw [hnOther _ e] at h
            exact ih h

/-- Port of `das_committed_max_round` (`refine/Das.v`). -/
theorem das_committed_max_round {st : (Das.impl f).State}
    (hval : (Das.impl f).sem.ValidState st) (r nid : ℕ) (v : ConsensusVal)
    (h : ((Das.impl f).node st nid).decision r = .committed v) :
    r ≤ ((Das.impl f).node st nid).actRound := by
  have hq := das_committed_prop hval r nid v h
  rw [Node.commitPre_iff] at hq
  obtain ⟨n, hn, -⟩ := quorum_exists_honest hq
  simp only [List.mem_filter, decide_eq_true_eq] at hn
  exact das_rbc2_output_max_round hval r nid n (by simp [hn.2])

/-- Port of `das_find_committed_sound` (`refine/Das.v`). -/
theorem das_find_committed_sound {decisions : Finmap fun _ : ℕ => Decision} {n : ℕ}
    {v : ConsensusVal} (h : findCommitted decisions n = some v) :
    ∃ r, (decisions.lookup r).getD .undecided = .committed v := by
  induction n with
  | zero => simp [findCommitted] at h
  | succ n ih =>
      simp only [findCommitted] at h
      split at h
      next x hx =>
        cases h
        exact ih hx
      next hx =>
        split at h <;> try contradiction
        next x he =>
          cases h
          exact ⟨n, he⟩

/-- Port of `das_find_committed_complete` (`refine/Das.v`). -/
theorem das_find_committed_complete {decisions : Finmap fun _ : ℕ => Decision}
    {n r : ℕ} {v : ConsensusVal} (hr : r < n)
    (h : (decisions.lookup r).getD .undecided = .committed v) :
    findCommitted decisions n ≠ none := by
  induction n generalizing r with
  | zero => omega
  | succ n ih =>
      simp only [findCommitted]
      split
      · simp
      next hx =>
        by_cases e : r = n
        · subst e
          rw [h]
          simp
        · exact (ih (by omega) h hx).elim

/-- A reachable honest commit with an own valid vote satisfies the guarded return interface. -/
theorem das_tryReturn_of_committed_valid_vote {st : (Das.impl f).State}
    (hval : (Das.impl f).sem.ValidState st) (nid r : ℕ) (v : ConsensusVal)
    (hh : nodeAssump nid = .honest)
    (hc : ((Das.impl f).node st nid).decision r = .committed v)
    (hv : v ∈ ((Das.impl f).node st nid).validVotes) :
    (Das.impl f).tryReturn nid ((Das.impl f).node st nid) = some v := by
  have hne : Das.findCommitted ((Das.impl f).node st nid).decisions
      (((Das.impl f).node st nid).actRound + 1) ≠ none :=
    das_find_committed_complete (Nat.lt_succ_of_le (das_committed_max_round hval r nid v hc)) hc
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 hne
  obtain ⟨r', hc'⟩ := das_find_committed_sound hw
  have hwv : w = v := das_safety hval hh hh hc' hc
  apply (Das.tryReturn_eq_some_iff (f := f)).2
  constructor
  · left
    change Das.findCommitted ((Das.impl f).node st nid).decisions
      (((Das.impl f).node st nid).actRound + 1) = some v
    rw [← hwv]
    exact hw
  · exact hv

/-! ### Final values -/

/-- Final values are unique. -/
theorem das_final_uniq {st : (Das.impl f).State} (hval : (Das.impl f).sem.ValidState st)
    {r nid r' nid' : ℕ} {v v' : ConsensusVal} (hh : nodeAssump nid = .honest)
    (hh' : nodeAssump nid' = .honest) (h : ((Das.impl f).node st nid).Final r v)
    (h' : ((Das.impl f).node st nid').Final r' v') : v = v' := by
  rcases h with h | h <;> rcases h' with h' | h'
  · exact das_safety hval hh hh' h h'
  · have := das_sure_decision hval h' r nid
    rw [h] at this
    rcases this with h | h | h <;> cases h
    rfl
  · have := das_sure_decision hval h r' nid'
    rw [h'] at this
    rcases this with h | h | h <;> cases h
    rfl
  · exact das_sure_uniq hval h h'

omit [ConsensusAssump] in
/-- The designated receiver remains eligible across sends and recalls
the offer from 5 even after the ordinary acknowledgment arrives. -/
private theorem step_offer_flags {st st' : (impl f).State} (hv : (impl f).sem.ValidState st)
    (hs : (impl f).sem.step st st') {n : ℕ}
    (h4 : ((impl f).node st n).fast.endorsements.fourth = true)
    (ho : ((impl f).node st n).fast.endorsements.offerSeen = true) :
    ((impl f).node st' n).fast.endorsements.fourth = true ∧
    ((impl f).node st' n).fast.endorsements.offerSeen = true := by
  rcases step_fast hs n with he | ⟨_, he | ⟨msg, _, he⟩⟩
  · rw [he]
    exact ⟨h4, ho⟩
  · rw [he, Node.fastSend_fourth, Node.fastSend_offerSeen]
    exact ⟨decide_eq_true (das_fourth hv h4).1, ho⟩
  · rw [he, Node.handleMsg_fourth, Node.handleMsg_offerSeen, ho]
    exact ⟨h4, rfl⟩

omit [ConsensusAssump] in
/-- The local commitment was frozen at the identified receiver. Every
vote, row and labeled acknowledgment used by that test is retained. -/
private theorem step_localWitness {st st' : (impl f).State}
    (hv : (impl f).sem.ValidState st) (hs : (impl f).sem.step st st')
    {n j : ℕ} {x : ConsensusVal}
    (h : ((impl f).node st n).fast.LocalWitness j x) :
    ((impl f).node st' n).fast.LocalWitness j x := by
  obtain ⟨h7, recorded, frozen, self, advertised, zero, three, five, six, anchors⟩ := h
  have eq := das_identity hv n recorded
  subst j
  have ident : ((impl f).node st' n).fast.endorsements.identity = some n := by
    rcases step_fast_source hs n with he | ⟨_, _, he | ⟨msg, _, he⟩⟩
    · rw [he]
      exact recorded
    · rw [he]
      rfl
    · rw [he]
      exact recorded
  have M := step_grp_mono hs n fun b hb => by
    rw [((das_groupInv hv).row n b hb).1]
    simp
  have labels : ((impl f).node st n).fast.receivedLabels ⊆
      ((impl f).node st' n).fast.receivedLabels := by
    intro e he
    obtain ⟨a, ha, he⟩ := List.mem_map.mp he
    exact List.mem_map.mpr ⟨a, M.2.2.1 ha, he⟩
  have votes := step_voteMsgs_mono hs n
  have acks := M.2.2.2.2.2.1
  refine ⟨h7, ident, M.2.1 _ frozen, votes self, signal_inMsgs_mono hs n advertised,
    votes zero, votes three, labels five, labels six, ?_⟩
  rcases anchors with ⟨hn, four, a⟩ | ⟨hn, a, b⟩
  · exact .inl ⟨hn, acks four, acks a⟩
  · exact .inr ⟨hn, acks a, b.imp (fun e => acks e) (fun e => acks e)⟩

omit [ConsensusAssump] in
theorem das_sure_mono {st st' : (Das.impl f).State} (hval : (Das.impl f).sem.ValidState st) (hreach : (Das.impl f).sem.Reachable st st')
    {nid : ℕ} {v : ConsensusVal} (h : ((Das.impl f).node st nid).Sure v) :
    ((Das.impl f).node st' nid).Sure v := by
  induction hreach with
  | refl => exact h
  | tail hr hs ih =>
    have M := step_grp_mono hs nid fun b hb => by
      rw [((das_groupInv (valid_reach_valid hval hr)).row nid b hb).1]
      simp
    rcases ih with hoff | ih
    · obtain ⟨h7, h4, ho, hst, hv, h5, ha⟩ := hoff
      obtain ⟨h4', ho'⟩ := step_offer_flags (valid_reach_valid hval hr) hs h4 ho
      exact .inl ⟨h7, h4', ho', M.2.1 _ hst, step_vote_mono hs hv,
        step_voteMsgs_mono hs nid h5, fun i hi => M.2.2.2.2.2.2.2.1 (ha i hi)⟩
    right
    rcases ih with hrel | ih
    · obtain ⟨h7, ⟨y, hy, hne⟩, ⟨S, hst, hs0, hs1⟩, k, hk, hk0, hk1, he,
        C, hw, hq0, hq1, ha⟩ := hrel
      refine .inl ⟨h7, ⟨y, step_vote_mono hs hy, hne⟩, ⟨S, M.2.1 _ hst, hs0, hs1⟩,
        k, hk, hk0, hk1, ?_, C, hw, hq0, hq1, ?_⟩
      · intro i hi hi0 hi1 hik
        obtain ⟨hm, hv⟩ := he i hi hi0 hi1 hik
        exact ⟨signal_marked_mono hs nid hm, step_voteMsgs_mono hs nid hv⟩
      · intro i hi
        obtain ⟨hp, hi0, hi1, hik, hack⟩ := ha i hi
        exact ⟨hp, hi0, hi1, hik, M.2.2.2.2.2.2.2.1 hack⟩
    right
    rcases ih with ht | ih
    · obtain ⟨hp, ha, hv, hc, he⟩ := ht
      refine .inl ⟨hp, signal_inMsgs_mono hs nid ha, step_voteMsgs_mono hs nid hv,
        signal_claim_mono hs nid hc, ?_⟩
      intro i hi hi0 hi1
      obtain ⟨hm, hw⟩ := he i hi hi0 hi1
      exact ⟨signal_marked_mono hs nid hm, step_voteMsgs_mono hs nid hw⟩
    right
    have ME : ∀ {G G' : Group} (S : List ℕ), G.rowMsgs ⊆ G'.rowMsgs →
        G.supportingStubs S ⊆ G'.supportingStubs S := by
      intro G G' S hsub
      unfold Group.supportingStubs
      intro j hj
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hj
      obtain ⟨hr, ht⟩ := List.mem_filter.1 he
      exact List.mem_map.2 ⟨e, List.mem_filter.2 ⟨hsub hr, ht⟩, rfl⟩
    exact ih.imp (fun h n hn => step_voteMsgs_mono hs nid (h n hn))
      (Or.imp (fun ⟨b, h1, h2⟩ => ⟨b, h1, h2.1,
        h2.2.1.imp (fun ⟨hn7, S, hSq, R, hR, E, hE, ⟨Q, hQ, hRK, h5⟩, h6⟩ =>
          ⟨hn7, S, hSq, R, List.Subset.trans hR M.2.2.1, E, List.Subset.trans hE (ME S M.2.2.1),
          ⟨Q, hQ, hRK, fun j hj => (h5 j hj).imp (fun hv => step_voteMsgs_mono hs nid hv) id⟩, h6⟩)
          (Or.imp
            (fun hsf j hj => (hsf j hj).imp
              (fun ⟨c, h0, hcq, hc2⟩ => ⟨c, M.2.2.2.1 h0, hcq, hc2⟩)
              (fun ⟨hv, ha⟩ => ⟨step_voteMsgs_mono hs nid hv,
                ha.imp (fun h0 => M.2.2.2.2.2.2.2.1 h0)
                  (fun ⟨hn7, S, h0⟩ => ⟨hn7, S, M.2.2.2.2.2.1 h0⟩)⟩))
            (Or.imp
              (fun ⟨W, hwq, hW⟩ => ⟨W, hwq, fun j hj => (hW j hj).imp
                (fun ⟨c, h0, hcq, hc2⟩ => ⟨c, M.2.2.2.1 h0, hcq, hc2⟩)
                (fun ⟨hv, ha⟩ => ⟨step_voteMsgs_mono hs nid hv,
                  ha.imp (fun h0 => M.2.2.2.2.2.2.2.1 h0)
                    (fun ⟨hn7, S, h0⟩ => ⟨hn7, S, M.2.2.2.2.2.1 h0⟩)⟩)⟩)
              (fun ⟨h7, S, hst⟩ => ⟨h7, S, M.2.1 _ hst⟩))),
        fun j hj => (h2.2.2 j hj).imp
          (fun ⟨c, h0, hcq, hc2⟩ => ⟨c, M.2.2.2.1 h0, hcq, hc2⟩)
          (Or.imp (fun ⟨S, h0⟩ => ⟨S, M.2.2.2.2.2.1 h0⟩)
            (Or.imp (fun hra => M.2.2.2.2.2.2.2.1 hra)
              (fun hw => step_localWitness (valid_reach_valid hval hr) hs hw)))⟩)
      (Or.imp (fun h n hn => (step_lock_mono hs nid).2.2.2.1 (h n hn)) fun h =>
        is_quorum_superset h (Lock.marks_mono (step_lock_mono hs nid).2.2.2.2 _)))

/-- A value known to be final stays so. -/
theorem das_final_mono {st st' : (Das.impl f).State} (hval : (Das.impl f).sem.ValidState st)
    (hreach : (Das.impl f).sem.Reachable st st') {r nid : ℕ} {v : ConsensusVal}
    (h : ((Das.impl f).node st nid).Final r v) : ((Das.impl f).node st' nid).Final r v :=
  h.imp (das_committed_mono hval hreach r nid v) (das_sure_mono hval hreach)

/-- A final value has been proposed. -/
theorem das_final_proposed {st : (Das.impl f).State} (hval : (Das.impl f).sem.ValidState st)
    (r nid : ℕ) (v : ConsensusVal) (h : ((Das.impl f).node st nid).Final r v) :
    das_val_proposed f st v := by
  rcases h with h | hoff | hrel | ht | h | ⟨b, rfl, h⟩ | h
  · exact das_committed_proposed hval r nid v h
  · exact das_fast_proposed ((das_fastInv hval).vote nid v hoff.2.2.2.2.1).2.2
  · obtain ⟨S, hst, -, -⟩ := hrel.2.2.1
    obtain ⟨j, -, -, hj⟩ := das_commit_report hval hst
    exact das_fast_proposed (das_report_origin hval hj).2.2
  · haveI : StandardConfig 2 :=
      (f_eq_two_of_len7 f ht.1) ▸ (inferInstance : StandardConfig f)
    obtain ⟨j, _, _, hv⟩ := (das_symShortcut hval ht).origin
    exact das_fast_proposed ((das_fastInv hval).vote j v hv).2.2
  · obtain ⟨n, hn, hh⟩ := quorum_exists_honest honest_set_quorum
    rw [honest_set_correct] at hn
    have h1 := (das_fastInv hval).voteRecv nid _ (h n hn.1) ((node_is_byz_false n).2 hh)
    exact das_fast_proposed ((das_fastInv hval).vote n v h1).2.2
  · obtain ⟨j, hj, hjh⟩ := quorum_exists_honest h.1
    obtain ⟨c, hjs, hc2⟩ := das_decided_commit hval h hj hjh
    obtain ⟨k, -, -, h1⟩ := das_commit_report hval hjs
    rw [← hc2]
    exact das_fast_proposed (das_report_origin hval h1).2.2
  · obtain ⟨k', hk', hc⟩ := das_sure_cand hval h
    obtain ⟨k, -, ho | ⟨-, -, hp⟩⟩ := das_cand_origin hval hk' hc
    · exact das_output_proposed hval 0
        (fun nid v hh h => das_rbc1_input_proposed hval 0 nid v hh h) k v ho
    · exact das_fast_proposed hp

/-! ### Refinement helpers -/

/-- Port of `das_val_proposed_refine` (`refine/Das.v`): the value is proposed in MVA, or a byzantine
participant can propose it. -/
theorem das_val_proposed_refine {st : (Das.impl f).State} {st_mva : MvaState}
    (hf : 1 ≤ f → ∃ nid ∈ participants, nodeIsByz nid = true)
    (hr : DasRefineMva f st st_mva) {v : ConsensusVal} :
    das_val_proposed f st v → v ∈ st_mva.proposals.map Prod.snd ∨
      ∃ nid ∈ participants, nodeIsByz nid = true := by
  rintro (⟨nid, hh, hp⟩ | ⟨r, nid, hb, hp⟩ | hb | hb)
  · exact .inl (List.mem_map.2 ⟨(nid, v), (hr.proposal_honest nid v hh).1 hp, rfl⟩)
  · exact .inl (List.mem_map.2 ⟨(nid, v), hr.proposal_byz r nid v hb hp, rfl⟩)
  · exact .inr hb
  · exact .inr (hf hb)

/-- Port of `das_refine_mva_frame` (`refine/Das.v`). -/
theorem das_refine_mva_frame {st st' : (Das.impl f).State} {st_mva st_mva' : MvaState}
    (hr : DasRefineMva f st st_mva)
    (hvote : ∀ nid, ((Das.impl f).node st' nid).validVotes =
      ((Das.impl f).node st nid).validVotes)
    (hprop : ∀ nid, ((Das.impl f).node st' nid).proposal =
      ((Das.impl f).node st nid).proposal)
    (hret : ∀ nid, ((Das.impl f).node st' nid).returned =
      ((Das.impl f).node st nid).returned)
    (hvote' : st_mva'.validVotes = st_mva.validVotes)
    (hret' : st_mva'.returns = st_mva.returns)
    (hprop' : ∀ nid v, nodeAssump nid = .honest →
      ((nid, v) ∈ st_mva'.proposals ↔ (nid, v) ∈ st_mva.proposals))
    (hbyz : ∀ r nid v, nodeAssump nid = .byzantine →
      (nid, v) ∈ (st'.2.inst r).proposals → (nid, v) ∈ st_mva'.proposals)
    (hvalue : ∀ r nid v, nodeAssump nid = .honest →
      ((Das.impl f).node st' nid).Final r v → st_mva'.value = some v)
    (hvalue_inv : ∀ v, st_mva'.value = some v →
      ∃ r nid, nodeAssump nid = .honest ∧ ((Das.impl f).node st' nid).Final r v) :
    DasRefineMva f st' st_mva' where
  valid_vote nid v := by rw [hvote, hvote']; exact hr.valid_vote nid v
  proposal_honest nid v hh := by
    rw [hprop]
    exact (hr.proposal_honest nid v hh).trans (hprop' nid v hh).symm
  proposal_byz := hbyz
  value := hvalue
  value_inv := hvalue_inv
  «return» nid := by rw [hret, hret']; exact hr.return nid

/-- Port of `das_refine_mva_stutter` (`refine/Das.v`). -/
theorem das_refine_mva_stutter {st st' : (Das.impl f).State} {st_mva : MvaState}
    (hval : (Das.impl f).sem.ValidState st)
    (hreach : (Das.impl f).sem.Reachable st st')
    (hr : DasRefineMva f st st_mva)
    (hvote : ∀ nid, ((Das.impl f).node st' nid).validVotes =
      ((Das.impl f).node st nid).validVotes)
    (hprop : ∀ nid, ((Das.impl f).node st' nid).proposal =
      ((Das.impl f).node st nid).proposal)
    (hret : ∀ nid, ((Das.impl f).node st' nid).returned =
      ((Das.impl f).node st nid).returned)
    (hbyz : ∀ r nid v, nodeAssump nid = .byzantine →
      (nid, v) ∈ (st'.2.inst r).proposals → (nid, v) ∈ (st.2.inst r).proposals)
    (hdec : ∀ r nid v, nodeAssump nid = .honest →
      ((Das.impl f).node st' nid).Final r v → ((Das.impl f).node st nid).Final r v) :
    DasRefineMva f st' st_mva := by
  refine das_refine_mva_frame hr hvote hprop hret rfl rfl
    (fun _ _ _ => Iff.rfl) ?_ ?_ ?_
  · exact fun r nid v hb hp => hr.proposal_byz r nid v hb (hbyz r nid v hb hp)
  · exact fun r nid v hh hc => hr.value r nid v hh (hdec r nid v hh hc)
  · intro v hv
    obtain ⟨r, nid, hh, hc⟩ := hr.value_inv v hv
    exact ⟨r, nid, hh, das_final_mono hval hreach hc⟩

/-- Port of `das_refine_l_step_stutter` (`refine/Das.v`). -/
theorem das_refine_l_step_stutter {D : Dist (Das.impl f).State} {st_mva : MvaState}
    (hD : DistProbValid D) (hr : ∀ e ∈ D, DasRefineMva f e.1 st_mva) :
    RefinesLocalSteps (DasRefineMva f) st_mva D := by
  refine ⟨D.map fun e => (st_mva, e.2), ?_, ?_⟩
  · have hs := ProbSemantics.Step.split (P := mvaProbLSem)
      (d := [(st_mva, 1)]) (d1 := []) (d2 := []) (s := (st_mva, 1))
      (l := D.map Prod.snd) rfl
      (fun x hx => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
        exact hD.1 e he)
      hD.2
    simpa [Function.comp_def] using Relation.ReflTransGen.single hs
  · exact List.forall₂_map_right_iff.2
      (List.forall₂_same.2 fun e he => ⟨hr e he, rfl⟩)


private theorem node_doAddValidVote (st : (Das.impl f).State) (nid n : ℕ)
    (v : ConsensusVal) :
    (Das.impl f).node ((Das.impl f).doAddValidVote nid v st) n =
      if n = nid then ((Das.impl f).node st nid).addValidVote v
      else (Das.impl f).node st n := by
  change (Das.impl f).base.node
    ((Das.impl f).base.updateNode st.1.1 nid ((Das.impl f).base.addValidVote nid v)) n = _
  simp [MvaImpl.updateNode, MvaImpl.node_setNode]
  split <;> rfl

/-- Port of `das_refine_add_valid_vote` (`refine/Das.v`). -/
theorem das_refine_add_valid_vote {st : (Das.impl f).State} {st_mva : MvaState}
    (hr : DasRefineMva f st st_mva) (nid : ℕ) (v : ConsensusVal) :
    DasRefineMva f ((Das.impl f).doAddValidVote nid v st) (st_mva.addValidVote nid v) where
  valid_vote n w := by
    rw [node_doAddValidVote]
    by_cases h : n = nid
    · subst n
      simp [Node.addValidVote, MvaState.addValidVote, hr.valid_vote]
    · simp [h, MvaState.addValidVote, hr.valid_vote]
  proposal_honest n w hh := by
    rw [node_doAddValidVote]
    by_cases h : n = nid
    · subst n
      simpa [Node.addValidVote, MvaState.addValidVote] using hr.proposal_honest nid w hh
    · simpa [h, MvaState.addValidVote] using hr.proposal_honest n w hh
  proposal_byz r n w hb hp := hr.proposal_byz r n w hb hp
  value r n w hh hc := by
    apply hr.value r n w hh
    rw [node_doAddValidVote] at hc
    by_cases h : n = nid
    · subst n
      simpa [Node.addValidVote, Node.Final, Node.Sure, Node.decision] using hc
    · simpa [h] using hc
  value_inv w hw := by
    obtain ⟨r, n, hh, hc⟩ := hr.value_inv w hw
    refine ⟨r, n, hh, ?_⟩
    rw [node_doAddValidVote]
    by_cases h : n = nid
    · subst n
      simpa [Node.addValidVote, Node.Final, Node.Sure, Node.decision] using hc
    · simpa [h] using hc
  «return» n := by
    rw [node_doAddValidVote]
    by_cases h : n = nid
    · subst n
      simpa [Node.addValidVote, MvaState.addValidVote] using hr.return nid
    · simpa [h, MvaState.addValidVote] using hr.return n
/-- Port of `das_propose_pre_iff` (`refine/Das.v`). -/
theorem das_propose_pre_iff {st : (Das.impl f).State} {st_mva : MvaState}
    (hr : DasRefineMva f st st_mva) (nid : ℕ) (hh : nodeAssump nid = .honest) :
    ((Das.impl f).node st nid).proposal = none ↔
      nid ∉ st_mva.proposals.map Prod.fst := by
  rw [← not_iff_not]
  simp only [not_not, Option.ne_none_iff_exists', List.mem_map]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨(nid, v), (hr.proposal_honest nid v hh).1 hv, rfl⟩
  · rintro ⟨⟨n, v⟩, hp, hn⟩
    simp only at hn
    subst n
    exact ⟨v, (hr.proposal_honest nid v hh).2 hp⟩

/-- Port of `das_return_allowed` (`refine/Das.v`). -/
theorem das_return_allowed {st : (Das.impl f).State} {st_mva : MvaState}
    (_hval : (Das.impl f).sem.ValidState st) (_hval_mva : mvaSem.ValidState st_mva)
    (hr : DasRefineMva f st st_mva) (nid : ℕ) (v : ConsensusVal)
    (_hnid : nid ∈ participants) (hbyz : nodeIsByz nid = false)
    (hret : (Das.impl f).tryReturn nid ((Das.impl f).node st nid) = some v) :
    st_mva.value = some v ∧ (nid, v) ∈ st_mva.validVotes := by
  obtain ⟨hc, hvote⟩ := (Das.tryReturn_eq_some_iff (f := f)).1 hret
  refine ⟨?_, (hr.valid_vote nid v).1 hvote⟩
  rcases hc with hc | ⟨-, hc⟩
  · obtain ⟨r, hc'⟩ := das_find_committed_sound hc
    exact hr.value r nid v ((node_is_byz_false nid).1 hbyz) (.inl hc')
  · exact hr.value 0 nid v ((node_is_byz_false nid).1 hbyz) (.inr (Node.sure_of_decided hc))

/-- A successful Das return enables the corresponding MVA return step. -/
theorem das_mva_return_step {st : (Das.impl f).State} {st_mva : MvaState}
    (hval : (Das.impl f).sem.ValidState st) (hval_mva : mvaSem.ValidState st_mva)
    (hr : DasRefineMva f st st_mva) (nid : ℕ) (v : ConsensusVal)
    (hnid : nid ∈ participants) (hbyz : nodeIsByz nid = false)
    (hret : (Das.impl f).tryReturn nid ((Das.impl f).node st nid) = some v) :
    mvaSem.step st_mva (st_mva.addReturn nid) := by
  obtain ⟨hvalue, hvote⟩ :=
    das_return_allowed hval hval_mva hr nid v hnid hbyz hret
  exact MvaStep.addReturn hvalue hvote

/-- Port of `das_refine_return` (`refine/Das.v`). -/
theorem das_refine_return {st : (Das.impl f).State} {st_mva : MvaState}
    (hr : DasRefineMva f st st_mva) (nid : ℕ) :
    DasRefineMva f ((Das.impl f).doReturn nid st) (st_mva.addReturn nid) where
  valid_vote n w := by
    rw [MvaImplWithRbcTro.node_doReturn]
    by_cases h : n = nid
    · subst n
      simpa [Das.impl, Node.setReturned, MvaState.addReturn] using hr.valid_vote nid w
    · simpa [h, MvaState.addReturn] using hr.valid_vote n w
  proposal_honest n w hh := by
    rw [MvaImplWithRbcTro.node_doReturn]
    by_cases h : n = nid
    · subst n
      simpa [Das.impl, Node.setReturned, MvaState.addReturn] using
        hr.proposal_honest nid w hh
    · simpa [h, MvaState.addReturn] using hr.proposal_honest n w hh
  proposal_byz r n w hb hp := hr.proposal_byz r n w hb hp
  value r n w hh hc := by
    apply hr.value r n w hh
    rw [MvaImplWithRbcTro.node_doReturn] at hc
    by_cases h : n = nid
    · subst n
      simpa [Das.impl, Node.setReturned, Node.Final, Node.Sure, Node.decision] using hc
    · simpa [h] using hc
  value_inv w hw := by
    obtain ⟨r, n, hh, hc⟩ := hr.value_inv w hw
    refine ⟨r, n, hh, ?_⟩
    rw [MvaImplWithRbcTro.node_doReturn]
    by_cases h : n = nid
    · subst n
      simpa [Das.impl, Node.setReturned, Node.Final, Node.Sure, Node.decision] using hc
    · simpa [h] using hc
  «return» n := by
    rw [MvaImplWithRbcTro.node_doReturn]
    by_cases h : n = nid
    · subst n
      simp [Das.impl, Node.setReturned, MvaState.addReturn]
    · simpa [h, MvaState.addReturn] using hr.return n

private theorem node_doPropose (st : (Das.impl f).State) (nid n : ℕ)
    (v : ConsensusVal) :
    (Das.impl f).node ((Das.impl f).doPropose nid v st) n =
      if n = nid then
        if ((Das.impl f).node st nid).proposal = none then
          ((Das.impl f).node st nid).propose v else (Das.impl f).node st nid
      else (Das.impl f).node st n := by
  change (Das.impl f).base.node
    ((Das.impl f).base.updateNode st.1.1 nid ((Das.impl f).base.propose nid v)) n = _
  simp [MvaImpl.updateNode, MvaImpl.node_setNode]
  split <;> rfl

private theorem das_refine_propose_new {st : (Das.impl f).State} {st_mva : MvaState}
    (hr : DasRefineMva f st st_mva) (nid : ℕ) (v : ConsensusVal)
    (hpre : ((Das.impl f).node st nid).proposal = none) :
    DasRefineMva f ((Das.impl f).doPropose nid v st) (st_mva.propose nid v) where
  valid_vote n w := by
    rw [node_doPropose]
    by_cases h : n = nid
    · subst n
      simpa [hpre, Node.propose, MvaState.propose] using hr.valid_vote nid w
    · simpa [h, MvaState.propose] using hr.valid_vote n w
  proposal_honest n w hh := by
    rw [node_doPropose]
    by_cases h : n = nid
    · subst n
      rw [ite_eq_left rfl, ite_eq_left hpre]
      simp only [Node.propose, MvaState.propose, List.mem_cons, Prod.mk.injEq,
        true_and]
      constructor
      · intro h; exact .inl (Option.some.inj h).symm
      · rintro (h | hold)
        · cases h; rfl
        · have hp := (hr.proposal_honest nid w hh).2 hold
          rw [hpre] at hp
          cases hp
    · rw [ite_eq_right h]
      simp only [MvaState.propose, List.mem_cons, Prod.mk.injEq]
      constructor
      · intro hp; exact .inr ((hr.proposal_honest n w hh).1 hp)
      · rintro (heq | hp)
        · exact absurd heq.1 h
        · exact (hr.proposal_honest n w hh).2 hp
  proposal_byz r n w hb hp := by
    exact List.mem_cons_of_mem _ (hr.proposal_byz r n w hb hp)
  value r n w hh hc := by
    apply hr.value r n w hh
    rw [node_doPropose] at hc
    by_cases h : n = nid
    · subst n
      simpa [hpre, Node.propose, Node.Final, Node.Sure, Node.decision] using hc
    · simpa [h] using hc
  value_inv w hw := by
    obtain ⟨r, n, hh, hc⟩ := hr.value_inv w hw
    refine ⟨r, n, hh, ?_⟩
    rw [node_doPropose]
    by_cases h : n = nid
    · subst n
      simpa [hpre, Node.propose, Node.Final, Node.Sure, Node.decision] using hc
    · simpa [h] using hc
  «return» n := by
    rw [node_doPropose]
    by_cases h : n = nid
    · subst n
      simpa [hpre, Node.propose, MvaState.propose] using hr.return nid
    · simpa [h, MvaState.propose] using hr.return n

/-- Port of `das_refine_propose` (`refine/Das.v`). -/
theorem das_refine_propose {st : (Das.impl f).State} {st_mva : MvaState}
    (hr : DasRefineMva f st st_mva) (nid : ℕ) (v : ConsensusVal)
    (hh : nodeAssump nid = .honest) :
    DasRefineMva f ((Das.impl f).doPropose nid v st)
      (if nid ∈ st_mva.proposals.map Prod.fst then st_mva else st_mva.propose nid v) := by
  split_ifs with hm
  · have hnon : ((Das.impl f).node st nid).proposal ≠ none :=
      fun h => (das_propose_pre_iff hr nid hh).1 h hm
    refine das_refine_mva_frame hr ?_ ?_ ?_ rfl rfl
      (fun _ _ _ => Iff.rfl) (fun r n w hb hp => hr.proposal_byz r n w hb hp) ?_ ?_
    · intro n
      rw [node_doPropose]
      by_cases h : n = nid
      · subst n; simp [hnon]
      · simp [h]
    · intro n
      rw [node_doPropose]
      by_cases h : n = nid
      · subst n; simp [hnon]
      · simp [h]
    · intro n
      rw [node_doPropose]
      by_cases h : n = nid
      · subst n; simp [hnon]
      · simp [h]
    · intro r n w hn hc
      apply hr.value r n w hn
      rw [node_doPropose] at hc
      by_cases h : n = nid
      · subst n; simpa [hnon] using hc
      · simpa [h] using hc
    · intro w hw
      obtain ⟨r, n, hn, hc⟩ := hr.value_inv w hw
      refine ⟨r, n, hn, ?_⟩
      rw [node_doPropose]
      by_cases h : n = nid
      · subst n; simpa [hnon] using hc
      · simpa [h] using hc
  · exact das_refine_propose_new hr nid v ((das_propose_pre_iff hr nid hh).2 hm)

private theorem refines_local_action {st : (Das.impl f).State} {st_mva st_mva' : MvaState}
    (hr : DasRefineMva f st st_mva') (hs : MvaProbLStep st_mva [(st_mva', 1)]) :
    RefinesLocalSteps (DasRefineMva f) st_mva [(st, 1)] := by
  refine ⟨[(st_mva', 1)], ?_, .cons ⟨hr, rfl⟩ .nil⟩
  have haction := ProbSemantics.Step.action (P := mvaProbLSem)
    (d := [(st_mva, 1)]) (d1 := []) (d2 := []) (s := (st_mva, 1)) rfl hs
  simpa using Relation.ReflTransGen.single haction

/-- A byzantine proposal of MVA keeps the refinement. -/
private theorem das_refine_byz_propose {st : (Das.impl f).State} {st_mva : MvaState} {j : ℕ}
    {v : ConsensusVal} (hr : DasRefineMva f st st_mva) (hb : nodeIsByz j = true) :
    DasRefineMva f st (st_mva.propose j v) := by
  refine das_refine_mva_frame hr (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl rfl ?_
    (fun r n w hn hp => List.mem_cons_of_mem _ (hr.proposal_byz r n w hn hp))
    (fun r n w hn hc => hr.value r n w hn hc) (fun w hw => hr.value_inv w hw)
  intro n w hn
  have hne : n ≠ j := by
    rintro rfl
    rw [node_is_byz_true, hn] at hb
    cases hb
  simp [MvaState.propose, hne]

/-- A local action of MVA, possibly after another one. -/
private theorem refines_local_action_after {st : (Das.impl f).State}
    {st_mva st1 st_mva' : MvaState} (h1 : st1 = st_mva ∨ MvaProbLStep st_mva [(st1, 1)])
    (hr : DasRefineMva f st st_mva') (hs : MvaProbLStep st1 [(st_mva', 1)]) :
    RefinesLocalSteps (DasRefineMva f) st_mva [(st, 1)] := by
  rcases h1 with rfl | h1
  · exact refines_local_action hr hs
  refine ⟨[(st_mva', 1)], ?_, .cons ⟨hr, rfl⟩ .nil⟩
  have ha1 := ProbSemantics.Step.action (P := mvaProbLSem)
    (d := [(st_mva, 1)]) (d1 := []) (d2 := []) (s := (st_mva, 1)) rfl h1
  have ha2 := ProbSemantics.Step.action (P := mvaProbLSem)
    (d := [(st1, 1)]) (d1 := []) (d2 := []) (s := (st1, 1)) rfl hs
  simp only [List.map_cons, List.map_nil, List.nil_append, List.append_nil, mul_one] at ha1 ha2
  exact .tail (.single ha1) ha2

private theorem refines_local_refl {st : (Das.impl f).State} {st_mva : MvaState}
    (hr : DasRefineMva f st st_mva) :
    RefinesLocalSteps (DasRefineMva f) st_mva [(st, 1)] :=
  ⟨[(st_mva, 1)], .refl, .cons ⟨hr, rfl⟩ .nil⟩

private theorem das_refine_decisions {st st' : (Das.impl f).State} {st_mva : MvaState}
    (hf : 1 ≤ f → ∃ nid ∈ participants, nodeIsByz nid = true)
    (hval : (Das.impl f).sem.ValidState st) (_hval_mva : mvaSem.ValidState st_mva)
    (hr : DasRefineMva f st st_mva) (hreach : (Das.impl f).sem.Reachable st st')
    (hvote : ∀ n, ((Das.impl f).node st' n).validVotes =
      ((Das.impl f).node st n).validVotes)
    (hprop : ∀ n, ((Das.impl f).node st' n).proposal =
      ((Das.impl f).node st n).proposal)
    (hret : ∀ n, ((Das.impl f).node st' n).returned =
      ((Das.impl f).node st n).returned)
    (htro : st'.2 = st.2) :
    RefinesLocalSteps (DasRefineMva f) st_mva [(st', 1)] := by
  have hval' := valid_reach_valid hval hreach
  cases hm : st_mva.value with
  | some old =>
      obtain ⟨r0, n0, hn0, hc0⟩ := hr.value_inv old hm
      have hc0' := das_final_mono hval hreach hc0
      apply refines_local_refl
      refine das_refine_mva_frame hr hvote hprop hret rfl rfl
        (fun _ _ _ => Iff.rfl) ?_ ?_ ?_
      · intro r n w hb hp
        rw [htro] at hp
        exact hr.proposal_byz r n w hb hp
      · intro r n w hn hc
        rw [hm]
        congr 1
        exact das_final_uniq hval' hn0 hn hc0' hc
      · intro w hw
        rw [hm] at hw
        cases hw
        exact ⟨r0, n0, hn0, hc0'⟩
  | none =>
      by_cases hc : ∃ r n w, nodeAssump n = .honest ∧
          ((Das.impl f).node st' n).Final r w
      · obtain ⟨r0, n0, w0, hn0, hc0⟩ := hc
        have hp' := das_final_proposed hval' r0 n0 w0 hc0
        have hp : das_val_proposed f st w0 := by
          rcases hp' with ⟨n, hn, hproposal⟩ | ⟨r, n, hn, hproposal⟩ | hb
          · exact .inl ⟨n, hn, by simpa [hprop n] using hproposal⟩
          · exact .inr (.inl ⟨r, n, hn, by simpa [htro] using hproposal⟩)
          · exact .inr (.inr hb)
        -- the MVA state in which the value is proposed, by a byzantine node if need be
        obtain ⟨st1, hr, hm, hmem, hsteps⟩ : ∃ st1, DasRefineMva f st st1 ∧ st1.value = none ∧
            w0 ∈ st1.proposals.map Prod.snd ∧
            (st1 = st_mva ∨ MvaProbLStep st_mva [(st1, 1)]) := by
          rcases das_val_proposed_refine hf hr hp with h | ⟨j, hj, hb⟩
          · exact ⟨st_mva, hr, hm, h, .inl rfl⟩
          · exact ⟨st_mva.propose j w0, das_refine_byz_propose hr hb, hm, by simp [MvaState.propose],
              .inr (.byzPropose hj hb)⟩
        apply refines_local_action_after hsteps
          (hs := MvaProbLStep.setValue hm hmem)
        refine das_refine_mva_frame hr hvote hprop hret rfl rfl ?_ ?_ ?_ ?_
        · intro n w hn
          simp [MvaState.setValue]
        · intro r n w hb hproposal
          exact hr.proposal_byz r n w hb (by simpa [htro] using hproposal)
        · intro r n w hn hc'
          simp only [MvaState.setValue]
          congr 1
          exact das_final_uniq hval' hn0 hn hc0 hc'
        · intro w hw
          simp only [MvaState.setValue, Option.some.injEq] at hw
          subst w
          exact ⟨r0, n0, hn0, hc0⟩
      · apply refines_local_refl
        refine das_refine_mva_frame hr hvote hprop hret rfl rfl
          (fun _ _ _ => Iff.rfl) ?_ ?_ ?_
        · intro r n w hb hp
          exact hr.proposal_byz r n w hb (by simpa [htro] using hp)
        · intro r n w hn hcommit
          exact absurd ⟨r, n, w, hn, hcommit⟩ hc
        · intro w hw
          rw [hm] at hw
          cases hw

private theorem das_refine_tro_byz_propose {st : (Das.impl f).State} {st_mva : MvaState}
    {r nid : ℕ} {v : ConsensusVal} (hr : DasRefineMva f st st_mva)
    (hpre : TroInst.ProposePre nid (st.2.inst r)) (hbyz : nodeIsByz nid = true) :
    RefinesLocalSteps (DasRefineMva f) st_mva
      ((Das.impl f).troAdversaryDist
        [(st.2.update r ((st.2.inst r).propose nid v), 1)] st) := by
  let st' : (Das.impl f).State :=
    (st.1, st.2.update r ((st.2.inst r).propose nid v))
  let st_mva' := st_mva.propose nid v
  have hr' : DasRefineMva f st' st_mva' := by
    refine das_refine_mva_frame hr (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      rfl rfl ?_ ?_ ?_ ?_
    · intro n w hn
      have hne : n ≠ nid := by
        intro h
        subst n
        rw [node_is_byz_true, hn] at hbyz
        cases hbyz
      simp [st_mva', MvaState.propose, hne]
    · intro r' n w hn hp
      by_cases hrr : r' = r
      · subst r'
        rw [TroState.inst_update_eq] at hp
        simp only [TroInst.propose, List.mem_cons] at hp
        rcases hp with hnew | hold
        · exact List.mem_cons.2 (.inl hnew)
        · exact List.mem_cons.2 (.inr (hr.proposal_byz r n w hn hold))
      · rw [TroState.inst_update_ne _ _ _ _ hrr] at hp
        exact List.mem_cons.2 (.inr (hr.proposal_byz r' n w hn hp))
    · exact fun r' n w hn hc => hr.value r' n w hn hc
    · exact fun w hw => hr.value_inv w hw
  refine ⟨[(st_mva', 1)], ?_, ?_⟩
  · have hs := ProbSemantics.Step.action (P := mvaProbLSem)
      (d := [(st_mva, 1)]) (d1 := []) (d2 := []) (s := (st_mva, 1)) rfl
      (MvaProbLStep.byzPropose (st := st_mva) (v := v) hpre.1 hbyz)
    simpa [st_mva'] using Relation.ReflTransGen.single hs
  · have hF : List.Forall₂
        (fun e e' => DasRefineMva f e.1 e'.1 ∧ e.2 = e'.2)
        [(st', 1)] [(st_mva', 1)] := .cons ⟨hr', rfl⟩ .nil
    simpa [MvaImplWithRbcTro.troAdversaryDist, st', st_mva'] using hF


private theorem Node.decideAll_returned (s : Node) : s.decideAll.returned = s.returned := by
  obtain ⟨ds, e⟩ := Node.decideAll_eq s
  rw [e]

private theorem das_refine_node_local_step {st : (Das.impl f).State} {st_mva : MvaState}
    (hf : 1 ≤ f → ∃ nid ∈ participants, nodeIsByz nid = true)
    (hval : (Das.impl f).sem.ValidState st) (hval_mva : mvaSem.ValidState st_mva)
    (hr : DasRefineMva f st st_mva) (nid : ℕ)
    (hp : nid ∈ participants) (hh : nodeIsByz nid = false) :
    RefinesLocalSteps (DasRefineMva f) st_mva
      ((((Das.impl f).rbcBase.base.localStepDist nid st.1.1).map fun e =>
        ((Das.impl f).rbcBase.lift st.1 e.1, e.2)).map fun e =>
          ((Das.impl f).lift st e.1, e.2)) := by
  let st' : (Das.impl f).State :=
    ((((Das.impl f).rbcBase.base.doLocalStep nid
      (((Das.impl f).node st nid).decideAll) st.1.1), st.1.2), st.2)
  change RefinesLocalSteps (DasRefineMva f) st_mva [(st', 1)]
  have hstep : (Das.impl f).LocalProbStep st [(st', 1)] := by
    simpa [st', MvaImpl.localStepDist, MvaImplWithRBC.lift,
      MvaImplWithRbcTro.lift, Das.impl] using
      MvaImplWithRbcTro.LocalProbStep.base
        (MvaImplWithRBC.LocalProbStep.base
          (MvaImpl.LocalProbStep.localStep (I := (Das.impl f).rbcBase.base) hp hh))
  have hnode (n : ℕ) : (Das.impl f).node st' n =
      if n = nid then ((Das.impl f).node st nid).decideAll else (Das.impl f).node st n := by
    exact MvaImpl.node_eq_of_nodes (I := (Das.impl f).rbcBase.base)
      (st := st.1.1)
      (st' := (Das.impl f).rbcBase.base.doLocalStep nid
        (((Das.impl f).node st nid).decideAll) st.1.1)
      (nid := nid) (s := ((Das.impl f).node st nid).decideAll) rfl n
  apply das_refine_decisions (st := st) (st_mva := st_mva) (st' := st')
    hf hval hval_mva hr
  · exact .single (.ofLocal (e := (st', 1)) hstep (by simp))
  · intro n
    rw [hnode]
    by_cases hn : n = nid
    · subst n; simp
    · simp [hn]
  · intro n
    rw [hnode]
    by_cases hn : n = nid
    · subst n; simp
    · simp [hn]
  · intro n
    rw [hnode]
    by_cases hn : n = nid
    · subst n; simp [Node.decideAll_returned]
    · simp [hn]
  · rfl


private theorem das_refine_same_nodes_tro {st st' : (Das.impl f).State}
    {st_mva : MvaState} (hr : DasRefineMva f st st_mva)
    (hnode : ∀ n, (Das.impl f).node st' n = (Das.impl f).node st n)
    (htro : st'.2 = st.2) : DasRefineMva f st' st_mva := by
  refine das_refine_mva_frame hr (fun n => by rw [hnode]) (fun n => by rw [hnode])
    (fun n => by rw [hnode]) rfl rfl (fun _ _ _ => Iff.rfl) ?_ ?_ ?_
  · intro r n v hb hp
    rw [htro] at hp
    exact hr.proposal_byz r n v hb hp
  · intro r n v hh hc
    exact hr.value r n v hh (by simpa [hnode n] using hc)
  · intro v hv
    obtain ⟨r, n, hh, hc⟩ := hr.value_inv v hv
    exact ⟨r, n, hh, by simpa [hnode n] using hc⟩


/-- Port of `das_refine_l_step` (`refine/Das.v`). -/
theorem das_refine_l_step {st : (Das.impl f).State} {st_mva : MvaState}
    (hf : 1 ≤ f → ∃ nid ∈ participants, nodeIsByz nid = true)
    {D : Dist (Das.impl f).State}
    (hval : (Das.impl f).sem.ValidState st) (hval_mva : mvaSem.ValidState st_mva)
    (hr : DasRefineMva f st st_mva) (hstep : (Das.impl f).LocalProbStep st D) :
    RefinesLocalSteps (DasRefineMva f) st_mva D := by
  have hprob := (Das.impl f).localProbStep_valid hstep
  have hreach : ∀ e ∈ D, (Das.impl f).sem.Reachable st e.1 :=
    fun e he => .single (.ofLocal hstep he)
  have hset : ∀ (x : (Das.impl f).base.State) nid s n, n ≠ nid →
      (Das.impl f).base.node ((Das.impl f).base.setNode x nid s) n =
        (Das.impl f).base.node x n :=
    fun x nid s n hn => by simp only [MvaImpl.node_setNode, hn, ↓reduceIte]
  have hset' : ∀ (x : (Das.impl f).base.State) nid s,
      (Das.impl f).base.node ((Das.impl f).base.setNode x nid s) nid = s :=
    fun x nid s => by simp only [MvaImpl.node_setNode, ↓reduceIte]
  have hsame : ∀ (x : (Das.impl f).base.State) nid,
      x.nodes = st.1.1.nodes.insert nid ((Das.impl f).base.node st.1.1 nid) →
      ∀ n, (Das.impl f).base.node x n = (Das.impl f).base.node st.1.1 n := by
    intro x nid hx n
    rw [MvaImpl.node_eq_of_nodes _ hx]
    split_ifs with hn
    · rw [hn]
    · rfl
  have hsame' : ∀ (x : (Das.impl f).base.State), x.nodes = st.1.1.nodes →
      ∀ n, (Das.impl f).base.node x n = (Das.impl f).base.node st.1.1 n := by
    intro x hx n
    simp only [MvaImpl.node, hx]
  have refine_nodes_same (st' : (Das.impl f).State)
      (hreach' : (Das.impl f).sem.Reachable st st')
      (hnode : ∀ n, (Das.impl f).node st' n = (Das.impl f).node st n)
      (htro : st'.2 = st.2) :
      RefinesLocalSteps (DasRefineMva f) st_mva [(st', 1)] := by
    apply das_refine_decisions hf hval hval_mva hr hreach'
    · exact fun n => congrArg Node.validVotes (hnode n)
    · exact fun n => congrArg Node.proposal (hnode n)
    · exact fun n => congrArg Node.returned (hnode n)
    · exact htro
  cases hstep with
  | base hb =>
    cases hb with
    | base hb =>
      cases hb with
      | @localStep nid st0 hp hh =>
        simp only [MvaImpl.localStepDist, Das.impl, List.map_singleton] at hprob hreach ⊢
        let st' : (Das.impl f).State :=
          (Das.impl f).lift st ((Das.impl f).rbcBase.lift st.1
            ((Das.impl f).base.doLocalStep nid
              (((Das.impl f).node st nid).decideAll) st.1.1))
        change RefinesLocalSteps (DasRefineMva f) st_mva [(st', 1)]
        have hnode (n : ℕ) : (Das.impl f).node st' n =
            if n = nid then ((Das.impl f).node st nid).decideAll
            else (Das.impl f).node st n := by
          change (Das.impl f).base.node
            ((Das.impl f).base.doLocalStep nid
              (((Das.impl f).node st nid).decideAll) st.1.1) n = _
          apply MvaImpl.node_eq_of_nodes
          rfl
        apply das_refine_decisions hf hval hval_mva hr
        · have hlocal : (Das.impl f).LocalProbStep st [(st', 1)] := by
            simpa [st', MvaImpl.localStepDist, MvaImplWithRBC.lift,
              MvaImplWithRbcTro.lift, Das.impl] using
              MvaImplWithRbcTro.LocalProbStep.base
                (MvaImplWithRBC.LocalProbStep.base
                  (MvaImpl.LocalProbStep.localStep
                    (I := (Das.impl f).rbcBase.base) hp hh))
          exact .single (.ofLocal (e := (st', 1)) hlocal (by simp))
        · intro n
          rw [hnode]
          split <;> rename_i hn
          · subst n; simp
          · rfl
        · intro n
          rw [hnode]
          split <;> rename_i hn
          · subst n; simp
          · rfl
        · intro n
          rw [hnode]
          split <;> rename_i hn
          · subst n; simp [Node.decideAll_returned]
          · rfl
        · rfl
      | @deliver nid msg st0 hp hh hm =>
        simp only [List.map_singleton] at hprob hreach ⊢
        let st' := (Das.impl f).lift st ((Das.impl f).rbcBase.lift st.1
          ((Das.impl f).base.doDeliver nid msg st.1.1))
        change RefinesLocalSteps (DasRefineMva f) st_mva [(st', 1)]
        have hnode (n : ℕ) : (Das.impl f).node st' n =
            if n = nid then ((Das.impl f).node st nid).handleMsg msg else (Das.impl f).node st n := by
          change (Das.impl f).base.node ((Das.impl f).base.doDeliver nid msg st.1.1) n = _
          apply MvaImpl.node_eq_of_nodes
          rfl
        apply das_refine_decisions hf hval hval_mva hr (hreach (st', 1) (by simp [st']))
        all_goals first
          | rfl
          | (intro n
             rw [hnode]
             split <;> rename_i hn
             · subst n; rw [Node.handleMsg_eq]
             · rfl)
      | @send nid st0 hp hh =>
        simp only [List.map_singleton] at hprob hreach ⊢
        let st' := (Das.impl f).lift st ((Das.impl f).rbcBase.lift st.1
          ((Das.impl f).base.doSend nid st.1.1))
        change RefinesLocalSteps (DasRefineMva f) st_mva [(st', 1)]
        have hnode (n : ℕ) : (Das.impl f).node st' n =
            if n = nid then (((Das.impl f).node st nid).activate.1.fastSend nid).1
              else (Das.impl f).node st n := by
          change (Das.impl f).base.node ((Das.impl f).base.doSend nid st.1.1) n = _
          apply MvaImpl.node_eq_of_nodes
          rfl
        apply das_refine_decisions hf hval hval_mva hr (hreach (st', 1) (by simp [st']))
        all_goals first
          | rfl
          | (intro n
             rw [hnode]
             split <;> rename_i hn
             · subst n; rw [Node.activate_fastSend_eq]
             · rfl)
      | @asksActivate nid st0 hp hh =>
        simp only [List.map_singleton] at hprob hreach ⊢
        let st' := (Das.impl f).lift st ((Das.impl f).rbcBase.lift st.1
          ((Das.impl f).base.doAsksActivate nid st.1.1))
        change RefinesLocalSteps (DasRefineMva f) st_mva [(st', 1)]
        apply refine_nodes_same st' (hreach (st', 1) (by simp [st']))
        · intro n
          simpa [st', MvaImplWithRbcTro.lift, MvaImplWithRBC.lift, MvaImpl.doAsksActivate, MvaImpl.doCall, Das.impl] using
            hsame ((Das.impl f).base.doAsksActivate nid st.1.1) nid rfl n
        · rfl
      | @asksDeal nid st0 hp hh =>
        simp only [List.map_singleton] at hprob hreach ⊢
        let st' := (Das.impl f).lift st ((Das.impl f).rbcBase.lift st.1
          ((Das.impl f).base.doAsksDeal nid st.1.1))
        change RefinesLocalSteps (DasRefineMva f) st_mva [(st', 1)]
        apply refine_nodes_same st' (hreach (st', 1) (by simp [st']))
        · intro n
          simpa [st', MvaImplWithRbcTro.lift, MvaImplWithRBC.lift, MvaImpl.doAsksDeal, MvaImpl.doCall, Das.impl] using
            hsame ((Das.impl f).base.doAsksDeal nid st.1.1) nid rfl n
        · rfl
      | @asksReconstruct nid st0 hp hh =>
        simp only [List.map_singleton] at hprob hreach ⊢
        let st' := (Das.impl f).lift st ((Das.impl f).rbcBase.lift st.1
          ((Das.impl f).base.doAsksReconstruct nid st.1.1))
        change RefinesLocalSteps (DasRefineMva f) st_mva [(st', 1)]
        apply refine_nodes_same st' (hreach (st', 1) (by simp [st']))
        · intro n
          simpa [st', MvaImplWithRbcTro.lift, MvaImplWithRBC.lift, MvaImpl.doAsksReconstruct, MvaImpl.doCall, Das.impl] using
            hsame ((Das.impl f).base.doAsksReconstruct nid st.1.1) nid rfl n
        · rfl
      | @asksCallEval nid st0 hp hh =>
        simp only [List.map_singleton] at hprob hreach ⊢
        let st' := (Das.impl f).lift st ((Das.impl f).rbcBase.lift st.1
          ((Das.impl f).base.doAsksCallEval nid st.1.1))
        change RefinesLocalSteps (DasRefineMva f) st_mva [(st', 1)]
        apply refine_nodes_same st' (hreach (st', 1) (by simp [st']))
        · intro n
          simpa [st', MvaImplWithRbcTro.lift, MvaImplWithRBC.lift, MvaImpl.doAsksCallEval, MvaImpl.doCall, Das.impl] using
            hsame ((Das.impl f).base.doAsksCallEval nid st.1.1) nid rfl n
        · rfl
      | @crhCallEval nid st0 hp hh =>
        simp only [List.map_singleton] at hprob hreach ⊢
        let st' := (Das.impl f).lift st ((Das.impl f).rbcBase.lift st.1
          ((Das.impl f).base.doCrhCallEval nid st.1.1))
        change RefinesLocalSteps (DasRefineMva f) st_mva [(st', 1)]
        apply refine_nodes_same st' (hreach (st', 1) (by simp [st']))
        · intro n
          simpa [st', MvaImplWithRbcTro.lift, MvaImplWithRBC.lift, MvaImpl.doCrhCallEval, MvaImpl.doCall, Das.impl] using
            hsame ((Das.impl f).base.doCrhCallEval nid st.1.1) nid rfl n
        · rfl
      | @asksDelivDeal nid d st0 hp hh ha hd =>
        simp only [List.map_singleton] at hprob hreach ⊢
        let st' := (Das.impl f).lift st ((Das.impl f).rbcBase.lift st.1
          ((Das.impl f).base.doAsksDelivDeal nid d st.1.1))
        change RefinesLocalSteps (DasRefineMva f) st_mva [(st', 1)]
        apply refine_nodes_same st' (hreach (st', 1) (by simp [st']))
        · intro n
          simpa [st', MvaImplWithRbcTro.lift, MvaImplWithRBC.lift, MvaImpl.doAsksDelivDeal, MvaImpl.updateNode, Das.impl] using
            hsame ((Das.impl f).base.doAsksDelivDeal nid d st.1.1) nid rfl n
        · rfl
      | @asksDelivEval nid e v st0 hp hh hc hv =>
        simp only [List.map_singleton] at hprob hreach ⊢
        let st' := (Das.impl f).lift st ((Das.impl f).rbcBase.lift st.1
          ((Das.impl f).base.doAsksDelivEval nid e v st.1.1))
        change RefinesLocalSteps (DasRefineMva f) st_mva [(st', 1)]
        apply refine_nodes_same st' (hreach (st', 1) (by simp [st']))
        · intro n
          simpa [st', MvaImplWithRbcTro.lift, MvaImplWithRBC.lift, MvaImpl.doAsksDelivEval, MvaImpl.updateNode, Das.impl] using
            hsame ((Das.impl f).base.doAsksDelivEval nid e v st.1.1) nid rfl n
        · rfl
      | @crhDelivEval nid str digest st0 hp hh hc hv =>
        simp only [List.map_singleton] at hprob hreach ⊢
        let st' := (Das.impl f).lift st ((Das.impl f).rbcBase.lift st.1
          ((Das.impl f).base.doCrhDelivEval nid str digest st.1.1))
        change RefinesLocalSteps (DasRefineMva f) st_mva [(st', 1)]
        apply refine_nodes_same st' (hreach (st', 1) (by simp [st']))
        · intro n
          simpa [st', MvaImplWithRbcTro.lift, MvaImplWithRBC.lift, MvaImpl.doCrhDelivEval, MvaImpl.updateNode, Das.impl] using
            hsame ((Das.impl f).base.doCrhDelivEval nid str digest st.1.1) nid rfl n
        · rfl
      | @byzSend nid payload st0 hp hb =>
        simp only [List.map_singleton] at hprob hreach ⊢
        let st' := (Das.impl f).lift st ((Das.impl f).rbcBase.lift st.1
          ((Das.impl f).base.doByzSend nid payload st.1.1))
        change RefinesLocalSteps (DasRefineMva f) st_mva [(st', 1)]
        apply refine_nodes_same st' (hreach (st', 1) (by simp [st']))
        · intro n
          simpa [st', MvaImplWithRbcTro.lift, MvaImplWithRBC.lift, MvaImpl.doByzSend] using
            hsame' ((Das.impl f).base.doByzSend nid payload st.1.1) rfl n
        · rfl
      | @asksAdversary DA st0 ha =>
        apply das_refine_l_step_stutter hprob
        intro e he
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        obtain ⟨e1, he1, rfl⟩ := List.mem_map.1 he0
        obtain ⟨a, ha', rfl⟩ := List.mem_map.1 he1
        apply das_refine_mva_stutter hval (hreach _ he) hr
        · intro n
          exact congrArg Node.validVotes
            (hsame' ({ st.1.1 with asks := a.1 }) rfl n)
        · intro n
          exact congrArg Node.proposal
            (hsame' ({ st.1.1 with asks := a.1 }) rfl n)
        · intro n
          exact congrArg Node.returned
            (hsame' ({ st.1.1 with asks := a.1 }) rfl n)
        · exact fun _ _ _ _ hp => hp
        · intro r n v hn hc
          have hnode : (Das.impl f).node
              ((Das.impl f).lift st
                ((Das.impl f).rbcBase.lift st.1 { st.1.1 with asks := a.1 })) n =
              (Das.impl f).node st n := by
            simpa [MvaImplWithRbcTro.lift, MvaImplWithRBC.lift, Das.impl] using
              hsame' ({ st.1.1 with asks := a.1 }) rfl n
          rw [hnode] at hc
          exact hc
      | @crhByzCall nid str st0 h1 h2 =>
        simp only [List.map_singleton] at hprob hreach ⊢
        let st' := (Das.impl f).lift st ((Das.impl f).rbcBase.lift st.1
          ((Das.impl f).base.doCrhByzCall nid str st.1.1))
        change RefinesLocalSteps (DasRefineMva f) st_mva [(st', 1)]
        apply refine_nodes_same st' (hreach (st', 1) (by simp [st']))
        · intro n
          simpa [st', MvaImplWithRbcTro.lift, MvaImplWithRBC.lift, MvaImpl.doCrhByzCall] using
            hsame' ((Das.impl f).base.doCrhByzCall nid str st.1.1) rfl n
        · rfl
      | @crhFix str digest st0 hf =>
        simp only [List.map_singleton] at hprob hreach ⊢
        let st' := (Das.impl f).lift st ((Das.impl f).rbcBase.lift st.1
          ((Das.impl f).base.doCrhFix str digest st.1.1))
        change RefinesLocalSteps (DasRefineMva f) st_mva [(st', 1)]
        apply refine_nodes_same st' (hreach (st', 1) (by simp [st']))
        · intro n
          simpa [st', MvaImplWithRbcTro.lift, MvaImplWithRBC.lift, MvaImpl.doCrhFix] using
            hsame' ((Das.impl f).base.doCrhFix str digest st.1.1) rfl n
        · rfl
      | @pollReturn nid st0 hp hh hret =>
        simp only [List.map_singleton] at hprob hreach ⊢
        let st' := (Das.impl f).lift st ((Das.impl f).rbcBase.lift st.1
          ((Das.impl f).base.doPollReturn nid st.1.1))
        change RefinesLocalSteps (DasRefineMva f) st_mva [(st', 1)]
        apply refine_nodes_same st' (hreach (st', 1) (by simp [st']))
        · intro n
          simpa [st', MvaImplWithRbcTro.lift, MvaImplWithRBC.lift, MvaImpl.doPollReturn] using
            hsame' ((Das.impl f).base.doPollReturn nid st.1.1) rfl n
        · rfl
    | @rbcActivate nid st0 hp hh =>
      simp only [List.map_singleton] at hprob hreach ⊢
      let st' := (Das.impl f).lift st ((Das.impl f).rbcBase.doRbcActivate nid st.1)
      change RefinesLocalSteps (DasRefineMva f) st_mva [(st', 1)]
      apply refine_nodes_same st' (hreach (st', 1) (by simp [st']))
      · intro n
        simpa [st', MvaImplWithRbcTro.lift, MvaImplWithRBC.lift, MvaImplWithRBC.doRbcActivate, MvaImpl.doCall, Das.impl] using
          hsame ((Das.impl f).rbcBase.doRbcActivate nid st.1).1 nid rfl n
      · rfl
    | @rbcBroadcast nid st0 hp hh =>
      simp only [List.map_singleton] at hprob hreach ⊢
      let st' := (Das.impl f).lift st ((Das.impl f).rbcBase.doRbcBroadcast nid st.1)
      change RefinesLocalSteps (DasRefineMva f) st_mva [(st', 1)]
      apply refine_nodes_same st' (hreach (st', 1) (by simp [st']))
      · intro n
        simpa [st', MvaImplWithRbcTro.lift, MvaImplWithRBC.lift, MvaImplWithRBC.doRbcBroadcast, MvaImpl.doCall, Das.impl] using
          hsame ((Das.impl f).rbcBase.doRbcBroadcast nid st.1).1 nid rfl n
      · rfl
    | @rbcDeliver nid i p st0 hp hh ha hv =>
      simp only [List.map_singleton] at hprob hreach ⊢
      let st' := (Das.impl f).lift st ((Das.impl f).rbcBase.doRbcDeliver nid i p st.1)
      change RefinesLocalSteps (DasRefineMva f) st_mva [(st', 1)]
      apply das_refine_decisions hf hval hval_mva hr
      · exact hreach (st', 1) (by simp [st'])
      · intro n
        by_cases hn : n = nid
        · subst n
          simpa [st', MvaImplWithRbcTro.lift, MvaImplWithRBC.lift, MvaImplWithRBC.doRbcDeliver, MvaImpl.updateNode, Das.impl] using
            congrArg Node.validVotes
              (hset' st.1.1 nid (((Das.impl f).node st nid).recvRbcOutput i p))
        · simpa [st', MvaImplWithRbcTro.lift, MvaImplWithRBC.lift, MvaImplWithRBC.doRbcDeliver, MvaImpl.updateNode, Das.impl] using
            congrArg Node.validVotes
              (hset st.1.1 nid (((Das.impl f).node st nid).recvRbcOutput i p) n hn)
      · intro n
        by_cases hn : n = nid
        · subst n
          simpa [st', MvaImplWithRbcTro.lift, MvaImplWithRBC.lift, MvaImplWithRBC.doRbcDeliver, MvaImpl.updateNode, Das.impl] using
            congrArg Node.proposal
              (hset' st.1.1 nid (((Das.impl f).node st nid).recvRbcOutput i p))
        · simpa [st', MvaImplWithRbcTro.lift, MvaImplWithRBC.lift, MvaImplWithRBC.doRbcDeliver, MvaImpl.updateNode, Das.impl] using
            congrArg Node.proposal
              (hset st.1.1 nid (((Das.impl f).node st nid).recvRbcOutput i p) n hn)
      · intro n
        by_cases hn : n = nid
        · subst n
          have hnode : (Das.impl f).node st' nid =
              ((Das.impl f).node st nid).recvRbcOutput i p := by
            simpa [st', MvaImplWithRbcTro.lift, MvaImplWithRBC.lift,
              MvaImplWithRBC.doRbcDeliver, MvaImpl.updateNode, Das.impl] using
              hset' st.1.1 nid (((Das.impl f).node st nid).recvRbcOutput i p)
          rw [hnode]
          cases htag : decodeTag i.2 with
          | none => simp [Node.recvRbcOutput, htag]
          | some q =>
            obtain ⟨b, r⟩ := q
            cases hdecode : ConsensusValSerial.decode p with
            | none => simp [Node.recvRbcOutput, htag, hdecode]
            | some v =>
              simp only [Node.recvRbcOutput, htag, hdecode]
              by_cases hb1 : b = 1
              · simp [hb1, Node.recvRbc1Output]
              · by_cases hb2 : b = 2
                · simp [hb1, hb2, Node.recvRbc2Output]
                · simp [hb1, hb2]
        · simpa [st', MvaImplWithRbcTro.lift, MvaImplWithRBC.lift, MvaImplWithRBC.doRbcDeliver, MvaImpl.updateNode, Das.impl] using
            congrArg Node.returned
              (hset st.1.1 nid (((Das.impl f).node st nid).recvRbcOutput i p) n hn)
      · rfl
    | @rbcAdversary DR st0 hb =>
      cases hb with
      | @broadcastByz nid tag p srbc hp hb hv =>
        simp only [MvaImplWithRBC.rbcAdversaryDist, List.map_singleton] at hprob hreach ⊢
        let st' := (Das.impl f).lift st (st.1.1, st.1.2.broadcast (nid, tag) p)
        change RefinesLocalSteps (DasRefineMva f) st_mva [(st', 1)]
        apply refine_nodes_same st' (hreach (st', 1) (by simp [st']))
        · intro n
          simpa [st', MvaImplWithRbcTro.lift, MvaImplWithRBC.lift] using hsame' st.1.1 rfl n
        · rfl
  | @troActivate nid st0 hp hh =>
    let st' := (Das.impl f).doTroActivate nid st
    change RefinesLocalSteps (DasRefineMva f) st_mva [(st', 1)]
    apply refines_local_refl
    apply das_refine_mva_stutter hval (hreach (st', 1) (by simp [st'])) hr
    · intro n
      simpa [st', MvaImplWithRbcTro.lift, MvaImplWithRBC.lift,
        MvaImplWithRbcTro.doTroActivate, Das.impl] using
        congrArg Node.validVotes (hsame (st'.1.1) nid rfl n)
    · intro n
      simpa [st', MvaImplWithRbcTro.lift, MvaImplWithRBC.lift,
        MvaImplWithRbcTro.doTroActivate, Das.impl] using
        congrArg Node.proposal (hsame (st'.1.1) nid rfl n)
    · intro n
      simpa [st', MvaImplWithRbcTro.lift, MvaImplWithRBC.lift,
        MvaImplWithRbcTro.doTroActivate, Das.impl] using
        congrArg Node.returned (hsame (st'.1.1) nid rfl n)
    · intro r n v hb hproposal
      change (n, v) ∈ ((st.2.activateAll nid
        ((Das.impl f).troActivate nid ((Das.impl f).node st nid)).2).inst r).proposals
        at hproposal
      rw [TroState.inst_activateAll] at hproposal
      exact hproposal
    · intro r n v hn hc
      have hnode : (Das.impl f).node st' n = (Das.impl f).node st n := by
        simpa [st', MvaImplWithRbcTro.lift, MvaImplWithRBC.lift,
          MvaImplWithRbcTro.doTroActivate, Das.impl] using
          hsame (st'.1.1) nid rfl n
      rw [hnode] at hc
      exact hc
  | @troVote nid st0 hp hh =>
    let st' := (Das.impl f).doTroVote nid st
    change RefinesLocalSteps (DasRefineMva f) st_mva [(st', 1)]
    apply refines_local_refl
    apply das_refine_mva_stutter hval (hreach (st', 1) (by simp [st'])) hr
    · intro n
      simpa [st', MvaImplWithRbcTro.lift, MvaImplWithRBC.lift, MvaImplWithRbcTro.doTroVote, Das.impl] using
        congrArg Node.validVotes (hsame (st'.1.1) nid rfl n)
    · intro n
      simpa [st', MvaImplWithRbcTro.lift, MvaImplWithRBC.lift, MvaImplWithRbcTro.doTroVote, Das.impl] using
        congrArg Node.proposal (hsame (st'.1.1) nid rfl n)
    · intro n
      simpa [st', MvaImplWithRbcTro.lift, MvaImplWithRBC.lift, MvaImplWithRbcTro.doTroVote, Das.impl] using
        congrArg Node.returned (hsame (st'.1.1) nid rfl n)
    · intro r n v hb hproposal
      change (n, v) ∈ ((st.2.voteAll nid
        ((Das.impl f).troAddValidVote nid ((Das.impl f).node st nid)).2).inst r).proposals
        at hproposal
      rw [(TroState.voteAll_inst _ _ _ r).1] at hproposal
      exact hproposal
    · intro r n v hn hc
      have hnode : (Das.impl f).node st' n = (Das.impl f).node st n := by
        simpa [st', MvaImplWithRbcTro.lift, MvaImplWithRBC.lift,
          MvaImplWithRbcTro.doTroVote, Das.impl] using
          hsame (st'.1.1) nid rfl n
      rw [hnode] at hc
      exact hc
  | @troPropose nid st0 hp hh =>
    let st' := (Das.impl f).doTroPropose nid st
    change RefinesLocalSteps (DasRefineMva f) st_mva [(st', 1)]
    apply refines_local_refl
    apply das_refine_mva_stutter hval (hreach (st', 1) (by simp [st'])) hr
    · intro n
      simpa [st', MvaImplWithRbcTro.lift, MvaImplWithRBC.lift, MvaImplWithRbcTro.doTroPropose, Das.impl] using
        congrArg Node.validVotes (hsame (st'.1.1) nid rfl n)
    · intro n
      simpa [st', MvaImplWithRbcTro.lift, MvaImplWithRBC.lift, MvaImplWithRbcTro.doTroPropose, Das.impl] using
        congrArg Node.proposal (hsame (st'.1.1) nid rfl n)
    · intro n
      simpa [st', MvaImplWithRbcTro.lift, MvaImplWithRBC.lift, MvaImplWithRbcTro.doTroPropose, Das.impl] using
        congrArg Node.returned (hsame (st'.1.1) nid rfl n)
    · intro r n v hb hproposal
      rcases (TroState.proposeAll_inst _ _ _ r).2.2 n v hproposal with hnew | hold
      · obtain ⟨rfl, -⟩ := hnew
        rw [node_is_byz_false] at hh
        rw [hh] at hb
        cases hb
      · exact hold
    · intro r n v hn hc
      have hnode : (Das.impl f).node st' n = (Das.impl f).node st n := by
        simpa [st', MvaImplWithRbcTro.lift, MvaImplWithRBC.lift,
          MvaImplWithRbcTro.doTroPropose, Das.impl] using
          hsame (st'.1.1) nid rfl n
      rw [hnode] at hc
      exact hc
  | @troDeliver nid r core cover out st0 hp hh hcore hcover hpre =>
    let st' := (Das.impl f).doTroDeliver nid r out st
    change RefinesLocalSteps (DasRefineMva f) st_mva [(st', 1)]
    apply refines_local_refl
    apply das_refine_mva_stutter hval (hreach (st', 1) (by simp [st'])) hr
    · intro n
      by_cases hn : n = nid
      · subst n
        have hnode : (Das.impl f).node st' nid =
            ((Das.impl f).node st nid).recvTroOutput r out := by
          simpa [st', MvaImplWithRbcTro.lift, MvaImplWithRBC.lift,
            MvaImplWithRbcTro.doTroDeliver, MvaImpl.updateNode, Das.impl] using
            hset' st.1.1 nid (((Das.impl f).node st nid).recvTroOutput r out)
        rw [hnode]
        rfl
      · simpa [st', MvaImplWithRbcTro.lift, MvaImplWithRBC.lift, MvaImplWithRbcTro.doTroDeliver, MvaImpl.updateNode, Das.impl] using
          congrArg Node.validVotes
            (hset st.1.1 nid (((Das.impl f).node st nid).recvTroOutput r out) n hn)
    · intro n
      by_cases hn : n = nid
      · subst n
        have hnode : (Das.impl f).node st' nid =
            ((Das.impl f).node st nid).recvTroOutput r out := by
          simpa [st', MvaImplWithRbcTro.lift, MvaImplWithRBC.lift,
            MvaImplWithRbcTro.doTroDeliver, MvaImpl.updateNode, Das.impl] using
            hset' st.1.1 nid (((Das.impl f).node st nid).recvTroOutput r out)
        rw [hnode]
        rfl
      · simpa [st', MvaImplWithRbcTro.lift, MvaImplWithRBC.lift, MvaImplWithRbcTro.doTroDeliver, MvaImpl.updateNode, Das.impl] using
          congrArg Node.proposal
            (hset st.1.1 nid (((Das.impl f).node st nid).recvTroOutput r out) n hn)
    · intro n
      by_cases hn : n = nid
      · subst n
        have hnode : (Das.impl f).node st' nid =
            ((Das.impl f).node st nid).recvTroOutput r out := by
          simpa [st', MvaImplWithRbcTro.lift, MvaImplWithRBC.lift,
            MvaImplWithRbcTro.doTroDeliver, MvaImpl.updateNode, Das.impl] using
            hset' st.1.1 nid (((Das.impl f).node st nid).recvTroOutput r out)
        rw [hnode]
        rfl
      · simpa [st', MvaImplWithRbcTro.lift, MvaImplWithRBC.lift, MvaImplWithRbcTro.doTroDeliver, MvaImpl.updateNode, Das.impl] using
          congrArg Node.returned
            (hset st.1.1 nid (((Das.impl f).node st nid).recvTroOutput r out) n hn)
    · intro r' n v hb hproposal
      dsimp [st'] at hproposal
      by_cases hrr : r' = r
      · subst r'
        simpa [st', MvaImplWithRbcTro.lift, MvaImplWithRBC.lift, MvaImplWithRbcTro.doTroDeliver, TroState.inst_update_eq,
          TroInst.deliver] using hproposal
      · simpa [st', MvaImplWithRbcTro.lift, MvaImplWithRBC.lift, MvaImplWithRbcTro.doTroDeliver,
          TroState.inst_update_ne _ _ _ _ hrr] using hproposal
    · intro r' n v hn hc
      by_cases hn' : n = nid
      · subst n
        have hnode : (Das.impl f).node st' nid =
            ((Das.impl f).node st nid).recvTroOutput r out := by
          simpa [st', MvaImplWithRbcTro.lift, MvaImplWithRBC.lift,
            MvaImplWithRbcTro.doTroDeliver, MvaImpl.updateNode, Das.impl] using
            hset' st.1.1 nid (((Das.impl f).node st nid).recvTroOutput r out)
        rw [hnode] at hc
        simpa [Node.recvTroOutput, Node.Final, Node.Sure, Node.decision] using hc
      · have hnode : (Das.impl f).node st' n = (Das.impl f).node st n := by
          simpa [st', MvaImplWithRbcTro.lift, MvaImplWithRBC.lift,
            MvaImplWithRbcTro.doTroDeliver, MvaImpl.updateNode, Das.impl, hn'] using
            hset st.1.1 nid (((Das.impl f).node st nid).recvTroOutput r out) n hn'
        rw [hnode] at hc
        exact hc
  | @troAdversary DT st0 ht =>
    cases ht with
    | inst ht =>
      rename_i r d
      cases ht with
      | det hd =>
        rename_i i'
        cases hd with
        | setCoreCover hpre =>
          rename_i core cover
          simp only [MvaImplWithRbcTro.troAdversaryDist, List.map_singleton] at hprob hreach ⊢
          let st' : (Das.impl f).State :=
            (st.1, st.2.update r ((st.2.inst r).setCoreCover core cover))
          change RefinesLocalSteps (DasRefineMva f) st_mva [(st', 1)]
          apply refines_local_refl
          apply das_refine_mva_stutter hval (hreach (st', 1) (by simp [st'])) hr
          · exact fun _ => rfl
          · exact fun _ => rfl
          · exact fun _ => rfl
          · intro r' n v hb hp
            by_cases hrr : r' = r
            · subst r'
              simpa [st', TroState.inst_update_eq, TroInst.setCoreCover] using hp
            · simpa [st', TroState.inst_update_ne _ _ _ _ hrr] using hp
          · exact fun _ _ _ _ hc => hc
        | shrinkCover hcore hcover hpre =>
          rename_i core oldCover cover
          simp only [MvaImplWithRbcTro.troAdversaryDist, List.map_singleton] at hprob hreach ⊢
          let st' : (Das.impl f).State :=
            (st.1, st.2.update r ((st.2.inst r).setCover cover))
          change RefinesLocalSteps (DasRefineMva f) st_mva [(st', 1)]
          apply refines_local_refl
          apply das_refine_mva_stutter hval (hreach (st', 1) (by simp [st'])) hr
          · exact fun _ => rfl
          · exact fun _ => rfl
          · exact fun _ => rfl
          · intro r' n v hb hp
            by_cases hrr : r' = r
            · subst r'
              simpa [st', TroState.inst_update_eq, TroInst.setCover] using hp
            · simpa [st', TroState.inst_update_ne _ _ _ _ hrr] using hp
          · exact fun _ _ _ _ hc => hc
        | byzPropose hpre hbyz =>
          exact das_refine_tro_byz_propose hr hpre hbyz
      | rank hcover hnid hrank =>
        apply das_refine_l_step_stutter hprob
        intro e he
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        obtain ⟨e1, he1, rfl⟩ := List.mem_map.1 he0
        obtain ⟨rank, hrank', rfl⟩ := List.mem_map.1 he1
        apply das_refine_mva_stutter hval (hreach _ he) hr
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun _ => rfl
        · intro r' n v hb hp
          by_cases hrr : r' = r
          · subst r'
            simpa [TroState.inst_update_eq, TroInst.setRank] using hp
          · simpa [TroState.inst_update_ne _ _ _ _ hrr] using hp
        · exact fun _ _ _ _ hc => hc

end Helpers

section Assembly

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant]
  [ConsensusCommittee] [ConsensusNodeAssump] [AsksConfig]

/-- The Das implementation refines multi-valued agreement. -/
def dasRefinement (f : ℕ) [StandardConfig f]
    (honest_node_2f_plus_1 :
      (participants.filter (nodeAssump · = .honest)).length = 2 * f + 1) :
    @MvaWithRbcTroRefinement _ _ _ _ (Das.troConfig f) (Das.impl f) := by
  letI : ConsensusAssump := standard_assump f honest_node_2f_plus_1
  letI : TroConfig := Das.troConfig f
  exact {
    refine := DasRefineMva f
    refine_init := das_refine_mva_init
    refine_add_valid_vote := by
      intro nid v _st _st_mva _hval _hval_mva hr _hp _hh
      exact das_refine_add_valid_vote hr nid v
    refine_propose := by
      intro nid v _st _st_mva _hval _hval_mva hr _hp hh
      exact das_refine_propose hr nid v ((node_is_byz_false nid).1 hh)
    refine_local := by
      intro _st _st_mva _D hval hval_mva hr hstep
      refine das_refine_l_step (fun hf => ?_) hval hval_mva hr hstep
      have h1 := byzantine_node_f f honest_node_2f_plus_1
      obtain ⟨nid, h2⟩ := List.exists_mem_of_length_pos (h1.symm ▸ hf)
      obtain ⟨h3, h4⟩ := List.mem_filter.1 h2
      exact ⟨nid, h3, (node_is_byz_true nid).2 (by simpa using h4)⟩
    refine_try_return := by
      intro nid v _st _st_mva hval hval_mva hr hp hh hret
      obtain ⟨hvalue, hvote⟩ :=
        das_return_allowed hval hval_mva hr nid v hp hh hret
      exact ⟨hvalue, hvote, das_refine_return hr nid⟩
  }

end Assembly

end Das
