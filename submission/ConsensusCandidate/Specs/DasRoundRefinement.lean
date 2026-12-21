import ConsensusCandidate.Specs.DasRoundSafety
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# One Das et al. round refines the TRO functionality

Port of `refine/DasRound.v`, lines 1--1348 (section `DasRoundRefine`).

Differences from the Rocq development:
* Rocq RBC inputs are typed pairs. Lean uses the successfully decoded `DasRound.rbcValue` view;
  malformed raw bytes therefore do not create typed proposals or ranks.
* Generalized ASKS/RBC identifiers use the empty round tag through `dealId` and `rbcId`.
* Generic Lean ASKS permits reconstruction quorums broader than Rocq's weak quorums. The local
  support that consumes this property uses the explicit `ReconstructionQuorumsAreWeak` premise.
* The rank-sum proof removes the unique revealed dealer with `List.erase`, justified by the
  no-duplicate payload invariant, and proves the cyclic finite-range permutation via `finCycle`.
* Rocq local refinement permits an intermediate target-distribution permutation.
  `TroRefinement.refine_local` uses the TRO-specific `TroRefinesLocalSteps` contract, while generic
  MVA refinement remains ordered through `RefinesLocalSteps'`.
-/

open Semantics Serialize
open scoped Byzantine

namespace DasRound

private theorem rbcValue_broadcast [ConsensusInputConfig] [ConsensusValSerial]
    (st : RbcState) (nid : ℕ) (tag payload : ByteString) (actor : ℕ) :
    rbcValue (st.broadcast (nid, tag) payload) actor =
      if rbcId actor = (nid, tag) then decodeRbcValue payload else rbcValue st actor := by
  unfold rbcValue
  rw [RbcState.valueOf_broadcast]
  split <;> rfl

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [AsksConfig]
  [Byzantine.ConsensusCommittee] [Byzantine.ConsensusNodeAssump]

variable (f : ℕ) [Byzantine.StandardConfig f]

/-- Source configuration used by the round refinement: every ASKS reconstruction quorum is a
Byzantine weak quorum.  Generic Lean ASKS permits broader reconstruction predicates. -/
def ReconstructionQuorumsAreWeak : Prop :=
  ∀ qs, IsReconsQuorum qs → Byzantine.IsWeakQuorum qs

omit [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant]
  [Byzantine.ConsensusNodeAssump] in
/-- The source configuration premise is immediate when the two quorum predicates coincide. -/
theorem reconstructionQuorumsAreWeak_of_iff
    (h : ∀ qs, IsReconsQuorum qs ↔ Byzantine.IsWeakQuorum qs) :
    ReconstructionQuorumsAreWeak :=
  fun qs hqs => (h qs).1 hqs

omit [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [AsksConfig]
  [Byzantine.ConsensusCommittee] [Byzantine.ConsensusNodeAssump] in
/-- Adding a constant modulo a positive bound permutes the canonical finite range. -/
private theorem range_add_mod_perm (n k : ℕ) (hpos : 0 < n) :
    ((List.range n).map fun x => (x + k) % n).Perm (List.range n) := by
  let shift : Fin n := ⟨k % n, Nat.mod_lt _ hpos⟩
  have hp := (finCycle shift).ofFn_comp_perm (fun i : Fin n => i.val)
  rw [List.ofFn_eq_pmap, List.ofFn_eq_pmap] at hp
  simpa [shift, finCycle_apply, Fin.val_add, Nat.add_mod] using hp

/-- Literal state relation of `das_round_refine_tro`. -/
structure DasRoundRefineTro (st : (DasRound.impl f).State) (stTro : TroInst) : Prop where
  valid_vote : ∀ nid v,
    v ∈ (nodeAt f st nid).validVotes ↔ (nid, v) ∈ stTro.validVotes
  proposal_honest : ∀ nid v, Byzantine.nodeAssump nid = .honest →
    ((nodeAt f st nid).proposal = some v ↔ (nid, v) ∈ stTro.proposals)
  proposal_byz : ∀ nid p, Byzantine.nodeAssump nid = .byzantine →
    rbcValue st.rbc nid = some p → (nid, p.1) ∈ stTro.proposals
  proposal_byz' : ∀ nid v, Byzantine.nodeAssump nid = .byzantine →
    (nid, v) ∈ stTro.proposals → rbcValue st.rbc nid ≠ none
  core_cover_exist : stTro.core ≠ none ↔ st.icg.core ≠ none ∧ st.icg.cover ≠ none
  core : ∀ core coreTro, st.icg.core = some core → stTro.core = some coreTro →
    core = coreTro.map Prod.fst
  cover : ∀ cover coverTro, st.icg.cover = some cover → stTro.cover = some coverTro →
    cover = coverTro.map Prod.fst
  rank : ∀ nid v deals cover,
    st.icg.cover = some cover → nid ∈ cover → rbcValue st.rbc nid = some (v, deals) →
    deals.Forall (fun dealer =>
      st.asks.evalOf (dealId dealer, encodeNat nid) ≠ none) →
    stTro.ranks.lookup nid = some
      ((deals.map fun dealer =>
        (st.asks.evalOf (dealId dealer, encodeNat nid)).getD 0).sum % asksIntMax)
  rank_asks : ∀ nid, stTro.ranks.lookup nid ≠ none →
    rbcValue st.rbc nid ≠ none ∧
      ∀ v deals, rbcValue st.rbc nid = some (v, deals) →
        deals.Forall fun dealer =>
          st.asks.evalOf (dealId dealer, encodeNat nid) ≠ none
  returned : ∀ nid,
    (nodeAt f st nid).returned = true ↔ stTro.outputs.lookup nid ≠ none

theorem das_round_refine_tro_returned' {st : (DasRound.impl f).State} {stTro : TroInst}
    (h : DasRoundRefineTro f st stTro) (nid : ℕ) :
    (nodeAt f st nid).returned = false ↔ stTro.outputs.lookup nid = none := by
  constructor
  · intro hfalse
    cases hout : stTro.outputs.lookup nid with
    | none => rfl
    | some out =>
      have htrue := (h.returned nid).2 (by simp [hout])
      simp [hfalse] at htrue
  · intro hnone
    cases hret : (nodeAt f st nid).returned with
    | false => rfl
    | true =>
      have hsome := (h.returned nid).1 hret
      simp [hnone] at hsome

theorem honest_rbc_input_encoded {st : (DasRound.impl f).State}
    (hval : (DasRound.impl f).sem.ValidState st) :
    ∀ nid payload, Byzantine.nodeAssump nid = .honest →
      st.rbc.valueOf (rbcId nid) = some payload →
      ∃ p, payload = encodeRbcValue p := by
  induction hval with
  | init =>
    intro nid payload _ hinput
    change RbcState.init.valueOf (rbcId nid) = some payload at hinput
    simp [RbcState.init, RbcState.valueOf, Finmap.lookup_empty] at hinput
  | @step s0 s1 hv hstep ih =>
    intro nid payload hhonest hinput
    have liftOld (hold : s0.rbc.valueOf (rbcId nid) = some payload) :
        ∃ p, payload = encodeRbcValue p := ih nid payload hhonest hold
    cases hstep with
    | addValidVote | propose | deliver => exact liftOld hinput
    | @ofLocal _ _ result h he =>
      cases h with
      | @rbcBroadcast actor =>
        rw [List.mem_singleton.1 he] at hinput
        change
          (s0.rbc.broadcastAll actor
            (match (nodeAt f s0 actor).proposal with
            | none => []
            | some value =>
              let deals := (nodeAt f s0 actor).dealSet.dedup
              if Byzantine.IsWeakQuorum deals then
                [([], encodeRbcValue (value, deals))]
              else [])).valueOf (rbcId nid) = some payload at hinput
        cases hproposal : (nodeAt f s0 actor).proposal with
        | none =>
          simp [hproposal, RbcState.broadcastAll] at hinput
          exact liftOld hinput
        | some value =>
          let deals := (nodeAt f s0 actor).dealSet.dedup
          by_cases hquorum : Byzantine.IsWeakQuorum deals
          · simp only [hproposal] at hinput
            rw [ite_eq_left hquorum] at hinput
            simp only [RbcState.broadcastAll, List.foldl_cons, List.foldl_nil] at hinput
            by_cases hpre :
                (actor, (actor, ([] : ByteString))) ∈ s0.rbc.activations ∧
                  s0.rbc.valueOf (actor, []) = none
            · rw [ite_eq_left hpre, RbcState.valueOf_broadcast] at hinput
              by_cases hid : rbcId nid = (actor, [])
              · rw [ite_eq_left hid] at hinput
                exact ⟨(value, deals), Option.some.inj hinput |>.symm⟩
              · rw [ite_eq_right hid] at hinput
                exact liftOld hinput
            · rw [ite_eq_right hpre] at hinput
              exact liftOld hinput
          · simp only [hproposal] at hinput
            rw [ite_eq_right hquorum] at hinput
            simpa [RbcState.broadcastAll] using liftOld hinput
      | rbcAdversary h =>
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        cases h with
        | @broadcastByz actor tag value _ _ hbyz =>
          rename_i hnone
          rw [List.mem_singleton.1 he0] at hinput
          rw [RbcState.valueOf_broadcast] at hinput
          by_cases hid : rbcId nid = (actor, tag)
          · rw [ite_eq_left hid] at hinput
            have hnid : nid = actor := congrArg Prod.fst hid
            subst nid
            rw [Byzantine.node_is_byz_true, hhonest] at hbyz
            contradiction
          · rw [ite_eq_right hid] at hinput
            exact liftOld hinput
      | @rbcActivate actor =>
        rw [List.mem_singleton.1 he] at hinput
        change (s0.rbc.activateAll actor _).valueOf (rbcId nid) = some payload at hinput
        rw [RbcState.valueOf, RbcState.inputs_activateAll, ← RbcState.valueOf] at hinput
        exact liftOld hinput
      | localStep | asksActivate | asksDeal | asksReconstruct | asksCallEval | asksDelivDeal |
          asksDelivEval | rbcDeliver | icgVote | icgOutput =>
        rw [List.mem_singleton.1 he] at hinput
        exact liftOld hinput
      | asksAdversary h =>
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        exact liftOld hinput
      | icgAdversary h =>
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        exact liftOld hinput

private theorem honest_rbc_value_proposal {st : (DasRound.impl f).State}
    (hval : (DasRound.impl f).sem.ValidState st) {nid : ℕ}
    {p : ConsensusVal × List ℕ} (hhonest : Byzantine.nodeAssump nid = .honest)
    (hvalue : rbcValue st.rbc nid = some p) :
    (nodeAt f st nid).proposal = some p.1 := by
  obtain ⟨payload, hraw, hdecode⟩ := rbcValue_eq_some.1 hvalue
  obtain ⟨q, rfl⟩ := honest_rbc_input_encoded f hval nid payload hhonest hraw
  have hpq : q = p := by
    simpa only [decodeRbcValue_encodeRbcValue, Option.some.injEq] using hdecode
  subst q
  exact (das_round_rbc_input_inv f hval nid p hhonest hraw).1

theorem das_round_refine_tro_proposal {st : (DasRound.impl f).State} {stTro : TroInst}
    (hval : (DasRound.impl f).sem.ValidState st)
    (hrel : DasRoundRefineTro f st stTro) {nid : ℕ}
    {p : ConsensusVal × List ℕ} (hvalue : rbcValue st.rbc nid = some p) :
    (nid, p.1) ∈ stTro.proposals := by
  cases hnode : Byzantine.nodeAssump nid with
  | honest =>
    exact (hrel.proposal_honest nid p.1 hnode).1
      (honest_rbc_value_proposal f hval hnode hvalue)
  | byzantine => exact hrel.proposal_byz nid p hnode hvalue

/-- A proposer present in a valid ICG cover already has a successfully decoded RBC value. -/
private theorem rbcValue_exists_of_icg_cover {st : (DasRound.impl f).State}
    (hval : (DasRound.impl f).sem.ValidState st) {cover : List ℕ}
    (hcover : st.icg.cover = some cover) {proposer : ℕ} (hproposer : proposer ∈ cover) :
    ∃ p, rbcValue st.rbc proposer = some p := by
  have hicg := (DasRound.impl f).icg_valid_of_valid hval
  have hvote := icg_vote_incl_cover hicg cover hcover hproposer
  obtain ⟨vote, hvote, hvoteProposer⟩ := List.mem_map.1 hvote
  obtain ⟨voter, proposer'⟩ := vote
  change proposer' = proposer at hvoteProposer
  subst proposer'
  obtain ⟨_, hvoterHonest, _⟩ := icg_vote_valid hicg voter proposer hvote
  have hinv := das_round_icg_vote_inv f hval voter proposer hvoterHonest hvote
  cases houtput : (nodeAt f st voter).rbcOutputs.lookup proposer with
  | none => simp [houtput] at hinv
  | some p =>
    exact ⟨p, das_round_node_rbc_output_set_correct f hval voter proposer p houtput⟩

/-- Every dealer named by a covered proposer's typed RBC payload was already dealt in ASKS. -/
private theorem asks_deal_mem_of_cover_rbc {st : (DasRound.impl f).State}
    (hval : (DasRound.impl f).sem.ValidState st) {cover : List ℕ}
    (hcover : st.icg.cover = some cover) {proposer : ℕ} (hproposer : proposer ∈ cover)
    {value : ConsensusVal} {deals : List ℕ}
    (hrbc : rbcValue st.rbc proposer = some (value, deals))
    {dealer : ℕ} (hdealer : dealer ∈ deals) : dealId dealer ∈ st.asks.deals := by
  have hicg := (DasRound.impl f).icg_valid_of_valid hval
  have hvoteMapped := icg_vote_incl_cover hicg cover hcover hproposer
  obtain ⟨⟨voter, proposer'⟩, hvote, hproposer'⟩ := List.mem_map.1 hvoteMapped
  change proposer' = proposer at hproposer'
  subst proposer'
  obtain ⟨_, hvoterHonest, _⟩ := icg_vote_valid hicg voter proposer hvote
  have hinv := das_round_icg_vote_inv f hval voter proposer hvoterHonest hvote
  cases houtput : (nodeAt f st voter).rbcOutputs.lookup proposer with
  | none => simp [houtput] at hinv
  | some p =>
    simp [houtput] at hinv
    have hp := das_round_node_rbc_output_set_correct f hval voter proposer p houtput
    have hpEq : p = (value, deals) := Option.some.inj (hp.symm.trans hrbc)
    subst p
    have hdealerSet : dealer ∈ (nodeAt f st voter).dealSet := hinv.2.2.2 hdealer
    have hdelivered := (das_round_node_asks_deal_set_correct f hval voter dealer).1 hdealerSet
    exact (asks_deliv_deal_valid ((DasRound.impl f).asks_valid_of_valid hval)
      voter (dealId dealer) hdelivered).2.2

/-- ICG-voted proposer indices lift to concrete proposals of the target TRO state. -/
private theorem lift_icg_indices_to_tro_proposals
    {st : (DasRound.impl f).State} {stTro : TroInst}
    (hval : (DasRound.impl f).sem.ValidState st)
    (hrel : DasRoundRefineTro f st stTro) {indices : List ℕ}
    (hvotes : indices ⊆ st.icg.validVotes.map Prod.snd) :
    ∃ proposals : List (ℕ × ConsensusVal),
      proposals ⊆ stTro.proposals ∧ indices = proposals.map Prod.fst := by
  induction indices with
  | nil => exact ⟨[], (fun _ h => nomatch h), rfl⟩
  | cons proposer indices ih =>
    have hvoteMapped := hvotes (List.mem_cons_self)
    obtain ⟨⟨voter, proposer'⟩, hvote, hproposer⟩ := List.mem_map.1 hvoteMapped
    change proposer' = proposer at hproposer
    subst proposer'
    have hicg := (DasRound.impl f).icg_valid_of_valid hval
    obtain ⟨_, hvoterHonest, _⟩ := icg_vote_valid hicg voter proposer hvote
    have hinv := das_round_icg_vote_inv f hval voter proposer hvoterHonest hvote
    cases houtput : (nodeAt f st voter).rbcOutputs.lookup proposer with
    | none => simp [houtput] at hinv
    | some p =>
      have hrbc := das_round_node_rbc_output_set_correct f hval voter proposer p houtput
      have hproposal := das_round_refine_tro_proposal f hval hrel hrbc
      obtain ⟨rest, hrestSubset, hrestMap⟩ :=
        ih (fun x hx => hvotes (List.mem_cons_of_mem proposer hx))
      refine ⟨(proposer, p.1) :: rest, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · exact hproposal
        · exact hrestSubset hq
      · simp [hrestMap]

theorem das_round_refine_init :
    DasRoundRefineTro f (DasRound.impl f).init TroInst.init := by
  have hnode (nid : ℕ) : nodeAt f (DasRound.impl f).init nid = Node.init := by
    change (Finmap.lookup nid (∅ : Finmap fun _ : ℕ => Node)).getD Node.init = Node.init
    rw [Finmap.lookup_empty]
    rfl
  constructor
  · intro nid v
    rw [hnode]
    simp [Node.init, TroInst.init]
  · intro nid v _
    rw [hnode]
    simp [Node.init, TroInst.init]
  · simp [TroImpl.init, DasRound.impl, TroInst.init, RbcState.init,
      RbcState.valueOf, rbcValue, Finmap.lookup_empty]
  · simp [TroImpl.init, DasRound.impl, TroInst.init, RbcState.init,
      RbcState.valueOf, rbcValue, Finmap.lookup_empty]
  · simp [TroImpl.init, DasRound.impl, TroInst.init, IcgInst.init]
  · simp [TroImpl.init, DasRound.impl, TroInst.init, IcgInst.init]
  · simp [TroImpl.init, DasRound.impl, TroInst.init, IcgInst.init]
  · simp [TroImpl.init, DasRound.impl, TroInst.init, IcgInst.init]
  · simp [TroImpl.init, DasRound.impl, TroInst.init, RbcState.init,
      RbcState.valueOf, rbcValue, Finmap.lookup_empty]
  · intro nid
    rw [hnode]
    simp [Node.init, TroInst.init]

theorem das_round_refine_add_valid_vote {nid : ℕ} {v : ConsensusVal}
    {st : (DasRound.impl f).State} {stTro : TroInst}
    (_hval : (DasRound.impl f).sem.ValidState st)
    (_hvalTro : (@troInstSem _ _ _ (Das.troConfig f)).ValidState stTro)
    (hrel : DasRoundRefineTro f st stTro)
    (_hpart : nid ∈ participants) (_hhonest : nodeIsByz nid = false) :
    DasRoundRefineTro f ((DasRound.impl f).doAddValidVote nid v st)
      (stTro.addValidVote nid v) := by
  constructor
  · intro actor value
    by_cases hactor : actor = nid
    · subst actor
      simp [Node.addValidVote, TroInst.addValidVote, hrel.valid_vote]
    · simp [hactor, TroInst.addValidVote, hrel.valid_vote]
  · intro actor value hhonest
    by_cases hactor : actor = nid
    · subst actor
      rw [nodeAt_doAddValidVote, ite_eq_left rfl]
      change (nodeAt f st nid).proposal = some value ↔ (nid, value) ∈ stTro.proposals
      exact hrel.proposal_honest nid value hhonest
    · simpa [hactor, Node.addValidVote, TroInst.addValidVote] using
        hrel.proposal_honest actor value hhonest
  · intro actor p hhonest hp
    exact hrel.proposal_byz actor p hhonest hp
  · intro actor value hhonest hp
    exact hrel.proposal_byz' actor value hhonest (by
      simpa [TroInst.addValidVote] using hp)
  · exact hrel.core_cover_exist
  · exact hrel.core
  · exact hrel.cover
  · exact hrel.rank
  · exact hrel.rank_asks
  · intro actor
    by_cases hactor : actor = nid <;>
      simpa [hactor, Node.addValidVote, TroInst.addValidVote] using hrel.returned actor

theorem das_round_propose_pre_iff {nid : ℕ} {st : (DasRound.impl f).State}
    {stTro : TroInst}
    (_hval : (DasRound.impl f).sem.ValidState st)
    (_hvalTro : (@troInstSem _ _ _ (Das.troConfig f)).ValidState stTro)
    (hrel : DasRoundRefineTro f st stTro)
    (hpart : nid ∈ participants) (hhonest : nodeIsByz nid = false) :
    (DasRound.impl f).hasProposed nid (nodeAt f st nid) = false ↔
      TroInst.ProposePre nid stTro := by
  have hnode : Byzantine.nodeAssump nid = .honest :=
    (Byzantine.node_is_byz_false nid).1 hhonest
  change (nodeAt f st nid).proposal.isSome = false ↔ _
  constructor
  · intro hnone
    refine ⟨hpart, ?_⟩
    intro hmem
    obtain ⟨⟨actor, value⟩, hproposal, hactor⟩ := List.mem_map.1 hmem
    simp only at hactor
    subst actor
    have hp := (hrel.proposal_honest nid value hnode).2 hproposal
    rw [hp] at hnone
    simp at hnone
  · rintro ⟨_, hnotmem⟩
    cases hp : (nodeAt f st nid).proposal with
    | none => rfl
    | some value =>
      have hproposal := (hrel.proposal_honest nid value hnode).1 hp
      exact absurd (List.mem_map_of_mem (f := Prod.fst) hproposal) hnotmem

theorem das_round_refine_propose {nid : ℕ} {v : ConsensusVal}
    {st : (DasRound.impl f).State} {stTro : TroInst}
    (_hval : (DasRound.impl f).sem.ValidState st)
    (_hvalTro : (@troInstSem _ _ _ (Das.troConfig f)).ValidState stTro)
    (hrel : DasRoundRefineTro f st stTro)
    (_hpart : nid ∈ participants) (hhonest : nodeIsByz nid = false)
    (hpre : (DasRound.impl f).hasProposed nid (nodeAt f st nid) = false) :
    DasRoundRefineTro f ((DasRound.impl f).doPropose nid v st)
      (stTro.propose nid v) := by
  have hnid : Byzantine.nodeAssump nid = .honest :=
    (Byzantine.node_is_byz_false nid).1 hhonest
  have hnone : (nodeAt f st nid).proposal = none := by
    change (nodeAt f st nid).proposal.isSome = false at hpre
    cases hp : (nodeAt f st nid).proposal with
    | none => rfl
    | some value => simp [hp] at hpre
  constructor
  · intro actor value
    by_cases hactor : actor = nid <;>
      simpa [hactor, Node.propose, TroInst.propose] using hrel.valid_vote actor value
  · intro actor value hactorHonest
    by_cases hactor : actor = nid
    · subst actor
      constructor
      · intro hp
        rw [nodeAt_doPropose, ite_eq_left rfl] at hp
        have : v = value := by simpa [Node.propose] using Option.some.inj hp
        subst value
        simp [TroInst.propose]
      · intro hp
        rcases (by simpa [TroInst.propose] using hp) with hp | hp
        · rcases hp with ⟨_, rfl⟩
          rw [nodeAt_doPropose, ite_eq_left rfl]
          rfl
        · have hold := (hrel.proposal_honest nid value hnid).2 hp
          rw [hnone] at hold
          contradiction
    · constructor
      · intro hp
        have hold : (actor, value) ∈ stTro.proposals :=
          (hrel.proposal_honest actor value hactorHonest).1 (by
            simpa [hactor, Node.propose] using hp)
        exact List.mem_cons_of_mem _ hold
      · intro hp
        rcases (by simpa [TroInst.propose] using hp) with hp | hp
        · exact absurd hp.1 hactor
        · simpa [hactor, Node.propose] using
            (hrel.proposal_honest actor value hactorHonest).2 hp
  · intro actor p hactorByz hp
    exact List.mem_cons_of_mem _ (hrel.proposal_byz actor p hactorByz hp)
  · intro actor value hactorByz hp
    rcases (by simpa [TroInst.propose] using hp) with hp | hp
    · have : actor = nid := hp.1
      subst actor
      rw [hnid] at hactorByz
      contradiction
    · exact hrel.proposal_byz' actor value hactorByz hp
  · exact hrel.core_cover_exist
  · exact hrel.core
  · exact hrel.cover
  · exact hrel.rank
  · exact hrel.rank_asks
  · intro actor
    by_cases hactor : actor = nid <;>
      simpa [hactor, Node.propose, TroInst.propose] using hrel.returned actor

theorem das_round_deliver_allowed {nid : ℕ} {out : TroOutput}
    {st : (DasRound.impl f).State} {stTro : TroInst}
    (hval : (DasRound.impl f).sem.ValidState st)
    (hvalTro : (@troInstSem _ _ _ (Das.troConfig f)).ValidState stTro)
    (hrel : DasRoundRefineTro f st stTro)
    (_hpart : nid ∈ participants) (_hhonest : nodeIsByz nid = false)
    (htry : (DasRound.impl f).tryDeliver nid (nodeAt f st nid) = some out) :
    ∃ core cover, stTro.core = some core ∧ stTro.cover = some cover ∧
      TroInst.DeliverPre nid out core cover stTro := by
  have hguard : (nodeAt f st nid).ReturnPre ∧ (nodeAt f st nid).returned = false := by
    change
      (if (nodeAt f st nid).returned = false ∧ (nodeAt f st nid).ReturnPre then
        (nodeAt f st nid).deliverResult else none) = some out at htry
    by_cases h : (nodeAt f st nid).returned = false ∧ (nodeAt f st nid).ReturnPre
    · exact h.symm
    · simp [h] at htry
  have hresult : (nodeAt f st nid).deliverResult = some out := by
    change
      (if (nodeAt f st nid).returned = false ∧ (nodeAt f st nid).ReturnPre then
        (nodeAt f st nid).deliverResult else none) = some out at htry
    simpa [hguard] using htry
  cases hicg : (nodeAt f st nid).icgOutput with
  | none => simp [Node.ReturnPre, hicg] at hguard
  | some icgOut =>
    have hitems : icgOut.Forall (nodeAt f st nid).ReturnItem := by
      simpa [Node.ReturnPre, hicg] using hguard.1
    have hout : out = icgOut.filterMap (fun proposer =>
        ((nodeAt f st nid).rbcOutputs.lookup proposer).map fun p =>
          (proposer, p.1, (nodeAt f st nid).rankOf proposer p.2)) := by
      have h := hresult
      simp [Node.deliverResult, hicg] at h
      exact h.symm
    subst out
    have hicgOut : st.icg.outputs.lookup nid = some icgOut := by
      simpa [hicg] using (das_round_node_icg_output_correct f hval nid).symm
    have hvalIcg := (DasRound.impl f).icg_valid_of_valid hval
    have hcoreNe := icg_output_has_core hvalIcg nid (by simp [hicgOut])
    have hcoverNe := icg_output_has_cover hvalIcg nid (by simp [hicgOut])
    obtain ⟨coreIds, hcore⟩ := Option.ne_none_iff_exists'.1 hcoreNe
    obtain ⟨coverIds, hcover⟩ := Option.ne_none_iff_exists'.1 hcoverNe
    have htroCoreNe : stTro.core ≠ none :=
      hrel.core_cover_exist.2 ⟨by simp [hcore], by simp [hcover]⟩
    have htroCoverNe : stTro.cover ≠ none := by
      intro hnone
      exact htroCoreNe
        ((@tro_core_none_cover_none _ _ _ (Das.troConfig f) stTro hvalTro).2 hnone)
    obtain ⟨core, htroCore⟩ := Option.ne_none_iff_exists'.1 htroCoreNe
    obtain ⟨cover, htroCover⟩ := Option.ne_none_iff_exists'.1 htroCoverNe
    have hcoreMap : coreIds = core.map Prod.fst :=
      hrel.core coreIds core hcore htroCore
    have hcoverMap : coverIds = cover.map Prod.fst :=
      hrel.cover coverIds cover hcover htroCover
    have hcoreIncl : coreIds ⊆ icgOut :=
      icg_output_incl_core hvalIcg nid icgOut coreIds hicgOut hcore
    have houtIncl : icgOut ⊆ coverIds :=
      icg_cover_incl_output hvalIcg nid icgOut coverIds hicgOut hcover
    have hitem {proposer : ℕ} (hp : proposer ∈ icgOut) :
        ∃ value deals,
          (nodeAt f st nid).rbcOutputs.lookup proposer = some (value, deals) ∧
          value ∈ (nodeAt f st nid).validVotes ∧
          deals.Forall (fun dealer =>
            (nodeAt f st nid).evalSet.lookup (dealer, proposer) ≠ none) := by
      have hi := List.forall_iff_forall_mem.1 hitems proposer hp
      cases hrbc : (nodeAt f st nid).rbcOutputs.lookup proposer with
      | none => simp [Node.ReturnItem, hrbc] at hi
      | some p =>
        obtain ⟨value, deals⟩ := p
        refine ⟨value, deals, ?_, ?_⟩
        · rfl
        · simpa [Node.ReturnItem, hrbc] using hi
    have hrbcValue {proposer : ℕ} {value : ConsensusVal} {deals : List ℕ}
        (hrbc : (nodeAt f st nid).rbcOutputs.lookup proposer = some (value, deals)) :
        rbcValue st.rbc proposer = some (value, deals) :=
      das_round_node_rbc_output_set_correct f hval nid proposer (value, deals) hrbc
    refine ⟨core, cover, htroCore, htroCover, ?_⟩
    constructor
    · exact (das_round_refine_tro_returned' f hrel nid).1 hguard.2
    constructor
    · intro entry hentry
      obtain ⟨proposer, value⟩ := entry
      have hpCore : proposer ∈ coreIds := by
        rw [hcoreMap]
        exact List.mem_map_of_mem (f := Prod.fst) hentry
      have hpOut := hcoreIncl hpCore
      obtain ⟨rbcValue', deals, hrbc, _, _⟩ := hitem hpOut
      have htyped := hrbcValue hrbc
      have hproposal := das_round_refine_tro_proposal f hval hrel htyped
      have hcoreProposal : (proposer, value) ∈ stTro.proposals := by
        apply @tro_proposal_incl_cover _ _ _ (Das.troConfig f) stTro hvalTro cover htroCover
        apply @tro_cover_incl_core _ _ _ (Das.troConfig f) stTro hvalTro
          core cover htroCore htroCover
        exact hentry
      have heq : rbcValue' = value :=
        @tro_propose_uniq _ _ _ (Das.troConfig f) stTro hvalTro
          proposer rbcValue' value hproposal hcoreProposal
      subst rbcValue'
      refine List.mem_map.2 ⟨
        (proposer, value, (nodeAt f st nid).rankOf proposer deals), ?_, rfl⟩
      exact List.mem_filterMap.2 ⟨proposer, hpOut, by simp [hrbc]⟩
    constructor
    · intro entry hentry
      obtain ⟨outputEntry, houtputEntry, rfl⟩ := List.mem_map.1 hentry
      obtain ⟨proposer, hpOut, hlookup⟩ := List.mem_filterMap.1 houtputEntry
      cases hrbc : (nodeAt f st nid).rbcOutputs.lookup proposer with
      | none => simp [hrbc] at hlookup
      | some p =>
        obtain ⟨value, deals⟩ := p
        simp [hrbc] at hlookup
        subst outputEntry
        have hpCover := houtIncl hpOut
        rw [hcoverMap] at hpCover
        obtain ⟨⟨proposer', value'⟩, hcoverEntry, hproposer⟩ := List.mem_map.1 hpCover
        simp only at hproposer
        subst proposer'
        have htyped := hrbcValue hrbc
        have hproposal := das_round_refine_tro_proposal f hval hrel htyped
        have hcoverProposal :=
          @tro_proposal_incl_cover _ _ _ (Das.troConfig f) stTro hvalTro
            cover htroCover (proposer, value') hcoverEntry
        have heq : value = value' :=
          @tro_propose_uniq _ _ _ (Das.troConfig f) stTro hvalTro
            proposer value value' hproposal hcoverProposal
        subst value'
        exact hcoverEntry
    constructor
    · intro outputEntry houtputEntry
      obtain ⟨proposer, hpOut, hlookup⟩ := List.mem_filterMap.1 houtputEntry
      cases hrbc : (nodeAt f st nid).rbcOutputs.lookup proposer with
      | none => simp [hrbc] at hlookup
      | some p =>
        obtain ⟨value, deals⟩ := p
        simp [hrbc] at hlookup
        subst outputEntry
        obtain ⟨value', deals', hrbc', hvote, _⟩ := hitem hpOut
        have hpEq : (value, deals) = (value', deals') :=
          Option.some.inj (hrbc.symm.trans hrbc')
        cases hpEq
        exact (hrel.valid_vote nid value).1 hvote
    · intro outputEntry houtputEntry
      obtain ⟨proposer, hpOut, hlookup⟩ := List.mem_filterMap.1 houtputEntry
      cases hrbc : (nodeAt f st nid).rbcOutputs.lookup proposer with
      | none => simp [hrbc] at hlookup
      | some p =>
        obtain ⟨value, deals⟩ := p
        simp [hrbc] at hlookup
        subst outputEntry
        obtain ⟨value', deals', hrbc', _, hevals⟩ := hitem hpOut
        have hpEq : (value, deals) = (value', deals') :=
          Option.some.inj (hrbc.symm.trans hrbc')
        cases hpEq
        have htyped := hrbcValue hrbc
        have hpCover : proposer ∈ coverIds := houtIncl hpOut
        have hevalsAsks : deals.Forall (fun dealer =>
            st.asks.evalOf (dealId dealer, encodeNat proposer) ≠ none) := by
          rw [List.forall_iff_forall_mem]
          intro dealer hdealer
          have hlocal := List.forall_iff_forall_mem.1 hevals dealer hdealer
          cases heval : (nodeAt f st nid).evalSet.lookup (dealer, proposer) with
          | none => exact (hlocal heval).elim
          | some eval =>
            rw [das_round_node_asks_eval_set_correct f hval nid dealer proposer eval heval]
            simp
        have hrank := hrel.rank proposer value deals coverIds hcover hpCover htyped hevalsAsks
        have hrankEq : (nodeAt f st nid).rankOf proposer deals =
            ((deals.map fun dealer =>
              (st.asks.evalOf (dealId dealer, encodeNat proposer)).getD 0).sum % asksIntMax) := by
          have hsum : ∀ xs : List ℕ,
              xs.Forall (fun dealer =>
                (nodeAt f st nid).evalSet.lookup (dealer, proposer) ≠ none) →
              (xs.map fun dealer =>
                ((nodeAt f st nid).evalSet.lookup (dealer, proposer)).getD 0).sum =
              (xs.map fun dealer =>
                (st.asks.evalOf (dealId dealer, encodeNat proposer)).getD 0).sum := by
            intro xs
            induction xs with
            | nil => intro _; rfl
            | cons dealer dealers ih =>
              intro hxs
              have hdealer := List.forall_iff_forall_mem.1 hxs dealer (by simp)
              have hdealers : dealers.Forall (fun d =>
                  (nodeAt f st nid).evalSet.lookup (d, proposer) ≠ none) := by
                rw [List.forall_iff_forall_mem]
                intro d hd
                exact List.forall_iff_forall_mem.1 hxs d (by simp [hd])
              simp only [List.map_cons, List.sum_cons]
              rw [ih hdealers]
              cases heval : (nodeAt f st nid).evalSet.lookup (dealer, proposer) with
              | none => exact (hdealer heval).elim
              | some eval =>
                rw [das_round_node_asks_eval_set_correct f hval nid dealer proposer eval heval]
          unfold Node.rankOf
          congr 1
          exact hsum deals hevals
        simpa [hrankEq] using hrank

theorem das_round_refine_deliver {nid : ℕ} {out : TroOutput}
    {st : (DasRound.impl f).State} {stTro : TroInst}
    (_hval : (DasRound.impl f).sem.ValidState st)
    (_hvalTro : (@troInstSem _ _ _ (Das.troConfig f)).ValidState stTro)
    (hrel : DasRoundRefineTro f st stTro)
    (_hpart : nid ∈ participants) (_hhonest : nodeIsByz nid = false)
    (_htry : (DasRound.impl f).tryDeliver nid (nodeAt f st nid) = some out) :
    DasRoundRefineTro f ((DasRound.impl f).doDeliver nid st)
      (stTro.deliver nid out) := by
  constructor
  · intro actor value
    by_cases hactor : actor = nid <;>
      simpa [hactor, Node.markReturned, TroInst.deliver] using hrel.valid_vote actor value
  · intro actor value hhonest
    by_cases hactor : actor = nid <;>
      simpa [hactor, Node.markReturned, TroInst.deliver] using
        hrel.proposal_honest actor value hhonest
  · intro actor p hbyz hp
    exact hrel.proposal_byz actor p hbyz hp
  · intro actor value hbyz hp
    exact hrel.proposal_byz' actor value hbyz (by simpa [TroInst.deliver] using hp)
  · change stTro.core ≠ none ↔ st.icg.core ≠ none ∧ st.icg.cover ≠ none
    exact hrel.core_cover_exist
  · change ∀ core coreTro, st.icg.core = some core → stTro.core = some coreTro →
      core = coreTro.map Prod.fst
    exact hrel.core
  · change ∀ cover coverTro, st.icg.cover = some cover → stTro.cover = some coverTro →
      cover = coverTro.map Prod.fst
    exact hrel.cover
  · change ∀ actor value deals cover,
      st.icg.cover = some cover → actor ∈ cover →
      rbcValue st.rbc actor = some (value, deals) →
      deals.Forall (fun dealer =>
        st.asks.evalOf (dealId dealer, encodeNat actor) ≠ none) →
      stTro.ranks.lookup actor = some
        ((deals.map fun dealer =>
          (st.asks.evalOf (dealId dealer, encodeNat actor)).getD 0).sum % asksIntMax)
    exact hrel.rank
  · change ∀ actor, stTro.ranks.lookup actor ≠ none →
      rbcValue st.rbc actor ≠ none ∧
        ∀ value deals, rbcValue st.rbc actor = some (value, deals) →
          deals.Forall fun dealer =>
            st.asks.evalOf (dealId dealer, encodeNat actor) ≠ none
    exact hrel.rank_asks
  · intro actor
    by_cases hactor : actor = nid
    · subst actor
      rw [nodeAt_doDeliver, ite_eq_left rfl, TroInst.outputs_deliver, ite_eq_left rfl]
      simp [Node.markReturned]
    · rw [nodeAt_doDeliver, ite_eq_right hactor, TroInst.outputs_deliver,
        ite_eq_right hactor]
      exact hrel.returned actor

/-- The three node-local fields observed by `DasRoundRefineTro`. -/
private def refineNodeView (s : Node) := (s.validVotes, s.proposal, s.returned)

/-- The refinement relation depends only on these implementation-state views. -/
private theorem das_round_refine_tro_of_relation_views
    {st st' : (DasRound.impl f).State} {stTro : TroInst}
    (hrel : DasRoundRefineTro f st stTro)
    (hnode : ∀ actor, refineNodeView (nodeAt f st' actor) =
      refineNodeView (nodeAt f st actor))
    (hasks : ∀ e, st'.asks.evalOf e = st.asks.evalOf e)
    (hrbc : ∀ actor, rbcValue st'.rbc actor = rbcValue st.rbc actor)
    (hcore : st'.icg.core = st.icg.core) (hcover : st'.icg.cover = st.icg.cover) :
    DasRoundRefineTro f st' stTro := by
  have hvotes (actor : ℕ) : (nodeAt f st' actor).validVotes =
      (nodeAt f st actor).validVotes := by
    exact congrArg Prod.fst (hnode actor)
  have hproposal (actor : ℕ) : (nodeAt f st' actor).proposal =
      (nodeAt f st actor).proposal := by
    exact congrArg (fun x => x.2.1) (hnode actor)
  have hreturned (actor : ℕ) : (nodeAt f st' actor).returned =
      (nodeAt f st actor).returned := by
    exact congrArg (fun x => x.2.2) (hnode actor)
  constructor
  · simpa only [hvotes] using hrel.valid_vote
  · simpa only [hproposal] using hrel.proposal_honest
  · simpa only [hrbc] using hrel.proposal_byz
  · simpa only [hrbc] using hrel.proposal_byz'
  · simpa only [hcore, hcover] using hrel.core_cover_exist
  · simpa only [hcore] using hrel.core
  · simpa only [hcover] using hrel.cover
  · simpa only [hcover, hrbc, hasks] using hrel.rank
  · simpa only [hrbc, hasks] using hrel.rank_asks
  · simpa only [hreturned] using hrel.returned

/-- Whole-node equality is a convenient sufficient condition for relation-view preservation. -/
private theorem das_round_refine_tro_of_views
    {st st' : (DasRound.impl f).State} {stTro : TroInst}
    (hrel : DasRoundRefineTro f st stTro)
    (hnode : ∀ actor, nodeAt f st' actor = nodeAt f st actor)
    (hasks : ∀ e, st'.asks.evalOf e = st.asks.evalOf e)
    (hrbc : ∀ actor, rbcValue st'.rbc actor = rbcValue st.rbc actor)
    (hcore : st'.icg.core = st.icg.core) (hcover : st'.icg.cover = st.icg.cover) :
    DasRoundRefineTro f st' stTro := by
  apply das_round_refine_tro_of_relation_views f hrel
  · intro actor
    rw [hnode]
  · exact hasks
  · exact hrbc
  · exact hcore
  · exact hcover

/-- ASKS activation only records requests; it preserves the refinement relation at the same TRO
state. -/
private theorem das_round_refine_asksActivate
    {st : (DasRound.impl f).State} {stTro : TroInst} (nid : ℕ)
    (hrel : DasRoundRefineTro f st stTro) :
    DasRoundRefineTro f ((DasRound.impl f).doAsksActivate nid st) stTro := by
  have evalActivateAll : ∀ (s : AsksState) (actor : ℕ) (deals : List DealId)
      (e : EvalId), (s.activateAll actor deals).evalOf e = s.evalOf e := by
    intro s actor deals e
    induction deals generalizing s with
    | nil => rfl
    | cons deal deals ih =>
      simp only [AsksState.activateAll, List.foldl_cons]
      change (AsksState.activateAll actor deals (s.activate actor deal)).evalOf e = _
      rw [ih]
      rfl
  apply das_round_refine_tro_of_views f hrel
  · intro actor
    simp
  · intro e
    change (st.asks.activateAll nid (participants.map dealId)).evalOf e = st.asks.evalOf e
    exact evalActivateAll st.asks nid _ e
  · intro actor
    rfl
  · rfl
  · rfl

/-- Local steps do not change node states (the local step of `DasRound.impl` is the identity), nor
the functionalities. -/
private theorem das_round_refine_localStep
    {st : (DasRound.impl f).State} {stTro : TroInst} (nid : ℕ)
    (hrel : DasRoundRefineTro f st stTro) :
    DasRoundRefineTro f ((DasRound.impl f).doLocalStep nid st) stTro := by
  apply das_round_refine_tro_of_views f hrel
  · intro actor
    rw [TroImpl.doLocalStep, TroImpl.updateNode]
    change nodeAt f ((DasRound.impl f).setNode st nid (nodeAt f st nid)) actor = _
    rw [nodeAt_setNode]
    split <;> simp_all
  · intro e
    rfl
  · intro actor
    rfl
  · rfl
  · rfl

/-- Honest dealing changes only ASKS request/history fields observed by neither relation side. -/
private theorem das_round_refine_asksDeal
    {st : (DasRound.impl f).State} {stTro : TroInst} (nid : ℕ)
    (hrel : DasRoundRefineTro f st stTro) :
    DasRoundRefineTro f ((DasRound.impl f).doAsksDeal nid st) stTro := by
  have evalDealAll : ∀ (s : AsksState) (actor : ℕ) (tags : List ByteString)
      (e : EvalId), (s.dealAll actor tags).evalOf e = s.evalOf e := by
    intro s actor tags e
    induction tags generalizing s with
    | nil => rfl
    | cons tag tags ih =>
      simp only [AsksState.dealAll, List.foldl_cons]
      split
      · change (AsksState.dealAll actor tags (s.deal (actor, tag))).evalOf e = _
        rw [ih]
        rfl
      · exact ih s
  apply das_round_refine_tro_of_views f hrel
  · intro actor
    simp
  · intro e
    change (st.asks.dealAll nid _).evalOf e = st.asks.evalOf e
    exact evalDealAll st.asks nid _ e
  · intro actor
    rfl
  · rfl
  · rfl

/-- Honest reconstruction requests preserve every implementation view used by the relation. -/
private theorem das_round_refine_asksReconstruct
    {st : (DasRound.impl f).State} {stTro : TroInst} (nid : ℕ)
    (hrel : DasRoundRefineTro f st stTro) :
    DasRoundRefineTro f ((DasRound.impl f).doAsksReconstruct nid st) stTro := by
  have evalReconstructAll : ∀ (s : AsksState) (actor : ℕ) (deals : List DealId)
      (e : EvalId), (s.reconstructAll actor deals).evalOf e = s.evalOf e := by
    intro s actor deals e
    induction deals generalizing s with
    | nil => rfl
    | cons deal deals ih =>
      simp only [AsksState.reconstructAll, List.foldl_cons]
      split
      · change (AsksState.reconstructAll actor deals (s.reconstruct actor deal)).evalOf e = _
        rw [ih]
        rfl
      · exact ih s
  apply das_round_refine_tro_of_views f hrel
  · intro actor
    simp
  · intro e
    change (st.asks.reconstructAll nid _).evalOf e = st.asks.evalOf e
    exact evalReconstructAll st.asks nid _ e
  · intro actor
    rfl
  · rfl
  · rfl

/-- A Byzantine ASKS reconstruction request changes only reconstruction bookkeeping. -/
private theorem das_round_refine_asksReconstructByz
    {st : (DasRound.impl f).State} {stTro : TroInst} (nid : ℕ) (deal : DealId)
    (hrel : DasRoundRefineTro f st stTro) :
    DasRoundRefineTro f { st with asks := st.asks.reconstruct nid deal } stTro := by
  apply das_round_refine_tro_of_views f hrel
  · intro actor
    rfl
  · intro e
    rfl
  · intro actor
    rfl
  · rfl
  · rfl

/-- A fresh Byzantine ASKS deal cannot change evaluations used by an established TRO rank. -/
private theorem das_round_refine_asksDealByz
    {st : (DasRound.impl f).State} {stTro : TroInst} (nid : ℕ) (tag : ByteString)
    (vmap : Finmap fun _ : ByteString => ℕ)
    (hval : (DasRound.impl f).sem.ValidState st)
    (hrel : DasRoundRefineTro f st stTro)
    (_hpart : nid ∈ participants) (_hbyz : nodeIsByz nid = true)
    (hfresh : (nid, tag) ∉ st.asks.deals)
    (_hbound : ∀ data value, vmap.lookup data = some value → value < asksIntMax) :
    DasRoundRefineTro f { st with asks := st.asks.dealByz (nid, tag) vmap } stTro := by
  constructor
  · exact hrel.valid_vote
  · exact hrel.proposal_honest
  · exact hrel.proposal_byz
  · exact hrel.proposal_byz'
  · exact hrel.core_cover_exist
  · exact hrel.core
  · exact hrel.cover
  · intro actor value deals cover hcover hactor hrbc hevals
    have evalEq : ∀ dealer ∈ deals,
        (st.asks.dealByz (nid, tag) vmap).evalOf (dealId dealer, encodeNat actor) =
          st.asks.evalOf (dealId dealer, encodeNat actor) := by
      intro dealer hdealer
      rw [AsksState.evalOf_dealByz, ite_eq_right]
      intro heq
      apply hfresh
      rw [← heq]
      exact asks_deal_mem_of_cover_rbc f hval hcover hactor hrbc hdealer
    have hevalsOld : deals.Forall fun dealer =>
        st.asks.evalOf (dealId dealer, encodeNat actor) ≠ none := by
      rw [List.forall_iff_forall_mem] at hevals ⊢
      intro dealer hdealer
      simpa only [evalEq dealer hdealer] using hevals dealer hdealer
    have hmap :
        deals.map (fun dealer =>
          ((st.asks.dealByz (nid, tag) vmap).evalOf
            (dealId dealer, encodeNat actor)).getD 0) =
        deals.map (fun dealer =>
          (st.asks.evalOf (dealId dealer, encodeNat actor)).getD 0) := by
      apply List.map_congr_left
      intro dealer hdealer
      rw [evalEq dealer hdealer]
    rw [hmap]
    exact hrel.rank actor value deals cover hcover hactor hrbc hevalsOld
  · intro actor hrank
    obtain ⟨hrbc, hevals⟩ := hrel.rank_asks actor hrank
    refine ⟨hrbc, ?_⟩
    intro value deals hvalue
    have hold := hevals value deals hvalue
    rw [List.forall_iff_forall_mem] at hold ⊢
    intro dealer hdealer
    have holdEval := hold dealer hdealer
    rw [AsksState.evalOf_dealByz]
    by_cases heq : dealId dealer = (nid, tag)
    · have hreveal := asks_eval_has_recons ((DasRound.impl f).asks_valid_of_valid hval)
        (dealId dealer, encodeNat actor) holdEval
      exfalso
      apply hfresh
      rw [← heq]
      exact hreveal.1
    · rw [ite_eq_right heq]
      exact holdEval
  · exact hrel.returned

/-- The ordered special case of the local-step refinement obligation: when every implementation
outcome refines the same TRO state, the target can split into the same ordered weights without
taking an internal TRO action. -/
private theorem das_round_refine_l_step_ordered
    {D : Dist (DasRound.impl f).State} {stTro : TroInst}
    (hprob : DistProbValid D)
    (hrel : D.Forall fun e => DasRoundRefineTro f e.1 stTro) :
    RefinesLocalSteps' (@troInstProbLSem _ _ _ (Das.troConfig f))
      (DasRoundRefineTro f) stTro D := by
  refine ⟨D.map fun e => (stTro, e.2), ?_, ?_⟩
  · have hs := ProbSemantics.Step.split
      (P := @troInstProbLSem _ _ _ (Das.troConfig f))
      (d := [(stTro, 1)]) (d1 := []) (d2 := []) (s := (stTro, 1))
      (l := D.map Prod.snd) rfl
      (fun x hx => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
        exact hprob.1 e he)
      hprob.2
    simpa [Function.comp_def] using Relation.ReflTransGen.single hs
  · have pairOutcomes : ∀ (D : Dist (DasRound.impl f).State),
        D.Forall (fun e => DasRoundRefineTro f e.1 stTro) →
          List.Forall₂
            (fun e e' => DasRoundRefineTro f e.1 e'.1 ∧ e.2 = e'.2)
            D (D.map fun e => (stTro, e.2)) := by
      intro D hD
      induction D with
      | nil => exact .nil
      | cons e D ih =>
        rw [List.forall_cons] at hD
        exact .cons ⟨hD.1, rfl⟩ (ih hD.2)
    exact pairOutcomes D hrel

/-- A distribution whose outcomes all refine the unchanged TRO state satisfies the source helper's
permutation-aware local-refinement conclusion. -/
theorem das_round_refine_l_step_helper
    {D : Dist (DasRound.impl f).State} {stTro : TroInst}
    (hprob : DistProbValid D)
    (hrel : D.Forall fun e => DasRoundRefineTro f e.1 stTro) :
    @TroRefinesLocalSteps _ _ _ (Das.troConfig f)
      (DasRound.impl f).State (DasRoundRefineTro f) stTro D :=
  @refinesLocalSteps_to_troRefinesLocalSteps _ _ _ (Das.troConfig f)
    (DasRound.impl f).State (DasRoundRefineTro f) stTro D
    (das_round_refine_l_step_ordered f hprob hrel)

/-- If revealing one ASKS evaluation cannot make a previously incomplete covered proposal
complete, every reveal outcome stutters at the TRO level. -/
private theorem das_round_refine_asksRevealStutter
    {st : (DasRound.impl f).State} {stTro : TroInst} (e : EvalId)
    (hrel : DasRoundRefineTro f st stTro) (hnone : st.asks.evalOf e = none)
    (hcomplete : ∀ x proposer value deals cover,
      st.icg.cover = some cover → proposer ∈ cover →
      rbcValue st.rbc proposer = some (value, deals) →
      deals.Forall (fun dealer =>
        (st.asks.reveal e x).evalOf (dealId dealer, encodeNat proposer) ≠ none) →
      deals.Forall (fun dealer =>
        st.asks.evalOf (dealId dealer, encodeNat proposer) ≠ none)) :
    RefinesLocalSteps' (@troInstProbLSem _ _ _ (Das.troConfig f))
      (DasRoundRefineTro f) stTro
      ((DasRound.impl f).asksAdversaryDist (asksRevealDist e st.asks) st) := by
  have houtcome (x : ℕ) :
      DasRoundRefineTro f { st with asks := st.asks.reveal e x } stTro := by
    constructor
    · exact hrel.valid_vote
    · exact hrel.proposal_honest
    · exact hrel.proposal_byz
    · exact hrel.proposal_byz'
    · exact hrel.core_cover_exist
    · exact hrel.core
    · exact hrel.cover
    · intro proposer value deals cover hcover hproposer hrbc hevals
      have hevalsOld := hcomplete x proposer value deals cover hcover hproposer hrbc hevals
      have hevalEq : ∀ dealer ∈ deals,
          (st.asks.reveal e x).evalOf (dealId dealer, encodeNat proposer) =
            st.asks.evalOf (dealId dealer, encodeNat proposer) := by
        intro dealer hdealer
        rw [AsksState.evalOf_reveal, ite_eq_right]
        intro heq
        have hold := List.forall_iff_forall_mem.1 hevalsOld dealer hdealer
        rw [heq, hnone] at hold
        exact hold rfl
      have hmap :
          deals.map (fun dealer =>
            ((st.asks.reveal e x).evalOf
              (dealId dealer, encodeNat proposer)).getD 0) =
          deals.map (fun dealer =>
            (st.asks.evalOf (dealId dealer, encodeNat proposer)).getD 0) := by
        apply List.map_congr_left
        intro dealer hdealer
        rw [hevalEq dealer hdealer]
      rw [hmap]
      exact hrel.rank proposer value deals cover hcover hproposer hrbc hevalsOld
    · intro proposer hrank
      obtain ⟨hrbc, hevals⟩ := hrel.rank_asks proposer hrank
      refine ⟨hrbc, ?_⟩
      intro value deals hvalue
      have hold := hevals value deals hvalue
      rw [List.forall_iff_forall_mem] at hold ⊢
      intro dealer hdealer
      rw [AsksState.evalOf_reveal]
      split
      · simp
      · exact hold dealer hdealer
    · exact hrel.returned
  apply das_round_refine_l_step_ordered f
  · exact dist_prob_valid_map_fst
      (fun asks => { st with asks := asks }) (asks_reveal_dist_valid e st.asks)
  · rw [List.forall_iff_forall_mem]
    intro outcome hout
    obtain ⟨asksOutcome, hasksOutcome, houtcomeEq⟩ := List.mem_map.1 hout
    subst outcome
    obtain ⟨x, hx, hstate⟩ := List.mem_map.1 hasksOutcome
    subst asksOutcome
    exact houtcome x

/-- Before ICG fixes a cover, an ASKS revelation cannot complete a covered proposal. -/
private theorem das_round_refine_asksReveal_noCover
    {st : (DasRound.impl f).State} {stTro : TroInst} (e : EvalId)
    (hrel : DasRoundRefineTro f st stTro) (hnone : st.asks.evalOf e = none)
    (hcover : st.icg.cover = none) :
    RefinesLocalSteps' (@troInstProbLSem _ _ _ (Das.troConfig f))
      (DasRoundRefineTro f) stTro
      ((DasRound.impl f).asksAdversaryDist (asksRevealDist e st.asks) st) := by
  apply das_round_refine_asksRevealStutter f e hrel hnone
  intro x proposer value deals cover hcover' _ _ _
  rw [hcover] at hcover'
  contradiction

/-- Revealing a canonical evaluation for a proposer outside the fixed cover stutters. -/
private theorem das_round_refine_asksReveal_notCover
    {st : (DasRound.impl f).State} {stTro : TroInst} (dealer proposer : ℕ)
    {cover : List ℕ} (hrel : DasRoundRefineTro f st stTro)
    (hnone : st.asks.evalOf (dealId dealer, encodeNat proposer) = none)
    (hcover : st.icg.cover = some cover) (hnotCover : proposer ∉ cover) :
    RefinesLocalSteps' (@troInstProbLSem _ _ _ (Das.troConfig f))
      (DasRoundRefineTro f) stTro
      ((DasRound.impl f).asksAdversaryDist
        (asksRevealDist (dealId dealer, encodeNat proposer) st.asks) st) := by
  apply das_round_refine_asksRevealStutter f _ hrel hnone
  intro x actor value deals cover' hcover' hactor _ hevals
  have hcoverEq : cover' = cover := Option.some.inj (hcover'.symm.trans hcover)
  subst cover'
  rw [List.forall_iff_forall_mem] at hevals ⊢
  intro dealer' hdealer'
  have hpost := hevals dealer' hdealer'
  rw [AsksState.evalOf_reveal] at hpost
  by_cases heq : (dealId dealer', encodeNat actor) =
      (dealId dealer, encodeNat proposer)
  · have hactorEq : actor = proposer :=
      Das.encodeNat_injective (congrArg (fun p => p.2) heq)
    subst actor
    exact (hnotCover hactor).elim
  · rw [ite_eq_right heq] at hpost
    exact hpost

/-- Revealing an evaluation outside the round's canonical `(dealer, proposer)` keys stutters. -/
private theorem das_round_refine_asksReveal_noncanonical
    {st : (DasRound.impl f).State} {stTro : TroInst} (e : EvalId)
    (hrel : DasRoundRefineTro f st stTro) (hnone : st.asks.evalOf e = none)
    (hnoncanonical : ∀ dealer proposer,
      (dealId dealer, encodeNat proposer) ≠ e) :
    RefinesLocalSteps' (@troInstProbLSem _ _ _ (Das.troConfig f))
      (DasRoundRefineTro f) stTro
      ((DasRound.impl f).asksAdversaryDist (asksRevealDist e st.asks) st) := by
  apply das_round_refine_asksRevealStutter f e hrel hnone
  intro x proposer value deals cover hcover hproposer hrbc hevals
  rw [List.forall_iff_forall_mem] at hevals ⊢
  intro dealer hdealer
  have hpost := hevals dealer hdealer
  rw [AsksState.evalOf_reveal, ite_eq_right (hnoncanonical dealer proposer)] at hpost
  exact hpost

/-- A canonical revelation for a dealer absent from the covered proposal's payload stutters. -/
private theorem das_round_refine_asksReveal_notDealer
    {st : (DasRound.impl f).State} {stTro : TroInst} (dealer proposer : ℕ)
    {cover : List ℕ} {value : ConsensusVal} {deals : List ℕ}
    (hrel : DasRoundRefineTro f st stTro)
    (hnone : st.asks.evalOf (dealId dealer, encodeNat proposer) = none)
    (hcover : st.icg.cover = some cover) (_hproposer : proposer ∈ cover)
    (hrbc : rbcValue st.rbc proposer = some (value, deals))
    (hnotDealer : dealer ∉ deals) :
    RefinesLocalSteps' (@troInstProbLSem _ _ _ (Das.troConfig f))
      (DasRoundRefineTro f) stTro
      ((DasRound.impl f).asksAdversaryDist
        (asksRevealDist (dealId dealer, encodeNat proposer) st.asks) st) := by
  apply das_round_refine_asksRevealStutter f _ hrel hnone
  intro x actor value' deals' cover' hcover' hactor hrbc' hevals
  have hcoverEq : cover' = cover := Option.some.inj (hcover'.symm.trans hcover)
  subst cover'
  rw [List.forall_iff_forall_mem] at hevals ⊢
  intro dealer' hdealer'
  have hpost := hevals dealer' hdealer'
  rw [AsksState.evalOf_reveal] at hpost
  by_cases heq : (dealId dealer', encodeNat actor) =
      (dealId dealer, encodeNat proposer)
  · have hactorEq : actor = proposer :=
      Das.encodeNat_injective (congrArg (fun p => p.2) heq)
    subst actor
    have hpayload : (value', deals') = (value, deals) := Option.some.inj (hrbc'.symm.trans hrbc)
    cases hpayload
    have hdealerEq : dealer' = dealer := congrArg (fun p => p.1.1) heq
    subst dealer'
    exact (hnotDealer hdealer').elim
  · rw [ite_eq_right heq] at hpost
    exact hpost

/-- If another dealer in the same covered payload is still missing, revealing this dealer cannot
yet determine the proposal's rank. -/
private theorem das_round_refine_asksReveal_otherMissing
    {st : (DasRound.impl f).State} {stTro : TroInst} (dealer proposer missing : ℕ)
    {cover : List ℕ} {value : ConsensusVal} {deals : List ℕ}
    (hrel : DasRoundRefineTro f st stTro)
    (hnone : st.asks.evalOf (dealId dealer, encodeNat proposer) = none)
    (hcover : st.icg.cover = some cover) (_hproposer : proposer ∈ cover)
    (hrbc : rbcValue st.rbc proposer = some (value, deals))
    (hmissing : missing ∈ deals) (hmissingNe : missing ≠ dealer)
    (hmissingNone : st.asks.evalOf (dealId missing, encodeNat proposer) = none) :
    RefinesLocalSteps' (@troInstProbLSem _ _ _ (Das.troConfig f))
      (DasRoundRefineTro f) stTro
      ((DasRound.impl f).asksAdversaryDist
        (asksRevealDist (dealId dealer, encodeNat proposer) st.asks) st) := by
  apply das_round_refine_asksRevealStutter f _ hrel hnone
  intro x actor value' deals' cover' hcover' hactor hrbc' hevals
  have hcoverEq : cover' = cover := Option.some.inj (hcover'.symm.trans hcover)
  subst cover'
  by_cases hactorEq : actor = proposer
  · subst actor
    have hpayload : (value', deals') = (value, deals) := Option.some.inj (hrbc'.symm.trans hrbc)
    cases hpayload
    have hpost := List.forall_iff_forall_mem.1 hevals missing hmissing
    rw [AsksState.evalOf_reveal, ite_eq_right] at hpost
    · exact (hpost hmissingNone).elim
    · intro heq
      exact hmissingNe (congrArg (fun p => p.1.1) heq)
  · rw [List.forall_iff_forall_mem] at hevals ⊢
    intro dealer' hdealer'
    have hpost := hevals dealer' hdealer'
    rw [AsksState.evalOf_reveal] at hpost
    by_cases heq : (dealId dealer', encodeNat actor) =
        (dealId dealer, encodeNat proposer)
    · have : actor = proposer :=
        Das.encodeNat_injective (congrArg (fun p => p.2) heq)
      contradiction
    · rw [ite_eq_right heq] at hpost
      exact hpost

/-- In the one non-stuttering reveal case, each sampled ASKS value refines the TRO state whose
rank is the resulting rank sum.  This lemma is independent of distribution ordering. -/
private theorem das_round_refine_asksReveal_rankOutcome
    {st : (DasRound.impl f).State} {stTro : TroInst} (dealer proposer x : ℕ)
    {value : ConsensusVal} {deals : List ℕ}
    (hrel : DasRoundRefineTro f st stTro)
    (_hnone : st.asks.evalOf (dealId dealer, encodeNat proposer) = none)
    (hrbc : rbcValue st.rbc proposer = some (value, deals))
    (_hdealer : dealer ∈ deals)
    (hothers : deals.Forall fun d => d ≠ dealer →
      st.asks.evalOf (dealId d, encodeNat proposer) ≠ none) :
    let rank :=
      (deals.map fun d =>
        ((st.asks.reveal (dealId dealer, encodeNat proposer) x).evalOf
          (dealId d, encodeNat proposer)).getD 0).sum % asksIntMax
    DasRoundRefineTro f
      { st with asks := st.asks.reveal (dealId dealer, encodeNat proposer) x }
      (stTro.setRank proposer rank) := by
  dsimp only
  let revealed := st.asks.reveal (dealId dealer, encodeNat proposer) x
  let rank := (deals.map fun d =>
    (revealed.evalOf (dealId d, encodeNat proposer)).getD 0).sum % asksIntMax
  have hevalsRevealed : deals.Forall fun d =>
      revealed.evalOf (dealId d, encodeNat proposer) ≠ none := by
    rw [List.forall_iff_forall_mem]
    intro d hd
    unfold revealed
    rw [AsksState.evalOf_reveal]
    by_cases hdeq : d = dealer
    · subst d
      rw [ite_eq_left rfl]
      simp
    · rw [ite_eq_right]
      · exact List.forall_iff_forall_mem.1 hothers d hd hdeq
      · intro heq
        exact hdeq (congrArg (fun p => p.1.1) heq)
  constructor
  · simpa [TroInst.setRank] using hrel.valid_vote
  · simpa [TroInst.setRank] using hrel.proposal_honest
  · exact hrel.proposal_byz
  · intro actor v hbyz hproposal
    exact hrel.proposal_byz' actor v hbyz (by simpa [TroInst.setRank] using hproposal)
  · simpa [TroInst.setRank] using hrel.core_cover_exist
  · simpa [TroInst.setRank] using hrel.core
  · simpa [TroInst.setRank] using hrel.cover
  · intro actor value' deals' cover hcover hactor hrbc' hevals
    by_cases hactorEq : actor = proposer
    · subst actor
      have hpayload : (value', deals') = (value, deals) := Option.some.inj (hrbc'.symm.trans hrbc)
      cases hpayload
      rw [TroInst.ranks_setRank, ite_eq_left rfl]
    · have hevalsOld : deals'.Forall fun d =>
          st.asks.evalOf (dealId d, encodeNat actor) ≠ none := by
        rw [List.forall_iff_forall_mem] at hevals ⊢
        intro d hd
        have hpost := hevals d hd
        change revealed.evalOf (dealId d, encodeNat actor) ≠ none at hpost
        unfold revealed at hpost
        rw [AsksState.evalOf_reveal] at hpost
        rw [ite_eq_right] at hpost
        · exact hpost
        · intro heq
          have : actor = proposer :=
            Das.encodeNat_injective (congrArg (fun p => p.2) heq)
          contradiction
      have hmap : deals'.map (fun d =>
          (revealed.evalOf (dealId d, encodeNat actor)).getD 0) =
          deals'.map (fun d =>
            (st.asks.evalOf (dealId d, encodeNat actor)).getD 0) := by
        apply List.map_congr_left
        intro d hd
        unfold revealed
        rw [AsksState.evalOf_reveal, ite_eq_right]
        intro heq
        have : actor = proposer :=
          Das.encodeNat_injective (congrArg (fun p => p.2) heq)
        contradiction
      rw [TroInst.ranks_setRank, ite_eq_right hactorEq, hmap]
      exact hrel.rank actor value' deals' cover hcover hactor hrbc' hevalsOld
  · intro actor hrank
    rw [TroInst.ranks_setRank] at hrank
    by_cases hactorEq : actor = proposer
    · subst actor
      refine ⟨by simp [hrbc], ?_⟩
      intro value' deals' hrbc'
      have hpayload : (value', deals') = (value, deals) := Option.some.inj (hrbc'.symm.trans hrbc)
      cases hpayload
      exact hevalsRevealed
    · rw [ite_eq_right hactorEq] at hrank
      obtain ⟨hrbcActor, hevalsActor⟩ := hrel.rank_asks actor hrank
      refine ⟨hrbcActor, ?_⟩
      intro value' deals' hrbc'
      have hold := hevalsActor value' deals' hrbc'
      rw [List.forall_iff_forall_mem] at hold ⊢
      intro d hd
      change revealed.evalOf (dealId d, encodeNat actor) ≠ none
      unfold revealed
      rw [AsksState.evalOf_reveal, ite_eq_right]
      · exact hold d hd
      · intro heq
        have : actor = proposer :=
          Das.encodeNat_injective (congrArg (fun p => p.2) heq)
        contradiction
  · simpa [TroInst.setRank] using hrel.returned

/-- A proposer admitted to the ICG cover carries the no-duplicate, weak-quorum payload checked by
the honest vote that justified that cover entry. -/
private theorem canonicalReveal_payload_valid
    {st : (DasRound.impl f).State} {cover : List ℕ} {proposer : ℕ}
    {value : ConsensusVal} {deals : List ℕ}
    (hval : (DasRound.impl f).sem.ValidState st)
    (hcover : st.icg.cover = some cover) (hproposer : proposer ∈ cover)
    (hrbc : rbcValue st.rbc proposer = some (value, deals)) :
    deals.Nodup ∧ Byzantine.IsWeakQuorum deals := by
  have hicg := (DasRound.impl f).icg_valid_of_valid hval
  have hvoteMapped := icg_vote_incl_cover hicg cover hcover hproposer
  obtain ⟨⟨voter, proposer'⟩, hvote, hproposer'⟩ := List.mem_map.1 hvoteMapped
  change proposer' = proposer at hproposer'
  subst proposer'
  obtain ⟨_, hvoterHonest, _⟩ := icg_vote_valid hicg voter proposer hvote
  have hinv := das_round_icg_vote_inv f hval voter proposer hvoterHonest hvote
  cases houtput : (nodeAt f st voter).rbcOutputs.lookup proposer with
  | none => simp [houtput] at hinv
  | some p =>
      simp only [houtput] at hinv
      have hp := das_round_node_rbc_output_set_correct f hval voter proposer p houtput
      have hpEq : p = (value, deals) := Option.some.inj (hp.symm.trans hrbc)
      subst p
      exact ⟨hinv.2.1, hinv.2.2.1⟩

omit [Byzantine.ConsensusNodeAssump] in
/-- Revealing the dealer contribution decomposes the complete rank sum into the fresh sample plus
the unchanged contributions of the payload with that dealer erased. -/
private theorem canonicalReveal_rank_sum
    {st : (DasRound.impl f).State} (dealer proposer x : ℕ) {deals : List ℕ}
    (hnodup : deals.Nodup) (hdealer : dealer ∈ deals) :
    (deals.map fun d =>
      ((st.asks.reveal (dealId dealer, encodeNat proposer) x).evalOf
        (dealId d, encodeNat proposer)).getD 0).sum =
      x + ((deals.erase dealer).map fun d =>
        (st.asks.evalOf (dealId d, encodeNat proposer)).getD 0).sum := by
  let postValue := fun d =>
    ((st.asks.reveal (dealId dealer, encodeNat proposer) x).evalOf
      (dealId d, encodeNat proposer)).getD 0
  let oldValue := fun d => (st.asks.evalOf (dealId d, encodeNat proposer)).getD 0
  have hperm := (List.perm_cons_erase hdealer).map postValue
  rw [hperm.sum_eq]
  change postValue dealer + ((deals.erase dealer).map postValue).sum =
    x + ((deals.erase dealer).map oldValue).sum
  have hdealerValue : postValue dealer = x := by
    simp [postValue, AsksState.evalOf_reveal]
  rw [hdealerValue]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro d hd
  have hne : d ≠ dealer := by
    intro heq
    subst d
    exact hnodup.not_mem_erase hd
  simp [postValue, oldValue, AsksState.evalOf_reveal, dealId, hne]

/-- In the canonical non-stuttering reveal case, the source weak-quorum argument shows that ICG
has already fixed a core. -/
private theorem canonicalReveal_core_exists
    [Byzantine.ConsensusAssump]
    {st : (DasRound.impl f).State} (dealer proposer : ℕ)
    {deals : List ℕ}
    (hval : (DasRound.impl f).sem.ValidState st)
    (hquorums : ReconstructionQuorumsAreWeak)
    (hreveal : AsksRevealable st.asks (dealId dealer, encodeNat proposer))
    (hweak : Byzantine.IsWeakQuorum deals)
    (hothers : deals.Forall fun d => d ≠ dealer →
      st.asks.evalOf (dealId d, encodeNat proposer) ≠ none) :
    st.icg.core ≠ none := by
  obtain ⟨honestDealer, hhonestDealerMem, hhonestDealer⟩ :=
    Byzantine.weak_quorum_exists_honest hweak
  have hrecons : IsReconsQuorum (st.asks.reconstructors (dealId honestDealer)) := by
    by_cases heq : honestDealer = dealer
    · subst honestDealer
      rcases hreveal.2 with hdealerByz | hrecons
      · change nodeIsByz dealer = true at hdealerByz
        have hdealerHonest : nodeIsByz dealer = false :=
          (Byzantine.node_is_byz_false dealer).2 hhonestDealer
        rw [hdealerHonest] at hdealerByz
        contradiction
      · exact hrecons
    · have heval := List.forall_iff_forall_mem.1 hothers honestDealer
        hhonestDealerMem heq
      have hrevealed := asks_eval_has_recons ((DasRound.impl f).asks_valid_of_valid hval)
        (dealId honestDealer, encodeNat proposer) heval
      rcases hrevealed.2 with hdealerByz | hrecons
      · change nodeIsByz honestDealer = true at hdealerByz
        have hdealerHonest : nodeIsByz honestDealer = false :=
          (Byzantine.node_is_byz_false honestDealer).2 hhonestDealer
        rw [hdealerHonest] at hdealerByz
        contradiction
      · exact hrecons
  have hweakRecons := hquorums _ hrecons
  obtain ⟨reconstructor, hreconstructor, hreconstructorHonest⟩ :=
    Byzantine.weak_quorum_exists_honest hweakRecons
  obtain ⟨rec, hrec, hrecActor⟩ := List.mem_map.1 hreconstructor
  have hrecFiltered := (List.mem_filter.1 hrec).1
  have hrecDeal := (List.mem_filter.1 hrec).2
  obtain ⟨actor, deal⟩ := rec
  change actor = reconstructor at hrecActor
  subst actor
  simp only [decide_eq_true_eq] at hrecDeal
  change deal = dealId honestDealer at hrecDeal
  subst deal
  have hout := (das_round_asks_recons_inv f hval reconstructor honestDealer
    hreconstructorHonest hrecFiltered).2
  rw [das_round_node_icg_output_correct f hval reconstructor] at hout
  exact icg_output_has_core ((DasRound.impl f).icg_valid_of_valid hval) reconstructor hout

/-- The canonical non-stuttering reveal has a target cover containing the proposer and a fresh
target rank, hence satisfies `SetRankPre` for every in-range sampled rank. -/
private theorem canonicalReveal_setRankPre
    [Byzantine.ConsensusAssump]
    {st : (DasRound.impl f).State} {stTro : TroInst} (dealer proposer r : ℕ)
    {coverIds : List ℕ} {value : ConsensusVal} {deals : List ℕ}
    (hval : (DasRound.impl f).sem.ValidState st)
    (hvalTro : (@troInstSem _ _ _ (Das.troConfig f)).ValidState stTro)
    (hrel : DasRoundRefineTro f st stTro)
    (hquorums : ReconstructionQuorumsAreWeak)
    (hreveal : AsksRevealable st.asks (dealId dealer, encodeNat proposer))
    (hcover : st.icg.cover = some coverIds) (hproposer : proposer ∈ coverIds)
    (hrbc : rbcValue st.rbc proposer = some (value, deals))
    (hdealer : dealer ∈ deals) (hweak : Byzantine.IsWeakQuorum deals)
    (hothers : deals.Forall fun d => d ≠ dealer →
      st.asks.evalOf (dealId d, encodeNat proposer) ≠ none)
    (hnone : st.asks.evalOf (dealId dealer, encodeNat proposer) = none)
    (hr : r < asksIntMax) :
    ∃ coverTro, stTro.cover = some coverTro ∧
      @TroInst.SetRankPre _ _ (Das.troConfig f) coverTro proposer r stTro := by
  have hcoreImpl := canonicalReveal_core_exists f dealer proposer hval hquorums
    hreveal hweak hothers
  have htargetCore : stTro.core ≠ none :=
    hrel.core_cover_exist.2 ⟨hcoreImpl, by simp [hcover]⟩
  have htargetCover : stTro.cover ≠ none := by
    intro hnoneCover
    exact htargetCore
      ((@tro_core_none_cover_none _ _ _ (Das.troConfig f) stTro hvalTro).2 hnoneCover)
  obtain ⟨coverTro, hcoverTro⟩ := Option.ne_none_iff_exists'.1 htargetCover
  have hcoverMap := hrel.cover coverIds coverTro hcover hcoverTro
  have hproposerTro : proposer ∈ coverTro.map Prod.fst := by
    rw [← hcoverMap]
    exact hproposer
  have hrankNone : stTro.ranks.lookup proposer = none := by
    cases hrank : stTro.ranks.lookup proposer with
    | none => rfl
    | some rank =>
      obtain ⟨_, hevals⟩ := hrel.rank_asks proposer (by simp [hrank])
      have hall := hevals value deals hrbc
      have heval := List.forall_iff_forall_mem.1 hall dealer hdealer
      rw [hnone] at heval
      contradiction
  exact ⟨coverTro, hcoverTro, hproposerTro, hrankNone, by
    change r < asksIntMax
    exact hr⟩

/-- Explicit shared-weight coupling used by the canonical reveal case. -/
private def canonicalRevealJoint
    (st : (DasRound.impl f).State) (stTro : TroInst) (dealer proposer oldRank : ℕ) :
    Dist ((DasRound.impl f).State × TroInst) :=
  (List.range asksIntMax).map fun x =>
    (({ st with asks := st.asks.reveal (dealId dealer, encodeNat proposer) x },
      stTro.setRank proposer ((x + oldRank) % asksIntMax)),
      (1 : ℚ) / asksIntMax)

omit [Byzantine.ConsensusNodeAssump] in
/-- The implementation marginal of the explicit coupling is exactly the ASKS reveal distribution
lifted into the round state. -/
private theorem canonicalRevealJoint_impl_projection
    (st : (DasRound.impl f).State) (stTro : TroInst) (dealer proposer oldRank : ℕ) :
    (canonicalRevealJoint f st stTro dealer proposer oldRank).map
        (fun e => (e.1.1, e.2)) =
      (DasRound.impl f).asksAdversaryDist
        (asksRevealDist (dealId dealer, encodeNat proposer) st.asks) st := by
  simp [canonicalRevealJoint, TroImpl.asksAdversaryDist, asksRevealDist,
    Function.comp_def]

omit [Byzantine.ConsensusNodeAssump] in
/-- The target marginal is the uniform TRO rank distribution up to the source's cyclic
permutation. -/
private theorem canonicalRevealJoint_target_projection_perm
    (st : (DasRound.impl f).State) (stTro : TroInst) (dealer proposer oldRank : ℕ) :
    (@TroInst.rankDist _ _ (Das.troConfig f) proposer stTro).Perm
      ((canonicalRevealJoint f st stTro dealer proposer oldRank).map
        fun e => (e.1.2, e.2)) := by
  change ((List.range asksIntMax).map fun r =>
    (stTro.setRank proposer r, (1 : ℚ) / asksIntMax)).Perm _
  have hp := (range_add_mod_perm asksIntMax oldRank asksIntMax_pos).map
    (fun r => (stTro.setRank proposer r, (1 : ℚ) / asksIntMax))
  simpa [canonicalRevealJoint, List.map_map, Function.comp_def] using hp.symm

/-- Every pair in the explicit coupling satisfies the state relation. -/
private theorem canonicalRevealJoint_relation
    {st : (DasRound.impl f).State} {stTro : TroInst} (dealer proposer : ℕ)
    {value : ConsensusVal} {deals : List ℕ}
    (hrel : DasRoundRefineTro f st stTro)
    (hnone : st.asks.evalOf (dealId dealer, encodeNat proposer) = none)
    (hrbc : rbcValue st.rbc proposer = some (value, deals))
    (hnodup : deals.Nodup) (hdealer : dealer ∈ deals)
    (hothers : deals.Forall fun d => d ≠ dealer →
      st.asks.evalOf (dealId d, encodeNat proposer) ≠ none) :
    let oldRank := ((deals.erase dealer).map fun d =>
      (st.asks.evalOf (dealId d, encodeNat proposer)).getD 0).sum
    (canonicalRevealJoint f st stTro dealer proposer oldRank).Forall
      fun e => DasRoundRefineTro f e.1.1 e.1.2 := by
  dsimp only
  rw [List.forall_iff_forall_mem]
  intro outcome houtcome
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 houtcome
  have hsum := canonicalReveal_rank_sum f (st := st) (deals := deals)
    dealer proposer x hnodup hdealer
  have hout := das_round_refine_asksReveal_rankOutcome f dealer proposer x hrel hnone hrbc
    hdealer hothers
  change DasRoundRefineTro f
    { st with asks := st.asks.reveal (dealId dealer, encodeNat proposer) x }
    (stTro.setRank proposer
      ((x + ((deals.erase dealer).map fun d =>
        (st.asks.evalOf (dealId d, encodeNat proposer)).getD 0).sum) % asksIntMax))
  dsimp only at hout
  rw [hsum] at hout
  exact hout

/-- The target can take its uniform rank action in the canonical reveal case. -/
private theorem canonicalReveal_target_rank_reachable
    [Byzantine.ConsensusAssump]
    {st : (DasRound.impl f).State} {stTro : TroInst} (dealer proposer : ℕ)
    {cover : List ℕ} {value : ConsensusVal} {deals : List ℕ}
    (hval : (DasRound.impl f).sem.ValidState st)
    (hvalTro : (@troInstSem _ _ _ (Das.troConfig f)).ValidState stTro)
    (hrel : DasRoundRefineTro f st stTro)
    (hquorums : ReconstructionQuorumsAreWeak)
    (hreveal : AsksRevealable st.asks (dealId dealer, encodeNat proposer))
    (hcover : st.icg.cover = some cover) (hproposer : proposer ∈ cover)
    (hrbc : rbcValue st.rbc proposer = some (value, deals))
    (hdealer : dealer ∈ deals) (hweak : Byzantine.IsWeakQuorum deals)
    (hothers : deals.Forall fun d => d ≠ dealer →
      st.asks.evalOf (dealId d, encodeNat proposer) ≠ none)
    (hnone : st.asks.evalOf (dealId dealer, encodeNat proposer) = none) :
    (@troInstProbLSem _ _ _ (Das.troConfig f)).Reachable [(stTro, 1)]
      (@TroInst.rankDist _ _ (Das.troConfig f) proposer stTro) := by
  obtain ⟨coverTro, hcoverTro, hpre⟩ := canonicalReveal_setRankPre f dealer proposer 0
    hval hvalTro hrel hquorums hreveal hcover hproposer hrbc hdealer hweak hothers hnone
    asksIntMax_pos
  have hstep : @TroInst.ProbLStep _ _ _ (Das.troConfig f) stTro
      (@TroInst.rankDist _ _ (Das.troConfig f) proposer stTro) :=
    @TroInst.ProbLStep.rank _ _ _ (Das.troConfig f) _ _ _
      hcoverTro hpre.1 hpre.2.1
  have hs := ProbSemantics.Step.action
    (P := @troInstProbLSem _ _ _ (Das.troConfig f))
    (d := [(stTro, 1)]) (d1 := []) (d2 := []) (s := (stTro, 1))
    (s' := @TroInst.rankDist _ _ (Das.troConfig f) proposer stTro) rfl hstep
  simpa using Relation.ReflTransGen.single hs

/-- The canonical reveal is coupled to the target's uniform rank action through the source's
cyclic permutation of the target marginal. -/
private theorem das_round_refine_asksReveal_rank
    [Byzantine.ConsensusAssump]
    {st : (DasRound.impl f).State} {stTro : TroInst} (dealer proposer : ℕ)
    {cover : List ℕ} {value : ConsensusVal} {deals : List ℕ}
    (hval : (DasRound.impl f).sem.ValidState st)
    (hvalTro : (@troInstSem _ _ _ (Das.troConfig f)).ValidState stTro)
    (hrel : DasRoundRefineTro f st stTro)
    (hquorums : ReconstructionQuorumsAreWeak)
    (hreveal : AsksRevealable st.asks (dealId dealer, encodeNat proposer))
    (hnone : st.asks.evalOf (dealId dealer, encodeNat proposer) = none)
    (hcover : st.icg.cover = some cover) (hproposer : proposer ∈ cover)
    (hrbc : rbcValue st.rbc proposer = some (value, deals))
    (hdealer : dealer ∈ deals) (hnodup : deals.Nodup)
    (hweak : Byzantine.IsWeakQuorum deals)
    (hothers : deals.Forall fun d => d ≠ dealer →
      st.asks.evalOf (dealId d, encodeNat proposer) ≠ none) :
    @TroRefinesLocalSteps _ _ _ (Das.troConfig f)
      (DasRound.impl f).State (DasRoundRefineTro f) stTro
      ((DasRound.impl f).asksAdversaryDist
        (asksRevealDist (dealId dealer, encodeNat proposer) st.asks) st) := by
  let oldRank := ((deals.erase dealer).map fun d =>
    (st.asks.evalOf (dealId d, encodeNat proposer)).getD 0).sum
  let R := canonicalRevealJoint f st stTro dealer proposer oldRank
  refine ⟨@TroInst.rankDist _ _ (Das.troConfig f) proposer stTro,
    R.map (fun e => (e.1.2, e.2)), ?_, ?_, ?_⟩
  · exact canonicalReveal_target_rank_reachable f dealer proposer hval hvalTro hrel hquorums
      hreveal hcover hproposer hrbc hdealer hweak hothers hnone
  · exact canonicalRevealJoint_target_projection_perm f st stTro dealer proposer oldRank
  · refine ⟨R, ?_, rfl, ?_⟩
    · exact (canonicalRevealJoint_impl_projection f st stTro dealer proposer oldRank).symm
    · exact canonicalRevealJoint_relation f dealer proposer hrel hnone hrbc hnodup hdealer hothers

/-- The source reveal case analysis reduces every ASKS revelation either to an ordered stutter or
to the unique canonical rank-setting case. -/
private theorem das_round_refine_asksReveal_with_rank
    {st : (DasRound.impl f).State} {stTro : TroInst} (e : EvalId)
    (hval : (DasRound.impl f).sem.ValidState st)
    (hrel : DasRoundRefineTro f st stTro)
    (hreveal : AsksRevealable st.asks e) (hnone : st.asks.evalOf e = none)
    (hrank : ∀ dealer proposer cover value deals,
      e = (dealId dealer, encodeNat proposer) →
      st.icg.cover = some cover → proposer ∈ cover →
      rbcValue st.rbc proposer = some (value, deals) → dealer ∈ deals →
      deals.Nodup → Byzantine.IsWeakQuorum deals →
      deals.Forall (fun d => d ≠ dealer →
        st.asks.evalOf (dealId d, encodeNat proposer) ≠ none) →
      @TroRefinesLocalSteps _ _ _ (Das.troConfig f)
        (DasRound.impl f).State (DasRoundRefineTro f) stTro
        ((DasRound.impl f).asksAdversaryDist (asksRevealDist e st.asks) st)) :
    @TroRefinesLocalSteps _ _ _ (Das.troConfig f)
      (DasRound.impl f).State (DasRoundRefineTro f) stTro
      ((DasRound.impl f).asksAdversaryDist (asksRevealDist e st.asks) st) := by
  classical
  have liftOrdered {D : Dist (DasRound.impl f).State}
      (h : RefinesLocalSteps' (@troInstProbLSem _ _ _ (Das.troConfig f))
        (DasRoundRefineTro f) stTro D) :
      @TroRefinesLocalSteps _ _ _ (Das.troConfig f)
        (DasRound.impl f).State (DasRoundRefineTro f) stTro D :=
    @refinesLocalSteps_to_troRefinesLocalSteps _ _ _ (Das.troConfig f)
      (DasRound.impl f).State (DasRoundRefineTro f) stTro D h
  by_cases hcanonical : ∃ dealer proposer, e = (dealId dealer, encodeNat proposer)
  · obtain ⟨dealer, proposer, he⟩ := hcanonical
    cases hcover : st.icg.cover with
    | none => exact liftOrdered (das_round_refine_asksReveal_noCover f e hrel hnone hcover)
    | some cover =>
        by_cases hproposer : proposer ∈ cover
        · obtain ⟨p, hrbc⟩ := rbcValue_exists_of_icg_cover f hval hcover hproposer
          obtain ⟨value, deals⟩ := p
          by_cases hdealer : dealer ∈ deals
          · by_cases hmissing : ∃ d ∈ deals, d ≠ dealer ∧
                st.asks.evalOf (dealId d, encodeNat proposer) = none
            · obtain ⟨missing, hmissingDeals, hmissingNe, hmissingNone⟩ := hmissing
              subst e
              exact liftOrdered
                (das_round_refine_asksReveal_otherMissing f dealer proposer missing hrel
                  hnone hcover hproposer hrbc hmissingDeals hmissingNe hmissingNone)
            · have hothers : deals.Forall fun d => d ≠ dealer →
                  st.asks.evalOf (dealId d, encodeNat proposer) ≠ none := by
                rw [List.forall_iff_forall_mem]
                intro d hd hne hnone'
                exact hmissing ⟨d, hd, hne, hnone'⟩
              obtain ⟨hnodup, hweak⟩ :=
                canonicalReveal_payload_valid f hval hcover hproposer hrbc
              exact hrank dealer proposer cover value deals he hcover hproposer hrbc hdealer
                hnodup hweak hothers
          · subst e
            exact liftOrdered
              (das_round_refine_asksReveal_notDealer f dealer proposer hrel hnone hcover
                hproposer hrbc hdealer)
        · subst e
          exact liftOrdered
            (das_round_refine_asksReveal_notCover f dealer proposer hrel hnone hcover
              hproposer)
  · exact liftOrdered (das_round_refine_asksReveal_noncanonical f e hrel hnone (by
      intro dealer proposer heq
      exact hcanonical ⟨dealer, proposer, heq.symm⟩))

/-- Honest evaluation requests preserve every implementation view used by the relation. -/
private theorem das_round_refine_asksCallEval
    {st : (DasRound.impl f).State} {stTro : TroInst} (nid : ℕ)
    (hrel : DasRoundRefineTro f st stTro) :
    DasRoundRefineTro f ((DasRound.impl f).doAsksCallEval nid st) stTro := by
  have evalCallEvalAll : ∀ (s : AsksState) (actor : ℕ) (evals : List EvalId)
      (e : EvalId), (s.callEvalAll actor evals).evalOf e = s.evalOf e := by
    intro s actor evals e
    induction evals generalizing s with
    | nil => rfl
    | cons eval evals ih =>
      simp only [AsksState.callEvalAll, List.foldl_cons]
      split
      · change (AsksState.callEvalAll actor evals (s.callEval actor eval)).evalOf e = _
        rw [ih]
        rfl
      · exact ih s
  apply das_round_refine_tro_of_views f hrel
  · intro actor
    simp
  · intro e
    change (st.asks.callEvalAll nid _).evalOf e = st.asks.evalOf e
    exact evalCallEvalAll st.asks nid _ e
  · intro actor
    rfl
  · rfl
  · rfl

/-- Delivering an ASKS deal may update a node's deal set, but not a relation-observed view. -/
private theorem das_round_refine_asksDelivDeal
    {st : (DasRound.impl f).State} {stTro : TroInst} (nid : ℕ) (deal : DealId)
    (hrel : DasRoundRefineTro f st stTro) :
    DasRoundRefineTro f ((DasRound.impl f).doAsksDelivDeal nid deal st) stTro := by
  apply das_round_refine_tro_of_relation_views f hrel
  · intro actor
    by_cases hactor : actor = nid
    · subst actor
      simp [nodeAt, TroImpl.doAsksDelivDeal, TroImpl.updateNode, TroImpl.setNode,
        TroImpl.node, Finmap.lookup_insert, DasRound.impl, refineNodeView]
      split <;> simp [Node.recvDeal]
    · simp [nodeAt, TroImpl.doAsksDelivDeal, TroImpl.updateNode, TroImpl.setNode,
        TroImpl.node, Finmap.lookup_insert_of_ne _ hactor]
  · intro e
    rfl
  · intro actor
    rfl
  · rfl
  · rfl

/-- Delivering an ASKS evaluation may update `evalSet`, but not a relation-observed node field. -/
private theorem das_round_refine_asksDelivEval
    {st : (DasRound.impl f).State} {stTro : TroInst} (nid : ℕ) (eval : EvalId)
    (value : ℕ) (hrel : DasRoundRefineTro f st stTro) :
    DasRoundRefineTro f ((DasRound.impl f).doAsksDelivEval nid eval value st) stTro := by
  apply das_round_refine_tro_of_relation_views f hrel
  · intro actor
    by_cases hactor : actor = nid
    · subst actor
      simp only [nodeAt, TroImpl.doAsksDelivEval, TroImpl.updateNode, TroImpl.setNode,
        TroImpl.node, Finmap.lookup_insert, Option.getD_some]
      change refineNodeView
          (if eval.1.2 = [] then
            match decodeNat eval.2 with
            | some (index, []) => (nodeAt f st nid).recvHash eval.1.1 index value
            | _ => nodeAt f st nid
          else nodeAt f st nid) = refineNodeView (nodeAt f st nid)
      by_cases htag : eval.1.2 = []
      · rw [ite_eq_left htag]
        cases hdecode : decodeNat eval.2 with
        | none => rfl
        | some p =>
          obtain ⟨index, rest⟩ := p
          cases rest <;> simp [refineNodeView, Node.recvHash]
      · rw [ite_eq_right htag]
    · simp [nodeAt, TroImpl.doAsksDelivEval, TroImpl.updateNode, TroImpl.setNode,
        TroImpl.node, Finmap.lookup_insert_of_ne _ hactor]
  · intro e
    rfl
  · intro actor
    rfl
  · rfl
  · rfl

/-- RBC activation changes only activation bookkeeping, not the typed input view. -/
private theorem das_round_refine_rbcActivate
    {st : (DasRound.impl f).State} {stTro : TroInst} (nid : ℕ)
    (hrel : DasRoundRefineTro f st stTro) :
    DasRoundRefineTro f ((DasRound.impl f).doRbcActivate nid st) stTro := by
  have valueActivateAll : ∀ (s : RbcState) (actor : ℕ) (ids : List RbcId)
      (i : RbcId), (s.activateAll actor ids).valueOf i = s.valueOf i := by
    intro s actor ids i
    induction ids generalizing s with
    | nil => rfl
    | cons id ids ih =>
      simp only [RbcState.activateAll, List.foldl_cons]
      change (RbcState.activateAll actor ids (s.activate actor id)).valueOf i = _
      rw [ih]
      rfl
  apply das_round_refine_tro_of_views f hrel
  · intro actor
    simp
  · intro e
    rfl
  · intro actor
    change rbcValue (st.rbc.activateAll nid (participants.map rbcId)) actor = _
    unfold rbcValue
    rw [valueActivateAll]
  · rfl
  · rfl

/-- An honest RBC broadcast preserves the relation: a newly written value belongs to an honest
proposer, and a proposer already present in the ICG cover necessarily had an old typed value. -/
private theorem das_round_refine_rbcBroadcast
    {st : (DasRound.impl f).State} {stTro : TroInst} (nid : ℕ)
    (hval : (DasRound.impl f).sem.ValidState st)
    (hrel : DasRoundRefineTro f st stTro)
    (_hpart : nid ∈ participants) (hhonest : nodeIsByz nid = false) :
    DasRoundRefineTro f ((DasRound.impl f).doRbcBroadcast nid st) stTro := by
  have hnode (actor : ℕ) :
      nodeAt f ((DasRound.impl f).doRbcBroadcast nid st) actor = nodeAt f st actor := by
    simp
  have unchangedOfRbc
      (hrbc : ∀ actor,
        rbcValue ((DasRound.impl f).doRbcBroadcast nid st).rbc actor =
          rbcValue st.rbc actor) :
      DasRoundRefineTro f ((DasRound.impl f).doRbcBroadcast nid st) stTro := by
    apply das_round_refine_tro_of_views f hrel hnode
    · intro e
      rfl
    · exact hrbc
    · rfl
    · rfl
  cases hproposal : (nodeAt f st nid).proposal with
  | none =>
    apply unchangedOfRbc
    intro actor
    rw [TroImpl.doRbcBroadcast, TroImpl.doCall]
    change rbcValue (st.rbc.broadcastAll nid
      (match (nodeAt f st nid).proposal with
      | none => []
      | some v =>
        let deals := (nodeAt f st nid).dealSet.dedup
        if Byzantine.IsWeakQuorum deals then [([], encodeRbcValue (v, deals))] else []))
      actor = rbcValue st.rbc actor
    rw [hproposal]
    rfl
  | some value =>
    let deals := (nodeAt f st nid).dealSet.dedup
    by_cases hquorum : Byzantine.IsWeakQuorum deals
    · by_cases hpre :
          (nid, (nid, ([] : ByteString))) ∈ st.rbc.activations ∧
            st.rbc.valueOf (nid, []) = none
      · have hrbcState :
            ((DasRound.impl f).doRbcBroadcast nid st).rbc =
              st.rbc.broadcast (rbcId nid) (encodeRbcValue (value, deals)) := by
          rw [TroImpl.doRbcBroadcast, TroImpl.doCall]
          change st.rbc.broadcastAll nid
            (match (nodeAt f st nid).proposal with
            | none => []
            | some v =>
              let deals := (nodeAt f st nid).dealSet.dedup
              if Byzantine.IsWeakQuorum deals then
                [([], encodeRbcValue (v, deals))]
              else []) = _
          rw [hproposal]
          dsimp only
          rw [ite_eq_left hquorum]
          simp only [RbcState.broadcastAll, List.foldl_cons, List.foldl_nil]
          rw [ite_eq_left hpre]
          rfl
        have htyped (actor : ℕ) :
            rbcValue ((DasRound.impl f).doRbcBroadcast nid st).rbc actor =
              if actor = nid then some (value, deals) else rbcValue st.rbc actor := by
          rw [hrbcState]
          unfold rbcValue
          rw [RbcState.valueOf_broadcast]
          by_cases hactor : actor = nid
          · subst actor
            rw [ite_eq_left rfl, ite_eq_left rfl]
            exact decodeRbcValue_encodeRbcValue (value, deals)
          · rw [ite_eq_right hactor, ite_eq_right]
            intro hid
            exact hactor (congrArg Prod.fst hid)
        have hrawNone : st.rbc.valueOf (rbcId nid) = none := by
          simpa [rbcId] using hpre.2
        have hnidNotCover : ∀ cover, st.icg.cover = some cover → nid ∉ cover := by
          intro cover hcover hnid
          obtain ⟨p, hp⟩ := rbcValue_exists_of_icg_cover f hval hcover hnid
          obtain ⟨payload, hraw, _⟩ := rbcValue_eq_some.1 hp
          rw [hrawNone] at hraw
          contradiction
        constructor
        · intro actor v
          rw [hnode]
          exact hrel.valid_vote actor v
        · intro actor v hactorHonest
          rw [hnode]
          exact hrel.proposal_honest actor v hactorHonest
        · intro actor p hactorByz hp
          by_cases hactor : actor = nid
          · subst actor
            rw [(Byzantine.node_is_byz_false nid).1 hhonest] at hactorByz
            contradiction
          · apply hrel.proposal_byz actor p hactorByz
            rw [htyped actor, ite_eq_right hactor] at hp
            exact hp
        · intro actor v hactorByz hp
          by_cases hactor : actor = nid
          · subst actor
            rw [(Byzantine.node_is_byz_false nid).1 hhonest] at hactorByz
            contradiction
          · rw [htyped actor, ite_eq_right hactor]
            exact hrel.proposal_byz' actor v hactorByz hp
        · change stTro.core ≠ none ↔ st.icg.core ≠ none ∧ st.icg.cover ≠ none
          exact hrel.core_cover_exist
        · exact hrel.core
        · exact hrel.cover
        · intro actor v actorDeals cover hcover hactor hrbc hevals
          change st.icg.cover = some cover at hcover
          by_cases hactorEq : actor = nid
          · subst actor
            exact (hnidNotCover cover hcover hactor).elim
          · apply hrel.rank actor v actorDeals cover hcover hactor
            · rw [htyped actor, ite_eq_right hactorEq] at hrbc
              exact hrbc
            · exact hevals
        · intro actor hrank
          have hold := hrel.rank_asks actor hrank
          by_cases hactor : actor = nid
          · subst actor
            exfalso
            obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hold.1
            obtain ⟨payload, hraw, _⟩ := rbcValue_eq_some.1 hp
            rw [hrawNone] at hraw
            contradiction
          · constructor
            · rw [htyped actor, ite_eq_right hactor]
              exact hold.1
            · intro v actorDeals hrbc
              apply hold.2 v actorDeals
              rw [htyped actor, ite_eq_right hactor] at hrbc
              exact hrbc
        · intro actor
          rw [hnode]
          exact hrel.returned actor
      · apply unchangedOfRbc
        intro actor
        rw [TroImpl.doRbcBroadcast, TroImpl.doCall]
        change rbcValue (st.rbc.broadcastAll nid
          (match (nodeAt f st nid).proposal with
          | none => []
          | some v =>
            let deals := (nodeAt f st nid).dealSet.dedup
            if Byzantine.IsWeakQuorum deals then [([], encodeRbcValue (v, deals))] else []))
          actor = rbcValue st.rbc actor
        rw [hproposal]
        dsimp only
        rw [ite_eq_left hquorum]
        simp [RbcState.broadcastAll, hpre]
    · apply unchangedOfRbc
      intro actor
      rw [TroImpl.doRbcBroadcast, TroImpl.doCall]
      change rbcValue (st.rbc.broadcastAll nid
        (match (nodeAt f st nid).proposal with
        | none => []
        | some v =>
          let deals := (nodeAt f st nid).dealSet.dedup
          if Byzantine.IsWeakQuorum deals then [([], encodeRbcValue (v, deals))] else []))
        actor = rbcValue st.rbc actor
      rw [hproposal]
      dsimp only
      rw [ite_eq_right hquorum]
      rfl

/-- A decoded Byzantine round broadcast corresponds to the TRO Byzantine-proposal action. -/
private theorem das_round_refine_rbcBroadcastByz
    {st : (DasRound.impl f).State} {stTro : TroInst} (nid : ℕ) (payload : ByteString)
    (p : ConsensusVal × List ℕ)
    (hval : (DasRound.impl f).sem.ValidState st)
    (hrel : DasRoundRefineTro f st stTro)
    (hbyz : nodeIsByz nid = true)
    (hnone : st.rbc.valueOf (rbcId nid) = none)
    (hdecode : decodeRbcValue payload = some p) :
    DasRoundRefineTro f { st with rbc := st.rbc.broadcast (rbcId nid) payload }
      (stTro.propose nid p.1) := by
  have hnodeByz : Byzantine.nodeAssump nid = .byzantine :=
    (Byzantine.node_is_byz_true nid).1 hbyz
  have htyped (actor : ℕ) :
      rbcValue (st.rbc.broadcast (rbcId nid) payload) actor =
        if actor = nid then some p else rbcValue st.rbc actor := by
    rw [rbcValue_broadcast, hdecode]
    by_cases hactor : actor = nid
    · subst actor
      rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right hactor, ite_eq_right]
      intro hid
      exact hactor (congrArg Prod.fst hid)
  have hnidNotCover : ∀ cover, st.icg.cover = some cover → nid ∉ cover := by
    intro cover hcover hnid
    obtain ⟨q, hq⟩ := rbcValue_exists_of_icg_cover f hval hcover hnid
    obtain ⟨oldPayload, hraw, _⟩ := rbcValue_eq_some.1 hq
    rw [hnone] at hraw
    contradiction
  constructor
  · simpa [TroInst.propose] using hrel.valid_vote
  · intro actor value hactorHonest
    have hactor : actor ≠ nid := by
      intro heq
      subst actor
      rw [hnodeByz] at hactorHonest
      contradiction
    simpa [TroInst.propose, hactor] using
      hrel.proposal_honest actor value hactorHonest
  · intro actor q hactorByz hq
    by_cases hactor : actor = nid
    · subst actor
      rw [htyped nid, ite_eq_left rfl] at hq
      have hpq : p = q := Option.some.inj hq
      subst q
      simp [TroInst.propose]
    · have hqOld : rbcValue st.rbc actor = some q := by
        rw [htyped actor, ite_eq_right hactor] at hq
        exact hq
      have hold := hrel.proposal_byz actor q hactorByz hqOld
      simpa [TroInst.propose, hactor] using hold
  · intro actor value hactorByz hproposal
    by_cases hactor : actor = nid
    · subst actor
      rw [htyped nid, ite_eq_left rfl]
      simp
    · rw [htyped actor, ite_eq_right hactor]
      apply hrel.proposal_byz' actor value hactorByz
      simpa [TroInst.propose, hactor] using hproposal
  · simpa [TroInst.propose] using hrel.core_cover_exist
  · simpa [TroInst.propose] using hrel.core
  · simpa [TroInst.propose] using hrel.cover
  · intro actor value deals cover hcover hactor hrbc hevals
    by_cases hactorEq : actor = nid
    · subst actor
      exact (hnidNotCover cover hcover hactor).elim
    · apply hrel.rank actor value deals cover hcover hactor
      · rw [htyped actor, ite_eq_right hactorEq] at hrbc
        exact hrbc
      · exact hevals
  · intro actor hrank
    have hold := hrel.rank_asks actor (by simpa [TroInst.propose] using hrank)
    by_cases hactor : actor = nid
    · subst actor
      exfalso
      obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 hold.1
      obtain ⟨oldPayload, hraw, _⟩ := rbcValue_eq_some.1 hq
      rw [hnone] at hraw
      contradiction
    · constructor
      · rw [htyped actor, ite_eq_right hactor]
        exact hold.1
      · intro value deals hrbc
        apply hold.2 value deals
        rw [htyped actor, ite_eq_right hactor] at hrbc
        exact hrbc
  · simpa [TroInst.propose] using hrel.returned

/-- Honest RBC delivery preserves typed input and relation-observed node fields. -/
private theorem das_round_refine_rbcDeliver
    {st : (DasRound.impl f).State} {stTro : TroInst} (nid : ℕ) (i : RbcId)
    (payload : ByteString) (hrel : DasRoundRefineTro f st stTro) :
    DasRoundRefineTro f ((DasRound.impl f).doRbcDeliver nid i payload st) stTro := by
  apply das_round_refine_tro_of_relation_views f hrel
  · intro actor
    by_cases hactor : actor = nid
    · subst actor
      simp only [nodeAt, TroImpl.doRbcDeliver, TroImpl.updateNode, TroImpl.setNode,
        TroImpl.node, Finmap.lookup_insert, Option.getD_some]
      change refineNodeView
          (if i.2 = [] then
            match decodeRbcValue payload with
            | some (value, deals) => (nodeAt f st nid).recvRbc i.1 value deals
            | none => nodeAt f st nid
          else nodeAt f st nid) = refineNodeView (nodeAt f st nid)
      by_cases htag : i.2 = []
      · rw [ite_eq_left htag]
        cases decodeRbcValue payload <;> simp [refineNodeView, Node.recvRbc]
      · rw [ite_eq_right htag]
    · simp [nodeAt, TroImpl.doRbcDeliver, TroImpl.updateNode, TroImpl.setNode,
        TroImpl.node, Finmap.lookup_insert_of_ne _ hactor]
  · intro e
    rfl
  · intro actor
    exact rbcValue_deliver st.rbc nid i actor
  · rfl
  · rfl

/-- Honest ICG voting changes valid-vote bookkeeping but neither core nor cover. -/
private theorem das_round_refine_icgVote
    {st : (DasRound.impl f).State} {stTro : TroInst} (nid : ℕ)
    (hrel : DasRoundRefineTro f st stTro) :
    DasRoundRefineTro f ((DasRound.impl f).doIcgVote nid st) stTro := by
  have coreVoteAll : ∀ (s : IcgInst) (actor : ℕ) (reqs : List ℕ),
      (s.voteAll actor reqs).core = s.core := by
    intro s actor reqs
    induction reqs generalizing s with
    | nil => rfl
    | cons req reqs ih =>
      simp only [IcgInst.voteAll, List.foldl_cons]
      split
      · change (IcgInst.voteAll actor reqs (s.addValidVote actor req)).core = _
        rw [ih]
        rfl
      · exact ih s
  have coverVoteAll : ∀ (s : IcgInst) (actor : ℕ) (reqs : List ℕ),
      (s.voteAll actor reqs).cover = s.cover := by
    intro s actor reqs
    induction reqs generalizing s with
    | nil => rfl
    | cons req reqs ih =>
      simp only [IcgInst.voteAll, List.foldl_cons]
      split
      · change (IcgInst.voteAll actor reqs (s.addValidVote actor req)).cover = _
        rw [ih]
        rfl
      · exact ih s
  apply das_round_refine_tro_of_views f hrel
  · intro actor
    simp
  · intro e
    rfl
  · intro actor
    rfl
  · change (st.icg.voteAll nid _).core = st.icg.core
    exact coreVoteAll st.icg nid _
  · change (st.icg.voteAll nid _).cover = st.icg.cover
    exact coverVoteAll st.icg nid _

/-- Recording an honest ICG output changes neither core/cover nor a relation-observed node field. -/
private theorem das_round_refine_icgOutput
    {st : (DasRound.impl f).State} {stTro : TroInst} (nid : ℕ) (out : List ℕ)
    (hrel : DasRoundRefineTro f st stTro) :
    DasRoundRefineTro f ((DasRound.impl f).doIcgOutput nid out st) stTro := by
  apply das_round_refine_tro_of_relation_views f hrel
  · intro actor
    by_cases hactor : actor = nid
    · subst actor
      simp [nodeAt, TroImpl.doIcgOutput, TroImpl.updateNode, TroImpl.setNode,
        TroImpl.node, Finmap.lookup_insert, DasRound.impl, refineNodeView, Node.recvIcg]
    · simp [nodeAt, TroImpl.doIcgOutput, TroImpl.updateNode, TroImpl.setNode,
        TroImpl.node, Finmap.lookup_insert_of_ne _ hactor]
  · intro e
    rfl
  · intro actor
    rfl
  · rfl
  · rfl

/-- A singleton implementation outcome refining the current TRO state is an ordered local
refinement by target stuttering. -/
private theorem das_round_refine_l_step_single
    {st : (DasRound.impl f).State} {stTro : TroInst}
    (hrel : DasRoundRefineTro f st stTro) :
    RefinesLocalSteps' (@troInstProbLSem _ _ _ (Das.troConfig f))
      (DasRoundRefineTro f) stTro [(st, 1)] := by
  apply das_round_refine_l_step_ordered f (dist_prob_valid_single st)
  simp [hrel]

/-- A deterministic target TRO local action coupled to a singleton implementation outcome. -/
private theorem das_round_refine_l_step_det
    {st : (DasRound.impl f).State} {stTro stTro' : TroInst}
    (hstep : @TroInst.LDetStep _ _ _ (Das.troConfig f) stTro stTro')
    (hrel : DasRoundRefineTro f st stTro') :
    RefinesLocalSteps' (@troInstProbLSem _ _ _ (Das.troConfig f))
      (DasRoundRefineTro f) stTro [(st, 1)] := by
  refine ⟨[(stTro', 1)], ?_, ?_⟩
  · have hs := ProbSemantics.Step.action
      (P := @troInstProbLSem _ _ _ (Das.troConfig f))
      (d := [(stTro, 1)]) (d1 := []) (d2 := []) (s := (stTro, 1))
      (s' := [(stTro', 1)]) rfl
      (@TroInst.ProbLStep.det _ _ _ (Das.troConfig f) _ _ hstep)
    simpa using Relation.ReflTransGen.single hs
  · simp [hrel]

/-- Every Byzantine RBC broadcast is ordered: unrelated or malformed bytes stutter in the typed
view, while a decoded round payload takes one TRO Byzantine-proposal action. -/
private theorem das_round_refine_rbcAdversary
    {st : (DasRound.impl f).State} {stTro : TroInst} (nid : ℕ)
    (tag payload : ByteString)
    (hval : (DasRound.impl f).sem.ValidState st)
    (hrel : DasRoundRefineTro f st stTro)
    (hpart : nid ∈ participants) (hbyz : nodeIsByz nid = true)
    (hnone : st.rbc.valueOf (nid, tag) = none) :
    RefinesLocalSteps' (@troInstProbLSem _ _ _ (Das.troConfig f))
      (DasRoundRefineTro f) stTro
      ((DasRound.impl f).rbcAdversaryDist
        [(st.rbc.broadcast (nid, tag) payload, 1)] st) := by
  let _ : TroConfig := Das.troConfig f
  by_cases htag : tag = []
  · subst tag
    cases hdecode : decodeRbcValue payload with
    | none =>
      have hrbc (actor : ℕ) :
          rbcValue (st.rbc.broadcast (nid, []) payload) actor = rbcValue st.rbc actor := by
        rw [rbcValue_broadcast, hdecode]
        by_cases hid : rbcId actor = (nid, ([] : ByteString))
        · rw [ite_eq_left hid]
          have hactor : actor = nid := congrArg Prod.fst hid
          subst actor
          unfold rbcValue
          simp [rbcId, hnone]
        · rw [ite_eq_right hid]
      have hrel' :
          DasRoundRefineTro f { st with rbc := st.rbc.broadcast (nid, []) payload } stTro := by
        apply das_round_refine_tro_of_views f hrel
        · intro actor
          rfl
        · intro e
          rfl
        · exact hrbc
        · rfl
        · rfl
      simpa [TroImpl.rbcAdversaryDist] using das_round_refine_l_step_single f hrel'
    | some p =>
      have hrawNone : st.rbc.valueOf (rbcId nid) = none := by
        simpa [rbcId] using hnone
      have hnodeByz : Byzantine.nodeAssump nid = .byzantine :=
        (Byzantine.node_is_byz_true nid).1 hbyz
      have hpre : TroInst.ProposePre nid stTro := by
        refine ⟨hpart, ?_⟩
        intro hm
        obtain ⟨proposal, hproposal, hactor⟩ := List.mem_map.1 hm
        obtain ⟨actor, value⟩ := proposal
        change actor = nid at hactor
        subst actor
        have hold := hrel.proposal_byz' nid value hnodeByz hproposal
        apply hold
        unfold rbcValue
        rw [hrawNone]
        rfl
      have hrel' := das_round_refine_rbcBroadcastByz f nid payload p hval hrel hbyz
        hrawNone hdecode
      simpa [TroImpl.rbcAdversaryDist, rbcId] using
        das_round_refine_l_step_det f (TroInst.LDetStep.byzPropose hpre hbyz) hrel'
  · have hrbc (actor : ℕ) :
        rbcValue (st.rbc.broadcast (nid, tag) payload) actor = rbcValue st.rbc actor := by
      rw [rbcValue_broadcast, ite_eq_right]
      intro hid
      apply htag
      exact (congrArg Prod.snd hid).symm
    have hrel' :
        DasRoundRefineTro f { st with rbc := st.rbc.broadcast (nid, tag) payload } stTro := by
      apply das_round_refine_tro_of_views f hrel
      · intro actor
        rfl
      · intro e
        rfl
      · exact hrbc
      · rfl
      · rfl
    simpa [TroImpl.rbcAdversaryDist] using das_round_refine_l_step_single f hrel'

/-- Setting the ICG core stutters until a cover exists; with an existing cover it takes the
corresponding deterministic TRO core/cover action. -/
private theorem das_round_refine_icgSetCore
    {st : (DasRound.impl f).State} {stTro : TroInst} (coreIds : List ℕ)
    (hval : (DasRound.impl f).sem.ValidState st)
    (hvalTro : (@troInstSem _ _ _ (Das.troConfig f)).ValidState stTro)
    (hrel : DasRoundRefineTro f st stTro)
    (hnoneCore : st.icg.core = none) (hquorum : Byzantine.IsQuorum coreIds)
    (hsubset : match st.icg.cover with | none => True | some cover => coreIds ⊆ cover)
    (hvotes : ∀ nid ∈ coreIds, nid ∈ st.icg.validVotes.map Prod.snd) :
    RefinesLocalSteps' (@troInstProbLSem _ _ _ (Das.troConfig f))
      (DasRoundRefineTro f) stTro
      ((DasRound.impl f).icgAdversaryDist [(st.icg.setCore coreIds, 1)] st) := by
  let _ : TroConfig := Das.troConfig f
  cases hcover : st.icg.cover with
  | none =>
      have htroCore : stTro.core = none := by
        cases h : stTro.core with
        | none => rfl
        | some core =>
          have hboth := hrel.core_cover_exist.1 (by simp [h])
          simp [hnoneCore] at hboth
      have hrel' :
          DasRoundRefineTro f { st with icg := st.icg.setCore coreIds } stTro := by
        constructor
        · exact hrel.valid_vote
        · exact hrel.proposal_honest
        · exact hrel.proposal_byz
        · exact hrel.proposal_byz'
        · simp [IcgInst.setCore, hcover, htroCore]
        · intro core coreTro _ hcoreTro
          rw [htroCore] at hcoreTro
          contradiction
        · intro cover coverTro hcover' _
          simp [IcgInst.setCore, hcover] at hcover'
        · intro actor value deals cover hcover' _ _ _
          simp [IcgInst.setCore, hcover] at hcover'
        · exact hrel.rank_asks
        · exact hrel.returned
      simpa [TroImpl.icgAdversaryDist] using das_round_refine_l_step_single f hrel'
  | some coverIds =>
      obtain ⟨coverTro, hcoverTroSubset, hcoverMap⟩ :=
        lift_icg_indices_to_tro_proposals f hval hrel
          (icg_vote_incl_cover ((DasRound.impl f).icg_valid_of_valid hval)
            coverIds hcover)
      have hcoreSubsetVotes : coreIds ⊆ st.icg.validVotes.map Prod.snd :=
        fun nid hnid => hvotes nid hnid
      obtain ⟨coreTro, hcoreTroSubset, hcoreMap⟩ :=
        lift_icg_indices_to_tro_proposals f hval hrel hcoreSubsetVotes
      have hcoreTroCover : coreTro ⊆ coverTro := by
        intro proposal hproposal
        have hindexCore : proposal.1 ∈ coreIds := by
          rw [hcoreMap]
          exact List.mem_map_of_mem hproposal
        have hindexCover : proposal.1 ∈ coverIds := by
          have hsubset' : coreIds ⊆ coverIds := by simpa [hcover] using hsubset
          exact hsubset' hindexCore
        obtain ⟨proposal', hproposal'Cover, hindex⟩ := List.mem_map.1 (hcoverMap ▸ hindexCover)
        obtain ⟨actor, value⟩ := proposal
        obtain ⟨actor', value'⟩ := proposal'
        change actor' = actor at hindex
        subst actor'
        have hproposal'Target := hcoverTroSubset hproposal'Cover
        have hvalueEq := tro_propose_uniq hvalTro actor value value'
          (hcoreTroSubset hproposal) hproposal'Target
        subst value'
        exact hproposal'Cover
      have htargetCoreNone : stTro.core = none := by
        cases htarget : stTro.core with
        | none => rfl
        | some targetCore =>
          have hboth := hrel.core_cover_exist.1 (by simp [htarget])
          exact (by simp [hnoneCore] at hboth)
      have hcoreSize : coreSize ≤ (coreTro.map Prod.fst).dedup.length := by
        have hpart : coreIds.dedup ⊆ participants := by
          intro nid hnid
          have hnidCore : nid ∈ coreIds := List.mem_dedup.1 hnid
          obtain ⟨vote, hvote, hindex⟩ := List.mem_map.1 (hvotes nid hnidCore)
          obtain ⟨voter, proposer⟩ := vote
          change proposer = nid at hindex
          subst proposer
          exact (icg_vote_valid ((DasRound.impl f).icg_valid_of_valid hval)
            voter nid hvote).2.2
        have hquorumDedup : Byzantine.IsQuorum coreIds.dedup :=
          Byzantine.is_quorum_superset hquorum (fun _ hx => List.mem_dedup.2 hx)
        have hlen : 2 * f + 1 ≤ coreIds.dedup.length :=
          (Byzantine.byzantine_quorum_iff f coreIds.dedup hpart
            (List.nodup_dedup _)).1 hquorumDedup
        change 2 * f + 1 ≤ (coreTro.map Prod.fst).dedup.length
        simpa [hcoreMap] using hlen
      have hpre : TroInst.SetCoreCoverPre coreTro coverTro stTro :=
        ⟨htargetCoreNone, hcoverTroSubset, hcoreTroCover, hcoreSize⟩
      have hrel' : DasRoundRefineTro f
          { st with icg := st.icg.setCore coreIds }
          (stTro.setCoreCover coreTro coverTro) := by
        constructor
        · simpa [TroInst.setCoreCover] using hrel.valid_vote
        · simpa [TroInst.setCoreCover] using hrel.proposal_honest
        · exact hrel.proposal_byz
        · intro actor value hbyz hproposal
          exact hrel.proposal_byz' actor value hbyz (by
            simpa [TroInst.setCoreCover] using hproposal)
        · simp [IcgInst.setCore, TroInst.setCoreCover]
          intro hnone
          rw [hcover] at hnone
          contradiction
        · intro core core' hcore hcore'
          simp [IcgInst.setCore, TroInst.setCoreCover] at hcore hcore'
          subst core
          subst core'
          exact hcoreMap
        · intro cover cover' hcover' hcoverTro'
          simp [TroInst.setCoreCover] at hcoverTro'
          subst cover'
          have : cover = coverIds := Option.some.inj (hcover'.symm.trans hcover)
          subst cover
          exact hcoverMap
        · intro actor value deals cover hcover' hactor hrbc hevals
          have : cover = coverIds := by
            simpa [IcgInst.setCore] using Option.some.inj (hcover'.symm.trans hcover)
          subst cover
          simpa [TroInst.setCoreCover] using
            hrel.rank actor value deals coverIds hcover hactor hrbc hevals
        · intro actor hrank
          exact hrel.rank_asks actor (by simpa [TroInst.setCoreCover] using hrank)
        · simpa [TroInst.setCoreCover] using hrel.returned
      simpa [TroImpl.icgAdversaryDist] using
        das_round_refine_l_step_det f (TroInst.LDetStep.setCoreCover hpre) hrel'

/-- The source set-cover proof uses that a reconstruction quorum contains an honest node.  This
lemma isolates that exact ASKS/committee bridge, which is not part of Lean's generic `AsksConfig`.
-/
private theorem complete_rank_implies_icg_cover
    [Byzantine.ConsensusAssump]
    {st : (DasRound.impl f).State} {coverIds : List ℕ}
    (hval : (DasRound.impl f).sem.ValidState st)
    (hreconsHonest : ∀ reconstructors, IsReconsQuorum reconstructors →
      ∃ nid ∈ reconstructors, Byzantine.nodeAssump nid = .honest)
    (hvotes : ∀ nid ∈ coverIds, nid ∈ st.icg.validVotes.map Prod.snd)
    {proposer : ℕ} (hproposer : proposer ∈ coverIds)
    {value : ConsensusVal} {deals : List ℕ}
    (hrbc : rbcValue st.rbc proposer = some (value, deals))
    (hevals : deals.Forall fun dealer =>
      st.asks.evalOf (dealId dealer, encodeNat proposer) ≠ none) :
    st.icg.cover ≠ none := by
  obtain ⟨vote, hvote, hindex⟩ := List.mem_map.1 (hvotes proposer hproposer)
  obtain ⟨voter, proposer'⟩ := vote
  change proposer' = proposer at hindex
  subst proposer'
  have hicg := (DasRound.impl f).icg_valid_of_valid hval
  obtain ⟨_, hvoterHonest, _⟩ := icg_vote_valid hicg voter proposer hvote
  have hinv := das_round_icg_vote_inv f hval voter proposer hvoterHonest hvote
  cases houtput : (nodeAt f st voter).rbcOutputs.lookup proposer with
  | none => simp [houtput] at hinv
  | some p =>
      simp only [houtput] at hinv
      have htyped := das_round_node_rbc_output_set_correct f hval voter proposer p houtput
      have hp : p = (value, deals) := Option.some.inj (htyped.symm.trans hrbc)
      subst p
      obtain ⟨_, _, hweak, _⟩ := hinv
      obtain ⟨dealer, hdealer, hdealerHonest⟩ :=
        Byzantine.weak_quorum_exists_honest hweak
      have heval := List.forall_iff_forall_mem.1 hevals dealer hdealer
      have hreveal := asks_eval_has_recons ((DasRound.impl f).asks_valid_of_valid hval)
        (dealId dealer, encodeNat proposer) heval
      have hrecons : IsReconsQuorum (st.asks.reconstructors (dealId dealer)) := by
        rcases hreveal.2 with hdealerByz | hrecons
        · change nodeIsByz dealer = true at hdealerByz
          have : nodeIsByz dealer = false :=
            (Byzantine.node_is_byz_false dealer).2 hdealerHonest
          rw [this] at hdealerByz
          contradiction
        · exact hrecons
      obtain ⟨reconstructor, hreconstructor, hreconstructorHonest⟩ :=
        hreconsHonest _ hrecons
      obtain ⟨rec, hrec, hrecActor⟩ := List.mem_map.1 hreconstructor
      have hrecFiltered := (List.mem_filter.1 hrec).1
      have hrecDeal := (List.mem_filter.1 hrec).2
      obtain ⟨actor, deal⟩ := rec
      change actor = reconstructor at hrecActor
      subst actor
      simp only [decide_eq_true_eq] at hrecDeal
      change deal = dealId dealer at hrecDeal
      subst deal
      have hout := (das_round_asks_recons_inv f hval reconstructor dealer
        hreconstructorHonest hrecFiltered).2
      rw [das_round_node_icg_output_correct f hval reconstructor] at hout
      exact icg_output_has_cover hicg reconstructor hout

/-- Setting the ICG cover stutters until a core exists; with an existing core it takes the
corresponding deterministic TRO core/cover action.  The explicit reconstruction premise is the
literal source property isolated by `complete_rank_implies_icg_cover`. -/
private theorem das_round_refine_icgSetCover
    [Byzantine.ConsensusAssump]
    {st : (DasRound.impl f).State} {stTro : TroInst} (coverIds : List ℕ)
    (hval : (DasRound.impl f).sem.ValidState st)
    (hvalTro : (@troInstSem _ _ _ (Das.troConfig f)).ValidState stTro)
    (hrel : DasRoundRefineTro f st stTro)
    (hquorums : ReconstructionQuorumsAreWeak)
    (hnoneCover : st.icg.cover = none) (_hquorum : Byzantine.IsQuorum coverIds)
    (hsubset : match st.icg.core with | none => True | some core => core ⊆ coverIds)
    (hvotes : ∀ nid ∈ coverIds, nid ∈ st.icg.validVotes.map Prod.snd) :
    RefinesLocalSteps' (@troInstProbLSem _ _ _ (Das.troConfig f))
      (DasRoundRefineTro f) stTro
      ((DasRound.impl f).icgAdversaryDist [(st.icg.setCover coverIds, 1)] st) := by
  let _ : TroConfig := Das.troConfig f
  have hreconsHonest : ∀ reconstructors, IsReconsQuorum reconstructors →
      ∃ nid ∈ reconstructors, Byzantine.nodeAssump nid = .honest := by
    intro reconstructors hreconstructors
    exact Byzantine.weak_quorum_exists_honest (hquorums reconstructors hreconstructors)
  have htargetCoreNone : stTro.core = none := by
    cases htarget : stTro.core with
    | none => rfl
    | some targetCore =>
      have hboth := hrel.core_cover_exist.1 (by simp [htarget])
      simp [hnoneCover] at hboth
  cases hcore : st.icg.core with
  | none =>
      have htargetCoverNone : stTro.cover = none :=
        (@tro_core_none_cover_none _ _ _ (Das.troConfig f) stTro hvalTro).1 htargetCoreNone
      have hrel' :
          DasRoundRefineTro f { st with icg := st.icg.setCover coverIds } stTro := by
        constructor
        · exact hrel.valid_vote
        · exact hrel.proposal_honest
        · exact hrel.proposal_byz
        · exact hrel.proposal_byz'
        · simp [IcgInst.setCover, hcore, htargetCoreNone]
        · intro core coreTro hcore' _
          simp [IcgInst.setCover, hcore] at hcore'
        · intro cover coverTro _ hcoverTro
          rw [htargetCoverNone] at hcoverTro
          contradiction
        · intro proposer value deals cover hcover' hproposer hrbc hevals
          have hcoverEq : cover = coverIds := by
            simpa [IcgInst.setCover] using (Option.some.inj hcover').symm
          subst cover
          exact (complete_rank_implies_icg_cover f hval hreconsHonest hvotes hproposer
            hrbc hevals hnoneCover).elim
        · exact hrel.rank_asks
        · exact hrel.returned
      simpa [TroImpl.icgAdversaryDist] using das_round_refine_l_step_single f hrel'
  | some coreIds =>
      have hcoreVotes : coreIds ⊆ st.icg.validVotes.map Prod.snd :=
        icg_vote_incl_core ((DasRound.impl f).icg_valid_of_valid hval) coreIds hcore
      obtain ⟨coreTro, hcoreTroSubset, hcoreMap⟩ :=
        lift_icg_indices_to_tro_proposals f hval hrel hcoreVotes
      have hcoverVotes : coverIds ⊆ st.icg.validVotes.map Prod.snd :=
        fun nid hnid => hvotes nid hnid
      obtain ⟨coverTro, hcoverTroSubset, hcoverMap⟩ :=
        lift_icg_indices_to_tro_proposals f hval hrel hcoverVotes
      have hcoreTroCover : coreTro ⊆ coverTro := by
        intro proposal hproposal
        have hindexCore : proposal.1 ∈ coreIds := by
          rw [hcoreMap]
          exact List.mem_map_of_mem hproposal
        have hsubset' : coreIds ⊆ coverIds := by simpa [hcore] using hsubset
        have hindexCover := hsubset' hindexCore
        obtain ⟨proposal', hproposal'Cover, hindex⟩ := List.mem_map.1 (hcoverMap ▸ hindexCover)
        obtain ⟨actor, value⟩ := proposal
        obtain ⟨actor', value'⟩ := proposal'
        change actor' = actor at hindex
        subst actor'
        have hvalueEq := tro_propose_uniq hvalTro actor value value'
          (hcoreTroSubset hproposal) (hcoverTroSubset hproposal'Cover)
        subst value'
        exact hproposal'Cover
      have hcoreSize : coreSize ≤ (coreTro.map Prod.fst).dedup.length := by
        have hcoreQuorum := icg_core_quorum ((DasRound.impl f).icg_valid_of_valid hval)
          coreIds hcore
        have hpart : coreIds.dedup ⊆ participants := by
          intro nid hnid
          have hnidCore : nid ∈ coreIds := List.mem_dedup.1 hnid
          obtain ⟨vote, hvote, hindex⟩ := List.mem_map.1 (hcoreVotes hnidCore)
          obtain ⟨voter, proposer⟩ := vote
          change proposer = nid at hindex
          subst proposer
          exact (icg_vote_valid ((DasRound.impl f).icg_valid_of_valid hval)
            voter nid hvote).2.2
        have hquorumDedup : Byzantine.IsQuorum coreIds.dedup :=
          Byzantine.is_quorum_superset hcoreQuorum (fun _ hx => List.mem_dedup.2 hx)
        have hlen : 2 * f + 1 ≤ coreIds.dedup.length :=
          (Byzantine.byzantine_quorum_iff f coreIds.dedup hpart
            (List.nodup_dedup _)).1 hquorumDedup
        change 2 * f + 1 ≤ (coreTro.map Prod.fst).dedup.length
        simpa [hcoreMap] using hlen
      have hpre : TroInst.SetCoreCoverPre coreTro coverTro stTro :=
        ⟨htargetCoreNone, hcoverTroSubset, hcoreTroCover, hcoreSize⟩
      have hrel' : DasRoundRefineTro f
          { st with icg := st.icg.setCover coverIds }
          (stTro.setCoreCover coreTro coverTro) := by
        constructor
        · simpa [TroInst.setCoreCover] using hrel.valid_vote
        · simpa [TroInst.setCoreCover] using hrel.proposal_honest
        · exact hrel.proposal_byz
        · intro actor value hbyz hproposal
          exact hrel.proposal_byz' actor value hbyz (by
            simpa [TroInst.setCoreCover] using hproposal)
        · simp [IcgInst.setCover, TroInst.setCoreCover]
          intro hnone
          rw [hcore] at hnone
          contradiction
        · intro core core' hcore' hcoreTro'
          simp [TroInst.setCoreCover] at hcoreTro'
          subst core'
          have : core = coreIds := Option.some.inj (hcore'.symm.trans hcore)
          subst core
          exact hcoreMap
        · intro cover cover' hcover' hcoverTro'
          simp [IcgInst.setCover, TroInst.setCoreCover] at hcover' hcoverTro'
          subst cover
          subst cover'
          exact hcoverMap
        · intro proposer value deals cover hcover' hproposer hrbc hevals
          have hcoverEq : cover = coverIds := by
            simpa [IcgInst.setCover] using (Option.some.inj hcover').symm
          subst cover
          exact (complete_rank_implies_icg_cover f hval hreconsHonest hvotes hproposer
            hrbc hevals hnoneCover).elim
        · intro actor hrank
          exact hrel.rank_asks actor (by simpa [TroInst.setCoreCover] using hrank)
        · simpa [TroInst.setCoreCover] using hrel.returned
      simpa [TroImpl.icgAdversaryDist] using
        das_round_refine_l_step_det f (TroInst.LDetStep.setCoreCover hpre) hrel'

/-- Exhaustive local-step dispatch, parameterized only by the probabilistic ASKS reveal case.
Every other implementation constructor is discharged by the source-matched deterministic or
stuttering proof above and lifted through the ordered-to-TRO bridge. -/
private theorem das_round_refine_l_step_with_reveal
    [Byzantine.ConsensusAssump]
    {st : (DasRound.impl f).State} {D : Dist (DasRound.impl f).State} {stTro : TroInst}
    (hval : (DasRound.impl f).sem.ValidState st)
    (hvalTro : (@troInstSem _ _ _ (Das.troConfig f)).ValidState stTro)
    (hrel : DasRoundRefineTro f st stTro)
    (hquorums : ReconstructionQuorumsAreWeak)
    (hreveal : ∀ e, AsksRevealable st.asks e → st.asks.evalOf e = none →
      @TroRefinesLocalSteps _ _ _ (Das.troConfig f)
        (DasRound.impl f).State (DasRoundRefineTro f) stTro
        ((DasRound.impl f).asksAdversaryDist (asksRevealDist e st.asks) st))
    (hstep : (DasRound.impl f).LocalProbStep st D) :
    @TroRefinesLocalSteps _ _ _ (Das.troConfig f)
      (DasRound.impl f).State (DasRoundRefineTro f) stTro D := by
  have liftOrdered {D : Dist (DasRound.impl f).State}
      (h : RefinesLocalSteps' (@troInstProbLSem _ _ _ (Das.troConfig f))
        (DasRoundRefineTro f) stTro D) :
      @TroRefinesLocalSteps _ _ _ (Das.troConfig f)
        (DasRound.impl f).State (DasRoundRefineTro f) stTro D :=
    @refinesLocalSteps_to_troRefinesLocalSteps _ _ _ (Das.troConfig f)
      (DasRound.impl f).State (DasRoundRefineTro f) stTro D h
  cases hstep with
  | localStep hpart hhonest =>
      exact liftOrdered (das_round_refine_l_step_single f
        (das_round_refine_localStep f _ hrel))
  | asksActivate hpart hhonest =>
      exact liftOrdered (das_round_refine_l_step_single f
        (das_round_refine_asksActivate f _ hrel))
  | asksDeal hpart hhonest =>
      exact liftOrdered (das_round_refine_l_step_single f
        (das_round_refine_asksDeal f _ hrel))
  | asksReconstruct hpart hhonest =>
      exact liftOrdered (das_round_refine_l_step_single f
        (das_round_refine_asksReconstruct f _ hrel))
  | asksCallEval hpart hhonest =>
      exact liftOrdered (das_round_refine_l_step_single f
        (das_round_refine_asksCallEval f _ hrel))
  | asksDelivDeal hpart hhonest hactivation hdeal =>
      exact liftOrdered (das_round_refine_l_step_single f
        (das_round_refine_asksDelivDeal f _ _ hrel))
  | asksDelivEval hpart hhonest hcall heval =>
      exact liftOrdered (das_round_refine_l_step_single f
        (das_round_refine_asksDelivEval f _ _ _ hrel))
  | rbcActivate hpart hhonest =>
      exact liftOrdered (das_round_refine_l_step_single f
        (das_round_refine_rbcActivate f _ hrel))
  | rbcBroadcast hpart hhonest =>
      exact liftOrdered (das_round_refine_l_step_single f
        (das_round_refine_rbcBroadcast f _ hval hrel hpart hhonest))
  | rbcDeliver hpart hhonest hactivation hvalue =>
      exact liftOrdered (das_round_refine_l_step_single f
        (das_round_refine_rbcDeliver f _ _ _ hrel))
  | icgVote hpart hhonest =>
      exact liftOrdered (das_round_refine_l_step_single f
        (das_round_refine_icgVote f _ hrel))
  | icgOutput hcore hcover hpart hhonest hnone hcoreOut houtCover hvotes =>
      exact liftOrdered (das_round_refine_l_step_single f
        (das_round_refine_icgOutput f _ _ hrel))
  | asksAdversary hadv =>
      cases hadv with
      | dealByz hpart hbyz hfresh hbound =>
          exact liftOrdered (by
            simpa [TroImpl.asksAdversaryDist] using
              das_round_refine_l_step_single f
                (das_round_refine_asksDealByz f _ _ _ hval hrel hpart hbyz hfresh hbound))
      | reconsByz hpart hbyz hdealer =>
          exact liftOrdered (by
            simpa [TroImpl.asksAdversaryDist] using
              das_round_refine_l_step_single f
                (das_round_refine_asksReconstructByz f _ _ hrel))
      | reveal hpre hnone =>
          exact hreveal _ hpre hnone
  | rbcAdversary hadv =>
      cases hadv with
      | broadcastByz hpart hbyz hnone =>
          exact liftOrdered
            (das_round_refine_rbcAdversary f _ _ _ hval hrel hpart hbyz hnone)
  | icgAdversary hadv =>
      cases hadv with
      | setCore hnone hquorum hsubset hvotes =>
          exact liftOrdered
            (das_round_refine_icgSetCore f _ hval hvalTro hrel hnone hquorum hsubset hvotes)
      | setCover hnone hquorum hsubset hvotes =>
          exact liftOrdered
            (das_round_refine_icgSetCover f _ hval hvalTro hrel hquorums hnone hquorum
              hsubset hvotes)

/-- One implementation-local step refines TRO under the source quorum configuration. -/
private theorem das_round_refine_l_step_with_assump
    [Byzantine.ConsensusAssump]
    {st : (DasRound.impl f).State} {D : Dist (DasRound.impl f).State} {stTro : TroInst}
    (hval : (DasRound.impl f).sem.ValidState st)
    (hvalTro : (@troInstSem _ _ _ (Das.troConfig f)).ValidState stTro)
    (hrel : DasRoundRefineTro f st stTro)
    (hquorums : ReconstructionQuorumsAreWeak)
    (hstep : (DasRound.impl f).LocalProbStep st D) :
    @TroRefinesLocalSteps _ _ _ (Das.troConfig f)
      (DasRound.impl f).State (DasRoundRefineTro f) stTro D := by
  apply das_round_refine_l_step_with_reveal f hval hvalTro hrel hquorums
  · intro e hreveal hnone
    apply das_round_refine_asksReveal_with_rank f e hval hrel hreveal hnone
    intro dealer proposer cover value deals he hcover hproposer hrbc hdealer hnodup hweak hothers
    subst e
    exact das_round_refine_asksReveal_rank f dealer proposer hval hvalTro hrel hquorums
      hreveal hnone hcover hproposer hrbc hdealer hnodup hweak hothers
  · exact hstep

/-- Source-form local refinement: the standard honest-node count supplies the Byzantine consensus
assumption used by the weak-quorum arguments. -/
theorem das_round_refine_l_step
    (honest_node_2f_plus_1 :
      (participants.filter (Byzantine.nodeAssump · = .honest)).length = 2 * f + 1)
    {st : (DasRound.impl f).State} {D : Dist (DasRound.impl f).State} {stTro : TroInst}
    (hval : (DasRound.impl f).sem.ValidState st)
    (hvalTro : (@troInstSem _ _ _ (Das.troConfig f)).ValidState stTro)
    (hrel : DasRoundRefineTro f st stTro)
    (hquorums : ReconstructionQuorumsAreWeak)
    (hstep : (DasRound.impl f).LocalProbStep st D) :
    @TroRefinesLocalSteps _ _ _ (Das.troConfig f)
      (DasRound.impl f).State (DasRoundRefineTro f) stTro D := by
  let _ : Byzantine.ConsensusAssump :=
    Byzantine.standard_assump f honest_node_2f_plus_1
  exact das_round_refine_l_step_with_assump f hval hvalTro hrel hquorums hstep

/-- One Das et al. round implements the threshold ranking oracle. -/
def dasRoundRefinement
    (honest_node_2f_plus_1 :
      (participants.filter (Byzantine.nodeAssump · = .honest)).length = 2 * f + 1)
    (hquorums : ReconstructionQuorumsAreWeak) :
    @TroRefinement _ _ _ _ _ _ (Das.troConfig f) (DasRound.impl f) := by
  letI : TroConfig := Das.troConfig f
  exact {
    refine := DasRoundRefineTro f
    refine_init := das_round_refine_init f
    refine_add_valid_vote := by
      intro nid v st stTro hval hvalTro hrel hpart hhonest
      exact das_round_refine_add_valid_vote f hval hvalTro hrel hpart hhonest
    propose_pre_iff := by
      intro nid st stTro hval hvalTro hrel hpart hhonest
      exact das_round_propose_pre_iff f hval hvalTro hrel hpart hhonest
    refine_propose := by
      intro nid v st stTro hval hvalTro hrel hpart hhonest hpre
      exact das_round_refine_propose f hval hvalTro hrel hpart hhonest hpre
    deliver_allowed := by
      intro nid out st stTro hval hvalTro hrel hpart hhonest htry
      exact das_round_deliver_allowed f hval hvalTro hrel hpart hhonest htry
    refine_deliver := by
      intro nid out st stTro hval hvalTro hrel hpart hhonest htry
      exact das_round_refine_deliver f hval hvalTro hrel hpart hhonest htry
    refine_local := by
      intro st stTro D hval hvalTro hrel hstep
      exact das_round_refine_l_step f honest_node_2f_plus_1 hval hvalTro hrel hquorums hstep
  }

end DasRound
