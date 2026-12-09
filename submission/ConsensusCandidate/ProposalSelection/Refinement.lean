import ConsensusCandidate.ProposalSelection.HonestBroadcasts
import ConsensusCandidate.ProposalSelection.ApplicationState
import Consensus.Support.Safety

namespace ConsensusCandidate.ProposalSelection

open Semantics Byzantine

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig]

attribute [local instance_reducible] withReliableBroadcast

private def Honest (n : ℕ) : Prop := n ∈ participants ∧ nodeIsByz n = false

private abbrev State (f : ℕ) := (withReliableBroadcast f).State

private def selectedAt (f : ℕ) (st : State f) (n : ℕ) : Option ConsensusVal :=
  ((withReliableBroadcast f).node st n).selected (List.range (3 * f + 1))

private def Selections (f : ℕ) (st : State f) (v : ConsensusVal) : Prop :=
  ∃ n, Honest n ∧ selectedAt f st n = some v

private def WireProposal (st : RbcState) (n : ℕ) (v : ConsensusVal) : Prop :=
  ∃ bytes, st.valueOf (n, [0]) = some bytes ∧ ConsensusValSerial.decode bytes = some v

/-- External application inputs and returns are mirrored by the abstract state.
Proposal bytes are related once their reliable broadcast is initiated. -/
structure MvaLink (f : ℕ) (st : State f) (abstract : MvaState) : Prop where
  proposed : ∀ n v, Honest n →
    (((withReliableBroadcast f).node st n).ownProposal = some v ↔ (n, v) ∈ abstract.proposals)
  validVotes : ∀ n v, Honest n →
    (v ∈ ((withReliableBroadcast f).node st n).validVotes ↔ (n, v) ∈ abstract.validVotes)
  returned : ∀ n, Honest n →
    (((withReliableBroadcast f).node st n).hasReturned = true ↔ n ∈ abstract.returns)
  wire : ∀ n v, WireProposal st.2 n v → (n, v) ∈ abstract.proposals
  selected : ∀ v, Selections f st v ↔ abstract.value = some v

private theorem selected_proposed {f : ℕ} {st : State f}
    (hv : (withReliableBroadcast f).sem.ValidState st)
    (n : ℕ) {v : ConsensusVal} (hs : selectedAt f st n = some v) :
    ∃ sender, WireProposal st.2 sender v := by
  obtain ⟨_, winner, _, _, hp⟩ := selected_evidence hs
  obtain ⟨before, after, heq, _⟩ := List.lookup_eq_some_iff.1 hp
  refine ⟨winner.1, (reachable_node_observation f hv n).proposals _ _ ?_⟩
  simp [heq]

private theorem prop_from_broadcast {s : Node} {payload : ByteString} {v : ConsensusVal}
    (h : ([0], payload) ∈ s.broadcasts) (hd : ConsensusValSerial.decode payload = some v) :
    s.ownProposal = some v := by
  rcases List.mem_append.1 h with hm | hm
  · cases heq : s.ownProposal with
    | none => simp [heq] at hm
    | some value =>
      simp only [heq, Option.map_some, Option.toList_some, List.mem_singleton, Prod.mk.injEq,
        true_and] at hm
      rw [hm, ConsensusValSerial.decode_encode] at hd
      exact hd
  · have bad := (List.mem_filter.1 hm).2
    simp at bad

private theorem local_wire {f : ℕ} {st : State f} {D : Dist (State f)}
    {e : State f × ℚ} (h : (withReliableBroadcast f).LocalProbStep st D) (he : e ∈ D)
    {sM : MvaState} (rel : MvaLink f st sM) :
    ∃ X : MvaState, mvaProbLSem.Reachable [(sM, 1)] [(X, 1)] ∧
      (∀ n v, Honest n → ((n, v) ∈ X.proposals ↔ (n, v) ∈ sM.proposals)) ∧
      X.validVotes = sM.validVotes ∧ X.returns = sM.returns ∧ X.value = sM.value ∧
      (∀ n v, WireProposal e.1.2 n v → (n, v) ∈ X.proposals) := by
  have same (hw : ∀ n v, WireProposal e.1.2 n v → (n, v) ∈ sM.proposals) :
      ∃ X : MvaState, mvaProbLSem.Reachable [(sM, 1)] [(X, 1)] ∧
        (∀ n v, Honest n → ((n, v) ∈ X.proposals ↔ (n, v) ∈ sM.proposals)) ∧
        X.validVotes = sM.validVotes ∧ X.returns = sM.returns ∧ X.value = sM.value ∧
        (∀ n v, WireProposal e.1.2 n v → (n, v) ∈ X.proposals) := by
    exact ⟨sM, .refl, fun _ _ _ => Iff.rfl, rfl, rfl, rfl, hw⟩
  cases h with
  | base hb =>
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
    exact same rel.wire
  | rbcDeliver _ _ _ _ =>
    rw [List.mem_singleton.1 he] at same ⊢
    exact same rel.wire
  | @rbcActivate actor _ _ _ =>
    rw [List.mem_singleton.1 he] at same ⊢
    apply same
    intro n v hw
    obtain ⟨bytes, hw, hd⟩ := hw
    apply rel.wire n v
    refine ⟨bytes, ?_, hd⟩
    simpa [MvaImplWithRBC.doRbcActivate, RbcState.valueOf, RbcState.inputs_activateAll] using hw
  | @rbcBroadcast actor _ hp hh =>
    rw [List.mem_singleton.1 he] at same ⊢
    apply same
    intro n v hw
    obtain ⟨bytes, hw, hd⟩ := hw
    change (st.2.broadcastAll actor ((withReliableBroadcast f).node st actor).broadcasts).valueOf
      (n, [0]) = some bytes at hw
    rcases broadcastAll_value_origin hw with hold | ⟨hn, hm⟩
    · exact rel.wire n v ⟨bytes, hold, hd⟩
    · change n = actor at hn
      subst n
      exact (rel.proposed actor v ⟨hp, hh⟩).1 (prop_from_broadcast hm hd)
  | rbcAdversary hb =>
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
    cases hb with
    | @broadcastByz actor tag payload _ hp hh hnone =>
      cases List.mem_singleton.1 hu
      have other : ∀ n v, ((n, [0]) : RbcId) ≠ (actor, tag) →
          WireProposal (st.2.broadcast (actor, tag) payload) n v → (n, v) ∈ sM.proposals := by
        intro n v hne ⟨bytes, hw, hd⟩
        rw [RbcState.valueOf_broadcast, if_neg hne] at hw
        exact rel.wire n v ⟨bytes, hw, hd⟩
      by_cases ht : tag = [0]
      · subst tag
        cases hdecode : ConsensusValSerial.decode payload with
        | none =>
          apply same
          intro n v hw
          by_cases hn : n = actor
          · subst n
            obtain ⟨bytes, hwire, hd⟩ := hw
            rw [RbcState.valueOf_broadcast, if_pos rfl] at hwire
            cases hwire
            rw [hdecode] at hd
            cases hd
          · exact other _ _ (fun h => hn (congrArg Prod.fst h)) hw
        | some value =>
          refine ⟨sM.propose actor value, single_reach mvaProbLSem (.byzPropose hp hh),
            ?_, rfl, rfl, rfl, ?_⟩
          · intro n v hn
            have hne : actor ≠ n := by
              intro h
              subst n
              rw [hn.2] at hh
              cases hh
            simp [MvaState.propose, hne.symm]
          · intro n v hw
            by_cases hn : n = actor
            · subst n
              obtain ⟨bytes, hwire, hd⟩ := hw
              rw [RbcState.valueOf_broadcast, if_pos rfl] at hwire
              cases hwire
              rw [hdecode] at hd
              cases hd
              exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (other _ _ (fun h => hn (congrArg Prod.fst h)) hw)
      · apply same
        intro n v hw
        exact other _ _ (fun h => ht (congrArg Prod.snd h).symm) hw

private theorem local_outcome {f : ℕ} [StandardConfig f] {st : State f} {D : Dist (State f)}
    {e : State f × ℚ} (hv : (withReliableBroadcast f).sem.ValidState st)
    (h : (withReliableBroadcast f).LocalProbStep st D) (he : e ∈ D)
    {sM : MvaState} (rel : MvaLink f st sM) :
    ∃ X : MvaState, mvaProbLSem.Reachable [(sM, 1)] [(X, 1)] ∧ MvaLink f e.1 X := by
  obtain ⟨X, hx, hprop, hvote, hreturns, hxValue, hwire⟩ := local_wire h he rel
  have happ : ∀ n, ((withReliableBroadcast f).node e.1 n).application =
      ((withReliableBroadcast f).node st n).application := fun n => (local_preserves_app h he n).1
  have props : ∀ n v, Honest n →
      (((withReliableBroadcast f).node e.1 n).ownProposal = some v ↔ (n, v) ∈ X.proposals) := by
    intro n v hh
    rw [hprop n v hh, ← rel.proposed n v hh]
    exact Iff.of_eq (congrArg (fun s : ApplicationState => s.ownProposal = some v) (happ n))
  have votes : ∀ n v, Honest n →
      (v ∈ ((withReliableBroadcast f).node e.1 n).validVotes ↔ (n, v) ∈ X.validVotes) := by
    intro n v hh
    rw [hvote, ← rel.validVotes n v hh]
    exact Iff.of_eq (congrArg (fun s : ApplicationState => v ∈ s.validVotes) (happ n))
  have returns : ∀ n, Honest n →
      (((withReliableBroadcast f).node e.1 n).hasReturned = true ↔ n ∈ X.returns) := by
    intro n hh
    rw [hreturns, ← rel.returned n hh]
    exact Iff.of_eq (congrArg (fun s : ApplicationState => s.returned = true) (happ n))
  have stage (Y : MvaState) (hp : Y.proposals = X.proposals) (hv : Y.validVotes = X.validVotes)
      (hr : Y.returns = X.returns) (hsel : ∀ v, Selections f e.1 v ↔ Y.value = some v) :
      MvaLink f e.1 Y :=
    ⟨fun n v hh => by simpa only [hp] using props n v hh,
      fun n v hh => by simpa only [hv] using votes n v hh,
      fun n hh => by simpa only [hr] using returns n hh,
      fun n v hw => by simpa only [hp] using hwire n v hw, hsel⟩
  have forward : ∀ v, X.value = some v → Selections f e.1 v := by
    intro v hval
    obtain ⟨n, hn, hchosen⟩ := (rel.selected v).2 (hxValue.symm.trans hval)
    exact ⟨n, hn, (local_preserves_app h he n).2.selected hchosen⟩
  have newValid : (withReliableBroadcast f).sem.ValidState e.1 := .step hv (.ofLocal h he)
  have unique : ∀ a b, Selections f e.1 a → Selections f e.1 b → a = b := by
    intro a b ⟨n, hn, ha⟩ ⟨m, hm, hb⟩
    exact reachable_selection_agreement newValid ha hb
  cases hopt : X.value with
  | some chosen =>
    refine ⟨X, hx, stage X rfl rfl rfl fun v => ⟨?_, forward v⟩⟩
    intro hsel
    exact hopt.trans (congrArg some (unique chosen v (forward chosen hopt) hsel))
  | none =>
    by_cases hchoice : ∃ v, Selections f e.1 v
    · obtain ⟨v, hchosen⟩ := hchoice
      obtain ⟨n, hn, hs⟩ := hchosen
      have hchosen : Selections f e.1 v := ⟨n, hn, hs⟩
      obtain ⟨sender, hw⟩ := selected_proposed newValid n hs
      have hpr : v ∈ X.proposals.map Prod.snd :=
        List.mem_map.2 ⟨(sender, v), hwire sender v hw, rfl⟩
      have hset := single_reach mvaProbLSem (.setValue hopt hpr)
      refine ⟨X.setValue v, hx.trans hset, stage _ rfl rfl rfl ?_⟩
      intro b
      change Selections f e.1 b ↔ some v = some b
      exact ⟨fun hb => congrArg some (unique v b hchosen hb), fun hb => (Option.some.inj hb) ▸ hchosen⟩
    · refine ⟨X, hx, stage X rfl rfl rfl
        (fun v => ⟨fun hv => (hchoice ⟨v, hv⟩).elim, forward v⟩)⟩


private theorem distribute_refinement {f : ℕ} {D : Dist (State f)} (sM : MvaState)
    (valid : DistProbValid D)
    (sim : ∀ e ∈ D, ∃ t, mvaProbLSem.Reachable [(sM, 1)] [(t, 1)] ∧ MvaLink f e.1 t) :
    RefinesLocalSteps (MvaLink f) sM D := by
  have distribute : ∀ L : Dist (State f),
      (∀ e ∈ L, ∃ t, mvaProbLSem.Reachable [(sM, 1)] [(t, 1)] ∧ MvaLink f e.1 t) →
      ∃ M : Dist MvaState, mvaProbLSem.Reachable (L.map fun e => (sM, e.2)) M ∧
        List.Forall₂ (fun e z => MvaLink f e.1 z.1 ∧ e.2 = z.2) L M := by
    intro L
    induction L with
    | nil => intro; exact ⟨[], .refl, .nil⟩
    | cons e L ih =>
      intro h
      obtain ⟨t, ht, rel⟩ := h e List.mem_cons_self
      obtain ⟨M, hM, hrel⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      have scale := ProbSemantics.reachable_dist_scaling e.2 ht
      have h₁ : mvaProbLSem.Reachable [(sM, e.2)] [(t, e.2)] := by simpa using scale
      exact ⟨(t, e.2) :: M, mvaProbLSem.reachable_dist_app h₁ hM, .cons ⟨rel, rfl⟩ hrel⟩
  obtain ⟨M, hM, hrel⟩ := distribute D sim
  refine ⟨M, Relation.ReflTransGen.trans ?_ hM, hrel⟩
  refine .single ?_
  have hs := ProbSemantics.Step.split (P := mvaProbLSem) (s := (sM, 1))
    (d1 := []) (d2 := []) (l := D.map Prod.snd) rfl ?_ valid.2
  · simpa [Function.comp_def] using hs
  · intro q hq
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hq
    exact valid.1 e he

private theorem selectedAt_addValidVote (f : ℕ) (st : State f) (actor n : ℕ) (v : ConsensusVal) :
    selectedAt f ((withReliableBroadcast f).doAddValidVote actor v st) n = selectedAt f st n := by
  unfold selectedAt MvaImplWithRBC.doAddValidVote MvaImplWithRBC.lift
  simp only [MvaImplWithRBC.node, Prod.fst]
  rw [MvaImpl.node_doAddValidVote]
  split <;> (first | subst n | skip) <;> rfl

private theorem selectedAt_propose (f : ℕ) (st : State f) (actor n : ℕ) (v : ConsensusVal) :
    selectedAt f ((withReliableBroadcast f).doPropose actor v st) n = selectedAt f st n := by
  unfold selectedAt MvaImplWithRBC.doPropose MvaImplWithRBC.lift
  simp only [MvaImplWithRBC.node, Prod.fst]
  rw [MvaImpl.node_doPropose]
  split <;> (first | subst n | skip) <;> rfl

private theorem selectedAt_return (f : ℕ) (st : State f) (actor n : ℕ) :
    selectedAt f ((withReliableBroadcast f).doReturn actor st) n = selectedAt f st n := by
  unfold selectedAt MvaImplWithRBC.doReturn MvaImplWithRBC.lift
  simp only [MvaImplWithRBC.node, Prod.fst]
  rw [MvaImpl.node_doReturn]
  split <;> (first | subst n | skip) <;> rfl

private theorem link_init (f : ℕ) : MvaLink f (withReliableBroadcast f).init MvaState.init := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n v hh
    simp [MvaState.init, MvaImplWithRBC.init, MvaImpl.node, MvaImpl.init, withReliableBroadcast]
  · intro n v hh
    simp [MvaState.init, MvaImplWithRBC.init, MvaImpl.node, MvaImpl.init, withReliableBroadcast]
  · intro n hh
    simp [MvaState.init, MvaImplWithRBC.init, MvaImpl.node, MvaImpl.init, withReliableBroadcast]
  · intro n v ⟨bytes, hb, _⟩
    change RbcState.init.valueOf _ = _ at hb
    simp [RbcState.init, RbcState.valueOf] at hb
  · intro v
    refine ⟨?_, fun h => by cases h⟩
    intro ⟨n, hn, h⟩
    have no_choice : ∀ l : List ℕ,
        ({ } : Node).selected l = none := by
      intro l
      cases l <;> rfl
    change ({} : Node).selected _ = some v at h
    rw [no_choice] at h
    cases h

private theorem link_addValidVote {f : ℕ} {st : State f} {sM : MvaState}
    (rel : MvaLink f st sM) (actor : ℕ) (value : ConsensusVal) :
    MvaLink f ((withReliableBroadcast f).doAddValidVote actor value st) (sM.addValidVote actor value) := by
  refine ⟨?_, ?_, ?_, rel.wire, ?_⟩
  · intro n v hh
    change ((withReliableBroadcast f).base.node ((withReliableBroadcast f).base.doAddValidVote actor value st.1) n).ownProposal = some v ↔ _
    rw [MvaImpl.node_doAddValidVote]
    split <;> (first | subst n | skip) <;> exact rel.proposed _ _ hh
  · intro n v hh
    change v ∈ ((withReliableBroadcast f).base.node ((withReliableBroadcast f).base.doAddValidVote actor value st.1) n).validVotes ↔ _
    rw [MvaImpl.node_doAddValidVote]
    split
    · subst n
      change v ∈ value :: ((withReliableBroadcast f).node st actor).validVotes ↔
        (actor, v) ∈ (actor, value) :: sM.validVotes
      simp [rel.validVotes actor v hh]
    · rename_i hne
      simpa [MvaState.addValidVote, hne] using rel.validVotes n v hh
  · intro n hh
    change ((withReliableBroadcast f).base.node ((withReliableBroadcast f).base.doAddValidVote actor value st.1) n).hasReturned = true ↔ _
    rw [MvaImpl.node_doAddValidVote]
    split <;> (first | subst n | skip) <;> exact rel.returned _ hh
  · intro v
    simpa only [Selections, selectedAt_addValidVote, MvaState.addValidVote] using rel.selected v

private theorem link_propose {f : ℕ} {st : State f} {sM : MvaState}
    (rel : MvaLink f st sM) (actor : ℕ) (value : ConsensusVal) (hh : Honest actor) :
    MvaLink f ((withReliableBroadcast f).doPropose actor value st)
      (if actor ∈ sM.proposals.map Prod.fst then sM else sM.propose actor value) := by
  let X := if actor ∈ sM.proposals.map Prod.fst then sM else sM.propose actor value
  have hx : X.validVotes = sM.validVotes ∧ X.returns = sM.returns ∧ X.value = sM.value ∧
      sM.proposals ⊆ X.proposals := by
    dsimp only [X]
    split
    · exact ⟨rfl, rfl, rfl, List.Subset.refl _⟩
    · exact ⟨rfl, rfl, rfl, List.subset_cons_self _ _⟩
  change MvaLink f _ X
  refine ⟨?_, ?_, ?_, fun n v h => hx.2.2.2 (rel.wire n v h), ?_⟩
  · intro n v hn
    change ((withReliableBroadcast f).base.node ((withReliableBroadcast f).base.doPropose actor value st.1) n).ownProposal = some v ↔ _
    rw [MvaImpl.node_doPropose]
    split
    · subst n
      change (((withReliableBroadcast f).node st actor).ownProposal.or (some value)) = some v ↔ _
      by_cases ha : actor ∈ sM.proposals.map Prod.fst
      · obtain ⟨⟨n, prior⟩, hm, heq⟩ := List.mem_map.1 ha
        dsimp only at heq
        subst n
        have hprior := (rel.proposed actor prior hh).2 hm
        rw [hprior]
        simpa [X, ha, hprior] using rel.proposed actor v hh
      · have empty : ((withReliableBroadcast f).node st actor).ownProposal = none := by
          cases h : ((withReliableBroadcast f).node st actor).ownProposal with
          | none => rfl
          | some prior =>
            exact (ha (List.mem_map.2 ⟨(actor, prior), (rel.proposed actor prior hh).1 h, rfl⟩)).elim
        have absent : (actor, v) ∉ sM.proposals := fun hp =>
          ha (List.mem_map.2 ⟨(actor, v), hp, rfl⟩)
        simp [X, ha, empty, MvaState.propose, absent, eq_comm]
    · rename_i hne
      by_cases ha : actor ∈ sM.proposals.map Prod.fst
      · simpa [X, ha] using rel.proposed n v hn
      · simpa [X, ha, MvaState.propose, hne] using rel.proposed n v hn
  · intro n v hn
    rw [hx.1]
    change v ∈ ((withReliableBroadcast f).base.node ((withReliableBroadcast f).base.doPropose actor value st.1) n).validVotes ↔ _
    rw [MvaImpl.node_doPropose]
    split <;> (first | subst n | skip) <;> exact rel.validVotes _ _ hn
  · intro n hn
    rw [hx.2.1]
    change ((withReliableBroadcast f).base.node ((withReliableBroadcast f).base.doPropose actor value st.1) n).hasReturned = true ↔ _
    rw [MvaImpl.node_doPropose]
    split <;> (first | subst n | skip) <;> exact rel.returned _ hn
  · intro v
    rw [hx.2.2.1]
    simpa only [Selections, selectedAt_propose] using rel.selected v

private theorem link_return {f : ℕ} {st : State f} {sM : MvaState}
    (rel : MvaLink f st sM) (actor : ℕ) :
    MvaLink f ((withReliableBroadcast f).doReturn actor st) (sM.addReturn actor) := by
  refine ⟨?_, ?_, ?_, rel.wire, ?_⟩
  · intro n v hh
    change ((withReliableBroadcast f).base.node ((withReliableBroadcast f).base.doReturn actor st.1) n).ownProposal = some v ↔ _
    rw [MvaImpl.node_doReturn]
    split <;> (first | subst n | skip) <;> exact rel.proposed _ _ hh
  · intro n v hh
    change v ∈ ((withReliableBroadcast f).base.node ((withReliableBroadcast f).base.doReturn actor st.1) n).validVotes ↔ _
    rw [MvaImpl.node_doReturn]
    split <;> (first | subst n | skip) <;> exact rel.validVotes _ _ hh
  · intro n hh
    change ((withReliableBroadcast f).base.node ((withReliableBroadcast f).base.doReturn actor st.1) n).hasReturned = true ↔ _
    rw [MvaImpl.node_doReturn]
    split
    · subst n
      exact ⟨fun _ => List.mem_cons_self, fun _ => rfl⟩
    · rename_i hne
      simpa [MvaState.addReturn, hne] using rel.returned n hh
  · intro v
    simpa only [Selections, selectedAt_return, MvaState.addReturn] using rel.selected v

/-- The independent agreement protocol refines the MVA specification over
reliable broadcast. -/
def refinement (f : ℕ) [StandardConfig f] : MvaWithRBCRefinement (withReliableBroadcast f) where
  refine := MvaLink f
  refine_init := link_init f
  refine_add_valid_vote n v _ _ _ _ h _ _ := link_addValidVote h n v
  refine_propose n v _ _ _ _ h hp hh := link_propose h n v ⟨hp, hh⟩
  refine_local _ sM D hv _ h step :=
    distribute_refinement sM ((withReliableBroadcast f).localProbStep_valid step)
      (fun _ he => local_outcome hv step he h)
  refine_try_return n v _ _ _ _ h hp hh hret := by
    obtain ⟨hchosen, hvalid⟩ := result_selected hret
    exact ⟨(h.selected v).1 ⟨n, ⟨hp, hh⟩, hchosen⟩, (h.validVotes n v ⟨hp, hh⟩).1 hvalid,
      link_return h n⟩

/-- The same refinement verifies results of the message-passing executable. -/
def networkRefinement (f : ℕ) [StandardConfig f] :
    MvaRefinement (withReliableBroadcast f).withBracha :=
  (refinement f).toMvaRefinement

theorem network_agreement (f : ℕ) [StandardConfig f] :
    Consensus.Agreement (withReliableBroadcast f).withBracha :=
  (networkRefinement f).agreement

theorem network_validity (f : ℕ) [StandardConfig f] :
    Consensus.Validity (withReliableBroadcast f).withBracha (networkRefinement f) :=
  (networkRefinement f).validity

end ConsensusCandidate.ProposalSelection
