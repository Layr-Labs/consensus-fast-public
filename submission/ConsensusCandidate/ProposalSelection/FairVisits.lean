import ConsensusCandidate.ProposalSelection.LocalProgress
import Consensus.Support.NetworkFairness

namespace ConsensusCandidate.ProposalSelection

open Semantics Byzantine MvaImplWithRBC

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [AsksConfig]

private abbrev J (f : ℕ) := withReliableBroadcast f
private abbrev Net (f : ℕ) := (J f).withBracha

attribute [local instance_reducible] withReliableBroadcast

private theorem cursor_deliver (s : Node) (committee : List ℕ) (id : RbcId) (payload : ByteString) :
    (s.deliver committee id payload).cursor = s.cursor := by
  unfold Node.deliver
  split
  · rfl
  · split
    · split <;> rfl
    · split
      · split <;> rfl
      · rfl

private theorem cursor_progress (s : Node) (committee : List ℕ) (msg : Message) :
    (s.receiveProgress committee msg).cursor = s.cursor := by
  unfold Node.receiveProgress
  split
  · rfl
  · split <;> rfl

private theorem cursor_send (f : ℕ) (n : ℕ) (s : Node × BrachaNode) :
    (((J f).brachaSend n s).1.1 : Node).cursor = s.1.cursor := by
  have fold (l : List (RbcId × ByteString)) (u : Node) :
      (l.foldl (fun t q => t.deliver (List.range (3 * f + 1)) q.1 q.2) u).cursor = u.cursor := by
    induction l generalizing u with
    | nil => rfl
    | cons head tail ih =>
      exact (ih _).trans (cursor_deliver _ _ _ _)
  exact fold _ _

private theorem cursor_handle (f n : ℕ) (msg : Message) (s : Node × BrachaNode) :
    (((J f).brachaHandleMsg n msg s).1 : Node).cursor = s.1.cursor := by
  unfold MvaImplWithRBC.brachaHandleMsg
  split
  · rfl
  · exact cursor_progress _ _ _
  · rfl

private theorem cursor_change {f : ℕ} {s t : (Net f).State}
    (step : (Net f).sem.step s t) (n : ℕ) :
    (((Net f).node t n).1 : Node).cursor + s.localStepCountOf n =
      (((Net f).node s n).1 : Node).cursor + t.localStepCountOf n := by
  cases step with
  | addValidVote =>
    rw [MvaImpl.node_doAddValidVote]
    split <;> (first | subst n | skip) <;> rfl
  | propose =>
    rw [MvaImpl.node_doPropose]
    split <;> (first | subst n | skip) <;> rfl
  | «return» =>
    rw [MvaImpl.node_doReturn]
    split <;> (first | subst n | skip) <;> rfl
  | ofLocal h he =>
    cases h with
    | @localStep actor _ _ _ =>
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hu
      rw [MvaImpl.node_doLocalStep]
      split
      · subst n
        change a.1.cursor + s.localStepCountOf actor = _ + _
        simp [Node.advance_cursor ha, MvaImpl.doLocalStep, NetState.localStepCountOf]
        omega
      · rename_i hne
        simp [MvaImpl.doLocalStep, NetState.localStepCountOf, Finmap.lookup_insert_of_ne _ hne]
    | @send actor _ _ _ =>
      rw [List.mem_singleton.1 he, MvaImpl.node_doSend]
      split
      · subst n
        exact congrArg (· + s.localStepCountOf actor) (cursor_send f actor _)
      · rfl
    | @deliver actor msg _ _ _ _ =>
      rw [List.mem_singleton.1 he, MvaImpl.node_doDeliver]
      split
      · subst n
        exact congrArg (· + s.localStepCountOf actor) (cursor_handle f actor msg _)
      · rfl
    | asksAdversary =>
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 he
      rfl
    | _ =>
      rw [List.mem_singleton.1 he]
      first
      | rfl
      | simp only [MvaImpl.node_doAsksActivate, MvaImpl.node_doAsksDeal, MvaImpl.node_doAsksReconstruct,
          MvaImpl.node_doAsksCallEval, MvaImpl.node_doCrhCallEval, MvaImpl.node_doAsksDelivDeal,
          MvaImpl.node_doAsksDelivEval, MvaImpl.node_doCrhDelivEval]
        split <;> (first | subst n | skip) <;> rfl

theorem cursor_counts {f : ℕ} {s : (Net f).State} (hs : (Net f).sem.ValidState s) (n : ℕ) :
    (((Net f).node s n).1 : Node).cursor = s.localStepCountOf n := by
  induction hs with
  | init =>
    simp [MvaImpl.sem, MvaImpl.init, MvaImpl.node, NetState.localStepCountOf, J, withReliableBroadcast]
  | step _ step ih =>
    have ch := cursor_change step n
    omega

private theorem local_crossing {f cutoff : ℕ} {s t : (Net f).State}
    (hr : (Net f).sem.Reachable s t) (n : ℕ)
    (lo : s.localStepCountOf n ≤ cutoff) (hi : cutoff < t.localStepCountOf n) :
    ∃ u, ∃ e ∈ (Net f).localStep n ((Net f).node u n),
      (Net f).sem.Reachable s u ∧ u.localStepCountOf n = cutoff ∧
      (Net f).sem.Reachable ((Net f).doLocalStep n e.1 u) t := by
  induction hr with
  | refl => omega
  | @tail u t hsu step ih =>
    by_cases hu : cutoff < u.localStepCountOf n
    · obtain ⟨v, e, he, hsv, hc, hvt⟩ := ih hu
      exact ⟨v, e, he, hsv, hc, hvt.tail step⟩
    · rcases (Net f).localStepCountOf_step step n with hcount | ⟨⟨e, he, rfl⟩, _, _⟩
      · omega
      · have hincr : ((Net f).doLocalStep n e.1 u).localStepCountOf n =
            u.localStepCountOf n + 1 := by
          simp [MvaImpl.doLocalStep, NetState.localStepCountOf]
        refine ⟨u, e, he, hsu, ?_, .refl⟩
        omega

private theorem local_count_mono {f : ℕ} {s t : (Net f).State}
    (hr : (Net f).sem.Reachable s t) (n : ℕ) : s.localStepCountOf n ≤ t.localStepCountOf n := by
  induction hr with
  | refl => exact Nat.le_refl _
  | @tail u v hr step ih =>
    rcases (Net f).localStepCountOf_step step n with h | ⟨⟨a, _, rfl⟩, _, _⟩
    · omega
    · have hincr : ((Net f).doLocalStep n a.1 u).localStepCountOf n =
          u.localStepCountOf n + 1 := by
        simp [MvaImpl.doLocalStep, NetState.localStepCountOf]
      omega

private theorem fair_local_counts {f : ℕ} {m : ℕ → List (Dist (Net f).State)}
    {bigStep smallStep : ℕ} (fair : FairNetworkTrace (Net f) m bigStep smallStep) (count : ℕ) :
    BoundedEventual m (fun s t => ∀ n ∈ participants, nodeIsByz n = false →
      s.localStepCountOf n + count ≤ t.localStepCountOf n) (count * smallStep) := by
  induction count with
  | zero =>
    intro k j e he t ht n _ _
    simpa using local_count_mono (segment_trace_subtree_single_root fair.sgt he _ ht) n
  | succ count ih =>
    rw [Nat.succ_mul]
    have one : BoundedEventual m (fun s t => ∀ n, n ∈ participants ∧ nodeIsByz n = false →
        s.localStepCountOf n < t.localStepCountOf n) smallStep :=
      bounded_eventual_forall_with_cond.1 (fun n hn => fair.progress .localStep n hn.1 hn.2)
    refine bounded_eventual_bounded_eventual fair.sgt ?_ ih one
    intro s t u _ _ _ h1 h2 n hn hh
    have ha := h1 n hn hh
    have hb := h2 n ⟨hn, hh⟩
    omega

/-- Fair local scheduling visits each proposal owner within one complete pass
of the public committee. -/
theorem fair_owner_visit {f : ℕ} [StandardConfig f] {m : ℕ → List (Dist (Net f).State)}
    {bigStep smallStep : ℕ} (fair : FairNetworkTrace (Net f) m bigStep smallStep) :
    BoundedEventual m (fun s t => ∀ n ∈ participants, nodeIsByz n = false →
      ∀ owner ∈ participants, ∃ u, ∃ e ∈ (Net f).localStep n ((Net f).node u n),
        (Net f).sem.Reachable s u ∧
        (((Net f).node u n).1 : Node).cursor % (3 * f + 1) = owner ∧
        (Net f).sem.Reachable ((Net f).doLocalStep n e.1 u) t) ((3 * f + 1) * smallStep) := by
  refine bounded_eventual_imp fair.sgt ?_ (fair_local_counts fair (3 * f + 1))
  intro s t hs hr counts n hn hh owner ho
  let period := 3 * f + 1
  let offset := (owner + period - (s.localStepCountOf n % period)) % period
  have positive : 0 < period := by dsimp [period]; omega
  have howner : owner < period := by
    rw [StandardConfig.participants_eq (f := f)] at ho
    exact List.mem_range.1 ho
  have hoffset : offset < period := Nat.mod_lt _ positive
  have shifted : (s.localStepCountOf n + offset) % period = owner := by
    have h₁ := Nat.mod_lt (s.localStepCountOf n) positive
    let d := owner + period - s.localStepCountOf n % period
    have hsum : s.localStepCountOf n % period + d = owner + period := by
      dsimp [d]
      omega
    change (s.localStepCountOf n + d % period) % period = owner
    calc
      _ = (s.localStepCountOf n % period + d % period) % period := by
        rw [Nat.add_mod, Nat.mod_mod]
      _ = (s.localStepCountOf n % period + d) % period := by
        conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
      _ = (owner + period) % period := congrArg (· % period) hsum
      _ = owner := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt howner]
  obtain ⟨u, e, he, hu, hc, ht⟩ := local_crossing hr n (cutoff := s.localStepCountOf n + offset)
    (by omega) (by have h := counts n hn hh; change s.localStepCountOf n + period ≤ _ at h; omega)
  exact ⟨u, e, he, hu, by rw [cursor_counts (valid_reach_valid hs hu), hc, shifted], ht⟩

end ConsensusCandidate.ProposalSelection
