import ConsensusCandidate.ProposalSelection.FairBallots
import ConsensusCandidate.ProposalSelection.UniformRound

namespace ConsensusCandidate.ProposalSelection

/-- Replication asks for the same ballots at the receiver. Additional ballots
are allowed, so every threshold reached by the source remains attainable. -/
structure BallotsReplicated (source receiver : RoundVotes) (committee : List ℕ) : Prop where
  estimates : ∀ sender ∈ committee, ∀ bit, (sender, bit) ∈ source.estimates →
    receiver.estimates.lookup sender = some bit
  preferences : ∀ sender ∈ committee, ∀ bit, (sender, bit) ∈ source.preferences →
    receiver.preferences.lookup sender = some bit
  finalVotes : ∀ sender ∈ committee, ∀ vote, (sender, vote) ∈ source.finalVotes →
    receiver.finalVotes.lookup sender = some vote

private theorem lookup_entry {α : Type} {l : List (ℕ × α)} {sender : ℕ} {value : α}
    (h : l.lookup sender = some value) : (sender, value) ∈ l := by
  obtain ⟨before, after, he, _⟩ := List.lookup_eq_some_iff.1 h
  simp [he]

private theorem lookup_of_filtered {α : Type} {l : List (ℕ × α)} {sender : ℕ} {value : α}
    {check : (ℕ × α) → Bool} (h : l.lookup sender = some value)
    (hc : check (sender, value) = true) : (l.filter check).lookup sender = some value := by
  induction l with
  | nil => cases h
  | cons e l ih =>
    obtain ⟨n, v⟩ := e
    by_cases hn : sender = n
    · subst n
      simp only [List.lookup_cons, beq_self_eq_true] at h
      cases h
      simp [hc]
    · have hb : (sender == n) = false := beq_eq_false_iff_ne.2 hn
      have hh : l.lookup sender = some value := by simpa [List.lookup_cons, hb] using h
      by_cases hd : check (n, v) = true
      · simpa [hd, List.lookup_cons, hb] using ih hh
      · simpa [hd] using ih hh

theorem quorum_by_subset {source target : List ℕ} {f : ℕ}
    (nd : source.Nodup) (sub : source ⊆ target) (h : hasQuorum f source = true) :
    hasQuorum f target = true :=
  decide_eq_true ((of_decide_eq_true h).trans (nd.length_le_of_subset sub))

private theorem blockers_by_subset {source target : List ℕ} {f : ℕ}
    (nd : source.Nodup) (sub : source ⊆ target) (h : hasBlockingSet f source = true) :
    hasBlockingSet f target = true :=
  decide_eq_true ((of_decide_eq_true h).trans (nd.length_le_of_subset sub))

theorem BallotsReplicated.supports {committee : List ℕ} {f : ℕ} {a b : RoundVotes}
    (replicated : BallotsReplicated a b committee) (hnd : committee.Nodup)
    {bit : Bool} (h : a.supports committee f bit = true) :
    b.supports committee f bit = true := by
  refine blockers_by_subset (voters_nodup _ _ _ hnd) ?_ h
  intro sender hm
  obtain ⟨hs, value, hv, hp⟩ := mem_voters_iff.1 hm
  exact mem_voters_iff.2 ⟨hs, value, replicated.estimates sender hs value (lookup_entry hv), hp⟩

theorem BallotsReplicated.estimate_quorum {committee : List ℕ} {f : ℕ} {a b : RoundVotes}
    (replicated : BallotsReplicated a b committee) (hnd : committee.Nodup) {p : Bool → Bool}
    (h : hasQuorum f (voters committee a.estimates p) = true) :
    hasQuorum f (voters committee b.estimates p) = true := by
  refine quorum_by_subset (voters_nodup _ _ _ hnd) ?_ h
  intro n hn
  obtain ⟨hs, value, hv, ha⟩ := mem_voters_iff.1 hn
  exact mem_voters_iff.2 ⟨hs, value, replicated.estimates n hs value (lookup_entry hv), ha⟩

theorem BallotsReplicated.preference_voters {committee : List ℕ} {f : ℕ} {a b : RoundVotes}
    (replicated : BallotsReplicated a b committee) (hnd : committee.Nodup) (p : Bool → Bool) :
    voters committee (a.eligiblePreferences committee f) p ⊆
      voters committee (b.eligiblePreferences committee f) p := by
  intro sender hm
  obtain ⟨hs, bit, hb, hp⟩ := mem_voters_iff.1 hm
  obtain ⟨hold, helig⟩ := List.mem_filter.1 (lookup_entry hb)
  have hlookup := replicated.preferences sender hs bit hold
  have hb' := lookup_of_filtered (check := fun entry => b.supports committee f entry.2) hlookup
    (replicated.supports hnd helig)
  exact mem_voters_iff.2 ⟨hs, bit, hb', hp⟩

theorem BallotsReplicated.preference_quorum {committee : List ℕ} {f : ℕ} {a b : RoundVotes}
    (replicated : BallotsReplicated a b committee) (hnd : committee.Nodup) {p : Bool → Bool}
    (h : hasQuorum f (voters committee (a.eligiblePreferences committee f) p) = true) :
    hasQuorum f (voters committee (b.eligiblePreferences committee f) p) = true :=
  quorum_by_subset (voters_nodup _ _ _ hnd) (replicated.preference_voters hnd p) h

private theorem nonempty_iff_mem {α : Type} {l : List α} :
    (!l.isEmpty) = true ↔ ∃ a, a ∈ l := by
  cases l <;> simp

theorem BallotsReplicated.final_voters {committee : List ℕ} {f : ℕ} {a b : RoundVotes}
    (replicated : BallotsReplicated a b committee) (hnd : committee.Nodup) (p : Option Bool → Bool) :
    voters committee (a.eligibleFinalVotes committee f) p ⊆
      voters committee (b.eligibleFinalVotes committee f) p := by
  intro sender hm
  obtain ⟨hs, vote, hv, hp⟩ := mem_voters_iff.1 hm
  obtain ⟨hold, helig⟩ := List.mem_filter.1 (lookup_entry hv)
  have hlookup := replicated.finalVotes sender hs vote hold
  have helig' : ((sender, vote) : ℕ × Option Bool) ∈ b.eligibleFinalVotes committee f := by
    refine List.mem_filter.2 ⟨lookup_entry hlookup, ?_⟩
    cases vote with
    | some bit =>
      exact quorum_by_subset (voters_nodup _ _ _ hnd) (replicated.preference_voters hnd _) helig
    | none =>
      dsimp only at helig ⊢
      simp only [Bool.and_eq_true]
      simp only [Bool.and_eq_true] at helig
      obtain ⟨⟨hq, h0⟩, h1⟩ := helig
      obtain ⟨zero, hzero⟩ := nonempty_iff_mem.1 h0
      obtain ⟨one, hone⟩ := nonempty_iff_mem.1 h1
      exact ⟨⟨quorum_by_subset (voters_nodup _ _ _ hnd) (replicated.preference_voters hnd _) hq,
        nonempty_iff_mem.2 ⟨zero, replicated.preference_voters hnd _ hzero⟩⟩,
        nonempty_iff_mem.2 ⟨one, replicated.preference_voters hnd _ hone⟩⟩
  exact mem_voters_iff.2 ⟨hs, vote, lookup_of_filtered hlookup (List.mem_filter.1 helig').2, hp⟩

theorem BallotsReplicated.final_quorum {committee : List ℕ} {f : ℕ} {a b : RoundVotes}
    (replicated : BallotsReplicated a b committee) (hnd : committee.Nodup) {p : Option Bool → Bool}
    (h : hasQuorum f (voters committee (a.eligibleFinalVotes committee f) p) = true) :
    hasQuorum f (voters committee (b.eligibleFinalVotes committee f) p) = true :=
  quorum_by_subset (voters_nodup _ _ _ hnd) (replicated.final_voters hnd p) h

open Semantics Byzantine MvaImplWithRBC

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig]

private abbrev J (f : ℕ) := withReliableBroadcast f
private abbrev Net (f : ℕ) := (J f).withBracha

/-- After all honest nodes activate a round, any previously observed quorum
can be reconstructed by every honest node within the broadcast bound. -/
theorem fair_round_replication {f : ℕ} [StandardConfig f]
    {m : ℕ → List (Dist (Net f).State)} {bigStep smallStep : ℕ}
    (fair : FairNetworkTrace (Net f) m bigStep smallStep)
    {mJ : ℕ → List (Dist (J f).State)} (sgt : SegmentTrace (J f).probSem mJ)
    (sim : SgtRefinement m mJ (Sim (J := J f))) :
    BoundedEventual mJ (fun s t => ∀ owner ∈ participants, ∀ round,
      (∀ sender ∈ participants, ∀ phase, Active s.2 (sender, ballotTag owner round phase)) →
      ∀ observed, RoundObservation (deliveredValue s.2) owner round observed →
      ∀ n ∈ participants, nodeIsByz n = false →
        BallotsReplicated observed (((J f).node t n).roundInbox owner round) participants)
      (3 * (bigStep + smallStep)) := by
  refine bounded_eventual_imp sgt ?_ (fair_ballot_delivery fair sgt sim)
  intro s t hv _ delivered owner ho round active observed evidence n hn hh
  constructor
  · intro sender hs bit hm
    have h := delivered sender hs owner ho round .estimate (some bit) (.inr rfl)
      (active sender hs .estimate) (delivered_available hv (evidence.estimates sender bit hm)) n hn hh
    change ((((J f).node t n).roundInbox owner round).estimates.lookup sender).map some =
      some (some bit) at h
    simpa using h
  · intro sender hs bit hm
    have h := delivered sender hs owner ho round .preference (some bit) (.inr rfl)
      (active sender hs .preference) (delivered_available hv (evidence.preferences sender bit hm)) n hn hh
    change ((((J f).node t n).roundInbox owner round).preferences.lookup sender).map some =
      some (some bit) at h
    simpa using h
  · intro sender hs vote hm
    exact delivered sender hs owner ho round .finalVote vote (.inl rfl)
      (active sender hs .finalVote) (delivered_available hv (evidence.finalVotes sender vote hm)) n hn hh

def NetworkObservation (f : ℕ) (s : (Net f).State) (owner round : ℕ) (votes : RoundVotes) : Prop :=
  ∃ abstract, (J f).sem.ValidState abstract ∧ Sim (J := J f) s abstract ∧
    RoundObservation (deliveredValue abstract.2) owner round votes

theorem NetworkObservation.reach {f owner round : ℕ} {s t : (Net f).State} {votes : RoundVotes}
    (h : NetworkObservation f s owner round votes) (hr : (Net f).sem.Reachable s t) :
    NetworkObservation f t owner round votes := by
  obtain ⟨st, hsv, hsim, observation⟩ := h
  obtain ⟨next, hreach, hnext⟩ := sim_reach hsim hr
  have mono := deliveredValue_mono (rbc_projection_reach hreach)
  exact ⟨next, valid_reach_valid hsv hreach, hnext,
    ⟨fun n b hm => mono _ _ (observation.estimates n b hm),
      fun n b hm => mono _ _ (observation.preferences n b hm),
      fun n b hm => mono _ _ (observation.finalVotes n b hm)⟩⟩

/-- An already observed round can be replicated directly on the fair network
trace. The abstract broadcast state used at the destination extends its source
witness, so the argument also applies to Byzantine ballots. -/
theorem fair_round_replication_net {f : ℕ} [StandardConfig f]
    {m : ℕ → List (Dist (Net f).State)} {bigStep smallStep : ℕ}
    (fair : FairNetworkTrace (Net f) m bigStep smallStep) :
    BoundedEventual m (fun s t => ∀ owner ∈ participants, ∀ round,
      (∀ sender ∈ participants, ∀ phase, Activated s (sender, ballotTag owner round phase)) →
      ∀ observed, NetworkObservation f s owner round observed →
        ∀ n ∈ participants, nodeIsByz n = false →
          BallotsReplicated observed ((((Net f).node t n).1 : Node).roundInbox owner round) participants)
      (3 * (bigStep + smallStep)) := by
  obtain ⟨mJ, sgtJ, simTrace⟩ := abstract_broadcast_trace fair.sgt
  have hb := bracha_liveness fair (always_of_sgt_refinement simTrace)
  refine bounded_eventual_imp fair.sgt ?_ hb
  intro s t hsv hr delivered owner ho round active observed hobs n hn hh
  obtain ⟨sJ, js, simS, sourceView⟩ := hobs
  obtain ⟨tJ, hJ, simT⟩ := sim_reach simS hr
  have jt := valid_reach_valid js hJ
  rw [simT.node]
  have record (sender : ℕ) (hs : sender ∈ participants) (phase : Phase) (vote : Option Bool)
      (usable : phase = .finalVote ∨ vote.isSome = true)
      (hWire : deliveredValue sJ.2 (sender, ballotTag owner round phase) = some (ballotPayload vote)) :
      (((J f).node tJ n).roundInbox owner round).ballot phase sender = some vote := by
    obtain ⟨wire, provided⟩ := delivered_available js hWire
    obtain ⟨kn, hk⟩ : ∃ k, nodeIsByz k = false ∧
        (k, (sender, ballotTag owner round phase)) ∈ sJ.2.delivs := by
      obtain ⟨⟨k, hk⟩, _⟩ := deliveredValue_source hWire
      exact ⟨k, (rbc_deliv_valid (reachable_rbc_valid js) k _ hk).2.1, hk⟩
    have stored := (simS.deliv kn (sender, ballotTag owner round phase) hk.1).1 hk.2
    have output := delivered _ (active sender hs phase) (.inr ⟨kn, hk.1, stored⟩) n hn hh
    have atNode := (simT.deliv n (sender, ballotTag owner round phase) hh).2 output
    have value := rbc_input_mono (rbc_projection_reach hJ) _ _ wire
    exact delivered_ballot_recorded f jt n sender owner round phase vote
      (StandardConfig.participants_eq (f := f) ▸ hs) (StandardConfig.participants_eq (f := f) ▸ ho)
      usable atNode value
  constructor
  · intro sender hs bit hm
    simpa [RoundVotes.ballot] using record sender hs .estimate (some bit) (.inr rfl)
      (sourceView.estimates sender bit hm)
  · intro sender hs bit hm
    simpa [RoundVotes.ballot] using record sender hs .preference (some bit) (.inr rfl)
      (sourceView.preferences sender bit hm)
  · intro sender hs vote hm
    exact record sender hs .finalVote vote (.inl rfl) (sourceView.finalVotes sender vote hm)

end ConsensusCandidate.ProposalSelection
