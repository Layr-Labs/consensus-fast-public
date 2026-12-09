import ConsensusCandidate.ProposalSelection.RoundAgreement

namespace ConsensusCandidate.ProposalSelection

/-- A quorum of preferences fixes an admissible choice for the next local coin.
The snapshot remains usable after more preferences arrive. -/
structure PreferenceSnapshot (broadcast : RbcId → Option ByteString)
    (committee : List ℕ) (f owner round : ℕ) (target : Bool) : Prop where
  witnessed : ∃ voters : Finset ℕ, ∃ bits : ℕ → Bool,
    voters ⊆ committee.toFinset ∧ voters.card = 2 * f + 1 ∧
    (∀ n ∈ voters, broadcast (n, ballotTag owner round .preference) =
      some (ballotPayload (some (bits n)))) ∧
    target = decide (f + 1 ≤ (voters.filter fun n => bits n = true).card)

theorem PreferenceSnapshot.extend {old new : RbcId → Option ByteString}
    {committee : List ℕ} {f owner round : ℕ} {target : Bool}
    (h : PreferenceSnapshot old committee f owner round target)
    (mono : ∀ i payload, old i = some payload → new i = some payload) :
    PreferenceSnapshot new committee f owner round target := by
  obtain ⟨voters, bits, hsub, hcard, hrecords, ht⟩ := h.witnessed
  exact ⟨⟨voters, bits, hsub, hcard, fun n hn => mono _ _ (hrecords n hn), ht⟩⟩

private theorem lookup_evidence {α : Type} {entries : List (ℕ × α)} {sender : ℕ}
    {v : α} (h : entries.lookup sender = some v) : (sender, v) ∈ entries := by
  obtain ⟨before, after, he, _⟩ := List.lookup_eq_some_iff.1 h
  simp [he]

theorem PreferenceSnapshot.of_preferences {broadcast : RbcId → Option ByteString}
    {committee : List ℕ} {f owner round : ℕ} {votes : RoundVotes}
    (nodup : committee.Nodup) (obs : RoundObservation broadcast owner round votes)
    (hq : hasQuorum f (voters committee votes.preferences fun _ => true) = true) :
    ∃ target, PreferenceSnapshot broadcast committee f owner round target := by
  let sampled := (voters committee votes.preferences fun _ => true).take (2 * f + 1)
  let bits := fun sender => (votes.preferences.lookup sender).getD false
  have hlen : 2 * f + 1 ≤ (voters committee votes.preferences fun _ => true).length :=
    of_decide_eq_true hq
  have nodupSample : sampled.Nodup :=
    (voters_nodup _ _ _ nodup).sublist (List.take_sublist _ _)
  refine ⟨decide (f + 1 ≤ (sampled.toFinset.filter fun n => bits n = true).card),
    ⟨⟨sampled.toFinset, bits, ?_, ?_, ?_, rfl⟩⟩⟩
  · intro sender h
    rw [List.mem_toFinset] at h ⊢
    exact (mem_voters_iff.1 ((List.take_sublist _ _).subset h)).1
  · rw [List.toFinset_card_of_nodup nodupSample]
    simp [sampled, Nat.min_eq_left hlen]
  · intro sender h
    have hvoters := (List.take_sublist _ _).subset (List.mem_toFinset.1 h)
    obtain ⟨_, b, hb, _⟩ := mem_voters_iff.1 hvoters
    simpa [bits, hb] using obs.preferences sender b (lookup_evidence hb)

/-- A valid final vote in any observation can only lock the snapshot's target.
The observation may contain ballots that arrived after the snapshot. -/
theorem PreferenceSnapshot.final_vote {broadcast : RbcId → Option ByteString}
    {committee : List ℕ} {f owner round sender : ℕ} {target bit : Bool} {votes : RoundVotes}
    (h : PreferenceSnapshot broadcast committee f owner round target)
    (obs : RoundObservation broadcast owner round votes)
    (hcount : committee.length = 3 * f + 1) (hnd : committee.Nodup)
    (hfinal : (sender, some bit) ∈ votes.eligibleFinalVotes committee f) : bit = target := by
  classical
  obtain ⟨snapshot, bits, hs, hsize, hprefs, ht⟩ := h.witnessed
  let cert := voters committee (votes.eligiblePreferences committee f) (· == bit)
  have hq : 2 * f + 1 ≤ cert.length :=
    of_decide_eq_true (eligibleFinalVote_requires_preferences hfinal)
  let shared := fun n => ((broadcast (n, ballotTag owner round .preference)).bind
    decodeBallotPayload).join.getD false
  have shared_of {n : ℕ} {b : Bool}
      (hw : broadcast (n, ballotTag owner round .preference) = some (ballotPayload (some b))) :
      shared n = b := by simp [shared, hw]
  have hsame : snapshot.filter (fun n => shared n = true) = snapshot.filter (fun n => bits n = true) := by
    ext n
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hn, hbit⟩
      exact ⟨hn, (shared_of (hprefs n hn)).symm.trans hbit⟩
    · rintro ⟨hn, hbit⟩
      exact ⟨hn, (shared_of (hprefs n hn)).trans hbit⟩
  have hc : cert.toFinset ⊆ committee.toFinset := by
    intro n hn
    rw [List.mem_toFinset] at hn ⊢
    exact (mem_voters_iff.1 hn).1
  have hcsize : 2 * f + 1 ≤ cert.toFinset.card := by
    rwa [List.toFinset_card_of_nodup (voters_nodup _ _ _ hnd)]
  have hall : ∀ n ∈ cert.toFinset, shared n = bit := by
    intro n hn
    obtain ⟨_, b, hb, hbit⟩ := mem_voters_iff.1 (List.mem_toFinset.1 hn)
    have hpref := (List.mem_filter.1 (lookup_evidence hb)).1
    exact (shared_of (obs.preferences n b hpref)).trans (beq_iff_eq.1 hbit)
  have heq := lock_bit_of_snapshot
    (by rwa [List.toFinset_card_of_nodup hnd]) hs hc hsize hcsize hall
  rw [hsame, ← ht] at heq
  exact heq

/-- Any finishing view already contains enough preferences to form a snapshot.
Even a final ballot that abstains needs a full eligible preference quorum. -/
theorem PreferenceSnapshot.of_finish {broadcast : RbcId → Option ByteString}
    {committee : List ℕ} {f owner round : ℕ} {votes : RoundVotes}
    (hnd : committee.Nodup) (obs : RoundObservation broadcast owner round votes)
    (hq : hasQuorum f (voters committee (votes.eligibleFinalVotes committee f) fun _ => true) = true) :
    ∃ target, PreferenceSnapshot broadcast committee f owner round target := by
  let finals := voters committee (votes.eligibleFinalVotes committee f) fun _ => true
  have hlen : 2 * f + 1 ≤ finals.length := of_decide_eq_true hq
  have hn : finals ≠ [] := by intro he; rw [he] at hlen; simp at hlen
  obtain ⟨sender, hsender⟩ := List.exists_mem_of_ne_nil finals hn
  obtain ⟨_, vote, hvote, _⟩ := mem_voters_iff.1 hsender
  have helig := (List.mem_filter.1 (lookup_evidence hvote)).2
  have hlength : ∀ (members : List ℕ) (p : Bool → Bool),
      (voters members (votes.eligiblePreferences committee f) p).length ≤
        (voters members votes.preferences (fun _ => true)).length := by
    intro members p
    induction members with
    | nil => exact Nat.le_refl _
    | cons n members ih =>
      cases hd : (votes.eligiblePreferences committee f).lookup n with
      | none =>
        cases hw : votes.preferences.lookup n <;>
          simp [voters, hd, hw] at ih ⊢ <;> omega
      | some v =>
        have hm := (List.mem_filter.1 (lookup_evidence hd)).1
        have hw : ∃ bit, votes.preferences.lookup n = some bit := by
          cases he : votes.preferences.lookup n with
          | none =>
            have inverse : ∀ (l : List (ℕ × Bool)), (n, v) ∈ l → l.lookup n ≠ none := by
              intro l
              induction l with
              | nil => simp
              | cons h l ih =>
                intro hm
                rcases List.mem_cons.1 hm with rfl | ht
                · simp
                · cases h with
                  | mk src bit =>
                    by_cases hs : n = src
                    · subst src
                      simp
                    · simp [List.lookup_cons, beq_eq_false_iff_ne.2 hs, ih ht]
            exact (inverse _ hm he).elim
          | some bit => exact ⟨bit, rfl⟩
        obtain ⟨bit, hw⟩ := hw
        cases hp : p v <;> simp [voters, hd, hw, hp] at ih ⊢ <;> omega
  have prefs : hasQuorum f (voters committee votes.preferences fun _ => true) = true := by
    apply decide_eq_true
    cases vote with
    | none =>
      dsimp only at helig
      simp only [Bool.and_eq_true] at helig
      have eligible := helig.1.1
      exact (of_decide_eq_true eligible : _ ≤ _).trans (hlength committee _)
    | some bit =>
      change hasQuorum f (voters committee (votes.eligiblePreferences committee f) (· == bit)) =
        true at helig
      exact (of_decide_eq_true helig : _ ≤ _).trans (hlength committee _)
  exact PreferenceSnapshot.of_preferences hnd obs prefs

/-- Every deterministic finishing action carries the bit permitted by a
previously captured preference snapshot. -/
theorem PreferenceSnapshot.carry_or_sample {broadcast : RbcId → Option ByteString}
    {committee : List ℕ} {f owner round : ℕ} {target bit : Bool} {votes : RoundVotes}
    (snap : PreferenceSnapshot broadcast committee f owner round target)
    (obs : RoundObservation broadcast owner round votes)
    (hcount : committee.length = 3 * f + 1) (hnd : committee.Nodup)
    (hc : Carries (finishAction committee f (votes.eligibleFinalVotes committee f)) bit) :
    bit = target ∨ finishAction committee f (votes.eligibleFinalVotes committee f) = .sample := by
  let finals := votes.eligibleFinalVotes committee f
  have supported (b : Bool) (hs : (voters committee finals (· == some b)).length ≠ 0) :
      b = target := by
    have hn : voters committee finals (· == some b) ≠ [] := by
      intro he
      simp [he] at hs
    obtain ⟨sender, hm⟩ := List.exists_mem_of_ne_nil _ hn
    obtain ⟨_, payload, hp, equal⟩ := mem_voters_iff.1 hm
    have heq : payload = some b := beq_iff_eq.1 equal
    subst payload
    exact snap.final_vote obs hcount hnd (lookup_evidence hp)
  change Carries (finishAction committee f finals) bit at hc
  by_cases hs : finishAction committee f finals = .sample
  · exact .inr hs
  · left
    unfold finishAction at hc
    dsimp only at hc
    split_ifs at hc
    all_goals
      first
      | (cases hc; exact supported _ (by
          first
          | have hbound : 2 * f + 1 ≤ (voters committee finals (· == some _)).length :=
              of_decide_eq_true (by assumption)
            omega
          | have hbound : f + 1 ≤ (voters committee finals (· == some _)).length :=
              of_decide_eq_true (by assumption)
            omega))
      | (exfalso; apply hs; unfold finishAction; dsimp only; split_ifs <;> first | rfl | contradiction)
      | cases hc

end ConsensusCandidate.ProposalSelection
