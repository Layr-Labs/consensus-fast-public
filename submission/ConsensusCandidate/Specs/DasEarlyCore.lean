import ConsensusCandidate.Specs.Das

open Byzantine

namespace Das

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant]

namespace Early

/-- Read the early vote from either first-support wire format. -/
def decodeVote (p : ByteString) : Option (Option ConsensusVal) :=
  match p with
  | 0 :: 12 :: _ => some none
  | 0 :: 13 :: q => (ConsensusValSerial.decode q).map some
  | 0 :: 11 :: q =>
    (Serialize.decodeNat q).bind fun m =>
      (ConsensusValSerial.decode (m.2.take m.1)).map some
  | _ => none

/-- An encoded first support carries precisely its early vote. -/
theorem decodeVote_encodeEarly (o : Option ConsensusVal) (l : List (ℕ × ConsensusVal)) :
    decodeVote (encodeEarly o l) = some o := by
  cases o <;> simp [decodeVote, encodeEarly, Serialize.decodeNat_encodeNat,
    List.take_left, ConsensusValSerial.decode_encode]

/-- A first-support payload cannot also decode as an activation payload. -/
theorem decodeVote_some_notActivated {p : ByteString} {o : Option ConsensusVal}
    (h : decodeVote p = some o) : decodeActivated p = none := by
  unfold decodeVote at h
  split at h
  · simp [decodeActivated, Serialize.decodeNat]
  · simp [decodeActivated, Serialize.decodeNat]
  · simp [decodeActivated, Serialize.decodeNat]
  · cases h

/-- Activation payloads do not carry early votes. -/
theorem decodeVote_encodeActivated (r : ℕ) : decodeVote (encodeActivated r) = none := by
  cases h : decodeVote (encodeActivated r) with
  | none => rfl
  | some o =>
    have he := decodeVote_some_notActivated h
    rw [decodeActivated_encodeActivated] at he
    cases he

end Early

namespace Fast

/-- A sender-unique input list finds its recorded input by sender. -/
theorem find_input_of_nodup {l : List (ℕ × ConsensusVal)} {j : ℕ} {v : ConsensusVal}
    (hn : (l.map Prod.fst).Nodup) (hm : (j, v) ∈ l) :
    (l.find? fun m => decide (m.1 = j)) = some (j, v) := by
  revert hn hm
  induction l with
  | nil => intro hn hm; cases hm
  | cons m l ih =>
    intro hn hm
    have hnd := List.nodup_cons.1 hn
    rcases List.mem_cons.1 hm with he | hm
    · subst m
      simp
    · have hne : m.1 ≠ j := by
        intro he
        exact hnd.1 (he.symm ▸ List.mem_map.2 ⟨(j, v), hm, rfl⟩)
      simpa [List.find?_cons, hne] using ih hnd.2 hm

/-- A valid input from the first participant heads the ordered valid-input list. -/
theorem validInputs_head_of_input {F : Fast} {votes : List ConsensusVal} {j : ℕ}
    {v : ConsensusVal} (hn : (F.inMsgs.map Prod.fst).Nodup)
    (hm : (j, v) ∈ F.inMsgs) (hj : participants.head? = some j) (hv : v ∈ votes) :
    (F.validInputs votes).head? = some (j, v) := by
  obtain ⟨rest, hp⟩ := List.head?_eq_some_iff.1 hj
  have hf := find_input_of_nodup hn hm
  have hb : isValid votes v = true := by
    simp only [isValid, List.any_eq_true]
    exact ⟨v, hv, by simp [bytesEqual_eq]⟩
  simp [validInputs, hp, hf, hb]

variable [ConsensusCommittee]

/-- A newly recorded nonblank early vote is a valid input of the first participant. -/
theorem sendSupport_early_value {F : Fast} {nid : ℕ} {votes : List ConsensusVal}
    {v : ConsensusVal} (hold : F.early.own ≠ some (some v))
    (h : (F.sendSupport nid votes).1.early.own = some (some v)) :
    F.vote = none ∧ v ∈ votes ∧ ∃ j, participants.head? = some j ∧ (j, v) ∈ F.inMsgs := by
  unfold sendSupport at h
  dsimp only at h
  split_ifs at h with hsend hfirst hnovote
  all_goals first
    | exact False.elim (hold h)
    | (solve | cases h)
    | (obtain ⟨⟨j, w⟩, hf, he⟩ := Option.map_eq_some_iff.1 (Option.some.inj h)
       dsimp only at he
       subst w
       have hm := List.mem_filter.1 (List.mem_of_find?_eq_some hf)
       have hh := List.find?_some hf
       simp only [decide_eq_true_eq] at hh
       have hv := hm.2
       rw [Bool.and_eq_true] at hv
       have hv := hv.2
       simp only [isValid, List.any_eq_true, bytesEqual_eq, decide_eq_true_eq] at hv
       obtain ⟨w, hw, hwe⟩ := hv
       have hval : v ∈ votes := encode_inj_iff.1 hwe ▸ hw
       have hnv := hnovote
       rw [Bool.and_eq_true] at hnv
       exact ⟨by simpa using hnv.1, hval, j, hh, hm.1⟩)

/-- Every new value vote uses the head of the ordered valid-input list. -/
theorem castVote_head_vote {F : Fast} {nid j : ℕ} {votes : List ConsensusVal}
    {tro : Bool} {v w : ConsensusVal}
    (hh : (F.validInputs votes).head? = some (j, v))
    (h : (F.castVote nid votes tro).1.vote = some (some w)) :
    F.vote = some (some w) ∨ w = v := by
  unfold castVote at h
  split at h
  · exact .inl h
  · dsimp only at h
    split_ifs at h with ht hc hr
    · cases h
    · simp only [hh, Option.map_some] at h
      exact .inr (Option.some.inj (Option.some.inj h)).symm
    · rw [hh] at h
      cases h
    · exact .inl h

/-- Every new ballot uses the head of the ordered valid-input list. -/
theorem castVote_head_ballot {F : Fast} {nid j : ℕ} {votes : List ConsensusVal}
    {tro : Bool} {v : ConsensusVal} {b : Ballot}
    (hh : (F.validInputs votes).head? = some (j, v))
    (h : (F.castVote nid votes tro).1.grp.ballot = some b) :
    F.grp.ballot = some b ∨ b.2 = v := by
  unfold castVote at h
  split at h
  · exact .inl h
  · dsimp only at h
    split_ifs at h with ht hc hr
    · exact .inl h
    · exact .inl h
    · rw [hh] at h
      cases h
      exact .inr rfl
    · exact .inl h

/-- Fixing the head value preserves the corresponding vote and ballot restrictions. -/
theorem castVote_preserves_head_value {F : Fast} {nid j : ℕ} {votes : List ConsensusVal}
    {tro : Bool} {v : ConsensusVal}
    (hh : (F.validInputs votes).head? = some (j, v))
    (hv : ∀ w, F.vote = some (some w) → w = v)
    (hb : ∀ b, F.grp.ballot = some b → b.2 = v) :
    (∀ w, (F.castVote nid votes tro).1.vote = some (some w) → w = v) ∧
      (∀ b, (F.castVote nid votes tro).1.grp.ballot = some b → b.2 = v) := by
  constructor
  · intro w hw
    rcases castVote_head_vote hh hw with hw | hw
    · exact hv w hw
    · exact hw
  · intro b hballot
    rcases castVote_head_ballot hh hballot with hballot | hballot
    · exact hb b hballot
    · exact hballot

end Fast
end Das
