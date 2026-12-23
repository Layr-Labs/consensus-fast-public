import ConsensusCandidate.Specs.StrictBase
import ConsensusCandidate.Specs.StrictPairs0
import ConsensusCandidate.Specs.StrictPairs1
import ConsensusCandidate.Specs.StrictPairs2
import ConsensusCandidate.Specs.StrictPairs3

/-!
# Finitely certified seven-participant quorum table

Every seven-participant commitment is justified by an entry of `allEntries`
(172 ordinary / switch rules plus 261 observer-specific rules). Pairwise
agreement across all 433×433 pairs and per-entry origin, backer, and open-gate
properties are discharged by pure kernel reduction (`decide`) with no
`native_decide` and only standard Lean axioms.
-/

open Byzantine

namespace Das.Strict

private theorem rest_row_0 : checkPairs regBlk0 restEntries = true := checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (rest_ok_0_0) (rest_ok_0_1)) (rest_ok_0_2)) (rest_ok_0_3)) (rest_ok_0_4)) (rest_ok_0_5)) (rest_ok_0_6)) (rest_ok_0_7)) (rest_ok_0_8)) (rest_ok_0_9)) (rest_ok_0_10)) (rest_ok_0_11)
private theorem rest_row_1 : checkPairs regBlk1 restEntries = true := checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_symm rest_ok_0_1) (rest_ok_1_1)) (rest_ok_1_2)) (rest_ok_1_3)) (rest_ok_1_4)) (rest_ok_1_5)) (rest_ok_1_6)) (rest_ok_1_7)) (rest_ok_1_8)) (rest_ok_1_9)) (rest_ok_1_10)) (rest_ok_1_11)
private theorem rest_row_2 : checkPairs regBlk2 restEntries = true := checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_symm rest_ok_0_2) (checkPairs_symm rest_ok_1_2)) (rest_ok_2_2)) (rest_ok_2_3)) (rest_ok_2_4)) (rest_ok_2_5)) (rest_ok_2_6)) (rest_ok_2_7)) (rest_ok_2_8)) (rest_ok_2_9)) (rest_ok_2_10)) (rest_ok_2_11)
private theorem rest_row_3 : checkPairs regBlk3 restEntries = true := checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_symm rest_ok_0_3) (checkPairs_symm rest_ok_1_3)) (checkPairs_symm rest_ok_2_3)) (rest_ok_3_3)) (rest_ok_3_4)) (rest_ok_3_5)) (rest_ok_3_6)) (rest_ok_3_7)) (rest_ok_3_8)) (rest_ok_3_9)) (rest_ok_3_10)) (rest_ok_3_11)
private theorem rest_row_4 : checkPairs aug1Blk0 restEntries = true := checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_symm rest_ok_0_4) (checkPairs_symm rest_ok_1_4)) (checkPairs_symm rest_ok_2_4)) (checkPairs_symm rest_ok_3_4)) (rest_ok_4_4)) (rest_ok_4_5)) (rest_ok_4_6)) (rest_ok_4_7)) (rest_ok_4_8)) (rest_ok_4_9)) (rest_ok_4_10)) (rest_ok_4_11)
private theorem rest_row_5 : checkPairs aug2Blk0 restEntries = true := checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_symm rest_ok_0_5) (checkPairs_symm rest_ok_1_5)) (checkPairs_symm rest_ok_2_5)) (checkPairs_symm rest_ok_3_5)) (checkPairs_symm rest_ok_4_5)) (rest_ok_5_5)) (rest_ok_5_6)) (rest_ok_5_7)) (rest_ok_5_8)) (rest_ok_5_9)) (rest_ok_5_10)) (rest_ok_5_11)
private theorem rest_row_6 : checkPairs aug2Blk1 restEntries = true := checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_symm rest_ok_0_6) (checkPairs_symm rest_ok_1_6)) (checkPairs_symm rest_ok_2_6)) (checkPairs_symm rest_ok_3_6)) (checkPairs_symm rest_ok_4_6)) (checkPairs_symm rest_ok_5_6)) (rest_ok_6_6)) (rest_ok_6_7)) (rest_ok_6_8)) (rest_ok_6_9)) (rest_ok_6_10)) (rest_ok_6_11)
private theorem rest_row_7 : checkPairs aug3Blk0 restEntries = true := checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_symm rest_ok_0_7) (checkPairs_symm rest_ok_1_7)) (checkPairs_symm rest_ok_2_7)) (checkPairs_symm rest_ok_3_7)) (checkPairs_symm rest_ok_4_7)) (checkPairs_symm rest_ok_5_7)) (checkPairs_symm rest_ok_6_7)) (rest_ok_7_7)) (rest_ok_7_8)) (rest_ok_7_9)) (rest_ok_7_10)) (rest_ok_7_11)
private theorem rest_row_8 : checkPairs aug4Blk0 restEntries = true := checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_symm rest_ok_0_8) (checkPairs_symm rest_ok_1_8)) (checkPairs_symm rest_ok_2_8)) (checkPairs_symm rest_ok_3_8)) (checkPairs_symm rest_ok_4_8)) (checkPairs_symm rest_ok_5_8)) (checkPairs_symm rest_ok_6_8)) (checkPairs_symm rest_ok_7_8)) (rest_ok_8_8)) (rest_ok_8_9)) (rest_ok_8_10)) (rest_ok_8_11)
private theorem rest_row_9 : checkPairs aug5Blk0 restEntries = true := checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_symm rest_ok_0_9) (checkPairs_symm rest_ok_1_9)) (checkPairs_symm rest_ok_2_9)) (checkPairs_symm rest_ok_3_9)) (checkPairs_symm rest_ok_4_9)) (checkPairs_symm rest_ok_5_9)) (checkPairs_symm rest_ok_6_9)) (checkPairs_symm rest_ok_7_9)) (checkPairs_symm rest_ok_8_9)) (rest_ok_9_9)) (rest_ok_9_10)) (rest_ok_9_11)
private theorem rest_row_10 : checkPairs aug5Blk1 restEntries = true := checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_symm rest_ok_0_10) (checkPairs_symm rest_ok_1_10)) (checkPairs_symm rest_ok_2_10)) (checkPairs_symm rest_ok_3_10)) (checkPairs_symm rest_ok_4_10)) (checkPairs_symm rest_ok_5_10)) (checkPairs_symm rest_ok_6_10)) (checkPairs_symm rest_ok_7_10)) (checkPairs_symm rest_ok_8_10)) (checkPairs_symm rest_ok_9_10)) (rest_ok_10_10)) (rest_ok_10_11)
private theorem rest_row_11 : checkPairs aug6Blk0 restEntries = true := checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_symm rest_ok_0_11) (checkPairs_symm rest_ok_1_11)) (checkPairs_symm rest_ok_2_11)) (checkPairs_symm rest_ok_3_11)) (checkPairs_symm rest_ok_4_11)) (checkPairs_symm rest_ok_5_11)) (checkPairs_symm rest_ok_6_11)) (checkPairs_symm rest_ok_7_11)) (checkPairs_symm rest_ok_8_11)) (checkPairs_symm rest_ok_9_11)) (checkPairs_symm rest_ok_10_11)) (rest_ok_11_11)
private theorem rest_vs_rest : checkPairs restEntries restEntries = true := checkPairs_append_left (checkPairs_append_left (checkPairs_append_left (checkPairs_append_left (checkPairs_append_left (checkPairs_append_left (checkPairs_append_left (checkPairs_append_left (checkPairs_append_left (checkPairs_append_left (checkPairs_append_left (rest_row_0) rest_row_1) rest_row_2) rest_row_3) rest_row_4) rest_row_5) rest_row_6) rest_row_7) rest_row_8) rest_row_9) rest_row_10) rest_row_11
private theorem o0_noM_row_0 : checkPairs o0Blk0 restNoM = true := by
  have h : checkPairs o0Blk0 ((regBlk0.filter fun e => !e.hasM) ++ (regBlk1.filter fun e => !e.hasM) ++ (regBlk2.filter fun e => !e.hasM) ++ (regBlk3.filter fun e => !e.hasM) ++ (aug1Blk0.filter fun e => !e.hasM) ++ (aug2Blk0.filter fun e => !e.hasM) ++ (aug2Blk1.filter fun e => !e.hasM) ++ (aug3Blk0.filter fun e => !e.hasM) ++ (aug4Blk0.filter fun e => !e.hasM) ++ (aug5Blk0.filter fun e => !e.hasM) ++ (aug5Blk1.filter fun e => !e.hasM) ++ (aug6Blk0.filter fun e => !e.hasM)) = true := checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (checkPairs_append_right (o0_noM_ok_0_0) (o0_noM_ok_0_1)) (o0_noM_ok_0_2)) (o0_noM_ok_0_3)) (o0_noM_ok_0_4)) (o0_noM_ok_0_5)) (o0_noM_ok_0_6)) (o0_noM_ok_0_7)) (o0_noM_ok_0_8)) (o0_noM_ok_0_9)) (o0_noM_ok_0_10)) (o0_noM_ok_0_11)
  simpa only [restNoM, restEntries, List.filter_append] using h
private theorem o0_vs_noM_ok : checkPairs o0Entries restNoM = true := o0_noM_row_0

private theorem o0_vs_all : ∀ a ∈ o0Entries, ∀ b ∈ allEntries, pairSafe a b = true := by
  intro a ha b hb
  obtain ⟨ha0, ham⟩ := o0_hasM_ok a ha
  by_cases hbm : b.hasM = true
  · exact pairSafe_o0_hasM ha0 ham hbm
  · rcases List.mem_append.1 hb with hb0 | hbr
    · exact (hbm (o0_hasM_ok b hb0).2).elim
    · have hbn : b ∈ restNoM := List.mem_filter.2 ⟨hbr, by simp [hbm]⟩
      have hchk := List.all_eq_true.1 o0_vs_noM_ok a ha
      exact List.all_eq_true.1 hchk b hbn

theorem allEntries_pairSafe {a b : Entry} (ha : a ∈ allEntries) (hb : b ∈ allEntries) :
    pairSafe a b = true := by
  rcases List.mem_append.1 ha with ha0 | har
  · exact o0_vs_all a ha0 b hb
  · rcases List.mem_append.1 hb with hb0 | hbr
    · rw [pairSafe_symm]
      exact o0_vs_all b hb0 a ha
    · have hchk := List.all_eq_true.1 rest_vs_rest a har
      exact List.all_eq_true.1 hchk b hbr

private theorem isM_eq {s : Sym} : isM s = true ↔ s = .M := by cases s <;> simp [isM]
private theorem isS_eq {s : Sym} : isS s = true ↔ s = .S := by cases s <;> simp [isS]
private theorem isN_eq {s : Sym} : isN s = true ↔ s = .N := by cases s <;> simp [isN]
private theorem isT_eq {s : Sym} : isT s = true ↔ s = .T := by cases s <;> simp [isT]
private theorem isBM_eq {s : Sym} : isBM s = true ↔ s = .B ∨ s = .M := by cases s <;> simp [isBM]

/-! ## Abstract sender facts and certificates -/

section Semantics

variable {α : Type} [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump]

/-- Local immutable facts of the senders at a common reachable state. -/
structure Facts (α : Type) where
  vote : ℕ → α → Prop
  row : ℕ → List ℕ → Prop
  mark : ℕ → Option α → Prop
  advert : α → Prop
  aux : ℕ → α → Prop
  aux_unique : ∀ i x y, nodeAssump i = .honest → aux i x → aux i y → x = y
  vote_unique : ∀ i x y, nodeAssump i = .honest → vote i x → vote i y → x = y
  row_unique : ∀ i u w, nodeAssump i = .honest → row i u → row i w → u = w
  disjoint : ∀ i x u, nodeAssump i = .honest → vote i x → row i u → False
  positive : ∀ i x, nodeAssump i = .honest → mark i (some x) → vote i x
  exclusive : ∀ i x, nodeAssump i = .honest → mark i (some x) → ¬ mark i none
  source : ∀ i x, nodeAssump i = .honest → nodeAssump 0 = .honest →
    mark i (some x) → advert x
  unique : ∀ x y, nodeAssump 0 = .honest → advert x → advert y → y = x

/-- What a single column symbol requires of an honest sender `p`. -/
def SatisfiesSlot (F : Facts α) (x : α) (p : ℕ) (s : Sym) : Prop :=
  match s with
  | .B => True
  | .M => if p = 0 then F.vote 0 x ∧ F.advert x else F.mark p (some x)
  | .S => p = 4 ∧ ∃ z, F.mark 4 (some z)
  | .U => F.vote p x ∧ F.mark p none
  | .N => (∃ z, F.vote p z) ∧ F.mark p none
  | .T => (∃ z, F.vote p z) ∧ F.mark p none
  | r  => F.row p r.rowQuorum

/-- A seven-member certificate observed by `n` using entry `e ∈ allEntries` for value `x`. -/
structure Cert (F : Facts α) (n : ℕ) (e : Entry) (x : α) : Prop where
  mem : e ∈ allEntries
  lt7 : n < 7
  honest_obs : nodeAssump n = .honest
  obs_match : e.own.matches n = true
  self_ok : (F.vote n x ∨ ∃ u, F.row n u) ∨ (e.isSwitch = true ∧ n ≠ 0 ∧ F.mark n none)
  aux_ok : match e.aux with
    | .none => True
    | .a1 => nodeAssump 1 = .honest → F.aux 1 x
    | .a2 => nodeAssump 2 = .honest → F.aux 2 x
  slots : ∀ p : Fin 7, nodeAssump p.1 = .honest → SatisfiesSlot F x p.1 (e.slot p)

variable {F : Facts α}

private theorem standard2 (f : ℕ) [std : StandardConfig f] (h7 : participants.length = 7) :
    StandardConfig 2 := by
  have hf : f = 2 := by
    have hp := byzantine_participant_len f
    omega
  exact hf ▸ std

private theorem atLeast3_spec {c0 c1 c2 c3 c4 c5 c6 : Bool}
    (h : atLeast3 c0 c1 c2 c3 c4 c5 c6 = true) :
    ∀ F : Fin 7 × Fin 7, ∃ p : Fin 7, p ≠ F.1 ∧ p ≠ F.2 ∧
      (match p.1 with
       | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3
       | 4 => c4 | 5 => c5 | _ => c6) = true := by
  have hdec : ∀ (c0 c1 c2 c3 c4 c5 c6 : Bool), atLeast3 c0 c1 c2 c3 c4 c5 c6 = true →
      (List.finRange 7).all (fun a => (List.finRange 7).all fun b =>
        (List.finRange 7).any fun p =>
          p != a && p != b &&
          (match p.1 with
           | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3
           | 4 => c4 | 5 => c5 | _ => c6)) = true := by
    decide
  intro ⟨a, b⟩
  have h1 := List.all_eq_true.1 (hdec c0 c1 c2 c3 c4 c5 c6 h) a (List.mem_finRange a)
  have h2 := List.all_eq_true.1 h1 b (List.mem_finRange b)
  obtain ⟨p, _, hp⟩ := List.any_eq_true.1 h2
  simp only [Bool.and_eq_true, bne_iff_ne] at hp
  exact ⟨p, hp.1.1, hp.1.2, hp.2⟩

private theorem atLeast3_count {c0 c1 c2 c3 c4 c5 c6 : Bool}
    (h : atLeast3 c0 c1 c2 c3 c4 c5 c6 = true) :
    3 ≤ ((List.finRange 7).filter fun p : Fin 7 =>
      match p.1 with
      | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3
      | 4 => c4 | 5 => c5 | _ => c6).length := by
  have hdec : ∀ c0 c1 c2 c3 c4 c5 c6 : Bool, atLeast3 c0 c1 c2 c3 c4 c5 c6 = true →
      3 ≤ ((List.finRange 7).filter fun p : Fin 7 =>
        match p.1 with
        | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3
        | 4 => c4 | 5 => c5 | _ => c6).length := by decide
  exact hdec c0 c1 c2 c3 c4 c5 c6 h

private theorem exists_two_ne_i (i : Fin 7) : ∃ a b : Fin 7, a ≠ b ∧ a ≠ i ∧ b ≠ i := by
  have hdec : ∀ i : Fin 7, (List.finRange 7).any (fun a => (List.finRange 7).any fun b =>
      a != b && a != i && b != i) = true := by decide
  obtain ⟨a, _, hb⟩ := List.any_eq_true.1 (hdec i)
  obtain ⟨b, _, h⟩ := List.any_eq_true.1 hb
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  exact ⟨a, b, h.1.1, h.1.2, h.2⟩

private theorem exists_one_ne_two (i a : Fin 7) : ∃ b : Fin 7, a ≠ b ∧ b ≠ i := by
  have hdec : ∀ i a : Fin 7, (List.finRange 7).any (fun b => a != b && b != i) = true := by decide
  obtain ⟨b, _, h⟩ := List.any_eq_true.1 (hdec i a)
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  exact ⟨b, h.1, h.2⟩

private theorem exists_fault_pair_avoiding [std : StandardConfig 2] [ca : ConsensusAssump]
    (i : Fin 7) (hi : nodeAssump i.1 = .honest) :
    ∃ a b : Fin 7, a.1 < b.1 ∧ i ≠ a ∧ i ≠ b ∧
      ∀ p : Fin 7, p ≠ a → p ≠ b → nodeAssump p.1 = .honest := by
  obtain ⟨c, hc, hcw⟩ := honest_set_quorum
  have hlen : c.length = 5 := quorum_len 2 hc
  have hnd : c.Nodup := quorum_nodup 2 hc
  have hsub : c ⊆ participants := quorum_valid 2 hc
  have hpart : participants = List.range 7 := StandardConfig.participants_eq (f := 2)
  let bad := (List.finRange 7).filter fun p : Fin 7 => decide (p.1 ∉ c ∧ p ≠ i)
  have hgood_len : 5 ≤ ((List.finRange 7).filter fun p : Fin 7 => decide (p.1 ∈ c)).length := by
    let f : ℕ → Fin 7 := fun k => ⟨k % 7, Nat.mod_lt k (by decide)⟩
    have hinj : ∀ x ∈ c, ∀ y ∈ c, f x = f y → x = y := by
      intro x hx y hy he
      have hx7 : x < 7 := List.mem_range.1 (hpart ▸ hsub hx)
      have hy7 : y < 7 := List.mem_range.1 (hpart ▸ hsub hy)
      have hv := congrArg Fin.val he
      simp [f, Nat.mod_eq_of_lt hx7, Nat.mod_eq_of_lt hy7] at hv
      exact hv
    have hndm : (c.map f).Nodup := hnd.map_on hinj
    have hsubm : c.map f ⊆ (List.finRange 7).filter fun p : Fin 7 => decide (p.1 ∈ c) := by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
      have hx7 : x < 7 := List.mem_range.1 (hpart ▸ hsub hx)
      refine List.mem_filter.2 ⟨List.mem_finRange _, ?_⟩
      simp [f, Nat.mod_eq_of_lt hx7, hx]
    have hl := hndm.length_le_of_subset hsubm
    rw [List.length_map, hlen] at hl
    exact hl
  have hbad_le : bad.length ≤ 2 := by
    have hndb : bad.Nodup := (List.nodup_finRange 7).filter _
    have hsubb : bad ⊆ (List.finRange 7).filter fun p : Fin 7 => !decide (p.1 ∈ c) := by
      intro p hp
      obtain ⟨hm, hq⟩ := List.mem_filter.1 hp
      simp only [decide_eq_true_eq] at hq
      exact List.mem_filter.2 ⟨hm, by simp [hq.1]⟩
    have hle1 := hndb.length_le_of_subset hsubb
    have hsp : ∀ (q : Fin 7 → Bool) (l : List (Fin 7)),
        (l.filter q).length + (l.filter fun x => !q x).length = l.length := by
      intro q l; induction l with
      | nil => simp
      | cons a t ih => cases hq : q a <;> simp [hq] <;> omega
    have hsum := hsp (fun p : Fin 7 => decide (p.1 ∈ c)) (List.finRange 7)
    rw [List.length_finRange] at hsum
    omega
  have hhon : ∀ p : Fin 7, p ∉ bad → nodeAssump p.1 = .honest := by
    intro p hp
    by_cases hpi : p = i
    · subst hpi; exact hi
    · have hmc : p.1 ∈ c := by
        by_contra hnc
        exact hp (List.mem_filter.2 ⟨List.mem_finRange p, decide_eq_true ⟨hnc, hpi⟩⟩)
      exact ((honest_set_correct p.1).1 (hcw hmc)).2
  have hbad_ne_i : ∀ p ∈ bad, p ≠ i := fun p hp => (of_decide_eq_true (List.mem_filter.1 hp).2).2
  have hbad_nd : bad.Nodup := (List.nodup_finRange 7).filter _
  have mkPair : ∀ a b : Fin 7, a ≠ b → a ≠ i → b ≠ i → (∀ p : Fin 7, p ≠ a → p ≠ b → p ∉ bad) →
      ∃ x y : Fin 7, x.1 < y.1 ∧ i ≠ x ∧ i ≠ y ∧ ∀ p : Fin 7, p ≠ x → p ≠ y → nodeAssump p.1 = .honest := by
    intro a b hab hai hbi hcov
    by_cases hlt : a.1 < b.1
    · exact ⟨a, b, hlt, hai.symm, hbi.symm, fun p h1 h2 => hhon p (hcov p h1 h2)⟩
    · have hgt : b.1 < a.1 := by
        have : a.1 ≠ b.1 := fun e => hab (Fin.ext e)
        omega
      exact ⟨b, a, hgt, hbi.symm, hai.symm, fun p h1 h2 => hhon p (hcov p h2 h1)⟩
  match hbl : bad with
  | [] =>
    obtain ⟨a, b, hab, hai, hbi⟩ := exists_two_ne_i i
    exact mkPair a b hab hai hbi (fun p _ _ => by simp)
  | [a] =>
    have hai : a ≠ i := hbad_ne_i a (by simp)
    obtain ⟨b, hab, hbi⟩ := exists_one_ne_two i a
    exact mkPair a b hab hai hbi (fun p h1 _ => by simp [h1])
  | [a, b] =>
    have hab : a ≠ b := fun he => (List.nodup_cons.1 hbad_nd).1 (by simp [he])
    have hai : a ≠ i := hbad_ne_i a (by simp)
    have hbi : b ≠ i := hbad_ne_i b (by simp)
    exact mkPair a b hab hai hbi (fun p h1 h2 => by simp [h1, h2])
  | _ :: _ :: _ :: _ =>
    simp at hbad_le

private theorem faultCheck_of_entryFaultsOk {e : Entry} (h : entryFaultsOk e = true)
    (a b : Fin 7) (hlt : a.1 < b.1) :
    faultCheck e
      (⟨0, by decide⟩ != a && ⟨0, by decide⟩ != b)
      (⟨1, by decide⟩ != a && ⟨1, by decide⟩ != b)
      (⟨2, by decide⟩ != a && ⟨2, by decide⟩ != b)
      (⟨3, by decide⟩ != a && ⟨3, by decide⟩ != b)
      (⟨4, by decide⟩ != a && ⟨4, by decide⟩ != b)
      (⟨5, by decide⟩ != a && ⟨5, by decide⟩ != b)
      (⟨6, by decide⟩ != a && ⟨6, by decide⟩ != b) = true := by
  rcases a with ⟨av, ha⟩
  rcases b with ⟨bv, hb⟩
  simp only [entryFaultsOk, Bool.and_eq_true] at h
  match av, bv with
  | 0, 1 => exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  | 0, 2 => exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  | 0, 3 => exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  | 0, 4 => exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  | 0, 5 => exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  | 0, 6 => exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  | 1, 2 => exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  | 1, 3 => exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  | 1, 4 => exact h.1.1.1.1.1.1.1.1.1.1.1.1.2
  | 1, 5 => exact h.1.1.1.1.1.1.1.1.1.1.1.2
  | 1, 6 => exact h.1.1.1.1.1.1.1.1.1.1.2
  | 2, 3 => exact h.1.1.1.1.1.1.1.1.1.2
  | 2, 4 => exact h.1.1.1.1.1.1.1.1.2
  | 2, 5 => exact h.1.1.1.1.1.1.1.2
  | 2, 6 => exact h.1.1.1.1.1.1.2
  | 3, 4 => exact h.1.1.1.1.1.2
  | 3, 5 => exact h.1.1.1.1.2
  | 3, 6 => exact h.1.1.1.2
  | 4, 5 => exact h.1.1.2
  | 4, 6 => exact h.1.2
  | 5, 6 => exact h.2
  | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5
  | 6, 0 | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 5 | 6, 6 => simp at hlt
  | _ + 7, _ | _, _ + 7 => omega

private def pick7 (n : ℕ) (h0 h1 h2 h3 h4 h5 h6 : Bool) : Bool :=
  match n with | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3 | 4 => h4 | 5 => h5 | _ => h6

private theorem hitOwn_false_of_matches {o : Own} {n : ℕ} (hom : o.matches n = true)
    {h0 h1 h2 h3 h4 h5 h6 : Bool}
    (hn : pick7 n h0 h1 h2 h3 h4 h5 h6 = true) :
    hitOwn o (!h0) (!h1) (!h2) (!h3) (!h4) (!h5) (!h6) = false := by
  cases o <;> simp only [Own.matches, beq_iff_eq, hitOwn] at hom ⊢
  · subst hom; simp [pick7] at hn; simp [hn]
  · subst hom; simp [pick7] at hn; simp [hn]
  · subst hom; simp [pick7] at hn; simp [hn]
  · subst hom; simp [pick7] at hn; simp [hn]
  · subst hom; simp [pick7] at hn; simp [hn]
  · subst hom; simp [pick7] at hn; simp [hn]
  · subst hom; simp [pick7] at hn; simp [hn]

private theorem slot_rej_eq {x y : α} {p : ℕ} {a b : Sym}
    (hh : nodeAssump p = .honest) (hp0 : p = 0 → (a = .B ∨ a = .M) ∧ (b = .B ∨ b = .M))
    (hr : rej a b = true)
    (ha : SatisfiesSlot F x p a) (hb : SatisfiesSlot F y p b) : x = y := by
  have hvote_of_M : ∀ (v : α), SatisfiesSlot F v p .M → F.vote p v := by
    intro v hm
    simp only [SatisfiesSlot] at hm
    split_ifs at hm with h0
    · subst h0; exact hm.1
    · exact F.positive p v hh hm
  have hmark_of_M : ∀ (v : α), p ≠ 0 → SatisfiesSlot F v p .M → F.mark p (some v) := by
    intro v hp hm
    simp only [SatisfiesSlot, hp, ↓reduceIte] at hm
    exact hm
  have hrow_of_sat : ∀ (s : Sym) (v : α), isRowSym s = true → SatisfiesSlot F v p s → F.row p s.rowQuorum := by
    intro s v hs h
    cases s <;> first | (simp [isRowSym] at hs; done) | (simpa [SatisfiesSlot] using h)
  have hrej_rows : ∀ (u w : Sym), isRowSym u = true → isRowSym w = true →
      sameRow u w = true → rej u w = false := by
    intro u w
    cases u <;> cases w <;> decide
  by_cases har : isRowSym a = true
  · have hra := hrow_of_sat a x har ha
    by_cases hbr : isRowSym b = true
    · have hrb := hrow_of_sat b y hbr hb
      have hs := sameRow_of_rowQuorum_eq har hbr (F.row_unique p _ _ hh hra hrb)
      rw [hrej_rows a b har hbr hs] at hr
      cases hr
    · cases b with
      | B => cases a <;> cases hr
      | M => exact (F.disjoint p y _ hh (hvote_of_M y hb) hra).elim
      | S =>
        obtain ⟨rfl, z, hm4⟩ := hb
        exact (F.disjoint 4 z _ hh (F.positive 4 z hh hm4) hra).elim
      | U => exact (F.disjoint p y _ hh hb.1 hra).elim
      | N | T =>
        obtain ⟨z, hz⟩ := hb.1
        exact (F.disjoint p z _ hh hz hra).elim
      | _ => simp [isRowSym] at hbr
  · by_cases hbr : isRowSym b = true
    · have hrb := hrow_of_sat b y hbr hb
      cases a with
      | B => cases hr
      | M => exact (F.disjoint p x _ hh (hvote_of_M x ha) hrb).elim
      | S =>
        obtain ⟨rfl, z, hm4⟩ := ha
        exact (F.disjoint 4 z _ hh (F.positive 4 z hh hm4) hrb).elim
      | U => exact (F.disjoint p x _ hh ha.1 hrb).elim
      | N | T =>
        obtain ⟨z, hz⟩ := ha.1
        exact (F.disjoint p z _ hh hz hrb).elim
      | _ => simp [isRowSym] at har
    · cases a with
      | B => cases hr
      | M =>
        cases b with
        | B => cases hr
        | M => exact F.vote_unique p x y hh (hvote_of_M x ha) (hvote_of_M y hb)
        | S => cases hr
        | U => exact F.vote_unique p x y hh (hvote_of_M x ha) hb.1
        | N | T =>
          have h0 : p ≠ 0 := fun h => by rcases (hp0 h).2 with h' | h' <;> cases h'
          exact (F.exclusive p x hh (hmark_of_M x h0 ha) hb.2).elim
        | _ => simp [isRowSym] at hbr
      | S =>
        obtain ⟨rfl, z, hm4⟩ := ha
        cases b with
        | B | M | S => cases hr
        | U | N | T => exact (F.exclusive 4 z hh hm4 hb.2).elim
        | _ => simp [isRowSym] at hbr
      | U =>
        cases b with
        | B | N | T => cases hr
        | M => exact F.vote_unique p x y hh ha.1 (hvote_of_M y hb)
        | S =>
          obtain ⟨rfl, z, hm4⟩ := hb
          exact (F.exclusive 4 z hh hm4 ha.2).elim
        | U => exact F.vote_unique p x y hh ha.1 hb.1
        | _ => simp [isRowSym] at hbr
      | N | T =>
        cases b with
        | B | U | N | T => cases hr
        | M =>
          have h0 : p ≠ 0 := fun h => by rcases (hp0 h).1 with h' | h' <;> cases h'
          exact (F.exclusive p y hh (hmark_of_M y h0 hb) ha.2).elim
        | S =>
          obtain ⟨rfl, z, hm4⟩ := hb
          exact (F.exclusive 4 z hh hm4 ha.2).elim
        | _ => simp [isRowSym] at hbr
      | _ => simp [isRowSym] at har

private theorem cert_s0_BM {n : ℕ} {e : Entry} {x : α} (h : Cert F n e x) :
    e.s0 = .B ∨ e.s0 = .M := by
  have hok := entryOk_of_mem h.mem
  simp only [entryOk, entrySlotsValid, Bool.and_eq_true] at hok
  exact isBM_eq.1 hok.1.1.1.1.1.1.1.1.1.1

private theorem cert_advert_of_M {n : ℕ} {e : Entry} {x : α} (h : Cert F n e x)
    (h0 : nodeAssump 0 = .honest) (p : Fin 7) (hph : nodeAssump p.1 = .honest)
    (hm : isM (e.slot p) = true) : F.advert x := by
  have hpm := isM_eq.1 hm
  have hs := h.slots p hph
  rw [hpm] at hs
  simp only [SatisfiesSlot] at hs
  split_ifs at hs with hp0
  · exact hs.2
  · exact F.source p.1 x hph h0 hs

private theorem cert_advert_of_hasM [std : StandardConfig 2] [ca : ConsensusAssump]
    {n : ℕ} {e : Entry} {x : α} (h : Cert F n e x) (hm : e.hasM = true)
    (h0 : nodeAssump 0 = .honest) : F.advert x := by
  have hok := entryOk_of_mem h.mem
  simp only [entryOk, entrySlotsValid, entryHasMValid, hm, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, Bool.or_eq_true] at hok
  rcases hok.1.2 with (hs0 | h3) | hown
  · exact cert_advert_of_M h h0 ⟨0, by decide⟩ h0 hs0
  · obtain ⟨fa, fb, _, _, _, hH⟩ := exists_fault_pair_avoiding (std := std) (ca := ca) ⟨n, h.lt7⟩ h.honest_obs
    obtain ⟨p, hp1, hp2, hpm⟩ := atLeast3_spec h3 (fa, fb)
    have hslot : isM (e.slot p) = true := by match p with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ => exact hpm
    exact cert_advert_of_M h h0 p (hH p hp1 hp2) hslot
  · have hm_obs := h.obs_match
    cases ho : e.own <;> rw [ho] at hown hm_obs
    all_goals simp only [Own.matches, hitOwn, beq_iff_eq] at hown hm_obs
    · subst hm_obs; exact cert_advert_of_M h h0 ⟨0, by decide⟩ h0 hown
    · subst hm_obs; exact cert_advert_of_M h h0 ⟨1, by decide⟩ h.honest_obs hown
    · subst hm_obs; exact cert_advert_of_M h h0 ⟨2, by decide⟩ h.honest_obs hown
    · subst hm_obs; exact cert_advert_of_M h h0 ⟨3, by decide⟩ h.honest_obs hown
    · subst hm_obs; exact cert_advert_of_M h h0 ⟨4, by decide⟩ h.honest_obs hown
    · subst hm_obs; exact cert_advert_of_M h h0 ⟨5, by decide⟩ h.honest_obs hown
    · subst hm_obs; exact cert_advert_of_M h h0 ⟨6, by decide⟩ h.honest_obs hown
    · cases hown

/-- Any two certified seven-member commitments agree on their value. -/
theorem Cert.eq {f : ℕ} [StandardConfig f] [ca : ConsensusAssump]
    (h7 : participants.length = 7) {n m : ℕ} {a b : Entry} {x y : α}
    (ha : Cert F n a x) (hb : Cert F m b y) : x = y := by
  haveI : StandardConfig 2 := standard2 f h7
  have hps := allEntries_pairSafe ha.mem hb.mem
  have ha0 := cert_s0_BM ha
  have hb0 := cert_s0_BM hb
  let c0 := rej a.s0 b.s0 || (a.hasM && b.hasM)
  let c1 := rej a.s1 b.s1 || match a.aux, b.aux with | .a1, .a1 => true | _, _ => false
  let c2 := rej a.s2 b.s2 || match a.aux, b.aux with | .a2, .a2 => true | _, _ => false
  let c3 := rej a.s3 b.s3
  let c4 := rej a.s4 b.s4
  let c5 := rej a.s5 b.s5
  let c6 := rej a.s6 b.s6
  have hit_eq : ∀ p : Fin 7, nodeAssump p.1 = .honest →
      (match p.1 with
       | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3
       | 4 => c4 | 5 => c5 | _ => c6) = true → x = y := by
    intro p hph hc
    match p with
    | ⟨0, _⟩ =>
      simp only [c0, Bool.or_eq_true, Bool.and_eq_true] at hc
      rcases hc with hr | ⟨hm1, hm2⟩
      · exact slot_rej_eq hph (fun _ => ⟨ha0, hb0⟩) hr (ha.slots ⟨0, by decide⟩ hph) (hb.slots ⟨0, by decide⟩ hph)
      · exact (F.unique x y hph (cert_advert_of_hasM ha hm1 hph) (cert_advert_of_hasM hb hm2 hph)).symm
    | ⟨1, _⟩ =>
      simp only [c1, Bool.or_eq_true] at hc
      rcases hc with hr | hax
      · exact slot_rej_eq hph (fun h => by cases h) hr (ha.slots ⟨1, by decide⟩ hph) (hb.slots ⟨1, by decide⟩ hph)
      · cases haa : a.aux <;> cases hbb : b.aux <;> simp [haa, hbb] at hax
        have h1 := ha.aux_ok; rw [haa] at h1
        have h2 := hb.aux_ok; rw [hbb] at h2
        exact F.aux_unique 1 x y hph (h1 hph) (h2 hph)
    | ⟨2, _⟩ =>
      simp only [c2, Bool.or_eq_true] at hc
      rcases hc with hr | hax
      · exact slot_rej_eq hph (fun h => by cases h) hr (ha.slots ⟨2, by decide⟩ hph) (hb.slots ⟨2, by decide⟩ hph)
      · cases haa : a.aux <;> cases hbb : b.aux <;> simp [haa, hbb] at hax
        have h1 := ha.aux_ok; rw [haa] at h1
        have h2 := hb.aux_ok; rw [hbb] at h2
        exact F.aux_unique 2 x y hph (h1 hph) (h2 hph)
    | ⟨3, _⟩ => exact slot_rej_eq hph (fun h => by cases h) hc (ha.slots ⟨3, by decide⟩ hph) (hb.slots ⟨3, by decide⟩ hph)
    | ⟨4, _⟩ => exact slot_rej_eq hph (fun h => by cases h) hc (ha.slots ⟨4, by decide⟩ hph) (hb.slots ⟨4, by decide⟩ hph)
    | ⟨5, _⟩ => exact slot_rej_eq hph (fun h => by cases h) hc (ha.slots ⟨5, by decide⟩ hph) (hb.slots ⟨5, by decide⟩ hph)
    | ⟨6, _⟩ => exact slot_rej_eq hph (fun h => by cases h) hc (ha.slots ⟨6, by decide⟩ hph) (hb.slots ⟨6, by decide⟩ hph)
  have hitOwn_eq : ∀ {k : ℕ} {o : Own}, nodeAssump k = .honest → o.matches k = true →
      hitOwn o c0 c1 c2 c3 c4 c5 c6 = true → x = y := by
    intro k o hkh hom hh
    cases o <;> simp only [Own.matches, hitOwn, beq_iff_eq] at hom hh
    · subst hom; exact hit_eq ⟨0, by decide⟩ hkh (by simpa using hh)
    · subst hom; exact hit_eq ⟨1, by decide⟩ hkh (by simpa using hh)
    · subst hom; exact hit_eq ⟨2, by decide⟩ hkh (by simpa using hh)
    · subst hom; exact hit_eq ⟨3, by decide⟩ hkh (by simpa using hh)
    · subst hom; exact hit_eq ⟨4, by decide⟩ hkh (by simpa using hh)
    · subst hom; exact hit_eq ⟨5, by decide⟩ hkh (by simpa using hh)
    · subst hom; exact hit_eq ⟨6, by decide⟩ hkh (by simpa using hh)
    · cases hh
  unfold pairSafe at hps
  simp only [Bool.or_eq_true] at hps
  rcases hps with (ho1 | ho2) | h3
  · exact hitOwn_eq ha.honest_obs ha.obs_match ho1
  · exact hitOwn_eq hb.honest_obs hb.obs_match ho2
  · obtain ⟨fa, fb, _, _, _, hH⟩ := exists_fault_pair_avoiding (std := inferInstance) (ca := ca) ⟨n, ha.lt7⟩ ha.honest_obs
    obtain ⟨p, hp1, hp2, hcp⟩ := atLeast3_spec h3 (fa, fb)
    exact hit_eq p (hH p hp1 hp2) hcp

theorem Entry.label_quorum {f : ℕ} [StandardConfig f] (h7 : participants.length = 7)
    {e : Entry} (hmem : e ∈ allEntries) :
    IsQuorum e.label ∧ e.label ⊆ participants ∧ e.label.length ≤ participants.length := by
  haveI : StandardConfig 2 := standard2 f h7
  have hok := entryOk_of_mem hmem
  simp only [entryOk, entrySlotsValid, isLabel7, Bool.and_eq_true, Option.isSome_iff_exists] at hok
  obtain ⟨s, hs⟩ := hok.1.1.2
  have hq : s.rowQuorum = e.label := (ofRow_spec hs).1
  have hdec : ∀ s : Sym, isRowSym s = true →
      s.rowQuorum.length = 5 ∧ s.rowQuorum.Nodup ∧ s.rowQuorum.all (fun j => decide (j < 7)) = true := by
    intro s; cases s <;> decide
  obtain ⟨hlen, hnd, hlt⟩ := hdec s (ofRow_spec hs).2
  rw [hq] at hlen hnd hlt
  have hsub : e.label ⊆ participants := by
    intro j hj
    rw [StandardConfig.participants_eq (f := 2), List.mem_range]
    exact of_decide_eq_true (List.all_eq_true.1 hlt j hj)
  exact ⟨(byzantine_quorum_iff 2 e.label hsub hnd).2 (by omega), hsub, by omega⟩

theorem Cert.quorum {f : ℕ} [StandardConfig f] (h7 : participants.length = 7)
    {n : ℕ} {e : Entry} {x : α} (h : Cert F n e x) : IsQuorum e.label :=
  (Entry.label_quorum (f := f) h7 h.mem).1

private theorem vote_of_posSym {p : ℕ} {s : Sym} {x : α} (hh : nodeAssump p = .honest)
    (hp : isPosSym s = true) (hs : SatisfiesSlot F x p s) : F.vote p x := by
  cases s <;> simp [isPosSym] at hp
  · simp only [SatisfiesSlot] at hs
    split_ifs at hs with h0
    · subst h0; exact hs.1
    · exact F.positive p x hh hs
  · exact hs.1

private theorem row_of_rowSym {p : ℕ} {s : Sym} {x : α}
    (hr : isRowSym s = true) (hs : SatisfiesSlot F x p s) : ∃ u, F.row p u := by
  cases s <;> simp [isRowSym] at hr
  all_goals exact ⟨_, hs⟩

private theorem back_of_backSym {p : ℕ} {s : Sym} {x : α} (hh : nodeAssump p = .honest)
    (hb : isBackSym s = true) (hs : SatisfiesSlot F x p s) :
    F.vote p x ∨ ∃ u, F.row p u := by
  cases s <;> simp [isBackSym] at hb
  · left
    simp only [SatisfiesSlot] at hs
    split_ifs at hs with h0
    · subst h0; exact hs.1
    · exact F.positive p x hh hs
  · exact .inl hs.1
  all_goals exact .inr ⟨_, hs⟩

private theorem vote_of_sym_advert {p : ℕ} {x : α}
    (hph : nodeAssump p = .honest) (h0 : nodeAssump 0 = .honest) (hadv : F.advert x)
    (hs : SatisfiesSlot F x p .S) : F.vote p x := by
  obtain ⟨rfl, z, hm⟩ := hs
  have hz_eq : z = x := F.unique x z h0 hadv (F.source 4 z hph h0 hm)
  exact hz_eq ▸ F.positive 4 z hph hm

private theorem cert_isT_eq_obs {n : ℕ} {e : Entry} {x : α} (h : Cert F n e x)
    (p : Fin 7) (ht : isT (e.slot p) = true) : p.1 = n ∧ p.1 ≠ 0 := by
  have hok := entryOk_of_mem h.mem
  simp only [entryOk, entrySlotsValid, Bool.and_eq_true] at hok
  have hsw := hok.1.1.1.2
  have hom := h.obs_match
  cases hesw : e.isSwitch <;> rw [hesw] at hsw
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hsw
    match p with
    | ⟨0, _⟩ => simp only [Entry.slot] at ht; rw [hsw.1.1.1.1.1.1] at ht; cases ht
    | ⟨1, _⟩ => simp only [Entry.slot] at ht; rw [hsw.1.1.1.1.1.2] at ht; cases ht
    | ⟨2, _⟩ => simp only [Entry.slot] at ht; rw [hsw.1.1.1.1.2] at ht; cases ht
    | ⟨3, _⟩ => simp only [Entry.slot] at ht; rw [hsw.1.1.1.2] at ht; cases ht
    | ⟨4, _⟩ => simp only [Entry.slot] at ht; rw [hsw.1.1.2] at ht; cases ht
    | ⟨5, _⟩ => simp only [Entry.slot] at ht; rw [hsw.1.2] at ht; cases ht
    | ⟨6, _⟩ => simp only [Entry.slot] at ht; rw [hsw.2] at ht; cases ht
  · simp only [↓reduceIte] at hsw
    cases ho : e.own <;> rw [ho] at hsw hom
    all_goals simp only [Own.matches, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true'] at hsw hom
    · cases hsw
    · subst hom
      match p with
      | ⟨1, _⟩ => exact ⟨rfl, Nat.succ_ne_zero _⟩
      | ⟨0, _⟩ => simp only [Entry.slot] at ht; rw [hsw.1.1.1.1.1.2] at ht; cases ht
      | ⟨2, _⟩ => simp only [Entry.slot] at ht; rw [hsw.1.1.1.1.2] at ht; cases ht
      | ⟨3, _⟩ => simp only [Entry.slot] at ht; rw [hsw.1.1.1.2] at ht; cases ht
      | ⟨4, _⟩ => simp only [Entry.slot] at ht; rw [hsw.1.1.2] at ht; cases ht
      | ⟨5, _⟩ => simp only [Entry.slot] at ht; rw [hsw.1.2] at ht; cases ht
      | ⟨6, _⟩ => simp only [Entry.slot] at ht; rw [hsw.2] at ht; cases ht
    · subst hom
      match p with
      | ⟨2, _⟩ => exact ⟨rfl, Nat.succ_ne_zero _⟩
      | ⟨0, _⟩ => simp only [Entry.slot] at ht; rw [hsw.1.1.1.1.1.2] at ht; cases ht
      | ⟨1, _⟩ => simp only [Entry.slot] at ht; rw [hsw.1.1.1.1.2] at ht; cases ht
      | ⟨3, _⟩ => simp only [Entry.slot] at ht; rw [hsw.1.1.1.2] at ht; cases ht
      | ⟨4, _⟩ => simp only [Entry.slot] at ht; rw [hsw.1.1.2] at ht; cases ht
      | ⟨5, _⟩ => simp only [Entry.slot] at ht; rw [hsw.1.2] at ht; cases ht
      | ⟨6, _⟩ => simp only [Entry.slot] at ht; rw [hsw.2] at ht; cases ht
    · subst hom
      match p with
      | ⟨3, _⟩ => exact ⟨rfl, Nat.succ_ne_zero _⟩
      | ⟨0, _⟩ => simp only [Entry.slot] at ht; rw [hsw.1.1.1.1.1.2] at ht; cases ht
      | ⟨1, _⟩ => simp only [Entry.slot] at ht; rw [hsw.1.1.1.1.2] at ht; cases ht
      | ⟨2, _⟩ => simp only [Entry.slot] at ht; rw [hsw.1.1.1.2] at ht; cases ht
      | ⟨4, _⟩ => simp only [Entry.slot] at ht; rw [hsw.1.1.2] at ht; cases ht
      | ⟨5, _⟩ => simp only [Entry.slot] at ht; rw [hsw.1.2] at ht; cases ht
      | ⟨6, _⟩ => simp only [Entry.slot] at ht; rw [hsw.2] at ht; cases ht
    · subst hom
      match p with
      | ⟨4, _⟩ => exact ⟨rfl, Nat.succ_ne_zero _⟩
      | ⟨0, _⟩ => simp only [Entry.slot] at ht; rw [hsw.1.1.1.1.1.2] at ht; cases ht
      | ⟨1, _⟩ => simp only [Entry.slot] at ht; rw [hsw.1.1.1.1.2] at ht; cases ht
      | ⟨2, _⟩ => simp only [Entry.slot] at ht; rw [hsw.1.1.1.2] at ht; cases ht
      | ⟨3, _⟩ => simp only [Entry.slot] at ht; rw [hsw.1.1.2] at ht; cases ht
      | ⟨5, _⟩ => simp only [Entry.slot] at ht; rw [hsw.1.2] at ht; cases ht
      | ⟨6, _⟩ => simp only [Entry.slot] at ht; rw [hsw.2] at ht; cases ht
    · subst hom
      match p with
      | ⟨5, _⟩ => exact ⟨rfl, Nat.succ_ne_zero _⟩
      | ⟨0, _⟩ => simp only [Entry.slot] at ht; rw [hsw.1.1.1.1.1.2] at ht; cases ht
      | ⟨1, _⟩ => simp only [Entry.slot] at ht; rw [hsw.1.1.1.1.2] at ht; cases ht
      | ⟨2, _⟩ => simp only [Entry.slot] at ht; rw [hsw.1.1.1.2] at ht; cases ht
      | ⟨3, _⟩ => simp only [Entry.slot] at ht; rw [hsw.1.1.2] at ht; cases ht
      | ⟨4, _⟩ => simp only [Entry.slot] at ht; rw [hsw.1.2] at ht; cases ht
      | ⟨6, _⟩ => simp only [Entry.slot] at ht; rw [hsw.2] at ht; cases ht
    · subst hom
      match p with
      | ⟨6, _⟩ => exact ⟨rfl, Nat.succ_ne_zero _⟩
      | ⟨0, _⟩ => simp only [Entry.slot] at ht; rw [hsw.1.1.1.1.1.2] at ht; cases ht
      | ⟨1, _⟩ => simp only [Entry.slot] at ht; rw [hsw.1.1.1.1.2] at ht; cases ht
      | ⟨2, _⟩ => simp only [Entry.slot] at ht; rw [hsw.1.1.1.2] at ht; cases ht
      | ⟨3, _⟩ => simp only [Entry.slot] at ht; rw [hsw.1.1.2] at ht; cases ht
      | ⟨4, _⟩ => simp only [Entry.slot] at ht; rw [hsw.1.2] at ht; cases ht
      | ⟨5, _⟩ => simp only [Entry.slot] at ht; rw [hsw.2] at ht; cases ht
    · cases hsw

private theorem cert_fault_unpacked [std : StandardConfig 2] [ca : ConsensusAssump]
    {n : ℕ} {e : Entry} {x : α} (h : Cert F n e x) :
    ∃ (h0 h1 h2 h3 h4 h5 h6 : Bool),
      (h0 = true → nodeAssump 0 = .honest) ∧
      (h1 = true → nodeAssump 1 = .honest) ∧
      (h2 = true → nodeAssump 2 = .honest) ∧
      (h3 = true → nodeAssump 3 = .honest) ∧
      (h4 = true → nodeAssump 4 = .honest) ∧
      (h5 = true → nodeAssump 5 = .honest) ∧
      (h6 = true → nodeAssump 6 = .honest) ∧
      (let advX := h0 &&
        (isM e.s0 || (h1 && isM e.s1) || (h2 && isM e.s2) || (h3 && isM e.s3) ||
         (h4 && isM e.s4) || (h5 && isM e.s5) || (h6 && isM e.s6))
       let hasOrig :=
        (h0 && isPosSym e.s0) ||
        (h1 && (isPosSym e.s1 || match e.aux with | .a1 => true | _ => false)) ||
        (h2 && (isPosSym e.s2 || match e.aux with | .a2 => true | _ => false)) ||
        (h3 && isPosSym e.s3) ||
        (h4 && (isPosSym e.s4 || (isS e.s4 && advX))) ||
        (h5 && isPosSym e.s5) ||
        (h6 && isPosSym e.s6)
       let bk0 := h0 && isBackSym e.s0
       let bk1 := h1 && (isBackSym e.s1 || isT e.s1)
       let bk2 := h2 && (isBackSym e.s2 || isT e.s2)
       let bk3 := h3 && (isBackSym e.s3 || isT e.s3)
       let bk4 := h4 && (isBackSym e.s4 || (isS e.s4 && advX) || isT e.s4)
       let bk5 := h5 && (isBackSym e.s5 || isT e.s5)
       let bk6 := h6 && (isBackSym e.s6 || isT e.s6)
       let hasBack :=
        atLeast3 bk0 bk1 bk2 bk3 bk4 bk5 bk6 ||
        (atLeast2O (h1 && isBackSym e.s1) (h2 && isBackSym e.s2) (h3 && isBackSym e.s3)
                   (h5 && isBackSym e.s5) (h6 && isBackSym e.s6) &&
         ((h1 && isN e.s1) || (h2 && isN e.s2) || (h3 && isN e.s3) ||
          (h5 && isN e.s5) || (h6 && isN e.s6)))
       hasOrig = true ∧ hasBack = true) := by
  obtain ⟨fa, fb, hlt, hna, hnb, hH⟩ := exists_fault_pair_avoiding (std := std) (ca := ca) ⟨n, h.lt7⟩ h.honest_obs
  have hok := entryOk_of_mem h.mem
  simp only [entryOk, Bool.and_eq_true] at hok
  have hfc := faultCheck_of_entryFaultsOk hok.2 fa fb hlt
  let h0 := (⟨0, by decide⟩ != fa && ⟨0, by decide⟩ != fb)
  let h1 := (⟨1, by decide⟩ != fa && ⟨1, by decide⟩ != fb)
  let h2 := (⟨2, by decide⟩ != fa && ⟨2, by decide⟩ != fb)
  let h3 := (⟨3, by decide⟩ != fa && ⟨3, by decide⟩ != fb)
  let h4 := (⟨4, by decide⟩ != fa && ⟨4, by decide⟩ != fb)
  let h5 := (⟨5, by decide⟩ != fa && ⟨5, by decide⟩ != fb)
  let h6 := (⟨6, by decide⟩ != fa && ⟨6, by decide⟩ != fb)
  have hnh : pick7 n h0 h1 h2 h3 h4 h5 h6 = true := by
    have hn7 := h.lt7
    match n with
    | 0 => simp only [pick7, h0, Bool.and_eq_true, bne_iff_ne]; exact ⟨hna, hnb⟩
    | 1 => simp only [pick7, h1, Bool.and_eq_true, bne_iff_ne]; exact ⟨hna, hnb⟩
    | 2 => simp only [pick7, h2, Bool.and_eq_true, bne_iff_ne]; exact ⟨hna, hnb⟩
    | 3 => simp only [pick7, h3, Bool.and_eq_true, bne_iff_ne]; exact ⟨hna, hnb⟩
    | 4 => simp only [pick7, h4, Bool.and_eq_true, bne_iff_ne]; exact ⟨hna, hnb⟩
    | 5 => simp only [pick7, h5, Bool.and_eq_true, bne_iff_ne]; exact ⟨hna, hnb⟩
    | 6 => simp only [pick7, h6, Bool.and_eq_true, bne_iff_ne]; exact ⟨hna, hnb⟩
    | _ + 7 => omega
  have hhit : hitOwn e.own (!h0) (!h1) (!h2) (!h3) (!h4) (!h5) (!h6) = false :=
    hitOwn_false_of_matches h.obs_match hnh
  change faultCheck e h0 h1 h2 h3 h4 h5 h6 = true at hfc
  unfold faultCheck at hfc
  rw [hhit] at hfc
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hfc
  refine ⟨h0, h1, h2, h3, h4, h5, h6, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hfc⟩
  · intro hh; simp only [h0, Bool.and_eq_true, bne_iff_ne] at hh; exact hH ⟨0, by decide⟩ hh.1 hh.2
  · intro hh; simp only [h1, Bool.and_eq_true, bne_iff_ne] at hh; exact hH ⟨1, by decide⟩ hh.1 hh.2
  · intro hh; simp only [h2, Bool.and_eq_true, bne_iff_ne] at hh; exact hH ⟨2, by decide⟩ hh.1 hh.2
  · intro hh; simp only [h3, Bool.and_eq_true, bne_iff_ne] at hh; exact hH ⟨3, by decide⟩ hh.1 hh.2
  · intro hh; simp only [h4, Bool.and_eq_true, bne_iff_ne] at hh; exact hH ⟨4, by decide⟩ hh.1 hh.2
  · intro hh; simp only [h5, Bool.and_eq_true, bne_iff_ne] at hh; exact hH ⟨5, by decide⟩ hh.1 hh.2
  · intro hh; simp only [h6, Bool.and_eq_true, bne_iff_ne] at hh; exact hH ⟨6, by decide⟩ hh.1 hh.2

private theorem cert_advX_spec {n : ℕ} {e : Entry} {x : α} (h : Cert F n e x)
    {h0 h1 h2 h3 h4 h5 h6 : Bool}
    (H0 : h0 = true → nodeAssump 0 = .honest) (H1 : h1 = true → nodeAssump 1 = .honest)
    (H2 : h2 = true → nodeAssump 2 = .honest) (H3 : h3 = true → nodeAssump 3 = .honest)
    (H4 : h4 = true → nodeAssump 4 = .honest) (H5 : h5 = true → nodeAssump 5 = .honest)
    (H6 : h6 = true → nodeAssump 6 = .honest)
    (hadv : (h0 && (isM e.s0 || (h1 && isM e.s1) || (h2 && isM e.s2) || (h3 && isM e.s3) ||
       (h4 && isM e.s4) || (h5 && isM e.s5) || (h6 && isM e.s6))) = true) :
    nodeAssump 0 = .honest ∧ F.advert x := by
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hadv
  have hh0 := H0 hadv.1
  refine ⟨hh0, ?_⟩
  rcases hadv.2 with (((((hm0 | ⟨hh1, hm1⟩) | ⟨hh2, hm2⟩) | ⟨hh3, hm3⟩) | ⟨hh4, hm4⟩) | ⟨hh5, hm5⟩) | ⟨hh6, hm6⟩
  · exact cert_advert_of_M h hh0 ⟨0, by decide⟩ hh0 hm0
  · exact cert_advert_of_M h hh0 ⟨1, by decide⟩ (H1 hh1) hm1
  · exact cert_advert_of_M h hh0 ⟨2, by decide⟩ (H2 hh2) hm2
  · exact cert_advert_of_M h hh0 ⟨3, by decide⟩ (H3 hh3) hm3
  · exact cert_advert_of_M h hh0 ⟨4, by decide⟩ (H4 hh4) hm4
  · exact cert_advert_of_M h hh0 ⟨5, by decide⟩ (H5 hh5) hm5
  · exact cert_advert_of_M h hh0 ⟨6, by decide⟩ (H6 hh6) hm6

/-- Every certified commitment has an honest origin (either a positive voter or an auxiliary
row sender that advertised the value). -/
theorem Cert.origin {f : ℕ} [StandardConfig f] [ca : ConsensusAssump]
    (h7 : participants.length = 7) {n : ℕ} {e : Entry} {x : α} (h : Cert F n e x) :
    ∃ i ∈ participants, nodeAssump i = .honest ∧
      (F.vote i x ∨ (F.aux i x ∧ ∃ u, F.row i u)) := by
  haveI : StandardConfig 2 := standard2 f h7
  have hpart : participants = List.range 7 := StandardConfig.participants_eq (f := 2)
  have hmemP : ∀ k, k < 7 → k ∈ participants := fun k hk => by rw [hpart, List.mem_range]; exact hk
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, H0, H1, H2, H3, H4, H5, H6, horig, _⟩ := cert_fault_unpacked h
  have hslots := entryOk_of_mem h.mem
  simp only [entryOk, Bool.and_eq_true] at hslots
  simp only [Bool.or_eq_true, Bool.and_eq_true] at horig
  rcases horig with (((((⟨hh, hp⟩ | ⟨hh, hp | ha⟩) | ⟨hh, hp | ha⟩) | ⟨hh, hp⟩) | ⟨hh, hp | ⟨hS, hadv⟩⟩) | ⟨hh, hp⟩) | ⟨hh, hp⟩
  · exact ⟨0, hmemP 0 (by decide), H0 hh, .inl (vote_of_posSym (H0 hh) hp (h.slots ⟨0, by decide⟩ (H0 hh)))⟩
  · exact ⟨1, hmemP 1 (by decide), H1 hh, .inl (vote_of_posSym (H1 hh) hp (h.slots ⟨1, by decide⟩ (H1 hh)))⟩
  · cases hax : e.aux <;> rw [hax] at ha <;> try cases ha
    have haux := h.aux_ok; rw [hax] at haux
    have hrow : isRowSym e.s1 = true := by
      have hs := hslots.1; simp only [entrySlotsValid, hax, Bool.and_eq_true] at hs; exact hs.1.1.1.2
    exact ⟨1, hmemP 1 (by decide), H1 hh, .inr ⟨haux (H1 hh), row_of_rowSym hrow (h.slots ⟨1, by decide⟩ (H1 hh))⟩⟩
  · exact ⟨2, hmemP 2 (by decide), H2 hh, .inl (vote_of_posSym (H2 hh) hp (h.slots ⟨2, by decide⟩ (H2 hh)))⟩
  · cases hax : e.aux <;> rw [hax] at ha <;> try cases ha
    have haux := h.aux_ok; rw [hax] at haux
    have hrow : isRowSym e.s2 = true := by
      have hs := hslots.1; simp only [entrySlotsValid, hax, Bool.and_eq_true] at hs; exact hs.1.1.1.2
    exact ⟨2, hmemP 2 (by decide), H2 hh, .inr ⟨haux (H2 hh), row_of_rowSym hrow (h.slots ⟨2, by decide⟩ (H2 hh))⟩⟩
  · exact ⟨3, hmemP 3 (by decide), H3 hh, .inl (vote_of_posSym (H3 hh) hp (h.slots ⟨3, by decide⟩ (H3 hh)))⟩
  · exact ⟨4, hmemP 4 (by decide), H4 hh, .inl (vote_of_posSym (H4 hh) hp (h.slots ⟨4, by decide⟩ (H4 hh)))⟩
  · obtain ⟨hh0, hadvX⟩ := cert_advX_spec h H0 H1 H2 H3 H4 H5 H6 (by simpa [Bool.and_eq_true, Bool.or_eq_true] using hadv)
    have hs := h.slots ⟨4, by decide⟩ (H4 hh); dsimp only [Entry.slot] at hs; rw [isS_eq.1 hS] at hs
    exact ⟨4, hmemP 4 (by decide), H4 hh, .inl (vote_of_sym_advert (H4 hh) hh0 hadvX hs)⟩
  · exact ⟨5, hmemP 5 (by decide), H5 hh, .inl (vote_of_posSym (H5 hh) hp (h.slots ⟨5, by decide⟩ (H5 hh)))⟩
  · exact ⟨6, hmemP 6 (by decide), H6 hh, .inl (vote_of_posSym (H6 hh) hp (h.slots ⟨6, by decide⟩ (H6 hh)))⟩

/-- Either a certified commitment has a weak quorum of honest backers (counting a neutral
switcher itself), or there are three distinct honest ordinary followers in `{1, 2, 3, 5, 6}`:
two backing `x` and a third holding a frozen neutral mark (`F.mark d none`). -/
theorem Cert.support {f : ℕ} [StandardConfig f] [ca : ConsensusAssump]
    (h7 : participants.length = 7) {n : ℕ} {e : Entry} {x : α} (h : Cert F n e x) :
    (∃ W : List ℕ, IsWeakQuorum W ∧ ∀ j ∈ W, j ∈ participants ∧ nodeAssump j = .honest ∧
      (F.vote j x ∨ (∃ u, F.row j u) ∨ (j = n ∧ j ≠ 0 ∧ F.mark j none))) ∨
    (∃ a b d : ℕ,
      a ∈ participants ∧ b ∈ participants ∧ d ∈ participants ∧
      a ≠ 0 ∧ a ≠ 4 ∧ b ≠ 0 ∧ b ≠ 4 ∧ d ≠ 0 ∧ d ≠ 4 ∧
      a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
      nodeAssump a = .honest ∧ nodeAssump b = .honest ∧ nodeAssump d = .honest ∧
      (F.vote a x ∨ ∃ u, F.row a u) ∧ (F.vote b x ∨ ∃ u, F.row b u) ∧
      F.mark d none) := by
  haveI : StandardConfig 2 := standard2 f h7
  have hpart : participants = List.range 7 := StandardConfig.participants_eq (f := 2)
  have hmemP : ∀ k, k < 7 → k ∈ participants := fun k hk => by rw [hpart, List.mem_range]; exact hk
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, H0, H1, H2, H3, H4, H5, H6, _, hback⟩ := cert_fault_unpacked h
  let advX := h0 &&
    (isM e.s0 || (h1 && isM e.s1) || (h2 && isM e.s2) || (h3 && isM e.s3) ||
     (h4 && isM e.s4) || (h5 && isM e.s5) || (h6 && isM e.s6))
  let bk0 := h0 && isBackSym e.s0
  let bk1 := h1 && (isBackSym e.s1 || isT e.s1)
  let bk2 := h2 && (isBackSym e.s2 || isT e.s2)
  let bk3 := h3 && (isBackSym e.s3 || isT e.s3)
  let bk4 := h4 && (isBackSym e.s4 || (isS e.s4 && advX) || isT e.s4)
  let bk5 := h5 && (isBackSym e.s5 || isT e.s5)
  let bk6 := h6 && (isBackSym e.s6 || isT e.s6)
  change (atLeast3 bk0 bk1 bk2 bk3 bk4 bk5 bk6 ||
    (atLeast2O (h1 && isBackSym e.s1) (h2 && isBackSym e.s2) (h3 && isBackSym e.s3)
               (h5 && isBackSym e.s5) (h6 && isBackSym e.s6) &&
     ((h1 && isN e.s1) || (h2 && isN e.s2) || (h3 && isN e.s3) ||
      (h5 && isN e.s5) || (h6 && isN e.s6)))) = true at hback
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hback
  rcases hback with h3b | ⟨h2b, h1n⟩
  · left
    let BF := (List.finRange 7).filter fun p : Fin 7 =>
      match p.1 with | 0 => bk0 | 1 => bk1 | 2 => bk2 | 3 => bk3 | 4 => bk4 | 5 => bk5 | _ => bk6
    let W := BF.map Fin.val
    have hBF_len : 3 ≤ BF.length := atLeast3_count h3b
    have hW_nd : W.Nodup := ((List.nodup_finRange 7).filter _).map (fun _ _ e => Fin.ext e)
    have hW_sub : W ⊆ participants := fun j hj => by
      obtain ⟨p, _, rfl⟩ := List.mem_map.1 hj; exact hmemP p.1 p.2
    have hW_wq : IsWeakQuorum W := (byzantine_weak_quorum_iff 2 W hW_sub hW_nd).2 (by simp [W]; omega)
    have mkT : ∀ (p : Fin 7), nodeAssump p.1 = .honest → isT (e.slot p) = true →
        p.1 = n ∧ p.1 ≠ 0 ∧ F.mark p.1 none := by
      intro p hph ht
      obtain ⟨he, hne⟩ := cert_isT_eq_obs h p ht
      have hs := h.slots p hph; rw [isT_eq.1 ht] at hs
      exact ⟨he, hne, hs.2⟩
    refine ⟨W, hW_wq, fun j hj => ?_⟩
    obtain ⟨p, hpBF, rfl⟩ := List.mem_map.1 hj
    have hpc := (List.mem_filter.1 hpBF).2
    match p with
    | ⟨0, _⟩ =>
      simp only [bk0, Bool.and_eq_true] at hpc
      exact ⟨hmemP 0 (by decide), H0 hpc.1, (back_of_backSym (H0 hpc.1) hpc.2 (h.slots ⟨0, by decide⟩ (H0 hpc.1))).imp id Or.inl⟩
    | ⟨1, _⟩ =>
      simp only [bk1, Bool.and_eq_true, Bool.or_eq_true] at hpc
      refine ⟨hmemP 1 (by decide), H1 hpc.1, ?_⟩
      rcases hpc.2 with hbk | ht
      · exact (back_of_backSym (H1 hpc.1) hbk (h.slots ⟨1, by decide⟩ (H1 hpc.1))).imp id Or.inl
      · exact .inr (.inr (mkT ⟨1, by decide⟩ (H1 hpc.1) ht))
    | ⟨2, _⟩ =>
      simp only [bk2, Bool.and_eq_true, Bool.or_eq_true] at hpc
      refine ⟨hmemP 2 (by decide), H2 hpc.1, ?_⟩
      rcases hpc.2 with hbk | ht
      · exact (back_of_backSym (H2 hpc.1) hbk (h.slots ⟨2, by decide⟩ (H2 hpc.1))).imp id Or.inl
      · exact .inr (.inr (mkT ⟨2, by decide⟩ (H2 hpc.1) ht))
    | ⟨3, _⟩ =>
      simp only [bk3, Bool.and_eq_true, Bool.or_eq_true] at hpc
      refine ⟨hmemP 3 (by decide), H3 hpc.1, ?_⟩
      rcases hpc.2 with hbk | ht
      · exact (back_of_backSym (H3 hpc.1) hbk (h.slots ⟨3, by decide⟩ (H3 hpc.1))).imp id Or.inl
      · exact .inr (.inr (mkT ⟨3, by decide⟩ (H3 hpc.1) ht))
    | ⟨4, _⟩ =>
      simp only [bk4, Bool.and_eq_true, Bool.or_eq_true] at hpc
      refine ⟨hmemP 4 (by decide), H4 hpc.1, ?_⟩
      rcases hpc.2 with (hbk | ⟨hS, hadv⟩) | ht
      · exact (back_of_backSym (H4 hpc.1) hbk (h.slots ⟨4, by decide⟩ (H4 hpc.1))).imp id Or.inl
      · obtain ⟨hh0, hadvX⟩ := cert_advX_spec h H0 H1 H2 H3 H4 H5 H6 hadv
        have hs := h.slots ⟨4, by decide⟩ (H4 hpc.1); dsimp only [Entry.slot] at hs; rw [isS_eq.1 hS] at hs
        exact .inl (vote_of_sym_advert (H4 hpc.1) hh0 hadvX hs)
      · exact .inr (.inr (mkT ⟨4, by decide⟩ (H4 hpc.1) ht))
    | ⟨5, _⟩ =>
      simp only [bk5, Bool.and_eq_true, Bool.or_eq_true] at hpc
      refine ⟨hmemP 5 (by decide), H5 hpc.1, ?_⟩
      rcases hpc.2 with hbk | ht
      · exact (back_of_backSym (H5 hpc.1) hbk (h.slots ⟨5, by decide⟩ (H5 hpc.1))).imp id Or.inl
      · exact .inr (.inr (mkT ⟨5, by decide⟩ (H5 hpc.1) ht))
    | ⟨6, _⟩ =>
      simp only [bk6, Bool.and_eq_true, Bool.or_eq_true] at hpc
      refine ⟨hmemP 6 (by decide), H6 hpc.1, ?_⟩
      rcases hpc.2 with hbk | ht
      · exact (back_of_backSym (H6 hpc.1) hbk (h.slots ⟨6, by decide⟩ (H6 hpc.1))).imp id Or.inl
      · exact .inr (.inr (mkT ⟨6, by decide⟩ (H6 hpc.1) ht))
  · right
    -- Extract the two distinct honest backers a, b in O = {1,2,3,5,6} and neutral d in O
    have getB : ∀ p : Fin 7, p.1 ≠ 0 → p.1 ≠ 4 → nodeAssump p.1 = .honest → isBackSym (e.slot p) = true →
        p.1 ∈ participants ∧ p.1 ≠ 0 ∧ p.1 ≠ 4 ∧ nodeAssump p.1 = .honest ∧
          (F.vote p.1 x ∨ ∃ u, F.row p.1 u) ∧ isN (e.slot p) = false := by
      intro p hp0 hp4 hph hbk
      refine ⟨hmemP p.1 p.2, hp0, hp4, hph, back_of_backSym hph hbk (h.slots p hph), ?_⟩
      cases hs : e.slot p <;> simp [hs, isBackSym, isN] at hbk ⊢
    have exB : ∃ a b : Fin 7, a.1 ≠ b.1 ∧ a.1 ≠ 0 ∧ a.1 ≠ 4 ∧ b.1 ≠ 0 ∧ b.1 ≠ 4 ∧
        nodeAssump a.1 = .honest ∧ nodeAssump b.1 = .honest ∧
        isBackSym (e.slot a) = true ∧ isBackSym (e.slot b) = true := by
      unfold atLeast2O at h2b
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h2b
      rcases h2b with (((⟨⟨h1h, h1b⟩, (((⟨h2h, h2b⟩ | ⟨h3h, h3b⟩) | ⟨h5h, h5b⟩) | ⟨h6h, h6b⟩)⟩) |
        (⟨⟨h2h, h2b⟩, ((⟨h3h, h3b⟩ | ⟨h5h, h5b⟩) | ⟨h6h, h6b⟩)⟩)) |
        (⟨⟨h3h, h3b⟩, (⟨h5h, h5b⟩ | ⟨h6h, h6b⟩)⟩)) |
        ⟨⟨h5h, h5b⟩, ⟨h6h, h6b⟩⟩
      · exact ⟨⟨1, by decide⟩, ⟨2, by decide⟩, by decide, by decide, by decide, by decide, by decide, H1 h1h, H2 h2h, h1b, h2b⟩
      · exact ⟨⟨1, by decide⟩, ⟨3, by decide⟩, by decide, by decide, by decide, by decide, by decide, H1 h1h, H3 h3h, h1b, h3b⟩
      · exact ⟨⟨1, by decide⟩, ⟨5, by decide⟩, by decide, by decide, by decide, by decide, by decide, H1 h1h, H5 h5h, h1b, h5b⟩
      · exact ⟨⟨1, by decide⟩, ⟨6, by decide⟩, by decide, by decide, by decide, by decide, by decide, H1 h1h, H6 h6h, h1b, h6b⟩
      · exact ⟨⟨2, by decide⟩, ⟨3, by decide⟩, by decide, by decide, by decide, by decide, by decide, H2 h2h, H3 h3h, h2b, h3b⟩
      · exact ⟨⟨2, by decide⟩, ⟨5, by decide⟩, by decide, by decide, by decide, by decide, by decide, H2 h2h, H5 h5h, h2b, h5b⟩
      · exact ⟨⟨2, by decide⟩, ⟨6, by decide⟩, by decide, by decide, by decide, by decide, by decide, H2 h2h, H6 h6h, h2b, h6b⟩
      · exact ⟨⟨3, by decide⟩, ⟨5, by decide⟩, by decide, by decide, by decide, by decide, by decide, H3 h3h, H5 h5h, h3b, h5b⟩
      · exact ⟨⟨3, by decide⟩, ⟨6, by decide⟩, by decide, by decide, by decide, by decide, by decide, H3 h3h, H6 h6h, h3b, h6b⟩
      · exact ⟨⟨5, by decide⟩, ⟨6, by decide⟩, by decide, by decide, by decide, by decide, by decide, H5 h5h, H6 h6h, h5b, h6b⟩
    have exN : ∃ d : Fin 7, d.1 ≠ 0 ∧ d.1 ≠ 4 ∧ nodeAssump d.1 = .honest ∧ isN (e.slot d) = true := by
      rcases h1n with (((⟨hh, hn⟩ | ⟨hh, hn⟩) | ⟨hh, hn⟩) | ⟨hh, hn⟩) | ⟨hh, hn⟩
      · exact ⟨⟨1, by decide⟩, by decide, by decide, H1 hh, hn⟩
      · exact ⟨⟨2, by decide⟩, by decide, by decide, H2 hh, hn⟩
      · exact ⟨⟨3, by decide⟩, by decide, by decide, H3 hh, hn⟩
      · exact ⟨⟨5, by decide⟩, by decide, by decide, H5 hh, hn⟩
      · exact ⟨⟨6, by decide⟩, by decide, by decide, H6 hh, hn⟩
    obtain ⟨a, b, hab, ha0, ha4, hb0, hb4, hah, hbh, habk, hbbk⟩ := exB
    obtain ⟨d, hd0, hd4, hdh, hdn⟩ := exN
    obtain ⟨hap, _, _, _, hab_ev, hanf⟩ := getB a ha0 ha4 hah habk
    obtain ⟨hbp, _, _, _, hbb_ev, hbnf⟩ := getB b hb0 hb4 hbh hbbk
    have had : a.1 ≠ d.1 := fun he => by
      have : a = d := Fin.ext he; subst this; rw [hdn] at hanf; cases hanf
    have hbd : b.1 ≠ d.1 := fun he => by
      have : b = d := Fin.ext he; subst this; rw [hdn] at hbnf; cases hbnf
    have hsd := h.slots d hdh; rw [isN_eq.1 hdn] at hsd
    exact ⟨a.1, b.1, d.1, hap, hbp, hmemP d.1 d.2, ha0, ha4, hb0, hb4, hd0, hd4,
      hab, had, hbd, hah, hbh, hdh, hab_ev, hbb_ev, hsd.2⟩

end Semantics

/-! ## Executable matcher for seven-member fast commits -/

/-- Local observation of a single sender column relative to a candidate value `x`. -/
inductive Obs where
  | B | M | X | S | U | N | R (s : Sym)
  deriving DecidableEq

/-- Whether a pattern column symbol `pat` is satisfied by local observation `obs`. -/
def Sym.matchesObs (pat : Sym) (obs : Obs) : Bool :=
  match pat with
  | .B => true
  | .M => obs == .M
  | .S => obs == .S || obs == .M || obs == .X
  | .U => obs == .U
  | .N => obs == .N || obs == .U
  | .T => obs == .N || obs == .U
  | r  => obs == .R r

/-- Whether table entry `e` matches observer `nid` with observations `w`, auxiliary
advertisements `aux1`/`aux2`, and self-backing flag `owns`. -/
def Entry.matches (nid : ℕ) (w : Fin 7 → Obs) (aux1 aux2 owns : Bool) (e : Entry) : Bool :=
  e.own.matches nid &&
  (e.isSwitch || owns) &&
  (match e.aux with
   | .none => true
   | .a1 => aux1
   | .a2 => aux2) &&
  e.s0.matchesObs (w ⟨0, by decide⟩) &&
  e.s1.matchesObs (w ⟨1, by decide⟩) &&
  e.s2.matchesObs (w ⟨2, by decide⟩) &&
  e.s3.matchesObs (w ⟨3, by decide⟩) &&
  e.s4.matchesObs (w ⟨4, by decide⟩) &&
  e.s5.matchesObs (w ⟨5, by decide⟩) &&
  e.s6.matchesObs (w ⟨6, by decide⟩)

/-- Select the first matching table entry for observer `nid`. -/
def select (nid : ℕ) (w : Fin 7 → Obs) (aux1 aux2 owns : Bool) : Option Entry :=
  match regEntries.find? (fun e => e.matches nid w aux1 aux2 owns) with
  | some e => some e
  | none =>
    if owns then (augFor nid).find? (fun e => e.matches nid w aux1 aux2 owns)
    else none

theorem select_spec {nid : ℕ} {w : Fin 7 → Obs} {aux1 aux2 owns : Bool} {e : Entry}
    (h : select nid w aux1 aux2 owns = some e) :
    e ∈ allEntries ∧ e.matches nid w aux1 aux2 owns = true := by
  unfold select at h
  cases hf : regEntries.find? (fun e => e.matches nid w aux1 aux2 owns) with
  | some e' =>
    rw [hf] at h; cases h
    exact ⟨mem_allEntries_of_reg (List.mem_of_find?_eq_some hf), List.find?_some hf⟩
  | none =>
    rw [hf] at h
    split_ifs at h with hown
    exact ⟨mem_allEntries_of_augFor (List.mem_of_find?_eq_some h), List.find?_some h⟩

theorem Entry.matches_slot {nid : ℕ} {w : Fin 7 → Obs} {aux1 aux2 owns : Bool} {e : Entry}
    (hm : e.matches nid w aux1 aux2 owns = true) (p : Fin 7) :
    (e.slot p).matchesObs (w p) = true := by
  simp only [Entry.matches, Bool.and_eq_true] at hm
  match p with
  | ⟨0, _⟩ => exact hm.1.1.1.1.1.1.2
  | ⟨1, _⟩ => exact hm.1.1.1.1.1.2
  | ⟨2, _⟩ => exact hm.1.1.1.1.2
  | ⟨3, _⟩ => exact hm.1.1.1.2
  | ⟨4, _⟩ => exact hm.1.1.2
  | ⟨5, _⟩ => exact hm.1.2
  | ⟨6, _⟩ => exact hm.2

theorem Entry.switch_spec {e : Entry} {nid : ℕ} (hmem : e ∈ allEntries)
    (hsw : e.isSwitch = true) (hom : e.own.matches nid = true) :
    ∃ hlt : nid < 7, nid ≠ 0 ∧ e.slot ⟨nid, hlt⟩ = .T := by
  have hok := entryOk_of_mem hmem
  simp only [entryOk, entrySlotsValid, hsw, ↓reduceIte, Bool.and_eq_true] at hok
  have hswOk := hok.1.1.1.2
  cases ho : e.own <;> rw [ho] at hswOk hom
  all_goals simp only [Own.matches, Bool.and_eq_true, beq_iff_eq] at hswOk hom
  · cases hswOk
  · subst hom; exact ⟨by decide, by decide, isT_eq.1 hswOk.1.1.1.1.1.1⟩
  · subst hom; exact ⟨by decide, by decide, isT_eq.1 hswOk.1.1.1.1.1.1⟩
  · subst hom; exact ⟨by decide, by decide, isT_eq.1 hswOk.1.1.1.1.1.1⟩
  · subst hom; exact ⟨by decide, by decide, isT_eq.1 hswOk.1.1.1.1.1.1⟩
  · subst hom; exact ⟨by decide, by decide, isT_eq.1 hswOk.1.1.1.1.1.1⟩
  · subst hom; exact ⟨by decide, by decide, isT_eq.1 hswOk.1.1.1.1.1.1⟩
  · cases hswOk

theorem Entry.slot_eq_S_imp {e : Entry} (hmem : e ∈ allEntries) {p : Fin 7}
    (hs : e.slot p = .S) : p.1 = 4 := by
  have hok := entryOk_of_mem hmem
  simp only [entryOk, entrySlotsValid, Bool.and_eq_true, Bool.not_eq_true'] at hok
  have h0 := isBM_eq.1 hok.1.1.1.1.1.1.1.1.1.1
  have h1 := hok.1.1.1.1.1.1.1.1.1.2
  have h2 := hok.1.1.1.1.1.1.1.1.2
  have h3 := hok.1.1.1.1.1.1.1.2
  have h5 := hok.1.1.1.1.1.1.2
  have h6 := hok.1.1.1.1.1.2
  match p with
  | ⟨0, _⟩ => simp only [Entry.slot] at hs; rcases h0 with h0 | h0 <;> rw [h0] at hs <;> cases hs
  | ⟨1, _⟩ => simp only [Entry.slot] at hs; rw [hs] at h1; cases h1
  | ⟨2, _⟩ => simp only [Entry.slot] at hs; rw [hs] at h2; cases h2
  | ⟨3, _⟩ => simp only [Entry.slot] at hs; rw [hs] at h3; cases h3
  | ⟨4, _⟩ => rfl
  | ⟨5, _⟩ => simp only [Entry.slot] at hs; rw [hs] at h5; cases h5
  | ⟨6, _⟩ => simp only [Entry.slot] at hs; rw [hs] at h6; cases h6

end Das.Strict
