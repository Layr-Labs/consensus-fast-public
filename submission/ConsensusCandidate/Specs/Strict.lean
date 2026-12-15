import Consensus.Model.ConfigByzantineStandard

/-!
# Strict rosters and primary endorsements

Each genuine reporter fixes a single positive value or a single immutable
row.  The observations of a Byzantine sender can differ at every recipient.
The statements below only use the reports of honest participants. The list
representing a quorum need not be sorted, and repeated IDs add no strength.
-/

open Byzantine

namespace Das.Strict

variable {α : Type} [ConsensusParticipant] [ConsensusCommittee]

section Count

variable [std : StandardConfig 2]
include std

private theorem seven : participants.toFinset.card = 7 := by
  rw [List.toFinset_card_of_nodup (byzantine_participant_nodup 2),
    byzantine_participant_len 2]

private theorem member7 {i : ℕ} (hi : i < 7) : i ∈ participants := by
  rw [StandardConfig.participants_eq (f := 2), List.mem_range]
  exact hi

private theorem five {q : List ℕ} (hq : IsQuorum q) :
    ∃ S : Finset ℕ, S ⊆ participants.toFinset ∧ S.card = 5 ∧ ∀ i ∈ S, i ∈ q := by
  obtain ⟨a, ha, hsub⟩ := hq
  refine ⟨a.toFinset, fun _ h => List.mem_toFinset.mpr
    (quorum_valid 2 ha (List.mem_toFinset.mp h)), ?_, fun _ h => hsub (List.mem_toFinset.mp h)⟩
  rw [List.toFinset_card_of_nodup (quorum_nodup 2 ha), quorum_len 2 ha]

/-- If a quorum omits two named participants, every other participant is in it. -/
theorem contains_rest {q : List ℕ} (hq : IsQuorum q) {i j : ℕ}
    (hi : i ∈ participants) (hj : j ∈ participants) (hne : i ≠ j)
    (hni : i ∉ q) (hnj : j ∉ q) {u : ℕ} (hu : u ∈ participants)
    (hui : u ≠ i) (huj : u ≠ j) : u ∈ q := by
  obtain ⟨S, hs, h5, hmem⟩ := five hq
  have hip := List.mem_toFinset.mpr hi
  have hjp := Finset.mem_erase.mpr ⟨Ne.symm hne, List.mem_toFinset.mpr hj⟩
  have hsub : S ⊆ (participants.toFinset.erase i).erase j := by
    intro a ha
    exact Finset.mem_erase.mpr ⟨fun he => hnj (he ▸ hmem a ha),
      Finset.mem_erase.mpr ⟨fun he => hni (he ▸ hmem a ha), hs ha⟩⟩
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_erase_of_mem hjp, Finset.card_erase_of_mem hip, seven, h5])
  apply hmem u
  rw [heq]
  exact Finset.mem_erase.mpr ⟨huj, Finset.mem_erase.mpr ⟨hui, List.mem_toFinset.mpr hu⟩⟩

private theorem omit_union {A B : Finset ℕ}
    (ha : A ⊆ participants.toFinset) (hb : B ⊆ participants.toFinset)
    {p : ℕ} (hp : p ∈ participants) (hpa : p ∉ A) (hpb : p ∉ B) :
    (A ∪ B).card ≤ 6 := by
  have hs : A ∪ B ⊆ participants.toFinset.erase p := by
    intro i hi
    refine Finset.mem_erase.mpr ⟨?_, Finset.union_subset ha hb hi⟩
    intro he
    subst i
    exact (Finset.mem_union.mp hi).elim hpa hpb
  have hc := Finset.card_le_card hs
  rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr hp), seven] at hc
  exact hc

variable [ConsensusNodeAssump] [ca : ConsensusAssump]
include ca

/-- Two quorums have a second common honest participant if one omits p
and either the other omits p as well, or p is faulty. When both facts
hold there are at least three common honest participants. For that
stronger bound, the shared omission can also be a different position. -/
private theorem intersection {q r : List ℕ} (hq : IsQuorum q) (hr : IsQuorum r)
    {p : ℕ} (hp : p ∈ participants) (hq0 : p ∉ q)
    (hor : p ∉ r ∨ nodeAssump p ≠ .honest) :
    ∃ W : Finset ℕ, 2 ≤ W.card ∧ ((∃ z ∈ participants, z ∉ q ∧ z ∉ r) →
      nodeAssump p ≠ .honest → 3 ≤ W.card) ∧
      ∀ i ∈ W, i ∈ q ∧ i ∈ r ∧ i ∈ participants ∧ nodeAssump i = .honest := by
  obtain ⟨A, ha, a5, aq⟩ := five hq
  obtain ⟨B, hb, b5, br⟩ := five hr
  obtain ⟨H, hh, h5, hm⟩ := five honest_set_quorum
  have hap : p ∉ A := fun h => hq0 (aq _ h)
  have hup : A ∩ B ⊆ participants.toFinset := fun _ h => ha (Finset.mem_inter.mp h).1
  have u1 := Finset.card_le_card (Finset.union_subset ha hb)
  have u2 := Finset.card_le_card (Finset.union_subset hup hh)
  rw [seven] at u1 u2
  have e1 := Finset.card_union_add_card_inter A B
  have e2 := Finset.card_union_add_card_inter (A ∩ B) H
  have left : p ∉ r → (A ∪ B).card ≤ 6 :=
    fun h => omit_union ha hb hp hap (fun h' => h (br _ h'))
  have right : nodeAssump p ≠ .honest → ((A ∩ B) ∪ H).card ≤ 6 :=
    fun h => omit_union hup hh hp (fun h' => hap (Finset.mem_inter.mp h').1)
      (fun h' => h ((honest_set_correct p).mp (hm _ h')).2)
  refine ⟨(A ∩ B) ∩ H, ?_, ?_, ?_⟩
  · rcases hor with h | h
    · have := left h
      omega
    · have := right h
      omega
  · rintro ⟨z, hz, hzq, hzr⟩ h'
    have := omit_union ha hb hz (fun hm => hzq (aq _ hm)) (fun hm => hzr (br _ hm))
    have := right h'
    omega
  · intro i hi
    obtain ⟨hab, hiH⟩ := Finset.mem_inter.mp hi
    obtain ⟨hia, hib⟩ := Finset.mem_inter.mp hab
    exact ⟨aq _ hia, br _ hib, (honest_set_correct i).mp (hm _ hiH)⟩

/-- A second genuine sender, other than the one potentially ambiguous row. -/
theorem another {q r : List ℕ} (hq : IsQuorum q) (hr : IsQuorum r)
    {p : ℕ} (hp : p ∈ participants) (hq0 : p ∉ q)
    (hor : p ∉ r ∨ nodeAssump p ≠ .honest) (s : ℕ) :
    ∃ i ∈ q, i ∈ r ∧ i ∈ participants ∧ nodeAssump i = .honest ∧ i ≠ s := by
  obtain ⟨W, hw, _, hm⟩ := intersection hq hr hp hq0 hor
  by_contra hn
  have hs : W ⊆ ({s} : Finset ℕ) := by
    intro i hi
    obtain ⟨ha, hb, hp', hh⟩ := hm i hi
    exact Finset.mem_singleton.mpr (by
      by_contra hne
      exact hn ⟨i, ha, hb, hp', hh, hne⟩)
  have := Finset.card_le_card hs
  rw [Finset.card_singleton] at this
  omega

/-- One roster excludes the faulty primary and both omit a common
position. A genuine sender remains after two more exclusions. -/
private theorem another_pair {q r : List ℕ} (hq : IsQuorum q) (hr : IsQuorum r)
    (hq0 : 0 ∉ q) (hmiss : ∃ z ∈ participants, z ∉ q ∧ z ∉ r)
    (h0 : nodeAssump 0 ≠ .honest) (s t : ℕ) :
    ∃ i ∈ q, i ∈ r ∧ i ∈ participants ∧ nodeAssump i = .honest ∧ i ≠ s ∧ i ≠ t := by
  obtain ⟨W, _, hw, hm⟩ := intersection hq hr (member7 (by decide : 0 < 7)) hq0 (.inr h0)
  have hw3 := hw hmiss h0
  by_contra hn
  have hs : W ⊆ insert s ({t} : Finset ℕ) := by
    intro i hi
    obtain ⟨ha, hb, hp, hh⟩ := hm i hi
    by_cases h : i = s
    · exact Finset.mem_insert.mpr (.inl h)
    exact Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr (by
      by_contra hne
      exact hn ⟨i, ha, hb, hp, hh, h, hne⟩)))
  have hle := Finset.card_le_card hs
  have htwo := Finset.card_insert_le s ({t} : Finset ℕ)
  rw [Finset.card_singleton] at htwo
  omega

/-- Two switching rosters both exclude the faulty primary. A genuine
sender remains after removing the two switching positions. -/
theorem another_two {q r : List ℕ} (hq : IsQuorum q) (hr : IsQuorum r)
    (hq0 : 0 ∉ q) (hr0 : 0 ∉ r) (h0 : nodeAssump 0 ≠ .honest) (s t : ℕ) :
    ∃ i ∈ q, i ∈ r ∧ i ∈ participants ∧ nodeAssump i = .honest ∧ i ≠ s ∧ i ≠ t :=
  another_pair hq hr hq0 ⟨0, member7 (by decide), hq0, hr0⟩ h0 s t

end Count

variable [ConsensusNodeAssump]

/-- The same row label can be used at several rosters. The key is a
deterministic function of the reporter and its immutable original label. -/
inductive Allowed (key : ℕ → List ℕ → ℕ) (i : ℕ) (u q : List ℕ) : Prop
  | same : i ≠ 0 → q = u → Allowed key i u q
  | one : i = 1 → 6 ∉ u → 6 ∉ q → Allowed key i u q
  | triangle : i = 1 → 6 ∈ u → 0 ∉ u → 5 ∉ u →
    6 ∉ q → (0 ∉ q ∨ 5 ∉ q) → Allowed key i u q
  | six : i = 6 → key i u ∈ participants → key i u ∉ u → key i u ∉ q → Allowed key i u q
  | five : i = 5 → key i u ∈ participants → key i u ≠ 0 → key i u ≠ 6 →
    key i u ∉ u → 0 ∉ u → key i u ∉ q → 6 ∉ q → Allowed key i u q

/-- Sender facts at a common reachable state. A row label is the sender's
own roster, before any alternative interpretation by a receiver. -/
structure Facts (α : Type) where
  vote : ℕ → α → Prop
  row : ℕ → List ℕ → Prop
  mark : ℕ → Option α → Prop
  advert : α → Prop
  aux : α → Prop
  aux_unique : ∀ x y, nodeAssump 1 = .honest → aux x → aux y → x = y
  key : ℕ → List ℕ → ℕ
  vote_unique : ∀ i x y, nodeAssump i = .honest → vote i x → vote i y → x = y
  row_unique : ∀ i u w, nodeAssump i = .honest → row i u → row i w → u = w
  disjoint : ∀ i x u, nodeAssump i = .honest → vote i x → row i u → False
  positive : ∀ i x, nodeAssump i = .honest → mark i (some x) → vote i x
  source : ∀ i x, nodeAssump i = .honest → nodeAssump 0 = .honest →
    mark i (some x) → advert x
  unique : ∀ x y, nodeAssump 0 = .honest → advert x → advert y → y = x

/-- No sender outside q can replace a missing position. The positive
subquorum supplies either a genuine vote or the unique advertisement
from a genuine row sender at position 1. The latter is available as
origin evidence only when the primary is omitted. An unresolved
symbol additionally implies that the omitted primary is faulty. -/
structure Regular (F : Facts α) (q : List ℕ) (x : α) : Prop where
  quorum : IsQuorum q
  primary : 0 ∈ q → nodeAssump 0 = .honest → F.advert x
  support : ∀ i ∈ q, nodeAssump i = .honest →
    F.vote i x ∨ (∃ u, F.row i u ∧ Allowed F.key i u q) ∨
      (i = 1 ∧ 0 ∉ q ∧ nodeAssump 0 ≠ .honest)
  origin : ∃ w, IsWeakQuorum w ∧ w ⊆ q ∧ ∀ i ∈ w, nodeAssump i = .honest →
    F.vote i x ∨ (i = 1 ∧ 0 ∉ q ∧
      (nodeAssump 0 ≠ .honest ∨ (F.aux x ∧ ∃ u, F.row i u)))

/-- Only the switching sender can be exempt from the marked-positive
condition. The comparison does not need to assume that its old value
was different. The recovery layer can require its neutral mark. -/
structure Switch (F : Facts α) (q : List ℕ) (s : ℕ) (x : α) : Prop where
  quorum : IsQuorum q
  absent : 0 ∉ q
  member : s ∈ q
  support : ∀ i ∈ q, i ≠ s → nodeAssump i = .honest → F.mark i (some x)

variable {F : Facts α} {q r u : List ℕ} {i s t : ℕ} {x y : α}

/-- On distinct rosters only one reporter can have an ambiguous row.
When both contain 6 that reporter is 6. With 6 on just one side and
5 in both rosters it is 5. The new alternatives for sender 1 are safe
because its label with 6 present omits 5. -/
private def sharedReporter (q r : List ℕ) : ℕ :=
  if 6 ∈ q ∧ 6 ∈ r then 6
  else if (6 ∈ q ∨ 6 ∈ r) ∧ 5 ∈ q ∧ 5 ∈ r then 5
  else 1

private def Shared (i : ℕ) (q r : List ℕ) : Prop :=
  (∃ p ∈ participants, p ∉ q ∧ p ∉ r) ∧ i = sharedReporter q r

omit [ConsensusCommittee] [ConsensusNodeAssump] in
private theorem Shared.unique {j : ℕ} (a : Shared i q r) (b : Shared j q r) : i = j :=
  a.2.trans b.2.symm

section Agreement

variable [std : StandardConfig 2]
include std

omit [ConsensusNodeAssump] in
private theorem shared_of_labels {key : ℕ → List ℕ → ℕ}
    (hq : IsQuorum q) (hr : IsQuorum r) (hiq : i ∈ q) (hir : i ∈ r)
    {a : ℕ} (haq : a ∈ q) (hap : a ∈ participants) (har : a ∉ r)
    (hl : Allowed key i u q) (hl' : Allowed key i u r) : Shared i q r := by
  have h6 := member7 (by decide : 6 < 7)
  have h5 := member7 (by decide : 5 < 7)
  have h0 := member7 (by decide : 0 < 7)
  cases hl with
  | same _ h =>
    subst q
    cases hl' with
    | same _ he => exact (har (he.symm ▸ haq)).elim
    | one hi hu hv => exact ⟨⟨6, h6, hu, hv⟩, by simp [sharedReporter, hi, hu, hv]⟩
    | triangle hi _ hu0 hu5 hv hw =>
      refine ⟨?_, by simp [sharedReporter, hi, hu5, hv]⟩
      exact hw.elim (fun h => ⟨0, h0, hu0, h⟩) (fun h => ⟨5, h5, hu5, h⟩)
    | six hi hp hu hv =>
      subst i
      exact ⟨⟨_, hp, hu, hv⟩, by simp [sharedReporter, hiq, hir]⟩
    | five hi hp hn0 hn6 hu hu0 hv hv6 =>
      have hm := contains_rest hq hp h0 hn0 hu hu0 h6 (Ne.symm hn6) (by decide)
      subst i
      exact ⟨⟨_, hp, hu, hv⟩, by simp [sharedReporter, hiq, hir, hm, hv6]⟩
  | one hi hu hv =>
    subst i
    cases hl' with
    | same _ h =>
      subst r
      exact ⟨⟨6, h6, hv, hu⟩, by simp [sharedReporter, hv, hu]⟩
    | one _ _ hw => exact ⟨⟨6, h6, hv, hw⟩, by simp [sharedReporter, hv, hw]⟩
    | triangle _ hm _ _ _ _ => exact (hu hm).elim
    | six h _ _ _ => cases h
    | five h _ _ _ _ _ _ _ => cases h
  | triangle hi hu6 hu0 hu5 hv hw =>
    subst i
    cases hl' with
    | same _ he =>
      subst r
      refine ⟨?_, by simp [sharedReporter, hv, hu5]⟩
      exact hw.elim (fun h => ⟨0, h0, h, hu0⟩) (fun h => ⟨5, h5, h, hu5⟩)
    | one _ hn _ => exact (hn hu6).elim
    | triangle _ _ _ _ ht _ => exact ⟨⟨6, h6, hv, ht⟩, by simp [sharedReporter, hv, ht]⟩
    | six h _ _ _ => cases h
    | five h _ _ _ _ _ _ _ => cases h
  | six hi hp hu hv =>
    subst i
    cases hl' with
    | same _ h =>
      subst r
      exact ⟨⟨_, hp, hv, hu⟩, by simp [sharedReporter, hiq, hir]⟩
    | one h _ _ => cases h
    | triangle h _ _ _ _ _ => cases h
    | six _ _ _ hw => exact ⟨⟨_, hp, hv, hw⟩, by simp [sharedReporter, hiq, hir]⟩
    | five h _ _ _ _ _ _ _ => cases h
  | five hi hp hn0 hn6 hu hu0 hv hv6 =>
    subst i
    cases hl' with
    | same _ h =>
      subst r
      have hm := contains_rest hr hp h0 hn0 hu hu0 h6 (Ne.symm hn6) (by decide)
      exact ⟨⟨_, hp, hv, hu⟩, by simp [sharedReporter, hiq, hir, hv6, hm]⟩
    | one h _ _ => cases h
    | triangle h _ _ _ _ _ => cases h
    | six h _ _ _ => cases h
    | five _ _ _ _ _ _ hw hw6 =>
      exact (har (contains_rest hr hp h6 hn6 hw hw6 hap
        (fun he => hv (he ▸ haq)) (fun he => hv6 (he ▸ haq)))).elim

variable [ca : ConsensusAssump]
include ca

/-- If the only honest origin is the row at position 1, its
advertisement fixes the value. When the omitted primary is faulty,
substituting it for position 1 in the weak quorum guarantees a
genuine explicit vote. -/
private theorem Regular.genuineAux (h : Regular F q x) :
    ∃ i ∈ q, i ∈ participants ∧ nodeAssump i = .honest ∧
      (F.vote i x ∨ (i = 1 ∧ F.aux x ∧ (∃ u, F.row i u) ∧ nodeAssump 0 = .honest)) := by
  obtain ⟨w, ⟨l, hl, hlw⟩, hwq, hm⟩ := h.origin
  obtain ⟨i, hi, hh⟩ := weak_quorum_exists_honest (show IsWeakQuorum l from
    ⟨l, hl, List.Subset.refl _⟩)
  rcases hm i (hlw hi) hh with hv | ⟨rfl, hab, he⟩
  · exact ⟨i, hwq (hlw hi), weak_quorum_valid 2 hl hi, hh, .inl hv⟩
  by_cases h0 : nodeAssump 0 = .honest
  · obtain ⟨adv, row⟩ := he.resolve_left (fun hn => hn h0)
    exact ⟨1, hwq (hlw hi), weak_quorum_valid 2 hl hi, hh, .inr ⟨rfl, adv, row, h0⟩⟩
  let v := l.filter fun i => decide (i ≠ 1)
  have sub : v.Sublist l := List.filter_sublist
  have vq : v ⊆ q := List.Subset.trans sub.subset (List.Subset.trans hlw hwq)
  have vp : v ⊆ participants := List.Subset.trans sub.subset (weak_quorum_valid 2 hl)
  have hnodup : (0 :: v).Nodup :=
    List.nodup_cons.mpr ⟨fun ha => hab (vq ha), (weak_quorum_nodup 2 hl).sublist sub⟩
  have hall : 0 :: v ⊆ participants := by
    intro j hj
    rcases List.mem_cons.mp hj with rfl | h'
    · exact member7 (by decide)
    · exact vp h'
  have hweak : IsWeakQuorum (0 :: v) := by
    have hlen : l ⊆ 1 :: v := by
      intro j hj
      by_cases h1 : j = 1
      · exact List.mem_cons.mpr (.inl h1)
      exact List.mem_cons.mpr (.inr (List.mem_filter.mpr ⟨hj, decide_eq_true h1⟩))
    apply (byzantine_weak_quorum_iff 2 _ hall hnodup).mpr
    have hc := (weak_quorum_nodup 2 hl).length_le_of_subset hlen
    rw [weak_quorum_len 2 hl, List.length_cons] at hc
    exact hc
  obtain ⟨j, hj, hjh⟩ := weak_quorum_exists_honest hweak
  rcases List.mem_cons.mp hj with rfl | hjv
  · exact (h0 hjh).elim
  have hj1 : j ≠ 1 := of_decide_eq_true (List.mem_filter.mp hjv).2
  rcases hm j (hlw (sub.subset hjv)) hjh with hpos | he
  · exact ⟨j, vq hjv, vp hjv, hjh, .inl hpos⟩
  · exact (hj1 he.1).elim

private def Missing (F : Facts α) (q : List ℕ) (x : α) : Prop :=
  0 ∉ q ∧ nodeAssump 0 ≠ .honest ∧ ¬ F.vote 1 x

omit std ca in
private theorem Regular.bound (h : Regular F q x) (i : ℕ) (hi : i ∈ q)
    (hh : nodeAssump i = .honest) (ok : i ≠ 1 ∨ ¬ Missing F q x) :
    F.vote i x ∨ ∃ u, F.row i u ∧ Allowed F.key i u q := by
  rcases h.support i hi hh with hv | hr | ⟨rfl, hab, h0⟩
  · exact .inl hv
  · exact .inr hr
  · left
    by_contra hn
    exact ok.elim (fun h1 => h1 rfl) (fun hm => hm ⟨hab, h0, hn⟩)

private theorem Regular.eqBoundAux (h : Regular F q x) (g : Regular F r y)
    (hq : ¬ Missing F q x) (hr' : ¬ Missing F r y)
    {a : ℕ} (haq : a ∈ q) (hap : a ∈ participants)
    (hah : nodeAssump a = .honest) (hav : F.vote a x) : x = y := by
  by_contra hne
  have har : a ∉ r := by
    intro ha
    rcases g.bound a ha hah (.inr hr') with hv | ⟨_, hrow, _⟩
    · exact hne (F.vote_unique a x y hah hav hv)
    exact F.disjoint _ _ _ hah hav hrow
  have shared : ∀ i ∈ q, i ∈ r → nodeAssump i = .honest → Shared i q r := by
    intro j hj hr hh
    rcases h.bound j hj hh (.inr hq) with hv | ⟨u, hrow, hu⟩ <;>
      rcases g.bound j hr hh (.inr hr') with hv' | ⟨v, hrow', hv'⟩
    · exact (hne (F.vote_unique j x y hh hv hv')).elim
    · exact (F.disjoint _ _ _ hh hv hrow').elim
    · exact (F.disjoint _ _ _ hh hv' hrow).elim
    · have he := F.row_unique j u v hh hrow hrow'
      subst v
      exact shared_of_labels h.quorum g.quorum hj hr haq hap har hu hv'
  obtain ⟨j, hj, hr, hh⟩ := quorum_overlap_exists_honest h.quorum g.quorum
  have hrow := shared j hj hr hh
  obtain ⟨p, hp, hpq, hpr⟩ := hrow.1
  obtain ⟨u, hu, hu', _, huh, hne'⟩ := another h.quorum g.quorum hp hpq (.inl hpr) j
  exact hne' ((shared u hu hu' huh).unique hrow)

/-- A symbolic position is the only potential non-voter unless there is
a shared row. In the latter case the extra common omission provides
another genuine participant. -/
private theorem Regular.eqMissingAux (h : Regular F q x) (g : Regular F r y)
    (hm : Missing F q x) : x = y := by
  by_contra hne
  obtain ⟨a, haq, hap, hah, hva⟩ := h.genuineAux
  have hav := hva.resolve_right (fun hx => hm.2.1 hx.2.2.2)
  have ha1 : a ≠ 1 := by
    intro ha
    subst a
    exact hm.2.2 hav
  have har : a ∉ r := by
    intro ha
    rcases g.bound a ha hah (.inl ha1) with hv | ⟨_, hrow, _⟩
    · exact hne (F.vote_unique a x y hah hav hv)
    exact F.disjoint _ _ _ hah hav hrow
  have shared : ∀ i ∈ q, i ∈ r → nodeAssump i = .honest → i ≠ 1 → Shared i q r := by
    intro j hj hr hh hj1
    rcases h.bound j hj hh (.inl hj1) with hv | ⟨u, hrow, hu⟩ <;>
      rcases g.bound j hr hh (.inl hj1) with hv' | ⟨v, hrow', hv'⟩
    · exact (hne (F.vote_unique j x y hh hv hv')).elim
    · exact (F.disjoint _ _ _ hh hv hrow').elim
    · exact (F.disjoint _ _ _ hh hv' hrow).elim
    · have he := F.row_unique j u v hh hrow hrow'
      subst v
      exact shared_of_labels h.quorum g.quorum hj hr haq hap har hu hv'
  obtain ⟨j, hj, hr, _, hh, hj1⟩ :=
    another h.quorum g.quorum (member7 (by decide : 0 < 7)) hm.1 (.inr hm.2.1) 1
  have hrow := shared j hj hr hh hj1
  obtain ⟨u, hu, hu', _, huh, hu1, hne'⟩ :=
    another_pair h.quorum g.quorum hm.1 hrow.1 hm.2.1 1 j
  exact hne' ((shared u hu hu' huh hu1).unique hrow)

private theorem Regular.eqAux (h : Regular F q x) (g : Regular F r y) : x = y := by
  by_cases hq : Missing F q x
  · exact h.eqMissingAux g hq
  by_cases hr : Missing F r y
  · exact (g.eqMissingAux h hr).symm
  obtain ⟨a, haq, hap, hah, hav | ⟨rfl, hx, _, _⟩⟩ := h.genuineAux
  · exact h.eqBoundAux g hq hr haq hap hah hav
  obtain ⟨b, hbr, hbp, hbh, hbv | ⟨_, hy, _, _⟩⟩ := g.genuineAux
  · exact (g.eqBoundAux h hr hq hbr hbp hbh hbv).symm
  exact F.aux_unique x y hah hx hy

omit ca in
/-- Among the four marked voters, exclude any one additional position.
In particular, excluding participant 1 gives a direct comparison with a
shortcut even if the symbolic voter endorsed another primary value. -/
private theorem Switch.votersAux (h : Switch F q s x) (j : ℕ) :
    ∃ w, IsWeakQuorum w ∧ w ⊆ q ∧ w ⊆ participants ∧
      ∀ i ∈ w, i ≠ s ∧ i ≠ j ∧ (nodeAssump i = .honest → F.mark i (some x)) := by
  obtain ⟨l, hl, hlq⟩ := h.quorum
  let w := l.filter fun i => decide (i ≠ s ∧ i ≠ j)
  have sub : w.Sublist l := List.filter_sublist
  have qp : w ⊆ participants := List.Subset.trans sub.subset (quorum_valid 2 hl)
  have sel : w ⊆ q := List.Subset.trans sub.subset hlq
  refine ⟨w, ?_, sel, qp, ?_⟩
  · have hc : l ⊆ s :: j :: w := by
      intro a ha
      by_cases hs : a = s
      · exact List.mem_cons.mpr (.inl hs)
      by_cases hj : a = j
      · exact List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl hj)))
      exact List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr
        (List.mem_filter.mpr ⟨ha, decide_eq_true ⟨hs, hj⟩⟩))))
    apply (byzantine_weak_quorum_iff 2 w qp ((quorum_nodup 2 hl).sublist sub)).mpr
    have hc' := (quorum_nodup 2 hl).length_le_of_subset hc
    rw [quorum_len 2 hl, List.length_cons, List.length_cons] at hc'
    omega
  · intro a ha
    have he : a ≠ s ∧ a ≠ j := of_decide_eq_true (List.mem_filter.mp ha).2
    exact ⟨he.1, he.2, h.support a (sel ha) he.1⟩

private theorem Switch.otherAux (h : Switch F q s x) (j : ℕ) :
    ∃ i ∈ q, i ∈ participants ∧ i ≠ s ∧ i ≠ j ∧
      nodeAssump i = .honest ∧ F.mark i (some x) ∧ F.vote i x := by
  obtain ⟨w, hw, hq, hp, hs⟩ := h.votersAux j
  obtain ⟨i, hi, hh⟩ := weak_quorum_exists_honest hw
  obtain ⟨is, ij, hm⟩ := hs i hi
  exact ⟨i, hq hi, hp hi, is, ij, hh, hm hh, F.positive i x hh (hm hh)⟩

private theorem Switch.advertisedAux (h : Switch F q s x) (h0 : nodeAssump 0 = .honest) :
    F.advert x := by
  obtain ⟨i, _, _, _, _, hh, hm, _⟩ := h.otherAux 1
  exact F.source i x hh h0 hm

private theorem Switch.eqRegularAux (h : Switch F q s x) (g : Regular F r y) :
    x = y := by
  by_cases hm : Missing F r y
  · obtain ⟨i, hi, hj, _, hh, is, i1⟩ :=
      another_two h.quorum g.quorum h.absent hm.1 hm.2.1 s 1
    have hv := F.positive i x hh (h.support i hi is hh)
    rcases g.bound i hj hh (.inl i1) with hv' | ⟨_, hrow, _⟩
    · exact F.vote_unique i x y hh hv hv'
    exact (F.disjoint _ _ _ hh hv hrow).elim
  by_cases hor : 0 ∉ r ∨ nodeAssump 0 ≠ .honest
  · obtain ⟨i, hi, hj, _, hh, is⟩ :=
      another h.quorum g.quorum (member7 (by decide : 0 < 7)) h.absent hor s
    have hv := F.positive i x hh (h.support i hi is hh)
    rcases g.bound i hj hh (.inr hm) with hv' | ⟨_, hrow, _⟩
    · exact F.vote_unique i x y hh hv hv'
    exact (F.disjoint _ _ _ hh hv hrow).elim
  have h0 : nodeAssump 0 = .honest := by
    by_contra hc
    exact hor (.inr hc)
  have h0r : 0 ∈ r := by
    by_contra hc
    exact hor (.inl hc)
  exact F.unique y x h0 (g.primary h0r h0) (h.advertisedAux h0)

private theorem Switch.eqSwitchAux (h : Switch F q s x) (g : Switch F r t y) :
    x = y := by
  by_cases h0 : nodeAssump 0 = .honest
  · exact F.unique y x h0 (g.advertisedAux h0) (h.advertisedAux h0)
  obtain ⟨i, hi, hj, _, hh, is, it⟩ :=
    another_two h.quorum g.quorum h.absent g.absent h0 s t
  exact F.vote_unique i x y hh (F.positive i x hh (h.support i hi is hh))
    (F.positive i y hh (g.support i hj it hh))

end Agreement

/-! ## Interfaces for an ambient standard committee -/

omit [ConsensusNodeAssump] in
private theorem standard2 (f : ℕ) [std : StandardConfig f] (h7 : participants.length = 7) :
    StandardConfig 2 := by
  have hf := byzantine_participant_len f
  have h : f = 2 := by omega
  exact h ▸ std

variable [ca : ConsensusAssump]
include ca

theorem Regular.eq_regular (h : Regular F q x) (f : ℕ) [StandardConfig f]
    (h7 : participants.length = 7) (g : Regular F r y) : x = y := by
  have : StandardConfig 2 := standard2 f h7
  exact h.eqAux g

theorem Switch.eq_regular (h : Switch F q s x) (f : ℕ) [StandardConfig f]
    (h7 : participants.length = 7) (g : Regular F r y) : x = y := by
  have : StandardConfig 2 := standard2 f h7
  exact h.eqRegularAux g

theorem Regular.eq_switch (h : Regular F q x) (f : ℕ) [StandardConfig f]
    (h7 : participants.length = 7) (g : Switch F r t y) : x = y :=
  (g.eq_regular f h7 h).symm

theorem Switch.eq_switch (h : Switch F q s x) (f : ℕ) [StandardConfig f]
    (h7 : participants.length = 7) (g : Switch F r t y) : x = y := by
  have : StandardConfig 2 := standard2 f h7
  exact h.eqSwitchAux g

theorem Regular.genuine (h : Regular F q x) (f : ℕ) [StandardConfig f]
    (h7 : participants.length = 7) :
    ∃ i ∈ q, i ∈ participants ∧ nodeAssump i = .honest ∧
      (F.vote i x ∨ (i = 1 ∧ F.aux x ∧ (∃ u, F.row i u) ∧ nodeAssump 0 = .honest)) := by
  have : StandardConfig 2 := standard2 f h7
  exact h.genuineAux

theorem Switch.other (h : Switch F q s x) (f : ℕ) [StandardConfig f]
    (h7 : participants.length = 7) (j : ℕ) :
    ∃ i ∈ q, i ∈ participants ∧ i ≠ s ∧ i ≠ j ∧
      nodeAssump i = .honest ∧ F.mark i (some x) ∧ F.vote i x := by
  have : StandardConfig 2 := standard2 f h7
  exact h.otherAux j

theorem Switch.genuine (h : Switch F q s x) (f : ℕ) [StandardConfig f]
    (h7 : participants.length = 7) :
    ∃ i ∈ q, i ∈ participants ∧ nodeAssump i = .honest ∧ F.vote i x := by
  obtain ⟨i, hi, hp, _, _, hh, _, hv⟩ := h.other f h7 1
  exact ⟨i, hi, hp, hh, hv⟩

theorem Switch.advertised (h : Switch F q s x) (f : ℕ) [StandardConfig f]
    (h7 : participants.length = 7) (h0 : nodeAssump 0 = .honest) : F.advert x := by
  have : StandardConfig 2 := standard2 f h7
  exact h.advertisedAux h0

omit ca in
theorem Switch.origin (h : Switch F q s x) (f : ℕ) [StandardConfig f]
    (h7 : participants.length = 7) :
    ∃ w, IsWeakQuorum w ∧ w ⊆ q ∧ ∀ i ∈ w, nodeAssump i = .honest → F.vote i x := by
  have : StandardConfig 2 := standard2 f h7
  obtain ⟨w, hw, hq, _, hm⟩ := h.votersAux 1
  exact ⟨w, hw, hq, fun i hi hh => F.positive i x hh ((hm i hi).2.2 hh)⟩

omit ca in
/-- The recovery witness consists of actual supporters. If the symbol
does not bind its sender, replace that position by the omitted faulty
primary. This changes only the witness for recovery. -/
theorem Regular.backers (h : Regular F q x) (f : ℕ) [StandardConfig f]
    (h7 : participants.length = 7) :
    ∃ Q : List ℕ, IsQuorum Q ∧ ∀ i ∈ Q, nodeAssump i = .honest →
      F.vote i x ∨ ∃ u, F.row i u := by
  have : StandardConfig 2 := standard2 f h7
  by_cases hm : Missing F q x
  · obtain ⟨l, hl, hlq⟩ := h.quorum
    let w := l.filter fun i => decide (i ≠ 1)
    have sub : w.Sublist l := List.filter_sublist
    have hsub : w ⊆ q := List.Subset.trans sub.subset hlq
    have hwp : w ⊆ participants := List.Subset.trans sub.subset (quorum_valid 2 hl)
    have hnodup : (0 :: w).Nodup :=
      List.nodup_cons.mpr ⟨fun ha => hm.1 (hsub ha), (quorum_nodup 2 hl).sublist sub⟩
    have hall : 0 :: w ⊆ participants := by
      intro i hi
      rcases List.mem_cons.mp hi with rfl | h'
      · exact member7 (by decide)
      · exact hwp h'
    have hlen : l ⊆ 1 :: w := by
      intro i hi
      by_cases h1 : i = 1
      · exact List.mem_cons.mpr (.inl h1)
      exact List.mem_cons.mpr (.inr (List.mem_filter.mpr ⟨hi, decide_eq_true h1⟩))
    refine ⟨0 :: w, ?_, ?_⟩
    · apply (byzantine_quorum_iff 2 _ hall hnodup).mpr
      have hc := (quorum_nodup 2 hl).length_le_of_subset hlen
      rw [quorum_len 2 hl, List.length_cons] at hc
      exact hc
    · intro i hi hh
      rcases List.mem_cons.mp hi with rfl | hw
      · exact (hm.2.1 hh).elim
      have hi1 : i ≠ 1 := of_decide_eq_true (List.mem_filter.mp hw).2
      exact (h.bound i (hsub hw) hh (.inl hi1)).imp id fun ⟨u, hu, _⟩ => ⟨u, hu⟩
  refine ⟨q, h.quorum, ?_⟩
  intro i hi hh
  exact (h.bound i hi hh (.inr hm)).imp id fun ⟨u, hu, _⟩ => ⟨u, hu⟩

end Das.Strict
