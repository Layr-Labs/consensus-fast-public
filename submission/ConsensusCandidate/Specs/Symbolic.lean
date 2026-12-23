import Consensus.Model.ConfigByzantineStandard

/-!
# One symbolic vote

The primary is 0. Only 3 can issue a symbolic vote. The remaining
participants have to supply explicit endorsements for the shortcut.
These lemmas describe the interface between authenticated records and
the agreement and progress obligations of the public candidate stage.
-/

open Byzantine

namespace Das.Symbolic

variable {α : Type} [ConsensusNodeAssump]

/-- Local facts of the senders at a common state of the execution.
A backer of a value is a positive voter for it or a row sender.
A mark here records the source of the positive vote, independently of
the later public lock. A mark of 'none' is an explicit neutral record. -/
structure Facts (α : Type) where
  vote : ℕ → α → Prop
  back : ℕ → α → Prop
  mark : ℕ → Option α → Prop
  symbol : α → Prop
  advert : α → Prop
  vote_back : ∀ i x y, nodeAssump i = .honest → vote i x → back i y → y = x
  vote_support : ∀ i x, nodeAssump i = .honest → vote i x → back i x
  positive : ∀ i x, nodeAssump i = .honest → mark i (some x) → vote i x
  exclusive : ∀ i x, nodeAssump i = .honest → mark i (some x) → ¬ mark i none
  issued : ∀ x, nodeAssump 3 = .honest → symbol x → mark 3 (some x)
  source : ∀ i x, nodeAssump i = .honest → nodeAssump 0 = .honest →
    mark i (some x) → advert x
  unique : ∀ x y, nodeAssump 0 = .honest → advert x → advert y → y = x

variable [ConsensusParticipant]

/-- The implications of an authenticated shortcut for honest senders.
No identity except 3 is allowed to use an unresolved vote; 3 may also supply
an explicit marked endorsement for the shortcut value. -/
structure Short (F : Facts α) (x : α) : Prop where
  primary : nodeAssump 0 = .honest → F.vote 0 x ∧ F.advert x
  symbolic : nodeAssump 3 = .honest → F.mark 3 (some x) ∨ ∃ z, F.symbol z
  explicit : ∀ i ∈ participants, i ≠ 0 → i ≠ 3 → nodeAssump i = .honest →
    F.mark i (some x)

/-- Received records can be incomplete. A faulty sender can give
arbitrarily many different records, including neutral ones. -/
def Sound (F : Facts α) (R : ℕ → Option α → Prop) : Prop :=
  ∀ i o, nodeAssump i = .honest → R i o → F.mark i o

/-- Availability after honest senders have voted and their terminal
records have arrived. The primary's record is never required. -/
def Complete (R : ℕ → Option α → Prop) : Prop :=
  ∀ i ∈ participants, i ≠ 0 → nodeAssump i = .honest → ∃ o, R i o

/-- Every member of this list has the stated property and belongs
to the committee outside the two special roles. -/
def Others (P : ℕ → Prop) (q : List ℕ) : Prop :=
  ∀ i ∈ q, i ∈ participants ∧ i ≠ 0 ∧ i ≠ 3 ∧ P i

variable [ConsensusCommittee]

/-- At least two other senders are compatible with y.
The artificial 0 accounts for one place in the weak quorum. -/
def Compatible (R : ℕ → Option α → Prop) (y : α) : Prop :=
  ∃ q, IsWeakQuorum (0 :: q) ∧ Others (fun i => R i none ∨ R i (some y)) q

/-- Additional test on a candidate taken from open group states. -/
def OpenGate (R : ℕ → Option α → Prop) (y : α) : Prop :=
  R 3 none ∨ Compatible R y

/-- Three distinct other senders endorse y. -/
def Triple (R : ℕ → Option α → Prop) (y : α) : Prop :=
  ∃ q, IsWeakQuorum q ∧ Others (fun i => R i (some y)) q

/-- At least four other senders have supplied terminal records. -/
def Four (R : ℕ → Option α → Prop) : Prop :=
  ∃ q, IsQuorum (0 :: q) ∧ Others (fun i => ∃ o, R i o) q

/-- If no group state is open, a symbolic sender can retain its
original vote when this test holds. Otherwise it waits for a triple. -/
def KeepGate (R : ℕ → Option α → Prop) (z : α) : Prop :=
  Compatible R z ∨ (Four R ∧ ¬ ∃ y, Triple R y)

section Safety

variable {F : Facts α} {x y z : α} {i : ℕ} {R : ℕ → Option α → Prop}

/-- Every honest participant except 3 voted for the shortcut value. -/
theorem Short.other_vote (h : Short F x) (hp : i ∈ participants) (hi : i ≠ 3)
    (hh : nodeAssump i = .honest) : F.vote i x := by
  by_cases h0 : i = 0
  · subst i
    exact (h.primary hh).1
  exact F.positive i x hh (h.explicit i hp h0 hi hh)

/-- A shortcut permits no honest exception that did not issue a symbol or mark x. -/
theorem Short.eq_nonSymbol (h : Short F x) (hp : i ∈ participants)
    (hh : nodeAssump i = .honest) (hn : i = 3 → ¬ ∃ w, F.symbol w)
    (hy : F.back i y) : y = x := by
  by_cases hi : i = 3
  · subst i
    have hm : F.mark 3 (some x) := (h.symbolic hh).resolve_right (hn rfl)
    exact F.vote_back 3 x y hh (F.positive 3 x hh hm) hy
  exact F.vote_back i x y hh (h.other_vote hp hi hh) hy

/-- A mismatch at an honest symbolic sender implies an equivocating primary. -/
theorem Short.dissent (h : Short F x) (he : nodeAssump 3 = .honest)
    (hs : F.symbol z) (hne : z ≠ x) : nodeAssump 0 ≠ .honest := by
  intro h0
  exact hne (F.unique x z h0 (h.primary h0).2 (F.source 3 z he h0 (F.issued z he hs)))

/-- Any honest shortcut witness at 3 has a positive mark for some value (either x or a symbol). -/
theorem Short.mark_three (h : Short F x) (he : nodeAssump 3 = .honest) :
    ∃ w, F.mark 3 (some w) ∧ (w ≠ x → nodeAssump 0 ≠ .honest) := by
  rcases h.symbolic he with hm | ⟨w, hw⟩
  · exact ⟨x, hm, fun hn => (hn rfl).elim⟩
  · exact ⟨w, F.issued w he hw, fun hn => h.dissent he hw hn⟩

variable [ha : ConsensusAssump]
include ha

/-- A genuine vote from one of the three endorsers fixes the correction value. -/
theorem Short.eq_triple (h : Short F x) (hs : Sound F R) (ht : Triple R y) :
    y = x := by
  obtain ⟨q, hq, hmem⟩ := ht
  obtain ⟨j, hj, hh⟩ := weak_quorum_exists_honest hq
  obtain ⟨hp, _, hj4, hr⟩ := hmem j hj
  exact F.vote_back j x y hh (h.other_vote hp hj4 hh)
    (F.vote_support j y hh (F.positive j y hh (hs j _ hh hr)))

/-- With the primary faulty, the two other compatible senders contain
an honest member. That member cannot have sent a neutral record. -/
theorem Short.eq_compatible (h : Short F x) (hs : Sound F R)
    (h0 : nodeAssump 0 ≠ .honest) (hc : Compatible R y) : y = x := by
  obtain ⟨q, hq, hmem⟩ := hc
  obtain ⟨j, hj, hh⟩ := weak_quorum_exists_honest hq
  have hjq : j ∈ q := (List.mem_cons.1 hj).resolve_left (fun he => h0 (he ▸ hh))
  obtain ⟨hp, hj0, hj4, hr⟩ := hmem j hjq
  rcases hr with hu | hv
  · exact (F.exclusive j x hh (h.explicit j hp hj0 hj4 hh) (hs j _ hh hu)).elim
  exact F.vote_back j x y hh (h.other_vote hp hj4 hh)
    (F.vote_support j y hh (F.positive j y hh (hs j _ hh hv)))

/-- A giving-up node with an open state may use a weak quorum of backers
when the open gate passes. Equivocating reports carry no constraints. -/
theorem Short.eq_open (h : Short F x) (hs : Sound F R)
    {q : List ℕ} (hq : IsWeakQuorum q)
    (hb : ∀ j ∈ q, nodeAssump j = .honest → j ∈ participants ∧ F.back j y)
    (hg : OpenGate R y) : y = x := by
  obtain ⟨j, hj, hh⟩ := weak_quorum_exists_honest hq
  obtain ⟨hp, hback⟩ := hb j hj hh
  by_cases hj3 : j = 3
  · subst j
    obtain ⟨w, hm, hdis⟩ := h.mark_three hh
    have hyw := F.vote_back 3 w y hh (F.positive 3 w hh hm) hback
    by_cases he : w = x
    · exact hyw.trans he
    rcases hg with hu | hc
    · exact (F.exclusive 3 w hh hm (hs 3 _ hh hu)).elim
    exact h.eq_compatible hs (hdis he) hc
  exact F.vote_back j x y hh (h.other_vote hp hj3 hh) hback

/-- If a symbolic sender disagrees, the four other terminal records
contain three honest endorsements of the shortcut value. -/
theorem Short.has_triple (h : Short F x) (hs : Sound F R)
    (h0 : nodeAssump 0 ≠ .honest) (hr : Four R) : Triple R x := by
  obtain ⟨q, hq, hmem⟩ := hr
  obtain ⟨w, hw, hsub, hh⟩ := quorum_exists_honest_weak_quorum hq
  refine ⟨w, hw, ?_⟩
  intro j hj
  have hjh := (hh j hj).2
  have hjq : j ∈ q :=
    (List.mem_cons.1 (hsub hj)).resolve_left (fun he => h0 (he ▸ hjh))
  obtain ⟨hp, hj0, hj4, o, ho⟩ := hmem j hjq
  refine ⟨hp, hj0, hj4, ?_⟩
  cases o with
  | none => exact (F.exclusive j x hjh (h.explicit j hp hj0 hj4 hjh) (hs j _ hjh ho)).elim
  | some v =>
    have he := F.vote_back j x v hjh (h.other_vote hp hj4 hjh)
      (F.vote_support j v hjh (F.positive j v hjh (hs j _ hjh ho)))
    exact he ▸ ho

theorem Short.eq_keep (h : Short F x) (hs : Sound F R)
    (he : nodeAssump 3 = .honest) (hz : F.symbol z) (hg : KeepGate R z) : z = x := by
  by_contra hn
  have h0 := h.dissent he hz hn
  rcases hg with hc | ⟨hr, ht⟩
  · exact hn (h.eq_compatible hs h0 hc)
  exact ht ⟨x, h.has_triple hs h0 hr⟩

variable [std : StandardConfig 2]
include std

/-- A quorum contains an honest participant outside position 3. -/
theorem genuine_other {q : List ℕ} (hq : IsQuorum q) :
    ∃ j ∈ q, j ∈ participants ∧ j ≠ 3 ∧ nodeAssump j = .honest := by
  obtain ⟨w, ⟨c, hc, hcw⟩, hwq, hh⟩ := quorum_exists_honest_weak_quorum hq
  by_contra hn
  have hsub : c ⊆ [3] := by
    intro j hj
    by_cases he : j = 3
    · simp [he]
    obtain ⟨hp, hjh⟩ := hh j (hcw hj)
    exact (hn ⟨j, hwq (hcw hj), hp, he, hjh⟩).elim
  have hlen := (weak_quorum_nodup 2 hc).length_le_of_subset hsub
  rw [weak_quorum_len 2 hc, List.length_singleton] at hlen
  omega

/-- A weak quorum of honest participants contains one outside position 3. -/
theorem genuine_other_weak {w : List ℕ} (hw : IsWeakQuorum w)
    (hh : ∀ j ∈ w, j ∈ participants ∧ nodeAssump j = .honest) :
    ∃ j ∈ w, j ∈ participants ∧ j ≠ 3 ∧ nodeAssump j = .honest := by
  obtain ⟨c, hc, hcw⟩ := hw
  by_contra hn
  have hsub : c ⊆ [3] := by
    intro j hj
    by_cases he : j = 3
    · simp [he]
    obtain ⟨hp, hjh⟩ := hh j (hcw hj)
    exact (hn ⟨j, hcw hj, hp, he, hjh⟩).elim
  have hlen := (weak_quorum_nodup 2 hc).length_le_of_subset hsub
  rw [weak_quorum_len 2 hc, List.length_singleton] at hlen
  omega

/-- An ordinary commitment is justified by a quorum of actual reports.
For a roster alias, q is the supporting quorum of distinct reporters. -/
theorem Short.eq_strong (h : Short F x) {q : List ℕ} (hq : IsQuorum q)
    (hb : ∀ j ∈ q, j ∈ participants → nodeAssump j = .honest → F.back j y) :
    y = x := by
  obtain ⟨j, hj, hp, hj4, hh⟩ := genuine_other hq
  exact F.vote_back j x y hh (h.other_vote hp hj4 hh) (hb j hj hp hh)

theorem Short.origin (h : Short F x) :
    ∃ j ∈ participants, nodeAssump j = .honest ∧ F.vote j x := by
  obtain ⟨j, _, hp, hj4, hh⟩ := genuine_other honest_set_quorum
  exact ⟨j, hp, hh, h.other_vote hp hj4 hh⟩

theorem Short.eq_unanimous (h : Short F x)
    (hu : ∀ j ∈ participants, nodeAssump j = .honest → F.vote j y) : y = x := by
  obtain ⟨j, hp, hh, hv⟩ := h.origin
  exact F.vote_back j x y hh hv (F.vote_support j y hh (hu j hp hh))

theorem Short.eq_short (h : Short F x) (h' : Short F y) : y = x := by
  obtain ⟨j, _, hp, hj4, hh⟩ := genuine_other honest_set_quorum
  exact F.vote_back j x y hh (h.other_vote hp hj4 hh)
    (F.vote_support j y hh (h'.other_vote hp hj4 hh))

end Safety

/-! ## Counting distinct records -/

private def outside (q : List ℕ) : List ℕ :=
  q.filter fun j => decide (j ≠ 0 ∧ j ≠ 3)

private theorem mem_outside {q : List ℕ} {j : ℕ} :
    j ∈ outside q ↔ j ∈ q ∧ j ≠ 0 ∧ j ≠ 3 := by
  simp [outside]

private theorem outside_nodup {q : List ℕ} (h : q.Nodup) : (0 :: outside q).Nodup := by
  refine List.nodup_cons.2 ⟨?_, h.sublist List.filter_sublist⟩
  intro h0
  exact (mem_outside.1 h0).2.1 rfl

private theorem keep_others {q : List ℕ} {P : ℕ → Prop} (hp : q ⊆ participants)
    (h : ∀ i ∈ q, i ≠ 0 → i ≠ 3 → P i) : Others P (outside q) := by
  intro i hi
  obtain ⟨hm, hi0, hi3⟩ := mem_outside.1 hi
  exact ⟨hp hm, hi0, hi3, h i hm hi0 hi3⟩

private theorem outside_add {q : List ℕ} (h : 0 ∉ q) : q ⊆ 3 :: outside q := by
  intro i hi
  by_cases hi3 : i = 3
  · exact List.mem_cons.2 (.inl hi3)
  have hi0 : i ≠ 0 := by
    intro he
    subst i
    exact h hi
  exact List.mem_cons.2 (.inr (mem_outside.2 ⟨hi, hi0, hi3⟩))

section Count

variable [std : StandardConfig 2]
include std

private theorem outside_subset {q : List ℕ} (h : q ⊆ participants) :
    0 :: outside q ⊆ participants := by
  intro i hi
  rcases List.mem_cons.1 hi with he | hm
  · subst i
    rw [StandardConfig.participants_eq (f := 2)]
    exact List.mem_range.2 (by decide)
  exact h (mem_outside.1 hm).1

/-- A weak quorum missing at least one special role supplies two others. -/
theorem two_of_weak {w : List ℕ} (hw : IsWeakQuorum w)
    (hn : ¬ (0 ∈ w ∧ 3 ∈ w)) {P : ℕ → Prop}
    (h : ∀ i ∈ w, i ≠ 0 → i ≠ 3 → P i) :
    ∃ q, IsWeakQuorum (0 :: q) ∧ Others P q := by
  obtain ⟨c, hc, hcw⟩ := hw
  refine ⟨outside c, ?_, keep_others (weak_quorum_valid 2 hc)
    (fun i hi => h i (hcw hi))⟩
  by_cases h0 : 0 ∈ w
  · apply is_weak_quorum_superset (voters := c) ⟨c, hc, List.Subset.refl _⟩
    intro i hi
    by_cases hi0 : i = 0
    · exact List.mem_cons.2 (.inl hi0)
    have hi3 : i ≠ 3 := by
      intro he
      subst i
      exact hn ⟨h0, hcw hi⟩
    exact List.mem_cons.2 (.inr (mem_outside.2 ⟨hi, hi0, hi3⟩))
  · have hsub := outside_add (q := c) (fun hi => h0 (hcw hi))
    have hlen := (weak_quorum_nodup 2 hc).length_le_of_subset hsub
    rw [weak_quorum_len 2 hc, List.length_cons] at hlen
    apply (byzantine_weak_quorum_iff 2 _ (outside_subset (weak_quorum_valid 2 hc))
      (outside_nodup (weak_quorum_nodup 2 hc))).2
    rw [List.length_cons]
    exact hlen

/-- Even removing both special roles from a quorum leaves enough senders. -/
private theorem two_of_quorum {w : List ℕ} (hw : IsQuorum w) {P : ℕ → Prop}
    (h : ∀ i ∈ w, i ≠ 0 → i ≠ 3 → P i) :
    ∃ q, IsWeakQuorum (0 :: q) ∧ Others P q := by
  obtain ⟨c, hc, hcw⟩ := hw
  refine ⟨outside c, ?_, keep_others (quorum_valid 2 hc) (fun i hi => h i (hcw hi))⟩
  have hsub : c ⊆ 0 :: 3 :: outside c := by
    intro j hj
    by_cases h0 : j = 0
    · exact List.mem_cons.2 (.inl h0)
    by_cases h3 : j = 3
    · exact List.mem_cons.2 (.inr (List.mem_cons.2 (.inl h3)))
    exact List.mem_cons.2 (.inr (List.mem_cons.2 (.inr (mem_outside.2 ⟨hj, h0, h3⟩))))
  have hlen := (quorum_nodup 2 hc).length_le_of_subset hsub
  rw [quorum_len 2 hc, List.length_cons, List.length_cons] at hlen
  apply (byzantine_weak_quorum_iff 2 _ (outside_subset (quorum_valid 2 hc))
    (outside_nodup (quorum_nodup 2 hc))).2
  rw [List.length_cons]
  omega

/-- A quorum without the primary contains at least four other senders. -/
private theorem four_of_quorum {w : List ℕ} (hw : IsQuorum w) (h0 : 0 ∉ w)
    {P : ℕ → Prop} (h : ∀ i ∈ w, i ≠ 0 → i ≠ 3 → P i) :
    ∃ q, IsQuorum (0 :: q) ∧ Others P q := by
  obtain ⟨c, hc, hcw⟩ := hw
  refine ⟨outside c, ?_, keep_others (quorum_valid 2 hc) (fun i hi => h i (hcw hi))⟩
  have hsub := outside_add (q := c) (fun hi => h0 (hcw hi))
  have hlen := (quorum_nodup 2 hc).length_le_of_subset hsub
  rw [quorum_len 2 hc, List.length_cons] at hlen
  apply (byzantine_quorum_iff 2 _ (outside_subset (quorum_valid 2 hc))
    (outside_nodup (quorum_nodup 2 hc))).2
  rw [List.length_cons]
  exact hlen

/-- The three compatible followers formulation implies the fixed-sender test. -/
theorem openGate_of_three {R : ℕ → Option α → Prop} {y : α} {w : List ℕ}
    (hw : IsWeakQuorum w) (h0 : 0 ∉ w)
    (h : ∀ i ∈ w, R i none ∨ R i (some y)) : OpenGate R y :=
  .inr (two_of_weak hw (fun hn => h0 hn.1) (fun i hi _ _ => h i hi))

end Count

theorem openGate_of_two {R : ℕ → Option α → Prop} {y : α} {w : List ℕ}
    (hw : IsWeakQuorum (0 :: w)) (hp : w ⊆ participants) (h0 : 0 ∉ w)
    (h : ∀ i ∈ w, R i none) : OpenGate R y := by
  by_cases h3 : 3 ∈ w
  · exact .inl (h 3 h3)
  refine .inr ⟨w, hw, ?_⟩
  intro i hi
  have hi0 : i ≠ 0 := fun he => h0 (he ▸ hi)
  have hi3 : i ≠ 3 := fun he => h3 (he ▸ hi)
  exact ⟨hp hi, hi0, hi3, .inl (h i hi)⟩

/-! ## Availability of the additional tests -/

section Progress

variable {F : Facts α} {R : ℕ → Option α → Prop} {x y z : α}
variable [ha : ConsensusAssump]
include ha

/-- Each proposed correction has a genuine positive voter. The usual
validation propagation premise can therefore be used for that value. -/
theorem triple_origin (hs : Sound F R) (ht : Triple R y) :
    ∃ i ∈ participants, nodeAssump i = .honest ∧ F.vote i y := by
  obtain ⟨q, hq, hm⟩ := ht
  obtain ⟨i, hi, hh⟩ := weak_quorum_exists_honest hq
  obtain ⟨hp, _, _, hr⟩ := hm i hi
  exact ⟨i, hp, hh, F.positive i y hh (hs i _ hh hr)⟩

/-- The old unanimous decision remains compatible with a sender
following a correction triple instead of retaining its vote. -/
theorem eq_triple_of_unanimous (hs : Sound F R) (ht : Triple R y)
    (hu : ∀ i ∈ participants, nodeAssump i = .honest → F.vote i x) : y = x := by
  obtain ⟨i, hp, hh, hv⟩ := triple_origin hs ht
  exact F.vote_back i x y hh (hu i hp hh) (F.vote_support i y hh hv)

variable [std : StandardConfig 2]
include std

/-- If the primary really advertised the value, every honest terminal
classification is compatible with it. -/
theorem advertised_gate (hs : Sound F R) (hc : Complete R)
    (h0 : nodeAssump 0 = .honest) (hy : F.advert y) : Compatible R y := by
  apply two_of_quorum honest_set_quorum
  intro i hi hi0 _
  obtain ⟨hp, hh⟩ := (honest_set_correct i).1 hi
  obtain ⟨o, ho⟩ := hc i hp hi0 hh
  cases o with
  | none => exact .inl ho
  | some v =>
    have he := F.unique y v h0 hy (F.source i v hh h0 (hs i _ hh ho))
    exact .inr (he ▸ ho)

/-- A weak quorum of honest supporters or neutral switchers also opens the gate. -/
theorem strong_gate_weak (hs : Sound F R) (hc : Complete R)
    {w : List ℕ} (hw : IsWeakQuorum w)
    (hh : ∀ i ∈ w, i ∈ participants ∧ nodeAssump i = .honest)
    (hb : ∀ i ∈ w, F.back i y ∨ F.mark i none) :
    OpenGate R y := by
  by_cases hp : 0 ∈ w ∧ 3 ∈ w
  · have h0 := (hh 0 hp.1).2
    obtain ⟨h3p, h3⟩ := hh 3 hp.2
    obtain ⟨o, ho⟩ := hc 3 h3p (by decide) h3
    cases o with
    | none => exact .inl ho
    | some v =>
      have hv := hs 3 _ h3 ho
      have he := F.vote_back 3 v y h3 (F.positive 3 v h3 hv)
        ((hb 3 hp.2).resolve_right (F.exclusive 3 v h3 hv))
      have hy : F.advert y := he.symm ▸ F.source 3 v h3 h0 hv
      exact .inr (advertised_gate hs hc h0 hy)
  · right
    apply two_of_weak hw hp
    intro i hi hi0 _
    obtain ⟨hip, hih⟩ := hh i hi
    obtain ⟨o, ho⟩ := hc i hip hi0 hih
    cases o with
    | none => exact .inl ho
    | some v =>
      have hv := hs i _ hih ho
      have he := F.vote_back i v y hih (F.positive i v hih hv)
        ((hb i hi).resolve_right (F.exclusive i v hih hv))
      exact .inr (he.symm ▸ ho)

/-- The new gate does not block an honest commitment supported by a
quorum of actual reporters. The support witnesses can include rows. -/
theorem strong_gate (hs : Sound F R) (hc : Complete R)
    {q : List ℕ} (hq : IsQuorum q)
    (hb : ∀ i ∈ q, i ∈ participants → nodeAssump i = .honest → F.back i y ∨ F.mark i none) :
    OpenGate R y := by
  obtain ⟨w, hw, hsub, hh⟩ := quorum_exists_honest_weak_quorum hq
  exact strong_gate_weak hs hc hw hh (fun i hi => hb i (hsub hi) (hh i hi).1 (hh i hi).2)

/-- The sender can retain its vote or has a triple to follow once all
honest records are present. This is a count argument, independent of
the time at which the records arrived. -/
theorem sender_gate (hs : Sound F R) (hc : Complete R)
    (he : nodeAssump 3 = .honest) (hz : F.symbol z) :
    KeepGate R z ∨ ∃ y, Triple R y := by
  by_cases ht : ∃ y, Triple R y
  · exact .inr ht
  left
  by_cases h0 : nodeAssump 0 = .honest
  · exact .inl (advertised_gate hs hc h0 (F.source 3 z he h0 (F.issued z he hz)))
  have hn : 0 ∉ honestSet := fun hm => h0 ((honest_set_correct 0).1 hm).2
  refine .inr ⟨?_, ht⟩
  apply four_of_quorum honest_set_quorum hn
  intro i hi hi0 _
  obtain ⟨hp, hh⟩ := (honest_set_correct i).1 hi
  exact hc i hp hi0 hh

end Progress

/-! ## Persisting the candidate evidence -/

section Persist

variable {F : Facts α} {R S T : ℕ → Option α → Prop} {x y z : α}

/-- Receiver records only grow. -/
def Extends (R S : ℕ → Option α → Prop) : Prop :=
  ∀ i o, R i o → S i o

theorem Extends.trans (hrs : Extends R S) (hst : Extends S T) : Extends R T :=
  fun i o h => hst i o (hrs i o h)

theorem Sound.restrict (hs : Sound F S) (hrs : Extends R S) : Sound F R :=
  fun i o hh h => hs i o hh (hrs i o h)

theorem Compatible.mono (h : Compatible R y) (hrs : Extends R S) : Compatible S y := by
  obtain ⟨q, hq, hm⟩ := h
  refine ⟨q, hq, ?_⟩
  intro i hi
  obtain ⟨hp, h0, h4, hr⟩ := hm i hi
  exact ⟨hp, h0, h4, hr.imp (hrs i _) (hrs i _)⟩

theorem OpenGate.mono (h : OpenGate R y) (hrs : Extends R S) : OpenGate S y := by
  rcases h with hu | hc
  · exact .inl (hrs 3 _ hu)
  exact .inr (hc.mono hrs)

theorem Triple.mono (h : Triple R y) (hrs : Extends R S) : Triple S y := by
  obtain ⟨q, hq, hm⟩ := h
  refine ⟨q, hq, ?_⟩
  intro i hi
  obtain ⟨hp, h0, h4, hr⟩ := hm i hi
  exact ⟨hp, h0, h4, hrs i _ hr⟩

/-- The negative triple test is local to the time of sending. Retain
a subset of the current evidence on which the test succeeded. -/
def Kept (R : ℕ → Option α → Prop) (z : α) : Prop :=
  ∃ T, Extends T R ∧ KeepGate T z

theorem KeepGate.kept (h : KeepGate R z) : Kept R z :=
  ⟨R, fun _ _ hm => hm, h⟩

theorem Kept.mono (h : Kept R z) (hrs : Extends R S) : Kept S z := by
  obtain ⟨T, htr, ht⟩ := h
  exact ⟨T, htr.trans hrs, ht⟩

variable [ha : ConsensusAssump]
include ha

theorem Short.eq_kept (h : Short F x) (hs : Sound F R)
    (he : nodeAssump 3 = .honest) (hz : F.symbol z) (hk : Kept R z) : z = x := by
  obtain ⟨T, htr, ht⟩ := hk
  exact h.eq_keep (hs.restrict htr) he hz ht

end Persist

end Das.Symbolic
