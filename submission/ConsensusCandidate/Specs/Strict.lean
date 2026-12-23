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

/-- The first reserve can report the group missing 0 and one of
2, 3 or 4. Its immutable label determines which one. -/
def reserveKey (u : List ℕ) : ℕ :=
  if u = [1, 3, 4, 5, 6] then 2
  else if u = [1, 2, 4, 5, 6] then 3
  else if u = [1, 2, 3, 5, 6] then 4
  else 0

/-- In the order 3, 2, 4, all earlier positions must be present.
The separate rule for an omission of 1 always has priority. -/
def priority (k : ℕ) (q : List ℕ) : Bool :=
  if k = 2 then decide (3 ∈ q)
  else if k = 4 then decide (2 ∈ q) && decide (3 ∈ q)
  else true

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] in
private theorem reserveKey_spec {u : List ℕ} (he : reserveKey u ≠ 0) :
    reserveKey u ∈ [2, 3, 4] ∧ reserveKey u ∉ u ∧ 0 ∉ u ∧ 5 ∈ u ∧ 6 ∈ u := by
  unfold reserveKey at he ⊢
  split_ifs at he ⊢ with h2 h3 h4
  · subst u
    decide
  · subst u
    decide
  · subst u
    decide
  · exact (he rfl).elim

/-- A row has one immutable label. When interpreting another report
with the same omission as a reserve's row, require a positive vote
from that reserve wherever both rows could be shared. At a common
state only the implication for an honest reserve is needed. -/
inductive Allowed (key : ℕ → List ℕ → ℕ) (i : ℕ) (u q : List ℕ) (guard : Prop) : Prop
  | same : i ≠ 0 → q = u → Allowed key i u q guard
  | one : i = 1 → 6 ∉ u → 6 ∉ q → Allowed key i u q guard
  | triangle : i = 1 → 6 ∈ u → 0 ∉ u → 5 ∉ u →
    6 ∉ q → (0 ∉ q ∨ 5 ∉ q) → Allowed key i u q guard
  | oneReserve : i = 1 → reserveKey u ≠ 0 → reserveKey u ∉ q →
    priority (reserveKey u) q = true → Allowed key i u q guard
  | two : i = 2 → 1 ∉ u → 1 ∉ q → Allowed key i u q guard
  | six : i = 6 → u ≠ [0, 3, 4, 5, 6] → reserveKey u = 0 →
    key i u ∈ participants → key i u ≠ 1 → key i u ∉ [2, 3, 4] →
    key i u ∉ u → key i u ∉ q → Allowed key i u q guard
  | five : i = 5 → u ≠ [2, 3, 4, 5, 6] → reserveKey u = 0 →
    key i u ∈ participants → key i u ≠ 1 → key i u ∉ [2, 3, 4] →
    key i u ≠ 0 → key i u ≠ 6 → key i u ∉ u → 0 ∉ u → key i u ∉ q → 6 ∉ q →
    Allowed key i u q guard
  | fiveOne : i = 5 → u = [2, 3, 4, 5, 6] → 1 ∉ q → 6 ∉ q → guard →
    Allowed key i u q guard
  | sixOne : i = 6 → u = [0, 3, 4, 5, 6] → 1 ∉ q → (0 ∈ q → 2 ∈ q → guard) →
    Allowed key i u q guard
  | fiveReserve : i = 5 → reserveKey u ≠ 0 → reserveKey u ∉ q → 6 ∉ q →
    (0 ∈ q → 1 ∈ q → priority (reserveKey u) q = true → guard) → Allowed key i u q guard
  | sixReserve : i = 6 → reserveKey u ≠ 0 → reserveKey u ∉ q →
    (0 ∈ q → 1 ∈ q → priority (reserveKey u) q = true → guard) → Allowed key i u q guard

omit [ConsensusCommittee] [ConsensusNodeAssump] in
theorem Allowed.map {key : ℕ → List ℕ → ℕ} {i : ℕ} {u q : List ℕ} {a b : Prop}
    (h : Allowed key i u q a) (f : a → b) : Allowed key i u q b := by
  cases h with
  | same hi he => exact .same hi he
  | one hi hu hq => exact .one hi hu hq
  | triangle hi hu h0 h5 hv hw => exact .triangle hi hu h0 h5 hv hw
  | oneReserve hi he hq ht => exact .oneReserve hi he hq ht
  | two hi hu hq => exact .two hi hu hq
  | six hi he he2 hp h1 h2 hu hv => exact .six hi he he2 hp h1 h2 hu hv
  | five hi he he2 hp h1 h2 h0 h6 hu hv hw hz => exact .five hi he he2 hp h1 h2 h0 h6 hu hv hw hz
  | fiveOne hi he hv hw ha => exact .fiveOne hi he hv hw (f ha)
  | sixOne hi he hv ha => exact .sixOne hi he hv (fun h0 h2 => f (ha h0 h2))
  | fiveReserve hi he hv hw ha =>
    exact .fiveReserve hi he hv hw (fun h0 h1 ht => f (ha h0 h1 ht))
  | sixReserve hi he hv ha => exact .sixReserve hi he hv (fun h0 h1 ht => f (ha h0 h1 ht))

/-- Sender facts at a common reachable state. A row label is the sender's
own roster, before any alternative interpretation by a receiver. -/
structure Facts (α : Type) where
  vote : ℕ → α → Prop
  row : ℕ → List ℕ → Prop
  mark : ℕ → Option α → Prop
  advert : α → Prop
  aux : ℕ → α → Prop
  aux_unique : ∀ i x y, nodeAssump i = .honest → aux i x → aux i y → x = y
  key : ℕ → List ℕ → ℕ
  vote_unique : ∀ i x y, nodeAssump i = .honest → vote i x → vote i y → x = y
  row_unique : ∀ i u w, nodeAssump i = .honest → row i u → row i w → u = w
  disjoint : ∀ i x u, nodeAssump i = .honest → vote i x → row i u → False
  positive : ∀ i x, nodeAssump i = .honest → mark i (some x) → vote i x
  source : ∀ i x, nodeAssump i = .honest → nodeAssump 0 = .honest →
    mark i (some x) → advert x
  unique : ∀ x y, nodeAssump 0 = .honest → advert x → advert y → y = x

/-- At most one distinguished origin per roster. If 1 is absent, 2
can fill that role. Neither can substitute for a second origin. -/
def auxAt (q : List ℕ) : ℕ :=
  if 1 ∈ q then 1 else 2

/-- Keep one deterministic omission for any reuse of a report. For
a primary roster lacking 1 and one of the middle voters, fix the
missing middle voter. This also permits use with 1 in the quorum. -/
def singleKey (u : List ℕ) : ℕ :=
  if 1 ∈ u ∨ u = [0, 3, 4, 5, 6] ∨ u = [0, 2, 4, 5, 6] ∨ u = [0, 2, 3, 5, 6] then
    (participants.reverse.find? fun j => decide (j ∉ u)).getD 0
  else 1

/-- The original label fixes one possible local voter. This choice
is independent of the roster assembled by the receiver. -/
def localVoter (i : ℕ) (u : List ℕ) : ℕ :=
  if i = 3 ∧ u = [1, 3, 4, 5, 6] then 5
  else if 3 ∈ u ∧ i ≠ 3 then 3 else 4

/-- A single row may be interpreted more broadly if all other
positions supply actual votes. Keep 1 and 6 on their original rules.
At 2 require 0 to be absent from the label, so any prior use of that
label as a report omitting 1 has the same nonzero omission. -/
inductive Permit (key : ℕ → List ℕ → ℕ) (i : ℕ) (u q : List ℕ)
    (positive : ℕ → Prop) : Prop
  | usual : Allowed key i u q (positive (auxAt q)) → Permit key i u q positive
  | single : i ≠ 0 → i ≠ 1 → i ≠ 6 → (i = 2 → 0 ∉ u) → IsQuorum u →
    singleKey u ∈ participants → singleKey u ≠ 0 → singleKey u ∉ u → singleKey u ∉ q →
    (∀ j ∈ q, j ≠ i → positive j) → Permit key i u q positive

omit [ConsensusNodeAssump] in
theorem Permit.map {key : ℕ → List ℕ → ℕ} {i : ℕ} {u q : List ℕ} {a b : ℕ → Prop}
    (h : Permit key i u q a) (f : ∀ j, a j → b j) : Permit key i u q b := by
  cases h with
  | usual hl => exact .usual (hl.map (f _))
  | single hi h1 h6 h2 hu hp hp0 hn hm hv =>
    exact .single hi h1 h6 h2 hu hp hp0 hn hm (fun j hj he => f j (hv j hj he))

/-- Some labels have a designated voter. Every ordinary interpretation
must include that voter. The remaining labels keep their old rules. -/
def designated (i : ℕ) (u : List ℕ) : Bool :=
  decide (i ≠ 0) && decide (i ≠ 6) && (decide (i ≠ 1) || decide (3 ∈ u)) &&
    (decide (i ≠ 2) || decide (1 ∈ u)) && decide (localVoter i u ∈ u)

/-- The designated voter can use a report locally with its own explicit
positive. Any competing use must either include the voter or be another
local use by the same voter. The special pair couples a report
omitting 2 to a second report omitting 4. In their joint roster an
honest reporter at 6 needs either the matching label or a vote from 3. -/
inductive Checked (key : ℕ → List ℕ → ℕ) (i : ℕ) (u q : List ℕ)
    (positive atNode : ℕ → Prop) : Prop
  | ordinary : Permit key i u q positive →
    (designated i u = true → localVoter i u ∈ q) →
    (i = 6 → q = [0, 1, 3, 5, 6] → u ≠ [1, 2, 3, 5, 6] → positive 3) →
    Checked key i u q positive atNode
  | own : designated i u = true → positive (localVoter i u) → atNode (localVoter i u) →
    Checked key i u q positive atNode
  | couple : i = 3 → u = [1, 3, 4, 5, 6] → q = [0, 1, 3, 5, 6] →
    (∀ j ∈ q, j ≠ 3 → j ≠ 6 → positive j) → Checked key i u q positive atNode

omit [ConsensusNodeAssump] in
theorem Checked.map {key : ℕ → List ℕ → ℕ} {i : ℕ} {u q : List ℕ} {a b c d : ℕ → Prop}
    (h : Checked key i u q a c) (f : ∀ j, a j → b j) (g : ∀ j, c j → d j) :
    Checked key i u q b d := by
  cases h with
  | ordinary h keep guard => exact .ordinary (h.map f) keep (fun hi hq hu => f _ (guard hi hq hu))
  | couple hi hu hq v => exact .couple hi hu hq (fun j hj h3 h6 => f _ (v j hj h3 h6))
  | own pin v z => exact .own pin (f _ v) (g _ z)

/-- No sender outside q can replace a missing position. The positive
subquorum supplies either a genuine vote or the unique advertisement
from the distinguished row sender. The latter is available as
origin evidence only when the primary is omitted. An unresolved
symbol additionally implies that the omitted primary is faulty. -/
structure Regular (F : Facts α) (q : List ℕ) (x : α) : Prop where
  quorum : IsQuorum q
  primary : 0 ∈ q → nodeAssump 0 = .honest → F.advert x
  support : ∀ i ∈ q, nodeAssump i = .honest →
    F.vote i x ∨ (∃ u, F.row i u ∧
      Checked F.key i u q (fun j => nodeAssump j = .honest → F.vote j x)
        (fun j => nodeAssump j = .honest)) ∨
      (i = 1 ∧ 0 ∉ q ∧ nodeAssump 0 ≠ .honest)
  origin : ∃ w, IsWeakQuorum w ∧ w ⊆ q ∧ ∀ i ∈ w, nodeAssump i = .honest →
    F.vote i x ∨ (i = auxAt q ∧ 0 ∉ q ∧
      (nodeAssump 0 ≠ .honest ∨ (F.aux i x ∧ ∃ u, F.row i u)))

/-- Only the switching sender can be exempt from the marked-positive
condition. The comparison does not need to assume that its old value
was different. The recovery layer can require its neutral mark. -/
structure Switch (F : Facts α) (q : List ℕ) (s : ℕ) (x : α) : Prop where
  quorum : IsQuorum q
  absent : 0 ∉ q
  member : s ∈ q
  support : ∀ i ∈ q, i ≠ s → nodeAssump i = .honest → F.mark i (some x)

variable {F : Facts α} {q r u : List ℕ} {i s t : ℕ} {x y : α}

/-- Use 2 when 1 is missing, and 1 for other reserve omissions. -/
private def reserveFor (k : ℕ) : ℕ :=
  if k = 1 then 2 else 1

/-- For two rosters both omitting k, an honest reserve that sent a
row and belongs to both takes priority as the shared reporter. -/
private def Active (F : Facts α) (q r : List ℕ) (k : ℕ) : Prop :=
  (k = 1 ∨ k ∈ [2, 3, 4]) ∧
  (0 ∈ q → priority k q = true) ∧ (0 ∈ r → priority k r = true) ∧
  reserveFor k ∈ q ∧ reserveFor k ∈ r ∧
  nodeAssump (reserveFor k) = .honest ∧ ∃ u, F.row (reserveFor k) u

/-- The only possible shared reporter in the absence of an active reserve. -/
private def sharedReporter (q r : List ℕ) : ℕ :=
  if 6 ∈ q ∧ 6 ∈ r then 6
  else if (6 ∈ q ∨ 6 ∈ r) ∧ 5 ∈ q ∧ 5 ∈ r then 5
  else 1

private def Shared (F : Facts α) (i : ℕ) (q r : List ℕ) : Prop :=
  (∃ p ∈ participants, p ∉ q ∧ p ∉ r) ∧
  ∀ p ∈ participants, p ∉ q → p ∉ r →
    (Active F q r p → i = reserveFor p) ∧ (¬ Active F q r p → i = sharedReporter q r)

omit [ConsensusCommittee] in
private theorem Shared.unique {j : ℕ} (a : Shared F i q r) (b : Shared F j q r) : i = j := by
  obtain ⟨p, hp, hn, hm⟩ := a.1
  have ha := a.2 p hp hn hm
  have hb := b.2 p hp hn hm
  by_cases h : Active F q r p
  · exact (ha.1 h).trans (hb.1 h).symm
  exact (ha.2 h).trans (hb.2 h).symm

/-- For the broader rule, a shared row has no other shared honest
row next to it. The original comparison remains available when both
interpretations were ordinary. -/
private def Paired (F : Facts α) (i : ℕ) (q r : List ℕ) : Prop :=
  (∃ p ∈ participants, p ∉ q ∧ p ∉ r) ∧ i ∈ q ∧ i ∈ r ∧
  nodeAssump i = .honest ∧ (∃ u, F.row i u) ∧
  (Shared F i q r ∨ ∀ j ∈ q, j ∈ r → nodeAssump j = .honest → (∃ u, F.row j u) → i = j)

omit [ConsensusCommittee] in
private theorem Paired.unique {j : ℕ} (a : Paired F i q r) (b : Paired F j q r) : i = j := by
  obtain ⟨_, hiq, hir, hih, hiu, hi⟩ := a
  obtain ⟨_, hjq, hjr, hjh, hju, hj⟩ := b
  rcases hi with h | h
  · exact hj.elim (fun g => h.unique g) (fun g => (g i hiq hir hih hiu).symm)
  exact h j hjq hjr hjh hju

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] in
private theorem reserveOne {k : ℕ} (hk : k ∈ [2, 3, 4]) : reserveFor k = 1 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl <;> rfl

omit [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump] in
private theorem reserveFor_eq {k : ℕ} (hk : k = 1 ∨ k ∈ [2, 3, 4])
    (hn : k ∉ q) (hr : reserveFor k ∈ q) : auxAt q = reserveFor k := by
  rcases hk with rfl | hk
  · simp [auxAt, reserveFor, hn]
  · rw [reserveOne hk] at hr ⊢
    simp [auxAt, hr]

section Agreement

variable [std : StandardConfig 2]
include std

omit [ConsensusNodeAssump] in
private theorem reserveMember {u : List ℕ} (he : reserveKey u ≠ 0) :
    reserveKey u ∈ participants ∧ reserveKey u ≠ 6 := by
  have hk := (reserveKey_spec he).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  exact ⟨member7 (by omega), by omega⟩

private theorem shared_of_labels
    (hq : IsQuorum q) (hr : IsQuorum r) (hiq : i ∈ q) (hir : i ∈ r)
    {a : ℕ} (haq : a ∈ q) (hap : a ∈ participants) (har : a ∉ r)
    (hh : nodeAssump i = .honest) (hrow : F.row i u)
    (hl : Allowed F.key i u q (nodeAssump (auxAt q) = .honest → F.vote (auxAt q) x))
    (hl' : Allowed F.key i u r (nodeAssump (auxAt r) = .honest → F.vote (auxAt r) y)) : Shared F i q r := by
  have h6 := member7 (by decide : 6 < 7)
  have h5 := member7 (by decide : 5 < 7)
  have h0 := member7 (by decide : 0 < 7)
  have h1 := member7 (by decide : 1 < 7)
  -- Distinct rosters cannot have two common omissions.
  have atKey {k : ℕ} (hk : k ∈ participants) (nl : k ∉ q) (nr : k ∉ r)
      (active : Active F q r k → i = reserveFor k)
      (inactive : ¬ Active F q r k → i = sharedReporter q r) : Shared F i q r := by
    refine ⟨⟨k, hk, nl, nr⟩, ?_⟩
    intro p hp hpl hpr
    by_cases hpk : p = k
    · subst p
      exact ⟨active, inactive⟩
    exact (har (contains_rest hr hp hk hpk hpr nr hap
      (fun he => hpl (he ▸ haq)) (fun he => nl (he ▸ haq)))).elim
  have ordinary {k : ℕ} (hk : k ∈ participants) (hn1 : k ≠ 1) (hn2 : k ∉ [2, 3, 4])
      (nl : k ∉ q) (nr : k ∉ r) (hi : i = sharedReporter q r) : Shared F i q r :=
    atKey hk nl nr (fun w => (w.1.elim hn1 hn2).elim) (fun _ => hi)
  have reserved {k : ℕ} (hk : k ∈ participants) (he : k = 1 ∨ k ∈ [2, 3, 4])
      (nl : k ∉ q) (nr : k ∉ r) (hi : i = reserveFor k)
      (pl : 0 ∈ q → priority k q = true) (pr : 0 ∈ r → priority k r = true) :
      Shared F i q r := by
    subst i
    have ok : Active F q r k := ⟨he, pl, pr, hiq, hir, hh, u, hrow⟩
    exact atKey hk nl nr (fun _ => rfl) (fun h => (h ok).elim)
  have first (he : reserveKey u ≠ 0)
      (nl : reserveKey u ∉ q) (nr : reserveKey u ∉ r) (hi : i = 1)
      (pl : 0 ∈ q → priority (reserveKey u) q = true)
      (pr : 0 ∈ r → priority (reserveKey u) r = true) : Shared F i q r :=
    reserved (reserveMember he).1 (.inr (reserveKey_spec he).1) nl nr
      (hi.trans (reserveOne (reserveKey_spec he).1).symm) pl pr
  -- At least one roster contains 0. On that side the positive guard
  -- rules out a second shared honest row from the other reserve.
  have guarded {k : ℕ} (hk : k ∈ participants) (he : k = 1 ∨ k ∈ [2, 3, 4])
      (nl : k ∉ q) (nr : k ∉ r) (hi : i = sharedReporter q r)
      (ql : 0 ∈ q → reserveFor k ∈ q → priority k q = true →
        nodeAssump (auxAt q) = .honest → F.vote (auxAt q) x)
      (rl : 0 ∈ r → reserveFor k ∈ r → priority k r = true →
        nodeAssump (auxAt r) = .honest → F.vote (auxAt r) y) :
      Shared F i q r := by
    refine atKey hk nl nr ?_ (fun _ => hi)
    rintro ⟨_, pl, pr, l, r', good, label, hlab⟩
    by_cases l0 : 0 ∈ q
    · have hv := ql l0 l (pl l0)
      rw [reserveFor_eq he nl l] at hv
      exact (F.disjoint _ _ _ good (hv good) hlab).elim
    by_cases r0 : 0 ∈ r
    · have hv := rl r0 r' (pr r0)
      rw [reserveFor_eq he nr r'] at hv
      exact (F.disjoint _ _ _ good (hv good) hlab).elim
    have hn : 0 ≠ k := by
      intro e
      subst k
      exact absurd he (by decide)
    exact (har (contains_rest hr h0 hk hn r0 nr hap
      (fun e => l0 (e ▸ haq)) (fun e => nl (e ▸ haq)))).elim
  have withPriority (he : reserveKey u ≠ 0)
      (nl : reserveKey u ∉ q) (nr : reserveKey u ∉ r) (hi : i = sharedReporter q r)
      (ql : 0 ∈ q → 1 ∈ q → priority (reserveKey u) q = true →
        nodeAssump (auxAt q) = .honest → F.vote (auxAt q) x)
      (rl : 0 ∈ r → 1 ∈ r → priority (reserveKey u) r = true →
        nodeAssump (auxAt r) = .honest → F.vote (auxAt r) y) : Shared F i q r := by
    refine guarded (reserveMember he).1 (.inr (reserveKey_spec he).1) nl nr hi ?_ ?_
    · rw [reserveOne (reserveKey_spec he).1]
      exact ql
    · rw [reserveOne (reserveKey_spec he).1]
      exact rl
  cases hl with
  | same _ h =>
    subst q
    cases hl' with
    | same _ he => exact (har (he.symm ▸ haq)).elim
    | one hi hu hv =>
      subst i
      exact ordinary h6 (by decide) (by decide) hu hv (by simp [sharedReporter, hu, hv])
    | triangle hi _ hu0 hu5 hv hw =>
      subst i
      have hs : 1 = sharedReporter u r := by simp [sharedReporter, hu5, hv]
      exact hw.elim
        (fun h => ordinary h0 (by decide) (by decide) hu0 h hs)
        (fun h => ordinary h5 (by decide) (by decide) hu5 h hs)
    | oneReserve hi he hv ht =>
      have hs := reserveKey_spec he
      exact first he hs.2.1 hv hi (fun h => (hs.2.2.1 h).elim) (fun _ => ht)
    | two hi hu hv => exact reserved h1 (.inl rfl) hu hv hi (fun _ => rfl) (fun _ => rfl)
    | six hi _ _ hp hn1 hn2 hu hv =>
      subst i
      exact ordinary hp hn1 hn2 hu hv (by simp [sharedReporter, hiq, hir])
    | five hi _ _ hp hn1 hn2 hn0 hn6 hu hu0 hv hv6 =>
      have hm := contains_rest hq hp h0 hn0 hu hu0 h6 (Ne.symm hn6) (by decide)
      subst i
      exact ordinary hp hn1 hn2 hu hv (by simp [sharedReporter, hiq, hir, hm, hv6])
    | fiveOne hi he hr1 hr6 hp =>
      subst i
      subst u
      exact guarded h1 (.inl rfl) (by decide) hr1 (by simp [sharedReporter, hir, hr6])
        (fun h => absurd h (by decide)) (fun _ _ _ => hp)
    | sixOne hi he hr1 hp =>
      subst i
      subst u
      exact guarded h1 (.inl rfl) (by decide) hr1 (by simp [sharedReporter, hir])
        (fun _ h => absurd h (by decide)) (fun a b _ => hp a b)
    | fiveReserve hi he hr2 hr6 hp =>
      subst i
      have hs := reserveKey_spec he
      exact withPriority he hs.2.1 hr2
        (by simp [sharedReporter, hiq, hir, hr6, hs.2.2.2.2]) (fun h => (hs.2.2.1 h).elim) hp
    | sixReserve hi he hr2 hp =>
      subst i
      have hs := reserveKey_spec he
      exact withPriority he hs.2.1 hr2 (by simp [sharedReporter, hiq, hir])
        (fun h => (hs.2.2.1 h).elim) hp
  | one hi hu hv =>
    subst i
    cases hl' with
    | same _ h =>
      subst r
      exact ordinary h6 (by decide) (by decide) hv hu (by simp [sharedReporter, hv, hu])
    | one _ _ hw =>
      exact ordinary h6 (by decide) (by decide) hv hw (by simp [sharedReporter, hv, hw])
    | triangle _ hm _ _ _ _ => exact (hu hm).elim
    | oneReserve _ he _ _ => exact (hu (reserveKey_spec he).2.2.2.2).elim
    | two h _ _ => cases h
    | six h _ _ _ _ _ _ _ => cases h
    | five h _ _ _ _ _ _ _ _ _ _ _ => cases h
    | fiveOne h _ _ _ _ => cases h
    | sixOne h _ _ _ => cases h
    | fiveReserve h _ _ _ _ => cases h
    | sixReserve h _ _ _ => cases h
  | triangle hi hu6 hu0 hu5 hv hw =>
    subst i
    cases hl' with
    | same _ he =>
      subst r
      have hs : 1 = sharedReporter q u := by simp [sharedReporter, hv, hu5]
      exact hw.elim
        (fun h => ordinary h0 (by decide) (by decide) h hu0 hs)
        (fun h => ordinary h5 (by decide) (by decide) h hu5 hs)
    | one _ hn _ => exact (hn hu6).elim
    | triangle _ _ _ _ ht _ =>
      exact ordinary h6 (by decide) (by decide) hv ht (by simp [sharedReporter, hv, ht])
    | oneReserve _ he _ _ => exact (hu5 (reserveKey_spec he).2.2.2.1).elim
    | two h _ _ => cases h
    | six h _ _ _ _ _ _ _ => cases h
    | five h _ _ _ _ _ _ _ _ _ _ _ => cases h
    | fiveOne h _ _ _ _ => cases h
    | sixOne h _ _ _ => cases h
    | fiveReserve h _ _ _ _ => cases h
    | sixReserve h _ _ _ => cases h
  | oneReserve hi he hq2 ht =>
    subst i
    have hs := reserveKey_spec he
    cases hl' with
    | same _ h =>
      subst r
      exact first he hq2 hs.2.1 rfl (fun _ => ht) (fun h => (hs.2.2.1 h).elim)
    | one _ hn _ => exact (hn hs.2.2.2.2).elim
    | triangle _ _ _ hn _ _ => exact (hn hs.2.2.2.1).elim
    | oneReserve _ _ hr2 ht' => exact first he hq2 hr2 rfl (fun _ => ht) (fun _ => ht')
    | two h _ _ => cases h
    | six h _ _ _ _ _ _ _ => cases h
    | five h _ _ _ _ _ _ _ _ _ _ _ => cases h
    | fiveOne h _ _ _ _ => cases h
    | sixOne h _ _ _ => cases h
    | fiveReserve h _ _ _ _ => cases h
    | sixReserve h _ _ _ => cases h
  | two hi hu hv =>
    subst i
    cases hl' with
    | same _ h =>
      subst r
      exact reserved h1 (.inl rfl) hv hu rfl (fun _ => rfl) (fun _ => rfl)
    | one h _ _ => cases h
    | triangle h _ _ _ _ _ => cases h
    | oneReserve h _ _ _ => cases h
    | two _ _ hw => exact reserved h1 (.inl rfl) hv hw rfl (fun _ => rfl) (fun _ => rfl)
    | six h _ _ _ _ _ _ _ => cases h
    | five h _ _ _ _ _ _ _ _ _ _ _ => cases h
    | fiveOne h _ _ _ _ => cases h
    | sixOne h _ _ _ => cases h
    | fiveReserve h _ _ _ _ => cases h
    | sixReserve h _ _ _ => cases h
  | six hi he he2 hp hn1 hn2 hu hv =>
    subst i
    cases hl' with
    | same _ h =>
      subst r
      exact ordinary hp hn1 hn2 hv hu (by simp [sharedReporter, hiq, hir])
    | one h _ _ => cases h
    | triangle h _ _ _ _ _ => cases h
    | oneReserve h _ _ _ => cases h
    | two h _ _ => cases h
    | six _ _ _ _ _ _ _ hw => exact ordinary hp hn1 hn2 hv hw (by simp [sharedReporter, hiq, hir])
    | five h _ _ _ _ _ _ _ _ _ _ _ => cases h
    | fiveOne h _ _ _ _ => cases h
    | sixOne _ eq _ _ => exact (he eq).elim
    | fiveReserve h _ _ _ _ => cases h
    | sixReserve _ eq _ _ => exact (eq he2).elim
  | five hi he he2 hp hn1 hn2 hn0 hn6 hu hu0 hv hv6 =>
    subst i
    cases hl' with
    | same _ h =>
      subst r
      have hm := contains_rest hr hp h0 hn0 hu hu0 h6 (Ne.symm hn6) (by decide)
      exact ordinary hp hn1 hn2 hv hu (by simp [sharedReporter, hiq, hir, hv6, hm])
    | one h _ _ => cases h
    | triangle h _ _ _ _ _ => cases h
    | oneReserve h _ _ _ => cases h
    | two h _ _ => cases h
    | six h _ _ _ _ _ _ _ => cases h
    | five _ _ _ _ _ _ _ _ _ _ hw hw6 =>
      exact (har (contains_rest hr hp h6 hn6 hw hw6 hap
        (fun he => hv (he ▸ haq)) (fun he => hv6 (he ▸ haq)))).elim
    | fiveOne _ eq _ _ _ => exact (he eq).elim
    | sixOne h _ _ _ => cases h
    | fiveReserve _ eq _ _ _ => exact (eq he2).elim
    | sixReserve h _ _ _ => cases h
  | fiveOne hi he hq1 hq6 hp =>
    subst i
    subst u
    cases hl' with
    | same _ h =>
      subst r
      exact guarded h1 (.inl rfl) hq1 (by decide) (by simp [sharedReporter, hiq, hq6])
        (fun _ _ _ => hp) (fun h => absurd h (by decide))
    | one h _ _ => cases h
    | triangle h _ _ _ _ _ => cases h
    | oneReserve h _ _ _ => cases h
    | two h _ _ => cases h
    | six h _ _ _ _ _ _ _ => cases h
    | five _ hn _ _ _ _ _ _ _ _ _ _ => exact (hn rfl).elim
    | fiveOne _ _ hr1 hr6 _ =>
      exact (har (contains_rest hr h1 h6 (by decide) hr1 hr6 hap
        (fun he => hq1 (he ▸ haq)) (fun he => hq6 (he ▸ haq)))).elim
    | sixOne h _ _ _ => cases h
    | fiveReserve _ he _ _ _ => exact (he rfl).elim
    | sixReserve h _ _ _ => cases h
  | sixOne hi he hq1 hp =>
    subst i
    subst u
    cases hl' with
    | same _ h =>
      subst r
      exact guarded h1 (.inl rfl) hq1 (by decide) (by simp [sharedReporter, hiq])
        (fun a b _ => hp a b) (fun _ h => absurd h (by decide))
    | one h _ _ => cases h
    | triangle h _ _ _ _ _ => cases h
    | oneReserve h _ _ _ => cases h
    | two h _ _ => cases h
    | six _ hn _ _ _ _ _ _ => exact (hn rfl).elim
    | five h _ _ _ _ _ _ _ _ _ _ _ => cases h
    | fiveOne h _ _ _ _ => cases h
    | sixOne _ _ hr1 hp' =>
      exact guarded h1 (.inl rfl) hq1 hr1 (by simp [sharedReporter, hiq, hir])
        (fun a b _ => hp a b) (fun a b _ => hp' a b)
    | fiveReserve h _ _ _ _ => cases h
    | sixReserve _ he _ _ => exact (he rfl).elim
  | fiveReserve hi he hq2 hq6 hp =>
    subst i
    have hs := reserveKey_spec he
    cases hl' with
    | same _ h =>
      subst r
      exact withPriority he hq2 hs.2.1
        (by simp [sharedReporter, hiq, hir, hq6, hs.2.2.2.2]) hp (fun h => (hs.2.2.1 h).elim)
    | one h _ _ => cases h
    | triangle h _ _ _ _ _ => cases h
    | oneReserve h _ _ _ => cases h
    | two h _ _ => cases h
    | six h _ _ _ _ _ _ _ => cases h
    | five _ _ hn _ _ _ _ _ _ _ _ _ => exact (he hn).elim
    | fiveOne _ eq _ _ _ =>
      subst u
      exact (he rfl).elim
    | sixOne h _ _ _ => cases h
    | fiveReserve _ _ hr2 hr6 _ =>
      exact (har (contains_rest hr (reserveMember he).1 h6 (reserveMember he).2 hr2 hr6 hap
        (fun he => hq2 (he ▸ haq)) (fun he => hq6 (he ▸ haq)))).elim
    | sixReserve h _ _ _ => cases h
  | sixReserve hi he hq2 hp =>
    subst i
    have hs := reserveKey_spec he
    cases hl' with
    | same _ h =>
      subst r
      exact withPriority he hq2 hs.2.1 (by simp [sharedReporter, hiq, hir])
        hp (fun h => (hs.2.2.1 h).elim)
    | one h _ _ => cases h
    | triangle h _ _ _ _ _ => cases h
    | oneReserve h _ _ _ => cases h
    | two h _ _ => cases h
    | six _ _ hn _ _ _ _ _ => exact (he hn).elim
    | five h _ _ _ _ _ _ _ _ _ _ _ => cases h
    | fiveOne h _ _ _ _ => cases h
    | sixOne _ eq _ _ =>
      subst u
      exact (he rfl).elim
    | fiveReserve h _ _ _ _ => cases h
    | sixReserve _ _ hr2 hp' =>
      exact withPriority he hq2 hr2 (by simp [sharedReporter, hiq, hir]) hp hp'


omit [ConsensusNodeAssump] in
/-- For a quorum omitting 0 all nonzero omissions must agree.
Thus the ordinary label rules cannot depart from the same omission
as the broader rule for this sender. -/
private theorem Permit.omits {key : ℕ → List ℕ → ℕ} {positive : ℕ → Prop}
    (h : Permit key i u r positive) (hi1 : i ≠ 1) (hi6 : i ≠ 6)
    (hi2 : i = 2 → 0 ∉ u) (hu : IsQuorum u) (hp : singleKey u ∈ participants)
    (hp0 : singleKey u ≠ 0) (hpu : singleKey u ∉ u) : singleKey u ∉ r := by
  have fixed {k : ℕ} (hk : k ∈ participants) (hk0 : k ≠ 0)
      (hku : k ∉ u) (h0 : 0 ∉ u) (hkr : k ∉ r) : singleKey u ∉ r := by
    have he : singleKey u = k := by
      by_contra hn
      exact hpu (contains_rest hu hk (member7 (by decide)) hk0 hku h0 hp hn hp0)
    rw [he]
    exact hkr
  cases h with
  | single _ _ _ _ _ _ _ _ hn _ => exact hn
  | usual hl =>
    cases hl with
    | same _ he => exact he.symm ▸ hpu
    | one hi _ _ => exact (hi1 hi).elim
    | triangle hi _ _ _ _ _ => exact (hi1 hi).elim
    | oneReserve hi _ _ _ => exact (hi1 hi).elim
    | two hi hn hm => exact fixed (member7 (by decide)) (by decide) hn (hi2 hi) hm
    | six hi _ _ _ _ _ _ _ => exact (hi6 hi).elim
    | five _ _ _ hk _ _ hk0 _ hku h0 hkr _ => exact fixed hk hk0 hku h0 hkr
    | fiveOne _ he hn _ _ =>
      subst u
      exact fixed (member7 (by decide)) (by decide) (by decide) (by decide) hn
    | sixOne hi _ _ _ => exact (hi6 hi).elim
    | fiveReserve _ he hn _ _ =>
      have hs := reserveKey_spec he
      exact fixed (reserveMember he).1 he hs.2.1 hs.2.2.1 hn
    | sixReserve hi _ _ _ => exact (hi6 hi).elim

private theorem paired_of_permits
    (hq : IsQuorum q) (hr : IsQuorum r) (hiq : i ∈ q) (hir : i ∈ r)
    {a : ℕ} (haq : a ∈ q) (hap : a ∈ participants) (har : a ∉ r)
    (hh : nodeAssump i = .honest) (hrow : F.row i u)
    (hl : Permit F.key i u q (fun j => nodeAssump j = .honest → F.vote j x))
    (hl' : Permit F.key i u r (fun j => nodeAssump j = .honest → F.vote j y)) :
    Paired F i q r := by
  have unique {j : ℕ} {v : α} (hj : nodeAssump j = .honest)
      (hv : j ≠ i → nodeAssump j = .honest → F.vote j v) (hw : ∃ w, F.row j w) : i = j := by
    obtain ⟨w, hw⟩ := hw
    by_contra hij
    exact F.disjoint j v w hj (hv (Ne.symm hij) hj) hw
  cases hl with
  | single _ hi1 hi6 hi2 hu hp hp0 hpu hn hv =>
    have hm := hl'.omits hi1 hi6 hi2 hu hp hp0 hpu
    exact ⟨⟨_, hp, hn, hm⟩, hiq, hir, hh, ⟨u, hrow⟩,
      .inr (fun j hj _ good => unique good (hv j hj))⟩
  | usual h =>
    cases hl' with
    | single _ hi1 hi6 hi2 hu hp hp0 hpu hn hv =>
      have hm := (Permit.usual (positive := fun j => nodeAssump j = .honest → F.vote j x)
        h).omits hi1 hi6 hi2 hu hp hp0 hpu
      exact ⟨⟨_, hp, hm, hn⟩, hiq, hir, hh, ⟨u, hrow⟩,
        .inr (fun j _ hj good => unique good (hv j hj))⟩
    | usual g =>
      have old := shared_of_labels hq hr hiq hir haq hap har hh hrow h g
      exact ⟨old.1, hiq, hir, hh, ⟨u, hrow⟩, .inl old⟩

private theorem Regular.sixCheck (g : Regular F r y) (h6 : 6 ∈ r)
    (hh : nodeAssump 6 = .honest) (hrow : F.row 6 u) :
    Checked F.key 6 u r (fun j => nodeAssump j = .honest → F.vote j y)
      (fun j => nodeAssump j = .honest) := by
  rcases g.support 6 h6 hh with v | ⟨w, hc, hchk⟩ | ⟨he, _⟩
  · exact (F.disjoint 6 y u hh v hrow).elim
  · have e := F.row_unique 6 u w hh hrow hc
    subst w
    exact hchk
  · cases he

private theorem Regular.sixOmit (g : Regular F r y) (h6 : 6 ∈ r)
    (hh : nodeAssump 6 = .honest) (hrow : F.row 6 [1, 2, 3, 5, 6]) : 4 ∉ r := by
  cases g.sixCheck h6 hh hrow with
  | own pin _ _ => exact (by decide : designated 6 [1, 2, 3, 5, 6] ≠ true) pin |>.elim
  | couple he _ _ _ => cases he
  | ordinary hp _ _ =>
    cases hp with
    | single _ _ hn _ _ _ _ _ _ _ => exact (hn rfl).elim
    | usual ha =>
      cases ha with
      | same _ he => subst r; decide
      | one e _ _ => cases e
      | triangle e _ _ _ _ _ => cases e
      | oneReserve e _ _ _ => cases e
      | two e _ _ => cases e
      | five e _ _ _ _ _ _ _ _ _ _ _ => cases e
      | fiveOne e _ _ _ _ => cases e
      | fiveReserve e _ _ _ _ => cases e
      | six _ _ hn _ _ _ _ _ => exact ((by decide : reserveKey [1, 2, 3, 5, 6] ≠ 0) hn).elim
      | sixOne _ he _ _ => cases he
      | sixReserve _ _ hn _ => exact hn

/-- Two different rosters sharing the report at 3 must omit 2.
If both also share an honest report at 6, its label forces both to
omit 4 as well, leaving no position on which they can differ. -/
private theorem coupled_overlap (left : Regular F q x) (right : Regular F r y)
    (hh : nodeAssump i = .honest) (hrow : F.row i u)
    (hi : i = 3) (hu : u = [1, 3, 4, 5, 6]) (he : q = [0, 1, 3, 5, 6])
    (hv : ∀ j ∈ q, j ≠ 3 → j ≠ 6 → nodeAssump j = .honest → F.vote j x)
    (other : Checked F.key i u r (fun j => nodeAssump j = .honest → F.vote j y)
      (fun j => nodeAssump j = .honest))
    (different : 2 ∉ q → 2 ∉ r → 4 ∉ q → 4 ∉ r → False)
    (hy : ∀ j ∈ q, j ≠ 1 → nodeAssump j = .honest → F.vote j y → False) :
    2 ∉ q ∧ 2 ∉ r ∧ ∀ j ∈ q, j ∈ r → nodeAssump j = .honest → (∃ w, F.row j w) → i = j := by
  subst i
  subst u
  subst q
  have h2 : 2 ∉ r := by
    cases other with
    | own _ v good => exact (hy 5 (by decide) (by decide) good (v good)).elim
    | couple _ _ e _ => subst r; decide
    | ordinary hp _ _ =>
      have qu : IsQuorum [1, 3, 4, 5, 6] := by
        apply (byzantine_quorum_iff 2 _ ?_ (by decide)).mpr (by decide)
        rw [StandardConfig.participants_eq (f := 2)]
        decide
      have key : singleKey [1, 3, 4, 5, 6] = 2 := by
        unfold singleKey
        rw [StandardConfig.participants_eq (f := 2)]
        decide
      have h := hp.omits (by decide) (by decide) (by decide) qu
        (by rw [key]; exact member7 (by decide)) (by rw [key]; decide) (by rw [key]; decide)
      rwa [key] at h
  refine ⟨by decide, h2, ?_⟩
  rintro j hj hr good ⟨w, hw⟩
  by_cases h3 : j = 3
  · exact h3.symm
  by_cases h6 : j = 6
  · subst j
    have eq : w = [1, 2, 3, 5, 6] := by
      cases left.sixCheck hj good hw with
      | own pin _ _ => simp [designated] at pin
      | couple e _ _ _ => cases e
      | ordinary _ _ guard =>
        by_contra hn
        exact F.disjoint 3 x _ hh (guard rfl rfl hn hh) hrow
    subst w
    exact (different (by decide) h2 (by decide) (right.sixOmit hr good hw)).elim
  exact (F.disjoint _ _ _ good (hv j hj h3 h6 good) hw).elim

private theorem paired_of_checked (left : Regular F q x) (right : Regular F r y)
    (hq : IsQuorum q) (hr : IsQuorum r) (hiq : i ∈ q) (hir : i ∈ r)
    {a : ℕ} (haq : a ∈ q) (hap : a ∈ participants) (har : a ∉ r)
    (hh : nodeAssump i = .honest) (hrow : F.row i u)
    (hl : Checked F.key i u q (fun j => nodeAssump j = .honest → F.vote j x)
      (fun j => nodeAssump j = .honest))
    (hl' : Checked F.key i u r (fun j => nodeAssump j = .honest → F.vote j y)
      (fun j => nodeAssump j = .honest))
    (hne : x ≠ y)
    (hx : ∀ j ∈ r, j ≠ 1 → nodeAssump j = .honest → F.vote j x → False)
    (hy : ∀ j ∈ q, j ≠ 1 → nodeAssump j = .honest → F.vote j y → False) :
    Paired F i q r := by
  have h1 : localVoter i u ≠ 1 := by unfold localVoter; split_ifs <;> decide
  have different : 2 ∉ q → 2 ∉ r → 4 ∉ q → 4 ∉ r → False := by
    intro q2 r2 q4 r4
    exact har (contains_rest hr (member7 (by decide : 2 < 7)) (member7 (by decide : 4 < 7))
      (by decide) r2 r4 hap (fun e => q2 (e ▸ haq)) (fun e => q4 (e ▸ haq)))
  have reverse := fun (a : 2 ∉ r) (b : 2 ∉ q) (c : 4 ∉ r) (d : 4 ∉ q) => different b a d c
  have hl0 := hl
  rcases hl with ⟨hl, keep, _⟩ | ⟨pin, v, good⟩ | ⟨hi, hu, he, hv⟩
  · rcases hl' with ⟨hl', _, _⟩ | ⟨pin', v', good'⟩ | ⟨hi, hu, he, hv⟩
    · exact paired_of_permits hq hr hiq hir haq hap har hh hrow hl hl'
    · exact (hy _ (keep pin') h1 good' (v' good')).elim
    · obtain ⟨nr, nq, unique⟩ := coupled_overlap right left hh hrow hi hu he hv hl0 reverse hx
      exact ⟨⟨2, member7 (by decide), nq, nr⟩, hiq, hir, hh, ⟨u, hrow⟩,
        .inr (fun j hj hj' => unique j hj' hj)⟩
  · rcases hl' with ⟨_, keep, _⟩ | ⟨_, v', _⟩ | ⟨hi, hu, he, hv⟩
    · exact (hx _ (keep pin) h1 good (v good)).elim
    · exact (hne (F.vote_unique _ _ _ good (v good) (v' good))).elim
    · obtain ⟨nr, nq, unique⟩ := coupled_overlap right left hh hrow hi hu he hv hl0 reverse hx
      exact ⟨⟨2, member7 (by decide), nq, nr⟩, hiq, hir, hh, ⟨u, hrow⟩,
        .inr (fun j hj hj' => unique j hj' hj)⟩
  · obtain ⟨nq, nr, unique⟩ := coupled_overlap left right hh hrow hi hu he hv hl' different hy
    exact ⟨⟨2, member7 (by decide), nq, nr⟩, hiq, hir, hh, ⟨u, hrow⟩, .inr unique⟩

variable [ca : ConsensusAssump]
include ca

/-- If the only honest origin is the distinguished row, its
advertisement fixes the value. When the omitted primary is faulty,
substituting it for that position in the weak quorum guarantees a
genuine explicit vote. -/
private theorem Regular.genuineAux (h : Regular F q x) :
    ∃ i ∈ q, i ∈ participants ∧ nodeAssump i = .honest ∧
      (F.vote i x ∨ (i = auxAt q ∧ F.aux i x ∧ (∃ u, F.row i u) ∧ nodeAssump 0 = .honest)) := by
  obtain ⟨w, ⟨l, hl, hlw⟩, hwq, hm⟩ := h.origin
  obtain ⟨i, hi, hh⟩ := weak_quorum_exists_honest (show IsWeakQuorum l from
    ⟨l, hl, List.Subset.refl _⟩)
  rcases hm i (hlw hi) hh with hv | ⟨rfl, hab, he⟩
  · exact ⟨i, hwq (hlw hi), weak_quorum_valid 2 hl hi, hh, .inl hv⟩
  by_cases h0 : nodeAssump 0 = .honest
  · obtain ⟨adv, row⟩ := he.resolve_left (fun hn => hn h0)
    exact ⟨auxAt q, hwq (hlw hi), weak_quorum_valid 2 hl hi, hh, .inr ⟨rfl, adv, row, h0⟩⟩
  let v := l.filter fun i => decide (i ≠ auxAt q)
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
    have hlen : l ⊆ auxAt q :: v := by
      intro j hj
      by_cases h1 : j = auxAt q
      · exact List.mem_cons.mpr (.inl h1)
      exact List.mem_cons.mpr (.inr (List.mem_filter.mpr ⟨hj, decide_eq_true h1⟩))
    apply (byzantine_weak_quorum_iff 2 _ hall hnodup).mpr
    have hc := (weak_quorum_nodup 2 hl).length_le_of_subset hlen
    rw [weak_quorum_len 2 hl, List.length_cons] at hc
    exact hc
  obtain ⟨j, hj, hjh⟩ := weak_quorum_exists_honest hweak
  rcases List.mem_cons.mp hj with rfl | hjv
  · exact (h0 hjh).elim
  have hj1 : j ≠ auxAt q := of_decide_eq_true (List.mem_filter.mp hjv).2
  rcases hm j (hlw (sub.subset hjv)) hjh with hpos | he
  · exact ⟨j, vq hjv, vp hjv, hjh, .inl hpos⟩
  · exact (hj1 he.1).elim

private def Missing (F : Facts α) (q : List ℕ) (x : α) : Prop :=
  0 ∉ q ∧ nodeAssump 0 ≠ .honest ∧ ¬ F.vote 1 x

omit std ca in
private theorem Regular.bound (h : Regular F q x) (i : ℕ) (hi : i ∈ q)
    (hh : nodeAssump i = .honest) (ok : i ≠ 1 ∨ ¬ Missing F q x) :
    F.vote i x ∨ ∃ u, F.row i u ∧
      Checked F.key i u q (fun j => nodeAssump j = .honest → F.vote j x)
        (fun j => nodeAssump j = .honest) := by
  rcases h.support i hi hh with hv | hr | ⟨rfl, hab, h0⟩
  · exact .inl hv
  · exact .inr hr
  · left
    by_contra hn
    exact ok.elim (fun h1 => h1 rfl) (fun hm => hm ⟨hab, h0, hn⟩)

omit std ca in
private theorem Regular.reject (h : Regular F q x) (hne : y ≠ x)
    (j : ℕ) (hj : j ∈ q) (h1 : j ≠ 1)
    (good : nodeAssump j = .honest) (vote : F.vote j y) : False := by
  rcases h.bound j hj good (.inl h1) with v | ⟨_, row, _⟩
  · exact hne (F.vote_unique j y x good vote v)
  · exact F.disjoint _ _ _ good vote row

private theorem Regular.eqOutsideAux (h : Regular F q x) (g : Regular F r y)
    (hq : ¬ Missing F q x) (hr' : ¬ Missing F r y)
    {a : ℕ} (haq : a ∈ q) (hap : a ∈ participants)
    (har : a ∉ r) : x = y := by
  by_contra hne
  have shared : ∀ i ∈ q, i ∈ r → nodeAssump i = .honest → Paired F i q r := by
    intro j hj hr hh
    rcases h.bound j hj hh (.inr hq) with hv | ⟨u, hrow, hu⟩ <;>
      rcases g.bound j hr hh (.inr hr') with hv' | ⟨v, hrow', hv'⟩
    · exact (hne (F.vote_unique j x y hh hv hv')).elim
    · exact (F.disjoint _ _ _ hh hv hrow').elim
    · exact (F.disjoint _ _ _ hh hv' hrow).elim
    · have he := F.row_unique j u v hh hrow hrow'
      subst v
      exact paired_of_checked h g h.quorum g.quorum hj hr haq hap har hh hrow hu hv' hne
        (g.reject hne) (h.reject (Ne.symm hne))
  obtain ⟨j, hj, hr, hh⟩ := quorum_overlap_exists_honest h.quorum g.quorum
  have hrow := shared j hj hr hh
  obtain ⟨p, hp, hpq, hpr⟩ := hrow.1
  obtain ⟨u, hu, hu', _, huh, hne'⟩ := another h.quorum g.quorum hp hpq (.inl hpr) j
  exact hne' ((shared u hu hu' huh).unique hrow)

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
  exact hne (h.eqOutsideAux g hq hr' haq hap har)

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
  have shared : ∀ i ∈ q, i ∈ r → nodeAssump i = .honest → i ≠ 1 → Paired F i q r := by
    intro j hj hr hh hj1
    rcases h.bound j hj hh (.inl hj1) with hv | ⟨u, hrow, hu⟩ <;>
      rcases g.bound j hr hh (.inl hj1) with hv' | ⟨v, hrow', hv'⟩
    · exact (hne (F.vote_unique j x y hh hv hv')).elim
    · exact (F.disjoint _ _ _ hh hv hrow').elim
    · exact (F.disjoint _ _ _ hh hv' hrow).elim
    · have he := F.row_unique j u v hh hrow hrow'
      subst v
      exact paired_of_checked h g h.quorum g.quorum hj hr haq hap har hh hrow hu hv' hne
        (g.reject hne) (h.reject (Ne.symm hne))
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
  obtain ⟨b, hbr, hbp, hbh, hbv | ⟨rfl, hy, _, _⟩⟩ := g.genuineAux
  · exact (g.eqBoundAux h hr hq hbr hbp hbh hbv).symm
  -- If only one roster contains participant 1, that position separates
  -- them. Otherwise the two origins occupy the same distinguished slot.
  by_contra hne
  have he : auxAt q = auxAt r := by
    by_cases hq1 : 1 ∈ q <;> by_cases hr1 : 1 ∈ r
    · simp [auxAt, hq1, hr1]
    · exact (hne (h.eqOutsideAux g hq hr hq1 (member7 (by decide)) hr1)).elim
    · exact (hne (g.eqOutsideAux h hr hq hr1 (member7 (by decide)) hq1).symm).elim
    · simp [auxAt, hq1, hr1]
  rw [← he] at hy
  exact hne (F.aux_unique _ x y hah hx hy)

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
      (F.vote i x ∨ (i = auxAt q ∧ F.aux i x ∧ (∃ u, F.row i u) ∧ nodeAssump 0 = .honest)) := by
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

namespace Das.Strict

variable {α : Type} [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump]

/-- A regular roster in a comparison where the primary is faulty. The
explicit positions are specified by a predicate. An unresolved position
can be used only for sender 1 in a roster omitting the primary. -/
structure Shadow (F : Facts α) (q : List ℕ) (p : ℕ → Prop) : Prop where
  quorum : IsQuorum q
  support : ∀ i ∈ q, nodeAssump i = .honest →
    p i ∨ (∃ u, F.row i u ∧
      Checked F.key i u q (fun j => nodeAssump j = .honest → p j)
        (fun j => nodeAssump j = .honest)) ∨
      (i = 1 ∧ 0 ∉ q)
  origin : ∃ w, IsWeakQuorum w ∧ w ⊆ q ∧ ∀ i ∈ w, nodeAssump i = .honest →
    p i ∨ (i = 1 ∧ 0 ∉ q)

/-- The first roster interprets the symbol from 1 as a positive.
The second interprets explicit votes for the backup as positives and
makes no use of 1 as an explicit voter. If 1 cannot be interpreted
literally, its actual vote differs from its own advertised backup. -/
inductive Double (F : Facts α) (q : List ℕ) (x : α) : Prop
  | direct : Regular F q x → Double F q x
  | altered (b : α) : x ≠ b → nodeAssump 0 ≠ .honest → nodeAssump 1 = .honest →
      F.aux 1 b → (∃ v, F.vote 1 v ∧ v ≠ b) →
      Shadow F q (fun i => i = 1 ∨ F.vote i x) →
      (∃ r, Shadow F r (fun i => i ≠ 1 ∧ (F.vote i x ∨ F.vote i b))) →
      Double F q x

variable {F : Facts α} {q r : List ℕ} {x y b : α} {s : ℕ}

theorem Double.quorum (h : Double F q x) : IsQuorum q := by
  cases h with
  | direct h => exact h.quorum
  | altered _ _ _ _ _ _ h _ => exact h.quorum

/-- A comparison can rename the explicit value at each sender. The row
facts and the auxiliary advertisements stay fixed. The primary-source
condition is vacuous in the only case where we make this change. -/
private def relabel (F : Facts α) (h0 : nodeAssump 0 ≠ .honest)
    (f : ℕ → α → α) : Facts α where
  vote i x := ∃ v, F.vote i v ∧ f i v = x
  row := F.row
  mark i o := ∃ v, F.mark i (some v) ∧ some (f i v) = o
  advert := F.advert
  aux := F.aux
  aux_unique := F.aux_unique
  key := F.key
  vote_unique := by
    rintro i x y hi ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩
    exact congrArg (f i) (F.vote_unique i _ _ hi hv hw)
  row_unique := F.row_unique
  disjoint := by
    rintro i x u hi ⟨v, hv, _⟩ hu
    exact F.disjoint i v u hi hv hu
  positive := by
    rintro i x hi ⟨v, hv, e⟩
    exact ⟨v, F.positive i v hi hv, Option.some.inj e⟩
  source := fun _ _ _ h => (h0 h).elim
  unique := F.unique

/-- The two row checks are invariant under any renaming that supplies
the required positive positions. A deferred origin occupies slot 1. -/
private theorem Shadow.realize {p : ℕ → Prop} (h : Shadow F q p)
    (h0 : nodeAssump 0 ≠ .honest) (f : ℕ → α → α)
    (hp : ∀ i, nodeAssump i = .honest → p i → (relabel F h0 f).vote i x) :
    Regular (relabel F h0 f) q x := by
  refine ⟨h.quorum, fun _ hh => (h0 hh).elim, ?_, ?_⟩
  · intro i hi hh
    rcases h.support i hi hh with hv | ⟨u, hu, hc⟩ | ⟨he, hm⟩
    · exact .inl (hp i hh hv)
    · exact .inr (.inl ⟨u, hu, hc.map (fun j hj hjh => hp j hjh (hj hjh)) (fun _ => id)⟩)
    · exact .inr (.inr ⟨he, hm, h0⟩)
  · obtain ⟨w, hw, hs, ho⟩ := h.origin
    refine ⟨w, hw, hs, ?_⟩
    intro i hi hh
    rcases ho i hi hh with hv | ⟨rfl, hm⟩
    · exact .inl (hp i hh hv)
    · exact .inr ⟨by simp [auxAt, hs hi], hm, .inl h0⟩

/-- A competing ordinary certificate survives if every genuine positive
for its value is preserved. This includes positives in row guards. -/
private theorem Regular.relabelled (h : Regular F q x) (h0 : nodeAssump 0 ≠ .honest)
    (f : ℕ → α → α) (keep : ∀ i, nodeAssump i = .honest → F.vote i x → f i x = x) :
    Regular (relabel F h0 f) q x := by
  have lift : ∀ i, nodeAssump i = .honest → F.vote i x → (relabel F h0 f).vote i x :=
    fun i hh hv => ⟨x, hv, keep i hh hv⟩
  refine ⟨h.quorum, h.primary, ?_, ?_⟩
  · intro i hi hh
    rcases h.support i hi hh with hv | ⟨u, hu, hc⟩ | he
    · exact .inl (lift i hh hv)
    · exact .inr (.inl ⟨u, hu, hc.map (fun j hj hjh => lift j hjh (hj hjh)) (fun _ => id)⟩)
    · exact .inr (.inr he)
  · obtain ⟨w, hw, hs, ho⟩ := h.origin
    exact ⟨w, hw, hs, fun i hi hh => (ho i hi hh).imp (lift i hh) id⟩

omit [ConsensusParticipant] in
private theorem Switch.relabelled (h : Switch F q s x) (h0 : nodeAssump 0 ≠ .honest)
    (f : ℕ → α → α) (keep : ∀ i, nodeAssump i = .honest → F.vote i x → f i x = x) :
    Switch (relabel F h0 f) q s x := by
  refine ⟨h.quorum, h.absent, h.member, ?_⟩
  intro i hi he hh
  have hm := h.support i hi he hh
  exact ⟨x, hm, congrArg some (keep i hh (F.positive i x hh hm))⟩

/-- For an opponent at the backup value, only sender 1 changes. It
cannot have voted for the backup. Against another value the second
roster works after renaming every backup positive to the target. -/
private theorem comparisonRoster (h0 : nodeAssump 0 ≠ .honest)
    (hv : ∃ v, F.vote 1 v ∧ v ≠ b)
    (h : Shadow F q (fun i => i = 1 ∨ F.vote i x))
    (h' : ∃ r, Shadow F r (fun i => i ≠ 1 ∧ (F.vote i x ∨ F.vote i b))) (y : α) :
    ∃ (f : ℕ → α → α) (w : List ℕ), Regular (relabel F h0 f) w x ∧
      ∀ i, nodeAssump i = .honest → F.vote i y → f i y = y := by
  classical
  by_cases hy : y = b
  · subst y
    obtain ⟨v, hv, hn⟩ := hv
    let f := fun (i : ℕ) (t : α) => if i = 1 then x else t
    refine ⟨f, q, h.realize h0 f ?_, ?_⟩
    · intro i _ hi
      rcases hi with rfl | hx
      · exact ⟨v, hv, by simp [f]⟩
      · exact ⟨x, hx, by simp [f]⟩
    · intro i hh hb
      by_cases hi : i = 1
      · subst i
        exact (hn (F.vote_unique 1 _ _ hh hv hb)).elim
      · simp [f, hi]
  · obtain ⟨w, hw⟩ := h'
    let f := fun (_ : ℕ) (t : α) => if t = b then x else t
    refine ⟨f, w, hw.realize h0 f ?_, fun _ _ _ => by simp [f, hy]⟩
    rintro i _ ⟨_, hx | hb⟩
    · exact ⟨x, hx, by simp [f]⟩
    · exact ⟨b, hb, by simp [f]⟩

variable [ca : ConsensusAssump]
include ca

theorem Double.eq_regular (h : Double F q x) (f : ℕ) [StandardConfig f]
    (h7 : participants.length = 7) (g : Regular F r y) : x = y := by
  cases h with
  | direct h => exact h.eq_regular f h7 g
  | altered _ _ h0 _ _ hv ha hb =>
    obtain ⟨u, _, hu, keep⟩ := comparisonRoster h0 hv ha hb y
    exact hu.eq_regular f h7 (g.relabelled h0 u keep)

theorem Double.eq_switch (h : Double F q x) (f : ℕ) [StandardConfig f]
    (h7 : participants.length = 7) (g : Switch F r s y) : x = y := by
  cases h with
  | direct h => exact h.eq_switch f h7 g
  | altered _ _ h0 _ _ hv ha hb =>
    obtain ⟨u, _, hu, keep⟩ := comparisonRoster h0 hv ha hb y
    exact hu.eq_switch f h7 (g.relabelled h0 u keep)

theorem Regular.eq_double (h : Regular F q x) (f : ℕ) [StandardConfig f]
    (h7 : participants.length = 7) (g : Double F r y) : x = y :=
  (g.eq_regular f h7 h).symm

theorem Switch.eq_double (h : Switch F q s x) (f : ℕ) [StandardConfig f]
    (h7 : participants.length = 7) (g : Double F r y) : x = y :=
  (g.eq_switch f h7 h).symm

/-- Both certificates can use the same comparison. Preserve the first
certificate's second roster while realizing the second certificate's
first roster. The genuine auxiliary advertisement fixes their common
backup, so the second target is unchanged outside sender 1. -/
theorem Double.eq_double (h : Double F q x) (f : ℕ) [StandardConfig f]
    (h7 : participants.length = 7) (g : Double F r y) : x = y := by
  classical
  cases h with
  | direct h => exact h.eq_double f h7 g
  | altered b hxb h0 h1 had hv ha hb =>
    cases g with
    | direct g =>
      obtain ⟨u, _, hu, keep⟩ := comparisonRoster h0 hv ha hb y
      exact hu.eq_regular f h7 (g.relabelled h0 u keep)
    | altered c hyc _ _ hcd _ ga _ =>
      have e : b = c := F.aux_unique 1 _ _ h1 had hcd
      subst c
      obtain ⟨v, hv, _⟩ := hv
      obtain ⟨w, hw⟩ := hb
      let u := fun (i : ℕ) (t : α) => if i = 1 then y else if t = b then x else t
      have left : Regular (relabel F h0 u) w x := by
        apply hw.realize h0 u
        rintro i _ ⟨hi, hx | hb⟩
        · exact ⟨x, hx, by simp [u, hi]⟩
        · exact ⟨b, hb, by simp [u, hi]⟩
      have right : Regular (relabel F h0 u) r y := by
        apply ga.realize h0 u
        rintro i _ (rfl | hy)
        · exact ⟨v, hv, by simp [u]⟩
        · exact ⟨y, hy, by simp [u, hyc]⟩
      exact left.eq_regular f h7 right

end Das.Strict

namespace Das.Strict

variable {α : Type} [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump]

/-- With two genuine rows in a competing roster, a single-row exception
is unavailable. These senders then require their original labels unless
a designated voter can provide its own matching positive. -/
def rigidRow (i : ℕ) (u : List ℕ) : Bool :=
  decide (i = 3 ∨ i = 4 ∨ (i = 2 ∧ 1 ∈ u) ∨ (i = 5 ∧ 0 ∈ u))

def followers : List ℕ := [2, 3, 4, 5, 6]

/-- Only the case of a faulty primary needs this comparison. Every pair
of genuine reports in the final five has an exclusion in one direction.
The actual positive follows from two votes and the known fault at 0. -/
structure Rigid (F : Facts α) (x : α) : Prop where
  faulty : nodeAssump 0 ≠ .honest
  origin : ∃ i ∈ followers, nodeAssump i = .honest ∧ F.vote i x
  cover : ∀ i ∈ followers, nodeAssump i = .honest → F.vote i x ∨ ∃ u, F.row i u
  apart : ∀ i ∈ followers, ∀ j ∈ followers, i ≠ j →
    nodeAssump i = .honest → nodeAssump j = .honest →
    ∀ u v, F.row i u → F.row j v →
      (rigidRow i u = true ∧ j ∉ u) ∨ (rigidRow j v = true ∧ i ∉ v)

variable {F : Facts α} {x y : α} {q : List ℕ} {s : ℕ}

omit [ConsensusNodeAssump] [ConsensusCommittee] in
private theorem Allowed.rigid {key : ℕ → List ℕ → ℕ} {i : ℕ} {u : List ℕ} {g : Prop}
    (ha : Allowed key i u q g) (hr : rigidRow i u = true) : q = u := by
  rcases of_decide_eq_true hr with rfl | rfl | ⟨rfl, h1⟩ | ⟨rfl, h0⟩
  · cases ha <;> first | assumption | omega
  · cases ha <;> first | assumption | omega
  · cases ha <;> first | assumption | contradiction
  · cases ha with
    | same _ he => exact he
    | five _ _ _ _ _ _ _ _ _ h _ _ => exact (h h0).elim
    | fiveOne _ hu _ _ _ => subst u; simp at h0
    | fiveReserve _ he _ _ _ => exact ((reserveKey_spec he).2.2.1 h0).elim
    | _ => omega

omit [ConsensusParticipant] [ConsensusCommittee] in
private theorem Rigid.rejectVote (h : Rigid F x) (hne : x ≠ y)
    (i : ℕ) (hi : i ∈ followers) (hh : nodeAssump i = .honest) : ¬ F.vote i y := by
  intro hy
  rcases h.cover i hi hh with hx | ⟨u, hu⟩
  · exact hne (F.vote_unique _ _ _ hh hx hy)
  · exact F.disjoint i y u hh hy hu

/-- The local alternative needs a genuine explicit vote from 3, 4 or 5.
The single-row alternative needs one from the other genuine reporter.
Neither can support a different target. -/
private theorem Rigid.requirePeer (h : Rigid F x) (hne : x ≠ y)
    {i j : ℕ} {u : List ℕ} (hj : j ∈ followers) (hh : nodeAssump j = .honest)
    (hm : j ∈ q) (hd : j ≠ i) (hr : rigidRow i u = true)
    (hc : Checked F.key i u q (fun k => nodeAssump k = .honest → k = 1 ∨ F.vote k y)
      (fun k => nodeAssump k = .honest)) : j ∈ u := by
  have reject : ∀ k ∈ followers, nodeAssump k = .honest → (k = 1 ∨ F.vote k y) → False := by
    rintro k hk hk' (rfl | hv)
    · exact (by decide : 1 ∉ followers) hk
    · exact h.rejectVote hne k hk hk' hv
  cases hc with
  | own _ hv hvh =>
    have hp : localVoter i u ∈ followers := by unfold localVoter; split_ifs <;> decide
    exact (reject _ hp hvh (hv hvh)).elim
  | couple _ hu he _ =>
    subst u
    subst q
    simp only [followers, List.mem_cons, List.not_mem_nil, or_false] at hj hm ⊢
    omega
  | ordinary hp _ _ =>
    cases hp with
    | usual ha => exact (ha.rigid hr) ▸ hm
    | single _ _ _ _ _ _ _ _ _ hv => exact (reject _ hj hh (hv _ hm hd hh)).elim

omit [ConsensusNodeAssump] in
theorem followers_quorum (f : ℕ) [StandardConfig f] (h7 : participants.length = 7) :
    IsQuorum followers := by
  have : StandardConfig 2 := standard2 f h7
  apply (byzantine_quorum_iff 2 followers ?_ (by decide)).mpr (by decide)
  rw [StandardConfig.participants_eq (f := 2)]
  decide

omit [ConsensusNodeAssump] in
theorem followers_mem (f : ℕ) [StandardConfig f] (h7 : participants.length = 7) {i : ℕ} :
    i ∈ followers ↔ i ∈ participants ∧ i ≠ 0 ∧ i ≠ 1 := by
  have : StandardConfig 2 := standard2 f h7
  rw [StandardConfig.participants_eq (f := 2), List.mem_range]
  simp only [followers, List.mem_cons, List.not_mem_nil, or_false]
  omega

variable [ca : ConsensusAssump]
include ca

/-- A competing quorum contains two honest members of the final five.
If it has another value, both members must be rows. At least one of the
two original labels excludes its peer. -/
private theorem Rigid.agree (h : Rigid F x) (f : ℕ) [StandardConfig f]
    (h7 : participants.length = 7) (hq : IsQuorum q)
    (hs : ∀ i ∈ followers, i ∈ q → nodeAssump i = .honest →
        F.vote i y ∨ (∃ u, F.row i u ∧
          Checked F.key i u q (fun j => nodeAssump j = .honest → j = 1 ∨ F.vote j y)
            (fun j => nodeAssump j = .honest))) : x = y := by
  by_contra hne
  have : StandardConfig 2 := standard2 f h7
  have h0 := member7 (by decide : 0 < 7)
  have he := followers_quorum f h7
  have hn : 0 ∉ followers := by decide
  obtain ⟨i, hi, hiq, _, hih, _⟩ := another he hq h0 hn (.inr h.faulty) 0
  obtain ⟨j, hj, hjq, _, hjh, hd⟩ := another he hq h0 hn (.inr h.faulty) i
  obtain ⟨u, hu, cu⟩ := (hs i hi hiq hih).resolve_left (h.rejectVote hne _ hi hih)
  obtain ⟨v, hv, cv⟩ := (hs j hj hjq hjh).resolve_left (h.rejectVote hne _ hj hjh)
  rcases h.apart i hi j hj (Ne.symm hd) hih hjh u v hu hv with ⟨hr, hm⟩ | ⟨hr, hm⟩
  · exact hm (h.requirePeer hne hj hjh hjq hd hr cu)
  · exact hm (h.requirePeer hne hi hih hiq (Ne.symm hd) hr cv)

theorem Rigid.eq_regular (h : Rigid F x) (f : ℕ) [StandardConfig f]
    (h7 : participants.length = 7) (g : Regular F q y) : x = y := by
  apply h.agree f h7 g.quorum
  intro i hi hq hh
  rcases g.support i hq hh with hv | ⟨u, hu, hc⟩ | ⟨rfl, _⟩
  · exact .inl hv
  · exact .inr ⟨u, hu, hc.map (fun _ hl hh => .inr (hl hh)) (fun _ => id)⟩
  · exact ((by decide : 1 ∉ followers) hi).elim

theorem Rigid.eq_double (h : Rigid F x) (f : ℕ) [StandardConfig f]
    (h7 : participants.length = 7) (g : Double F q y) : x = y := by
  cases g with
  | direct g => exact h.eq_regular f h7 g
  | altered _ _ _ _ _ _ g _ =>
    apply h.agree f h7 g.quorum
    intro i hi hq hh
    rcases g.support i hq hh with (rfl | hv) | hu | ⟨rfl, _⟩
    · exact ((by decide : 1 ∉ followers) hi).elim
    · exact .inl hv
    · exact .inr hu
    · exact ((by decide : 1 ∉ followers) hi).elim

theorem Rigid.eq_switch (h : Rigid F x) (f : ℕ) [StandardConfig f]
    (h7 : participants.length = 7) (g : Switch F q s y) : x = y := by
  obtain ⟨i, hi, hp, _, h1, hh, _, hv⟩ := g.other f h7 1
  have h0 : i ≠ 0 := fun e => g.absent (e ▸ hi)
  by_contra hne
  exact h.rejectVote hne i ((followers_mem f h7).2 ⟨hp, h0, h1⟩) hh hv

omit ca [ConsensusParticipant] [ConsensusCommittee] in
theorem Rigid.eq_rigid (h : Rigid F x) (g : Rigid F y) : x = y := by
  obtain ⟨i, hi, hh, hv⟩ := g.origin
  by_contra hne
  exact h.rejectVote hne i hi hh hv

omit ca [ConsensusNodeAssump] in
theorem followers_valid (f : ℕ) [StandardConfig f] (h7 : participants.length = 7) :
    followers ⊆ participants :=
  fun _ hi => ((followers_mem f h7).1 hi).1

omit ca in
theorem Rigid.backers (h : Rigid F x) (f : ℕ) [StandardConfig f]
    (h7 : participants.length = 7) :
    ∃ Q : List ℕ, IsQuorum Q ∧ ∀ i ∈ Q, nodeAssump i = .honest →
      F.vote i x ∨ ∃ u, F.row i u :=
  ⟨followers, followers_quorum f h7, h.cover⟩

end Das.Strict

/-!
# Restricted receipts consumable by participant 6

Only an honest 6 with an ordinary commitment may consume the offer from 3.
A negative state for 3 needs extra evidence before it can rule out a value.
The interpretation below uses facts from a single reachable state.
-/

open Byzantine

namespace Das.Strict.Restricted6

variable {α : Type} [ConsensusParticipant] [ConsensusCommittee] [ConsensusNodeAssump]
variable {F : Facts α} {q : List ℕ} {i s : ℕ} {x y : α}

def via3 : List ℕ := [2, 3, 4, 5, 6]

/-- Three literal votes, including the offerer's, and one exact
immutable report leave only the recipient outstanding. -/
structure Support (F : Facts α) (x : α) : Prop where
  two : nodeAssump 2 = .honest → F.vote 2 x
  issuer : nodeAssump 3 = .honest → F.vote 3 x
  four : nodeAssump 4 = .honest → F.vote 4 x
  report : nodeAssump 5 = .honest → F.row 5 via3

theorem Support.regular (h : Support F x) (f : ℕ) [st : StandardConfig f]
    (h7 : participants.length = 7) (h4 : nodeAssump 6 ≠ .honest) :
    Regular F via3 x := by
  have hf := byzantine_participant_len f
  have he : f = 2 := by omega
  have : StandardConfig 2 := he ▸ st
  have hq : IsQuorum via3 := by
    apply (byzantine_quorum_iff 2 via3 ?_ (by decide)).mpr (by decide)
    rw [StandardConfig.participants_eq (f := 2)]
    decide
  have hw : IsWeakQuorum [2, 3, 4] := by
    apply (byzantine_weak_quorum_iff 2 _ ?_ (by decide)).mpr (by decide)
    rw [StandardConfig.participants_eq (f := 2)]
    decide
  refine ⟨hq, fun h0 => ((by decide : 0 ∉ via3) h0).elim,
    ?_, ⟨[2, 3, 4], hw, by decide, ?_⟩⟩
  · intro j hj hh
    simp only [via3, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl
    · exact .inl (h.two hh)
    · exact .inl (h.issuer hh)
    · exact .inl (h.four hh)
    · exact .inr (.inl ⟨via3, h.report hh,
        .ordinary (.usual (.same (by decide) rfl)) (fun _ => by decide) (fun e => by cases e)⟩)
    · exact (h4 hh).elim
  · intro j hj hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl
    · exact .inl (h.two hh)
    · exact .inl (h.issuer hh)
    · exact .inl (h.four hh)

/-- An ordinary denial and a negative provisional option are separate
authenticated observations. Silence justifies neither observation. -/
structure View (α : Type) where
  against : ℕ → α → Prop
  released : α → Prop

variable {A B : View α}

def View.denies (A : View α) (i : ℕ) (x : α) : Prop :=
  A.against i x ∧ (i = 3 → A.released x ∨ A.against 6 x)

def View.Dead (A : View α) (x : α) : Prop :=
  ∃ t, IsQuorum t ∧ ∀ i ∈ t, A.denies i x

theorem View.Dead.weaken (h : A.Dead x) :
    ∃ t, IsQuorum t ∧ ∀ i ∈ t, A.against i x := by
  obtain ⟨t, hq, hs⟩ := h
  exact ⟨t, hq, fun i hi => (hs i hi).1⟩

theorem View.Dead.mono (h : A.Dead x)
    (ha : ∀ i, A.against i x → B.against i x)
    (hr : A.released x → B.released x) : B.Dead x := by
  obtain ⟨t, hq, hs⟩ := h
  refine ⟨t, hq, ?_⟩
  intro j hj
  exact ⟨ha j (hs j hj).1, fun e => ((hs j hj).2 e).imp hr (ha 6)⟩

theorem View.enumerate (A : View α) (t : List ℕ) (ready : IsQuorum t)
    (listed : α → Prop)
    (ordinary : ∀ i ∈ t, ∀ v, A.against i v ∨ listed v)
    (frozen : 3 ∈ t → ∀ v, A.released v ∨ listed v)
    (x : α) (h : ¬ A.Dead x) : listed x := by
  by_contra he
  apply h
  refine ⟨t, ready, ?_⟩
  intro j hj
  refine ⟨(ordinary j hj x).resolve_right he, ?_⟩
  rintro rfl
  exact .inl ((frozen hj x).resolve_right he)

variable [ca : ConsensusAssump]
include ca

theorem Support.agree (h : Support F x) (f : ℕ) [StandardConfig f]
    (h7 : participants.length = 7) (h4 : nodeAssump 6 ≠ .honest)
    (g : Double F q y ∨ Switch F q s y ∨ Rigid F y) : x = y := by
  have r := h.regular f h7 h4
  rcases g with g | g | g
  · exact r.eq_double f h7 g
  · exact r.eq_switch f h7 g
  · exact (g.eq_regular f h7 r).symm

/-- The target's ordinary commitment and a value-bound receipt from each
restricted signer exclude both branches of the extra denial test. -/
theorem View.not_dead_of_return (A : View α) (q : List ℕ) (hq : IsQuorum q)
    (x : α) (four : ¬ A.against 6 x)
    (signers : ∀ i ∈ q, nodeAssump i = .honest →
      (¬ A.against i x) ∨ (i = 3 ∧ ¬ A.released x)) :
    ¬ A.Dead x := by
  rintro ⟨t, ht, negatives⟩
  obtain ⟨j, hj, hjt, hh⟩ := quorum_overlap_exists_honest hq ht
  obtain ⟨ha, hr⟩ := negatives j hjt
  rcases signers j hj hh with hn | ⟨e, hn⟩
  · exact hn ha
  · exact (hr e).elim hn four

/-- Genuine terminal disclosures make every still-open candidate a
genuine full commitment or a regular receipt with 6 faulty. -/
theorem View.origin (A : View α) (x : α) (h4 : 6 ∈ participants)
    (commits : ℕ → α → Prop)
    (states : ∀ i ∈ participants, nodeAssump i = .honest →
      A.against i x ∨ commits i x)
    (terminal : nodeAssump 3 = .honest → A.released x ∨ Support F x)
    (h : ¬ A.Dead x) :
    (∃ i ∈ participants, nodeAssump i = .honest ∧ commits i x) ∨
      (nodeAssump 3 = .honest ∧ nodeAssump 6 ≠ .honest ∧ Support F x) := by
  by_cases hc : ∃ i ∈ participants, nodeAssump i = .honest ∧ commits i x
  · exact .inl hc
  have neg : ∀ i ∈ participants, nodeAssump i = .honest → A.against i x := by
    intro j hj hh
    exact (states j hj hh).resolve_right (fun hjx => hc ⟨j, hj, hh, hjx⟩)
  right
  by_contra hx
  apply h
  refine ⟨honestSet, honest_set_quorum, ?_⟩
  intro j hj
  obtain ⟨hp, hh⟩ := (honest_set_correct j).mp hj
  refine ⟨neg j hp hh, ?_⟩
  rintro rfl
  rcases terminal hh with hr | hr
  · exact .inl hr
  · by_cases hg : nodeAssump 6 = .honest
    · exact .inr (neg 6 h4 hg)
    · exact (hx ⟨hh, hg, hr⟩).elim

/-- Evidence for a weak quorum of genuine backers, including immutable
rosters. Each nonvoter supplies the exact report used by the guard. -/
theorem Support.backers (h : Support F x) (f : ℕ) [StandardConfig f]
    (h7 : participants.length = 7) (h4 : nodeAssump 6 ≠ .honest) :
    ∃ w, IsWeakQuorum w ∧ w ⊆ via3 ∧
      ∀ j ∈ w, j ∈ participants ∧ nodeAssump j = .honest ∧
        (F.vote j x ∨ F.row j via3) := by
  obtain ⟨w, hw, hs, hg⟩ := quorum_exists_honest_weak_quorum (h.regular f h7 h4).quorum
  refine ⟨w, hw, hs, ?_⟩
  intro j hj
  obtain ⟨hp, hh⟩ := hg j hj
  refine ⟨hp, hh, ?_⟩
  have ht := hs hj
  simp only [via3, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact .inl (h.two hh)
  · exact .inl (h.issuer hh)
  · exact .inl (h.four hh)
  · exact .inr (h.report hh)
  · exact (h4 hh).elim

end Das.Strict.Restricted6
