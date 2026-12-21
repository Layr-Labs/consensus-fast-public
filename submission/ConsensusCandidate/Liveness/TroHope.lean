import ConsensusCandidate.Specs.TRO
import ConsensusCandidate.Support.HopeFunc
import Consensus.Support.Combinatorics

/-!
# Hope value of the threshold ranking oracle

Port of `liveness/TROHope.v`.

Differences from the Rocq development:
* Rocq's finite `NatMap` is represented by Mathlib's `Finmap`.
* Boolean filters use decidable equality directly, and Rocq's `list_max` is represented by
  `List.foldr max 0`.
* Distribution expectations are ordinary `List.map`/`List.sum` expressions over `ℚ`.
* Rocq interval lists and `qsum` rearrangements are proved with `Finset.Ico`, disjoint interval
  decompositions, and finite-sum congruences.
-/

open Semantics

section TroHope

variable [ConsensusInputConfig] [ConsensusParticipant] [ConsensusParticipantIsByz] [TroConfig]

def unrevealedCount (s : List ℕ) (ranks : Finmap fun _ : ℕ => ℕ) : ℕ :=
  (s.dedup.filter fun nid => ranks.lookup nid = none).length

def maxPriority (s : List ℕ) (ranks : Finmap fun _ : ℕ => ℕ) : ℕ :=
  s.foldr (fun nid n => max ((ranks.lookup nid).getD 0) n) 0

@[simp] private theorem maxPriority_nil (ranks : Finmap fun _ : ℕ => ℕ) :
    maxPriority [] ranks = 0 := rfl

@[simp] private theorem maxPriority_cons (a : ℕ) (s : List ℕ) (ranks : Finmap fun _ : ℕ => ℕ) :
    maxPriority (a :: s) ranks = max ((ranks.lookup a).getD 0) (maxPriority s ranks) := rfl

def checkUniquePriority (prio : ℕ) (s : List ℕ) (ranks : Finmap fun _ : ℕ => ℕ) : Bool :=
  (s.dedup.filter fun nid => ranks.lookup nid = some prio).length == 1

theorem unrevealed_count_prop (s : List ℕ) (ranks : Finmap fun _ : ℕ => ℕ) (n : ℕ)
    (h : unrevealedCount s ranks = n) :
    ∃ l : List ℕ, l.Nodup ∧ l.length = n ∧
      ∀ nid, nid ∈ l ↔ nid ∈ s ∧ ranks.lookup nid = none := by
  refine ⟨s.dedup.filter fun nid => ranks.lookup nid = none,
    (List.nodup_dedup s).filter _, h, ?_⟩
  intro nid
  simp [unrevealedCount]

theorem unrevealed_count_prop_inv (s : List ℕ) (ranks : Finmap fun _ : ℕ => ℕ) (n : ℕ)
    (h : ∃ l : List ℕ, l.Nodup ∧ l.length = n ∧
      ∀ nid, nid ∈ l ↔ nid ∈ s ∧ ranks.lookup nid = none) :
    unrevealedCount s ranks = n := by
  obtain ⟨l, hl, rfl, hmem⟩ := h
  let f := s.dedup.filter fun nid => ranks.lookup nid = none
  have hf : f.Nodup := (List.nodup_dedup s).filter _
  apply Nat.le_antisymm
  · exact (hf.subperm fun x hx => (hmem x).2 (by simpa [f] using hx)).length_le
  · exact (hl.subperm fun x hx => by
      have := (hmem x).1 hx
      simpa [f] using this).length_le

theorem unrevealed_count_prop_iff (s : List ℕ) (ranks : Finmap fun _ : ℕ => ℕ) (n : ℕ) :
    unrevealedCount s ranks = n ↔
      ∃ l : List ℕ, l.Nodup ∧ l.length = n ∧
        ∀ nid, nid ∈ l ↔ nid ∈ s ∧ ranks.lookup nid = none :=
  ⟨unrevealed_count_prop s ranks n, unrevealed_count_prop_inv s ranks n⟩

theorem unrevealed_count_incl {s s' : List ℕ} (ranks : Finmap fun _ : ℕ => ℕ)
    (hsub : s ⊆ s') : unrevealedCount s ranks ≤ unrevealedCount s' ranks := by
  let l := s.dedup.filter fun nid => ranks.lookup nid = none
  let l' := s'.dedup.filter fun nid => ranks.lookup nid = none
  exact ((List.nodup_dedup s).filter _).subperm (by
    intro x hx
    have hx' : x ∈ s ∧ ranks.lookup x = none := by simpa [l] using hx
    simpa [l'] using ⟨hsub hx'.1, hx'.2⟩) |>.length_le

theorem unrevealed_count_nonempty {s : List ℕ} {nid : ℕ}
    (ranks : Finmap fun _ : ℕ => ℕ) (hin : nid ∈ s) (hnone : ranks.lookup nid = none) :
    1 ≤ unrevealedCount s ranks := by
  have hmem : nid ∈ s.dedup.filter fun n => ranks.lookup n = none := by simp [hin, hnone]
  apply List.length_pos_iff.2
  intro hnil
  rw [hnil] at hmem
  simp at hmem

theorem unrevealed_count_empty (s : List ℕ) (ranks : Finmap fun _ : ℕ => ℕ)
    (h : ∀ nid ∈ s, ranks.lookup nid ≠ none) :
    unrevealedCount s ranks = 0 := by
  simp only [unrevealedCount, List.length_eq_zero_iff]
  rw [List.filter_eq_nil_iff]
  intro nid hnid
  simp only [decide_eq_true_eq]
  exact h nid (List.mem_dedup.1 hnid)

theorem unrevealed_count_init (s : List ℕ) (ranks : Finmap fun _ : ℕ => ℕ)
    (h : ∀ nid, ranks.lookup nid = none) :
    unrevealedCount s ranks = s.dedup.length := by
  unfold unrevealedCount
  rw [List.filter_eq_self.2]
  intro nid _
  simp [h]

theorem unrevealed_count_invar (s : List ℕ) (nid x : ℕ)
    (ranks : Finmap fun _ : ℕ => ℕ) (hnot : nid ∉ s) :
    unrevealedCount s (ranks.insert nid x) = unrevealedCount s ranks := by
  unfold unrevealedCount
  congr 1
  apply List.filter_congr
  intro n hn
  have hne : n ≠ nid := fun h => hnot (h ▸ List.mem_dedup.1 hn)
  simp [Finmap.lookup_insert_of_ne _ hne]

theorem unrevealed_count_decrease (s : List ℕ) (nid x : ℕ)
    (ranks : Finmap fun _ : ℕ => ℕ) (hin : nid ∈ s) (hnone : ranks.lookup nid = none) :
    unrevealedCount s (ranks.insert nid x) = unrevealedCount s ranks - 1 := by
  unfold unrevealedCount
  have hd := List.nodup_dedup s
  have hm := List.mem_dedup.2 hin
  generalize s.dedup = l at hd hm ⊢
  induction l with
  | nil => simp at hm
  | cons a l ih =>
    rw [List.nodup_cons] at hd
    rcases hd with ⟨ha, hd⟩
    rcases List.mem_cons.1 hm with h | htail
    · subst a
      have heq :
          (l.filter fun n => (ranks.insert nid x).lookup n = none) =
            l.filter fun n => ranks.lookup n = none := by
        apply List.filter_congr
        intro n hn
        have hne : n ≠ nid := fun h => ha (h ▸ hn)
        simp [Finmap.lookup_insert_of_ne _ hne]
      simp [hnone, Finmap.lookup_insert, heq]
    · have hne : a ≠ nid := by
        intro h
        subst nid
        exact ha htail
      have ih' := ih hd htail
      have htailmem : nid ∈ l.filter fun n => ranks.lookup n = none := by
        simp [htail, hnone]
      have hpos : 0 < (l.filter fun n => ranks.lookup n = none).length := by
        apply List.length_pos_iff.2
        intro hnil
        rw [hnil] at htailmem
        simp at htailmem
      by_cases hp : ranks.lookup a = none
      · simp only [List.filter_cons]
        simp [Finmap.lookup_insert_of_ne _ hne, hp]
        omega
      · simp [Finmap.lookup_insert_of_ne _ hne, hp, ih']


theorem max_priority_prop_1 (s : List ℕ) (ranks : Finmap fun _ : ℕ => ℕ) (n : ℕ)
    (h : maxPriority s ranks = n) :
    n = 0 ∨ ∃ nid, nid ∈ s ∧ ranks.lookup nid = some n := by
  induction s generalizing n with
  | nil => exact Or.inl h.symm
  | cons a s ih =>
    rw [maxPriority_cons] at h
    cases ha : ranks.lookup a with
    | none =>
      simp only [ha, Option.getD_none, Nat.max_eq_right (Nat.zero_le _)] at h
      rcases ih n h with h | ⟨nid, hnid, hr⟩
      · exact Or.inl h
      · exact Or.inr ⟨nid, List.mem_cons_of_mem _ hnid, hr⟩
    | some r =>
      simp only [ha, Option.getD_some] at h
      by_cases hle : maxPriority s ranks ≤ r
      · rw [Nat.max_eq_left hle] at h
        subst n
        exact Or.inr ⟨a, List.mem_cons_self, ha⟩
      · rw [Nat.max_eq_right (Nat.le_of_not_ge hle)] at h
        rcases ih n h with h | ⟨nid, hnid, hr⟩
        · exact Or.inl h
        · exact Or.inr ⟨nid, List.mem_cons_of_mem _ hnid, hr⟩

theorem max_priority_prop_2 (s : List ℕ) (ranks : Finmap fun _ : ℕ => ℕ) (n : ℕ)
    (h : maxPriority s ranks = n) :
    ∀ nid ∈ s, match ranks.lookup nid with | none => True | some n' => n' ≤ n := by
  induction s generalizing n with
  | nil => simp
  | cons a s ih =>
    intro nid hnid
    rcases List.mem_cons.1 hnid with heq | hnid
    · subst nid
      cases ha : ranks.lookup a with
      | none => trivial
      | some r =>
        simp only
        rw [← h, maxPriority_cons]
        simp [ha]
    · cases hr : ranks.lookup nid with
      | none => trivial
      | some r =>
        have hi := ih (maxPriority s ranks) rfl nid hnid
        simp only [hr] at hi
        exact hi.trans (by rw [← h, maxPriority_cons]; exact Nat.le_max_right _ _)

theorem max_priority_incl {s s' : List ℕ} (ranks : Finmap fun _ : ℕ => ℕ)
    (hsub : s ⊆ s') : maxPriority s ranks ≤ maxPriority s' ranks := by
  rcases max_priority_prop_1 s ranks _ rfl with h | ⟨nid, hnid, hr⟩
  · simp [h]
  · simpa [hr] using max_priority_prop_2 s' ranks _ rfl nid (hsub hnid)

theorem tro_max_priority_limit (s : List ℕ) (st : TroInst)
    (hval : troInstSem.ValidState st) : maxPriority s st.ranks < rankLim := by
  rcases max_priority_prop_1 s st.ranks _ rfl with h | ⟨nid, _, hr⟩
  · simpa [h] using rankLim_pos
  · exact tro_rank_below_lim hval nid _ hr

theorem max_priority_init (s : List ℕ) (ranks : Finmap fun _ : ℕ => ℕ)
    (h : ∀ nid, ranks.lookup nid = none) : maxPriority s ranks = 0 := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [maxPriority, h, ih]

theorem max_priority_invar (s : List ℕ) (nid x : ℕ)
    (ranks : Finmap fun _ : ℕ => ℕ) (hnone : ranks.lookup nid = none)
    (hle : x ≤ maxPriority s ranks) :
    maxPriority s (ranks.insert nid x) = maxPriority s ranks := by
  apply Nat.le_antisymm
  · generalize hm : maxPriority s (ranks.insert nid x) = m
    rcases max_priority_prop_1 s (ranks.insert nid x) m hm with h | ⟨n, hn, hr⟩
    · simp [h]
    · by_cases heq : n = nid
      · subst n
        rw [Finmap.lookup_insert] at hr
        cases hr
        exact hle
      · rw [Finmap.lookup_insert_of_ne _ heq] at hr
        simpa [hr] using max_priority_prop_2 s ranks _ rfl n hn
  · generalize hm : maxPriority s ranks = m
    rcases max_priority_prop_1 s ranks m hm with h | ⟨n, hn, hr⟩
    · simp [h]
    · have hne : n ≠ nid := by rintro rfl; rw [hnone] at hr; cases hr
      have := max_priority_prop_2 s (ranks.insert nid x) _ rfl n hn
      simpa [Finmap.lookup_insert_of_ne _ hne, hr] using this

theorem max_priority_increase (s : List ℕ) (nid x : ℕ)
    (ranks : Finmap fun _ : ℕ => ℕ) (hin : nid ∈ s) (hnone : ranks.lookup nid = none)
    (hge : maxPriority s ranks ≤ x) :
    maxPriority s (ranks.insert nid x) = x := by
  apply Nat.le_antisymm
  · generalize hm : maxPriority s (ranks.insert nid x) = m
    rcases max_priority_prop_1 s (ranks.insert nid x) m hm with h | ⟨node, hnode, hr⟩
    · simp [h]
    · by_cases heq : node = nid
      · subst node
        rw [Finmap.lookup_insert] at hr
        cases hr
        exact le_rfl
      · rw [Finmap.lookup_insert_of_ne _ heq] at hr
        have hmle : m ≤ maxPriority s ranks := by
          simpa [hr] using max_priority_prop_2 s ranks _ rfl node hnode
        exact hmle.trans hge
  · have := max_priority_prop_2 s (ranks.insert nid x) _ rfl nid hin
    simpa [Finmap.lookup_insert] using this


theorem check_unique_priority_prop (prio : ℕ) (s : List ℕ)
    (ranks : Finmap fun _ : ℕ => ℕ) :
    checkUniquePriority prio s ranks = true ↔
      ∃ nid, nid ∈ s ∧ ranks.lookup nid = some prio ∧
        ∀ nid' ∈ s, ranks.lookup nid' = some prio → nid' = nid := by
  let l := s.dedup.filter fun nid => ranks.lookup nid = some prio
  have hl : l.Nodup := (List.nodup_dedup s).filter _
  unfold checkUniquePriority
  rw [beq_iff_eq]
  constructor
  · intro hlen
    obtain ⟨nid, hlone⟩ := List.length_eq_one_iff.1 hlen
    have hlin : l = [nid] := by simpa [l] using hlone
    have hnidL : nid ∈ l := by simp [hlin]
    have hdata : nid ∈ s ∧ ranks.lookup nid = some prio := by simpa [l] using hnidL
    refine ⟨nid, hdata.1, hdata.2, ?_⟩
    intro nid' hnid' hr
    have : nid' ∈ l := by simp [l, hnid', hr]
    rw [hlin] at this
    simpa using this
  · rintro ⟨nid, hnid, hr, huniq⟩
    have hnidL : nid ∈ l := by simp [l, hnid, hr]
    apply Nat.le_antisymm
    · have hsub : l ⊆ [nid] := by
        intro x hx
        have hx' : x ∈ s ∧ ranks.lookup x = some prio := by simpa [l] using hx
        simpa [huniq x hx'.1 hx'.2]
      simpa using (hl.subperm hsub).length_le
    · have hsub : [nid] ⊆ l := by simpa using hnidL
      simpa using ((by simp : [nid].Nodup).subperm hsub).length_le

theorem check_unique_priority_init (prio : ℕ) (s : List ℕ)
    (ranks : Finmap fun _ : ℕ => ℕ) (h : ∀ nid, ranks.lookup nid = none) :
    checkUniquePriority prio s ranks = false := by
  apply Bool.eq_false_iff.2
  intro htrue
  obtain ⟨nid, _, hr, _⟩ := (check_unique_priority_prop prio s ranks).1 htrue
  rw [h nid] at hr
  cases hr

theorem check_unique_priority_invar (prio : ℕ) (s : List ℕ) (nid x : ℕ)
    (ranks : Finmap fun _ : ℕ => ℕ) (huniq : checkUniquePriority prio s ranks = true)
    (hnone : ranks.lookup nid = none) (hne : x ≠ prio) :
    checkUniquePriority prio s (ranks.insert nid x) = true := by
  rw [check_unique_priority_prop] at huniq ⊢
  obtain ⟨winner, hwin, hr, hu⟩ := huniq
  have hwn : winner ≠ nid := by rintro rfl; rw [hnone] at hr; cases hr
  refine ⟨winner, hwin, by simpa [Finmap.lookup_insert_of_ne _ hwn] using hr, ?_⟩
  intro n hn hnrank
  have hnid : n ≠ nid := by
    rintro rfl
    rw [Finmap.lookup_insert] at hnrank
    exact hne (Option.some.inj hnrank)
  apply hu n hn
  simpa [Finmap.lookup_insert_of_ne _ hnid] using hnrank

theorem check_unique_priority_new_max (l : ℕ) (s : List ℕ) (nid x : ℕ)
    (ranks : Finmap fun _ : ℕ => ℕ) (hlim : maxPriority s ranks ≤ l)
    (hin : nid ∈ s) (hgt : l < x) :
    checkUniquePriority x s (ranks.insert nid x) = true := by
  rw [check_unique_priority_prop]
  refine ⟨nid, hin, by simp, ?_⟩
  intro n hn hr
  by_cases heq : n = nid
  · exact heq
  · rw [Finmap.lookup_insert_of_ne _ heq] at hr
    have hnle := max_priority_prop_2 s ranks _ rfl n hn
    simp only [hr] at hnle
    omega


theorem list_max_null {T : Type*} (l : List T) :
    (l.map fun _ => 0).foldr max 0 = 0 := by
  induction l with
  | nil => rfl
  | cons _ l ih => simpa using ih



def troHope (st : TroInst) : ℚ :=
  match st.core with
  | none => hopeG rankLim coreSize (participants.dedup.length - coreSize) 0
  | some core =>
    match st.cover with
    | none => 0
    | some cover =>
      let k1 := unrevealedCount (core.map Prod.fst) st.ranks
      let k2 := unrevealedCount (cover.map Prod.fst) st.ranks - k1
      let l := maxPriority (cover.map Prod.fst) st.ranks
      if checkUniquePriority l (core.map Prod.fst) st.ranks then
        if checkUniquePriority l (cover.map Prod.fst) st.ranks then
          hopeH rankLim k1 k2 l
        else
          hopeG rankLim k1 k2 l
      else
        hopeG rankLim k1 k2 l

theorem tro_hope_ge_0 (st : TroInst) : 0 ≤ troHope st := by
  unfold troHope
  cases hc : st.core with
  | none => exact qsc_hope_g_pos _ _ _ _
  | some core =>
    cases hv : st.cover with
    | none => norm_num
    | some cover =>
      simp only
      split_ifs
      · exact qsc_hope_h_pos _ _ _ _
      · exact qsc_hope_g_pos _ _ _ _
      · exact qsc_hope_g_pos _ _ _ _

private theorem hopeG_le_one_of_rank (k1 k2 l : ℕ) (hl : l < rankLim) :
    hopeG rankLim k1 k2 l ≤ 1 := by
  by_cases hk : k1 + k2 = 0
  · have : k1 = 0 := by omega
    subst k1
    simp [hopeG]
  · exact qsc_hope_g_le_1 rankLim k1 k2 l (by omega) (by omega) hl

private theorem hopeH_le_one_of_rank (k1 k2 l : ℕ) (hl : l < rankLim) :
    hopeH rankLim k1 k2 l ≤ 1 := by
  by_cases hk : k1 + k2 = 0
  · have h1 : k1 = 0 := by omega
    have h2 : k2 = 0 := by omega
    subst k1 k2
    simp [qsc_hope_h_zero]
  · exact qsc_hope_h_le_1 rankLim k1 k2 l (by omega) (by omega) hl

theorem tro_hope_le_1 (st : TroInst) (hval : troInstSem.ValidState st) : troHope st ≤ 1 := by
  unfold troHope
  cases hc : st.core with
  | none =>
    apply hopeG_le_one_of_rank
    exact rankLim_pos
  | some core =>
    cases hv : st.cover with
    | none => norm_num
    | some cover =>
      have hl := tro_max_priority_limit (cover.map Prod.fst) st hval
      simp only
      split_ifs
      · exact hopeH_le_one_of_rank _ _ _ hl
      · exact hopeG_le_one_of_rank _ _ _ hl
      · exact hopeG_le_one_of_rank _ _ _ hl


private theorem unrevealed_count_strict_incl {s s' : List ℕ} (nid : ℕ)
    (ranks : Finmap fun _ : ℕ => ℕ) (hsub : s ⊆ s') (hin : nid ∈ s')
    (hnot : nid ∉ s) (hnone : ranks.lookup nid = none) :
    unrevealedCount s ranks + 1 ≤ unrevealedCount s' ranks := by
  let l := s.dedup.filter fun n => ranks.lookup n = none
  let l' := s'.dedup.filter fun n => ranks.lookup n = none
  have hl : l.Nodup := (List.nodup_dedup s).filter _
  have hnidL : nid ∉ l := by
    intro hmem
    exact hnot (List.mem_dedup.1 (List.mem_filter.1 hmem).1)
  have hcons : (nid :: l).Nodup := List.nodup_cons.2 ⟨hnidL, hl⟩
  have hsubset : nid :: l ⊆ l' := by
    intro n hn
    rcases List.mem_cons.1 hn with rfl | hn
    · simp [l', hin, hnone]
    · have hd : n ∈ s ∧ ranks.lookup n = none := by simpa [l] using hn
      simpa [l'] using ⟨hsub hd.1, hd.2⟩
  simpa [unrevealedCount, l, l'] using (hcons.subperm hsubset).length_le


private theorem rank_avg_h_core (N k1 k2 l : ℕ) (hN : 1 ≤ N) (hk1 : 1 ≤ k1)
    (hl : l < N) :
    hopeH N k1 k2 l = ∑ r ∈ Finset.range N,
      (if r < l then hopeH N (k1 - 1) k2 l
       else if r = l then hopeG N (k1 - 1) k2 l
       else hopeH N (k1 - 1) k2 r) * (1 / (N : ℚ)) := by
  rw [qsc_hope_h_expand_1 N k1 k2 l hN hk1 hl]
  rw [← Finset.sum_range_add_sum_Ico (fun r =>
    (if r < l then hopeH N (k1 - 1) k2 l
     else if r = l then hopeG N (k1 - 1) k2 l
     else hopeH N (k1 - 1) k2 r) * (1 / (N : ℚ))) (Nat.le_of_lt hl)]
  rw [Finset.sum_eq_sum_Ico_succ_bot hl]
  have hlow : (∑ r ∈ Finset.range l,
      (if r < l then hopeH N (k1 - 1) k2 l
       else if r = l then hopeG N (k1 - 1) k2 l
       else hopeH N (k1 - 1) k2 r) * (1 / (N : ℚ))) =
      hopeH N (k1 - 1) k2 l * (l : ℚ) / (N : ℚ) := by
    calc
      _ = ∑ _r ∈ Finset.range l, hopeH N (k1 - 1) k2 l * (1 / (N : ℚ)) := by
        apply Finset.sum_congr rfl
        intro r hr
        simp [Finset.mem_range.1 hr]
      _ = _ := by simp [nsmul_eq_mul]; ring
  have htail : (∑ r ∈ Finset.Ico (l + 1) N,
      (if r < l then hopeH N (k1 - 1) k2 l
       else if r = l then hopeG N (k1 - 1) k2 l
       else hopeH N (k1 - 1) k2 r) * (1 / (N : ℚ))) =
      (∑ r ∈ Finset.Ico (l + 1) N, hopeH N (k1 - 1) k2 r) / (N : ℚ) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro r hr
    have hrlo : l + 1 ≤ r := (Finset.mem_Ico.mp hr).1
    have hr1 : l < r := by omega
    have hnlt : ¬r < l := by omega
    have hne : r ≠ l := by omega
    simp [hnlt, hne]
    ring
  rw [hlow, htail]
  simp
  ring


private theorem rank_avg_h_other (N k1 k2 l : ℕ) (hN : 1 ≤ N) (hk2 : 1 ≤ k2)
    (hl : l < N) :
    hopeH N k1 k2 l = ∑ r ∈ Finset.range N,
      (if r < l then hopeH N k1 (k2 - 1) l else hopeG N k1 (k2 - 1) r) *
        (1 / (N : ℚ)) := by
  rw [qsc_hope_h_expand_2 N k1 k2 l hN hk2 hl]
  rw [← Finset.sum_range_add_sum_Ico (fun r =>
    (if r < l then hopeH N k1 (k2 - 1) l else hopeG N k1 (k2 - 1) r) *
      (1 / (N : ℚ))) (Nat.le_of_lt hl)]
  have hlow : (∑ r ∈ Finset.range l,
      (if r < l then hopeH N k1 (k2 - 1) l else hopeG N k1 (k2 - 1) r) *
        (1 / (N : ℚ))) = hopeH N k1 (k2 - 1) l * (l : ℚ) / (N : ℚ) := by
    calc
      _ = ∑ _r ∈ Finset.range l, hopeH N k1 (k2 - 1) l * (1 / (N : ℚ)) := by
        apply Finset.sum_congr rfl
        intro r hr
        simp [Finset.mem_range.1 hr]
      _ = _ := by simp [nsmul_eq_mul]; ring
  have htail : (∑ r ∈ Finset.Ico l N,
      (if r < l then hopeH N k1 (k2 - 1) l else hopeG N k1 (k2 - 1) r) *
        (1 / (N : ℚ))) =
      (∑ r ∈ Finset.Ico l N, hopeG N k1 (k2 - 1) r) / (N : ℚ) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro r hr
    have hnlt : ¬r < l := by exact Nat.not_lt_of_ge (Finset.mem_Ico.mp hr).1
    simp [hnlt]
    ring
  rw [hlow, htail]
  ring

private theorem rank_avg_g_core (N k1 k2 l : ℕ) (hN : 1 ≤ N) (hk1 : 1 ≤ k1)
    (hl : l < N) :
    hopeG N k1 k2 l = ∑ r ∈ Finset.range N,
      (if r ≤ l then hopeG N (k1 - 1) k2 l else hopeH N (k1 - 1) k2 r) *
        (1 / (N : ℚ)) := by
  rw [qsc_hope_g_expand_1 N k1 k2 l hN hk1 hl]
  rw [← Finset.sum_range_add_sum_Ico (fun r =>
    (if r ≤ l then hopeG N (k1 - 1) k2 l else hopeH N (k1 - 1) k2 r) *
      (1 / (N : ℚ))) (Nat.succ_le_iff.mpr hl)]
  have hlow : (∑ r ∈ Finset.range (l + 1),
      (if r ≤ l then hopeG N (k1 - 1) k2 l else hopeH N (k1 - 1) k2 r) *
        (1 / (N : ℚ))) = hopeG N (k1 - 1) k2 l * (l + 1 : ℕ) / (N : ℚ) := by
    calc
      _ = ∑ _r ∈ Finset.range (l + 1), hopeG N (k1 - 1) k2 l * (1 / (N : ℚ)) := by
        apply Finset.sum_congr rfl
        intro r hr
        simp [Nat.le_of_lt_succ (Finset.mem_range.1 hr)]
      _ = _ := by simp [nsmul_eq_mul]; ring
  have htail : (∑ r ∈ Finset.Ico (l + 1) N,
      (if r ≤ l then hopeG N (k1 - 1) k2 l else hopeH N (k1 - 1) k2 r) *
        (1 / (N : ℚ))) =
      (∑ r ∈ Finset.Ico (l + 1) N, hopeH N (k1 - 1) k2 r) / (N : ℚ) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro r hr
    have hrlo : l + 1 ≤ r := (Finset.mem_Ico.mp hr).1
    have hnle : ¬r ≤ l := by omega
    simp [hnle]
    ring
  rw [hlow, htail]
  ring

private theorem rank_avg_g_other (N k1 k2 l : ℕ) (hN : 1 ≤ N) (hk2 : 1 ≤ k2)
    (hl : l < N) :
    hopeG N k1 k2 l = ∑ r ∈ Finset.range N,
      (if r ≤ l then hopeG N k1 (k2 - 1) l else hopeG N k1 (k2 - 1) r) *
        (1 / (N : ℚ)) := by
  rw [qsc_hope_g_expand_2 N k1 k2 l hN hk2 hl]
  rw [← Finset.sum_range_add_sum_Ico (fun r =>
    (if r ≤ l then hopeG N k1 (k2 - 1) l else hopeG N k1 (k2 - 1) r) *
      (1 / (N : ℚ))) (Nat.succ_le_iff.mpr hl)]
  have hlow : (∑ r ∈ Finset.range (l + 1),
      (if r ≤ l then hopeG N k1 (k2 - 1) l else hopeG N k1 (k2 - 1) r) *
        (1 / (N : ℚ))) = hopeG N k1 (k2 - 1) l * (l + 1 : ℕ) / (N : ℚ) := by
    calc
      _ = ∑ _r ∈ Finset.range (l + 1), hopeG N k1 (k2 - 1) l * (1 / (N : ℚ)) := by
        apply Finset.sum_congr rfl
        intro r hr
        simp [Nat.le_of_lt_succ (Finset.mem_range.1 hr)]
      _ = _ := by simp [nsmul_eq_mul]; ring
  have htail : (∑ r ∈ Finset.Ico (l + 1) N,
      (if r ≤ l then hopeG N k1 (k2 - 1) l else hopeG N k1 (k2 - 1) r) *
        (1 / (N : ℚ))) =
      (∑ r ∈ Finset.Ico (l + 1) N, hopeG N k1 (k2 - 1) r) / (N : ℚ) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro r hr
    have hrlo : l + 1 ≤ r := (Finset.mem_Ico.mp hr).1
    have hnle : ¬r ≤ l := by omega
    simp [hnle]
    ring
  rw [hlow, htail]
  ring


private theorem tro_hope_set_rank_ge_g (st : TroInst) (core cover : List (ℕ × ConsensusVal))
    (nid r : ℕ) (hcore : st.core = some core) (hcover : st.cover = some cover) :
    hopeG rankLim
        (unrevealedCount (core.map Prod.fst) (st.ranks.insert nid r))
        (unrevealedCount (cover.map Prod.fst) (st.ranks.insert nid r) -
          unrevealedCount (core.map Prod.fst) (st.ranks.insert nid r))
        (maxPriority (cover.map Prod.fst) (st.ranks.insert nid r)) ≤
      troHope (st.setRank nid r) := by
  simp only [troHope, TroInst.setRank, hcore, hcover]
  split_ifs
  · exact qsc_hope_g_le_h _ _ _ _
  · exact le_rfl
  · exact le_rfl

private theorem tro_hope_set_rank_eq_h (st : TroInst) (core cover : List (ℕ × ConsensusVal))
    (nid r : ℕ) (hcore : st.core = some core) (hcover : st.cover = some cover)
    (hc : checkUniquePriority (maxPriority (cover.map Prod.fst) (st.ranks.insert nid r))
      (core.map Prod.fst) (st.ranks.insert nid r) = true)
    (hv : checkUniquePriority (maxPriority (cover.map Prod.fst) (st.ranks.insert nid r))
      (cover.map Prod.fst) (st.ranks.insert nid r) = true) :
    troHope (st.setRank nid r) =
      hopeH rankLim
        (unrevealedCount (core.map Prod.fst) (st.ranks.insert nid r))
        (unrevealedCount (cover.map Prod.fst) (st.ranks.insert nid r) -
          unrevealedCount (core.map Prod.fst) (st.ranks.insert nid r))
        (maxPriority (cover.map Prod.fst) (st.ranks.insert nid r)) := by
  simp [troHope, TroInst.setRank, hcore, hcover, hc, hv]


private theorem rank_dist_expectation (st : TroInst) (nid : ℕ) :
    ((TroInst.rankDist nid st).map fun e => troHope e.1 * e.2).sum =
      ∑ r ∈ Finset.range rankLim, troHope (st.setRank nid r) * (1 / (rankLim : ℚ)) := by
  simp only [TroInst.rankDist, List.map_map, Function.comp_def]
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]


set_option maxHeartbeats 2000000 in
-- The four exact finite-average cases each normalize every sampled rank branch.
private theorem tro_hope_rank (st : TroInst) (hval : troInstSem.ValidState st)
    (cover : List (ℕ × ConsensusVal)) (nid : ℕ) (hcover : st.cover = some cover)
    (hin : nid ∈ cover.map Prod.fst) (hnone : st.ranks.lookup nid = none) :
    troHope st ≤ ((TroInst.rankDist nid st).map fun e => troHope e.1 * e.2).sum := by
  have hcoreSome : st.core ≠ none :=
    (tro_core_none_cover_none hval).not.2 (by simp [hcover])
  obtain ⟨core, hcore⟩ := Option.ne_none_iff_exists'.1 hcoreSome
  let coreNids := core.map Prod.fst
  let coverNids := cover.map Prod.fst
  let k1 := unrevealedCount coreNids st.ranks
  let kc := unrevealedCount coverNids st.ranks
  let l := maxPriority coverNids st.ranks
  have hcoreCover0 := tro_cover_incl_core hval core cover hcore hcover
  have hcoreCover : coreNids ⊆ coverNids := List.map_subset _ hcoreCover0
  have hk1kc : k1 ≤ kc := unrevealed_count_incl _ hcoreCover
  have hl : l < rankLim := tro_max_priority_limit coverNids st hval
  have hcoverDec (r : ℕ) :
      unrevealedCount coverNids (st.ranks.insert nid r) = kc - 1 := by
    exact unrevealed_count_decrease coverNids nid r st.ranks hin hnone
  have hCurrent : troHope st =
      if checkUniquePriority l coreNids st.ranks then
        if checkUniquePriority l coverNids st.ranks then
          hopeH rankLim k1 (kc - k1) l
        else hopeG rankLim k1 (kc - k1) l
      else hopeG rankLim k1 (kc - k1) l := by
    simp [troHope, hcore, hcover, coreNids, coverNids, k1, kc, l]
  rw [rank_dist_expectation]
  by_cases hc : checkUniquePriority l coreNids st.ranks = true
  · by_cases hv : checkUniquePriority l coverNids st.ranks = true
    · rw [hCurrent]
      simp only [hc, hv, if_true]
      by_cases hncore : nid ∈ coreNids
      · have hk1pos : 1 ≤ k1 := unrevealed_count_nonempty st.ranks hncore hnone
        have hcoreDec (r : ℕ) :
            unrevealedCount coreNids (st.ranks.insert nid r) = k1 - 1 :=
          unrevealed_count_decrease coreNids nid r st.ranks hncore hnone
        have hdiff : (kc - 1) - (k1 - 1) = kc - k1 := by omega
        rw [rank_avg_h_core rankLim k1 (kc - k1) l (by omega) hk1pos hl]
        apply Finset.sum_le_sum
        intro r hr
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        by_cases hrl : r < l
        · have hmax := max_priority_invar coverNids nid r st.ranks hnone (Nat.le_of_lt hrl)
          have hcu := check_unique_priority_invar l coreNids nid r st.ranks hc hnone (by omega)
          have hvu := check_unique_priority_invar l coverNids nid r st.ranks hv hnone (by omega)
          have heq := tro_hope_set_rank_eq_h st core cover nid r hcore hcover
            (by simpa [coreNids, coverNids, hmax] using hcu)
            (by simpa [coreNids, coverNids, hmax] using hvu)
          simpa [coreNids, coverNids, hcoreDec, hcoverDec, hmax, hdiff, hrl] using
            heq.symm.le
        · by_cases hre : r = l
          · subst r
            have hmax := max_priority_increase coverNids nid l st.ranks hin hnone le_rfl
            have hg := tro_hope_set_rank_ge_g st core cover nid l hcore hcover
            simpa [coreNids, coverNids, hcoreDec, hcoverDec, hmax, hdiff] using hg
          · have hgt : l < r := by omega
            have hmax := max_priority_increase coverNids nid r st.ranks hin hnone (Nat.le_of_lt hgt)
            have hcNew := check_unique_priority_new_max l coreNids nid r st.ranks
              (max_priority_incl st.ranks hcoreCover) hncore hgt
            have hvNew := check_unique_priority_new_max l coverNids nid r st.ranks le_rfl hin hgt
            have heq := tro_hope_set_rank_eq_h st core cover nid r hcore hcover
              (by simpa [coreNids, coverNids, hmax] using hcNew)
              (by simpa [coreNids, coverNids, hmax] using hvNew)
            simpa [coreNids, coverNids, hcoreDec, hcoverDec, hmax, hdiff, hrl, hre] using
              heq.symm.le
      · have hkdiff : 1 ≤ kc - k1 := by
          have := unrevealed_count_strict_incl nid st.ranks hcoreCover hin hncore hnone
          omega
        have hcoreInv (r : ℕ) :
            unrevealedCount coreNids (st.ranks.insert nid r) = k1 :=
          unrevealed_count_invar coreNids nid r st.ranks hncore
        have hdiff : (kc - 1) - k1 = (kc - k1) - 1 := by omega
        rw [rank_avg_h_other rankLim k1 (kc - k1) l (by omega) hkdiff hl]
        apply Finset.sum_le_sum
        intro r hr
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        by_cases hrl : r < l
        · have hmax := max_priority_invar coverNids nid r st.ranks hnone (Nat.le_of_lt hrl)
          have hcu := check_unique_priority_invar l coreNids nid r st.ranks hc hnone (by omega)
          have hvu := check_unique_priority_invar l coverNids nid r st.ranks hv hnone (by omega)
          have heq := tro_hope_set_rank_eq_h st core cover nid r hcore hcover
            (by simpa [coreNids, coverNids, hmax] using hcu)
            (by simpa [coreNids, coverNids, hmax] using hvu)
          simpa [coreNids, coverNids, hcoreInv, hcoverDec, hmax, hdiff, hrl] using
            heq.symm.le
        · have hmax : maxPriority coverNids (st.ranks.insert nid r) = r := by
            apply max_priority_increase coverNids nid r st.ranks hin hnone
            omega
          have hg := tro_hope_set_rank_ge_g st core cover nid r hcore hcover
          simpa [coreNids, coverNids, hcoreInv, hcoverDec, hmax, hdiff, hrl] using hg
    · rw [hCurrent]
      simp only [hc, if_true, if_neg hv]
      by_cases hncore : nid ∈ coreNids
      · have hk1pos : 1 ≤ k1 := unrevealed_count_nonempty st.ranks hncore hnone
        have hcoreDec (r : ℕ) :
            unrevealedCount coreNids (st.ranks.insert nid r) = k1 - 1 :=
          unrevealed_count_decrease coreNids nid r st.ranks hncore hnone
        have hdiff : (kc - 1) - (k1 - 1) = kc - k1 := by omega
        rw [rank_avg_g_core rankLim k1 (kc - k1) l (by omega) hk1pos hl]
        apply Finset.sum_le_sum
        intro r hr
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        by_cases hle : r ≤ l
        · have hmax := max_priority_invar coverNids nid r st.ranks hnone hle
          have hg := tro_hope_set_rank_ge_g st core cover nid r hcore hcover
          simpa [coreNids, coverNids, hcoreDec, hcoverDec, hmax, hdiff, hle] using hg
        · have hgt : l < r := Nat.lt_of_not_ge hle
          have hmax := max_priority_increase coverNids nid r st.ranks hin hnone (Nat.le_of_lt hgt)
          have hcNew := check_unique_priority_new_max l coreNids nid r st.ranks
            (max_priority_incl st.ranks hcoreCover) hncore hgt
          have hvNew := check_unique_priority_new_max l coverNids nid r st.ranks le_rfl hin hgt
          have heq := tro_hope_set_rank_eq_h st core cover nid r hcore hcover
            (by simpa [coreNids, coverNids, hmax] using hcNew)
              (by simpa [coreNids, coverNids, hmax] using hvNew)
          simpa [coreNids, coverNids, hcoreDec, hcoverDec, hmax, hdiff, hle] using
            heq.symm.le
      · have hkdiff : 1 ≤ kc - k1 := by
          have := unrevealed_count_strict_incl nid st.ranks hcoreCover hin hncore hnone
          omega
        have hcoreInv (r : ℕ) :
            unrevealedCount coreNids (st.ranks.insert nid r) = k1 :=
          unrevealed_count_invar coreNids nid r st.ranks hncore
        have hdiff : (kc - 1) - k1 = (kc - k1) - 1 := by omega
        rw [rank_avg_g_other rankLim k1 (kc - k1) l (by omega) hkdiff hl]
        apply Finset.sum_le_sum
        intro r hr
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        by_cases hle : r ≤ l
        · have hmax := max_priority_invar coverNids nid r st.ranks hnone hle
          have hg := tro_hope_set_rank_ge_g st core cover nid r hcore hcover
          simpa [coreNids, coverNids, hcoreInv, hcoverDec, hmax, hdiff, hle] using hg
        · have hgt : l < r := Nat.lt_of_not_ge hle
          have hmax := max_priority_increase coverNids nid r st.ranks hin hnone (Nat.le_of_lt hgt)
          have hg := tro_hope_set_rank_ge_g st core cover nid r hcore hcover
          simpa [coreNids, coverNids, hcoreInv, hcoverDec, hmax, hdiff, hle] using hg
  · rw [hCurrent]
    simp only [if_neg hc]
    by_cases hncore : nid ∈ coreNids
    · have hk1pos : 1 ≤ k1 := unrevealed_count_nonempty st.ranks hncore hnone
      have hcoreDec (r : ℕ) :
          unrevealedCount coreNids (st.ranks.insert nid r) = k1 - 1 :=
        unrevealed_count_decrease coreNids nid r st.ranks hncore hnone
      have hdiff : (kc - 1) - (k1 - 1) = kc - k1 := by omega
      rw [rank_avg_g_core rankLim k1 (kc - k1) l (by omega) hk1pos hl]
      apply Finset.sum_le_sum
      intro r hr
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      by_cases hle : r ≤ l
      · have hmax := max_priority_invar coverNids nid r st.ranks hnone hle
        have hg := tro_hope_set_rank_ge_g st core cover nid r hcore hcover
        simpa [coreNids, coverNids, hcoreDec, hcoverDec, hmax, hdiff, hle] using hg
      · have hgt : l < r := Nat.lt_of_not_ge hle
        have hmax := max_priority_increase coverNids nid r st.ranks hin hnone (Nat.le_of_lt hgt)
        have hcNew := check_unique_priority_new_max l coreNids nid r st.ranks
          (max_priority_incl st.ranks hcoreCover) hncore hgt
        have hvNew := check_unique_priority_new_max l coverNids nid r st.ranks le_rfl hin hgt
        have heq := tro_hope_set_rank_eq_h st core cover nid r hcore hcover
          (by simpa [coreNids, coverNids, hmax] using hcNew)
              (by simpa [coreNids, coverNids, hmax] using hvNew)
        simpa [coreNids, coverNids, hcoreDec, hcoverDec, hmax, hdiff, hle] using
          heq.symm.le
    · have hkdiff : 1 ≤ kc - k1 := by
        have := unrevealed_count_strict_incl nid st.ranks hcoreCover hin hncore hnone
        omega
      have hcoreInv (r : ℕ) :
          unrevealedCount coreNids (st.ranks.insert nid r) = k1 :=
        unrevealed_count_invar coreNids nid r st.ranks hncore
      have hdiff : (kc - 1) - k1 = (kc - k1) - 1 := by omega
      rw [rank_avg_g_other rankLim k1 (kc - k1) l (by omega) hkdiff hl]
      apply Finset.sum_le_sum
      intro r hr
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      by_cases hle : r ≤ l
      · have hmax := max_priority_invar coverNids nid r st.ranks hnone hle
        have hg := tro_hope_set_rank_ge_g st core cover nid r hcore hcover
        simpa [coreNids, coverNids, hcoreInv, hcoverDec, hmax, hdiff, hle] using hg
      · have hgt : l < r := Nat.lt_of_not_ge hle
        have hmax := max_priority_increase coverNids nid r st.ranks hin hnone (Nat.le_of_lt hgt)
        have hg := tro_hope_set_rank_ge_g st core cover nid r hcore hcover
        simpa [coreNids, coverNids, hcoreInv, hcoverDec, hmax, hdiff, hle] using hg


private theorem tro_hope_shrink_cover (st : TroInst) (hval : troInstSem.ValidState st)
    (core oldCover cover : List (ℕ × ConsensusVal)) (hcore : st.core = some core)
    (holdCover : st.cover = some oldCover)
    (hpre : TroInst.ShrinkCoverPre core oldCover cover st) :
    troHope st ≤ troHope (st.setCover cover) := by
  let coreNids := core.map Prod.fst
  let oldNids := oldCover.map Prod.fst
  let newNids := cover.map Prod.fst
  let k1 := unrevealedCount coreNids st.ranks
  let kOld := unrevealedCount oldNids st.ranks
  let kNew := unrevealedCount newNids st.ranks
  let lOld := maxPriority oldNids st.ranks
  let lNew := maxPriority newNids st.ranks
  have hnewOld : newNids ⊆ oldNids := List.map_subset _ hpre.2.1
  have hcoreNew : coreNids ⊆ newNids := List.map_subset _ hpre.1
  have hk1New : k1 ≤ kNew := unrevealed_count_incl _ hcoreNew
  have hkNewOld : kNew ≤ kOld := unrevealed_count_incl _ hnewOld
  have hlNewOld : lNew ≤ lOld := max_priority_incl _ hnewOld
  have hOld : troHope st =
      if checkUniquePriority lOld coreNids st.ranks then
        if checkUniquePriority lOld oldNids st.ranks then
          hopeH rankLim k1 (kOld - k1) lOld
        else hopeG rankLim k1 (kOld - k1) lOld
      else hopeG rankLim k1 (kOld - k1) lOld := by
    simp [troHope, hcore, holdCover, coreNids, oldNids, k1, kOld, lOld]
  have hNew : troHope (st.setCover cover) =
      if checkUniquePriority lNew coreNids st.ranks then
        if checkUniquePriority lNew newNids st.ranks then
          hopeH rankLim k1 (kNew - k1) lNew
        else hopeG rankLim k1 (kNew - k1) lNew
      else hopeG rankLim k1 (kNew - k1) lNew := by
    simp [troHope, TroInst.setCover, hcore, coreNids, newNids, k1, kNew, lNew]
  rw [hOld, hNew]
  by_cases hcOld : checkUniquePriority lOld coreNids st.ranks = true
  · obtain ⟨winner, hwCore, hwRank, hwUniq⟩ :=
      (check_unique_priority_prop lOld coreNids st.ranks).1 hcOld
    have hwNew : winner ∈ newNids := hcoreNew hwCore
    have hlOldNew : lOld ≤ lNew := by
      have hm := max_priority_prop_2 newNids st.ranks lNew rfl winner hwNew
      rw [hwRank] at hm
      exact hm
    have hlEq : lNew = lOld := Nat.le_antisymm hlNewOld hlOldNew
    by_cases hoOld : checkUniquePriority lOld oldNids st.ranks = true
    · obtain ⟨oldWinner, _, _, oldUniq⟩ :=
        (check_unique_priority_prop lOld oldNids st.ranks).1 hoOld
      have hwOld : winner ∈ oldNids := hnewOld hwNew
      have heq : oldWinner = winner := (oldUniq winner hwOld hwRank).symm
      subst oldWinner
      have hoNew : checkUniquePriority lOld newNids st.ranks = true :=
        (check_unique_priority_prop lOld newNids st.ranks).2
          ⟨winner, hwNew, hwRank, fun n hn hr => oldUniq n (hnewOld hn) hr⟩
      have hm := qsc_hope_h_mono_k2 rankLim k1 (kNew - k1) (kOld - k1) lOld
        (tro_max_priority_limit oldNids st hval) (by omega)
      simpa [hcOld, hoOld, hlEq, hoNew] using hm
    · by_cases hoNew : checkUniquePriority lOld newNids st.ranks = true
      · have hm := (qsc_hope_g_mono_k2 rankLim k1 (kNew - k1) (kOld - k1) lOld
          (by omega)).trans (qsc_hope_g_le_h rankLim k1 (kNew - k1) lOld)
        simpa [hcOld, hoOld, hlEq, hoNew] using hm
      · have hm := qsc_hope_g_mono_k2 rankLim k1 (kNew - k1) (kOld - k1) lOld
          (by omega)
        simpa [hcOld, hoOld, hlEq, hoNew] using hm
  · have hgk : hopeG rankLim k1 (kOld - k1) lOld ≤
        hopeG rankLim k1 (kNew - k1) lOld :=
      qsc_hope_g_mono_k2 _ _ _ _ _ (by omega)
    have hgl : hopeG rankLim k1 (kNew - k1) lOld ≤
        hopeG rankLim k1 (kNew - k1) lNew :=
      qsc_hope_g_mono_l _ _ _ _ _ hlNewOld
    by_cases hcNew : checkUniquePriority lNew coreNids st.ranks = true
    · by_cases hoNew : checkUniquePriority lNew newNids st.ranks = true
      · have hm := (hgk.trans hgl).trans (qsc_hope_g_le_h _ _ _ _)
        simpa [hcOld, hcNew, hoNew] using hm
      · simpa [hcOld, hcNew, hoNew] using hgk.trans hgl
    · simpa [hcOld, hcNew] using hgk.trans hgl


private theorem tro_hope_set_core_cover (st : TroInst) (hval : troInstSem.ValidState st)
    (core cover : List (ℕ × ConsensusVal)) (hpre : TroInst.SetCoreCoverPre core cover st) :
    troHope st ≤ troHope (st.setCoreCover core cover) := by
  have hnone : ∀ nid, st.ranks.lookup nid = none := by
    intro nid
    cases hlookup : st.ranks.lookup nid with
    | none => rfl
    | some r =>
      have hc := (tro_rank_has_core_cover hval nid (by simp [hlookup])).1
      exact False.elim (hc hpre.1)
  let k1 := (core.map Prod.fst).dedup.length
  let kc := (cover.map Prod.fst).dedup.length
  have hk1 : unrevealedCount (core.map Prod.fst) st.ranks = k1 :=
    unrevealed_count_init _ _ hnone
  have hkc : unrevealedCount (cover.map Prod.fst) st.ranks = kc :=
    unrevealed_count_init _ _ hnone
  have hmax : maxPriority (cover.map Prod.fst) st.ranks = 0 := max_priority_init _ _ hnone
  have huniq : checkUniquePriority 0 (core.map Prod.fst) st.ranks = false :=
    check_unique_priority_init _ _ _ hnone
  have hk1kc : k1 ≤ kc := by
    dsimp [k1, kc]
    exact ((List.nodup_dedup _).subperm (by
      intro nid hnid
      rw [List.mem_dedup] at hnid ⊢
      exact List.map_subset Prod.fst hpre.2.2.1 hnid)).length_le
  have hkcPart : kc ≤ participants.dedup.length := by
    dsimp [kc]
    exact ((List.nodup_dedup _).subperm (by
      intro nid hnid
      rw [List.mem_dedup] at hnid ⊢
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hnid
      exact tro_propose_valid hval e.1 e.2 (hpre.2.1 he))).length_le
  have hcoreSize : coreSize ≤ k1 := by simpa [k1] using hpre.2.2.2
  have hleft : troHope st =
      hopeG rankLim coreSize (participants.dedup.length - coreSize) 0 := by
    simp [troHope, hpre.1]
  have hright : troHope (st.setCoreCover core cover) = hopeG rankLim k1 (kc - k1) 0 := by
    simp [troHope, TroInst.setCoreCover, hk1, hkc, hmax, huniq, k1, kc]
  rw [hleft, hright]
  calc
    hopeG rankLim coreSize (participants.dedup.length - coreSize) 0 ≤
        hopeG rankLim coreSize (kc - coreSize) 0 :=
      qsc_hope_g_mono_k2 _ _ _ _ _ (by omega)
    _ ≤ hopeG rankLim k1 (kc - k1) 0 :=
      qsc_hope_g_mono_k1 _ _ _ _ _ _ (by omega) hcoreSize


/-- The TRO hope is a submartingale for every probabilistic protocol step. -/
theorem tro_hope_submartingale (st : TroInst) (D : Dist TroInst)
    (hval : troInstSem.ValidState st) (hstep : TroInst.ProbStep st D) :
    troHope st ≤ (D.map fun e => troHope e.1 * e.2).sum := by
  cases hstep with
  | internal hlocal =>
      cases hlocal with
      | det hdet =>
          cases hdet with
          | setCoreCover hpre =>
              simpa using tro_hope_set_core_cover st hval _ _ hpre
          | shrinkCover hcore hcover hpre =>
              simpa using tro_hope_shrink_cover st hval _ _ _ hcore hcover hpre
          | byzPropose hpre hbyz =>
              simp [troHope, TroInst.propose]
      | rank hcover hin hnone =>
          exact tro_hope_rank st hval _ _ hcover hin hnone
  | op hop =>
      cases hop <;> simp [troHope, TroInst.addValidVote, TroInst.propose, TroInst.deliver]


theorem tro_hope_initial (st : TroInst) (hval : troInstSem.ValidState st) (l : List ℕ)
    (hl : l.Nodup) (hlpart : l ⊆ participants)
    (hlen : participants.dedup.length - coreSize + 1 ≤ l.length)
    (hfresh : ∀ nid ∈ l, nid ∉ st.proposals.map Prod.fst) :
    troHope st = hopeG rankLim coreSize (participants.dedup.length - coreSize) 0 := by
  unfold troHope
  cases hc : st.core with
  | none => rfl
  | some core =>
    exfalso
    let coreNids := (core.map Prod.fst).dedup
    let part := participants.dedup
    have hcoreNd : coreNids.Nodup := List.nodup_dedup _
    have hpartNd : part.Nodup := List.nodup_dedup _
    have hcoreLen : coreSize ≤ coreNids.length := by
      simpa [coreNids] using tro_core_size_ge hval core hc
    have hcoreProp : core ⊆ st.proposals := tro_proposal_incl_core hval core hc
    have hcorePart : coreNids ⊆ part := by
      intro nid hnid
      rw [List.mem_dedup] at hnid ⊢
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hnid
      exact tro_propose_valid hval e.1 e.2 (hcoreProp he)
    have hlPart' : l ⊆ part := by
      intro nid hnid
      exact List.mem_dedup.2 (hlpart hnid)
    have htotal : part.length < coreNids.length + l.length := by
      dsimp [part] at hlen ⊢
      omega
    obtain ⟨nid, hncore, hnl⟩ :=
      List.exists_mem_mem_of_length_lt hcoreNd hl hcorePart hlPart' htotal
    apply hfresh nid hnl
    change nid ∈ (core.map Prod.fst).dedup at hncore
    rw [List.mem_dedup] at hncore
    obtain ⟨e, he, heq⟩ := List.mem_map.1 hncore
    subst nid
    exact List.mem_map.2 ⟨e, hcoreProp he, rfl⟩


theorem tro_hope_final (st : TroInst) (hval : troInstSem.ValidState st)
    (cover : List (ℕ × ConsensusVal)) (hcover : st.cover = some cover)
    (hrank : ∀ nid ∈ cover.map Prod.fst, st.ranks.lookup nid ≠ none) :
    troHope st = 0 ∨
      troHope st = 1 ∧
        ∃ core nid r, st.core = some core ∧ nid ∈ core.map Prod.fst ∧
          st.ranks.lookup nid = some r ∧
          ∀ nid' ∈ cover.map Prod.fst, ∃ r', st.ranks.lookup nid' = some r' ∧
            r' ≤ r ∧ (r' = r → nid' = nid) := by
  have hcoreSome : st.core ≠ none :=
    (tro_core_none_cover_none hval).not.2 (by simp [hcover])
  obtain ⟨core, hcore⟩ := Option.ne_none_iff_exists'.1 hcoreSome
  have hincl := tro_cover_incl_core hval core cover hcore hcover
  have hmapIncl : core.map Prod.fst ⊆ cover.map Prod.fst := List.map_subset _ hincl
  have hcountCover : unrevealedCount (cover.map Prod.fst) st.ranks = 0 :=
    unrevealed_count_empty _ _ hrank
  have hcountCore : unrevealedCount (core.map Prod.fst) st.ranks = 0 :=
    unrevealed_count_empty _ _ fun nid hnid => hrank nid (hmapIncl hnid)
  let l := maxPriority (cover.map Prod.fst) st.ranks
  by_cases hcoreUnique : checkUniquePriority l (core.map Prod.fst) st.ranks = true
  · by_cases hcoverUnique : checkUniquePriority l (cover.map Prod.fst) st.ranks = true
    · right
      have hhope : troHope st = 1 := by
        simp [troHope, hcore, hcover, hcountCore, hcountCover, l, hcoreUnique,
          hcoverUnique, qsc_hope_h_zero]
      refine ⟨hhope, core, ?_⟩
      obtain ⟨nid, hncore, hnrank, _⟩ :=
        (check_unique_priority_prop l (core.map Prod.fst) st.ranks).1 hcoreUnique
      refine ⟨nid, l, hcore, hncore, hnrank, ?_⟩
      obtain ⟨winner, hwcover, hwrank, hwuniq⟩ :=
        (check_unique_priority_prop l (cover.map Prod.fst) st.ranks).1 hcoverUnique
      have hwEq : winner = nid := (hwuniq nid (hmapIncl hncore) hnrank).symm
      subst winner
      intro nid' hnid'
      cases hlookup : st.ranks.lookup nid' with
      | none => exact False.elim ((hrank nid' hnid') hlookup)
      | some r' =>
        refine ⟨r', rfl, ?_, ?_⟩
        · have hm := max_priority_prop_2 (cover.map Prod.fst) st.ranks l rfl nid' hnid'
          rw [hlookup] at hm
          exact hm
        · intro heq
          apply hwuniq nid' hnid'
          rw [← heq]
          exact hlookup
    · left
      simp [troHope, hcore, hcover, hcountCore, hcountCover, l, hcoreUnique,
        hcoverUnique, qsc_hope_g_zero]
  · left
    simp [troHope, hcore, hcover, hcountCore, hcountCover, l, hcoreUnique,
      qsc_hope_g_zero]


/-- Once the ranks of the core are revealed, a positive hope means that a proposer of the core has
the unique maximal rank among the revealed ranks of the cover. -/
theorem tro_hope_pos_revealed (st : TroInst) (hval : troInstSem.ValidState st)
    (core cover : List (ℕ × ConsensusVal)) (hcore : st.core = some core)
    (hcover : st.cover = some cover)
    (hrev : ∀ nid ∈ core.map Prod.fst, st.ranks.lookup nid ≠ none) (hpos : 0 < troHope st) :
    ∃ nid r, nid ∈ core.map Prod.fst ∧ st.ranks.lookup nid = some r ∧
      ∀ nid' ∈ cover.map Prod.fst, ∀ r', st.ranks.lookup nid' = some r' →
        r' ≤ r ∧ (r' = r → nid' = nid) := by
  have hincl := tro_cover_incl_core hval core cover hcore hcover
  have hmapIncl : core.map Prod.fst ⊆ cover.map Prod.fst := List.map_subset _ hincl
  have hcountCore : unrevealedCount (core.map Prod.fst) st.ranks = 0 :=
    unrevealed_count_empty _ _ hrev
  let l := maxPriority (cover.map Prod.fst) st.ranks
  -- with no unrevealed core rank, the hope is `0` unless both uniqueness checks hold
  have hzero : ∀ k2, hopeG rankLim 0 k2 l = 0 := fun k2 => by simp [hopeG]
  by_cases hcoreUnique : checkUniquePriority l (core.map Prod.fst) st.ranks = true
  · by_cases hcoverUnique : checkUniquePriority l (cover.map Prod.fst) st.ranks = true
    · obtain ⟨nid, hncore, hnrank, -⟩ :=
        (check_unique_priority_prop l (core.map Prod.fst) st.ranks).1 hcoreUnique
      obtain ⟨winner, -, -, hwuniq⟩ :=
        (check_unique_priority_prop l (cover.map Prod.fst) st.ranks).1 hcoverUnique
      have hwEq : nid = winner := hwuniq nid (hmapIncl hncore) hnrank
      refine ⟨nid, l, hncore, hnrank, fun nid' hnid' r' hr' => ⟨?_, fun heq => ?_⟩⟩
      · have hm := max_priority_prop_2 (cover.map Prod.fst) st.ranks l rfl nid' hnid'
        rw [hr'] at hm
        exact hm
      · rw [hwEq]
        exact hwuniq nid' hnid' (heq ▸ hr')
    · exfalso
      have : troHope st = 0 := by
        simp [troHope, hcore, hcover, hcountCore, l, hcoreUnique, hcoverUnique, hzero]
      exact absurd this hpos.ne'
  · exfalso
    have : troHope st = 0 := by
      simp [troHope, hcore, hcover, hcountCore, l, hcoreUnique, hzero]
    exact absurd this hpos.ne'

end TroHope
