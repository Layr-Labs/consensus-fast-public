import Consensus.Model.ConfigByzantine
import Consensus.Support.Combinatorics

/-!
# The standard `3f+1` configuration for byzantine consensus

Port of `specs/ConfigByzantineStandard.v`.

There are `3f+1` participants `0, …, 3f`, the quorums are all the sets of `2f+1` participants, and
the weak quorums are all the sets of `f+1` participants.

As in `Consensus.Model.ConfigBenignStandard`, we provide the concrete instances
`standardParticipant f` and `standardCommittee f`, and the class `StandardConfig f` stating that
the ambient instances are the standard ones.
-/

namespace Byzantine

/-- The standard `3f+1` participants. -/
@[instance_reducible] def standardParticipant (f : ℕ) : ConsensusParticipant :=
  ⟨List.range (3 * f + 1)⟩

/-- The standard committee: quorums are sets of `2f+1` participants, weak quorums are sets of
`f+1` participants. -/
@[instance_reducible] def standardCommittee (f : ℕ) : ConsensusCommittee :=
  ⟨(List.range (3 * f + 1)).sublistsLen (2 * f + 1), (List.range (3 * f + 1)).sublistsLen (f + 1)⟩

/-- The ambient participants and committee are the standard ones. -/
class StandardConfig (f : ℕ) [ConsensusParticipant] [ConsensusCommittee] : Prop where
  participants_eq : participants = List.range (3 * f + 1)
  quorums_eq : quorums = (List.range (3 * f + 1)).sublistsLen (2 * f + 1)
  weak_quorums_eq : weakQuorums = (List.range (3 * f + 1)).sublistsLen (f + 1)

instance (f : ℕ) : @StandardConfig f (standardParticipant f) (standardCommittee f) :=
  @StandardConfig.mk f (standardParticipant f) (standardCommittee f) rfl rfl rfl

section Standard

variable (f : ℕ) [ConsensusParticipant] [ConsensusCommittee] [hstd : StandardConfig f]
include hstd

theorem byzantine_participant_nodup : participants.Nodup := by
  rw [StandardConfig.participants_eq (f := f)]
  exact List.nodup_range

theorem byzantine_participant_len : participants.length = 3 * f + 1 := by
  simp [StandardConfig.participants_eq (f := f)]

private theorem mem_sublistsLen_participants {q : List ℕ} {k : ℕ}
    (hq : q ∈ (List.range (3 * f + 1)).sublistsLen k) :
    q.Nodup ∧ q ⊆ participants ∧ q.length = k := by
  rw [List.mem_sublistsLen] at hq
  rw [StandardConfig.participants_eq (f := f)]
  exact ⟨List.nodup_range.sublist hq.1, hq.1.subset, hq.2⟩

theorem quorum_nodup {q : List ℕ} (hq : q ∈ quorums) : q.Nodup :=
  (mem_sublistsLen_participants f (StandardConfig.quorums_eq (f := f) ▸ hq)).1

theorem quorum_valid {q : List ℕ} (hq : q ∈ quorums) : q ⊆ participants :=
  (mem_sublistsLen_participants f (StandardConfig.quorums_eq (f := f) ▸ hq)).2.1

theorem quorum_len {q : List ℕ} (hq : q ∈ quorums) : q.length = 2 * f + 1 :=
  (mem_sublistsLen_participants f (StandardConfig.quorums_eq (f := f) ▸ hq)).2.2

theorem weak_quorum_nodup {wq : List ℕ} (hwq : wq ∈ weakQuorums) : wq.Nodup :=
  (mem_sublistsLen_participants f (StandardConfig.weak_quorums_eq (f := f) ▸ hwq)).1

theorem weak_quorum_valid {wq : List ℕ} (hwq : wq ∈ weakQuorums) : wq ⊆ participants :=
  (mem_sublistsLen_participants f (StandardConfig.weak_quorums_eq (f := f) ▸ hwq)).2.1

theorem weak_quorum_len {wq : List ℕ} (hwq : wq ∈ weakQuorums) : wq.length = f + 1 :=
  (mem_sublistsLen_participants f (StandardConfig.weak_quorums_eq (f := f) ▸ hwq)).2.2

theorem byzantine_quorum_iff (l : List ℕ) :
    l ⊆ participants → l.Nodup → (IsQuorum l ↔ 2 * f + 1 ≤ l.length) := by
  intro hincl hnd
  constructor
  · rintro ⟨q, hq, hsub⟩
    rw [← quorum_len f hq]
    exact (quorum_nodup f hq).length_le_of_subset hsub
  · intro hlen
    rw [StandardConfig.participants_eq (f := f)] at hincl
    obtain ⟨s', hs', hsub⟩ := List.exists_mem_sublistsLen_subset List.nodup_range hnd hlen hincl
    exact ⟨s', StandardConfig.quorums_eq (f := f) ▸ hs', hsub⟩

theorem byzantine_weak_quorum_iff (l : List ℕ) :
    l ⊆ participants → l.Nodup → (IsWeakQuorum l ↔ f + 1 ≤ l.length) := by
  intro hincl hnd
  constructor
  · rintro ⟨wq, hwq, hsub⟩
    rw [← weak_quorum_len f hwq]
    exact (weak_quorum_nodup f hwq).length_le_of_subset hsub
  · intro hlen
    rw [StandardConfig.participants_eq (f := f)] at hincl
    obtain ⟨s', hs', hsub⟩ := List.exists_mem_sublistsLen_subset List.nodup_range hnd hlen hincl
    exact ⟨s', StandardConfig.weak_quorums_eq (f := f) ▸ hs', hsub⟩

/-- A special property of the standard config: if `l1 ++ l2` is a quorum, then either `l1` or
`l2` is a weak quorum. This property is needed by the binary agreement algorithm. -/
theorem quorum_split_weak_quorum (l1 l2 : List ℕ) :
    IsQuorum (l1 ++ l2) → IsWeakQuorum l1 ∨ IsWeakQuorum l2 := by
  rintro ⟨q, hq, hsub⟩
  -- split `q` into the members in `l1` and the others (which are in `l2`)
  have hlen := List.length_eq_length_filter_add (l := q) (· ∈ l1)
  rw [quorum_len f hq] at hlen
  have hweak : ∀ s : List ℕ, s.Sublist q → f + 1 ≤ s.length → IsWeakQuorum s := fun s hs hslen =>
    (byzantine_weak_quorum_iff f s (List.Subset.trans hs.subset (quorum_valid f hq))
      ((quorum_nodup f hq).sublist hs)).2 hslen
  by_cases h1 : f + 1 ≤ (q.filter (· ∈ l1)).length
  · left
    refine is_weak_quorum_superset (hweak _ List.filter_sublist h1) fun x hx => ?_
    simpa using (List.mem_filter.1 hx).2
  · right
    have h2 : f + 1 ≤ (q.filter (fun x => !decide (x ∈ l1))).length := by omega
    refine is_weak_quorum_superset (hweak _ List.filter_sublist h2) fun x hx => ?_
    obtain ⟨hxq, hx1⟩ := List.mem_filter.1 hx
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at hx1
    exact (List.mem_append.1 (hsub hxq)).resolve_left hx1

variable [ConsensusNodeAssump]
  (honest_node_2f_plus_1 : (participants.filter (nodeAssump · = .honest)).length = 2 * f + 1)
include honest_node_2f_plus_1

/-- The number of byzantine nodes is `f`. -/
theorem byzantine_node_f : (participants.filter (nodeAssump · = .byzantine)).length = f := by
  have := List.length_eq_length_filter_add (l := participants) (nodeAssump · = .honest)
  have hfe : participants.filter (fun n => !decide (nodeAssump n = .honest))
      = participants.filter (nodeAssump · = .byzantine) :=
    List.filter_congr fun n _ => by cases nodeAssump n <;> rfl
  rw [hfe, honest_node_2f_plus_1, byzantine_participant_len f] at this
  omega

theorem standard_assump : ConsensusAssump where
  committee_valid _ hq _ hnid := quorum_valid f hq hnid
  committee_weak_valid _ hwq _ hnid := weak_quorum_valid f hwq hnid
  committee_safe q hq := by
    -- at most `f` members of `q` are byzantine, so at least `f + 1` are honest
    have hbyz : (q.filter (nodeAssump · = .byzantine)).length ≤ f := by
      rw [← byzantine_node_f f honest_node_2f_plus_1]
      refine ((quorum_nodup f hq).sublist List.filter_sublist).length_le_of_subset ?_
      intro x hx
      simp only [List.mem_filter] at hx ⊢
      exact ⟨quorum_valid f hq hx.1, hx.2⟩
    have hlen := List.length_eq_length_filter_add (l := q) (nodeAssump · = .honest)
    have hfe : q.filter (fun n => !decide (nodeAssump n = .honest))
        = q.filter (nodeAssump · = .byzantine) :=
      List.filter_congr fun n _ => by cases nodeAssump n <;> rfl
    rw [hfe, quorum_len f hq] at hlen
    have hincl : q.filter (nodeAssump · = .honest) ⊆ List.range (3 * f + 1) :=
      StandardConfig.participants_eq (f := f) ▸
        List.Subset.trans (List.filter_subset_self _) (quorum_valid f hq)
    have hhonest : f + 1 ≤ (q.filter (nodeAssump · = .honest)).length := by omega
    obtain ⟨wq, hwq, hsub⟩ := List.exists_mem_sublistsLen_subset List.nodup_range
      ((quorum_nodup f hq).sublist List.filter_sublist) hhonest hincl
    refine ⟨wq, StandardConfig.weak_quorums_eq (f := f) ▸ hwq,
      List.Subset.trans hsub (List.filter_subset_self _), fun nid hnid => ?_⟩
    simpa using (List.mem_filter.1 (hsub hnid)).2
  committee_live := by
    -- the honest participants form a quorum
    have hnd := (byzantine_participant_nodup f).sublist
      (List.filter_sublist (p := (nodeAssump · = .honest)))
    have hincl : participants.filter (nodeAssump · = .honest) ⊆ List.range (3 * f + 1) :=
      StandardConfig.participants_eq (f := f) ▸ List.filter_subset_self _
    obtain ⟨s', hs', hsub⟩ := List.exists_mem_sublistsLen_subset List.nodup_range hnd
      honest_node_2f_plus_1.ge hincl
    refine ⟨s', StandardConfig.quorums_eq (f := f) ▸ hs', fun nid hnid => ?_⟩
    simpa using (List.mem_filter.1 (hsub hnid)).2
  committee_weak_safe q hq wq hwq := by
    -- a quorum (`2f + 1`) and a weak quorum (`f + 1`) among `3f + 1` participants intersect
    refine List.exists_mem_mem_of_length_lt (quorum_nodup f hq) (weak_quorum_nodup f hwq)
      (quorum_valid f hq) (weak_quorum_valid f hwq) ?_
    rw [byzantine_participant_len f, quorum_len f hq, weak_quorum_len f hwq]
    omega

end Standard

end Byzantine
