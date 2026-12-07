import Consensus.Model.ConfigBenign
import Consensus.Support.Combinatorics
import Mathlib.Tactic.Linarith

/-!
# The standard `2f+1` configuration for benign consensus

Port of `specs/ConfigBenignStandard.v`.

There are `2f+1` participants `0, …, 2f`, and the quorums are all the sets of `f+1` participants.

In Rocq, the section-local instances `standard_participant f` and `standard_committee f` are
plugged into later developments via `Context (participant := standard_participant f) ...`.
In Lean, we provide the concrete instances `standardParticipant f` and `standardCommittee f`, and
the class `StandardConfig f`, which states that the ambient instances are the standard ones.
All lemmas are stated for arbitrary instances satisfying `StandardConfig f`.
-/

namespace Benign

/-- The standard `2f+1` participants. -/
@[instance_reducible] def standardParticipant (f : ℕ) : ConsensusParticipant :=
  ⟨List.range (2 * f + 1)⟩

/-- The standard committee: all sets of `f+1` participants. -/
@[instance_reducible] def standardCommittee (f : ℕ) : ConsensusCommittee :=
  ⟨(List.range (2 * f + 1)).sublistsLen (f + 1)⟩

/-- The ambient participants and committee are the standard ones. -/
class StandardConfig (f : ℕ) [ConsensusParticipant] [ConsensusCommittee] : Prop where
  participants_eq : participants = List.range (2 * f + 1)
  quorums_eq : quorums = (List.range (2 * f + 1)).sublistsLen (f + 1)

instance (f : ℕ) : @StandardConfig f (standardParticipant f) (standardCommittee f) :=
  @StandardConfig.mk f (standardParticipant f) (standardCommittee f) rfl rfl

section Standard

variable (f : ℕ) [ConsensusParticipant] [ConsensusCommittee] [hstd : StandardConfig f]
include hstd

theorem benign_participant_nodup : participants.Nodup := by
  rw [StandardConfig.participants_eq (f := f)]
  exact List.nodup_range

theorem benign_participant_len : participants.length = 2 * f + 1 := by
  simp [StandardConfig.participants_eq (f := f)]

theorem quorum_nodup {q : List ℕ} (hq : q ∈ quorums) : q.Nodup := by
  rw [StandardConfig.quorums_eq (f := f), List.mem_sublistsLen] at hq
  exact List.nodup_range.sublist hq.1

theorem quorum_len {q : List ℕ} (hq : q ∈ quorums) : q.length = f + 1 := by
  rw [StandardConfig.quorums_eq (f := f), List.mem_sublistsLen] at hq
  exact hq.2

theorem quorum_valid {q : List ℕ} (hq : q ∈ quorums) : q ⊆ participants := by
  rw [StandardConfig.quorums_eq (f := f), List.mem_sublistsLen] at hq
  rw [StandardConfig.participants_eq (f := f)]
  exact hq.1.subset

theorem benign_quorum_iff (l : List ℕ) :
    l ⊆ participants → l.Nodup → (IsQuorum l ↔ f + 1 ≤ l.length) := by
  intro hincl hnd
  constructor
  · rintro ⟨q, hq, hsub⟩
    rw [← quorum_len f hq]
    exact (quorum_nodup f hq).length_le_of_subset hsub
  · intro hlen
    rw [StandardConfig.participants_eq (f := f)] at hincl
    obtain ⟨s', hs', hsub⟩ := List.exists_mem_sublistsLen_subset List.nodup_range hnd hlen hincl
    exact ⟨s', StandardConfig.quorums_eq (f := f) ▸ hs', hsub⟩

theorem benign_common_core (S : List (List ℕ)) (hnd : ∀ s ∈ S, s.Nodup)
    (hincl : ∀ s ∈ S, s ⊆ participants) (hlen : ∀ s ∈ S, f + 1 ≤ s.length)
    (hS1 : f + 1 ≤ S.length) (hS2 : S.length ≤ 2 * f + 1) :
    ∃ x, ∃ S' : List (List ℕ), S.length - f ≤ S'.length ∧ S'.Sublist S ∧ ∀ s ∈ S', x ∈ s := by
  -- `S` has `f + 1 + k` elements, with `k ≤ f`
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hS1
  -- the total size of `S` is at least `(f + 1 + k) * (f + 1)`
  have hsum : S.length * (f + 1) ≤ (S.map List.length).sum := by
    simpa using List.length_nsmul_le_sum (S.map List.length) (f + 1) (by simpa using hlen)
  obtain ⟨x, S', hS', hsub, hx⟩ := List.extended_pigeonhole participants S k hnd hincl (by
    rw [benign_participant_len f]
    rw [hk] at hsum hS2
    nlinarith)
  exact ⟨x, S', by omega, hsub, hx⟩

variable [ConsensusNodeAssump]
  (normal_node_f_plus_1 : (participants.filter (nodeAssump · = .normal)).length = f + 1)
include normal_node_f_plus_1

theorem faulty_node_f : (participants.filter (nodeAssump · = .faulty)).length = f := by
  have := List.length_eq_length_filter_add (l := participants) (nodeAssump · = .normal)
  have hfe : participants.filter (fun n => !decide (nodeAssump n = .normal))
      = participants.filter (nodeAssump · = .faulty) :=
    List.filter_congr fun n _ => by cases nodeAssump n <;> rfl
  rw [hfe, normal_node_f_plus_1, benign_participant_len f] at this
  omega

theorem standard_assump : ConsensusAssump where
  committee_valid _ hq _ hnid := quorum_valid f hq hnid
  committee_safe q hq := by
    -- a quorum has `f + 1` members, but there are only `f` faulty nodes
    by_contra hcon
    push Not at hcon
    have hsub : q ⊆ participants.filter (nodeAssump · = .faulty) := by
      intro x hx
      have := hcon x hx
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨quorum_valid f hq hx, by cases h : nodeAssump x <;> simp_all⟩
    have := (quorum_nodup f hq).length_le_of_subset hsub
    rw [faulty_node_f f normal_node_f_plus_1, quorum_len f hq] at this
    omega
  committee_live := by
    -- the normal participants form a quorum
    have hnd := (benign_participant_nodup f).sublist
      (List.filter_sublist (p := (nodeAssump · = .normal)))
    have hincl : participants.filter (nodeAssump · = .normal) ⊆ List.range (2 * f + 1) :=
      StandardConfig.participants_eq (f := f) ▸ List.filter_subset_self _
    obtain ⟨s', hs', hsub⟩ := List.exists_mem_sublistsLen_subset List.nodup_range hnd
      normal_node_f_plus_1.ge hincl
    refine ⟨s', StandardConfig.quorums_eq (f := f) ▸ hs', fun nid hnid => ?_⟩
    simpa using (List.mem_filter.1 (hsub hnid)).2
  committee_overlap q hq q' hq' := by
    -- two quorums of `f + 1` members among `2f + 1` participants intersect
    refine List.exists_mem_mem_of_length_lt (quorum_nodup f hq) (quorum_nodup f hq')
      (quorum_valid f hq) (quorum_valid f hq') ?_
    rw [benign_participant_len f, quorum_len f hq, quorum_len f hq']
    omega

end Standard

end Benign
