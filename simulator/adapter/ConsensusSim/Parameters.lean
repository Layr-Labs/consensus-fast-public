import Consensus.Parameters

/-! Public byte-string parameters for the fixed simulator ABI. -/
namespace ConsensusSim
open Byzantine

instance valueConfig : ConsensusInputConfig := ⟨ByteString, inferInstance⟩

def asksConfig (f m : ℕ) (hm : 2 ≤ m) : AsksConfig :=
  letI := standardCommittee f
  { asksIntMax := m
    asksIntMax_pos := by omega
    IsReconsQuorum := IsWeakQuorum
    isReconsQuorum_superset := is_weak_quorum_superset }

theorem quorumWeak (f : ℕ) (q : List ℕ) :
    @IsQuorum (standardCommittee f) q → @IsWeakQuorum (standardCommittee f) q := by
  letI := standardParticipant f
  letI := standardCommittee f
  rintro ⟨s, hs, hsub⟩
  apply is_weak_quorum_superset (voters := s) _ hsub
  apply (byzantine_weak_quorum_iff f s (quorum_valid f hs) (quorum_nodup f hs)).2
  rw [quorum_len f hs]
  omega

def parameters (f m : ℕ) (hm : 2 ≤ m) : Consensus.Parameters where
  f := f
  input := valueConfig
  serialization := ⟨id, some, fun _ => rfl⟩
  asks := asksConfig f m hm
  randomRange := hm
  reconstructionWeak := fun _ h => h
  quorumReconstruction := quorumWeak f

def validConfiguration (n q w m : ℕ) : Bool :=
  let f := (n - 1) / 3
  decide (n = 3 * f + 1 ∧ q = 2 * f + 1 ∧ w = f + 1 ∧ 2 ≤ m)

example : validConfiguration 4 3 2 4294967296 = true := by decide
example : validConfiguration 7 5 3 4294967296 = true := by decide
example : validConfiguration 10 7 4 4294967296 = true := by decide
example : validConfiguration 5 3 2 2 = false := by decide
example : validConfiguration 4 3 2 1 = false := by decide
end ConsensusSim
