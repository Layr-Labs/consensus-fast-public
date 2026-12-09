import ConsensusCandidate.ProposalSelection.Refinement
import Consensus.Support.NetworkFairness

namespace ConsensusCandidate.ProposalSelection

open Semantics Byzantine

variable [ConsensusInputConfig] [ConsensusValSerial] [ConsensusParticipant] [ConsensusCommittee]
  [ConsensusNodeAssump] [ConsensusAssump] [AsksConfig]

private abbrev Net (f : ℕ) := (withReliableBroadcast f).withBracha

def Ready (f : ℕ) (st : (Net f).State) (n : ℕ) : Prop :=
  ∃ v, (Net f).tryReturn n ((Net f).node st n) = some v

def Returned (f : ℕ) (st : (Net f).State) (n : ℕ) : Prop :=
  ((Net f).node st n).1.hasReturned = true

theorem link_returned {f : ℕ} [StandardConfig f] {s : (Net f).State} {sM : MvaState}
    (h : (networkRefinement f).refine s sM) (n : ℕ) (hn : n ∈ participants) (hh : nodeIsByz n = false) :
    Returned f s n ↔ n ∈ sM.returns := by
  obtain ⟨t, _, hsim, hlink⟩ := h
  unfold Returned
  rw [hsim.node]
  exact hlink.returned n ⟨hn, hh⟩

theorem link_input {f : ℕ} [StandardConfig f] {s : (Net f).State} {sM : MvaState}
    (h : (networkRefinement f).refine s sM) (n : ℕ) (v : ConsensusVal)
    (hn : n ∈ participants) (hh : nodeIsByz n = false) :
    (((Net f).node s n).1.ownProposal = some v ↔ (n, v) ∈ sM.proposals) ∧
      (v ∈ ((Net f).node s n).1.validVotes ↔ (n, v) ∈ sM.validVotes) := by
  obtain ⟨t, _, hsim, hlink⟩ := h
  rw [hsim.node]
  exact ⟨hlink.proposed n v ⟨hn, hh⟩, hlink.validVotes n v ⟨hn, hh⟩⟩

private theorem returned_mono {f : ℕ} [StandardConfig f] {s s' : (Net f).State}
    (hs : (Net f).sem.ValidState s) (hr : (Net f).sem.Reachable s s')
    (n : ℕ) (hn : n ∈ participants) (hh : nodeIsByz n = false) :
    Returned f s n → Returned f s' n := by
  intro hout
  let R := networkRefinement f
  obtain ⟨u, hu, hsU⟩ := R.state_exists s hs
  obtain ⟨v, huv, hsV⟩ := R.reach_sim hs hu hsU hr
  exact (link_returned hsV n hn hh).2 (mva_return_mono huv ((link_returned hsU n hn hh).1 hout))

theorem fair_poll_return {f : ℕ} [StandardConfig f] {m : ℕ → List (Dist (Net f).State)}
    {bigStep smallStep : ℕ} (fair : FairNetworkTrace (Net f) m bigStep smallStep) :
    BoundedEventual m (fun s s' =>
      (∀ t, (Net f).sem.Reachable s t → ∀ n, n ∈ participants → nodeIsByz n = false → Ready f t n) →
      ∀ n, n ∈ participants → nodeIsByz n = false → Returned f s' n) smallStep := by
  have poll : BoundedEventual m (fun s s' => ∀ n, n ∈ participants ∧ nodeIsByz n = false →
      s.tryReturnCountOf n < s'.tryReturnCountOf n) smallStep :=
    bounded_eventual_forall_with_cond.1 (fun n hn => fair.progress .tryReturn n hn.1 hn.2)
  refine bounded_eventual_imp fair.sgt ?_ poll
  intro s s' hs hr hcount ready n hn hh
  obtain ⟨t, ht, h⟩ := (Net f).exists_return_of_lt hr (hcount n ⟨hn, hh⟩)
  obtain ⟨v, hv⟩ := ready t ht n hn hh
  rcases h with ⟨_, hpost⟩ | ⟨hnone, _⟩
  · refine returned_mono (.step (valid_reach_valid hs ht) (.return hn hh hv)) hpost n hn hh ?_
    unfold Returned
    rw [MvaImpl.node_doReturn, if_pos rfl]
    rfl
  · rw [hnone] at hv
    cases hv

end ConsensusCandidate.ProposalSelection
