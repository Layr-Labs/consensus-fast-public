import ConsensusCandidate.ProposalSelection.Protocol
import Mathlib.Data.Finset.Card

namespace ConsensusCandidate.ProposalSelection

/-- Intersecting two full quorums supplies a blocking set. This uses the full
committee size, and does not assume that the intersection is entirely honest.
Reliable broadcast provides non-equivocation for every sender in it. -/
theorem quorum_intersection_card {f : ℕ} {committee left right : Finset ℕ}
    (hn : committee.card = 3 * f + 1) (hl : left ⊆ committee) (hr : right ⊆ committee)
    (hleft : 2 * f + 1 ≤ left.card) (hright : 2 * f + 1 ≤ right.card) :
    f + 1 ≤ (left ∩ right).card := by
  have hu : (left ∪ right).card ≤ committee.card :=
    Finset.card_le_card (Finset.union_subset hl hr)
  have hcard := Finset.card_union_add_card_inter left right
  omega

/-- A fixed quorum of preferences already fixes the only possible bit of any
later lock certificate. The snapshot must be fixed before a node samples its
round coin. This lemma isolates the fact that prevents a rushing scheduler from
choosing a different lock bit after seeing a sample. -/
theorem lock_bit_of_snapshot {f : ℕ} {committee snapshot certificate : Finset ℕ}
    {preferences : ℕ → Bool} {bit : Bool}
    (hn : committee.card = 3 * f + 1) (hs : snapshot ⊆ committee)
    (hc : certificate ⊆ committee) (hsSize : snapshot.card = 2 * f + 1)
    (hcSize : 2 * f + 1 ≤ certificate.card)
    (hcertificate : ∀ n ∈ certificate, preferences n = bit) :
    bit = decide (f + 1 ≤ (snapshot.filter fun n => preferences n = true).card) := by
  have hi := quorum_intersection_card hn hs hc (Nat.le_of_eq hsSize.symm) hcSize
  have hsupport : f + 1 ≤ (snapshot.filter fun n => preferences n = bit).card := by
    refine hi.trans (Finset.card_le_card ?_)
    intro n hn
    obtain ⟨h₁, h₂⟩ := Finset.mem_inter.1 hn
    exact Finset.mem_filter.2 ⟨h₁, hcertificate n h₂⟩
  cases bit with
  | true => simp [hsupport]
  | false =>
    have hsum := Finset.card_filter_add_card_filter_not (s := snapshot)
      (fun n => preferences n = true)
    have hneg : (snapshot.filter fun n => ¬preferences n = true) =
        snapshot.filter (fun n => preferences n = false) := by
      ext n
      cases preferences n <;> simp_all
    rw [hneg, hsSize] at hsum
    have hminority : ¬f + 1 ≤ (snapshot.filter fun n => preferences n = true).card := by omega
    simp [hminority]

/-- A decision certificate forces the decided bit into a blocking set of final
votes in every other finishing quorum in the same round. -/
theorem decision_forces_blocking_set {f : ℕ} {committee decided observed : Finset ℕ}
    {finalVote : ℕ → Option Bool} {bit : Bool}
    (hn : committee.card = 3 * f + 1) (hd : decided ⊆ committee) (ho : observed ⊆ committee)
    (hdecided : 2 * f + 1 ≤ decided.card) (hobserved : 2 * f + 1 ≤ observed.card)
    (hbit : ∀ sender ∈ decided, finalVote sender = some bit) :
    f + 1 ≤ (observed.filter fun sender => finalVote sender = some bit).card := by
  have h := quorum_intersection_card hn hd ho hdecided hobserved
  refine h.trans (Finset.card_le_card ?_)
  intro sender hs
  obtain ⟨h₁, h₂⟩ := Finset.mem_inter.1 hs
  exact Finset.mem_filter.2 ⟨h₂, hbit sender h₁⟩

/-- A final vote naming a bit is never accepted solely on the sender's claim. -/
theorem eligibleFinalVote_requires_preferences {committee : List ℕ} {f : ℕ} {round : RoundVotes}
    {sender : ℕ} {bit : Bool}
    (h : (sender, some bit) ∈ round.eligibleFinalVotes committee f) :
    hasQuorum f (voters committee (round.eligiblePreferences committee f) (· == bit)) = true := by
  exact (List.mem_filter.1 h).2

/-- The two bit counts exhaust the senders that have a recorded bit. -/
theorem binary_voters_partition (committee : List ℕ) (messages : List (ℕ × Bool)) :
    (voters committee messages (· == false)).length +
      (voters committee messages (· == true)).length =
        (voters committee messages fun _ => true).length := by
  induction committee with
  | nil => rfl
  | cons sender rest ih =>
    cases h : messages.lookup sender with
    | none => simpa [voters, h] using ih
    | some bit =>
      cases bit <;> simp [voters, h] at ih ⊢ <;> omega

/-- After a quorum of estimates is recorded, the preference phase can advance
without waiting for any further messages. -/
theorem estimate_quorum_emits_preference {committee : List ℕ} {f : ℕ} {round : RoundVotes}
    (h : hasQuorum f (voters committee round.estimates fun _ => true) = true) :
    ∃ bit, roundAction committee f .collectEstimates round = .broadcast .preference (some bit) := by
  cases hfalse : round.supports committee f false with
  | true => exact ⟨false, by simp [roundAction, h, hfalse]⟩
  | false =>
    have hsize := of_decide_eq_true h
    have hsmall : ¬f + 1 ≤ (voters committee round.estimates (· == false)).length := by
      simpa [RoundVotes.supports, hasBlockingSet] using hfalse
    have hpart := binary_voters_partition committee round.estimates
    have htrue : round.supports committee f true = true := by
      unfold RoundVotes.supports hasBlockingSet
      apply decide_eq_true
      omega
    exact ⟨true, by simp [roundAction, h, hfalse, htrue]⟩

/-- Selection requires a complete vector of binary verdicts and delivery of
the winning proposal. -/
theorem selected_evidence [ConsensusInputConfig] {committee : List ℕ} {s : Node} {v : ConsensusVal}
    (h : s.selected committee = some v) :
    ∃ decisions winner, committee.mapM s.decisionFor = some decisions ∧
      decisions.find? Prod.snd = some winner ∧ s.proposals.lookup winner.1 = some v := by
  unfold Node.selected at h
  obtain ⟨decisions, hdecisions, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨winner, hwinner, h⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨decisions, winner, hdecisions, hwinner, h⟩

/-- Returning a selected proposal additionally requires local validation. -/
theorem result_selected [ConsensusInputConfig] {committee : List ℕ} {s : Node} {v : ConsensusVal}
    (h : s.result committee = some v) : s.selected committee = some v ∧ v ∈ s.validVotes := by
  obtain ⟨choice, valid⟩ := Option.filter_eq_some_iff.1 h
  exact ⟨choice, of_decide_eq_true valid⟩

theorem result_evidence [ConsensusInputConfig] {committee : List ℕ} {s : Node} {v : ConsensusVal}
    (h : s.result committee = some v) :
    ∃ decisions winner, committee.mapM s.decisionFor = some decisions ∧
      decisions.find? Prod.snd = some winner ∧ s.proposals.lookup winner.1 = some v ∧
      v ∈ s.validVotes := by
  obtain ⟨choice, valid⟩ := result_selected h
  obtain ⟨decisions, winner, hd, hw, hp⟩ := selected_evidence choice
  exact ⟨decisions, winner, hd, hw, hp, valid⟩

/-- Successful traversals agree if each element agrees whenever both computations
have an outcome. This lets an incomplete local decision vector coexist with a
complete vector, while excluding disagreement between complete vectors. -/
private theorem mapM_agree_on_success {α β : Type} {inputs : List α} {left right : α → Option β}
    {l r : List β}
    (agree : ∀ x ∈ inputs, ∀ u v, left x = some u → right x = some v → u = v)
    (hl : inputs.mapM left = some l) (hr : inputs.mapM right = some r) : l = r := by
  induction inputs generalizing l r with
  | nil => simp at hl hr; exact hl.trans hr.symm
  | cons head tail ih =>
    rw [List.mapM_cons] at hl hr
    obtain ⟨u, hu, hl⟩ := Option.bind_eq_some_iff.1 hl
    obtain ⟨v, hv, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨us, hus, hl⟩ := Option.bind_eq_some_iff.1 hl
    obtain ⟨vs, hvs, hr⟩ := Option.bind_eq_some_iff.1 hr
    have hhead := agree head (by simp) u v hu hv
    have htail := ih (fun x hx => agree x (by simp [hx])) hus hvs
    cases hl
    cases hr
    rw [hhead, htail]

/-- The proposal-selection layer preserves agreement from binary decision consistency
and reliable-broadcast consistency. Those are separate obligations of the lower layer. -/
theorem selected_agreement_of_consistency [ConsensusInputConfig] {committee : List ℕ}
    {left right : Node} {v w : ConsensusVal}
    (hbinary : ∀ owner ∈ committee, ∀ u v, left.decisionFor owner = some u →
      right.decisionFor owner = some v → u = v)
    (hbroadcast : ∀ owner x y, left.proposals.lookup owner = some x →
      right.proposals.lookup owner = some y → x = y)
    (hl : left.selected committee = some v) (hr : right.selected committee = some w) : v = w := by
  obtain ⟨l, i, hl, hi, hp⟩ := selected_evidence hl
  obtain ⟨r, j, hr, hj, hq⟩ := selected_evidence hr
  have hvec := mapM_agree_on_success hbinary hl hr
  rw [hvec, hj] at hi
  cases hi
  exact hbroadcast _ _ _ hp hq

private theorem lookup_pair_mem {α : Type} {messages : List (ℕ × α)} {n : ℕ} {value : α}
    (h : messages.lookup n = some value) : (n, value) ∈ messages := by
  obtain ⟨before, after, heq, _⟩ := List.lookup_eq_some_iff.1 h
  simp [heq]

/-- If two views agree on the content of each delivered preference instance,
then any eligible positive final votes in those views have the same bit. -/
theorem eligible_final_bits_agree {f : ℕ} {committee : List ℕ} {left right : RoundVotes}
    {sender recipient : ℕ} {a b : Bool}
    (hn : committee.length = 3 * f + 1) (hnd : committee.Nodup)
    (consistent : ∀ n x y, (n, x) ∈ left.preferences → (n, y) ∈ right.preferences → x = y)
    (ha : (sender, some a) ∈ left.eligibleFinalVotes committee f)
    (hb : (recipient, some b) ∈ right.eligibleFinalVotes committee f) : a = b := by
  let pl := left.eligiblePreferences committee f
  let pr := right.eligiblePreferences committee f
  let al := voters committee pl (· == a)
  let ar := voters committee pr (· == b)
  have hal : 2 * f + 1 ≤ al.length := of_decide_eq_true (eligibleFinalVote_requires_preferences ha)
  have har : 2 * f + 1 ≤ ar.length := of_decide_eq_true (eligibleFinalVote_requires_preferences hb)
  have hcl : al.toFinset ⊆ committee.toFinset := by
    intro n h
    exact List.mem_toFinset.2 (mem_voters_iff.1 (List.mem_toFinset.1 h)).1
  have hcr : ar.toFinset ⊆ committee.toFinset := by
    intro n h
    exact List.mem_toFinset.2 (mem_voters_iff.1 (List.mem_toFinset.1 h)).1
  have hinter := quorum_intersection_card
    ((List.toFinset_card_of_nodup hnd).trans hn) hcl hcr
    (by rwa [List.toFinset_card_of_nodup (voters_nodup _ _ _ hnd)])
    (by rwa [List.toFinset_card_of_nodup (voters_nodup _ _ _ hnd)])
  have hnonempty : (al.toFinset ∩ ar.toFinset).Nonempty :=
    Finset.card_pos.1 (by omega)
  obtain ⟨n, h⟩ := hnonempty
  obtain ⟨h₁, h₂⟩ := Finset.mem_inter.1 h
  obtain ⟨_, x, hx, hxa⟩ := mem_voters_iff.1 (List.mem_toFinset.1 h₁)
  obtain ⟨_, y, hy, hyb⟩ := mem_voters_iff.1 (List.mem_toFinset.1 h₂)
  have hxl : (n, x) ∈ left.preferences := (List.mem_filter.1 (lookup_pair_mem hx)).1
  have hyr : (n, y) ∈ right.preferences := (List.mem_filter.1 (lookup_pair_mem hy)).1
  exact (beq_iff_eq.1 hxa).symm.trans ((consistent n x y hxl hyr).trans (beq_iff_eq.1 hyb))

private theorem voters_subset_committee {α : Type} {committee : List ℕ} {messages : List (ℕ × α)}
    {p : α → Bool} : (voters committee messages p).toFinset ⊆ committee.toFinset := by
  intro n hn
  exact List.mem_toFinset.2 (mem_voters_iff.1 (List.mem_toFinset.1 hn)).1

private theorem finish_action_carries {committee : List ℕ} {f : ℕ}
    {finals : List (ℕ × Option Bool)} {bit : Bool}
    (hquorum : hasQuorum f (voters committee finals fun _ => true) = true)
    (hbit : f + 1 ≤ (voters committee finals (· == some bit)).length)
    (hother : (voters committee finals (· == some (!bit))) = []) :
    finishAction committee f finals = .decide bit ∨ finishAction committee f finals = .adopt bit := by
  have hsize : 2 * f + 1 ≤ (voters committee finals fun _ => true).length :=
    of_decide_eq_true hquorum
  by_cases hstrong : 2 * f + 1 ≤ (voters committee finals (· == some bit)).length
  · left
    cases bit <;> simp at hother <;> simp [finishAction, hasQuorum, hsize, hstrong, hother]
  · right
    cases bit <;> simp at hother <;>
      simp [finishAction, hasQuorum, hasBlockingSet, hsize, hstrong, hbit, hother]

/-- When a node has a quorum for a decision, any other node that can finish the
same round either decides or carries that bit. The two view-consistency hypotheses
are the reliable-broadcast obligations for the preference and final-vote phases. -/
theorem decision_forces_round_transition {committee : List ℕ} {f : ℕ} {left right : RoundVotes}
    {bit : Bool} (hn : committee.length = 3 * f + 1) (hnd : committee.Nodup)
    (prefConsistent : ∀ n x y, (n, x) ∈ left.preferences → (n, y) ∈ right.preferences → x = y)
    (finalConsistent : ∀ n x y, (n, x) ∈ left.finalVotes → (n, y) ∈ right.finalVotes → x = y)
    (hdecision : hasQuorum f (voters committee (left.eligibleFinalVotes committee f)
      (· == some bit)) = true)
    (hfinish : hasQuorum f (voters committee (right.eligibleFinalVotes committee f) fun _ => true)
      = true) :
    roundAction committee f .collectFinalVotes right = .decide bit ∨
      roundAction committee f .collectFinalVotes right = .adopt bit := by
  let lf := left.eligibleFinalVotes committee f
  let rf := right.eligibleFinalVotes committee f
  let certified := voters committee lf (· == some bit)
  let observed := voters committee rf (fun _ => true)
  let carrying := voters committee rf (· == some bit)
  have hcert : 2 * f + 1 ≤ certified.length := of_decide_eq_true hdecision
  have hobs : 2 * f + 1 ≤ observed.length := of_decide_eq_true hfinish
  have hi := quorum_intersection_card ((List.toFinset_card_of_nodup hnd).trans hn)
    (voters_subset_committee (messages := lf) (p := (· == some bit)))
    (voters_subset_committee (messages := rf) (p := fun _ => true))
    (by rwa [List.toFinset_card_of_nodup (voters_nodup _ _ _ hnd)])
    (by rwa [List.toFinset_card_of_nodup (voters_nodup _ _ _ hnd)])
  have hsubset : certified.toFinset ∩ observed.toFinset ⊆ carrying.toFinset := by
    intro n hn
    obtain ⟨hc, ho⟩ := Finset.mem_inter.1 hn
    obtain ⟨_, cv, hcv, hcbit⟩ := mem_voters_iff.1 (List.mem_toFinset.1 hc)
    obtain ⟨hcmt, ov, hov, _⟩ := mem_voters_iff.1 (List.mem_toFinset.1 ho)
    have hlraw := (List.mem_filter.1 (lookup_pair_mem hcv)).1
    have hrraw := (List.mem_filter.1 (lookup_pair_mem hov)).1
    have hbits := (finalConsistent _ _ _ hlraw hrraw).symm.trans (beq_iff_eq.1 hcbit)
    exact List.mem_toFinset.2 (mem_voters_iff.2 ⟨hcmt, ov, hov, beq_iff_eq.2 hbits⟩)
  have hcarry := hi.trans (Finset.card_le_card hsubset)
  rw [List.toFinset_card_of_nodup (voters_nodup _ _ _ hnd)] at hcarry
  have hother : voters committee rf (· == some (!bit)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.2
    intro n hmember
    obtain ⟨_, rv, hr, hrbit⟩ := mem_voters_iff.1 hmember
    have hrfinal := lookup_pair_mem hr
    rw [beq_iff_eq.1 hrbit] at hrfinal
    obtain ⟨sender, hs⟩ := List.length_pos_iff_exists_mem.1 (by omega : 0 < certified.length)
    obtain ⟨_, lv, hl, hlbit⟩ := mem_voters_iff.1 hs
    have hlfinal := lookup_pair_mem hl
    rw [beq_iff_eq.1 hlbit] at hlfinal
    have hbits := eligible_final_bits_agree hn hnd prefConsistent hlfinal hrfinal
    cases bit <;> cases hbits
  exact finish_action_carries hfinish hcarry hother

/-- No participant initiates a negative instance before learning a positive result. -/
theorem initial_false_requires_acceptance [ConsensusInputConfig] {s : Node} {owner : ℕ}
    (h : s.initialEstimate owner = some false) : s.hasAccepted = true := by
  unfold Node.initialEstimate at h
  split at h
  · cases h
  · split at h
    · assumption
    · cases h

/-- A local decision survives later rounds, including the last round serviced
by a node that is helping peers reach a result. -/
theorem close_round_preserves_decision [ConsensusInputConfig] {s : Node} {owner : ℕ}
    {i : BinaryInstance} {verdict : ℕ × Bool} (next decided : Bool)
    (h : i.decision = some verdict) :
    ((s.closeRound owner i next decided).instances.lookup owner).bind BinaryInstance.decision =
      some verdict := by
  by_cases stopped : verdict.1 < i.round <;> cases decided <;>
    simp [Node.closeRound, Node.putInstance, Node.emit, h, stopped]

end ConsensusCandidate.ProposalSelection
