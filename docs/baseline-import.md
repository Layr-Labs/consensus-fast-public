# Das baseline and fixed contract

The research source is Das, Duan, Liu, Momose, Ren, and Shoup,
*Asynchronous Consensus without Trusted Setup or Public-Key Cryptography*,
Cryptology ePrint 2024/677 (revision 2024-06-30), ACM CCS 2024,
DOI `10.1145/3658644.3670327`. The current challenge is the certified one-shot MVA
component under its frozen model; it does not implement or score the full ACS task
of the paper.

The starter and its proof development derive from
`CharlieQiu2017/async_lean`, branch `das-port`, revision
`5048ccab8a8914f4761a75a2a08fe76076e672da`. Lean is pinned to 4.35.0 and
Mathlib to `56a005855ea17e0b0958f73ec801ae140b0a1679`, with its transitive pins.
[BASELINE_IMPORT.json](../BASELINE_IMPORT.json) records upstream paths, hashes,
split ranges, and local transformations. The executable simulator and extractor
derive from Chunjiang Che's `ChunjiangChe/BFT_simulator` at revision
`b19354b88aaeada65bcbf0008aefb88e58be796f`; [UPSTREAM.json](../simulator/UPSTREAM.json)
records the retained upstream files and their hashes.

The editable starter lives in `submission/`. The immutable reference is bundled
at `baseline/submission/` and content-addressed by [BASELINE.json](../BASELINE.json),
which also records its measured receipt. The supplied formalization, executable
source, and fixed certificate define the challenge behavior. Upstream attribution
is not a claim that the whole execution pipeline is an exact paper reimplementation
or that it proves concrete cryptographic security.

## Fixed requirements

`Consensus.Certificate protocol` quantifies over public parameters and every
admissible static assignment of faults. It requires a single MVA refinement witness,
agreement, validity, and termination for the submitted protocol.

- There are `3f + 1` participants (`0` through `3f`), exactly `2f + 1` honest and
  exactly `f` Byzantine-designated. Faulty identities are arbitrary. Designated
  Byzantine processes may behave honestly; the proof is not a generalization to
  every honest classification of size at least `2f + 1`.
- A quorum contains `2f + 1` distinct participants; a weak quorum contains `f + 1`.
  ASKS reconstruction quorums must be weak quorums, and every full quorum must
  suffice for reconstruction. Public random range `asksIntMax` is at least two.
- `Submission` receives public parameters only. The adversarial assignment is
  quantified by the certificate and is not an input to protocol handlers.
- Agreement compares honest outputs across reachable states, including different
  points in an execution. Validity requires the returned value to have been proposed
  by some participant and validated by its returning honest node; with `f ≥ 1` the
  proposer may be Byzantine ([what validity guarantees](#what-validity-guarantees)).
  This does not assert honest origin of the proposal, unanimity validity, ACS
  cardinality, or streaming progress.
- Termination uses the upstream finite rational distribution and segmented-trace
  semantics. For every positive rational error tolerance `ε`, there is a finite
  horizon with return probability at least `1 - ε` after all honest proposals. The
  horizon is chosen after the execution and `ε`
  ([order of the quantifiers](#order-of-the-liveness-quantifiers)). The requirement
  contains no Das-specific rate or delay formula.

The liveness premises are `FairNetworkTrace`, a related MVA trace, and bounded
`ValidationSpread`. Fairness requires honest action counters to advance, honest
messages and qualifying deals to be delivered, eligible hash calls to complete, and
the total number of Byzantine hash requests to stay at most `2^128` at every point.
CRH digests can be fixed only for explicitly requested strings.
Validation spread requires every value proposed or validated by an honest node to
become validated by every honest node. Its delay and the fairness bounds are in
**logical segmented-trace steps**, with arbitrary positive sizes; they are not
network deadlines or latency in seconds. We retain these upstream premises, rather
than claim liveness for every arbitrary fair wall-clock schedule. A measure-theoretic
infinite-execution correspondence remains separate from this finite-horizon contract.

### What validity guarantees

`Validity` ([Safety.lean](../Consensus/Requirements/Safety.lean)) asks two things of
a value `v` that an honest node `n` returns: some participant proposed `v`, and `n`
validated `v`, that is, `(n, v)` is among the valid votes of the abstract MVA state.
Validation is an input from the environment: the contract fixes no predicate for
it, and the protocol does not decide which values a node validates or when. The
benchmark calls the second part external validity.

MVA lets a Byzantine-designated participant propose any value at any time
(`byzPropose` in [MVA.lean](../Consensus/Spec/MVA.lean)); an honest one proposes at
most once. Hence:

- With `f ≥ 1`, the first part adds nothing to the second. A value that only a
  Byzantine node proposed, or that no node proposed in the implementation, may be
  returned if the returning node validated it. Neither honest origin nor unanimity
  validity follows: when every honest node proposes the same value, another
  validated value may still be returned.
- With `f = 0`, the only participant, node `0`, is honest, so a returned value is
  its own proposal, validated by itself. This does not extend to `f ≥ 1`.

Scoring checks what the certificate guarantees for `f ≥ 1`: an execution counts with
agreement and external validity, that is, the committing node held a valid vote for
the decided value (`simulator/evaluate.py`). The engine's `validity` flag, that the
value equals some node's input, is recorded and not required. Every scenario of the
MVP profile has `f = 2`, and the input of a faulty node is a
valid vote (`faulty_inputs = valid`), so deciding it is compliant.

### Order of the liveness quantifiers

[`Termination`](../Consensus/Requirements/Liveness.lean) reads, in this order: for
every implementation trace `m` with fairness bounds `bigStep` and `smallStep`
(`FairNetworkTrace`), every MVA trace related to it, every bound `voteDelay` of
`ValidationSpread` and every rational `ε > 0`, there is a horizon `t` such that,
from every point of the trace at which all honest nodes have proposed, all honest
nodes have returned `t` steps later with probability at least `1 - ε`, relative to
the probability of that point.

- The horizon is chosen last. It may depend on the trace, and through it on the
  scheduler and on what the Byzantine nodes do, on the fairness bounds, on
  `voteDelay` and on `ε`. The theorem gives no bound that is uniform over
  executions or adversaries, no rate at which `t` grows as `ε` shrinks, and no
  expected latency.
- `t`, `bigStep`, `smallStep` and `voteDelay` count logical steps of the segmented
  trace. Simulated time (the benchmark's propagation delay, bandwidth and costs, in
  nanoseconds) does not occur in the contract, and no conversion between steps and
  nanoseconds is assumed. The theorem bounds no simulated latency that is scored,
  and a finite simulated run neither proves nor refutes it.

## Ownership and split

| Frozen organizer source | Meaning |
| --- | --- |
| `Consensus/Parameters.lean` | Public parameters, random-range and quorum conditions, exact fault counts |
| `Consensus/Model/`, `Consensus/Crypto/` | Network, adversary, probability, traces, serialization, ASKS and CRH |
| `Consensus/Protocol/Interface.lean` | Generic node handlers and their fixed operational semantics |
| `Consensus/Spec/MVA.lean`, `Spec/Refinement.lean` | Abstract histories and required action/return correspondence |
| `Consensus/Requirements/` | Agreement, validity, fairness, validation propagation, termination |
| `Consensus/Support/` | Generic mathematical, safety, trace-lifting, and scheduler proofs |
| `Consensus/Statements.lean` | Certificate with fixed parameter and adversary quantifiers |
| `Consensus/Verifier/Audit.lean`, `verifier/Challenge.lean.in` | Exact declaration and axiom checks |

Das, DasRound, Bracha RBC, index cover-gather, TRO, their intermediate specifications,
and their proofs live under `submission/ConsensusCandidate/`. Participants can
replace these modules while satisfying the same certificate. `Specs/DasProtocol.lean`
defines the assembled implementation; `Specs/DasLink.lean` proves its refinement.
`Liveness/Termination.lean` derives the generic termination obligation from upstream's
geometric success bound. `Proofs.lean` assembles the certificate; `Solution.lean`
exports the fixed entry points. Frozen modules import no candidate modules.

Upstream `MVA.lean`, `NetworkFairness.lean`, `DasLink.lean`, and
`DasLivenessLink.lean` were split along these boundaries. Declaration names are
preserved except for the generic `Consensus.ValidationSpread` (upstream
`Das.MvaSpreadM`). Generic serialization was extracted from Das. The supporting
trace lift permits a specified initial abstract state. The scheduler accepts
reachable seeds with no pending hash calls and no prior Byzantine hash requests,
and its proof preserves this invariant. This supplies an input-ready witness for
the frozen fairness contract; arbitrary admitted fair traces may contain up to
`2^128` Byzantine calls. The formalization's round-activation propagation,
previous-round adoption, and committed-return guards support the liveness proof.
A standalone simulator wrapper is not a substitute for this certificate.

## Checking a candidate

Run the supported isolated commands after setup:

```bash
bash scripts/setup.sh
export PATH="$HOME/.elan/bin:$PATH"
python3 scripts/run.py --mode dev
```

For proof verification and extraction alone, use `bash verifier/check.sh` with a
fresh work directory. See [submissions you did not write](submitting.md#submissions-you-did-not-write)
for handling candidate source safely, and [grader requirements](grader.md) for
the exact declaration, axiom, identity, source, and executable audits.

The allowed transitive proof axioms are `propext`, `Quot.sound`, and
`Classical.choice`. No admission or extra axiom is accepted. Kernel acceptance,
executable-subset acceptance, and compliant simulation are separate conditions;
a score requires all three. The proof and benchmark do not establish concrete
post-quantum security or a refinement theorem for the compiler and simulator.
