# Competition rules

## Goal and current scope

**Make secret-sharing-based asynchronous consensus faster.** Design a protocol in
the challenge's setup-free ideal-primitive model, prove its safety and probabilistic
termination in Lean, and minimize simulated time from input availability until all
honest participants reach a common valid decision.

The current `consensus-fast` MVP has one track, `full`: **one-shot
multi-valued agreement selecting one proposed value**. Scoring uses the accepted,
fixed `consensus-fast-dev-v5` profile. ACS cardinality, multi-input output lists,
streaming, and transaction-throughput targets are outside this version.

These are the participant rules. The frozen Lean definitions in `Consensus/`
specify correctness; the [grader requirements](docs/grader.md) describe enforced
source and execution restrictions; the pinned [MVP profile](profiles/dev/profile.json)
and grader define measured costs and ranking. Use the organizer revision selected
for the challenge. The [cryptographic model](docs/cryptographic-model.md) explains
the setup and ideal-primitive assumptions. Report discrepancies for clarification.

## Submission and design freedom

Edit only `submission/Solution.lean` and Lean modules under
`submission/ConsensusCandidate/`. Supply the executable protocol in
`ConsensusCandidate/Protocol.lean` and prove `Consensus.Certificate submission`
through `Solution.lean`. Preserve the fixed declaration names and the definitional
equality between the certified and exported protocol.

You may reuse, improve, or replace the distributed Das implementation and its
component proofs. Optimize dissemination, message order, leader selection, and
overlap of independent work within this task. Every submitted design must satisfy
the same correctness and execution requirements.

## General protocols and benchmark integrity

Implement a general protocol across the admissible inputs, committee parameters,
static fault assignments, and fair schedules of the frozen contract. Do not use
hard-coded answers, benchmark case recognition, inference of evaluation seeds, or
shortcuts that rely on simulator or test-generator artifacts. A general fallback
does not excuse benchmark recognition. Do not attempt to discover or reverse
engineer keyed evaluation cases or secret seeds.

Normal algorithm and implementation optimizations using the published model,
costs, and public parameters are allowed, including adaptation to committee size.
Local benchmarking with the published profile and public seeds is allowed. This
rule does not require equal behavior or equal speed on every input, and it does
not add a theorem to or change the frozen certificate.

Passing automated proof and benchmark checks does not waive this requirement.
Source and evaluation evidence may be reviewed; a violating entry may be rejected
or disqualified.

The MVP profile samples the admissible domain for performance measurement; it
does not define the only cases a protocol must solve. Prohibited recognition
includes input or instance fingerprints and branches that identify known or
suspected benchmark cases from committee parameters, fault assignments, schedules,
or generated values. Providing a correct general path for other cases does not
make a benchmark-specific shortcut admissible. The organizer handles suspected
violations through the challenge's clarification and dispute process.

All files outside `submission/`, including the contract, grader, profiles,
dependencies, setup scripts, and workflows, are organizer-owned. Submit only
regular UTF-8 Lean source files in the allowed layout. Limits are 1,000 entries,
8 MiB per file, and 32 MiB total. Source-policy restrictions apply to all submitted
Lean files, including unused modules; see [the complete restrictions](docs/grader.md#source-policy).

## Correctness contract

- Safety: honest returns agree across an execution. A returned value must have
  been proposed by some participant and validated by the returning honest node.
  With `f ≥ 1` that participant may be Byzantine and propose any value, so what
  remains is external validity: the returning node validated the value
  ([details](docs/baseline-import.md#what-validity-guarantees)).
- Liveness: for every positive rational `ε`, a finite logical horizon gives return
  probability at least `1 - ε` after all honest proposals, under frozen segmented
  trace fairness and bounded validation propagation. The horizons and bounds are
  logical steps, not elapsed seconds. The horizon is chosen after the execution,
  its fairness bounds and `ε`, and may depend on all of them: there is no uniform
  or expected latency bound, in steps or in simulated time
  ([quantifier order](docs/baseline-import.md#order-of-the-liveness-quantifiers)).
  This is the upstream finite-distribution termination contract.
- Static faults: `n = 3f + 1`, exactly `2f + 1` honest participants and exactly `f`
  Byzantine-designated participants. Proofs cover every static assignment of that
  size. The assignment is unavailable to the protocol. No at-most-`f`
  generalization is required.
- Use the imported authenticated network, ideal ASKS and CRH semantics, public
  serialization, reconstruction-quorum conditions, and random range of at least two.
  CRH values are fixed only after an explicit request. Fair traces admit at most
  `2^128` Byzantine hash requests in total across all faulty nodes, including repeats.

The certificate quantifies over all permitted public parameters and static fault
assignments, even though the MVP benchmark measures only seven-node committees.
There is no extra honest-proposer or unanimity-validity requirement.
The [import notes](docs/baseline-import.md) explain the exact assumptions.

Authenticated channels provide no confidentiality or transferable signatures.
Use the supplied ideal ASKS and CRH interfaces and local randomness; the contract
supplies no signature, VRF, threshold-signature, or common-coin oracle. Setup-free
initialization supplies no trusted dealer, correlated secret setup, pre-generated
threshold keys, or common reference string. The intended post-quantum setting is
relative to these interfaces. Participants need not implement or prove concrete
cryptographic primitives; see the [cryptographic model](docs/cryptographic-model.md).

## Proof and executable acceptance

The required declarations are listed in `verifier/comparator.json`. Their exact
types are fixed in `Consensus/Verifier/Audit.lean`; the isolated
`verifier/Replay.lean` driver performs the audits
([acceptance](docs/grader.md#acceptance-audits)). The
checker validates the exact statements for the submitted protocol, that the
adapter instantiates exactly the certified protocol, and that the submission
declares nothing in the organizer namespaces `Consensus` and `ConsensusSim` except
`Consensus.Challenge.submission`, `Consensus.Challenge.certificate` and names under
them. The compiled code that the simulator can reach may use, besides code compiled
from kernel definitions, only the reviewed primitives of Lean's core library:
operations on numbers, characters, Booleans, arrays, byte arrays, lists, options
and strings ([executable primitives](docs/grader.md#executable-primitives)). Accepted proofs may depend only on
`propext`, `Quot.sound`, and `Classical.choice`. No `sorry`, `native_decide`, or
additional axioms are allowed. The starter proves the certificate without admissions.

The current grader compiles the exact certified Lean protocol to C through the
organizer adapter. A separate participant-written simulator implementation is not
accepted. The supported runtime subset requires at most 65,536 branches per local
random step and probabilities that are exact multiples of `2^-64`. These are MVP
execution restrictions; the formal distribution type remains finite rational.

The compiler, runtime, ABI glue, and scheduler are trusted execution components;
this pipeline does not prove their refinement to the abstract model. Hashes bind
files across stages but do not prove equivalence. See [execution limits](docs/grader.md#executable-subset)
and the [execution boundary](docs/c-simulator.md#execution-assumptions).

## Ranking

Proof verification admits a protocol to simulation. The MVP benchmark runs four
fixed scenarios at seven nodes, one per behavior of the two designated faulty
nodes: in `honest-behaving` they follow the protocol; in `crash` they crash at time
zero; in `withhold` they follow the protocol, but nothing they send reaches a set of
target nodes drawn from the seed; in `split-brain` each runs the protocol twice, with
its own input and with a second input that is valid at no node, and what the two
copies send reaches two different groups of nodes. Each scenario runs under a list
of decoys: the same setting with a different pair of designated faulty nodes and
different inputs. The 21 decoys of a scenario cover every pair of nodes, which
gives 84 required executions.

At time zero a node holds only its own input. At 50,021,600 ns, the time one value
takes for one network hop, the workload gives it the valid votes for the inputs of
all the other nodes, designated faulty or not. Each run's latency is the last
required honest commit timestamp, counted from time zero, plus the profile's
modeled initialization charge.

Take the worst decoy of each scenario, weight `honest-behaving` with 40% and
`crash`, `withhold` and `split-brain` with 20% each, and round up once to integer
nanoseconds. Queueing, communication, and processing follow the pinned simulator cost model. The benchmark
uses a delivered-wire-byte ledger, not complete retained-memory accounting. See
[performance evaluation](docs/performance-evaluation.md) for the exact workload,
costs, resources, deadlines, and limitations.

Graded runs derive their [seeds](docs/performance-evaluation.md#seeds) from a key
that only the grader holds; the seeds are the same for every submission. The key
is published only after the whole challenge has ended, and every graded score
carries a commitment to it (`seed_commitment`), so anyone can then check the key
and replay the graded runs. A local run uses the public development seeds, so its
score need not equal the graded one.

The output is a non-negative safe integer number of nanoseconds. Lower is better.
A missing component, invalid proof, timeout, failed simulation, noncompliant run,
or malformed report produces no score. Every required execution must complete;
failed or unfinished runs cannot be omitted from the mean. A participant-supplied
analytical cost is not used.

## Evaluation

Run `bash scripts/setup.sh`, add `$HOME/.elan/bin` to PATH, then run
`python3 scripts/run.py --mode dev`. The default command follows the official
release wiring to the same frozen profile. A successful, verified, compliant evaluation
writes `scripts/score.json`. [Submitting](docs/submitting.md) explains the reports
and the pinned-harness Yukon workflow. Push/PR feedback alone does not authorize
a leaderboard result.

The editable starter is distributed in `submission/`. The immutable reference
source is bundled at `baseline/submission/`. `BASELINE.json` binds that fixture by
content hash to its measured public-seed receipt and the contract/profile used.
The fixture, receipt, and every other file outside `submission/` are frozen for
participants.
