# Performance evaluation

The portable MVP track minimizes **simulated time until all required honest
participants decide one common valid proposed value**. It runs the same fixed
workload and scenario suite for every candidate after checking its Lean certificate.
The host time taken to execute the simulator is a separate operational limit.

This page describes the frozen `consensus-fast-dev-v5` benchmark. The default
`official` mode and local `dev` mode select the same profile bytes and directory
digest. Generality is a participation requirement across the frozen admissible
domain; the [benchmark-integrity rule](../RULES.md#general-protocols-and-benchmark-integrity)
does not change the metric or add a formal certificate obligation.

## Profile and baseline

The [v5 profile](../profiles/dev/profile.json) and adjacent scenario files are
frozen by the same directory digest in [integration.json](../integration.json) and
[integration.dev.json](../integration.dev.json). The immutable reference source is
bundled at `baseline/submission/`. [BASELINE.json](../BASELINE.json) binds that
source by content hash to its measured public-seed receipt and the contract and
profile used. Compare results only under matching conditions.

`python3 scripts/run.py` and `python3 scripts/run.py --mode dev` both write an MVP
score on success. A local command without the grading key uses public seeds.
Hosted grading requires keyed seed provenance and a matching commitment.
[Calibration](../profiles/README.md#unscored-calibration) is a separate diagnostic
and never writes a score. Host runtime and object-cache use are reported separately
from simulated latency; no host-time estimate is promised for a candidate.

## Workload and fault model

- One-shot agreement with one 64-byte input per node, available at time zero; no
  start skew. The inputs are bytes without a pattern, different in every execution.
- At time zero a node holds only its own input: its proposal and the valid vote
  for it.
- At 50,021,600 ns (`input_spread`) a node receives, in one batch, the valid votes
  for the inputs of all the other nodes, designated faulty or not
  (`faulty_inputs`), together with its own 25 *private votes*: values that are
  initially valid at this node only. Both kinds arrive in the same batch, in a
  seeded order for each node, without a public label identifying their kind.
- At 10 seconds (`private_spread`) the private votes of every node become valid at
  every other node.
- Committees of seven nodes (`f = 2`). Exactly `f` nodes are Byzantine-designated.
  The required honest set always has `2f + 1` members.
- Standard full/reconstruction quorums of `2f + 1` / `f + 1`, byte-string values,
  32-byte CRH digests, and ASKS range `2^32`.
- Completion requires every member of the fixed honest set to return a locally
  validated value in agreement with the others. As in the certificate, the value
  need not be the input of a participant: the formal model lets a Byzantine node
  propose any value. In this workload the input of a designated faulty node is a
  valid vote at every node, like any other input; the second input of a
  `split-brain` node is valid at no node. No ACS output cardinality or streaming
  throughput is required.

50,021,600 ns is the time one 64-byte value takes for one hop in this network:
50 ms of propagation plus the transfer of 135 wire bytes (64 bytes of value, a
5-byte datagram header and a 66-byte packet header) at 100 Mbit/s, once on the
sender's uplink and once on the receiver's downlink, 10,800 ns each:
`50,000,000 + 2 * 10,800 = 50,021,600`. A node therefore learns a remote value no
earlier than a protocol that broadcast the inputs itself could have delivered it.
The workload does not charge bandwidth or network queues for this dissemination;
it only fixes the time of arrival. From there on a delivered vote is an input like
any other: the node handles it in a step of its own, charged like a message
(`c_msg`).

The proof still covers every public configuration admitted by the certificate.
Its liveness premises are segmented-trace fairness and bounded validation propagation
in logical steps, as described in [baseline import](baseline-import.md#fixed-requirements).
The benchmark's delays, delivery times and deadlines are experimental settings, not
timing assumptions participants may add to their proofs. Finite successful runs do
not establish termination on every abstract execution. Nor does the theorem bound
the latency scored here: its horizon is chosen after the execution and the error
tolerance, may depend on both, and counts logical steps, not nanoseconds
([order of the quantifiers](baseline-import.md#order-of-the-liveness-quantifiers)).

`Termination` ([Liveness.lean](../Consensus/Requirements/Liveness.lean)) is
stated for every `voteDelay` satisfying `ValidationSpread`
([Inputs.lean](../Consensus/Requirements/Inputs.lean)). The workload supplies
proposal-validity votes at 50,021,600 ns and propagates private votes at 10 seconds.
These are benchmark settings, not additional premises of `FairNetworkTrace`.

## Required scenarios

All four scenarios have 50 ms one-way propagation, 100 Mbit/s upload and download
per node, a 5-byte datagram header and a 66-byte packet header. Queued datagrams
are grouped into packets by the pinned network model.

| Scenario | Behavior of the designated faulty nodes | Share of the score | Decoys |
| --- | --- | --- | --- |
| `honest-behaving-n7` | They follow the protocol during the run; their crash is scheduled at 121 seconds, after the deadline | 40% | 21 |
| `crash-n7` | They crash at time zero | 20% | 21 |
| `withhold-n7` | They follow the protocol, but nothing they send reaches the targets: a set of honest nodes drawn from the seed, never empty and never all of them. Their crash is scheduled at 121 seconds | 20% | 21 |
| `split-brain-n7` | Each runs the protocol twice, with its own input and with a second input drawn from the seed and valid at no node. What the first copy sends reaches group A, a set of honest nodes drawn from the seed; what the second sends reaches the other honest nodes. Their crash is scheduled at 121 seconds | 20% | 21 |

### Decoys

Every scenario is executed once per *decoy*. The decoys of a scenario differ in two
things: which two nodes are designated faulty, and the seed. The scenario counts
its worst decoy. This finite coverage is not exhaustive over inputs or fair
schedules and does not replace the general-protocol requirement.

All four scenarios use all 21 pairs of nodes: every set of two faulty nodes is
executed under every behavior.

This is four scenarios and **84 required executions**. A faulty designation does
not disappear when that node happens to follow the protocol; completion is still
measured over the fixed honest set. The pinned engine and
[scenario files](../profiles/dev/scenarios/) define the exact strategies and event
ordering.

### Seeds

Every scenario has a seed, and decoy `k` takes all its numbers from `(seed, k)`:
the inputs, the private votes, the order of the batch that reaches each node, the
targets of `withhold`, group A and the second input of `split-brain`, the outputs
of ASKS, and the number passed to a local step. Nothing is drawn at run
time; the same submission with the same seeds always gets the same score, to the
nanosecond.

- **Graded runs** compute the seeds from a key that only the grader holds
  (`CONSENSUS_SEED_KEY`). There is one key for all submissions, so the seeds are
  the same for every submission. Reports identify this as `"seeds": "secret"`.
  Normal completion and handled failures scrub raw seed fields. Abrupt termination
  can leave run inputs behind; keyed-run work directories are not public artifacts.
- **The key** is not published while the challenge runs. It is published after the
  whole challenge has ended, and not before: not after a grading, and not when a
  profile version is replaced.
- **Commitment.** Every scored run with the key reports `seed_commitment`: the
  SHA-256, in hexadecimal, of the bytes `consensus-seed-key-commitment\0` (the
  label and a zero byte) followed by the key. It is in `results/simulation.json`,
  `results/evaluation.json` and the metrics of `scripts/score.json`. After the key
  is published, anyone can check that it matches the commitment accompanying each
  graded run.
- **Development runs** (`python3 scripts/run.py --mode dev` without the key)
  compute the seeds from the public `master_seed` of the profile, report
  `"seeds": "public"` and carry no `seed_commitment`. Anyone can reproduce them.
  Different seeds give different inputs and random choices, so a local score need
  not equal the graded score of the same submission.
- The engine uses one-way seed derivation for its random streams and generated
  values. Seed secrecy is an operational protection, not a proof of generality or
  concrete protocol security. The published cost model and workload remain public.

After the key is published, anyone can replay a graded run:

1. Compute the commitment of the published key and compare it with the
   `seed_commitment` of the score:
   `printf 'consensus-seed-key-commitment\0%s' "$KEY" | sha256sum`.
2. Check out the harness revision and the submission of the graded run.
3. Run `CONSENSUS_SEED_KEY=<key> python3 scripts/run.py --mode official` (or omit
   `--mode`, whose default is official). The score and
   every per-decoy latency in `results/simulation.json` are those of the graded
   run.

### Coverage limits

Only seven-node committees and the four listed behaviors are scored. The full
formal adversary and fair-schedule domain are broader than these executions.
Larger committees, adaptive corruption, ACS, streaming, and transaction throughput
are not measured by this profile. The engine's sampled-committee modes are outside
the challenge adapter's supported subset.

## Costs and resources

The simulator schedules communication and processing using the profile's operation
cost table and network resources. Protocol traffic incurs modeled transmission,
propagation, and queueing costs. The current table is:

| Profile setting | Value |
| --- | --- |
| Message processing (`c_msg`) | 40 microseconds |
| Poll processing (`c_poll`) | 20 microseconds |
| Output processing (`c_out`) | 0 |
| CRH / ASKS evaluation | 0.5 microseconds each |
| ASKS sharing / reconstruction | 50 microseconds each |
| ASKS share / reconstruction bytes | 64 bytes each |
| ASKS dealing rounds | 3 |
| Additional modeled initialization charge | 10,000 ns per execution |
| Per-node delivered-wire-byte ledger | 256 MiB |

The fixed initialization charge is provisional, not measured initialization time.
Operation charges are not instruction-level metering of arbitrary Lean computation.
The ledger counts delivered wire bytes; upstream names it `retained_bytes`, but it
does not measure all retained node state or buffers. These limitations of the
narrow synthetic MVP objective must remain prominent in public claims.

Each execution has a 120-second simulated deadline and a 200,000,000-event limit.
Other callback, payload, container, and wall-clock limits are in
[grader requirements](grader.md#host-and-execution-budgets). A candidate must fit
both the modeled resources and the host execution limits to receive a score.

## Score calculation

For scenario `s` and decoy `k`, let `T[s,k]` be the last required honest commit
timestamp in integer nanoseconds. Time zero is when every node holds its own
input, so the time until the other valid votes arrive is part of every latency.
Define:

```text
L[s,k]      = T[s,k] + 10,000
worst[s]    = max(L[s,k] for the decoys k of s)
score       = ceil(0.4 * worst[honest-behaving-n7] + 0.2 * worst[crash-n7]
                   + 0.2 * worst[withhold-n7] + 0.2 * worst[split-brain-n7])
```

In general a behavior counts the weighted mean of its scenarios and the score is
the weighted mean of the behaviors; this version has one scenario per behavior.
The wrapper uses exact rational arithmetic and rounds up only once. It reads raw
commit timestamps; it does not subtract the latest proposal time or use the
engine's success-only summary averages. This keeps input queueing and preparation
represented according to the current cost model. The report lists the latency of
every decoy.

The result must be a non-negative integer no greater than `2^53 - 1`; lower is
better. Every expected execution must be present, unique, complete, and compliant.
Agreement or external-validity failures, unfinished runs, resource violations,
timeouts, or malformed reports produce no score. Failed runs cannot be dropped
from the mean. External validity, that the committing node held a valid vote for
the decided value, is what the certificate's validity guarantees when `f ≥ 1`; the
engine's `validity` flag, that the value is some node's input, is recorded and not
required ([what validity guarantees](baseline-import.md#what-validity-guarantees)).

An execution is not accepted below one propagation delay of its scenario. This
is an explicit scoring rule:

```text
L[s,k] >= 10,000 + delta[s]        (50,010,000 ns in every dev scenario)
```

An execution below this bound, or a score below the weighted mean of the bounds,
produces no score. The rule is a plausibility check on the reported timestamps. It
does not show that nodes exchanged a message. A node holds only its own input at
time zero, but the valid votes for the other inputs reach it at 50,021,600 ns as a
delivery of the workload, not as a message of the protocol. The batch also supplies
node-specific private votes. The bound leaves out transmission and processing time
and is not an estimate of a good latency.

The simulation report (`results/simulation.json`) also carries
`functionality_requests`: the number of requests the non-faulty nodes made to the
ideal functionalities (secret sharing and the hash), summed over the executions.
It is informational. The contract does not require a protocol to use the
functionalities: zero requests are not a violation, and no score and no check
depends on the number.

The [evaluation wrapper](../simulator/evaluate.py) defines configuration, seed
validation, compliance, and exact aggregation; [its README](../simulator/README.md#profiles-with-decoys-schema-2)
describes the profile format. Reports contain the latency of every decoy; `score.json` binds the result to its
source, contract, artifact, and profile. See [submitting](submitting.md) for commands
and diagnostics and [execution boundary](c-simulator.md) for the execution trust boundary.
