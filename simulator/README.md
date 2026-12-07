# Simulator

Start with [participant instructions](../docs/submitting.md) and the
[performance specification](../docs/performance-evaluation.md). The scored MVP
uses seven nodes, four behaviors, all 21 faulty pairs per behavior, and 84 required
executions. The default `official` mode and `--mode dev` use the same v5 profile.
Participants must not edit the engine, adapter, profiles, or grading wrappers.

## Source and interface

The C engine and extractor derive from Chunjiang Che's
`ChunjiangChe/BFT_simulator`, revision
`b19354b88aaeada65bcbf0008aefb88e58be796f`. [UPSTREAM.json](UPSTREAM.json) records
retained upstream paths and file hashes, and any declared local adaptations.
Setup verifies the manifest before building. The challenge's explanatory docs are
maintained separately from the upstream source.

The [challenge adapter](adapter/README.md) binds `ConsensusCandidate.protocol` to
the 17-function [C ABI](src/src/protocol_layer/driver/sim_abi.h). The verifier
independently checks the exact certificate and protocol identity, then regenerates
the executable and adapter binding from the accepted declarations. Participants
submit Lean source only. [Execution provenance](../docs/verifier-provenance.md)
and the [execution boundary](../docs/c-simulator.md) describe the supported subset
and the compiler/runtime assumptions.

The [simulator model](model.md) covers the poll cycle, queues, packet costs,
processing charges, and ideal functionality service. The organizer-maintained
[configuration reference](src/configuration/reference.json) lists engine keys,
defaults, and components. Defaults describe the engine; the pinned
[challenge profile](../profiles/dev/profile.json) and its scenario files determine
scoring and override them.

## Running

After setup, run from the repository root:

```bash
python3 scripts/run.py --mode dev
```

A score requires proof acceptance and a complete compliant simulation. Read
`results/evaluation.json`, the component reports, and `.work/<run>/*.log` when a
run fails. The wrapper checks raw integer timestamps and every required execution;
it does not aggregate only the successful subset.

Optional calibration is unscored and uses separate profiles:

```bash
python3 scripts/calibrate.py --submission baseline/submission --work .work/calibration-1
```

Use a fresh work directory. Calibration and a checker-only `verified` receipt do
not produce an MVP score. See [profiles](../profiles/README.md).

## Profiles with decoys (schema 2)

A *decoy* is one execution with its own faulty-node set and random streams.
Schema 2 groups scenarios by behavior and takes the worst decoy of each scenario.
The scored profile uses all 21 pairs at seven nodes under each of four behaviors.
Finite coverage does not establish generality; the
[benchmark-integrity rule](../RULES.md#general-protocols-and-benchmark-integrity)
continues to apply.

| Key | Meaning |
| --- | --- |
| `behaviours` | Behavior identifiers and their score weights |
| Scenario `behaviour`, `weight` | Behavior membership and weight within that behavior |
| Scenario `decoys` | Faulty sets, each containing exactly `f` distinct node IDs in increasing order |
| `aggregation` | `behaviour_weighted_mean_of_worst_decoy` |
| `memoize` | Organizer-selected pure-function caching that affects host runtime |
| `scenario_timeout_s` | Host-time budget for a whole scenario, including its decoys |
| `input_spread`, `faulty_inputs` | Workload rules described in [profiles](../profiles/README.md#optional-workload-rules) |

```text
latency[s,k] = last required honest commit timestamp + initialization_ns
worst[s]    = max(latency[s,k] over decoys k)
behavior    = weighted mean of its scenarios' worst latencies
score       = weighted mean of behaviors, rounded up once to integer nanoseconds
```

The MVP has one scenario per behavior, weighted 40/20/20/20. Missing, duplicate,
incomplete, invalid, noncompliant, or below-floor executions produce no score.
The [performance specification](../docs/performance-evaluation.md#score-calculation)
provides the exact formula and floor.

A local run without `CONSENSUS_SEED_KEY` uses public profile seeds. Hosted grading
requires secret-seed provenance and a matching `seed_commitment`. The key is
published after the challenge for replay; [seed rules](../docs/performance-evaluation.md#seeds)
apply to both modes. A local score need not equal the hosted score.

`functionality_requests` and `object_store` in the simulation report are
informational. Zero requests to an ideal functionality are not a violation of the
certificate and do not independently invalidate a score.

## Object store

`.cache/sim-objects/` stores compiled dependency and organizer objects shared by
submissions. [OBJECTS.json](OBJECTS.json) pins their compiler/source keys and byte
digests. Before compilation, the evaluator copies only matching objects into the
run; it compiles the rest and saves newly matching objects afterward. A missing,
corrupt, or stale cache affects host time, not the simulated cost model.

The first local run fills the cache automatically. From the repository root,
`python3 simulator/object_cache.py status` reports its contents. The simulation
report records the counts `restored`, `compiled`, and `saved`. The cache is not a
participant-controlled substitute for verification, extraction, or library checks.
