# Evaluation profiles

## Scored MVP profile

`dev/profile.json` and `dev/scenarios/` define `consensus-fast-dev-v5`: one-shot
agreement at seven nodes, four behaviors with all 21 faulty-node pairs each,
**84 required executions**. The score weights the worst execution of
`honest-behaving` by 40% and of `crash`, `withhold`, and `split-brain` by 20% each.
The inputs of designated faulty nodes are valid votes like other inputs.

After setup, `python3 scripts/run.py --mode dev` runs this profile. The default
`python3 scripts/run.py` selects `official` mode with the same profile bytes and
digest. [Performance evaluation](../docs/performance-evaluation.md) specifies the
workload, costs, seeds, resources, deadlines, and exact score calculation.

`integration.json` and `integration.dev.json` pin the digest of **only
`profiles/dev/`**. The immutable reference source is bundled at
`baseline/submission/`, and `BASELINE.json` records its content hash and measured
receipt outside that directory. Participants must not add reports, documentation,
or other files inside the frozen profile directory or change any profile.

The organizer-maintained [engine configuration reference](../simulator/src/configuration/reference.json)
lists keys/defaults and components. The engine supports settings beyond the
challenge; its defaults do not override the pinned scored profile.

## Unscored calibration

Calibration exercises the proof-to-simulation pipeline and writes diagnostics,
never `scripts/score.json`. Run it with a new work directory:

```bash
python3 scripts/calibrate.py --submission baseline/submission --work .work/calibration-1
```

| Profile | Coverage |
| --- | --- |
| `calibration.json` | Four- and seven-node committees, seven scenarios, 21 executions |
| `calibration-extended.json` | Nine scenarios and 27 executions, including ten-node honest-behaving/crash cases |
| `calibration-upstream.json` | Ten nodes, four behaviors, three executions each, with its own network/cost settings |

For a different calibration profile, pass `--profile profiles/PROFILE.json`.
Every required execution must still complete and comply. Calibration scores and
workloads do not replace the MVP's 84 executions. The adapter uses complete
standard committees; sampled committees are unsupported.

## Optional workload rules

The profile schema supports these workload fields. The scored profile sets all
four; the calibration profiles use their own defaults.

| Field | Meaning |
| --- | --- |
| `inputs` | `random` selects seeded byte values; `distinct` is the engine default |
| `private_votes` and `private_spread` | Each node receives this many locally valid values; at the spread time they become valid at every node. Requires random inputs and input size at least 8 bytes |
| `input_spread` | If set, each node starts with only its own input. At this time it receives other inputs' validation votes and its private votes in one seeded-order batch. Must be positive, at least the scenario propagation delay, and no later than `private_spread` when private votes are used |
| `faulty_inputs` | `valid` makes a designated faulty node's input valid at every node; `invalid` is the default. The split-brain second input is valid nowhere |

The MVP uses 64-byte random inputs, 25 private votes per node, `input_spread` at
50,021,600 ns, `private_spread` at 10 seconds, and `faulty_inputs = valid`.
The profile and scenario files fix these settings. They are workload semantics,
not a license to recognize benchmark-generated values or infer the faulty set.

Unknown keys at profile, scenario, or resource level are rejected. The
[schema-2 summary](../simulator/README.md#profiles-with-decoys-schema-2) describes
behavior weights and decoys. The [simulator model](../simulator/model.md) explains
queues, packet charges, node steps, and functionality callbacks.
