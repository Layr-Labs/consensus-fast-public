# Lean-to-C execution boundary

The grader verifies a Lean protocol, regenerates its executable code, and runs it
through the organizer adapter and pinned C simulator. The same path serves the
MVP score and optional unscored calibration. Participant commands and report
statuses are in [submitting](submitting.md); all execution budgets are in
[grader requirements](grader.md).

## Source and artifact boundary

[UPSTREAM.json](../simulator/UPSTREAM.json) records the retained simulator and
extractor source from Chunjiang Che's `ChunjiangChe/BFT_simulator` at revision
`b19354b88aaeada65bcbf0008aefb88e58be796f`, including original paths and hashes.
The challenge's adapter and grading wrappers define the supported use of those
components. The [maintained simulator model](../simulator/model.md) describes
scheduling, networking, computation, and functionality behavior.

The verifier builds organizer modules without candidate source, compiles the
candidate in isolation, and independently replays its declarations in the kernel.
Acceptance checks the exact certificate, transitive axioms, and equality of the
certified and exported protocol. A separate accepting process regenerates fresh
candidate and adapter IR/C. Earlier candidate binaries, C, compiler extensions,
and initializers do not supply the executable. The [provenance reference](verifier-provenance.md)
states the supported reconstruction subset.

Extraction reads only the candidate-free trusted build and regenerated root C.
It packages a normalized `MANIFEST.json`, `PROVENANCE.json`, and the listed C
files. The complete module/package/path/digest inventory is bound to the external
verification receipt. Organizer C is checked against `simulator/ORGANIZER_C.json`;
dependency C is checked against the setup-verified dependencies. Simulation checks
the inventory and compiled library identity before execution.

Archives contain sorted regular files with fixed timestamps, ownership, and modes.
Validation rejects links, noncanonical or escaping paths, duplicate members or
JSON keys, missing or extra files, mismatched hashes/sizes, unexpected ABI exports
or initializer, and oversized packages. Bounds are 512 MiB total, 64 MiB per member,
5,000 members, and 4 MiB per metadata file, including tar padding. The expected
initializer is `initialize_consensus_x2dfast_ConsensusSim_Adapter`.

A `verified` receipt binds the source, contract, artifact, module inventory, and
selected grading image. It is a pipeline result; it is not a cryptographic security
proof or a proof of compiler correctness. Simulation and compliance are still
required for a score.

## Adapter and supported subset

The [adapter](../simulator/adapter/README.md) fixes byte-string values with identity
serialization, `n = 3f + 1`, full quorum `2f + 1`, reconstruction quorum `f + 1`,
and an ASKS range of at least two. The wrapper supports full committees at 4, 7,
and 10 nodes (`f = 1..3`); only seven nodes are scored. Fault assignments are not
passed to protocol handlers. Sampled committees are unsupported.

The 17 exports in [sim_abi.h](../simulator/src/src/protocol_layer/driver/sim_abi.h)
connect the certified protocol's input, delivery, local-step, output, and ideal
functionality handlers to the engine. The session constructor accepts
`(n, q, w, asks_int_max, samples, seed)` and requires `samples = 0`; the seed does
not choose a committee. Invalid configurations fail the run.

Each local random step has at most 65,536 branches, with nonnegative probabilities
that are exact multiples of `2^-64`. The protocol proves normalization; the adapter
rejects unsupported distributions instead of approximating them. The MVP ASKS
range is `2^32`. These executable restrictions do not narrow the certificate's
parameter or static-fault quantifiers.

## Execution assumptions

The Lean compiler/runtime, C compiler/linker, reviewed primitive implementations,
ABI glue, driver, scheduler, functionality servers, and accounting model are
trusted execution components. Regenerating C from kernel-accepted declarations
does not prove a full C-trace refinement theorem or transfer abstract probabilistic
liveness to finite PRNG sampling and the engine's scheduling policy.

The candidate runs in a confined process for each node and execution. The engine
owns the clock, random streams, and records and never loads the protocol library
into its own process. Dynamic loading permits reading container-visible files;
a stricter filter applies before candidate initialization and handlers and forbids
opening files. The [threat model](THREAT-MODEL.md) states the remaining assumptions.
The compiled library is mounted read-only and checked by digest for each stage.

The pinned object store can reduce host compilation time. An object is used only
when its bytes match the manifest; missing or mismatched objects are compiled.
Host runtime is a resource limit and diagnostic, not the latency score.

Every scored execution must complete for the fixed honest set, with agreement and
external validity. The engine's additional `validity` flag, meaning that the value
is some node's input, is recorded but not required: the formal model permits a
Byzantine participant to propose any value. See [validity](baseline-import.md#what-validity-guarantees).

## Isolation and resources

All candidate proof, audit, extraction, C compilation, and simulation stages run
in Docker as an unprivileged user, without network, credentials, host home, or
Docker socket. Root filesystems and trusted inputs are read-only; only explicit
per-run paths are writable. There is no unisolated grading fallback.

The containers have up to four CPUs, 10 GiB of memory without extra swap, process
and file limits, and stage wall-clock limits. The host work guard caps recorded
work at 4 GiB/50,000 entries and stage logs at 64 MiB but polls and may overshoot.
See [the budget table](grader.md#host-and-execution-budgets) for all limits.
The grading image uses a digest-pinned base and checksum-locked packages installed
offline; [image reproducibility](grader-image.md) does not imply identical local
image IDs across Docker builders.

The score retains the narrow workload and cost limitations described in
[performance evaluation](performance-evaluation.md). Unscored calibration uses
separate profiles and never substitutes for the 84 required MVP executions.
