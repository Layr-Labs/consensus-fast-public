# Challenge Lean adapter

The adapter is organizer-owned. It instantiates the certified protocol and exposes
its handlers through the fixed [17-function ABI](../src/src/protocol_layer/driver/sim_abi.h).

| Module | Purpose |
| --- | --- |
| `ConsensusSim.Parameters` | Byte-string values, identity serialization, and standard quorum proofs |
| `ConsensusSim.Runtime` | Candidate-independent session, parameter checks, sampler, and 16 runtime exports |
| `ConsensusSim.Adapter` | The candidate protocol binding and `sim_session_new` export |

The grading process constructs the session binding from the accepted environment:

```lean
fun n q w m samples _seed =>
  ConsensusSim.Runtime.sessionOf ConsensusCandidate.protocol n q w m samples
```

The verifier checks its exact type and definitional identity, the
`sim_session_new` export, and equality of `Consensus.Challenge.submission` with
`ConsensusCandidate.protocol`. A certificate for another term does not supply the
executable. The other 16 exports belong to the frozen runtime. Candidate modules
may not declare names under `Consensus` or `ConsensusSim`, except the required
`Consensus.Challenge.submission`, `Consensus.Challenge.certificate`, and names
under them. See [acceptance audits](../../docs/grader.md#acceptance-audits).

## Public parameters and handlers

The adapter uses `n = 3f + 1`, full quorum `q = 2f + 1`, reconstruction quorum
`w = f + 1`, and ASKS range `m ≥ 2`. The quorum and serialization obligations are
proved in Lean. The session constructor takes `(n, q, w, m, samples, seed)` and
requires `samples = 0`; it does not use the seed to select a committee. Invalid
parameters fail the run. Fault assignments are never supplied to candidate handlers.

The wrapper supports full committees at 4, 7, and 10 nodes (`f = 1..3`); only seven
nodes are scored. Sampled committees are outside the supported executable subset.
These restrictions do not limit the certificate's parameter quantifiers.

Handlers use the corresponding fields of the instantiated `MvaImpl`. Inputs and
outputs convert between Lean byte lists and `ByteArray`; a CRH digest has 32 bytes.
Out-of-range node IDs are invalidated rather than wrapped onto valid nodes.
The C driver follows the ABI's owned-reference conventions. See the
[node-step model](../model.md#node-steps-and-the-interface) for the fixed poll order
and the timing of outputs.

## Randomness and execution limits

A local-step distribution has at most 65,536 branches. Every probability is
nonnegative and an exact multiple of `2^-64`; `MvaImpl.localStep_valid` proves
normalization. Unsupported distributions fail at runtime instead of being
approximated. The scored ASKS range is `2^32`. These are execution restrictions;
the abstract distribution type remains finite rational.

Kernel acceptance and the adapter-binding audit do not prove the Lean compiler,
C compiler, runtime, ABI glue, scheduler, or primitive servers correct. No full
simulation-trace refinement or probabilistic liveness-transfer theorem follows.
See [the execution boundary](../../docs/c-simulator.md).
