# Verifier provenance and supported code generation

The verifier checks declarations independently and regenerates the executable
from its accepted environment. This page explains the supported compilation
subset and why a source-level proof can still fail executable acceptance. The
[grader requirements](grader.md) give the exact source, audit, and budget rules.

## Trusted inputs and kernel acceptance

Organizer modules, auditor, and adapter runtime are built without candidate
source. Pinned dependencies and toolchain artifacts must have passed setup's
digest checks. Candidate compilation uses a separate build directory with trusted
artifacts protected by read-only mounts. Inventories reject missing, changed, or
extra files at each handoff; native plugins and objects are not candidate inputs.

`verifier/Replay.lean` reads candidate module declarations as data and replays them
with the kernel at trust level zero. Candidate compiler extensions, IR, plugins,
and initializers are never imported into the accepting or code-generating process.
A host-owned module/owner inventory restricts imports and their transitive closure
to the verified trusted set. Disk presence alone does not authorize an import.
Mathlib's locally built cache helper is outside the accepted artifact inventory.

The gate checks exact required types, allowed transitive axioms, organizer
namespaces, and equality of the certified/exported protocol. It rejects modified
trusted declarations, differing duplicate declarations, extra axioms, and opaque
declarations. Unsafe and partial helpers are omitted and reported; ordinary safe
recursion can generate such helpers, so their presence alone is not rejection.
The reconstructed executable must work without candidate-supplied unsafe bodies.

Candidate names must avoid compiler-reserved components for unsafe recursion,
reduced arguments, boxing, lifted lambdas, closed values, and specializations.
They must also avoid trusted compiler-cache names, including generated names with
no kernel constant. The replay report identifies rejected declarations. The
[implementation](../verifier/Replay.lean) fixes the precise name checks.

## Fresh executable and adapter

A second accepting process repeats replay, constructs the exact
`ConsensusSim.Adapter.sessionNew` binding from
`Consensus.Verifier.expectedBinding`, and installs the fixed `sim_session_new`
export. It uses the production module/package identity, with no previous candidate
or adapter C/IR.

The pinned compiler reconstructs local inductive layouts and recursors from the
kernel-accepted declarations. It validates canonical `casesOn` types and bodies.
The current translation supports **single-motive recursors** and rejects unsupported
multiple-motive forms. Candidate matcher, projection, structural-recursion, export,
and initializer metadata are not restored. Reconstruction failure has no fallback
to earlier candidate code.

The organizer applies `nospecialize` to accepted candidate definitions. This
preserves instance-argument sharing across function boundaries but can suppress
useful specialization. It does not impose a general `noinline` policy or recover
all frontend structural-recursion optimizations. Trusted imported functions and
synthesized recursors retain the pinned compiler's policy.

## Supported equality-based optimizations

The fixed pass order is sharing control, tail folds, zero-state early returns,
then semantic rewrites. Each replacement has the same type and universe parameters
as its source, a closed implementation, and a kernel-checked equality under the
unchanged axiom allowlist. All generated functions remain subject to the executable
primitive audit. A failed late equality or dependency audit rejects the run.

| Transformation | Supported shape and limits |
| --- | --- |
| Tail fold | Nondependent `List.brecOn` state recurrence with independent `Type` state fields and a saturated immediate-tail continuation in every branch. Conditional and supported constructor branches retain exact deciders and proof binders. No dependent transport, repeated/deeper/escaped recursive result, or result postprocessing is synthesized |
| Zero-state early return | A `List.brecOn` with exactly four arguments and a `Type` result. A branch either continues with the exact immediate recursive result or returns an independent expression. Return/default computations are delayed; stateful returns, postprocessing, and dependence on the tail/below value are unsupported |
| Semantic rewrite | A replayed theorem proving exact pointwise equality from a fully applied list-recursive source to trusted code. Function arguments appear once in their original order and at the original universe parameters. Replacement code, including binder types, must belong to the checked trusted environment |

The semantic pass can discharge an extra proof-only binder only when its type is
closed, monomorphic, independent of theorem parameters, and absent from runtime
code and retained parameter types. It uses an exact-type closed safe witness from
the pre-replay trusted environment; it performs no candidate witness lookup or
typeclass synthesis. Fixed, reordered, repeated, partial, dependent, or narrower
universe applications are unsupported. The selected witness and the complete raw
axiom closure are checked by the kernel/auditor.

These passes are conservative. Unsupported optimization shapes are skipped;
unsupported reconstruction fails. Overlapping selections can reduce later
optimizations. Reports record the sharing policy, selected tail folds, early-return
rewrites, and semantic helpers. Equality proves returned values, not native
strictness, host runtime, or prefix-only work; for example, releasing a remaining
list can still traverse it. No performance improvement is promised for an
unmeasured candidate.

## Packaging and execution

The audit covers the ABI closure and every newly emitted function, including
closed values evaluated at initialization. All five audit reports are required.
The audit also records the full trusted imported environment; proof imports can
own compiler-selected specializations and are included in the extraction closure.

Extraction reads only independently built trusted C and the regenerated root in
read-only mounts, with a separate output directory. It cannot read the earlier
candidate build. The resulting package binds the complete module/package/file
inventory to an external verification receipt. Organizer and dependency C pins
remain mandatory. Simulation checks that inventory and the compiled-library digest
and mounts the library read-only. Native linking and working ABI execution are
separate requirements; an inventory alone proves neither.

The receipt records `extraction_method: replayed-kernel-codegen`. This is a
provenance description, not a formal compiler-equivalence result. The pinned
native module reader, kernel, trusted dependency initialization, compiler,
recursor reconstruction, native compiler/linker, runtime, ABI glue, and scheduler
remain trusted. Parsing compiled Lean modules is a native-code boundary. Isolation
and budgets contain stage failures but do not prove those components correct.
See [the threat model](THREAT-MODEL.md) and [execution assumptions](c-simulator.md#execution-assumptions).
