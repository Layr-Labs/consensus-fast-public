# Isolated verifier

Read [grader requirements](../docs/grader.md) for accepted source, exact entry
points, executable restrictions, and budgets. After setup, run from the repository
root with a fresh work directory:

```bash
bash verifier/check.sh --work .work/check-1
```

The default candidate is this checkout's `submission/`. Use `--local DIR` for
another candidate directory. The command emits a JSON report and writes stage
logs in the work directory. It is the supported proof/extraction-only path,
including for [submissions you did not write](../docs/submitting.md#submissions-you-did-not-write).
A `verified` result is not a score; use `python3 scripts/run.py --mode dev` for the
complete MVP evaluation. The default run mode selects the same profile.

## Verification stages

1. Check regular source files, allowed paths and sizes, and source policy.
2. Build organizer contract, auditor, and runtime without candidate source, using
   pinned dependencies and trusted configuration.
3. Compile candidate source in a separate container with trusted artifacts
   read-only and inventory the complete module set.
4. Independently replay declarations with kernel trust level zero. Check exact
   certificate types, allowed axioms, and certified/exported protocol identity.
5. Repeat replay for code generation, reconstruct the supported recursors/layouts,
   construct the exact adapter binding, and emit fresh IR/C. Audit the ABI closure
   and all newly emitted functions against the reviewed primitives.
6. Package the regenerated root and complete trusted imported module set. Bind
   source and file inventories through compilation and simulation.

Candidate compiler extensions, initializers, and previous candidate IR/C do not
enter the accepting process. Each stage has separate output paths; extraction
cannot read the earlier candidate build. Unsupported reconstruction fails without
using that earlier code. [Verifier provenance](../docs/verifier-provenance.md)
states the supported subset and remaining assumptions.

A successful receipt includes `status: verified`, `isolation: docker`, source and
contract digests, archive hash, module-inventory digest, and
`extraction_method: replayed-kernel-codegen`. It is a pipeline receipt, not a
signed cryptographic certificate or a proof of compiler/driver correctness.

Missing prerequisites return `unavailable`; invalid candidates return rejection;
exhausted budgets return `timeout`. There is no unisolated grading fallback.
Layout and lexical checks supplement kernel auditing and process isolation; they
do not replace either. See [the threat model](../docs/THREAT-MODEL.md).
