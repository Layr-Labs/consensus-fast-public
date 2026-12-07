#!/usr/bin/env bash
# Maintainer-owned fixtures only. Does not read or elaborate submission/.
set -euo pipefail
cd "$(dirname "$0")/../.."
prefix="$(python3 - <<'PY'
import json
import sys
from pathlib import Path
sys.path.insert(0, 'verifier')
import dependencies
root = Path('.').resolve()
reviewed = json.loads((root / dependencies.MANIFEST).read_text())
prefix, problems = dependencies.check_toolchain(root, reviewed)
if problems:
    raise SystemExit('\n'.join(problems))
print(prefix)
PY
)"
mkdir -p .work
work="$(mktemp -d .work/replay-compile-XXXXXXXX)"
"$prefix/bin/lean" -o "$work/Arithmetic.olean" verifier/probes/Arithmetic.lean > "$work/fixture.log" 2>&1
"$prefix/bin/lean" --run verifier/probes/ReplayCompile.lean "$work/Arithmetic.olean" "$work/Arithmetic.c" > "$work/replay.log" 2>&1
"$prefix/bin/leanc" -Werror -o "$work/caller" "$work/Arithmetic.c" verifier/probes/arithmetic-caller.c > "$work/native.log" 2>&1
"$work/caller"
"$prefix/bin/lean" -o "$work/MissingMetadata.olean" verifier/probes/MissingMetadata.lean > "$work/missing-fixture.log" 2>&1
if "$prefix/bin/lean" --run verifier/probes/ReplayCompile.lean "$work/MissingMetadata.olean" "$work/MissingMetadata.c" > "$work/missing-metadata.log" 2>&1; then
  echo "Expected the plain-replay recursor compilation limitation" >&2
  exit 1
fi
grep -F 'does not support recursor' "$work/missing-metadata.log" >/dev/null
echo "PASS: 100 independent C assertions; stock replay metadata limitation reproduced. Evidence: $work"
