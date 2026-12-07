#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
python3 - <<'PY'
from pathlib import Path
import hashlib,json
root=Path('.')
m=json.loads((root/'simulator/UPSTREAM.json').read_text())
for item in m['files']:
    path=root/item['path']
    if path.is_symlink() or hashlib.sha256(path.read_bytes()).hexdigest()!=item['sha256']:
        raise SystemExit('Vendored simulator source differs: '+str(path))
PY
make -C simulator/src -j4
mkdir -p .cache
python3 - <<'PY'
from pathlib import Path
import hashlib,json
root=Path('.')
p=root/'simulator/src/build/sim'
(root/'.cache/simulator-build.json').write_text(json.dumps({
    'binary_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),
    'upstream_manifest_sha256':hashlib.sha256((root/'simulator/UPSTREAM.json').read_bytes()).hexdigest()
},sort_keys=True)+'\n')
PY
