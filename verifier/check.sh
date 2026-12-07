#!/usr/bin/env bash
# Stable public proof-checking entry point. Exit 3 means not integrated yet.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
export PATH="$HOME/.elan/bin:$PATH"
exec python3 "$root/verifier/verify.py" "$@"
