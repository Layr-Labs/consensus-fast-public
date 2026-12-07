#!/usr/bin/env bash
set -euo pipefail

if [[ $# -gt 1 || ${1:-} == --help || ${1:-} == -h ]]; then
  echo "Usage: bash scripts/test_baseline.sh [NEW_WORK_DIRECTORY]"
  echo "Run setup, the pinned Das baseline calibration, and the ABI probe; no score."
  if [[ $# -gt 1 ]]; then exit 1; fi
  exit 0
fi

cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
work="${1:-.work/baseline-$(date -u +%Y%m%dT%H%M%SZ)-$$}"
if [[ -e "$work" || -L "$work" ]]; then
  echo "Baseline work directory already exists: $work" >&2
  exit 1
fi

# The ABI probe asserts Das-specific traffic, so an arbitrary current candidate
# cannot serve as its baseline. Stage the pinned submission without changing HEAD.
baseline_source=$(mktemp -d "${TMPDIR:-/tmp}/consensus-baseline.XXXXXXXX")
trap 'rm -rf -- "$baseline_source"' EXIT
python3 scripts/baseline_source.py --metadata ADAPTER_BASELINE.json \
  --destination "$baseline_source/submission"

bash scripts/setup.sh
python3 scripts/calibrate.py --submission "$baseline_source/submission" --work "$work"
python3 scripts/check_adapter.py --work "$work"
echo "Bundled baseline passed. Calibration and ABI evidence: $work"
echo "Calibration is provisional; official scoring and release gates remain separate."
