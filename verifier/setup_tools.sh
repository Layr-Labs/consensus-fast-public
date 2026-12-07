#!/usr/bin/env bash
# Downloads are checked before a minimal, network-disabled image build.
set -euo pipefail
cd "$(dirname "$0")/.."
command -v docker >/dev/null || { echo 'Docker is required for isolated grading.' >&2; exit 1; }
python3 verifier/grader_image.py setup
