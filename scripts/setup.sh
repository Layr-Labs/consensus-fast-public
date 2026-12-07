#!/usr/bin/env bash
# Install/build trusted dependencies. This does not certify the submission.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
installer=""
mathlib_cache=""
cleanup() {
  if [[ -n "$installer" ]]; then
    rm -rf -- "$installer"
  fi
  if [[ -n "$mathlib_cache" ]]; then
    rm -rf -- "$mathlib_cache"
  fi
}
trap cleanup EXIT
if ! command -v python3 >/dev/null 2>&1; then
  echo "Platform preflight failed: Python 3 is required." >&2
  exit 1
fi
python3 scripts/preflight.py --bash-version "$BASH_VERSION"

# The elan release that installs the toolchain manager, and the SHA-256 of its archive
# as published on the release page. Update both together (docs/grader.md#setup-inputs).
ELAN_VERSION="v4.3.0"
ELAN_SHA256="0c71472fa3ac34871dc1e2539993cca222d7656b42a1469f8f8c97c22f9adab2"
if ! command -v elan >/dev/null 2>&1; then
  installer="$(mktemp -d)"
  curl --proto '=https' --tlsv1.2 -sSfL -o "$installer/elan.tar.gz" \
    "https://github.com/leanprover/elan/releases/download/$ELAN_VERSION/elan-x86_64-unknown-linux-gnu.tar.gz"
  if ! printf '%s  %s\n' "$ELAN_SHA256" "$installer/elan.tar.gz" | sha256sum --check --status; then
    echo "The elan $ELAN_VERSION archive does not have the pinned SHA-256; nothing was installed." >&2
    exit 1
  fi
  tar -xzf "$installer/elan.tar.gz" -C "$installer" elan-init
  "$installer/elan-init" -y --default-toolchain none --no-modify-path
fi
# Grading requires this record; it is written again only when the checks below pass.
rm -f .cache/dependencies.json
# Check the toolchain against the reviewed digests in verifier/DEPENDENCIES.json before
# anything runs it. If elan has none, this installs it from the reviewed release archive:
# the archive is checked before it is unpacked, the files before they move into elan's
# directory. Elan's own installer would run the new toolchain before any check.
python3 verifier/dependencies.py toolchain
# The Lean tools below run the checked toolchain, whatever elan's overrides name.
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
# Check the dependency builds, once downloaded, before anything uses them.
mathlib_modules=()
while IFS= read -r module || [[ -n "$module" ]]; do
  [[ -z "$module" ]] || mathlib_modules+=("$module")
done < verifier/mathlib-imports.txt
# The pinned Mathlib cache tool prefers CACHEDIR/curl-7.88.1 over the supported
# system curl. Use a new private cache so no ambient helper can bypass preflight.
mathlib_cache="$(mktemp -d)"
export MATHLIB_CACHE_DIR="$mathlib_cache"
lake exe cache get "${mathlib_modules[@]}"
python3 verifier/dependencies.py packages
lake build Consensus ConsensusTests Consensus.Verifier.Audit
bash verifier/setup_tools.sh
bash simulator/setup.sh
python3 scripts/readiness.py --output results/readiness.json
echo "Dependency setup complete. See results/readiness.json for unfinished integrations."
