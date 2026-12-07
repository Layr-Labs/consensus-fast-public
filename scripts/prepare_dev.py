"""Bind a Yukon dispatch to immutable organizer and candidate commits before staging."""
from __future__ import annotations

import argparse
from pathlib import Path
import re
import subprocess
import sys

from baseline_source import load
from common import digest_paths, write_json
from evaluation_mode import MODES
from stage_submission import git, stage


def full_sha(value: str) -> str:
    if not isinstance(value, str) or not re.fullmatch(r"[0-9a-f]{40}", value):
        raise ValueError("expected a full lowercase 40-hex commit SHA")
    return value


def validate_dispatch(ref: str, candidate_sha: str, submission_ref: str = "") -> None:
    full_sha(candidate_sha)
    if submission_ref and submission_ref != candidate_sha:
        raise ValueError("submission_ref must equal the dispatched github.sha")
    if ref.startswith("yukon/"):
        match = re.fullmatch(r"yukon/baseline/([0-9a-f]{40})/full", ref)
        if not match or match[1] != candidate_sha:
            raise ValueError("Yukon baseline ref must identify the dispatched source SHA and full track")
    elif ref.startswith("submissions/") and not re.fullmatch(r"submissions/[A-Za-z0-9_-]+", ref):
        raise ValueError("invalid Yukon submission ref")
    elif not ref or ref.startswith("refs/"):
        raise ValueError("expected github.ref_name")


def prepare(trusted: Path, candidate: Path, destination: Path, *, trusted_sha: str,
            candidate_sha: str, ref: str, submission_ref: str = "",
            mode: str = "dev") -> dict:
    full_sha(trusted_sha)
    if mode not in MODES:
        raise ValueError("unknown evaluation mode")
    validate_dispatch(ref, candidate_sha, submission_ref)
    for checkout, expected in ((trusted, trusted_sha), (candidate, candidate_sha)):
        if git(checkout, "rev-parse", "HEAD").decode().strip() != expected:
            raise ValueError("checkout differs from its immutable dispatch identity")
    baseline, _ = load(trusted)
    # Baselines and candidates obey the same complete frozen-tree comparison.
    # Only submission/ may differ from the dispatched organizer harness.
    stage(candidate, destination, trusted)
    submission_digest = digest_paths(destination)
    pinned_baseline = (baseline.get("status") == "ready"
                       and submission_digest == baseline["source"]["sha256"])
    return {"schema_version": 1, "mode": mode, "trusted_sha": trusted_sha,
            "candidate_sha": candidate_sha, "dispatch_ref": ref,
            "submission_sha256": submission_digest, "pinned_baseline": pinned_baseline}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--trusted", type=Path, default=Path.cwd())
    parser.add_argument("--candidate", type=Path, required=True)
    parser.add_argument("--destination", type=Path, required=True)
    parser.add_argument("--trusted-sha", required=True)
    parser.add_argument("--candidate-sha", required=True)
    parser.add_argument("--dispatch-ref", required=True)
    parser.add_argument("--submission-ref", default="")
    parser.add_argument("--mode", choices=MODES, default="dev")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    try:
        report = prepare(args.trusted, args.candidate, args.destination,
                         trusted_sha=args.trusted_sha, candidate_sha=args.candidate_sha,
                         ref=args.dispatch_ref, submission_ref=args.submission_ref,
                         mode=args.mode)
        write_json(args.output, report)
        return 0
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        print(f"Submission staging failed: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
