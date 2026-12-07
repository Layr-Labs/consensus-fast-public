#!/usr/bin/env python3
"""Evaluate the pinned starter submission using the current organizer harness."""
from __future__ import annotations

import argparse
from pathlib import Path
import subprocess
import sys
import uuid

from baseline_source import PendingReceipt, load, require_receipt, stage
from common import read_object
from evaluation_mode import MODES, paths

ROOT = Path(__file__).resolve().parents[1]


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=MODES, default="official")
    parser.add_argument("--work", type=Path, help="fresh directory for evaluation evidence")
    args = parser.parse_args()
    (ROOT / "scripts/score.json").unlink(missing_ok=True)
    try:
        profile_path, _, _ = paths(ROOT, args.mode)
        baseline, _ = load(ROOT)
        require_receipt(ROOT, baseline, profile_path)
        destination = ROOT / ".work" / f"baseline-{uuid.uuid4().hex}"
        if stage(ROOT, destination) != baseline:
            raise ValueError("baseline metadata changed during staging")
        command = [sys.executable, str(ROOT / "scripts/run.py"),
                   "--mode", args.mode, "--submission", str(destination)]
        if args.work:
            command.extend(("--work", str(args.work)))
        process = subprocess.run(command, check=False)
        if process.returncode:
            (ROOT / "scripts/score.json").unlink(missing_ok=True)
            return process.returncode
        actual = read_object(ROOT / "scripts/score.json")
        if (type(baseline.get("score")) is not int or type(actual.get("score")) is not int
                or actual["score"] != baseline["score"]):
            raise ValueError("baseline score differs from the recorded result")
        metrics = actual.get("metrics")
        if not isinstance(metrics, dict):
            raise ValueError("baseline runner returned malformed score metrics")
        if metrics.get("profile_sha256") != baseline["profile_sha256"]:
            raise ValueError("baseline evaluation profile differs from the recorded profile")
        if metrics.get("seeds") != baseline.get("seeds"):
            raise ValueError("baseline seed mode differs from the recorded receipt")
        if (metrics.get("contract_sha256") != baseline.get("contract_sha256")
                or metrics.get("mode") != args.mode):
            raise ValueError("baseline organizer contract or evaluation mode differs")
        if (metrics.get("submission_sha256") != baseline["source"]["sha256"]
                or metrics.get("verified") is not True
                or metrics.get("profile_compliant") is not True):
            raise ValueError("baseline score is not bound to the verified bundled submission")
        # Artifacts may differ across host builds; the runner checks the exact artifact
        # between proof and simulation. Its original digest remains receipt evidence.
        if load(ROOT)[0] != baseline:
            raise ValueError("baseline metadata changed during evaluation")
        return 0
    except PendingReceipt as error:
        print(f"Baseline is unavailable: {error}", file=sys.stderr)
        return 3
    except (OSError, ValueError, TypeError, AttributeError, KeyError,
            subprocess.CalledProcessError) as error:
        (ROOT / "scripts/score.json").unlink(missing_ok=True)
        print(f"Baseline check failed: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
