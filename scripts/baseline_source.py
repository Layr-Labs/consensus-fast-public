#!/usr/bin/env python3
"""Validate and stage the bundled paper baseline without Git history or network access."""
from __future__ import annotations

import argparse
from pathlib import Path
import re
import shutil
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "verifier"))
import check_submission

from common import MAX_SCORE, contract_digest, digest_paths, read_object

SOURCE_PATH = "baseline/submission"
METADATA = {"BASELINE.json": "mvp", "ADAPTER_BASELINE.json": "dev"}


class PendingReceipt(ValueError):
    """Source may be pinned before its isolated measurement has completed."""


def load(root: Path, metadata: str = "BASELINE.json") -> tuple[dict, Path]:
    """Check the entire source fixture, including path components and file layout."""
    if metadata not in METADATA:
        raise ValueError("unknown baseline metadata")
    metadata_path = root / metadata
    if metadata_path.is_symlink():
        raise ValueError("symlinked baseline metadata")
    baseline = read_object(metadata_path)
    if type(baseline.get("schema_version")) is not int or baseline["schema_version"] != 2:
        raise ValueError("unsupported baseline schema_version")
    if baseline.get("scope") != METADATA[metadata]:
        raise ValueError("unexpected baseline scope")
    if baseline.get("status") not in ("pending", "ready"):
        raise ValueError("unknown baseline status")
    source = baseline.get("source")
    if (not isinstance(source, dict) or source.get("kind") != "bundled"
            or source.get("path") != SOURCE_PATH):
        raise ValueError(f"baseline source must be bundled at {SOURCE_PATH}")
    expected = source.get("sha256")
    if not isinstance(expected, str) or not re.fullmatch(r"[0-9a-f]{64}", expected):
        raise ValueError("baseline submission digest is not pinned")
    selected = root / SOURCE_PATH
    for path in (selected.parent, selected):
        if path.is_symlink() or not path.is_dir():
            raise ValueError(f"missing or symlinked baseline source: {path}")
    problems = check_submission.check(selected)
    if problems:
        raise ValueError("invalid baseline submission: " + "; ".join(problems))
    if digest_paths(selected) != expected:
        raise ValueError(f"bundled baseline submission differs from {metadata}")
    return baseline, selected


def require_receipt(root: Path, baseline: dict, profile_path: Path) -> None:
    """Reject absent or stale measurements before attempting a baseline replay."""
    if baseline.get("status") != "ready":
        raise PendingReceipt("baseline result is pending an isolated measurement")
    score = baseline.get("score")
    if type(score) is not int or not 0 <= score <= MAX_SCORE:
        raise ValueError("baseline score has not been recorded")
    if baseline.get("seeds") != "public":
        raise ValueError("baseline receipt must use public seeds")
    profile = read_object(profile_path)
    if (baseline.get("profile_id") != profile.get("id")
            or baseline.get("profile_sha256") != digest_paths(profile_path.parent)):
        raise ValueError("baseline evaluation profile differs from the current profile")
    if baseline.get("contract_sha256") != contract_digest(root):
        raise ValueError("baseline organizer contract differs from the current contract")
    evidence = baseline.get("evidence")
    expected = {"submission_sha256": baseline["source"]["sha256"],
                "contract_sha256": baseline["contract_sha256"],
                "profile_sha256": baseline["profile_sha256"], "seeds": "public"}
    if not isinstance(evidence, dict) or any(evidence.get(k) != v for k, v in expected.items()):
        raise ValueError("baseline receipt differs from its pinned inputs")
    if (not isinstance(evidence, dict) or evidence.get("verification") != "verified"
            or evidence.get("profile_compliant") is not True
            or evidence.get("evaluation_mode") != "official"
            or type(evidence.get("scenarios")) is not int or evidence["scenarios"] != 4
            or type(evidence.get("executions")) is not int or evidence["executions"] != 84
            or not isinstance(evidence.get("artifact_sha256"), str)
            or not re.fullmatch(r"[0-9a-f]{64}", evidence["artifact_sha256"])):
        raise ValueError("baseline lacks a verified, compliant 84-execution MVP receipt")


def stage(root: Path, destination: Path, metadata: str = "BASELINE.json") -> dict:
    """Copy only checked data into a fresh directory and verify the copied bytes."""
    baseline, source = load(root, metadata)
    if destination.resolve().is_relative_to(source.resolve()):
        raise ValueError("baseline staging destination must be outside the source fixture")
    if destination.exists() or destination.is_symlink():
        raise ValueError("baseline staging destination must not already exist")
    destination.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="baseline-", dir=destination.parent) as temporary:
        staged = Path(temporary) / "submission"
        shutil.copytree(source, staged, symlinks=True)
        problems = check_submission.check(staged)
        if problems or digest_paths(staged) != baseline["source"]["sha256"]:
            raise ValueError("baseline source changed during staging")
        shutil.move(str(staged), str(destination))
    return baseline


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--metadata", choices=tuple(METADATA), default="BASELINE.json")
    parser.add_argument("--destination", type=Path, required=True)
    args = parser.parse_args()
    try:
        baseline = stage(ROOT, args.destination, args.metadata)
        print("Staged bundled baseline " + baseline["source"]["sha256"])
        return 0
    except (OSError, ValueError, TypeError) as error:
        print(f"Baseline staging failed: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
