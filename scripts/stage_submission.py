#!/usr/bin/env python3
"""Stage only committed regular submission files; optionally enforce the frozen tree."""
from __future__ import annotations

import argparse
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "verifier"))
import check_submission


def git(repo: Path, *arguments: str) -> bytes:
    return subprocess.check_output(["git", "-C", str(repo), *arguments])


def tree(repo: Path) -> dict[str, tuple[str, str]]:
    entries = {}
    for record in git(repo, "ls-tree", "-r", "-z", "--full-tree", "HEAD").split(b"\0"):
        if record:
            metadata, name = record.split(b"\t", 1)
            mode, _, oid = metadata.decode().split()
            entries[name.decode("utf-8")] = (mode, oid)
    return entries


def stage(candidate: Path, destination: Path, trusted: Path | None = None) -> None:
    source = tree(candidate)
    if trusted is not None:
        frozen = lambda entries: {k: v for k, v in entries.items() if not k.startswith("submission/")}
        if frozen(source) != frozen(tree(trusted)):
            raise ValueError("candidate changes organizer-owned files; rebase onto the trusted revision")
    selected = {k: v for k, v in source.items() if k.startswith("submission/")}
    if not selected or len(selected) > check_submission.MAX_ENTRIES:
        raise ValueError("missing or oversized committed submission")
    if destination.exists() or destination.is_symlink():
        raise ValueError("staging destination must not already exist")
    destination.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="stage-", dir=destination.parent) as temporary:
        staged = Path(temporary) / "candidate"
        staged.mkdir()
        total = 0
        for name, (mode, oid) in selected.items():
            if mode not in {"100644", "100755"}:
                raise ValueError(f"non-regular committed submission entry: {name}")
            relative = Path(name).relative_to("submission")
            if relative.is_absolute() or ".." in relative.parts:
                raise ValueError("invalid submission path")
            size = int(git(candidate, "cat-file", "-s", oid))
            total += size
            if size > check_submission.MAX_FILE_BYTES or total > check_submission.MAX_TOTAL_BYTES:
                raise ValueError("committed submission exceeds byte limits")
            path = staged / relative
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(git(candidate, "cat-file", "blob", oid))
        problems = check_submission.check(staged)
        if problems:
            raise ValueError("; ".join(problems))
        shutil.move(str(staged), str(destination))


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--candidate", type=Path, required=True)
    parser.add_argument("--destination", type=Path, required=True)
    parser.add_argument("--check-against", type=Path)
    args = parser.parse_args()
    try:
        stage(args.candidate, args.destination, args.check_against)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        print(f"Submission staging failed: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
