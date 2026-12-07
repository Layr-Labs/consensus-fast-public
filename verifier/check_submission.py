"""Check the participant-owned file surface before any candidate code is run.

This is layout validation, not a Lean parser or proof checker. Semantic checks,
exact statements, and axiom restrictions belong to the final checker.
"""
from __future__ import annotations

from pathlib import Path
import re
import stat
import tarfile

MAX_ENTRIES = 1000
MAX_FILE_BYTES = 8 * 1024 * 1024
MAX_TOTAL_BYTES = 32 * 1024 * 1024
MODULE_NAME = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*$")


def check(submission: Path) -> list[str]:
    if submission.is_symlink() or not submission.is_dir():
        return ["submission must be a real directory"]
    problems = []
    total = 0
    for count, path in enumerate(submission.rglob("*"), 1):
        if count > MAX_ENTRIES:
            problems.append("too many submission entries")
            break
        relative = path.relative_to(submission)
        mode = path.lstat().st_mode
        if stat.S_ISDIR(mode):
            if relative.parts[0] != "ConsensusCandidate":
                problems.append(f"unexpected directory: {relative}")
            continue
        if not stat.S_ISREG(mode):
            problems.append(f"non-regular entry: {relative}")
            continue
        size = path.stat().st_size
        total += size
        if size > MAX_FILE_BYTES:
            problems.append(f"file too large: {relative}")
            continue
        if relative != Path("Solution.lean") and not (
                relative.parts[0] == "ConsensusCandidate" and path.suffix == ".lean"):
            problems.append(f"unexpected file: {relative}")
            continue
        if any(not MODULE_NAME.fullmatch(part) for part in relative.with_suffix("").parts):
            problems.append(f"invalid Lean module path: {relative}")
        else:
            # Match the extractor's C path and the package writer's USTAR format.
            # Check the actual slash-split limit, including deeply nested modules,
            # before spending time checking proofs or extracting their executable.
            member = "c/consensus-fast/" + relative.with_suffix(".c").as_posix()
            try:
                tarfile.TarInfo(member).tobuf(format=tarfile.USTAR_FORMAT, encoding="ascii")
            except ValueError:
                problems.append(f"Lean module path exceeds the USTAR archive limit: {relative}; "
                                "shorten the module name or directory path")
        try:
            path.read_text(encoding="utf-8")
        except UnicodeDecodeError:
            problems.append(f"not UTF-8: {relative}")
    if total > MAX_TOTAL_BYTES:
        problems.append("submission exceeds the total byte limit")
    for required in ("Solution.lean", "ConsensusCandidate/Protocol.lean"):
        if not (submission / required).is_file():
            problems.append(f"missing {required}")
    return problems
