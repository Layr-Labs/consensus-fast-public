"""Staging of a submission into the contest workspace.

Shared by scripts/check_submission.py and extraction/extract_c.py, so that the checker and the
extraction build exactly the same thing.

A submission is a directory with a `Protocol.lean` and, optionally, further `.lean` files. In the
workspace

  Protocol.lean        goes to  Submission/Protocol.lean       (module Submission.Protocol)
  every other .lean    goes to  AsyncLean/Specs/<same path>    (module AsyncLean.Specs.<...>)

next to the framework's own interface modules. Those framework modules belong to the workspace: a
submission may carry copies of them, but only identical ones, and the workspace's copies are the ones
that are built.
"""

import shutil
from pathlib import Path

# Interface modules of the framework that live in AsyncLean/Specs/ of the contest workspace.
FRAMEWORK_SPECS = ("CRH.lean", "MVA.lean", "SecretSharing.lean")
SPECS_DIR = Path("AsyncLean") / "Specs"
ENTRY_FILE = "Protocol.lean"


def lean_files(sub: Path):
    """Regular, non-hidden .lean files of a submission, sorted."""
    out = []
    for p in sorted(sub.rglob("*.lean")):
        rel = p.relative_to(sub)
        if p.is_symlink() or not p.is_file() or any(part.startswith(".") for part in rel.parts):
            continue
        out.append(p)
    return out


def framework_problems(ws: Path, sub: Path) -> list:
    """Problems with the submission's copies of framework modules (they must be identical)."""
    problems = []
    for name in FRAMEWORK_SPECS:
        trusted = ws / SPECS_DIR / name
        if not trusted.is_file():
            problems.append(f"contest workspace is incomplete: {SPECS_DIR / name} is missing")
            continue
        mine = sub / name
        if mine.is_file() and mine.read_bytes() != trusted.read_bytes():
            problems.append(f"{name}: differs from the framework's {SPECS_DIR / name}; "
                            "a submission cannot change framework modules")
    return problems


def _clear(directory: Path, keep) -> None:
    directory.mkdir(parents=True, exist_ok=True)
    for child in directory.iterdir():
        if child.name in keep:
            continue
        if child.is_dir() and not child.is_symlink():
            shutil.rmtree(child)
        else:
            child.unlink()


def stage(ws: Path, sub: Path) -> dict:
    """Copy the submission into the workspace. Returns a summary."""
    specs = ws / SPECS_DIR
    slot = ws / "Submission"
    _clear(specs, set(FRAMEWORK_SPECS))
    _clear(slot, {"README.md"})
    staged, framework_copies, entry = [], [], False
    for f in lean_files(sub):
        rel = f.relative_to(sub)
        name = rel.as_posix()
        if name == ENTRY_FILE:
            shutil.copyfile(f, slot / ENTRY_FILE)
            entry = True
        elif name in FRAMEWORK_SPECS:
            framework_copies.append(name)
        else:
            dst = specs / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(f, dst)
            staged.append(name)
    return {"entry_file": entry, "protocol_modules": staged, "framework_copies_ignored": framework_copies}
