#!/usr/bin/env python3
"""Copy bounded, regular host-stage reports into a fresh CI upload directory.

Never recurse into candidate projects, build trees, extraction output, or simulation
output. Open every source component without following symlinks, and never block on
FIFOs. The fresh destination is outside all candidate container mounts.
"""
from __future__ import annotations

import argparse
from contextlib import contextmanager
import json
import os
from pathlib import Path
import re
import stat

MAX_FILE_BYTES = 2 * 1024 * 1024
MAX_TOTAL_BYTES = 16 * 1024 * 1024
MAX_RUNS = 256
MAX_STAGE_ENTRIES = 256
REPORTS = ("readiness.json", "dispatch.json", "evaluation.json", "verification.json",
           "simulation.json", "pytest.log")
STAGE_FILES = {"verification.json", "simulation.json", "calibration.json", "proof.json",
               "trusted-build.log", "proof-build.log", "replay.log", "proof-audit.log",
               "extraction.log", "verify.log",
               "verification.stderr.log", "simulation.stderr.log", "c-build.log",
               "adapter-tests.log", "build.log", "audit.log"}


@contextmanager
def directory(root_fd: int, parts: tuple[str, ...]):
    fd = os.dup(root_fd)
    try:
        for part in parts:
            child = os.open(part, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=fd)
            os.close(fd)
            fd = child
        yield fd
    finally:
        os.close(fd)


def read_regular(root_fd: int, path: Path) -> bytes:
    with directory(root_fd, path.parts[:-1]) as parent:
        fd = os.open(path.name, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=parent)
    with os.fdopen(fd, "rb") as source:
        info = os.fstat(source.fileno())
        if not stat.S_ISREG(info.st_mode) or info.st_nlink != 1:
            raise ValueError("not a regular, singly linked file")
        if info.st_size > MAX_FILE_BYTES:
            raise ValueError("file exceeds size limit")
        data = source.read(MAX_FILE_BYTES + 1)
        if len(data) > MAX_FILE_BYTES:
            raise ValueError("file exceeds size limit")
        return data


def collect(root: Path, destination: Path) -> dict:
    destination.mkdir(exist_ok=False)
    manifest = {"copied": [], "skipped": []}
    paths = [Path("results") / name for name in REPORTS]
    root_fd = os.open(root, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        try:
            with directory(root_fd, (".work",)) as work_fd:
                with os.scandir(work_fd) as entries:
                    for index, entry in enumerate(entries):
                        if index >= MAX_RUNS:
                            manifest["skipped"].append({"path": ".work", "reason": "run limit reached"})
                            break
                        if not entry.is_dir(follow_symlinks=False):
                            continue
                        try:
                            with directory(work_fd, (entry.name,)) as run_fd:
                                # Only direct host-stage files; no recursive artifact discovery.
                                for name in sorted(STAGE_FILES):
                                    paths.append(Path(".work") / entry.name / name)
                                with os.scandir(run_fd) as logs:
                                    for log_index, log in enumerate(logs):
                                        if log_index >= MAX_STAGE_ENTRIES:
                                            manifest["skipped"].append({"path": f".work/{entry.name}",
                                                                        "reason": "stage entry limit reached"})
                                            break
                                        if re.fullmatch(r"simulate-[a-zA-Z0-9_-]{1,80}\.log", log.name):
                                            paths.append(Path(".work") / entry.name / log.name)
                        except OSError as error:
                            manifest["skipped"].append({"path": f".work/{entry.name}", "reason": str(error)})
        except FileNotFoundError:
            pass
        except OSError as error:
            manifest["skipped"].append({"path": ".work", "reason": str(error)})
        total = 0
        for path in paths:
            try:
                data = read_regular(root_fd, path)
                if total + len(data) > MAX_TOTAL_BYTES:
                    raise ValueError("total upload size limit reached")
            except FileNotFoundError:
                continue
            except (OSError, ValueError) as error:
                manifest["skipped"].append({"path": path.as_posix(), "reason": str(error)})
                continue
            # Destination failures must fail collection so CI never uploads partial copies.
            target = destination / path
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
            total += len(data)
            manifest["copied"].append(path.as_posix())
    finally:
        os.close(root_fd)
    (destination / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    return manifest


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1])
    args = parser.parse_args()
    # CI only uploads this newly created directory, never original candidate paths.
    collect(args.root, args.root / "diagnostics")


if __name__ == "__main__":
    main()
