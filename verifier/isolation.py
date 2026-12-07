"""Bounded Docker execution with explicit mounts and no host environment inheritance.

Setup checks locked package inputs and records the image ID and build-input digest.
No untrusted source is run to probe availability. No unsandboxed grading fallback.
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import subprocess
import stat
import time

import dependencies
import grader_image

IMAGE_RECORD = ".cache/grader-image.json"
DEPENDENCY_MANIFEST = "verifier/DEPENDENCIES.json"
DEPENDENCY_RECORD = ".cache/dependencies.json"
MAX_WORK_BYTES = 4 * 1024**3
MAX_WORK_ENTRIES = 50000
MAX_LOG_BYTES = 64 * 1024**2
STAGES = ("trusted", "replay", "proof", "audit", "extract", "compile", "simulate", "probe")


class Unavailable(RuntimeError):
    pass


def container_name(work: Path, stage: str) -> str:
    if stage not in STAGES:
        raise ValueError("unknown isolated stage")
    key = hashlib.sha256(str(work.resolve()).encode()).hexdigest()[:20]
    return f"consensus-fast-{key}-{stage}"


def image(root: Path) -> str:
    try:
        return grader_image.require_image(root)
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        raise Unavailable(f"Run bash verifier/setup_tools.sh to prepare Docker isolation: {error}") from error


def command(root: Path, work: Path, stage: str, argv: list[str],
            mounts: list[tuple[Path, str, bool]], timeout: int, cwd: str) -> list[str]:
    if os.getuid() == 0:
        raise Unavailable("Run grading as an unprivileged host user")
    # Docker rejects --cpus above the daemon's CPU count. Query the daemon,
    # not the client machine: standard runners can have fewer than four CPUs.
    try:
        info = subprocess.run(["docker", "info", "--format", "{{.NCPU}}"],
                              capture_output=True, text=True, timeout=15)
        cpus = int(info.stdout.strip())
        if info.returncode or cpus < 1:
            raise ValueError("invalid Docker CPU count")
    except (OSError, ValueError, subprocess.TimeoutExpired) as error:
        raise Unavailable(f"Cannot determine Docker CPU capacity: {error}") from error
    cmd = ["docker", "run", "--rm", "--init", "--name", container_name(work, stage),
           "--network=none", "--read-only", "--cap-drop=ALL", "--security-opt=no-new-privileges",
           "--pids-limit=256", "--memory=10g", "--memory-swap=10g", f"--cpus={min(4, cpus)}",
           "--user", f"{os.getuid()}:{os.getgid()}",
           "--ulimit", "nofile=1024:1024", "--ulimit", "fsize=1073741824:1073741824",
           "--tmpfs", "/tmp:rw,nosuid,nodev," +
           ("noexec," if stage in {"replay", "audit", "extract", "simulate"} else "") +
           "size=1g", "--workdir", cwd]
    for source, destination, writable in mounts:
        source = source.resolve(strict=True)
        if "," in str(source) or "," in destination or not destination.startswith("/"):
            raise ValueError("unsupported mount path")
        spec = f"type=bind,src={source},dst={destination}"
        cmd.extend(["--mount", spec + ("" if writable else ",readonly")])
    cmd += [image(root), "/usr/bin/timeout", "--signal=TERM", "--kill-after=5", str(timeout), *argv]
    return cmd


def cleanup(work: Path, stages=STAGES) -> None:
    for stage in stages:
        try:
            subprocess.run(["docker", "rm", "-f", container_name(work, stage)],
                           stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=15)
        except (OSError, subprocess.TimeoutExpired):
            pass


def check_work_budget(work: Path, log: Path) -> None:
    """Bound aggregate writable output, without following candidate-created links.

    This is a polling guard with possible overshoot, not a filesystem quota.
    Dedicated grader disks/quotas remain a deployment requirement.
    """
    total = entries = 0
    pending = [work]
    while pending:
        with os.scandir(pending.pop()) as directory:
            for entry in directory:
                entries += 1
                try:
                    info = entry.stat(follow_symlinks=False)
                except FileNotFoundError:
                    continue
                if stat.S_ISDIR(info.st_mode):
                    pending.append(entry.path)
                elif stat.S_ISREG(info.st_mode):
                    total += info.st_size
                if total > MAX_WORK_BYTES or entries > MAX_WORK_ENTRIES:
                    raise ValueError("grading work directory exceeds its output budget")
    if log.exists() and log.stat().st_size > MAX_LOG_BYTES:
        raise ValueError("isolated stage exceeded its log budget")


def run(root: Path, work: Path, stage: str, argv: list[str],
        mounts: list[tuple[Path, str, bool]], log: Path, timeout: int = 900,
        cwd: str = "/project") -> None:
    cmd = command(root, work, stage, argv, mounts, timeout, cwd)
    try:
        with log.open("wb") as output:
            process = subprocess.Popen(cmd, stdin=subprocess.DEVNULL, stdout=output, stderr=subprocess.STDOUT)
            deadline = time.monotonic() + timeout + 20
            try:
                while process.poll() is None:
                    if time.monotonic() >= deadline:
                        raise subprocess.TimeoutExpired(stage, timeout)
                    check_work_budget(work, log)
                    try:
                        process.wait(timeout=0.5)
                    except subprocess.TimeoutExpired:
                        pass
                check_work_budget(work, log)
            finally:
                cleanup(work, (stage,))
                if process.poll() is None:
                    process.kill()
                process.wait(timeout=10)
        if process.returncode in (125, 126, 127):
            with log.open("rb") as output:
                output.seek(max(0, log.stat().st_size - 4096))
                detail = output.read(4096).decode(errors="replace").strip()
            raise Unavailable(f"{stage} could not start in Docker; see {log.name}: {detail}")
        if process.returncode in (124, 137):
            raise subprocess.TimeoutExpired(stage, timeout)
        if process.returncode:
            raise ValueError(f"{stage} failed (exit {process.returncode}); see {log.name}")
    finally:
        cleanup(work, (stage,))


def verified_dependencies(root: Path, prefix: Path) -> None:
    """Setup checked this toolchain and these dependency builds against the reviewed digests."""
    try:
        record = json.loads((root / DEPENDENCY_RECORD).read_text())
        manifest = hashlib.sha256((root / DEPENDENCY_MANIFEST).read_bytes()).hexdigest()
        if record.get("manifest_sha256") != manifest:
            raise ValueError("they were checked against another manifest")
        if record.get("toolchain") != str(prefix):
            raise ValueError(f"the checked toolchain is not {prefix}")
        if record.get("packages") != str((root / ".lake/packages").resolve()):
            raise ValueError("the dependency builds were not checked")
    except (OSError, ValueError, AttributeError) as error:
        raise Unavailable("Run bash scripts/setup.sh to check the toolchain and dependency builds "
                          f"against {DEPENDENCY_MANIFEST}: {error}") from error


def lean_prefix(root: Path) -> Path:
    """The toolchain directory that setup checked, found from `lean-toolchain` as elan names
    it. Nothing runs here, and the record of setup's check comes before any other use."""
    try:
        prefix = dependencies.toolchain_prefix(root)
    except (OSError, LookupError) as error:
        raise Unavailable(f"The pinned Lean toolchain is unknown: {error}") from error
    verified_dependencies(root, prefix)
    if not (prefix / "bin/lean").is_file():
        raise Unavailable("Invalid Lean toolchain directory")
    return prefix


def project_mounts(root: Path, project: Path, output: Path, *,
                   writable_build: bool = True) -> list[tuple[Path, str, bool]]:
    """Sources and dependencies are read-only; only per-run build/output directories are writable."""
    build = project / ".lake/build"
    build.mkdir(parents=True, exist_ok=True)
    (project / ".lake/packages").mkdir(exist_ok=True)
    # Lake's config cache must exist before making the project itself immutable.
    return [(project, "/project", False), (build, "/project/.lake/build", writable_build),
            (root / ".lake/packages", "/project/.lake/packages", False),
            (lean_prefix(root), "/opt/lean", False), (output, "/output", True)]
