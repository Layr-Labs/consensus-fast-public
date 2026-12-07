"""Shared report and artifact plumbing. No proof or simulation implementation."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re
import stat

SCHEMA_VERSION = 1
MAX_SCORE = 2**53 - 1


def read_object(path: Path) -> dict:
    value = json.loads(path.read_text())
    if not isinstance(value, dict):
        raise ValueError(f"{path.name} must contain a JSON object")
    return value


def write_json(path: Path, value: dict) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_text(json.dumps(value, sort_keys=True, indent=2, allow_nan=False) + "\n")
    temporary.replace(path)


def digest_paths(root: Path, names: tuple[str, ...] | None = None) -> str:
    """Hash file names and contents; reject symlinks and special files."""
    digest = hashlib.sha256()
    inputs = [root / name for name in names] if names else [root]
    files: list[Path] = []
    for entry in inputs:
        if entry.is_symlink() or not entry.exists():
            raise ValueError(f"missing or symlinked input: {entry}")
        if entry.is_dir():
            files.extend(entry.rglob("*"))
        else:
            files.append(entry)
    for path in sorted(set(files)):
        mode = path.lstat().st_mode
        if stat.S_ISDIR(mode):
            continue
        if not stat.S_ISREG(mode):
            raise ValueError(f"non-regular input: {path}")
        name = path.relative_to(root).as_posix().encode()
        content = path.read_bytes()
        digest.update(len(name).to_bytes(8, "big") + name)
        digest.update(len(content).to_bytes(8, "big") + content)
    return digest.hexdigest()


def contract_digest(root: Path) -> str:
    names = ["Consensus", "Consensus.lean", "ConsensusTests.lean", "lean-toolchain",
             "lakefile.lean", "lake-manifest.json", "verifier/Challenge.lean.in",
             "verifier/comparator.json", "verifier/verify.py", "verifier/check_submission.py",
             "verifier/mathlib-imports.txt", "scripts/check_proof.py", "scripts/common.py",
             "verifier/executable_policy.py", "verifier/isolation.py", "verifier/Dockerfile",
             "verifier/dependencies.py", "verifier/DEPENDENCIES.json",
             "verifier/grader_image.py", "verifier/IMAGE.json", "verifier/IMAGE_PACKAGES.tsv",
             "verifier/setup_tools.sh",
             "simulator/UPSTREAM.json", "simulator/adapter", "simulator/protocol_package.py",
             "simulator/ORGANIZER_C.json", "simulator/evaluate.py", "simulator/run.py", "simulator/setup.sh",
             "simulator/object_cache.py", "simulator/OBJECTS.json"]
    names.extend(("scripts/run.py", "scripts/preflight.py", "scripts/evaluation_mode.py", "scripts/stage_submission.py"))
    names.extend(("verifier/Replay.lean", "verifier/stage_artifacts.py"))
    upstream = read_object(root / "simulator/UPSTREAM.json")
    for entry in upstream["files"]:
        name = entry["path"]
        if not isinstance(name, str) or not name.startswith("simulator/") or ".." in Path(name).parts:
            raise ValueError("invalid upstream source manifest")
        names.append(name)
    return digest_paths(root, tuple(names))


def validate_report(report: dict, stage: str) -> None:
    allowed = {"unavailable", "policy_rejected", "rejected", "timeout", "failed"}
    allowed.add("verified" if stage == "verification" else "completed")
    if (type(report.get("schema_version")) is not int or report["schema_version"] != SCHEMA_VERSION
            or report.get("stage") != stage or report.get("status") not in allowed):
        raise ValueError(f"invalid {stage} report")


def checked_artifact(report: dict, work: Path) -> tuple[Path, str]:
    """The checker must produce an artifact inside this run's work directory."""
    artifact = report.get("protocol_artifact")
    if not isinstance(artifact, dict):
        raise ValueError("verified report lacks protocol_artifact")
    name, expected = artifact.get("path"), artifact.get("sha256")
    if not isinstance(name, str) or not isinstance(expected, str):
        raise ValueError("invalid protocol_artifact")
    relative = Path(name)
    if relative.is_absolute() or ".." in relative.parts:
        raise ValueError("protocol artifact must be relative to the run directory")
    path = work / relative
    for parent in (path, *path.parents):
        if parent == work:
            break
        if parent.is_symlink():
            raise ValueError("symlinked protocol artifact")
    if not path.is_file() or not path.resolve().is_relative_to(work.resolve()):
        raise ValueError("missing or escaping protocol artifact")
    h = hashlib.sha256()
    with path.open("rb") as source:
        for block in iter(lambda: source.read(1024 * 1024), b""):
            h.update(block)
    actual = h.hexdigest()
    if actual != expected:
        raise ValueError("protocol artifact digest mismatch")
    return path, actual


def exit_code(status: str) -> int:
    if status in {"verified", "completed"}:
        return 0
    return 3 if status == "unavailable" else 1


DURATION = re.compile(r"(0|[1-9][0-9]{0,17})(ns|us|ms|s)")
DURATION_UNITS = {"ns": 1, "us": 10**3, "ms": 10**6, "s": 10**9}


def duration_ns(text) -> int:
    """A scenario duration in integer nanoseconds.

    Only a decimal integer with a lower-case unit is accepted. The engine reads
    more spellings; a floor derived here must not depend on reading them alike.
    """
    match = DURATION.fullmatch(text) if isinstance(text, str) else None
    if not match:
        raise ValueError("unsupported duration; write an integer with ns, us, ms or s")
    value = int(match[1]) * DURATION_UNITS[match[2]]
    if value > MAX_SCORE:
        raise ValueError("duration exceeds the safe integer range")
    return value


def latency_floor_ns(profile_path: Path) -> tuple[int, dict[str, int]]:
    """The least latency any execution of a profile can have, per scenario and aggregated.

    A scoring rule: `initialization_ns + delta`, one propagation delay of the
    scenario. It is a plausibility check on reported timestamps. It does not show
    that nodes exchanged a message. Transmission and processing times are left out.
    """
    profile = read_object(profile_path)
    initialization = profile.get("initialization_ns")
    scenarios = profile.get("scenarios")
    if (type(initialization) is not int or not 0 <= initialization <= MAX_SCORE
            or not isinstance(scenarios, list) or not scenarios):
        raise ValueError("profile lacks the data of a latency floor")
    floors = {}
    for scenario in scenarios:
        sid, name = (scenario.get("id"), scenario.get("path")) if isinstance(scenario, dict) else (None, None)
        if (not isinstance(sid, str) or sid in floors or not isinstance(name, str)
                or not re.fullmatch(r"scenarios/[a-z0-9_-]+\.cfg", name)):
            raise ValueError("invalid scenario in profile")
        source = profile_path.parent / name
        if source.is_symlink() or not source.is_file():
            raise ValueError("missing or symlinked scenario")
        delta = None
        for line in source.read_text().splitlines():
            key, sep, value = line.split("#", 1)[0].partition("=")
            if sep and key.strip() == "delta":
                if delta is not None:
                    raise ValueError("duplicate scenario delta")
                delta = duration_ns(value.strip())
        if delta is None:
            raise ValueError("scenario does not state its propagation delay")
        floors[sid] = initialization + delta
    total = sum(floors.values())
    return -(-total // len(floors)), floors


def validate_schema(value: dict, name: str) -> None:
    if type(value.get("schema_version")) is not int or value["schema_version"] != SCHEMA_VERSION:
        raise ValueError(f"unsupported {name} schema_version")


def profile_ready(profile: dict) -> bool:
    # Schema 2 adds decoys, behaviour weights and seeds from the grading key
    # (simulator/README.md); the simulator validates either schema in full.
    if type(profile.get("schema_version")) is not int or profile["schema_version"] not in (1, 2):
        raise ValueError("unsupported profile schema_version")
    if profile.get("status") != "ready":
        return False
    score = profile.get("score")
    if not isinstance(score, dict) or score.get("unit") != "ns":
        raise ValueError("profile must define its score in integer nanoseconds")
    if not all(isinstance(score.get(key), str) and score[key] for key in ("metric", "aggregation")):
        raise ValueError("profile metric and aggregation must be specified")
    if (not isinstance(profile.get("scenarios"), list) or not profile["scenarios"]
            or not isinstance(profile.get("costs"), dict) or not profile["costs"]
            or not isinstance(profile.get("unfinished_runs"), str) or not profile["unfinished_runs"]):
        raise ValueError("profile scenarios, costs, and unfinished-run policy must be specified")
    return True
