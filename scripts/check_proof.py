#!/usr/bin/env python3
"""Validate trusted Lean source against the frozen certificate; never emit a score.

Maintainer use only: Lean elaboration and module initialization can execute code.
This command is not the isolated competition grader.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import uuid

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "verifier"))
from common import contract_digest, digest_paths, write_json
from check_submission import check
import executable_policy
import verify
from verify import build_project, require_audit_reports, TRUSTED_FILES


def run_logged(command: list[str], project: Path, log: Path, timeout: int) -> None:
    environment = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH"):
        environment.pop(key, None)
    with log.open("w") as output:
        process = subprocess.Popen(command, cwd=project, env=environment,
                                   stdout=output, stderr=subprocess.STDOUT,
                                   start_new_session=True)
        try:
            result = process.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL)
            process.wait()
            raise
    if result:
        raise ValueError(f"command failed ({result}); see {log}")


def validate(trusted: Path, source: Path, work: Path, timeout: int = 900) -> dict:
    report = {"schema_version": 1, "stage": "proof_validation", "status": "failed"}
    work.mkdir(parents=True, exist_ok=True)
    try:
        # The same file and source policy as the grader, before Lean runs on the host:
        # source this command would elaborate cannot hold what the grader rejects.
        problems = check(source) or executable_policy.check(source)
        if problems:
            report.update(status="policy_rejected", problems=problems)
        else:
            report.update(submission_sha256=digest_paths(source),
                          contract_sha256=contract_digest(trusted))
            project = build_project(trusted, source, work)
            # Copy only organizer dependency caches. Never accept compiled candidate modules.
            # Copy-on-write where available; no links to writable caches in another project.
            packages = trusted / ".lake/packages"
            if packages.is_dir():
                (project / ".lake").mkdir(exist_ok=True)
                subprocess.run(["cp", "-a", "--reflink=auto", str(packages),
                                str(project / ".lake/packages")], check=True)
            frozen = (*TRUSTED_FILES, "Consensus", "simulator/adapter")
            expected = digest_paths(project, frozen)
            run_logged(["lake", "build", "Solution", "Consensus.Verifier.Audit", "ConsensusSim.Adapter"],
                       project, work / "build.log", timeout)
            run_logged(["lake", "env", "lean", "--trust=0", "-M", "8192",
                        "Consensus/Challenge.lean"], project, work / "audit.log", timeout)
            if digest_paths(project, frozen) != expected:
                raise ValueError("trusted staged sources changed during validation")
            if digest_paths(project / "submission") != report["submission_sha256"]:
                raise ValueError("candidate sources changed during validation")
            if contract_digest(trusted) != report["contract_sha256"]:
                raise ValueError("organizer sources changed during validation")
            require_audit_reports(work / "audit.log")
            report.update(status="proof_checked", isolation="trusted_source_only",
                          audit_log=str(work / "audit.log"))
    except subprocess.TimeoutExpired:
        report.update(status="timeout", reason="proof validation exceeded its time limit")
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        report.update(status="failed", reason=str(error))
    write_json(work / "proof.json", report)
    return report


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--trusted-source", action="store_true", required=True,
                        help="acknowledge that the selected source may execute Lean metaprograms")
    parser.add_argument("--source", type=Path, default=ROOT / "submission")
    parser.add_argument("--trusted", type=Path, default=ROOT)
    parser.add_argument("--work", type=Path, default=ROOT / ".work" / uuid.uuid4().hex)
    parser.add_argument("--timeout", type=int, default=900)
    args = parser.parse_args()
    report = validate(args.trusted.resolve(), args.source.absolute(), args.work.resolve(), args.timeout)
    print(json.dumps(report, sort_keys=True))
    return 0 if report["status"] == "proof_checked" else 1


if __name__ == "__main__":
    raise SystemExit(main())
