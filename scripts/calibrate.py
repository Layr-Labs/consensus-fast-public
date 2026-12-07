#!/usr/bin/env python3
"""Run the isolated proof/extraction/simulation path on a calibration profile; never write a score."""
from __future__ import annotations
import argparse
import json
from pathlib import Path
import sys
import uuid
ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "scripts"), str(ROOT / "verifier"), str(ROOT / "simulator")]
from common import checked_artifact, write_json
from verify import verify
from evaluate import execute
import isolation
import subprocess
import tarfile


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--submission", type=Path, default=ROOT / "submission")
    parser.add_argument("--profile", type=Path, default=ROOT / "profiles/calibration.json")
    parser.add_argument("--work", type=Path, default=ROOT / ".work" / ("calibration-" + uuid.uuid4().hex))
    args = parser.parse_args()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=False)
    verification = verify(ROOT, args.submission.resolve(), work)
    write_json(work / "verification.json", verification)
    report = {"schema_version": 1, "stage": "calibration", "status": verification["status"],
              "work": str(work), "scored": False}
    try:
        if verification["status"] != "verified":
            report["reason"] = verification.get("reason", "proof did not verify")
        else:
            artifact, _ = checked_artifact(verification, work)
            simulation = execute(ROOT, verification, artifact, args.profile.resolve(), work)
            checked_artifact(verification, work)
            write_json(work / "simulation.json", simulation)
            report.update(status="completed", latency_ns=simulation["latency_ns"],
                          profile_sha256=simulation["profile_sha256"], scenarios=simulation["scenarios"])
    except isolation.Unavailable as error:
        report.update(status="unavailable", reason=str(error))
    except (OSError, ValueError, KeyError, TypeError, tarfile.TarError, subprocess.TimeoutExpired) as error:
        report.update(status="failed", reason=str(error))
    write_json(work / "calibration.json", report)
    print(json.dumps(report, sort_keys=True))
    return 0 if report["status"] == "completed" else 3 if report["status"] == "unavailable" else 1

if __name__ == "__main__":
    raise SystemExit(main())
