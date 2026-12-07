#!/usr/bin/env python3
"""Validate a verified C package, execute the fixed suite, and report all-run compliance."""
from __future__ import annotations
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tarfile
ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "scripts"), str(ROOT / "verifier"), str(ROOT / "simulator")]
from common import checked_artifact, read_object, validate_report, exit_code, write_json
from evaluate import execute
import isolation


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verification", type=Path, required=True)
    parser.add_argument("--profile", type=Path, required=True)
    parser.add_argument("--work", type=Path, required=True)
    args = parser.parse_args()
    report = {"schema_version": 1, "stage": "simulation", "status": "failed"}
    try:
        verification = read_object(args.verification)
        validate_report(verification, "verification")
        if verification["status"] != "verified":
            raise ValueError("simulation requires a verified protocol")
        artifact, _ = checked_artifact(verification, args.work)
        report = execute(ROOT, verification, artifact, args.profile, args.work)
        checked_artifact(verification, args.work)
    except isolation.Unavailable as error:
        report.update(status="unavailable", reason=str(error))
    except subprocess.TimeoutExpired as error:
        report.update(status="timeout", reason=str(error))
    except (OSError, ValueError, KeyError, TypeError, tarfile.TarError) as error:
        report.update(status="failed", reason=str(error))
    write_json(args.work / "simulate.log", report)
    print(json.dumps(report, sort_keys=True))
    return exit_code(report["status"])

if __name__ == "__main__":
    raise SystemExit(main())
