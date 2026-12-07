#!/usr/bin/env python3
"""Verify, simulate, check compliance, then write the measured latency score.

Exit 0: scored; 3: an integration is unavailable; 1: rejected or failed.
Official MVP and local dev modes use the same frozen v5 benchmark. Hosted grading
requires a key in its workflow; direct local runs retain public development seeds.
"""
from __future__ import annotations

import argparse
import json
import math
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import time
import uuid

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "verifier"))
import check_submission
import isolation
from common import (MAX_SCORE, checked_artifact, contract_digest, digest_paths,
                    exit_code, profile_ready, read_object, validate_report, write_json)

from evaluation_mode import MODES, pipeline_ready, paths
from preflight import UnsupportedHost, require_host

# What the simulator does to a run with the grading key when the run ends. Its directory
# goes first, so that no other module named `evaluate` on the search path is taken instead.
sys.path.insert(0, str(ROOT / "simulator"))
from evaluate import SEED_KEY_ENV, scrub_work

# Wall-clock budgets of the two stages, in seconds. The simulation budget covers the
# C build and the budget of every scenario of the profile, with cleanup headroom.
TIMEOUTS = {"verification": 3900, "simulation": 8100}
MAX_REPORT_BYTES = 1024 * 1024


def invoke(command: list[str], stage: str, work: Path) -> dict:
    output = work / f"{stage}.stdout.json"
    log = work / f"{stage}.stderr.log"
    # Only the simulator computes seeds: no other component is given the grading key.
    environment = None if stage == "simulation" else {
        name: value for name, value in os.environ.items() if name != SEED_KEY_ENV}
    try:
        with output.open("w") as stdout, log.open("w") as stderr:
            # Components may spawn Lean, compiler, or simulator subprocesses.
            # Reap the component and stop its whole group before inspecting output.
            try:
                with subprocess.Popen(command, stdin=subprocess.DEVNULL, stdout=stdout, stderr=stderr,
                                      start_new_session=True, env=environment) as process:
                    try:
                        process.wait(timeout=TIMEOUTS[stage])
                    finally:
                        try:
                            os.killpg(process.pid, signal.SIGKILL)
                        except ProcessLookupError:
                            pass
                        isolation.cleanup(work)
            finally:
                # The simulator removes the seeds of a run with the grading key when the
                # run ends. A simulator that was stopped from here removed nothing, so
                # the same cleaning runs once more, after the component and its
                # containers are gone. This covers a timeout and an interrupt.
                if stage == "simulation" and os.environ.get(SEED_KEY_ENV):
                    scrub_work(work)
        if output.stat().st_size > MAX_REPORT_BYTES:
            raise ValueError("component report exceeds the size limit")
        report = read_object(output)
        validate_report(report, stage)
        if process.returncode != exit_code(report["status"]):
            raise ValueError("component exit code disagrees with its report")
        return report
    except subprocess.TimeoutExpired:
        return {"schema_version": 1, "stage": stage, "status": "timeout",
                "reason": f"{stage} exceeded its wall-clock budget", "budget_seconds": TIMEOUTS[stage]}
    except (OSError, ValueError, TypeError) as error:
        return {"schema_version": 1, "stage": stage, "status": "failed", "reason": str(error)}


def evaluate(root: Path, submission: Path, work: Path, results: Path, mode: str = "official") -> int:
    score_path = root / "scripts/score.json"
    final = {"schema_version": 1, "stage": "verification", "status": "failed",
             "mode": mode, "work": str(work)}
    try:
        score_path.unlink(missing_ok=True)
        results.mkdir(parents=True, exist_ok=True)
        for name in ("verification.json", "simulation.json", "evaluation.json"):
            (results / name).unlink(missing_ok=True)
        work.mkdir(parents=True, exist_ok=False)
        profile_path, _, _ = paths(root, mode)
        problems = check_submission.check(submission)
        if problems:
            final.update(status="policy_rejected", problems=problems)
            return finish(final, results, score_path)
        expected = {"submission_sha256": digest_paths(submission),
                    "contract_sha256": contract_digest(root)}
        start = time.monotonic()
        verification = invoke(["bash", str(root / "verifier/check.sh"), "--local", str(submission),
                               "--trusted", str(root), "--work", str(work)], "verification", work)
        # The time each stage took is reported with the digests of what was evaluated,
        # also for a run that failed or ran out of time: every exit from here on reports
        # what `final` has gathered.
        costs = {"verification_seconds": time.monotonic() - start}
        final.update(expected, **tenths(costs))
        write_json(results / "verification.json", verification)
        write_json(work / "verification.json", verification)
        validate_report(verification, "verification")
        if verification["status"] != "verified":
            return finish({**expected, **verification, **tenths(costs)}, results, score_path)
        if any(verification.get(key) != value for key, value in expected.items()):
            raise ValueError("verification does not match the submitted sources and contract")
        if (digest_paths(submission) != expected["submission_sha256"]
                or contract_digest(root) != expected["contract_sha256"]):
            raise ValueError("verified inputs changed before simulation")
        _, artifact_sha256 = checked_artifact(verification, work)
        final["stage"] = "profile"
        profile = read_object(profile_path)
        if not profile_ready(profile) or not pipeline_ready(root, mode):
            final.update(status="unavailable", reason=f"{mode} evaluation profile or pipeline is unavailable")
            return finish(final, results, score_path)
        expected.update(artifact_sha256=artifact_sha256, profile_sha256=digest_paths(profile_path.parent))
        final.update(expected, stage="simulation")
        start = time.monotonic()
        simulation = invoke([sys.executable, str(root / "simulator/run.py"),
                             "--verification", str(results / "verification.json"),
                             "--profile", str(profile_path), "--work", str(work)], "simulation", work)
        costs["simulation_seconds"] = time.monotonic() - start
        final.update(tenths(costs))
        write_json(results / "simulation.json", simulation)
        write_json(work / "simulation.json", simulation)
        validate_report(simulation, "simulation")
        if simulation["status"] != "completed":
            return finish({**expected, **simulation, **tenths(costs)}, results, score_path)
        if any(simulation.get(key) != value for key, value in expected.items()):
            raise ValueError("simulation input digests do not match verified evaluation inputs")
        # Recheck after candidate execution so modifications cannot change the scored inputs.
        if (digest_paths(submission) != expected["submission_sha256"]
                or contract_digest(root) != expected["contract_sha256"]
                or digest_paths(profile_path.parent) != expected["profile_sha256"]):
            raise ValueError("evaluation inputs changed during grading")
        checked_artifact(verification, work)
        if simulation.get("profile_compliant") is not True:
            final.update(status="rejected", reason="Simulation did not satisfy the fixed profile")
            return finish(final, results, score_path)
        if (simulation.get("metric") != profile["score"]["metric"]
                or simulation.get("aggregation") != profile["score"]["aggregation"]):
            raise ValueError("simulation metric or aggregation differs from the fixed profile")
        score = simulation.get("latency_ns")
        if type(score) is not int or not 0 <= score <= MAX_SCORE:
            raise ValueError("simulated latency must be a non-negative safe integer in nanoseconds")
        # The simulator states the least latency its profile accepts: one propagation
        # delay, a scoring rule. A lower score is rejected here as well.
        floor = simulation.get("latency_floor_ns")
        if type(floor) is not int or not 0 <= floor <= MAX_SCORE:
            raise ValueError("simulation report lacks its latency floor")
        if score < floor:
            raise ValueError("simulated latency is below the profile's one-hop floor")
        # A run with the grading key reports a commitment to the key and never the key
        # or a seed. The key is published when the challenge has ended; the commitment
        # then shows that the published key is the one this run was graded with.
        seeds, commitment = simulation.get("seeds"), simulation.get("seed_commitment")
        if (seeds == "secret") != (commitment is not None) or (
                commitment is not None and not (isinstance(commitment, str) and re.fullmatch(r"[0-9a-f]{64}", commitment))):
            raise ValueError("simulation report states its seeds and its key commitment inconsistently")
        keyed = {} if commitment is None else {"seed_commitment": commitment}
        write_json(score_path, {"score": score, "metrics": {
            **expected, "metric": simulation["metric"], "unit": "ns",
            "aggregation": simulation["aggregation"], "verified": True, "profile_compliant": True,
            "mode": mode, "profile_id": profile.get("id"),
            # "secret": seeds from the grading key; "public": development seeds; None: a
            # profile without decoys, which has one public seed.
            "seeds": seeds, **keyed,
            # Host time of the two stages on the machine that graded, in whole seconds
            # rounded up: what checking and running this submission costs.
            **{name: math.ceil(value) for name, value in costs.items()}}})
        final.update(status="completed", score=score, latency_floor_ns=floor,
                     seeds=seeds, **keyed, **expected, **tenths(costs))
    except (OSError, ValueError, TypeError, KeyError) as error:
        final.update(status="failed", reason=str(error))
    return finish(final, results, score_path)


def tenths(costs: dict) -> dict:
    return {name: round(value, 1) for name, value in costs.items()}


def finish(report: dict, results: Path, score_path: Path) -> int:
    if report["status"] != "completed":
        score_path.unlink(missing_ok=True)
    write_json(results / "evaluation.json", report)
    print(json.dumps(report, sort_keys=True))
    return exit_code(report["status"])


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--submission", type=Path, default=ROOT / "submission")
    parser.add_argument("--mode", choices=MODES, default="official")
    parser.add_argument("--work", type=Path, help="fresh directory for proof, extraction and simulation evidence")
    args = parser.parse_args()
    try:
        require_host()
    except UnsupportedHost as error:
        for name in ("verification.json", "simulation.json", "evaluation.json"):
            (ROOT / "results" / name).unlink(missing_ok=True)
        return finish({"schema_version": 1, "stage": "verification", "status": "unavailable",
                       "mode": args.mode, "reason": f"Platform preflight failed: {error}"},
                      ROOT / "results", ROOT / "scripts/score.json")
    return evaluate(ROOT, args.submission.absolute(),
                    args.work.resolve() if args.work else ROOT / ".work" / uuid.uuid4().hex,
                    ROOT / "results", args.mode)


if __name__ == "__main__":
    raise SystemExit(main())
