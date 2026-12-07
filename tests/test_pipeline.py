"""Pipeline tests inject explicitly fake components; no fixture is a real proof."""
import hashlib
import json
import os
import signal
import subprocess
import time
from pathlib import Path
import sys

import pytest
import common
import run as runner
from baseline_fixtures import measured_metadata


def ready_profile(layout):
    profile_path = layout.root / "profiles/dev/profile.json"
    profile = common.read_object(profile_path)
    profile.update(status="ready", scenarios=[{"id": "fixture", "path": "scenarios/test.cfg"}],
                   costs={"fixture": 1}, unfinished_runs="reject")
    profile["score"].update(metric="output_last", aggregation="arithmetic_mean")
    common.write_json(profile_path, profile)
    common.write_json(layout.root / "profiles/dev/scenarios/test.cfg", {"fixture": True})
    digest = common.digest_paths(profile_path.parent)
    alias = common.read_object(layout.root / "profiles/default.json")
    alias["profile_sha256"] = digest
    common.write_json(layout.root / "profiles/default.json", alias)
    config = common.read_object(layout.root / "integration.json")
    config.update(scope="mvp", profile="profiles/dev/profile.json", profile_sha256=digest)
    config["components"] = dict.fromkeys(("contract", "baseline", "verifier", "simulator", "adapter"), "ready")
    common.write_json(layout.root / "integration.json", config)
    common.write_json(layout.root / "BASELINE.json", measured_metadata(layout.root))


def unavailable_profile(layout):
    profile_path = layout.root / "profiles/dev/profile.json"
    profile = common.read_object(profile_path)
    profile["status"] = "placeholder"
    common.write_json(profile_path, profile)
    digest = common.digest_paths(profile_path.parent)
    alias = common.read_object(layout.root / "profiles/default.json")
    alias["profile_sha256"] = digest
    common.write_json(layout.root / "profiles/default.json", alias)
    config = common.read_object(layout.root / "integration.json")
    config["profile_sha256"] = digest
    common.write_json(layout.root / "integration.json", config)


def components(layout, calls, change=None):
    def invoke(command, stage, work):
        calls.append(stage)
        report = {"schema_version": 1, "stage": stage,
                  "submission_sha256": common.digest_paths(layout.candidate),
                  "contract_sha256": common.contract_digest(layout.root)}
        content = b"TEST FIXTURE ONLY: not an executable or verified protocol"
        sha = hashlib.sha256(content).hexdigest()
        if stage == "verification":
            (work / "protocol.bin").write_bytes(content)
            report.update(status="verified", protocol_artifact={"path": "protocol.bin", "sha256": sha})
        else:
            report.update(status="completed", artifact_sha256=sha,
                          profile_sha256=common.digest_paths(layout.root / "profiles/dev"),
                          profile_compliant=True, latency_ns=12345, latency_floor_ns=12000,
                          metric="output_last", aggregation="arithmetic_mean")
        if change:
            change(report, stage, work)
        return report
    return invoke


def evaluate(layout):
    return runner.evaluate(layout.root, layout.candidate, layout.work, layout.results)


def test_real_stubs_return_unavailable_and_clear_stale_outputs(layout):
    score = layout.root / "scripts/score.json"
    score.write_text('{"score": 999}')
    common.write_json(layout.results / "simulation.json", {"stale": True})
    assert evaluate(layout) == 3
    assert not score.exists()
    assert not (layout.results / "simulation.json").exists()
    assert common.read_object(layout.results / "evaluation.json")["status"] == "unavailable"


def test_existing_explicit_work_directory_is_a_controlled_failure(layout):
    layout.work.mkdir()
    sentinel = layout.work / "keep.txt"
    sentinel.write_text("existing evidence")
    common.write_json(layout.results / "evaluation.json", {"stale": True})
    assert evaluate(layout) == 1
    report = common.read_object(layout.results / "evaluation.json")
    assert report["status"] == "failed"
    assert report["stage"] == "verification"
    assert report["work"] == str(layout.work)
    assert "File exists" in report["reason"]
    assert sentinel.read_text() == "existing evidence"
    assert not (layout.root / "scripts/score.json").exists()


def test_fixture_verified_then_simulated_score(layout, monkeypatch):
    ready_profile(layout)
    calls = []
    monkeypatch.setattr(runner, "invoke", components(layout, calls))
    assert evaluate(layout) == 0
    assert calls == ["verification", "simulation"]
    score = common.read_object(layout.root / "scripts/score.json")
    assert score["score"] == 12345
    assert score["metrics"]["verified"] is True
    assert score["metrics"]["profile_compliant"] is True


@pytest.mark.parametrize("status", ["unavailable", "rejected", "failed", "timeout"])
def test_failed_proof_never_calls_simulator(layout, monkeypatch, status):
    calls = []
    def change(report, stage, work):
        report["status"] = status
    monkeypatch.setattr(runner, "invoke", components(layout, calls, change))
    assert evaluate(layout) == (3 if status == "unavailable" else 1)
    assert calls == ["verification"]
    assert not (layout.root / "scripts/score.json").exists()


def test_missing_profile_does_not_simulate(layout, monkeypatch):
    unavailable_profile(layout)
    calls = []
    monkeypatch.setattr(runner, "invoke", components(layout, calls))
    assert evaluate(layout) == 3
    assert calls == ["verification"]


@pytest.mark.parametrize("field,value", [
    ("status", "unavailable"), ("status", "timeout"),
    ("profile_compliant", False), ("profile_compliant", 1),
    ("latency_ns", -1), ("latency_ns", True), ("latency_ns", 1.2),
    ("latency_ns", 2**53), ("metric", "wrong"), ("aggregation", "wrong"),
    # a score below the simulator's own floor, or a report that states no usable floor
    ("latency_ns", 11999), ("latency_floor_ns", 12346), ("latency_floor_ns", None),
    ("latency_floor_ns", True), ("latency_floor_ns", -1), ("latency_floor_ns", 12000.0),
    ("submission_sha256", "wrong"), ("contract_sha256", "wrong"),
    ("profile_sha256", "wrong"), ("artifact_sha256", "wrong")])
def test_simulation_failures_produce_no_score(layout, monkeypatch, field, value):
    ready_profile(layout)
    calls = []
    def change(report, stage, work):
        if stage == "simulation":
            report[field] = value
    monkeypatch.setattr(runner, "invoke", components(layout, calls, change))
    assert evaluate(layout) != 0
    assert not (layout.root / "scripts/score.json").exists()


@pytest.mark.parametrize("fault", ["source", "artifact", "missing", "escape", "symlink"])
def test_verifier_artifact_mismatch_prevents_simulation(layout, monkeypatch, fault, tmp_path):
    ready_profile(layout)
    calls = []
    def change(report, stage, work):
        if stage == "verification":
            if fault == "source":
                report["submission_sha256"] = "wrong"
            elif fault == "artifact":
                (work / "protocol.bin").write_bytes(b"changed")
            elif fault == "missing":
                report.pop("protocol_artifact")
            elif fault == "escape":
                report["protocol_artifact"]["path"] = "../outside"
            else:
                target = tmp_path / "outside"
                target.write_bytes((work / "protocol.bin").read_bytes())
                (work / "protocol.bin").unlink()
                (work / "protocol.bin").symlink_to(target)
    monkeypatch.setattr(runner, "invoke", components(layout, calls, change))
    assert evaluate(layout) == 1
    assert calls == ["verification"]


@pytest.mark.parametrize("target", ["artifact", "profile", "source"])
def test_mutation_during_simulation_is_rejected(layout, monkeypatch, target):
    ready_profile(layout)
    calls = []
    def change(report, stage, work):
        if stage == "simulation":
            path = {"artifact": work / "protocol.bin",
                    "profile": layout.root / "profiles/dev/scenarios/test.cfg",
                    "source": layout.candidate / "Solution.lean"}[target]
            path.write_text("changed")
    monkeypatch.setattr(runner, "invoke", components(layout, calls, change))
    assert evaluate(layout) == 1
    assert not (layout.root / "scripts/score.json").exists()


@pytest.mark.parametrize("code", ["pass", "print('bad json')", "print('[]')",
    "print('{\"schema_version\": 1, \"stage\": \"verification\", \"status\": \"verified\"}'); raise SystemExit(1)"])
def test_bad_component_output_is_controlled(layout, code):
    layout.work.mkdir()
    report = runner.invoke([sys.executable, "-c", code], "verification", layout.work)
    assert report["status"] == "failed"
    assert report["reason"]


def test_component_timeout_is_reported(layout, monkeypatch):
    layout.work.mkdir()
    monkeypatch.setitem(runner.TIMEOUTS, "verification", 0.02)
    report = runner.invoke([sys.executable, "-c", "import time; time.sleep(5)"], "verification", layout.work)
    assert report["status"] == "timeout"
    assert report["budget_seconds"] == 0.02


def fake_clock(monkeypatch, *readings):
    from types import SimpleNamespace
    clock = iter(readings)
    monkeypatch.setattr(runner, "time", SimpleNamespace(monotonic=lambda: next(clock)))


def test_host_time_of_both_stages_is_reported_with_the_score(layout, monkeypatch):
    ready_profile(layout)
    fake_clock(monkeypatch, 100.0, 112.34, 200.0, 230.01)
    monkeypatch.setattr(runner, "invoke", components(layout, []))
    assert evaluate(layout) == 0
    report = common.read_object(layout.results / "evaluation.json")
    assert (report["verification_seconds"], report["simulation_seconds"]) == (12.3, 30.0)
    metrics = common.read_object(layout.root / "scripts/score.json")["metrics"]
    # Whole seconds, rounded up.
    assert (metrics["verification_seconds"], metrics["simulation_seconds"]) == (13, 31)


@pytest.mark.parametrize("stage", ["verification", "simulation"])
def test_host_time_and_inputs_are_reported_when_a_stage_runs_out_of_time(layout, monkeypatch, stage):
    ready_profile(layout)
    fake_clock(monkeypatch, 0.0, 3900.5, 4000.0, 12100.0)
    def change(report, current, work):
        if current == stage:
            report.clear()
            report.update(schema_version=1, stage=stage, status="timeout", budget_seconds=runner.TIMEOUTS[stage],
                          reason=f"{stage} exceeded its wall-clock budget")
    monkeypatch.setattr(runner, "invoke", components(layout, [], change))
    assert evaluate(layout) == 1
    report = common.read_object(layout.results / "evaluation.json")
    assert report["status"] == "timeout" and report["stage"] == stage
    assert report["budget_seconds"] == runner.TIMEOUTS[stage]
    assert report["verification_seconds"] == 3900.5
    assert report.get("simulation_seconds") == (None if stage == "verification" else 8100.0)
    assert report["submission_sha256"] == common.digest_paths(layout.candidate)
    assert report["contract_sha256"] == common.contract_digest(layout.root)
    assert not (layout.root / "scripts/score.json").exists()


@pytest.mark.parametrize("case", [
    "pending profile", "invalid verification report", "verification digest", "artifact",
    "invalid simulation report", "simulation digest", "noncompliant", "wrong metric", "invalid latency"])
def test_host_time_and_inputs_are_reported_on_every_exit_after_a_stage_ran(layout, monkeypatch, case):
    """Not only a success or a component's own failure: every later exit keeps the time of
    the stages that ran and the digests of what they evaluated."""
    if case != "pending profile":
        ready_profile(layout)
    else:
        unavailable_profile(layout)
    fake_clock(monkeypatch, 0.0, 12.34, 100.0, 130.01)
    def change(report, stage, work):
        if stage == "verification":
            if case == "invalid verification report":
                report["schema_version"] = 2
            elif case == "verification digest":
                report["contract_sha256"] = "wrong"
            elif case == "artifact":
                report["protocol_artifact"]["sha256"] = "0" * 64
        elif case == "invalid simulation report":
            report["schema_version"] = 2
        elif case == "simulation digest":
            report["artifact_sha256"] = "wrong"
        elif case == "noncompliant":
            report["profile_compliant"] = False
        elif case == "wrong metric":
            report["metric"] = "wrong"
        elif case == "invalid latency":
            report["latency_ns"] = -1
    monkeypatch.setattr(runner, "invoke", components(layout, [], change))
    assert evaluate(layout) != 0
    report = common.read_object(layout.results / "evaluation.json")
    assert report["verification_seconds"] == 12.3
    assert report["submission_sha256"] == common.digest_paths(layout.candidate)
    assert report["contract_sha256"] == common.contract_digest(layout.root)
    simulated = case in ("invalid simulation report", "simulation digest", "noncompliant", "wrong metric",
                         "invalid latency")
    assert report.get("simulation_seconds") == (30.0 if simulated else None)
    if simulated:
        assert report["profile_sha256"] == common.digest_paths(layout.root / "profiles/dev")
        assert report["artifact_sha256"] == hashlib.sha256((layout.work / "protocol.bin").read_bytes()).hexdigest()
    assert not (layout.root / "scripts/score.json").exists()


def test_the_budget_of_an_inner_stage_that_ran_out_of_time_is_kept(layout, monkeypatch):
    fake_clock(monkeypatch, 0.0, 700.0)
    def change(report, stage, work):
        report.pop("protocol_artifact", None)
        report.update(status="timeout", budget_seconds=600, reason="Command 'audit' timed out after 600 seconds")
    monkeypatch.setattr(runner, "invoke", components(layout, [], change))
    assert evaluate(layout) == 1
    report = common.read_object(layout.results / "evaluation.json")
    assert (report["status"], report["budget_seconds"], report["verification_seconds"]) == ("timeout", 600, 700.0)


# A stand-in for the simulator: it writes what a run with seeds leaves on disk, then stays.
SEEDED_COMPONENT = """
import os, pathlib, sys, time
work = pathlib.Path(sys.argv[1])
(work / "scenario-configs").mkdir()
(work / "scenario-configs/a.cfg").write_text("delta = 50ms\\nseed = 12345\\n")
(work / "simulation/a").mkdir(parents=True)
(work / "simulation/a/scenario.cfg").write_text("seed = 12345\\ndelta = 50ms\\n")
(work / "simulation/a/runs.jsonl").write_text('{"run": 0, "seeds": [1, 2]}\\n')
(work / "simulation/a/.part-1-0.bin").write_bytes(b"12345")
(work / "pid").write_text(str(os.getpid()))
(work / "ready").write_text("")
time.sleep(30)
"""


def seeded_component_has_written(work):
    deadline = time.monotonic() + 5
    while not (work / "ready").exists() and time.monotonic() < deadline:
        time.sleep(0.01)
    assert (work / "ready").exists(), "the component did not write its files"


def seeds_left(work):
    """None if the files of the stand-in are as it wrote them, False if they are cleaned."""
    texts = [(work / name).read_text() for name in ("scenario-configs/a.cfg", "simulation/a/scenario.cfg",
                                                    "simulation/a/runs.jsonl")]
    part = (work / "simulation/a/.part-1-0.bin").exists()
    if texts == ["delta = 50ms\n", "delta = 50ms\n", '{"run": 0}\n'] and not part:
        return False
    assert texts == ["delta = 50ms\nseed = 12345\n", "seed = 12345\ndelta = 50ms\n", '{"run": 0, "seeds": [1, 2]}\n'] and part
    return True


@pytest.mark.parametrize("stage,key,cleaned", [("simulation", "k" * 40, True), ("simulation", "", False),
                                               ("simulation", None, False), ("verification", "k" * 40, False)])
def test_a_simulator_that_is_stopped_leaves_no_seed_of_the_grading_key(layout, monkeypatch, stage, key, cleaned):
    """The simulator removes the seeds when it ends; one that is killed at its budget removes nothing."""
    layout.work.mkdir()
    original_wait = subprocess.Popen.wait

    def wait_until_written(process, *args, **kwargs):
        if isinstance(process.args, list) and "-c" in process.args:
            seeded_component_has_written(layout.work)
        return original_wait(process, *args, **kwargs)

    monkeypatch.setattr(subprocess.Popen, "wait", wait_until_written)
    monkeypatch.setitem(runner.TIMEOUTS, stage, 0.05)
    if key is None:
        monkeypatch.delenv(runner.SEED_KEY_ENV, raising=False)
    else:
        monkeypatch.setenv(runner.SEED_KEY_ENV, key)
    report = runner.invoke([sys.executable, "-c", SEEDED_COMPONENT, str(layout.work)], stage, layout.work)
    assert report["status"] == "timeout"
    assert seeds_left(layout.work) is not cleaned


def test_an_interrupted_simulator_leaves_no_seed_of_the_grading_key(layout, monkeypatch):
    """An interrupt, not only the budget: the cleaning is in a `finally`."""
    layout.work.mkdir()
    original_wait = subprocess.Popen.wait
    interrupted = []

    def interrupt_once(process, *args, **kwargs):
        if isinstance(process.args, list) and "-c" in process.args and not interrupted:
            seeded_component_has_written(layout.work)
            interrupted.append(True)
            raise KeyboardInterrupt  # Ctrl-C while scripts/run.py waits for the simulator
        return original_wait(process, *args, **kwargs)

    monkeypatch.setattr(subprocess.Popen, "wait", interrupt_once)
    monkeypatch.setenv(runner.SEED_KEY_ENV, "k" * 40)
    with pytest.raises(KeyboardInterrupt):
        runner.invoke([sys.executable, "-c", SEEDED_COMPONENT, str(layout.work)], "simulation", layout.work)
    assert seeds_left(layout.work) is False


def test_the_seeds_are_removed_after_the_simulator_and_its_containers_are_gone(layout, monkeypatch):
    """An engine that still runs would write seeds again after the cleaning."""
    layout.work.mkdir()
    original_wait = subprocess.Popen.wait
    order = []

    def wait_until_written(process, *args, **kwargs):
        if isinstance(process.args, list) and "-c" in process.args:
            seeded_component_has_written(layout.work)
        return original_wait(process, *args, **kwargs)

    def component_alive():
        try:
            os.kill(int((layout.work / "pid").read_text()), 0)
        except ProcessLookupError:
            return False
        return True

    scrub, cleanup, killpg = runner.scrub_work, runner.isolation.cleanup, os.killpg
    monkeypatch.setattr(runner, "scrub_work", lambda work: (order.append(("seeds", component_alive())), scrub(work))[1])
    monkeypatch.setattr(runner.isolation, "cleanup", lambda work, *rest: (order.append("containers"), cleanup(work, *rest))[1])
    monkeypatch.setattr(runner.os, "killpg", lambda *args: (order.append("kill"), killpg(*args))[1])
    monkeypatch.setattr(subprocess.Popen, "wait", wait_until_written)
    monkeypatch.setitem(runner.TIMEOUTS, "simulation", 0.05)
    monkeypatch.setenv(runner.SEED_KEY_ENV, "k" * 40)
    report = runner.invoke([sys.executable, "-c", SEEDED_COMPONENT, str(layout.work)], "simulation", layout.work)
    assert report["status"] == "timeout"
    assert order == ["kill", "containers", ("seeds", False)]
    assert seeds_left(layout.work) is False


@pytest.mark.parametrize("stage,given", [("simulation", True), ("verification", False)])
def test_only_the_simulation_stage_is_given_the_grading_key(layout, monkeypatch, stage, given):
    """The verifier computes no seed, so its process does not get the key; the rest of the environment stays."""
    layout.work.mkdir()
    monkeypatch.setenv(runner.SEED_KEY_ENV, "k" * 40)
    monkeypatch.setenv("CONSENSUS_TEST_OTHER", "kept")
    program = ("import json, os, sys; json.dump({name: os.environ.get(name) for name in sys.argv[2:]}, "
               "open(sys.argv[1], 'w'))")
    seen = layout.work / "seen.json"
    runner.invoke([sys.executable, "-c", program, str(seen), runner.SEED_KEY_ENV, "CONSENSUS_TEST_OTHER", "PATH"],
                  stage, layout.work)
    assert json.loads(seen.read_text()) == {runner.SEED_KEY_ENV: "k" * 40 if given else None,
                                            "CONSENSUS_TEST_OTHER": "kept", "PATH": os.environ["PATH"]}


def test_actual_simulator_rejects_a_fixture_artifact(layout, monkeypatch):
    ready_profile(layout)
    calls = []
    fake = components(layout, calls)
    real = runner.invoke
    monkeypatch.setattr(runner, "invoke", lambda cmd, stage, work: fake(cmd, stage, work)
                        if stage == "verification" else real(cmd, stage, work))
    assert evaluate(layout) == 1
    assert common.read_object(layout.results / "simulation.json")["status"] == "failed"
    assert not (layout.root / "scripts/score.json").exists()


def test_failed_component_cannot_leave_a_score(layout, monkeypatch):
    def invoke(command, stage, work):
        common.write_json(layout.root / "scripts/score.json", {"score": 99})
        return {"schema_version": 1, "stage": stage, "status": "failed"}
    monkeypatch.setattr(runner, "invoke", invoke)
    assert evaluate(layout) == 1
    assert not (layout.root / "scripts/score.json").exists()


def test_source_changed_during_verification_does_not_simulate(layout, monkeypatch):
    ready_profile(layout)
    calls = []
    def change(report, stage, work):
        if stage == "verification":
            (layout.candidate / "Solution.lean").write_text("changed")
    monkeypatch.setattr(runner, "invoke", components(layout, calls, change))
    assert evaluate(layout) == 1
    assert calls == ["verification"]


@pytest.mark.parametrize("timeout", [False, True])
def test_component_descendants_cannot_outlive_invocation(layout, monkeypatch, timeout):
    """A child inheriting the component's group must stop on exit or timeout."""
    layout.work.mkdir()
    child_file = layout.work / "child.pid"
    parent_file = layout.work / "parent.pid"
    program = """
import os, pathlib, subprocess, sys, time
pathlib.Path(sys.argv[1]).write_text(str(os.getpid()))
child = subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(30)'])
pathlib.Path(sys.argv[2]).write_text(str(child.pid))
if sys.argv[3] == 'timeout':
    time.sleep(30)
else:
    print('{"schema_version": 1, "stage": "verification", "status": "unavailable"}')
    sys.exit(3)
"""
    original_wait = subprocess.Popen.wait

    def wait_for_child(process, *args, **kwargs):
        # Synchronize with child creation before exercising the short timeout.
        if not isinstance(process.args, list) or "-c" not in process.args:
            return original_wait(process, *args, **kwargs)
        deadline = time.monotonic() + 5
        while not child_file.exists() and time.monotonic() < deadline:
            time.sleep(0.01)
        assert child_file.exists(), "component did not create its child"
        return original_wait(process, *args, **kwargs)

    monkeypatch.setattr(subprocess.Popen, "wait", wait_for_child)
    monkeypatch.setitem(runner.TIMEOUTS, "verification", 0.05 if timeout else 5)
    try:
        report = runner.invoke([sys.executable, "-c", program, str(parent_file), str(child_file),
                                "timeout" if timeout else "exit"], "verification", layout.work)
        assert report["status"] == ("timeout" if timeout else "unavailable")
        child_pid = int(child_file.read_text())
        # Zombies are terminated; the host's init process owns reaping them.
        def running():
            try:
                state = subprocess.check_output(["ps", "-o", "stat=", "-p", str(child_pid)],
                                                text=True).strip()
            except subprocess.CalledProcessError:
                return False
            return bool(state) and not state.startswith("Z")
        deadline = time.monotonic() + 2
        while running() and time.monotonic() < deadline:
            time.sleep(0.01)
        assert not running(), "component child survived invocation cleanup"
    finally:
        for pid_file in (child_file, parent_file):
            if pid_file.exists():
                try:
                    os.kill(int(pid_file.read_text()), signal.SIGKILL)
                except ProcessLookupError:
                    pass
