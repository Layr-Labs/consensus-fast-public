"""Dev plumbing fixtures are deliberately fake; the baseline is scored separately."""
import json
from pathlib import Path
import subprocess
import sys

import pytest
import common
import evaluation_mode
import readiness
import run as runner
from test_pipeline import components
from baseline_fixtures import measured_metadata


def dev_components(layout, calls, change=None):
    def adapt(report, stage, work):
        if stage == "simulation":
            profile = common.read_object(layout.root / "profiles/dev/profile.json")
            report.update(profile_sha256=common.digest_paths(layout.root / "profiles/dev"),
                          metric=profile["score"]["metric"], aggregation=profile["score"]["aggregation"])
        if change:
            change(report, stage, work)
    return components(layout, calls, adapt)


def run_dev(layout):
    return runner.evaluate(layout.root, layout.candidate, layout.work, layout.results, "dev")


def test_dev_and_official_score_share_the_ready_bundled_baseline(layout, monkeypatch):
    common.write_json(layout.root / "BASELINE.json", measured_metadata(layout.root))
    calls = []
    monkeypatch.setattr(runner, "invoke", dev_components(layout, calls))
    assert run_dev(layout) == 0
    score = common.read_object(layout.root / "scripts/score.json")
    assert score["score"] == 12345
    assert score["metrics"]["mode"] == "dev"
    assert score["metrics"]["profile_id"] == "consensus-fast-dev-v5"
    assert calls == ["verification", "simulation"]
    assert common.read_object(layout.work / "verification.json")["status"] == "verified"
    assert readiness.inspect(layout.root)["ready"] is True
    assert readiness.inspect(layout.root, "dev")["ready"] is True
    assert runner.evaluate(layout.root, layout.candidate, layout.work / "official", layout.results) == 0
    assert common.read_object(layout.root / "scripts/score.json")["metrics"]["mode"] == "official"


@pytest.mark.parametrize("stage,status", [("verification", "rejected"), ("verification", "unavailable"),
                                          ("simulation", "failed"), ("simulation", "timeout")])
def test_dev_stage_failures_clear_score(layout, monkeypatch, stage, status):
    (layout.root / "scripts/score.json").write_text('{"score":999}')
    calls = []
    def change(report, current, work):
        if current == stage:
            report["status"] = status
    monkeypatch.setattr(runner, "invoke", dev_components(layout, calls, change))
    assert run_dev(layout) == (3 if status == "unavailable" else 1)
    assert not (layout.root / "scripts/score.json").exists()
    if stage == "verification":
        assert calls == ["verification"]


@pytest.mark.parametrize("field,value", [("profile_compliant", False), ("profile_compliant", 1),
    ("submission_sha256", "wrong"), ("contract_sha256", "wrong"), ("artifact_sha256", "wrong"),
    ("profile_sha256", "wrong"), ("latency_ns", True), ("latency_ns", -1),
    ("latency_ns", 11999), ("latency_floor_ns", None), ("latency_floor_ns", 2**53),
    ("metric", "wrong"), ("aggregation", "wrong")])
def test_dev_noncompliance_or_bad_provenance_never_scores(layout, monkeypatch, field, value):
    def change(report, stage, work):
        if stage == "simulation":
            report[field] = value
    monkeypatch.setattr(runner, "invoke", dev_components(layout, [], change))
    assert run_dev(layout) == 1
    assert not (layout.root / "scripts/score.json").exists()


@pytest.mark.parametrize("target", ["profile", "scenario", "artifact", "submission"])
def test_dev_mutation_during_execution_never_scores(layout, monkeypatch, target, tmp_path):
    assert layout.candidate.is_relative_to(tmp_path)
    def change(report, stage, work):
        if stage == "simulation":
            path = {"profile": layout.root / "profiles/dev/profile.json",
                    "scenario": layout.root / "profiles/dev/scenarios/crash.cfg",
                    "artifact": work / "protocol.bin", "submission": layout.candidate / "Solution.lean"}[target]
            path.write_text("changed")
    monkeypatch.setattr(runner, "invoke", dev_components(layout, [], change))
    assert run_dev(layout) == 1
    assert not (layout.root / "scripts/score.json").exists()


def test_dev_freeze_is_separate_from_default_calibration_and_baseline(layout):
    before = common.digest_paths(layout.root / "profiles/dev")
    for name in ("profiles/default.json", "profiles/calibration.json", "BASELINE.json"):
        (layout.root / name).write_text('{}')
    assert common.digest_paths(layout.root / "profiles/dev") == before
    assert evaluation_mode.dev_pipeline_ready(layout.root)
    (layout.root / "profiles/dev/scenarios/crash.cfg").write_text("changed")
    with pytest.raises(ValueError, match="frozen digest"):
        evaluation_mode.dev_pipeline_ready(layout.root)


def test_frozen_dev_v5_scores_four_behaviours_under_every_faulty_set_with_upstream_costs():
    root = Path(__file__).resolve().parents[1]
    dev = common.read_object(root / "profiles/dev/profile.json")
    calibration = common.read_object(root / "profiles/calibration.json")
    assert dev["id"] == "consensus-fast-dev-v5" and dev["schema_version"] == 2
    # every set of two faulty nodes out of seven is a decoy of every scenario
    pairs = [[a, b] for a in range(7) for b in range(a + 1, 7)]
    assert len(pairs) == 21
    assert dev["scenarios"] == [
        {"id": kind + "-n7", "behaviour": kind, "weight": 1, "f": 2, "path": f"scenarios/{kind}.cfg", "decoys": pairs}
        for kind in ("honest-behaving", "crash", "withhold", "split-brain")]
    assert sum(len(s["decoys"]) for s in dev["scenarios"]) == 84
    assert dev["behaviours"] == [{"id": "honest-behaving", "weight": 40}, {"id": "crash", "weight": 20},
                                 {"id": "withhold", "weight": 20}, {"id": "split-brain", "weight": 20}]
    assert sorted(path.name for path in (root / "profiles/dev/scenarios").iterdir()) == [
        "crash.cfg", "honest-behaving.cfg", "split-brain.cfg", "withhold.cfg"]
    assert (dev["inputs"], dev["input_size"], dev["private_votes"], dev["private_spread"]) == ("random", 64, 25, "10s")
    # a node starts with its own input; the others become valid one hop later (tests/test_simulator_integration.py);
    # the input of a faulty node is valid too, like any other input
    assert dev["input_spread"] == "50021600ns" and dev["faulty_inputs"] == "valid"
    assert dev["master_seed"] == 20261111
    assert dev["costs"] == {**calibration["costs"], "c_msg": "40us", "c_poll": "20us"}
    for scenario in dev["scenarios"]:
        original = (root / "profiles" / scenario["path"]).read_text()
        expected = original.replace("header = 28", "header = 5\npacket_header = 66")
        assert (root / "profiles/dev" / scenario["path"]).read_text() == expected
    assert dev["score"] == {**calibration["score"], "aggregation": "behaviour_weighted_mean_of_worst_decoy"}
    assert dev["unfinished_runs"] == "reject"


def test_both_modes_require_the_current_bundled_mvp_receipt(layout):
    assert evaluation_mode.dev_pipeline_ready(layout.root)
    common.write_json(layout.root / "BASELINE.json", measured_metadata(layout.root))
    assert readiness.inspect(layout.root, "dev")["ready"] is True
    assert readiness.inspect(layout.root)["ready"] is True
    active = common.read_object(layout.root / "BASELINE.json")
    active["contract_sha256"] = "0" * 64
    common.write_json(layout.root / "BASELINE.json", active)
    assert readiness.inspect(layout.root, "dev")["ready"] is False
    assert readiness.inspect(layout.root)["ready"] is False


@pytest.mark.parametrize("script", ["run.py", "readiness.py", "check_baseline.py"])
def test_cli_exposes_explicit_modes_and_rejects_unknown(script):
    path = Path(__file__).resolve().parents[1] / "scripts" / script
    help_run = subprocess.run([sys.executable, str(path), "--help"], capture_output=True, text=True)
    assert help_run.returncode == 0 and "--mode {official,dev}" in help_run.stdout
    invalid = subprocess.run([sys.executable, str(path), "--mode", "calibration"], capture_output=True, text=True)
    assert invalid.returncode == 2


def test_manifest_is_scalar_schema2_full_dev():
    root = Path(__file__).resolve().parents[1]
    manifest = common.read_object(root / "benchmark.json")
    assert manifest["schemaVersion"] == 2
    assert manifest["name"] == "consensus-fast"
    track, = manifest["tracks"]
    assert track["name"] == "full" and track["direction"] == "-"
    assert track["benchmarkCommand"] == ["python3", "scripts/run.py", "--mode", "dev"]
    assert track["scorePath"] == "scripts/score.json"
