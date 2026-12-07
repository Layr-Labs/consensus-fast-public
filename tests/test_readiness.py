"""Availability must validate the selected profile and pinned release metadata."""
import pytest

import common
import readiness
from baseline_fixtures import measured_metadata


@pytest.fixture
def ready_layout(layout):
    profile_path = layout.root / "profiles/dev/profile.json"
    config = common.read_object(layout.root / "integration.json")
    config.update(scope="mvp", profile="profiles/dev/profile.json")
    config["components"] = dict.fromkeys(readiness.COMPONENTS, "ready")
    config["profile_sha256"] = common.digest_paths(profile_path.parent)
    common.write_json(layout.root / "integration.json", config)
    common.write_json(layout.root / "BASELINE.json", measured_metadata(layout.root))
    return layout


def refresh_profile_pins(layout):
    digest = common.digest_paths(layout.root / "profiles/dev")
    alias = common.read_object(layout.root / "profiles/default.json")
    alias["profile_sha256"] = digest
    common.write_json(layout.root / "profiles/default.json", alias)
    config = common.read_object(layout.root / "integration.json")
    config["profile_sha256"] = digest
    common.write_json(layout.root / "integration.json", config)
    baseline = common.read_object(layout.root / "BASELINE.json")
    baseline["profile_sha256"] = digest
    baseline["contract_sha256"] = common.contract_digest(layout.root)
    baseline["evidence"].update(profile_sha256=baseline["profile_sha256"],
                                contract_sha256=baseline["contract_sha256"])
    common.write_json(layout.root / "BASELINE.json", baseline)


def test_complete_metadata_is_ready(ready_layout):
    assert readiness.inspect(ready_layout.root)["ready"] is True


@pytest.mark.parametrize("field,value", [
    ("score", {"metric": None, "aggregation": None, "unit": "ns"}),
    ("score", {"metric": "fixture", "aggregation": "fixture", "unit": "seconds"}),
    ("scenarios", []), ("costs", None), ("unfinished_runs", None),
])
def test_ready_flag_cannot_hide_unfinished_profile(ready_layout, field, value):
    path = ready_layout.root / "profiles/dev/profile.json"
    profile = common.read_object(path)
    profile[field] = value
    common.write_json(path, profile)
    refresh_profile_pins(ready_layout)
    result = readiness.inspect(ready_layout.root)
    assert result["ready"] is False
    assert result["blockers"]


def test_official_profile_alias_is_validated(ready_layout):
    alias = common.read_object(ready_layout.root / "profiles/default.json")
    alias["profile"] = "calibration.json"
    common.write_json(ready_layout.root / "profiles/default.json", alias)
    result = readiness.inspect(ready_layout.root)
    assert result["ready"] is False
    assert any("alias" in problem for problem in result["blockers"])


@pytest.mark.parametrize("target", ["integration", "baseline"])
@pytest.mark.parametrize("digest", [None, "", "wrong", "0" * 64])
def test_release_metadata_must_pin_the_current_profile(ready_layout, target, digest):
    path = ready_layout.root / ("integration.json" if target == "integration" else "BASELINE.json")
    metadata = common.read_object(path)
    metadata["profile_sha256"] = digest
    common.write_json(path, metadata)
    result = readiness.inspect(ready_layout.root)
    assert result["ready"] is False
    assert any("profile" in problem for problem in result["blockers"])


@pytest.mark.parametrize("name", ["integration.json", "profiles/dev/profile.json", "BASELINE.json"])
@pytest.mark.parametrize("version", [None, True, 3])
def test_unknown_metadata_schema_is_not_ready(ready_layout, name, version):
    path = ready_layout.root / name
    metadata = common.read_object(path)
    metadata["schema_version"] = version
    common.write_json(path, metadata)
    if name == "profiles/dev/profile.json":
        refresh_profile_pins(ready_layout)
    result = readiness.inspect(ready_layout.root)
    assert result["ready"] is False
    assert any("schema" in problem for problem in result["blockers"])


def test_repository_mvp_and_dev_wiring_are_ready():
    from pathlib import Path
    root = Path(__file__).resolve().parents[1]
    for mode in ("official", "dev"):
        report = readiness.inspect(root, mode=mode)
        assert report["ready"], (mode, report["blockers"])


@pytest.mark.parametrize("fault", ["missing", "changed", "schema", "pending", "receipt_source", "artifact",
                                   "verification", "profile_compliant", "executions", "scenarios", "seeds"])
def test_readiness_rejects_stale_source_and_incomplete_receipts(ready_layout, fault):
    root = ready_layout.root
    metadata = common.read_object(root / "BASELINE.json")
    if fault == "missing":
        (root / "baseline/submission/Solution.lean").unlink()
    elif fault == "changed":
        (root / "baseline/submission/Solution.lean").write_text("changed")
    elif fault == "schema":
        metadata["schema_version"] = 1
    elif fault == "pending":
        metadata["status"] = "pending"
    elif fault == "receipt_source":
        metadata["evidence"]["submission_sha256"] = "0" * 64
    elif fault == "seeds":
        metadata["seeds"] = "secret"
    else:
        metadata["evidence"][{"artifact": "artifact_sha256"}.get(fault, fault)] = None
    common.write_json(root / "BASELINE.json", metadata)
    for mode in ("official", "dev"):
        report = readiness.inspect(root, mode)
        assert report["ready"] is False and report["blockers"]
