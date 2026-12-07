"""Bundled-baseline replay rejects missing sources and stale or unbound receipts."""
from pathlib import Path
from types import SimpleNamespace
import subprocess

import pytest
import common
import check_baseline
from baseline_fixtures import measured_metadata


def run_cli(layout, monkeypatch, fake_run, mode="dev", extra=()):
    monkeypatch.setattr(check_baseline, "ROOT", layout.root)
    monkeypatch.setattr(check_baseline.sys, "argv", ["check_baseline.py", "--mode", mode, *extra])
    monkeypatch.setattr(check_baseline, "subprocess", SimpleNamespace(run=fake_run, CalledProcessError=subprocess.CalledProcessError))
    return check_baseline.main()


def score_receipt(baseline, mode="dev"):
    return {"score": 123, "metrics": {"mode": mode, "seeds": "public", "verified": True,
            "profile_compliant": True, "submission_sha256": baseline["source"]["sha256"],
            "contract_sha256": baseline["contract_sha256"],
            "profile_sha256": baseline["profile_sha256"]}}


@pytest.mark.parametrize("fault", [None, "score", "profile", "contract", "mode", "seeds", "submission",
                                   "verified", "profile_compliant", "malformed_metrics_none",
                                   "malformed_metrics_list", "boolean_score", "failed", "missing",
                                   "fixture_mutation", "metadata_mutation"])
def test_baseline_cli_compares_real_runner_receipt(layout, monkeypatch, fault):
    baseline = measured_metadata(layout.root)
    if fault == "boolean_score":
        baseline["score"] = 1
    common.write_json(layout.root / "BASELINE.json", baseline)
    commands = []
    def fake_run(command, **kwargs):
        commands.append(command)
        assert command[command.index("--mode") + 1] == "dev"
        staged = Path(command[command.index("--submission") + 1])
        assert common.digest_paths(staged) == baseline["source"]["sha256"]
        score = score_receipt(baseline)
        if fault == "score":
            score["score"] = 124
        elif fault in ("profile", "contract", "submission"):
            score["metrics"][fault + "_sha256"] = "bad"
        elif fault == "mode":
            score["metrics"]["mode"] = "official"
        elif fault == "seeds":
            score["metrics"]["seeds"] = "secret"
        elif fault in ("verified", "profile_compliant"):
            score["metrics"][fault] = 1
        elif isinstance(fault, str) and fault.startswith("malformed_metrics_"):
            score["metrics"] = None if fault.endswith("none") else []
        elif fault == "boolean_score":
            score["score"] = True
        elif fault == "fixture_mutation":
            (layout.root / "baseline/submission/Solution.lean").write_text("changed")
        elif fault == "metadata_mutation":
            changed = {**baseline, "score": 124}
            common.write_json(layout.root / "BASELINE.json", changed)
        if fault != "missing":
            common.write_json(layout.root / "scripts/score.json", score)
        return SimpleNamespace(returncode=1 if fault == "failed" else 0)
    assert run_cli(layout, monkeypatch, fake_run) == (0 if fault is None else 1)
    assert len(commands) == 1
    assert (layout.root / "scripts/score.json").exists() == (fault is None)


@pytest.mark.parametrize("fault", ["digest", "path", "kind", "scope", "pending", "missing", "contract",
                                   "profile", "receipt", "receipt_source", "seeds", "schema"])
def test_baseline_identity_failures_never_invoke_scoring(layout, monkeypatch, fault):
    baseline = measured_metadata(layout.root)
    if fault in ("digest", "path", "kind"):
        baseline["source"][{"digest": "sha256"}.get(fault, fault)] = "bad"
    elif fault == "pending":
        baseline["status"] = "pending"
    elif fault == "missing":
        (layout.root / "baseline/submission/Solution.lean").unlink()
    elif fault in ("contract", "profile"):
        baseline[fault + "_sha256"] = "0" * 64
    elif fault == "receipt":
        baseline["evidence"] = None
    elif fault == "receipt_source":
        baseline["evidence"]["submission_sha256"] = "0" * 64
    elif fault == "schema":
        baseline["schema_version"] = 1
    else:
        baseline[fault] = "wrong"
    common.write_json(layout.root / "BASELINE.json", baseline)
    (layout.root / "scripts/score.json").write_text('{"score":999}')
    result = run_cli(layout, monkeypatch, lambda *a, **kw: pytest.fail("identity must reject before scoring"))
    assert result == (3 if fault == "pending" else 1)
    assert not (layout.root / "scripts/score.json").exists()


def test_official_baseline_uses_mvp_metadata_and_explicit_evidence_directory(layout, tmp_path, monkeypatch):
    baseline = measured_metadata(layout.root)
    common.write_json(layout.root / "BASELINE.json", baseline)
    work = tmp_path / "private-evidence"
    def fake_run(command, **kwargs):
        assert command[command.index("--mode") + 1] == "official"
        assert command[command.index("--work") + 1] == str(work)
        common.write_json(layout.root / "scripts/score.json", score_receipt(baseline, "official"))
        return SimpleNamespace(returncode=0)
    assert run_cli(layout, monkeypatch, fake_run, mode="official", extra=("--work", str(work))) == 0
