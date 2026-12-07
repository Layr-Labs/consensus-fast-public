from pathlib import Path

import pytest

import verify
import json


@pytest.fixture(autouse=True)
def mock_artifact_boundaries(monkeypatch):
    # These tests cover stage scheduling/reporting; concrete artifact handoffs
    # and tampering are exercised separately in test_stage_artifacts.py.
    monkeypatch.setattr(verify.stage_artifacts, "inventory", lambda path:
        {"Adapter.c": "a", "replay.json": "b"} if path.name == "audit-output" else {})
    monkeypatch.setattr(verify.stage_artifacts, "require_inventory", lambda *a: None)
    monkeypatch.setattr(verify.stage_artifacts, "require_module_artifacts", lambda *a: None)
    monkeypatch.setattr(verify.stage_artifacts, "frozen_mounts", lambda *a: [])
    monkeypatch.setattr(verify.stage_artifacts, "extraction_modules", lambda *a: {})
    monkeypatch.setattr(verify.stage_artifacts, "trusted_module_owners", lambda *a: {})


def fake_replay(work, stage):
    if stage in {"replay", "audit"}:
        modules = (work / "candidate-modules.txt").read_text().splitlines()
        (work / (stage + "-output") / "replay.json").write_text(json.dumps({
            "schema_version": 1, "modules": modules, "runtime_imports": [], "trusted_imports": [],
            "regenerated_code": {"definitions": 1} if stage == "audit" else None,
            "extraction_method": "replayed-kernel-codegen" if stage == "audit" else "kernel-replay-only"}))


def test_checker_placeholder_never_verifies(layout):
    report = verify.verify(layout.root, layout.candidate, layout.work)
    assert report["status"] == "unavailable"
    assert "protocol_artifact" not in report
    assert (layout.work / "verify.log").is_file()


def test_staged_sources_match_lake_source_roots(layout, tmp_path):
    report = verify.verify(layout.root, layout.candidate, layout.work)
    project = layout.work / "project"
    assert report["status"] == "unavailable"
    assert (project / "submission/ConsensusCandidate/Protocol.lean").is_file()
    assert (project / "submission/Solution.lean").is_file()
    assert not (project / "ConsensusCandidate").exists()
    assert not (project / ".lake").exists()
    assert (project / "lakefile.lean").read_bytes() == (layout.root / "lakefile.lean").read_bytes()


def test_rejected_surface_gets_a_log_without_staging(layout):
    (layout.candidate / "extra.py").write_text("raise Exception()")
    report = verify.verify(layout.root, layout.candidate, layout.work)
    assert report["status"] == "policy_rejected"
    assert (layout.work / "verify.log").is_file()
    assert not (layout.work / "project").exists()


def test_unpackageable_module_is_rejected_before_proof_staging(layout):
    (layout.candidate / "ConsensusCandidate" / ("A" * 101 + ".lean")).write_text("def helper := 7\n")
    report = verify.verify(layout.root, layout.candidate, layout.work)
    assert report["status"] == "policy_rejected"
    assert any("USTAR archive limit" in problem for problem in report["problems"])
    assert "protocol_artifact" not in report
    assert not (layout.work / "project").exists()


def test_checker_reports_its_wall_time(layout):
    report = verify.verify(layout.root, layout.candidate, layout.work)
    assert isinstance(report["seconds"], float) and report["seconds"] >= 0


def test_stage_times_are_reported_also_when_a_stage_runs_out_of_time(layout, monkeypatch):
    import subprocess
    work = layout.work
    project = verify.build_project(layout.root, layout.candidate, work)
    ran = []

    def run(root, work, stage, argv, mounts, log, timeout=900, cwd="/project"):
        fake_replay(work, stage)
        ran.append(stage)
        if stage == "audit":
            raise subprocess.TimeoutExpired(stage, timeout)

    monkeypatch.setattr(verify.isolation, "image", lambda root: "fixture-image")
    monkeypatch.setattr(verify.isolation, "project_mounts", lambda *arguments, **kwargs: [])
    monkeypatch.setattr(verify.isolation, "run", run)
    report = verify.check_proof(layout.root, project, work)
    assert report["status"] == "timeout"
    assert ran == ["trusted", "proof", "replay", "audit"]
    assert sorted(report["stage_seconds"]) == ["audit", "proof", "replay", "trusted"]
    assert all(type(value) is float and value >= 0 for value in report["stage_seconds"].values())


@pytest.mark.parametrize("late", ["trusted", "proof", "replay", "audit", "extract"])
def test_a_stage_that_runs_out_of_time_states_its_budget(layout, monkeypatch, late):
    import subprocess
    project = verify.build_project(layout.root, layout.candidate, layout.work)
    budgets = {}

    def run(root, work, stage, argv, mounts, log, timeout=900, cwd="/project"):
        fake_replay(work, stage)
        budgets[stage] = timeout
        if stage == "audit":
            log.write_text("".join(f"{report} [details]\n" for report in verify.AUDIT_REPORTS))
        if stage == late:
            raise subprocess.TimeoutExpired(stage, timeout)

    monkeypatch.setattr(verify.isolation, "image", lambda root: "fixture-image")
    monkeypatch.setattr(verify.isolation, "project_mounts", lambda *arguments, **kwargs: [])
    monkeypatch.setattr(verify.isolation, "run", run)
    report = verify.check_proof(layout.root, project, layout.work)
    assert report["status"] == "timeout"
    assert list(budgets)[-1] == late
    assert report["budget_seconds"] == budgets[late]


def test_the_stage_budget_ends_an_extraction_that_runs_too_long(layout, monkeypatch):
    """extract_c.py's own limit on its Lake build lies beyond the stage budget and the grace
    that isolation adds to it, so a build that runs too long is a timeout of the stage,
    reported with its budget, and not an error of the extractor."""
    import subprocess
    project = verify.build_project(layout.root, layout.candidate, layout.work)
    stages = {}

    def run(root, work, stage, argv, mounts, log, timeout=900, cwd="/project"):
        fake_replay(work, stage)
        stages[stage] = (argv, timeout)
        if stage == "audit":
            log.write_text("".join(f"{report} [details]\n" for report in verify.AUDIT_REPORTS))
        if stage == "extract":
            raise subprocess.TimeoutExpired(stage, timeout)

    monkeypatch.setattr(verify.isolation, "image", lambda root: "fixture-image")
    monkeypatch.setattr(verify.isolation, "project_mounts", lambda *arguments, **kwargs: [])
    monkeypatch.setattr(verify.isolation, "run", run)
    report = verify.check_proof(layout.root, project, layout.work)
    argv, budget = stages["extract"]
    assert budget == verify.EXTRACTION_SECONDS
    assert float(argv[argv.index("--timeout") + 1]) > budget + 20
    assert report["status"] == "timeout" and report["budget_seconds"] == budget


def stub_stages(monkeypatch, audit_log: str, ran: list):
    """Isolated stages that do nothing, except that the audit writes `audit_log` and the
    extraction runs out of time, which ends the check after the audit was accepted."""
    import subprocess

    def run(root, work, stage, argv, mounts, log, timeout=900, cwd="/project"):
        fake_replay(work, stage)
        ran.append(stage)
        if stage == "audit":
            log.write_text(audit_log)
        if stage == "extract":
            raise subprocess.TimeoutExpired(stage, timeout)

    monkeypatch.setattr(verify.isolation, "image", lambda root: "fixture-image")
    monkeypatch.setattr(verify.isolation, "project_mounts", lambda *arguments, **kwargs: [])
    monkeypatch.setattr(verify.isolation, "run", run)


def test_audit_reports_of_the_template_let_the_check_continue(layout, monkeypatch):
    project = verify.build_project(layout.root, layout.candidate, layout.work)
    ran = []
    log = "".join(f"{report} [details]\n" for report in verify.AUDIT_REPORTS)
    stub_stages(monkeypatch, "lake: building\n" + log, ran)
    report = verify.check_proof(layout.root, project, layout.work)
    assert ran == ["trusted", "proof", "replay", "audit", "extract"]
    assert report["status"] == "timeout"


@pytest.mark.parametrize("missing", range(5))
def test_a_missing_audit_report_rejects_the_submission(layout, monkeypatch, missing):
    project = verify.build_project(layout.root, layout.candidate, layout.work)
    ran = []
    reports = [report for index, report in enumerate(verify.AUDIT_REPORTS) if index != missing]
    # A report that does not start a line does not count.
    log = "".join(f"{report}\n" for report in reports) + f"note: {verify.AUDIT_REPORTS[missing]}\n"
    stub_stages(monkeypatch, log, ran)
    report = verify.check_proof(layout.root, project, layout.work)
    assert ran == ["trusted", "proof", "replay", "audit"]
    assert report["status"] == "rejected"
    assert report["reason"].startswith(f"the audit did not report: {verify.AUDIT_REPORTS[missing]}")
    assert "protocol_artifact" not in report


def test_template_commands_are_the_audits_whose_reports_are_required():
    commands = [line for line in (verify.ROOT / "verifier/Challenge.lean.in").read_text().splitlines()
                if line.startswith("audit_")]
    assert len(commands) == len(verify.AUDIT_REPORTS) == 5
    audit = (verify.ROOT / "Consensus/Verifier/Audit.lean").read_text()
    for command, report in zip(commands, verify.AUDIT_REPORTS):
        assert f'elab "{command}" : command' in audit, command
        assert report in audit, report
