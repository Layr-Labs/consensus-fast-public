"""The maintainer proof-only report cannot authorize scoring."""
import json

import check_proof
from common import validate_report
import pytest


def test_proof_validation_requires_explicit_trusted_source(tmp_path):
    import subprocess
    result = subprocess.run(["python3", str(check_proof.ROOT / "scripts/check_proof.py")],
                            text=True, capture_output=True)
    assert result.returncode != 0
    assert "--trusted-source" in result.stderr


def test_compiled_input_rejected_without_elaboration(layout, monkeypatch, tmp_path):
    (layout.candidate / "ConsensusCandidate/Protocol.olean").write_bytes(b"not accepted")
    monkeypatch.setattr(check_proof, "run_logged", lambda *a: pytest.fail("must not elaborate"))
    report = check_proof.validate(layout.root, layout.candidate, layout.work)
    assert report["status"] == "policy_rejected"
    assert "protocol_artifact" not in report
    assert not (layout.work / "project").exists()


@pytest.mark.parametrize("line", [
    "simproc hook (f _) := fun _ => return .continue",
    "set_option maxHeartbeats 0 in\ntheorem t : True := trivial",
    "@[delab app.f] def g := 1",
])
def test_source_policy_rejects_before_elaboration(layout, monkeypatch, line):
    (layout.candidate / "ConsensusCandidate/Probe.lean").write_text("def f (n : Nat) : Nat := n\n" + line + "\n")
    monkeypatch.setattr(check_proof, "run_logged", lambda *a: pytest.fail("must not elaborate"))
    report = check_proof.validate(layout.root, layout.candidate, layout.work)
    assert report["status"] == "policy_rejected"
    assert report["problems"] == ["ConsensusCandidate/Probe.lean: forbidden executable/metaprogramming construct"]
    assert not (layout.work / "project").exists()


def audit_reporting(reports):
    """A stand-in for Lean that writes the given audit reports when it runs the template."""
    def run(command, project, log, timeout):
        if "Consensus/Challenge.lean" in command:
            log.write_text("".join(report + " ...\n" for report in reports))
    return run


def test_proof_only_status_is_not_verified(layout, monkeypatch, tmp_path):
    monkeypatch.setattr(check_proof, "run_logged", audit_reporting(check_proof.verify.AUDIT_REPORTS))
    report = check_proof.validate(layout.root, layout.candidate, layout.work)
    assert report["status"] == "proof_checked"
    assert report["stage"] == "proof_validation"
    assert "protocol_artifact" not in report
    assert json.loads((layout.work / "proof.json").read_text()) == report
    with pytest.raises(ValueError):
        validate_report(report, "verification")


def test_staged_frozen_mutation_is_rejected(layout, monkeypatch, tmp_path):
    def mutate(command, project, log, timeout):
        (project / "Consensus.lean").write_text("-- altered during elaboration\n")
    monkeypatch.setattr(check_proof, "run_logged", mutate)
    report = check_proof.validate(layout.root, layout.candidate, layout.work)
    assert report["status"] == "failed"
    assert "trusted staged sources changed" in report["reason"]


def test_staged_adapter_mutation_is_rejected(layout, monkeypatch, tmp_path):
    def mutate(command, project, log, timeout):
        (project / "simulator/adapter/ConsensusSim/Adapter.lean").write_text("-- changed export\n")
    monkeypatch.setattr(check_proof, "run_logged", mutate)
    report = check_proof.validate(layout.root, layout.candidate, layout.work)
    assert report["status"] == "failed"
    assert "trusted staged sources changed" in report["reason"]


def test_proof_check_requires_every_audit_report(layout, monkeypatch):
    monkeypatch.setattr(check_proof, "run_logged", audit_reporting(check_proof.verify.AUDIT_REPORTS[:-1]))
    report = check_proof.validate(layout.root, layout.candidate, layout.work)
    assert report["status"] == "failed"
    assert f"the audit did not report: {check_proof.verify.AUDIT_REPORTS[-1]}" in report["reason"]
