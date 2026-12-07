"""Exercise exact Git tree staging and workflow identity with committed fixtures."""
import copy
import os
import shutil
from pathlib import Path
import subprocess
import sys

import pytest
import yaml
import common
import prepare_dev
import check_dev_score
from test_git_staging import git, repo_with_candidate
from baseline_fixtures import source_metadata

ROOT = Path(__file__).resolve().parents[1]


def workflow():
    return yaml.load((ROOT / ".github/workflows/benchmark.yml").read_text(), Loader=yaml.BaseLoader)


@pytest.mark.parametrize("ref", ["submissions/abc-123", "yukon/baseline/" + "a" * 40 + "/full", "maintainer/check"])
def test_yukon_and_maintainer_dispatch_refs(ref):
    prepare_dev.validate_dispatch(ref, "a" * 40)


@pytest.mark.parametrize("ref,sha,override", [
    ("yukon/baseline/" + "b" * 40 + "/full", "a" * 40, ""),
    ("yukon/baseline/" + "a" * 40 + "/other", "a" * 40, ""),
    ("yukon/baseline/main/full", "a" * 40, ""),
    ("submissions/id", "a" * 40, "main"), ("submissions/id", "a" * 40, "b" * 40),
    ("submissions/id", "A" * 40, ""), ("submissions/id/more", "a" * 40, "")])
def test_moving_or_mismatched_dispatch_identity_rejected(ref, sha, override):
    with pytest.raises(ValueError):
        prepare_dev.validate_dispatch(ref, sha, override)


def fixture(tmp_path):
    trusted = repo_with_candidate(tmp_path)
    shutil.copytree(trusted / "submission", trusted / "baseline/submission")
    common.write_json(trusted / "BASELINE.json", source_metadata(trusted))
    git(trusted, "add", ".")
    git(trusted, "commit", "-qm", "organizer metadata")
    candidate = tmp_path / "candidate"
    subprocess.run(["git", "clone", "-q", str(trusted), str(candidate)], check=True)
    return trusted, candidate


def prepare(trusted, candidate, target, **kwargs):
    return prepare_dev.prepare(trusted, candidate, target,
        trusted_sha=git(trusted, "rev-parse", "HEAD").decode().strip(),
        candidate_sha=kwargs.pop("candidate_sha", git(candidate, "rev-parse", "HEAD").decode().strip()),
        ref="submissions/id", **kwargs)


def test_dispatch_uses_committed_sources_and_records_both_exact_commits(tmp_path):
    trusted, candidate = fixture(tmp_path)
    (candidate / "submission/Solution.lean").write_text("import Consensus\n")
    git(candidate, "add", "."); git(candidate, "commit", "-qm", "candidate")
    (candidate / "submission/Solution.lean").write_text("uncommitted")
    result = prepare(trusted, candidate, tmp_path / "staged")
    assert result["candidate_sha"] != result["trusted_sha"]
    assert (tmp_path / "staged/Solution.lean").read_text() == "import Consensus\n"
    assert result["submission_sha256"] == common.digest_paths(tmp_path / "staged")


def test_checkout_must_match_dispatched_sha(tmp_path):
    trusted, candidate = fixture(tmp_path)
    with pytest.raises(ValueError, match="checkout differs"):
        prepare(trusted, candidate, tmp_path / "staged", candidate_sha="b" * 40)


def test_ordinary_candidates_cannot_modify_any_frozen_file(tmp_path):
    trusted, candidate = fixture(tmp_path)
    (candidate / "BASELINE.json").write_text('{"status":"ready"}')
    git(candidate, "add", "."); git(candidate, "commit", "-qm", "tamper")
    with pytest.raises(ValueError, match="organizer-owned"):
        prepare(trusted, candidate, tmp_path / "staged")


@pytest.mark.parametrize("path", ["README.md", "BASELINE.json", "baseline/submission/Solution.lean",
                                  ".github/workflows/benchmark.yml"])
def test_matching_baseline_bytes_never_exempt_frozen_files(tmp_path, path):
    trusted, candidate = fixture(tmp_path)
    changed = candidate / path
    changed.parent.mkdir(parents=True, exist_ok=True)
    changed.write_text("tampered organizer input")
    git(candidate, "add", ".")
    git(candidate, "commit", "-qm", "change frozen input")
    assert common.digest_paths(candidate / "submission") == common.digest_paths(trusted / "baseline/submission")
    with pytest.raises(ValueError, match="organizer-owned"):
        prepare(trusted, candidate, tmp_path / "staged")


def test_matching_baseline_cannot_precede_the_frozen_metadata_commit(tmp_path):
    trusted, candidate = fixture(tmp_path)
    metadata = common.read_object(trusted / "BASELINE.json")
    metadata["receipt_note"] = "new organizer metadata"
    common.write_json(trusted / "BASELINE.json", metadata)
    git(trusted, "add", ".")
    git(trusted, "commit", "-qm", "update frozen metadata")
    with pytest.raises(ValueError, match="organizer-owned"):
        prepare(trusted, candidate, tmp_path / "staged", mode="official")


@pytest.mark.parametrize("mode", ["official", "dev"])
def test_bundled_baseline_dispatch_has_the_same_frozen_tree_rules(tmp_path, mode):
    trusted, candidate = fixture(tmp_path)
    sha = git(candidate, "rev-parse", "HEAD").decode().strip()
    result = prepare_dev.prepare(trusted, candidate, tmp_path / "staged",
        trusted_sha=git(trusted, "rev-parse", "HEAD").decode().strip(),
        candidate_sha=sha, ref="yukon/baseline/" + sha + "/full", mode=mode)
    assert result["mode"] == mode and result["pinned_baseline"] is True


@pytest.mark.parametrize("fault", ["missing", "digest", "path", "scope", "schema"])
def test_dispatch_rejects_missing_or_stale_bundled_source(tmp_path, fault):
    trusted, candidate = fixture(tmp_path)
    metadata = common.read_object(trusted / "BASELINE.json")
    if fault == "missing":
        shutil.rmtree(trusted / "baseline/submission")
    elif fault in ("digest", "path"):
        metadata["source"][{"digest": "sha256"}.get(fault, fault)] = "wrong"
    else:
        metadata[{"schema": "schema_version"}.get(fault, fault)] = "wrong"
    common.write_json(trusted / "BASELINE.json", metadata)
    with pytest.raises(ValueError):
        prepare(trusted, candidate, tmp_path / "staged")
    assert not (tmp_path / "staged").exists()


def test_dispatch_from_parentless_shallow_clones_without_a_remote(tmp_path):
    trusted, _ = fixture(tmp_path)
    snapshot = tmp_path / "public snapshot"
    shutil.copytree(trusted, snapshot, ignore=shutil.ignore_patterns(".git"))
    git(snapshot, "init", "-q")
    git(snapshot, "add", ".")
    git(snapshot, "commit", "-qm", "public snapshot")
    clones = [tmp_path / "shallow trusted", tmp_path / "shallow candidate"]
    for clone in clones:
        subprocess.run(["git", "clone", "-q", "--depth=1", snapshot.as_uri(), str(clone)], check=True)
        git(clone, "remote", "remove", "origin")
        assert git(clone, "rev-parse", "--is-shallow-repository").strip() == b"true"
        assert git(clone, "rev-list", "--count", "HEAD").strip() == b"1"
        assert git(clone, "remote").strip() == b""
    result = prepare(*clones, tmp_path / "staged", mode="official")
    assert result["pinned_baseline"] is True
    assert result["trusted_sha"] == result["candidate_sha"]


def test_workflow_only_dispatches_and_pins_every_checkout():
    wf = workflow()
    assert set(wf["on"]) == {"workflow_dispatch"}
    assert "yukon_evaluation" not in wf["on"]["workflow_dispatch"]["inputs"]
    for job in (wf["jobs"]["prepare"], wf["jobs"]["evaluate"]):
        assert "github.event.repository.default_branch" not in str(job)
        assert "github.ref_name ==" not in job.get("if", "")
        refs = [step["with"]["ref"] for step in job["steps"] if step.get("uses", "").startswith("actions/checkout@")]
        assert refs == ["${{ needs.identity.outputs.trusted_sha }}", "${{ github.sha }}"]
        staging = next(s for s in job["steps"] if "scripts/prepare_dev.py" in s.get("run", ""))
        assert "--mode official" in staging["run"]


@pytest.mark.parametrize("anchor", ["", "main", "a" * 39, "A" * 40, "a" * 40])
def test_workflow_trust_anchor_validation_executes_and_fails_closed(tmp_path, anchor):
    code = workflow()["jobs"]["identity"]["steps"][0]["run"]
    output = tmp_path / "output"
    process = subprocess.run(["bash", "-e", "-c", code], capture_output=True, text=True,
        env={**os.environ, "TRUSTED_SHA": anchor, "CANDIDATE_SHA": "b" * 40,
             "SUBMISSION_REF": "", "GITHUB_OUTPUT": str(output)})
    assert (process.returncode == 0) == (anchor == "a" * 40)
    if process.returncode == 0:
        assert output.read_text() == "trusted_sha=" + anchor + "\ncandidate_sha=" + "b" * 40 + "\n"
    else:
        assert not output.exists()


def test_workflow_score_artifact_is_single_mandatory_file_and_path_persists():
    steps = workflow()["jobs"]["evaluate"]["steps"]
    uploads = [s for s in steps if s.get("uses", "").startswith("actions/upload-artifact@")]
    scores = [s for s in uploads if "score.json" in s["with"]["path"]]
    assert len(scores) == 1
    assert scores[0]["with"] == {"name": "benchmark-score", "path": "trusted/scripts/score.json", "if-no-files-found": "error"}
    assert "if" not in scores[0]  # default success(); failed evaluations do not publish scores
    assert any('"$GITHUB_PATH"' in s.get("run", "") for s in steps)
    gate = next(s for s in steps if "scripts/check_dev_score.py" in s.get("run", ""))
    assert "--mode official" in gate["run"] and "--require-secret-seeds" in gate["run"]


def test_workflow_budgets_cover_every_required_scenario():
    from run import TIMEOUTS
    profile = common.read_object(ROOT / "profiles/dev/profile.json")
    # the C build, the budget of every scenario, and headroom for cleanup
    assert TIMEOUTS["simulation"] >= 1200 + profile["scenario_timeout_s"] * len(profile["scenarios"]) + 300
    job_seconds = int(workflow()["jobs"]["evaluate"]["timeout-minutes"]) * 60
    assert job_seconds >= sum(TIMEOUTS.values()) + 20 * 60


def score_fixture():
    metrics = {"mode": "dev", "profile_id": "consensus-fast-dev-v5", "verified": True, "profile_compliant": True,
               **dict.fromkeys(("submission_sha256", "contract_sha256", "artifact_sha256", "profile_sha256"), "a" * 64)}
    return ({"score": 61459150, "metrics": metrics},
            {"mode": "dev", "submission_sha256": "a" * 64},
            {"mode": "dev", "status": "completed", "score": 61459150, **metrics})


# One propagation delay of 50 ms after the modeled initialization of 10 us.
DEV_FLOOR = 50_010_000


def test_dev_floor_is_one_hop_in_every_scenario():
    floor, floors = common.latency_floor_ns(ROOT / "profiles/dev/profile.json")
    assert floor == DEV_FLOOR and len(floors) == 4 and set(floors.values()) == {DEV_FLOOR}
    assert check_dev_score.PROFILE == ROOT / "profiles/dev/profile.json"


@pytest.mark.parametrize("value,accepted", [(DEV_FLOOR, True), (DEV_FLOOR - 1, False), (12345, False), (0, False)])
def test_uploaded_score_cannot_be_below_one_hop(value, accepted):
    score, provenance, evaluation = score_fixture()
    score["score"] = evaluation["score"] = value
    if accepted:
        check_dev_score.check(score, provenance, evaluation, DEV_FLOOR)
    else:
        with pytest.raises(ValueError, match="one-hop latency floor"):
            check_dev_score.check(score, provenance, evaluation, DEV_FLOOR)


@pytest.mark.parametrize("floor", [None, True, 50_010_000.0, "50010000"])
def test_upload_gate_needs_an_integer_floor(floor):
    score, provenance, evaluation = score_fixture()
    with pytest.raises(ValueError):
        check_dev_score.check(score, provenance, evaluation, floor)


@pytest.mark.parametrize("fault", [None, "mode", "profile_id", "verified", "profile_compliant", "dispatch", "evaluation", "score"])
def test_uploaded_score_requires_real_dev_success_and_dispatch_binding(fault):
    score, provenance, evaluation = score_fixture()
    if fault in ("mode", "verified", "profile_compliant"):
        score["metrics"][fault] = False
    elif fault == "profile_id":
        score["metrics"]["profile_id"] = "consensus-fast-dev-v1"
    elif fault == "dispatch":
        provenance["submission_sha256"] = "b" * 64
    elif fault == "evaluation":
        evaluation["score"] = 61459151
    elif fault == "score":
        score["score"] = True
    if fault:
        with pytest.raises(ValueError):
            check_dev_score.check(score, provenance, evaluation, DEV_FLOOR)
    else:
        check_dev_score.check(score, provenance, evaluation, DEV_FLOOR)


def test_score_gate_rejects_mixed_dispatch_mode():
    score, provenance, evaluation = score_fixture()
    provenance["mode"] = "official"
    with pytest.raises(ValueError, match="provenance mode"):
        check_dev_score.check(score, provenance, evaluation, DEV_FLOOR, mode="dev")


def test_hosted_score_gate_rejects_public_or_uncommitted_seeds():
    score, provenance, evaluation = score_fixture()
    score["metrics"]["mode"] = evaluation["mode"] = provenance["mode"] = "official"
    score["metrics"]["seeds"] = evaluation["seeds"] = "public"
    with pytest.raises(ValueError, match="keyed seeds"):
        check_dev_score.check(score, provenance, evaluation, DEV_FLOOR,
                              mode="official", require_secret_seeds=True)
    commitment = "c" * 64
    score["metrics"].update(seeds="secret", seed_commitment=commitment)
    evaluation.update(seeds="secret", seed_commitment=commitment)
    check_dev_score.check(score, provenance, evaluation, DEV_FLOOR,
                          mode="official", require_secret_seeds=True)


@pytest.mark.parametrize("key,accepted", [
    ("", False), ("short", False), ("x" * 31, False), ("x" * 32, True),
    ("é" * 32, False), (" " + "x" * 32, False), ("x" * 32 + "\n", False),
])
def test_workflow_validates_secret_before_setup_without_printing_it(key, accepted):
    wf = workflow()
    identity = wf["jobs"]["identity"]["steps"]
    gate = next(step for step in identity if step.get("name") == "Validate hosted grading key")
    assert gate["env"]["CONSENSUS_SEED_KEY"] == "${{ secrets.CONSENSUS_SEED_KEY }}"
    process = subprocess.run(["bash", "-e", "-c", gate["run"]], capture_output=True,
                             text=True, env={**os.environ, "CONSENSUS_SEED_KEY": key})
    assert (process.returncode == 0) is accepted
    if key:
        assert key not in process.stdout and key not in process.stderr
    assert "print" not in gate["run"] and "echo" not in gate["run"]
    evaluate_steps = wf["jobs"]["evaluate"]["steps"]
    assert identity.index(gate) < len(identity)
    assert any(step.get("name") == "Setup" for step in evaluate_steps)


def test_missing_score_is_a_hard_cli_failure(tmp_path):
    result = subprocess.run([sys.executable, str(ROOT / "scripts/check_dev_score.py"), "--score", str(tmp_path / "missing")],
                            capture_output=True)
    assert result.returncode != 0
