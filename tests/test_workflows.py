from pathlib import Path
import re
import sys

import yaml
import common
import readiness

ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "simulator"))  # at the end: scripts/ also has a module named run
import object_cache

# Every file of the directory: GitHub also runs a workflow named *.yaml, so a file that these
# tests do not read must not exist.
WORKFLOWS = sorted((ROOT / ".github/workflows").iterdir())


def test_every_workflow_file_is_read_by_these_tests():
    assert WORKFLOWS and all(path.is_file() and path.suffix == ".yml" for path in WORKFLOWS), WORKFLOWS


def test_readiness_is_unavailable_for_placeholder_components(layout):
    config = common.read_object(layout.root / "integration.json")
    config["components"]["verifier"] = "placeholder"
    config["components"]["adapter"] = "placeholder"
    common.write_json(layout.root / "integration.json", config)
    result = readiness.inspect(layout.root)
    assert result["ready"] is False
    assert result["status"] == "unavailable"
    assert any("verifier" in problem for problem in result["blockers"])
    assert any("adapter" in problem for problem in result["blockers"])
    assert not any("simulator" in problem for problem in result["blockers"])


def test_ci_can_validate_a_manually_created_root_branch():
    workflow = yaml.load((ROOT / ".github/workflows/ci.yml").read_text(), Loader=yaml.BaseLoader)
    assert "workflow_dispatch" in workflow["on"]


def test_workflows_have_standard_runners_and_readonly_permissions():
    for path in WORKFLOWS:
        workflow = yaml.load(path.read_text(), Loader=yaml.BaseLoader)
        assert workflow["permissions"] == {"contents": "read"}
        for job in workflow["jobs"].values():
            assert job["runs-on"] == "ubuntu-latest"
            for step in job["steps"]:
                if step.get("uses", "").startswith("actions/checkout@"):
                    assert step["with"]["persist-credentials"] == "false"


def test_real_grading_jobs_require_readiness():
    for filename, job in (("ci.yml", "baseline"), ("benchmark.yml", "evaluate")):
        workflow = yaml.load((ROOT / ".github/workflows" / filename).read_text(), Loader=yaml.BaseLoader)
        assert ".outputs.ready == 'true'" in workflow["jobs"][job]["if"]


def test_diagnostics_upload_only_fresh_collector_output():
    for path in WORKFLOWS:
        workflow = yaml.load(path.read_text(), Loader=yaml.BaseLoader)
        for job in workflow["jobs"].values():
            for index, step in enumerate(job["steps"]):
                if not step.get("uses", "").startswith("actions/upload-artifact@"):
                    continue
                if step["with"]["name"] == "benchmark-score":
                    assert step["with"]["path"] == "trusted/scripts/score.json"
                    continue
                assert step["with"]["path"] in {"diagnostics/", "trusted/diagnostics/"}
                assert step["with"]["include-hidden-files"] == "true"
                collector = job["steps"][index - 1]
                assert collector["run"] == "python3 scripts/collect_diagnostics.py"
                assert collector["if"] == "always()" and collector["id"] == "diagnostics"
                assert step["if"] == "always() && steps.diagnostics.outcome == 'success'"


def test_benchmark_runs_do_not_cancel_other_submissions():
    workflow = yaml.load((ROOT / ".github/workflows/benchmark.yml").read_text(), Loader=yaml.BaseLoader)
    # Use GitHub's independent-run default, including concurrent manual dispatches.
    assert "concurrency" not in workflow
    assert all("concurrency" not in job for job in workflow["jobs"].values())


def test_maintainer_proof_workflow_requires_manual_trust_acknowledgement():
    workflow = yaml.load((ROOT / ".github/workflows/proof-validation.yml").read_text(), Loader=yaml.BaseLoader)
    assert set(workflow["on"]) == {"workflow_dispatch"}
    ack = workflow["on"]["workflow_dispatch"]["inputs"]["trusted_source"]
    assert ack["required"] == "true" and ack["default"] == "false"
    assert workflow["jobs"]["proof"]["if"] == "inputs.trusted_source == true"


def test_capturing_test_output_preserves_failure_status():
    workflow = yaml.load((ROOT / ".github/workflows/ci.yml").read_text(), Loader=yaml.BaseLoader)
    step = next(step for step in workflow["jobs"]["scaffold"]["steps"]
                if step.get("name") == "Run integration tests")
    assert "set -o pipefail" in step["run"]
    assert "2>&1 | tee results/pytest.log" in step["run"]


def steps(filename: str, job: str) -> list[dict]:
    workflow = yaml.load((ROOT / ".github/workflows" / filename).read_text(), Loader=yaml.BaseLoader)
    return workflow["jobs"][job]["steps"]


def test_every_action_is_pinned_to_a_commit():
    for path in WORKFLOWS:
        workflow = yaml.load(path.read_text(), Loader=yaml.BaseLoader)
        for job in workflow["jobs"].values():
            for step in job["steps"]:
                if "uses" in step:
                    assert re.fullmatch(r"actions/[a-z-]+(/[a-z]+)?@[0-9a-f]{40}", step["uses"]), (path.name, step["uses"])


def test_benchmark_reads_the_object_store_and_never_writes_it():
    """A cache saved by a run on a submission branch would be visible to that branch only, and
    a benchmark job has nothing to save: only bytes with a pinned digest are used."""
    evaluate = steps("benchmark.yml", "evaluate")
    cached = [step for step in evaluate if step.get("uses", "").startswith("actions/cache")]
    assert [step["uses"].split("@")[0] for step in cached] == [
        "actions/cache/restore",
        "actions/cache/restore",
    ]
    packages_restore, objects_restore = cached
    for restore in cached:
        assert set(restore["with"]) == {"path", "key"}  # no restore-keys: another manifest's store is of no use
    names = [step.get("name") for step in evaluate]
    assert names.index(packages_restore["name"]) < names.index("Setup")
    assert names.index("Setup") < names.index(objects_restore["name"]) < names.index("Verify, simulate, and score MVP")
    for job in ("identity", "prepare"):
        assert not any(step.get("uses", "").startswith("actions/cache") for step in steps("benchmark.yml", job))


def test_the_object_store_is_saved_under_the_address_the_benchmark_reads():
    """GitHub addresses a cache by its key and by the text of its path."""
    restores = [step for step in steps("benchmark.yml", "evaluate")
                if step.get("uses", "").startswith("actions/cache/restore@")]
    warm = steps("object-store.yml", "warm")
    lookups = [step for step in warm
               if step.get("uses", "").startswith("actions/cache/restore@")
               and step["with"].get("lookup-only") == "true"]
    saves = [step for step in warm if step.get("uses", "").startswith("actions/cache/save@")]

    expected = [
        ("trusted/.cache/grader-packages", "grader-packages-${{ hashFiles('trusted/verifier/IMAGE.json') }}"),
        ("trusted/.cache/sim-objects", "sim-objects-${{ hashFiles('trusted/simulator/OBJECTS.json') }}"),
    ]
    assert [(s["with"]["path"], s["with"]["key"]) for s in restores] == expected
    assert [(s["with"]["path"], s["with"]["key"]) for s in lookups] == expected
    assert [(s["with"]["path"], s["with"]["key"]) for s in saves] == expected
    assert [s["id"] for s in lookups] == ["packages", "store"]
    # the store is the one the simulator fills, in the checkout the steps run in
    assert expected[1][0] == "trusted/" + object_cache.STORE

    all_cache_steps = restores + [step for step in warm if step.get("uses", "").startswith("actions/cache/")]
    assert len({step["uses"].split("@")[1] for step in all_cache_steps}) == 1

    checkout = warm[0]
    assert checkout["uses"].startswith("actions/checkout@") and checkout["with"]["path"] == "trusted"
    for step in warm:
        if "run" in step and "GITHUB_PATH" not in step["run"]:
            assert step["working-directory"] == "trusted"
    # every step after the lookups is pinned to its exact cache-miss condition
    after = warm[warm.index(lookups[-1]) + 1:]
    expected_conditions = {
        "Download and verify the locked grader packages": "steps.packages.outputs.cache-hit != 'true'",
        "Save the locked grader packages": "steps.packages.outputs.cache-hit != 'true'",
        "Restore the locked grader packages": (
            "steps.store.outputs.cache-hit != 'true' && steps.packages.outputs.cache-hit == 'true'"
        ),
        "Setup": "steps.store.outputs.cache-hit != 'true'",
        "Persist pinned Lean PATH": "steps.store.outputs.cache-hit != 'true'",
        "Build the MVP baseline through the official pipeline": "steps.store.outputs.cache-hit != 'true'",
        "Report what the build left in the store": "steps.store.outputs.cache-hit != 'true'",
        "Save the store": "steps.store.outputs.cache-hit != 'true'",
    }
    assert [(step.get("name"), step.get("if")) for step in after] == list(expected_conditions.items())


def test_only_the_object_store_workflow_may_save_a_cache():
    """The benchmark unpacks a cache archive before it checks anything, so the right to
    write the cache is limited to one workflow that takes no input and uses no secret."""
    modes, users = {}, {}
    for path in WORKFLOWS:
        workflow = yaml.load(path.read_text(), Loader=yaml.BaseLoader)
        modes[path.name] = workflow.get("cache-mode")
        assert not any("cache-mode" in job for job in workflow["jobs"].values()), path.name  # no job widens it
        users[path.name] = sorted({step["uses"].split("@")[0] for job in workflow["jobs"].values()
                                   for step in job["steps"] if step.get("uses", "").startswith("actions/cache")})
    assert modes == {"benchmark.yml": "read", "object-store.yml": "write", "ci.yml": "none",
                     "calibration.yml": "none", "proof-validation.yml": "none"}
    assert users == {"benchmark.yml": ["actions/cache/restore"], "ci.yml": [], "calibration.yml": [],
                     "object-store.yml": ["actions/cache/restore", "actions/cache/save"], "proof-validation.yml": []}


def test_the_object_store_workflow_needs_no_secret_and_takes_no_outside_input():
    text = (ROOT / ".github/workflows/object-store.yml").read_text()
    workflow = yaml.load(text, Loader=yaml.BaseLoader)
    assert set(workflow["on"]) == {"workflow_dispatch", "schedule", "push"}
    assert workflow["on"]["push"]["branches"] == ["main"]
    assert "simulator/OBJECTS.json" in workflow["on"]["push"]["paths"]
    assert "verifier/IMAGE.json" in workflow["on"]["push"]["paths"]
    assert "secrets." not in text and "CONSENSUS_SEED_KEY" not in text
    assert "github.event" not in text and "inputs." not in text


def test_the_object_store_workflow_builds_only_the_bundled_baseline():
    """The sole cache writer uses a content-pinned fixture in its own shallow checkout."""
    warm = steps("object-store.yml", "warm")
    names = [step.get("name") for step in warm]
    checkouts = [step for step in warm if step.get("uses", "").startswith("actions/checkout@")]
    assert len(checkouts) == 1 and checkouts[0]["with"]["path"] == "trusted"
    assert "ref" not in checkouts[0]["with"]
    build = warm[names.index("Build the MVP baseline through the official pipeline")]
    assert warm.index(checkouts[0]) < warm.index(build) < names.index("Save the store")
    lines = [line.strip() for line in build["run"].splitlines()]
    assert lines[0] == "python3 scripts/check_baseline.py --mode official || {"
    assert lines[-2:] == ["python3 simulator/object_cache.py status --complete", "}"]
    runs = "\n".join(step["run"] for step in warm if "run" in step)
    assert "scripts/run.py" not in runs and "--submission" not in runs and "--source" not in runs


def test_baseline_workflows_need_only_one_shallow_checkout_and_no_history():
    for filename, job in (("ci.yml", "baseline"), ("object-store.yml", "warm"),
                          ("calibration.yml", "calibration")):
        selected = steps(filename, job)
        checkouts = [step for step in selected if step.get("uses", "").startswith("actions/checkout@")]
        assert len(checkouts) == 1
        assert checkouts[0]["with"].get("fetch-depth", "1") == "1"
        commands = "\n".join(step.get("run", "") for step in selected)
        assert "source_revision" not in commands and "git fetch" not in commands and "git archive" not in commands
    calibration = steps("calibration.yml", "calibration")
    staging = next(s for s in calibration if "scripts/baseline_source.py" in s.get("run", ""))
    assert "--metadata ADAPTER_BASELINE.json" in staging["run"]
    assert "--destination .work/calibration-baseline-source" in staging["run"]
    setup = next(s for s in calibration if s.get("run") == "bash scripts/setup.sh")
    assert calibration.index(staging) < calibration.index(setup)
