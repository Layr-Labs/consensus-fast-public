"""The ABI helper is self-contained even in a shallow, single-root clone without a remote."""
import json
import os
from pathlib import Path
import shutil
import subprocess

import pytest
import common
from baseline_fixtures import source_metadata
from test_git_staging import git, repo_with_candidate

ROOT = Path(__file__).resolve().parents[1]


def helper_checkout(tmp_path, shallow=False):
    source = repo_with_candidate(tmp_path)
    shutil.copytree(source / "submission", source / "baseline/submission")
    digest = common.digest_paths(source / "baseline/submission")
    (source / "submission/Solution.lean").write_text("import Consensus\n-- another candidate\n")
    scripts = source / "scripts"
    scripts.mkdir()
    for name in ("test_baseline.sh", "common.py", "baseline_source.py"):
        shutil.copyfile(ROOT / "scripts" / name, scripts / name)
    (source / "verifier").mkdir()
    shutil.copyfile(ROOT / "verifier/check_submission.py", source / "verifier/check_submission.py")
    # Stub only the expensive stages; the real loader, source layout and digest
    # checks execute in the clone, which has no predecessor commit or remote.
    (scripts / "setup.sh").write_text("touch setup-called\n")
    (scripts / "calibrate.py").write_text('''import argparse, json
from pathlib import Path
from common import digest_paths
p = argparse.ArgumentParser()
p.add_argument('--submission', type=Path, required=True)
p.add_argument('--work', type=Path, required=True)
a = p.parse_args()
a.work.mkdir(parents=True)
(a.work / 'selected.json').write_text(json.dumps({
    'digest': digest_paths(a.submission),
    'source': str(a.submission),
    'solution': (a.submission / 'Solution.lean').read_text()}))
''')
    (scripts / "check_adapter.py").write_text('''import argparse
from pathlib import Path
p = argparse.ArgumentParser()
p.add_argument('--work', type=Path, required=True)
a = p.parse_args()
assert (a.work / 'selected.json').is_file()
(a.work / 'probe-called').touch()
''')
    common.write_json(source / "ADAPTER_BASELINE.json", source_metadata(source, scope="dev"))
    # Scoring metadata must not redirect the Das-specific calibration probe.
    common.write_json(source / "BASELINE.json", {"status": "pending"})
    git(source, "add", ".")
    git(source, "commit", "--amend", "-qm", "single public snapshot")
    if shallow:
        checkout = tmp_path / "shallow checkout"
        subprocess.run(["git", "clone", "-q", "--depth=1", source.as_uri(), str(checkout)], check=True)
        git(checkout, "remote", "remove", "origin")
        assert git(checkout, "rev-parse", "--is-shallow-repository").strip() == b"true"
    else:
        checkout = source
    assert git(checkout, "rev-list", "--count", "HEAD").strip() == b"1"
    assert git(checkout, "remote").strip() == b""
    (checkout / "submission/Solution.lean").write_text("uncommitted candidate change")
    return checkout, digest


def run_helper(checkout, tmp_path):
    scratch = tmp_path / "temporary sources"
    scratch.mkdir()
    work = tmp_path / "calibration evidence"
    result = subprocess.run(["bash", str(checkout / "scripts/test_baseline.sh"), str(work)],
                            cwd=tmp_path, env={**os.environ, "TMPDIR": str(scratch)},
                            capture_output=True, text=True, timeout=30)
    assert list(scratch.iterdir()) == []
    return result, work


@pytest.mark.parametrize("shallow", [False, True])
def test_helper_uses_bundled_source_and_preserves_current_checkout(tmp_path, shallow):
    checkout, digest = helper_checkout(tmp_path, shallow)
    head = git(checkout, "rev-parse", "HEAD")
    result, work = run_helper(checkout, tmp_path)
    assert result.returncode == 0, result.stdout + result.stderr
    selected = json.loads((work / "selected.json").read_text())
    assert selected["digest"] == digest
    assert selected["solution"] == "import Consensus"
    assert not Path(selected["source"]).exists()
    assert (work / "probe-called").exists()
    assert git(checkout, "rev-parse", "HEAD") == head
    assert (checkout / "submission/Solution.lean").read_text() == "uncommitted candidate change"


@pytest.mark.parametrize("fault", ["digest", "missing", "symlink", "parent_symlink"])
def test_helper_rejects_invalid_bundled_source_before_running_setup(tmp_path, fault):
    checkout, _ = helper_checkout(tmp_path)
    path = checkout / "ADAPTER_BASELINE.json"
    metadata = json.loads(path.read_text())
    if fault == "digest":
        metadata["source"]["sha256"] = "0" * 64
        path.write_text(json.dumps(metadata))
    elif fault == "missing":
        shutil.rmtree(checkout / "baseline/submission")
    elif fault == "symlink":
        target = checkout / "baseline/submission/Solution.lean"
        target.unlink()
        target.symlink_to(checkout / "submission/Solution.lean")
    else:
        (checkout / "baseline").rename(tmp_path / "outside")
        (checkout / "baseline").symlink_to(tmp_path / "outside", target_is_directory=True)
    result, work = run_helper(checkout, tmp_path)
    assert result.returncode != 0
    assert "Baseline staging failed" in result.stderr
    assert not (checkout / "setup-called").exists()
    assert not work.exists()
