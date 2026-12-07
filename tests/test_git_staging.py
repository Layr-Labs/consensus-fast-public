import shutil
import subprocess
from pathlib import Path

import pytest
from stage_submission import stage


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), "-c", "commit.gpgsign=false",
                                   "-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid", *args])


def repo_with_candidate(tmp_path):
    repo = tmp_path / "source"
    repo.mkdir()
    git(repo, "init", "-q")
    (repo / "README.md").write_text("frozen")
    (repo / "submission/ConsensusCandidate").mkdir(parents=True)
    (repo / "submission/Solution.lean").write_text("import Consensus")
    (repo / "submission/ConsensusCandidate/Protocol.lean").write_text("import Consensus")
    git(repo, "add", ".")
    git(repo, "commit", "-qm", "fixture")
    return repo


def test_only_committed_submission_is_staged(tmp_path):
    source = repo_with_candidate(tmp_path)
    (source / "submission/Solution.lean").write_text("uncommitted change")
    (source / "submission/untracked.py").write_text("not staged")
    target = tmp_path / "target"
    stage(source, target, source)
    assert (target / "Solution.lean").read_text() == "import Consensus"
    assert not (target / "untracked.py").exists()
    assert not (target / "README.md").exists()


def test_changes_in_earlier_commits_are_rejected(tmp_path):
    trusted = repo_with_candidate(tmp_path)
    candidate = tmp_path / "clone"
    subprocess.run(["git", "clone", "-q", str(trusted), str(candidate)], check=True)
    (candidate / "README.md").write_text("tampered")
    git(candidate, "add", ".")
    git(candidate, "commit", "-qm", "changed harness")
    (candidate / "submission/Solution.lean").write_text("import Consensus\n")
    git(candidate, "add", ".")
    git(candidate, "commit", "-qm", "submission only")
    with pytest.raises(ValueError, match="organizer-owned"):
        stage(candidate, tmp_path / "target", trusted)


def test_committed_symlink_is_rejected(tmp_path):
    source = repo_with_candidate(tmp_path)
    (source / "submission/ConsensusCandidate/Evil.lean").symlink_to("../../README.md")
    git(source, "add", ".")
    git(source, "commit", "-qm", "symlink")
    with pytest.raises(ValueError, match="non-regular"):
        stage(source, tmp_path / "target")
