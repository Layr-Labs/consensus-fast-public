"""Fixture source checks work independently of candidate source, Git and previous runs."""
from pathlib import Path
import shutil

import pytest
import baseline_source
import common
from baseline_fixtures import measured_metadata, source_metadata


@pytest.fixture
def bundled(layout):
    common.write_json(layout.root / "BASELINE.json", measured_metadata(layout.root))
    return layout


def test_staging_uses_only_checked_fixture_bytes(bundled, tmp_path):
    (bundled.candidate / "Solution.lean").write_text("unrelated current candidate")
    destination = tmp_path / "fresh source"
    metadata = baseline_source.stage(bundled.root, destination)
    assert common.digest_paths(destination) == metadata["source"]["sha256"]
    assert (destination / "Solution.lean").read_bytes() == (bundled.root / "baseline/submission/Solution.lean").read_bytes()
    with pytest.raises(ValueError, match="must not already exist"):
        baseline_source.stage(bundled.root, destination)


@pytest.mark.parametrize("path", ["baseline", "baseline/submission", "baseline/submission/ConsensusCandidate",
                                  "baseline/submission/Solution.lean", "BASELINE.json"])
def test_symlinked_fixture_components_are_rejected(bundled, tmp_path, path):
    selected = bundled.root / path
    outside = tmp_path / "outside"
    selected.rename(outside)
    selected.symlink_to(outside, target_is_directory=outside.is_dir())
    with pytest.raises(ValueError, match="symlinked|non-regular"):
        baseline_source.stage(bundled.root, tmp_path / "destination")
    assert not (tmp_path / "destination").exists()


@pytest.mark.parametrize("source", [None, [], {}, {"kind": "git", "path": "baseline/submission", "sha256": "a" * 64},
    {"kind": "bundled", "path": "submission", "sha256": "a" * 64},
    {"kind": "bundled", "path": "../outside", "sha256": "a" * 64}])
def test_only_the_canonical_bundled_source_is_accepted(bundled, source):
    metadata = common.read_object(bundled.root / "BASELINE.json")
    metadata["source"] = source
    common.write_json(bundled.root / "BASELINE.json", metadata)
    with pytest.raises(ValueError, match="baseline source"):
        baseline_source.load(bundled.root)


def test_unexpected_fixture_files_are_rejected_even_when_rehashed(bundled):
    (bundled.root / "baseline/submission/extra.py").write_text("# not Lean source")
    common.write_json(bundled.root / "BASELINE.json", source_metadata(bundled.root))
    with pytest.raises(ValueError, match="unexpected file"):
        baseline_source.load(bundled.root)


def test_staging_detects_source_changes_during_copy(bundled, tmp_path, monkeypatch):
    original = shutil.copytree
    def changed(source, destination, *args, **kwargs):
        result = original(source, destination, *args, **kwargs)
        target = Path(destination) / "Solution.lean"
        if target.is_file():
            target.write_text("changed during copy")
        return result
    monkeypatch.setattr(baseline_source.shutil, "copytree", changed)
    destination = tmp_path / "staged"
    with pytest.raises(ValueError, match="changed during staging"):
        baseline_source.stage(bundled.root, destination)
    assert not destination.exists()
    assert not list(tmp_path.glob("baseline-*"))


def test_staging_cannot_recurse_into_its_source(bundled):
    with pytest.raises(ValueError, match="outside the source fixture"):
        baseline_source.stage(bundled.root, bundled.root / "baseline/submission/nested")


def test_pending_source_can_be_checked_but_cannot_claim_a_receipt(bundled, tmp_path):
    metadata = source_metadata(bundled.root, status="pending")
    common.write_json(bundled.root / "BASELINE.json", metadata)
    baseline_source.stage(bundled.root, tmp_path / "staged")
    with pytest.raises(baseline_source.PendingReceipt):
        baseline_source.require_receipt(bundled.root, metadata, bundled.root / "profiles/dev/profile.json")
