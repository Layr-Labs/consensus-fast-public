"""Only bounded ordinary copies of known host-stage files reach CI uploads."""
import json
import os
from pathlib import Path
import subprocess
import sys

import pytest
import collect_diagnostics as diagnostics

ROOT = Path(__file__).resolve().parents[1]


def put(root, path, text="stage log"):
    target = root / path
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(text)
    return target


def test_only_known_host_files_are_copied(tmp_path):
    for path in ("results/evaluation.json", ".work/run/trusted-build.log", ".work/run/replay.log",
                 ".work/run/proof-build.log", ".work/run/simulate-n4.log",
                 ".work/run/simulation.json", "results/pytest.log"):
        put(tmp_path, path)
    for path in ("results/arbitrary.log", ".work/run/arbitrary.log", ".work/run/project/.lake/build/x.log",
                 ".work/run/output/evil.log", ".work/run/simulation/n4/runs.jsonl", "scripts/score.json"):
        put(tmp_path, path, "must not upload")
    destination = tmp_path / "diagnostics"
    result = diagnostics.collect(tmp_path, destination)
    assert len(result["copied"]) == 7
    assert not list(destination.rglob("score.json"))
    assert not result["skipped"]
    for path in destination.rglob("*"):
        if path.is_file():
            assert "must not upload" not in path.read_text()
    assert (destination / ".work/run/proof-build.log").read_text() == "stage log"
    assert json.loads((destination / "manifest.json").read_text()) == result


@pytest.mark.parametrize("component", ["file", "results", "work", "run", "hardlink"])
def test_links_do_not_publish_outside_files(tmp_path, component):
    root = tmp_path / "checkout"
    root.mkdir()
    outside = put(tmp_path, "outside/proof-build.log", "private host content")
    put(tmp_path, "outside/evaluation.json", "private host content")
    if component == "results":
        (root / "results").symlink_to(outside.parent, target_is_directory=True)
    elif component == "work":
        (root / ".work").symlink_to(outside.parent, target_is_directory=True)
    elif component == "run":
        (root / ".work").mkdir()
        (root / ".work/run").symlink_to(outside.parent, target_is_directory=True)
    else:
        (root / ".work/run").mkdir(parents=True)
        target = root / ".work/run/proof-build.log"
        if component == "hardlink":
            os.link(outside, target)
        else:
            target.symlink_to(outside)
    destination = root / "diagnostics"
    result = diagnostics.collect(root, destination)
    assert not result["copied"]
    assert all(not p.is_symlink() for p in destination.rglob("*"))
    assert "private host content" not in (destination / "manifest.json").read_text()


def test_fifo_does_not_block_collector(tmp_path):
    run = tmp_path / ".work/run"
    run.mkdir(parents=True)
    os.mkfifo(run / "proof-build.log")
    subprocess.run([sys.executable, str(ROOT / "scripts/collect_diagnostics.py"), "--root", str(tmp_path)],
                   check=True, timeout=5, capture_output=True)
    manifest = json.loads((tmp_path / "diagnostics/manifest.json").read_text())
    assert not manifest["copied"]
    assert manifest["skipped"][0]["path"] == ".work/run/proof-build.log"


def test_oversize_and_total_limits(tmp_path, monkeypatch):
    monkeypatch.setattr(diagnostics, "MAX_FILE_BYTES", 8)
    monkeypatch.setattr(diagnostics, "MAX_TOTAL_BYTES", 10)
    put(tmp_path, "results/readiness.json", "123456")
    put(tmp_path, "results/evaluation.json", "123456")
    put(tmp_path, "results/simulation.json", "x" * 9)
    result = diagnostics.collect(tmp_path, tmp_path / "diagnostics")
    assert result["copied"] == ["results/readiness.json"]
    reasons = [entry["reason"] for entry in result["skipped"]]
    assert "total upload size limit reached" in reasons
    assert "file exceeds size limit" in reasons


def test_existing_destination_is_not_reused(tmp_path):
    destination = tmp_path / "diagnostics"
    put(destination, "keep", "existing evidence")
    with pytest.raises(FileExistsError):
        diagnostics.collect(tmp_path, destination)
    assert (destination / "keep").read_text() == "existing evidence"


def test_output_write_failure_fails_collection(tmp_path, monkeypatch):
    put(tmp_path, "results/evaluation.json", '{"status": "verified"}')
    destination = tmp_path / "diagnostics"
    original_write_bytes = Path.write_bytes

    def partial_write_then_fail(path, data):
        original_write_bytes(path, data[:3])
        raise OSError("simulated output write failure")

    monkeypatch.setattr(Path, "write_bytes", partial_write_then_fail)
    with pytest.raises(OSError, match="simulated output write failure"):
        diagnostics.collect(tmp_path, destination)
    assert not (destination / "manifest.json").exists()
