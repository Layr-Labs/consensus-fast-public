"""All grading tests use temporary candidate files, never the live submission."""
from pathlib import Path
import shutil
import sys
from types import SimpleNamespace

import pytest

PROJECT = Path(__file__).resolve().parent
sys.path[:0] = [str(PROJECT / "scripts"), str(PROJECT / "verifier")]


@pytest.fixture
def layout(tmp_path):
    trusted = tmp_path / "trusted"
    trusted.mkdir()
    for name in ("Consensus", "verifier", "scripts", "simulator", "profiles"):
        shutil.copytree(PROJECT / name, trusted / name,
                        ignore=shutil.ignore_patterns("__pycache__", "tests", "build", ".cache", ".lake"))
    for name in ("Consensus.lean", "ConsensusTests.lean", "lakefile.lean", "lean-toolchain",
                 "lake-manifest.json", "integration.json", "BASELINE.json", "integration.dev.json", "ADAPTER_BASELINE.json"):
        shutil.copy2(PROJECT / name, trusted / name)
    candidate = tmp_path / "candidate"
    (candidate / "ConsensusCandidate").mkdir(parents=True)
    (candidate / "Solution.lean").write_text("import Consensus\nimport ConsensusCandidate.Protocol\n")
    (candidate / "ConsensusCandidate/Protocol.lean").write_text("import Consensus\n")
    # A small synthetic fixture keeps tests independent of the live candidate and
    # of any upstream or historical Git objects.
    shutil.copytree(candidate, trusted / "baseline/submission")
    return SimpleNamespace(root=trusted, candidate=candidate, work=tmp_path / "run",
                           results=trusted / "results")
