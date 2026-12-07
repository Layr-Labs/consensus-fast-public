"""No test may read the live submission/ directory; use fixtures instead."""
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def test_no_test_reads_live_submission():
    offenders = []
    for test_file in list((ROOT / "tests").glob("*.py")) + list((ROOT / "verifier" / "tests").glob("*.py")):
        text = test_file.read_text()
        if '"submission"' in text and "tmp_path" not in text:
            offenders.append(test_file.name)
    assert offenders == [], offenders
