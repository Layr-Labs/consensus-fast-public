"""Public source pins are self-contained, complete and honest about local adaptations."""
import hashlib
from pathlib import Path

import baseline_source
import common

ROOT = Path(__file__).resolve().parents[1]


def sha(path):
    assert path.is_file() and not path.is_symlink()
    return hashlib.sha256(path.read_bytes()).hexdigest()


def test_baseline_metadata_pins_one_bundled_source_without_repository_history():
    sources = []
    for name in ("BASELINE.json", "ADAPTER_BASELINE.json"):
        metadata, source = baseline_source.load(ROOT, name)
        assert set(metadata["source"]) == {"kind", "path", "sha256"}
        assert not {"source_revision", "source_tree", "harness_revision", "harness_tree"} & metadata.keys()
        assert source == ROOT / "baseline/submission"
        sources.append(metadata["source"])
    assert sources[0] == sources[1]
    assert not (ROOT / "DEV_BASELINE.json").exists()


def test_import_attribution_maps_the_bundled_source_and_frozen_contract():
    metadata = common.read_object(ROOT / "BASELINE_IMPORT.json")
    assert not {"previous_validation", "validation"} & metadata.keys()
    for item in metadata["files"]:
        assert not item["destination"].startswith("submission/")
        assert sha(ROOT / item["destination"]) == item["current_sha256"]
        assert item["upstream_path"] and len(item["upstream_sha256"]) == 64
    for item in metadata["implementation_efficiency"]["evidence"]:
        assert item["path"].startswith("baseline/submission/")
        assert sha(ROOT / item["path"]) == item["sha256"]
        assert item["declarations"]
    for item in metadata["integration_files"]:
        assert not item["path"].startswith("submission/")
        assert sha(ROOT / item["path"]) == item["sha256"]


def test_upstream_pins_cover_retained_bytes_and_identify_organizer_adaptations():
    metadata = common.read_object(ROOT / "simulator/UPSTREAM.json")
    paths = [item["path"] for item in metadata["files"]]
    assert len(paths) == len(set(paths))
    adapted = set()
    for item in metadata["files"]:
        assert sha(ROOT / item["path"]) == item["sha256"]
        if item.get("origin") == "organizer":
            assert "upstream_path" not in item
        else:
            assert item["upstream_path"]
            if "adaptation" in item:
                assert item["adaptation"] and len(item["upstream_sha256"]) == 64
                assert item["upstream_sha256"] != item["sha256"]
                adapted.add(item["path"])
    assert adapted == {
        "simulator/src/Makefile", "simulator/src/scripts/check_docs.py",
        "simulator/src/src/protocol_layer/driver/test_driver.c",
        "simulator/src/src/protocol_layer/driver/toy_glue.c",
        "simulator/src/src/protocol_layer/package/test_package.c",
        "simulator/src/src/runner/test_runner.c", "simulator/src/src/test/test_system.c",
    }


def test_omitted_upstream_files_are_attributed_and_absent_from_the_snapshot():
    metadata = common.read_object(ROOT / "simulator/UPSTREAM.json")
    retained = {item["path"] for item in metadata["files"]}
    omitted = metadata["publication"]["omitted_files"]
    assert len(omitted) == 32
    assert sum(item["path"].endswith(".md") for item in omitted) == 30
    for item in omitted:
        assert item["path"] not in retained
        assert not (ROOT / item["path"]).exists()
        assert item["upstream_path"] and item["reason"] and len(item["upstream_sha256"]) == 64
