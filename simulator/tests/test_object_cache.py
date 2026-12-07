"""The store of pinned objects: only bytes with the pinned digest are used or kept."""
import hashlib
import json
import os
from pathlib import Path
import sys

import pytest

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "scripts"), str(ROOT / "verifier"), str(ROOT / "simulator")]
import common
import object_cache


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def key(n: int) -> str:
    return sha(b"key %d" % n)


@pytest.fixture
def site(tmp_path):
    """A repository root with three pinned objects, an empty store and the empty cache of a run."""
    root, cache = tmp_path / "root", tmp_path / "run" / "cache"
    (root / "simulator").mkdir(parents=True)
    objects = {key(n): b"object %d" % n for n in range(3)}
    (root / object_cache.MANIFEST).write_text(json.dumps(
        {"schema_version": 1, "objects": {k: sha(data) for k, data in objects.items()}}))
    return root, cache, objects


def put(root: Path, name: str, data: bytes) -> Path:
    path = root / object_cache.STORE / (name + ".o")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)
    return path


def test_an_empty_store_gives_nothing_and_a_build_fills_it(site):
    root, cache, objects = site
    assert object_cache.restore(root, cache) == 0 and not (cache / "obj").exists()
    # the engine compiled the three objects
    for k, data in objects.items():
        assert object_cache.write(object_cache.in_cache(cache, k), data)
    assert object_cache.save(root, cache) == 3
    assert {path.name: path.read_bytes() for path in (root / object_cache.STORE).iterdir()} == {
        k + ".o": data for k, data in objects.items()}
    # nothing is added twice
    assert object_cache.save(root, cache) == 0


def test_stored_objects_are_placed_where_the_engine_looks_for_them(site, tmp_path):
    root, cache, objects = site
    for k, data in objects.items():
        put(root, k, data)
    assert object_cache.restore(root, cache) == 3
    for k, data in objects.items():
        path = cache / "obj" / k[:2] / (k + ".o")
        assert path.read_bytes() == data and not path.is_symlink()
    assert sorted(p.name for p in cache.rglob("*") if p.is_file()) == sorted(k + ".o" for k in objects)


def test_an_object_that_differs_from_its_pin_is_not_used(site):
    root, cache, objects = site
    good, bad, empty = sorted(objects)
    put(root, good, objects[good])
    put(root, bad, objects[bad] + b" with another instruction")
    put(root, empty, b"")
    assert object_cache.restore(root, cache) == 1
    assert object_cache.in_cache(cache, good).read_bytes() == objects[good]
    assert not object_cache.in_cache(cache, bad).exists() and not object_cache.in_cache(cache, empty).exists()


def test_an_object_that_is_not_pinned_is_ignored(site):
    root, cache, objects = site
    put(root, key(99), b"object 99")
    put(root, "not-a-key", b"anything")
    assert object_cache.restore(root, cache) == 0 and not (cache / "obj").exists()
    # a build never adds what the manifest does not list
    assert object_cache.write(object_cache.in_cache(cache, key(99)), b"object 99")
    assert object_cache.save(root, cache) == 0
    assert sorted(p.name for p in (root / object_cache.STORE).iterdir()) == sorted([key(99) + ".o", "not-a-key.o"])


def test_links_and_other_non_files_in_the_store_are_not_followed(site, tmp_path):
    root, cache, objects = site
    first, second, third = sorted(objects)
    outside = tmp_path / "outside.o"
    outside.write_bytes(objects[first])  # the right bytes, reached through a link
    (root / object_cache.STORE).mkdir(parents=True)
    os.symlink(outside, root / object_cache.STORE / (first + ".o"))
    (root / object_cache.STORE / (second + ".o")).mkdir()
    os.mkfifo(root / object_cache.STORE / (third + ".o"))
    assert object_cache.restore(root, cache) == 0


def test_a_build_does_not_store_an_object_that_differs_from_its_pin(site):
    root, cache, objects = site
    good, bad, _ = sorted(objects)
    object_cache.write(object_cache.in_cache(cache, good), objects[good])
    object_cache.write(object_cache.in_cache(cache, bad), b"what another compiler made")
    assert object_cache.save(root, cache) == 1
    assert [p.name for p in (root / object_cache.STORE).iterdir()] == [good + ".o"]


def test_a_wrong_object_in_the_store_is_replaced_by_the_pinned_one(site):
    root, cache, objects = site
    k = sorted(objects)[0]
    target = put(root, k, b"damaged")
    object_cache.write(object_cache.in_cache(cache, k), objects[k])
    assert object_cache.save(root, cache) == 1 and target.read_bytes() == objects[k]


def test_an_oversized_file_is_not_read(site, monkeypatch):
    root, cache, objects = site
    k = sorted(objects)[0]
    put(root, k, objects[k])
    monkeypatch.setattr(object_cache, "MAX_OBJECT_BYTES", len(objects[k]) - 1)
    assert object_cache.restore(root, cache) == 0


def test_a_store_that_cannot_be_written_costs_time_only(site):
    root, cache, objects = site
    for k, data in objects.items():
        object_cache.write(object_cache.in_cache(cache, k), data)
    (root / ".cache").mkdir()
    (root / object_cache.STORE).write_text("a file where the store should be")
    assert object_cache.save(root, cache) == 0
    assert object_cache.restore(root, cache) == 0


@pytest.mark.parametrize("linked", [".cache", object_cache.STORE])
def test_a_store_that_is_reached_through_a_link_is_not_used(site, tmp_path, linked):
    root, cache, objects = site
    elsewhere = tmp_path / "elsewhere"
    held = elsewhere if linked == object_cache.STORE else elsewhere / "sim-objects"
    held.mkdir(parents=True)
    for k, data in objects.items():
        (held / (k + ".o")).write_bytes(data)  # the right bytes, in a directory behind a link
    (root / linked).parent.mkdir(parents=True, exist_ok=True)
    os.symlink(elsewhere, root / linked, target_is_directory=True)
    assert object_cache.store(root) is None
    assert object_cache.restore(root, cache) == 0 and not (cache / "obj").exists()
    # and a build writes nothing through the link
    for k in objects:
        (held / (k + ".o")).unlink()
        object_cache.write(object_cache.in_cache(cache, k), objects[k])
    assert object_cache.save(root, cache) == 0 and list(held.iterdir()) == []


def test_the_objects_of_a_run_are_counted_without_following_links(site, tmp_path):
    root, cache, objects = site
    assert object_cache.held(cache) == 0  # no cache yet
    for k, data in objects.items():
        object_cache.write(object_cache.in_cache(cache, k), data)
    (cache / "obj" / "zz").mkdir()
    (cache / "obj" / "zz" / "notes.txt").write_text("not an object")
    os.symlink(object_cache.in_cache(cache, sorted(objects)[0]), cache / "obj" / "zz" / ("0" * 64 + ".o"))
    outside = tmp_path / "outside"
    outside.mkdir()
    (outside / ("1" * 64 + ".o")).write_bytes(b"an object behind a linked directory")
    os.symlink(outside, cache / "obj" / "yy", target_is_directory=True)
    assert object_cache.held(cache) == 3


@pytest.mark.parametrize("text", [
    "", "[]", '{"schema_version": 1}', '{"schema_version": 2, "objects": {}}', '{"schema_version": true, "objects": {}}',
    '{"schema_version": 1, "objects": []}',
    json.dumps({"schema_version": 1, "objects": {"abc": "0" * 64}}),
    json.dumps({"schema_version": 1, "objects": {"0" * 64: "ABC"}}),
    json.dumps({"schema_version": 1, "objects": {"../" + "0" * 61: "0" * 64}}),
    json.dumps({"schema_version": 1, "objects": {"0" * 64: 5}}),
])
def test_a_malformed_manifest_is_an_error_and_not_an_empty_one(site, text):
    root, cache, _ = site
    (root / object_cache.MANIFEST).write_text(text)
    with pytest.raises(ValueError):
        object_cache.restore(root, cache)


def test_a_missing_or_linked_manifest_is_an_error(site, tmp_path):
    root, cache, _ = site
    manifest = root / object_cache.MANIFEST
    elsewhere = tmp_path / "manifest.json"
    manifest.rename(elsewhere)
    with pytest.raises(ValueError):
        object_cache.restore(root, cache)
    os.symlink(elsewhere, manifest)
    with pytest.raises(ValueError):
        object_cache.save(root, cache)


def built_package(tmp_path, compiler="cc 1.0"):
    """A repository root, a package of four C files and the cache of its build, as the engine leaves it."""
    root, package, cache = tmp_path / "root", tmp_path / "package", tmp_path / "build" / "cache"
    engine = root / "simulator/src/src/protocol_layer/package"
    engine.mkdir(parents=True)
    (engine / "package.c").write_text((ROOT / "simulator/src/src/protocol_layer/package/package.c").read_text())
    (root / "simulator/ORGANIZER_C.json").write_text(json.dumps({"schema_version": 1, "modules": {"Contract": "0" * 64}}))
    lean_h = tmp_path / "lean.h"
    lean_h.write_text("/* lean.h */")
    files = [("Lib.A", "lib", b"a"), ("Lib.B", "lib", b"b"), ("Contract", "ours", b"c"), ("Candidate.Protocol", "ours", b"d")]
    package.mkdir()
    (package / "MANIFEST.json").write_text(json.dumps({"root_package": "ours", "files": [
        {"file": f"c/{module}.c", "module": module, "package": name, "sha256": sha(source)} for module, name, source in files]}))
    root_flags, other_flags = object_cache.engine_flags(root)
    keys = {}
    for module, name, source in files:
        k = object_cache.object_key(sha(source), compiler, root_flags if name == "ours" else other_flags, sha(lean_h.read_bytes()))
        object_cache.write(object_cache.in_cache(cache, k), b"object of " + module.encode())
        keys[module] = k
    return root, cache, package, lean_h, keys


def test_the_key_of_an_object_is_the_engines(tmp_path):
    root, *_ = built_package(tmp_path)
    assert object_cache.engine_flags(root) == (
        "-std=gnu11 -fPIC -DNDEBUG -ffp-contract=off -fvisibility=hidden -O2",
        "-std=gnu11 -fPIC -DNDEBUG -ffp-contract=off -fvisibility=hidden -O1")
    # key_of in package.c: every part followed by a line feed
    assert object_cache.object_key("s", "c", "f", "h") == sha(b"s\nc\nf\nh\n")


def test_record_pins_the_objects_that_do_not_depend_on_the_submission(tmp_path):
    root, cache, package, lean_h, keys = built_package(tmp_path)
    manifest = object_cache.record(root, cache, package, lean_h, "cc 1.0")
    assert manifest["objects"] == {keys[module]: sha(b"object of " + module.encode())
                                   for module in ("Lib.A", "Lib.B", "Contract")}
    assert (manifest["schema_version"], manifest["count"], manifest["compiler"]) == (1, 3, "cc 1.0")
    assert manifest["submission_modules_left_out"] == 1 and keys["Candidate.Protocol"] not in manifest["objects"]


def test_record_refuses_a_build_it_cannot_explain(tmp_path):
    root, cache, package, lean_h, keys = built_package(tmp_path)
    # another compiler than the one named: no object has the expected key
    with pytest.raises(ValueError, match="no object for"):
        object_cache.record(root, cache, package, lean_h, "cc 2.0")
    # an object that belongs to no file of the package
    stray = sha(b"stray")
    object_cache.write(object_cache.in_cache(cache, stray), b"x")
    with pytest.raises(ValueError, match="not of this package"):
        object_cache.record(root, cache, package, lean_h, "cc 1.0")
    object_cache.in_cache(cache, stray).unlink()
    # a file that is no object
    (cache / "obj" / "zz").mkdir()
    (cache / "obj" / "zz" / "notes.txt").write_text("x")
    with pytest.raises(ValueError, match="unexpected entry"):
        object_cache.record(root, cache, package, lean_h, "cc 1.0")


def run_report(work: Path, **counts) -> Path:
    work.mkdir(parents=True, exist_ok=True)
    (work / "simulation.json").write_text(json.dumps({"status": "completed", "object_store": counts}))
    return work


def test_a_manifest_is_recorded_only_from_a_run_that_compiled_everything_itself(tmp_path):
    assert object_cache.unassisted(run_report(tmp_path / "cold", restored=0, compiled=4, saved=3))
    # Objects that came from the store have the digests of the old manifest: recording
    # from such a run would pin the old objects again, whatever the image compiles now.
    assert not object_cache.unassisted(run_report(tmp_path / "warm", restored=3, compiled=1, saved=0))
    assert not object_cache.unassisted(run_report(tmp_path / "odd", restored=False, compiled=4, saved=0))
    assert not object_cache.unassisted(run_report(tmp_path / "old", reused=0, added=3))
    assert not object_cache.unassisted(tmp_path / "absent")
    failed = run_report(tmp_path / "failed", restored=0, compiled=4, saved=3)
    (failed / "simulation.json").write_text(json.dumps({"status": "failed", "object_store": {"restored": 0}}))
    assert not object_cache.unassisted(failed)
    (failed / "simulation.json").write_text("[]")
    assert not object_cache.unassisted(failed)


def test_a_restored_object_would_be_pinned_again(tmp_path):
    """Why `record` needs a run that restored nothing: the case it cannot see by itself."""
    root, cache, package, lean_h, keys = built_package(tmp_path)
    old = object_cache.record(root, cache, package, lean_h, "cc 1.0")
    (root / object_cache.MANIFEST).write_text(json.dumps(old))
    assert object_cache.save(root, cache) == 3
    # the image now compiles other bytes under the same keys; this run takes the old ones from the store
    again = tmp_path / "again" / "cache"
    assert object_cache.restore(root, again) == 3
    object_cache.write(object_cache.in_cache(again, keys["Candidate.Protocol"]), b"object of Candidate.Protocol")
    assert object_cache.record(root, again, package, lean_h, "cc 1.0")["objects"] == old["objects"]


def test_the_record_command_refuses_a_run_that_used_the_store(tmp_path):
    import subprocess
    work = run_report(tmp_path / "warm", restored=3, compiled=1, saved=0)
    before = (ROOT / object_cache.MANIFEST).read_bytes()
    done = subprocess.run([sys.executable, str(ROOT / "simulator/object_cache.py"), "record", "--work", str(work),
                           "--lean-h", str(tmp_path / "lean.h"), "--compiler", "cc 1.0"], capture_output=True, text=True)
    assert done.returncode == 1 and "compiled every object itself" in done.stderr
    assert (ROOT / object_cache.MANIFEST).read_bytes() == before


def test_the_record_command_writes_the_manifest_of_a_run_that_used_no_store(tmp_path, monkeypatch, capsys):
    root, cache, package, lean_h, keys = built_package(tmp_path)
    work = tmp_path / "work"
    (work / "simulation").mkdir(parents=True)
    cache.rename(work / "simulation" / "cache")
    package.rename(work / "simulation-package")
    run_report(work, restored=0, compiled=4, saved=0)
    monkeypatch.setattr(object_cache, "ROOT", root)
    monkeypatch.setattr(sys, "argv", ["object_cache.py", "record", "--work", str(work), "--lean-h", str(lean_h),
                                      "--compiler", "cc 1.0"])
    assert object_cache.main() == 0
    assert "3 objects pinned" in capsys.readouterr().out
    assert object_cache.pinned(root) == {keys[m]: sha(b"object of " + m.encode()) for m in ("Lib.A", "Lib.B", "Contract")}


def test_record_fails_when_the_engine_states_its_flags_differently(tmp_path):
    root, cache, package, lean_h, _ = built_package(tmp_path)
    source = root / "simulator/src/src/protocol_layer/package/package.c"
    source.write_text(source.read_text().replace('#define FLAGS_DEP FLAGS_COMMON " -O1"', "#define FLAGS_DEP other_flags()"))
    with pytest.raises(ValueError, match="compiler flags"):
        object_cache.record(root, cache, package, lean_h, "cc 1.0")


def test_the_repository_manifest_is_well_formed_and_part_of_the_harness():
    objects = object_cache.pinned(ROOT)
    data = json.loads((ROOT / object_cache.MANIFEST).read_text())
    assert data["count"] == len(objects) >= 1000 and data["submission_modules_left_out"] >= 1
    assert data["compiler"].startswith("cc (Ubuntu ")
    assert len(set(objects.values())) == len(objects)  # no two modules compile to the same object
    # a change of the manifest or of this module changes the identity of the harness
    source = (ROOT / "scripts/common.py").read_text()
    assert '"simulator/object_cache.py", "simulator/OBJECTS.json"' in source
    assert common.contract_digest(ROOT)


def test_the_store_is_not_part_of_the_repository():
    ignored = (ROOT / ".gitignore").read_text().split()
    assert ".cache/" in ignored and object_cache.STORE.startswith(".cache/")
