#!/usr/bin/env python3
"""A store of the compiled objects that are the same for every submission.

The C package of a submission has about a thousand modules of the Lean libraries and
a handful of its own. The engine compiles each module to an object and names the
object by a key of everything it depends on: the C source, the compiler, the flags
and lean.h. Compiling all of them takes minutes, and the objects of the library
modules are identical from one submission to the next.

`simulator/OBJECTS.json` pins those objects: for each key, the SHA-256 of the object
that the grading image compiles. Before the compile stage, the objects of the store
on this host that have their pinned digest are copied into the cache of the run, and
the engine does not compile them again. After the compile stage, the objects that
the run holds and that have their pinned digest are added to the store.

No file of the store is taken on trust. A file is used only if its bytes have the
pinned digest, so whatever the store holds, the library is the one that compiling
would give. An object whose key is not pinned, or whose bytes differ from the pin, is
compiled as before. With another build of the compiler the keys differ and the store
is not used. A store that is reached through a link is not used either. The store
saves time; what it holds cannot change a score.

The digests cover the objects, not the way the store came to this host. On a hosted
runner the store is unpacked from a cache archive before any of this code runs, and
that step is protected by who may write the cache (.github/workflows/object-store.yml),
not by the digests.

    object_cache.py record --work DIR --lean-h FILE --compiler TEXT
                                              write the manifest from a finished run of the dev pipeline
    object_cache.py status [--complete]       how many pinned objects the store of this host holds
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import sys

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = "simulator/OBJECTS.json"
STORE = ".cache/sim-objects"
HEX = re.compile(r"[0-9a-f]{64}")
# No object of the Lean libraries comes near this size; a larger file is not read.
MAX_OBJECT_BYTES = 64 * 1024 * 1024


def pinned(root: Path) -> dict[str, str]:
    """The pinned objects: key -> SHA-256 of the object file."""
    path = root / MANIFEST
    if path.is_symlink() or not path.is_file():
        raise ValueError("missing or symlinked object manifest")
    data = json.loads(path.read_text())
    if not isinstance(data, dict):
        raise ValueError("invalid object manifest")
    objects = data.get("objects")
    if type(data.get("schema_version")) is not int or data["schema_version"] != 1 or not isinstance(objects, dict):
        raise ValueError("invalid object manifest")
    for key, digest in objects.items():
        if not (isinstance(key, str) and HEX.fullmatch(key) and isinstance(digest, str) and HEX.fullmatch(digest)):
            raise ValueError("invalid entry in the object manifest")
    return objects


def read_if(path: Path, digest: str) -> bytes | None:
    """The bytes of a regular file, if they have the digest. Never follows a link."""
    try:
        fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    except OSError:
        return None
    try:
        info = os.fstat(fd)
        if not stat.S_ISREG(info.st_mode) or info.st_size > MAX_OBJECT_BYTES:
            return None
        with os.fdopen(os.dup(fd), "rb") as source:
            data = source.read(MAX_OBJECT_BYTES + 1)
    except OSError:
        return None
    finally:
        os.close(fd)
    return data if hashlib.sha256(data).hexdigest() == digest else None


def write(path: Path, data: bytes) -> bool:
    """Write a file in one step: other readers see the old state or the whole file."""
    temporary = path.with_name(f"{path.name}.{os.getpid()}.tmp")
    try:
        path.parent.mkdir(parents=True, exist_ok=True)
        temporary.unlink(missing_ok=True)
        with open(temporary, "xb") as target:
            target.write(data)
        os.chmod(temporary, 0o644)
        os.replace(temporary, path)
        return True
    except OSError:
        try:
            temporary.unlink(missing_ok=True)
        except OSError:
            pass
        return False


def in_cache(cache: Path, key: str) -> Path:
    """Where the engine keeps the object of a key (cache/obj/<first two digits>/<key>.o)."""
    return cache / "obj" / key[:2] / (key + ".o")


def store(root: Path) -> Path | None:
    """The store of this host, or None when its path goes through a link.

    A link could lead what `save` writes to any place, so such a store is not used.
    """
    path = root
    for part in Path(STORE).parts:
        path = path / part
        if path.is_symlink():
            return None
    return path


def restore(root: Path, cache: Path) -> int:
    """Copy the pinned objects of the store into the object cache of a run. Returns how many."""
    objects, source = pinned(root), store(root)
    if source is None:
        return 0
    count = 0
    for key, digest in objects.items():
        data = read_if(source / (key + ".o"), digest)
        if data is not None and write(in_cache(cache, key), data):
            count += 1
    return count


def save(root: Path, cache: Path) -> int:
    """Add to the store the pinned objects that a run holds and the store lacks. Returns how many."""
    objects, target = pinned(root), store(root)
    if target is None:
        return 0
    count = 0
    for key, digest in objects.items():
        if read_if(target / (key + ".o"), digest) is not None:
            continue
        data = read_if(in_cache(cache, key), digest)
        if data is not None and write(target / (key + ".o"), data):
            count += 1
    return count


def held(cache: Path) -> int:
    """How many objects the object cache of a run holds."""
    count = 0
    try:
        with os.scandir(cache / "obj") as groups:
            for group in groups:
                if group.is_dir(follow_symlinks=False):
                    with os.scandir(group.path) as entries:
                        count += sum(entry.name.endswith(".o") and entry.is_file(follow_symlinks=False)
                                     for entry in entries)
    except OSError:
        pass
    return count


def engine_flags(root: Path) -> tuple[str, str]:
    """The compiler flags of the pinned engine for a module of the root package and for any other."""
    source = (root / "simulator/src/src/protocol_layer/package/package.c").read_text()
    defines = dict(re.findall(r'^#define (FLAGS_[A-Z]+) (.*)$', source, re.M))
    try:
        common = re.fullmatch(r'"([^"]*)"', defines["FLAGS_COMMON"])[1]
        flags = [common + re.fullmatch(r'FLAGS_COMMON "([^"]*)"', defines[name])[1] for name in ("FLAGS_ROOT", "FLAGS_DEP")]
    except (KeyError, TypeError) as error:
        raise ValueError("the engine states its compiler flags in another form") from error
    return flags[0], flags[1]


def object_key(source_sha256: str, compiler: str, flags: str, lean_h_sha256: str) -> str:
    """The key the engine gives the object of a C file (key_of in package.c)."""
    return hashlib.sha256("".join(part + "\n" for part in (source_sha256, compiler, flags, lean_h_sha256)).encode()).hexdigest()


def record(root: Path, cache: Path, package: Path, lean_h: Path, compiler: str) -> dict:
    """The manifest of a finished build of the grading image.

    The build must have compiled every object itself (see `unassisted`): an object
    that came from the store has the digest of the old manifest by construction.
    Pinned are the objects of the modules that do not depend on the submission: the
    Lean libraries and the organizer's own modules (simulator/ORGANIZER_C.json). The
    modules of the candidate and the adapter instance built on them are left out.
    Every object in the cache must be the object of exactly one C file of the package
    under the engine's key; otherwise the engine derives its keys in another way than
    this function assumes, and nothing is written.
    """
    listing = json.loads((package / "MANIFEST.json").read_text())
    organizer = set(json.loads((root / "simulator/ORGANIZER_C.json").read_text())["modules"])
    root_flags, other_flags = engine_flags(root)
    lean_h_sha256 = hashlib.sha256(lean_h.read_bytes()).hexdigest()
    present = {}
    for path in sorted((cache / "obj").glob("*/*")):
        key = path.name.removesuffix(".o")
        if (path.is_symlink() or not path.is_file() or path.suffix != ".o" or not HEX.fullmatch(key)
                or path.parent.name != key[:2]):
            raise ValueError(f"unexpected entry in the object cache: {path}")
        present[key] = path
    objects, left_out = {}, 0
    for entry in listing["files"]:
        in_root = entry["package"] == listing["root_package"]
        key = object_key(entry["sha256"], compiler, root_flags if in_root else other_flags, lean_h_sha256)
        path = present.pop(key, None)
        if path is None:
            raise ValueError(f"the build holds no object for {entry['file']}: another compiler, lean.h or key rule")
        if in_root and entry["module"] not in organizer:
            left_out += 1
            continue
        objects[key] = hashlib.sha256(path.read_bytes()).hexdigest()
    if present or not objects:
        raise ValueError("the object cache holds objects that are not of this package")
    return {"schema_version": 1,
            "_comment": ("For each object key of the engine (a digest of the C source, the compiler, the flags and "
                         "lean.h), the SHA-256 of the object that the grading image compiles. Listed are the modules "
                         "that are the same for every submission: the Lean libraries and the organizer's modules. "
                         "Written by simulator/object_cache.py record from a build of the maintained baseline. An "
                         "object of the store is used only if it has the digest listed here."),
            "compiler": compiler, "count": len(objects), "submission_modules_left_out": left_out, "objects": objects}


def unassisted(work: Path) -> bool:
    """Whether the run in this work directory finished and took no object from the store."""
    try:
        report = json.loads((work / "simulation.json").read_text())
    except (OSError, ValueError):
        return False
    counts = report.get("object_store") if isinstance(report, dict) else None
    return (isinstance(counts, dict) and report.get("status") == "completed"
            and type(counts.get("restored")) is int and counts["restored"] == 0)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    commands = parser.add_subparsers(dest="command", required=True)
    rec = commands.add_parser("record", help="write simulator/OBJECTS.json from a finished run of the dev pipeline")
    rec.add_argument("--work", type=Path, required=True,
                     help="the work directory of a completed run that started with an empty store")
    rec.add_argument("--lean-h", type=Path, required=True, help="include/lean/lean.h of the pinned toolchain")
    rec.add_argument("--compiler", required=True, help="the first line of `cc --version` in the grading image")
    status = commands.add_parser("status", help="print how many pinned objects the store of this host holds")
    status.add_argument("--complete", action="store_true", help="exit 1 unless the store holds every pinned object")
    args = parser.parse_args()
    if args.command == "record":
        if not unassisted(args.work):
            print(f"{args.work} is not a completed run that compiled every object itself. Move {STORE} away, "
                  "run the dev pipeline on the maintained baseline, then record from its work directory.",
                  file=sys.stderr)
            return 1
        manifest = record(ROOT, args.work / "simulation" / "cache", args.work / "simulation-package",
                          args.lean_h, args.compiler)
        (ROOT / MANIFEST).write_text(json.dumps(manifest, indent=1, sort_keys=True) + "\n")
        print(f"{manifest['count']} objects pinned in {MANIFEST}")
        return 0
    objects, source = pinned(ROOT), store(ROOT)
    if source is None:
        print(f"{STORE} is reached through a link and is not used")
        return 1 if args.complete else 0
    present = sum(read_if(source / (key + ".o"), digest) is not None for key, digest in objects.items())
    print(f"{present} of {len(objects)} pinned objects are in {STORE}")
    return 1 if args.complete and present != len(objects) else 0


if __name__ == "__main__":
    sys.exit(main())
