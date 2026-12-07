"""Deterministic, bounded handoff of freshly extracted protocol C.

The archive binds a proof run to bytes; it is not itself a proof of correspondence.
Only the organizer extractor may produce a grading artifact.

The isolated extractor reads independently built immutable organizer/dependency C
and a fresh root unit generated from the kernel-replayed environment. The receipt
binds the full trusted import set and generated module/file digests through
simulation. The Lean compiler, kernel-derived recursor translation, native
compiler and runtime remain trusted; the archive is not a compiler proof. See
docs/verifier-provenance.md for the boundary and remaining validation.
"""
from __future__ import annotations

import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import re
import tarfile

from dependencies import built_on_this_host

TRUSTED = Path(__file__).resolve().parents[1]
ROOT_MODULE = "ConsensusSim.Adapter"
RUNTIME_MODULE = "ConsensusSim.Runtime"
ROOT_PACKAGE = "consensus-fast"
# The library of the candidate: its modules are the only ones a submission supplies.
CANDIDATE_LIBRARY = "ConsensusCandidate"
# SHA-256 of the C that the pinned compiler emits for each organizer module, built
# without any candidate code (simulator/pin_organizer_c.py).
ORGANIZER_C = "simulator/ORGANIZER_C.json"
TOOLCHAIN = "leanprover/lean4:v4.35.0"
MODULE = re.compile(r"[A-Za-z0-9_'-]+(?:\.[A-Za-z0-9_'-]+)*")
BINDING = "sim_session_new"
EXPORTS = frozenset("sim_session_new sim_node_init sim_add_valid_vote sim_propose sim_handle_msg "
                    "sim_local_step sim_send sim_asks_activate sim_asks_deal sim_asks_reconstruct "
                    "sim_asks_call_eval sim_crh_call_eval sim_asks_deliv_deal sim_asks_deliv_eval "
                    "sim_crh_deliv_eval sim_try_return sim_mark_returned".split())
# Where each export is defined. The regenerated root contains the organizer-built
# binding plus the checked candidate executable closure. Every other ABI export
# comes from the independently built runtime, which imports no candidate code.
EXPORT_MODULES = {symbol: ROOT_MODULE if symbol == BINDING else RUNTIME_MODULE for symbol in EXPORTS}
MAX_BYTES = 512 * 1024 * 1024
MAX_FILE_BYTES = 64 * 1024 * 1024
MAX_FILES = 5000
MAX_METADATA_BYTES = 4 * 1024 * 1024
HEX = re.compile(r"[0-9a-f]{64}")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as source:
        for block in iter(lambda: source.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def strict_json(text: str):
    def pairs(items):
        result = {}
        for key, value in items:
            if key in result:
                raise ValueError("duplicate JSON key")
            result[key] = value
        return result
    return json.loads(text, object_pairs_hook=pairs,
                      parse_constant=lambda _: (_ for _ in ()).throw(ValueError("nonfinite JSON number")))


def canonical_json(value: dict) -> bytes:
    return (json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n").encode()


def safe_name(name: str) -> str:
    if not isinstance(name, str) or "\\" in name or "\x00" in name:
        raise ValueError("invalid package path")
    p = PurePosixPath(name)
    if p.is_absolute() or ".." in p.parts or p.as_posix() != name:
        raise ValueError("noncanonical package path")
    if name not in {"MANIFEST.json", "PROVENANCE.json"} and not re.fullmatch(
            r"c/[A-Za-z0-9_'-]+/(?:[A-Za-z0-9_'-]+/)*[A-Za-z0-9_'-]+\.c", name):
        raise ValueError("unexpected package member")
    return name


def organizer_pins(trusted: Path) -> dict:
    path = trusted / ORGANIZER_C
    if path.is_symlink() or not path.is_file() or path.stat().st_size > MAX_METADATA_BYTES:
        raise ValueError("missing pinned organizer C")
    data = strict_json(path.read_text())
    modules = data.get("modules") if isinstance(data, dict) else None
    if (not isinstance(modules, dict) or type(data.get("schema_version")) is not int or data["schema_version"] != 1
            or data.get("toolchain") != TOOLCHAIN or not modules
            or any(not isinstance(k, str) or not MODULE.fullmatch(k) or not isinstance(v, str) or not HEX.fullmatch(v)
                   for k, v in modules.items())):
        raise ValueError("invalid pinned organizer C")
    if RUNTIME_MODULE not in modules or any(
            m == ROOT_MODULE or m == CANDIDATE_LIBRARY or m.startswith(CANDIDATE_LIBRARY + ".") for m in modules):
        raise ValueError("pinned organizer C names the wrong modules")
    return modules


def dependency_directories(trusted: Path) -> dict:
    """Lake package name -> the organizer's checkout of it, from the locked manifest."""
    manifest = strict_json((trusted / "lake-manifest.json").read_text())
    packages = manifest.get("packages") if isinstance(manifest, dict) else None
    base = manifest.get("packagesDir", ".lake/packages") if isinstance(manifest, dict) else None
    if not isinstance(packages, list) or not isinstance(base, str) or Path(base).is_absolute() or ".." in Path(base).parts:
        raise ValueError("invalid dependency manifest")
    directories = {}
    for package in packages:
        name = package.get("name") if isinstance(package, dict) else None
        if not isinstance(name, str) or not re.fullmatch(r"[A-Za-z0-9_'-]+", name) or name == ROOT_PACKAGE or name in directories:
            raise ValueError("invalid dependency manifest")
        directories[name] = trusted / base / name
    return directories


def check_origins(files: list, trusted: Path) -> None:
    """Every C file is the C of the module it is listed for, from where that module comes."""
    pins, dependencies = organizer_pins(trusted), dependency_directories(trusted)
    modules = set()
    for item in files:
        module, owner = item.get("module"), item.get("package")
        if (not isinstance(module, str) or not MODULE.fullmatch(module) or not isinstance(owner, str)
                or item["file"] != f"c/{owner}/{module.replace('.', '/')}.c" or module in modules):
            raise ValueError("C file does not belong to one module of one package")
        modules.add(module)
        if owner == ROOT_PACKAGE:
            if module == ROOT_MODULE or module == CANDIDATE_LIBRARY or module.startswith(CANDIDATE_LIBRARY + "."):
                continue
            if module not in pins:
                raise ValueError(f"unexpected module {module} in the root package")
            if pins[module] != item["sha256"]:
                raise ValueError(f"organizer module {module} differs from its pinned C")
        elif owner in dependencies:
            relative = "ir/" + module.replace(".", "/") + ".c"
            if built_on_this_host(owner, relative):
                raise ValueError(f"dependency module {module} is outside the pinned artifact scope")
            source = dependencies[owner] / ".lake/build" / relative
            if any(p.is_symlink() for p in (source, *source.parents) if trusted in p.parents):
                raise ValueError("symlink in the organizer's dependency packages")
            if not source.is_file() or sha256_file(source) != item["sha256"]:
                raise ValueError(f"dependency module {module} differs from the organizer's copy")
        else:
            raise ValueError(f"C file of an unknown package {owner}")
    if ROOT_MODULE not in modules or RUNTIME_MODULE not in modules:
        raise ValueError("package lacks the root or the runtime module")


def validate(directory: Path, expected: dict | None = None, trusted: Path | None = None) -> tuple[dict, dict]:
    """`trusted` is the organizer's checkout that the C files are compared with (default: this one)."""
    def read(name):
        path = directory / name
        if path.is_symlink() or not path.is_file() or path.stat().st_size > MAX_METADATA_BYTES:
            raise ValueError("missing or oversized package metadata")
        value = strict_json(path.read_text())
        if not isinstance(value, dict):
            raise ValueError("package metadata must be an object")
        return value
    manifest, provenance = read("MANIFEST.json"), read("PROVENANCE.json")
    if (type(manifest.get("format")) is not int or manifest["format"] != 1
            or manifest.get("closed") is not True or manifest.get("missing_modules") != []
            or manifest.get("root_module") != ROOT_MODULE
            or manifest.get("root_package") != ROOT_PACKAGE):
        raise ValueError("unsupported or incomplete extracted package")
    initializer = manifest.get("root_initializer", "")
    if initializer != "initialize_consensus_x2dfast_ConsensusSim_Adapter":
        raise ValueError("unexpected root initializer")
    entries = manifest.get("entry_points")
    if not isinstance(entries, list) or len(entries) != len(EXPORTS) or any(
            not isinstance(e, dict) or not isinstance(e.get("module"), str) or not isinstance(e.get("symbol"), str)
            for e in entries):
        raise ValueError("invalid export table")
    # One entry per export, each defined in its own module: a duplicate collapses here and fails.
    if {e["symbol"]: e["module"] for e in entries} != EXPORT_MODULES:
        raise ValueError("missing, unexpected or misplaced simulator exports")
    if (not isinstance(manifest.get("toolchain"), dict) or
            manifest["toolchain"].get("lean_toolchain_file") != TOOLCHAIN):
        raise ValueError("unexpected Lean toolchain")
    if type(provenance.get("schema_version")) is not int or provenance["schema_version"] != 1:
        raise ValueError("unsupported provenance")
    for key in ("submission_sha256", "contract_sha256"):
        if not isinstance(provenance.get(key), str) or not HEX.fullmatch(provenance[key]):
            raise ValueError("missing source binding")
        if expected is not None and provenance[key] != expected.get(key):
            raise ValueError("package source binding mismatch")
    if provenance.get("protocol") != "ConsensusCandidate.protocol":
        raise ValueError("unexpected exported protocol")
    files = manifest.get("files")
    if not isinstance(files, list) or not 1 <= len(files) <= MAX_FILES - 2:
        raise ValueError("invalid package file count")
    names, total = {"MANIFEST.json", "PROVENANCE.json"}, 0
    for item in files:
        if not isinstance(item, dict):
            raise ValueError("invalid file descriptor")
        name = safe_name(item.get("file"))
        if not name.startswith("c/") or name in names:
            raise ValueError("duplicate or invalid C file")
        names.add(name)
        path = directory / name
        if any(p.is_symlink() for p in (path, *path.parents) if p != directory.parent):
            raise ValueError("symlink in extracted package")
        size = item.get("bytes")
        if type(size) is not int or not 0 < size <= MAX_FILE_BYTES or not path.is_file():
            raise ValueError("invalid C file")
        total += size
        if total > MAX_BYTES or path.stat().st_size != size or sha256_file(path) != item.get("sha256"):
            raise ValueError("C file size or hash mismatch")
    actual = {p.relative_to(directory).as_posix() for p in directory.rglob("*") if not p.is_dir()}
    if actual != names:
        raise ValueError("unlisted package files")
    check_origins(files, trusted or TRUSTED)
    if expected is not None and "extraction_method" in expected:
        if provenance.get("extraction_method") != expected["extraction_method"]:
            raise ValueError("package extraction method differs from verification")
    if expected is not None and "trusted_modules_sha256" in expected:
        if provenance.get("trusted_modules_sha256") != expected["trusted_modules_sha256"]:
            raise ValueError("package trusted module scope differs from verification")
    if provenance.get("extraction_method") == "replayed-kernel-codegen":
        if any(item["module"] == CANDIDATE_LIBRARY or item["module"].startswith(CANDIDATE_LIBRARY + ".") for item in files):
            raise ValueError("replayed package contains earlier candidate translation units")
        root_c = next(item for item in files if item["module"] == ROOT_MODULE)
        if root_c["sha256"] != provenance.get("regenerated_root_sha256"):
            raise ValueError("package root differs from independent codegen receipt")
    inventory = {item["module"]: {key: item[key] for key in ("package", "file", "sha256")} for item in files}
    if "module_inventory" in provenance and provenance["module_inventory"] != inventory:
        raise ValueError("package module inventory differs from extraction receipt")
    if expected is not None and "module_inventory_sha256" in expected:
        digest = hashlib.sha256(json.dumps(inventory, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
        if digest != expected["module_inventory_sha256"]:
            raise ValueError("package module inventory differs from verification")
    return manifest, provenance


def pack(extracted: Path, archive: Path, provenance: dict) -> str:
    """Drop build logs and location-dependent Git metadata; archive only manifest inputs."""
    if extracted.is_symlink() or not extracted.is_dir():
        raise ValueError("invalid extraction directory")
    manifest_path = extracted / "MANIFEST.json"
    if manifest_path.is_symlink() or not manifest_path.is_file() or manifest_path.stat().st_size > MAX_METADATA_BYTES:
        raise ValueError("missing or oversized extraction manifest")
    manifest = strict_json(manifest_path.read_text())
    if not isinstance(manifest, dict):
        raise ValueError("extraction manifest must be an object")
    files = manifest.get("files")
    if not isinstance(files, list) or not 1 <= len(files) <= MAX_FILES - 2:
        raise ValueError("invalid package file count")
    manifest["workspace"] = {"name": "project", "git": None}
    manifest["submission"] = {"name": "candidate"}
    metadata = {"MANIFEST.json": canonical_json(manifest), "PROVENANCE.json": canonical_json(provenance)}
    if any(len(value) > min(MAX_METADATA_BYTES, MAX_FILE_BYTES) for value in metadata.values()):
        raise ValueError("oversized package metadata")
    members = {}
    sizes = {name: len(value) for name, value in metadata.items()}
    # All writers have stopped. Check limits before opening the archive: checking
    # only after tar.addfile could first copy gigabytes beyond the package budget.
    for item in files:
        if not isinstance(item, dict):
            raise ValueError("invalid file descriptor")
        name = safe_name(item.get("file"))
        if not name.startswith("c/") or name in members:
            raise ValueError("duplicate or invalid C file")
        path = extracted / name
        cursor = path
        while cursor != extracted:
            if cursor.is_symlink():
                raise ValueError("symlink in extracted source path")
            cursor = cursor.parent
        if not path.is_file():
            raise ValueError("nonregular extracted source")
        size = path.stat().st_size
        if (not 0 < size <= MAX_FILE_BYTES or type(item.get("bytes")) is not int
                or item["bytes"] != size):
            raise ValueError("invalid extracted source size")
        members[name], sizes[name] = path, size
    # USTAR headers, per-member padding, end markers, and tarfile's final record.
    tar_bytes = sum(512 + ((size + 511) // 512) * 512 for size in sizes.values()) + 1024
    tar_bytes = ((tar_bytes + tarfile.RECORDSIZE - 1) // tarfile.RECORDSIZE) * tarfile.RECORDSIZE
    if tar_bytes > MAX_BYTES:
        raise ValueError("protocol package is too large")
    archive.parent.mkdir(parents=True, exist_ok=True)
    temporary = archive.with_suffix(".partial")
    try:
        with tarfile.open(temporary, "w", format=tarfile.USTAR_FORMAT) as tar:
            for name in sorted(set(members) | set(metadata)):
                info = tarfile.TarInfo(name)
                info.mode, info.mtime, info.uid, info.gid = 0o644, 0, 0, 0
                if name in metadata:
                    value = metadata[name]
                    info.size = len(value)
                    tar.addfile(info, io.BytesIO(value))
                else:
                    path = members[name]
                    info.size = sizes[name]
                    with path.open("rb") as source:
                        tar.addfile(info, source)
        if temporary.stat().st_size > MAX_BYTES:
            raise ValueError("protocol package is too large")
        temporary.replace(archive)
        return sha256_file(archive)
    finally:
        temporary.unlink(missing_ok=True)


def unpack(archive: Path, destination: Path, expected: dict, trusted: Path | None = None) -> tuple[dict, dict]:
    if archive.stat().st_size > MAX_BYTES:
        raise ValueError("protocol package is too large")
    destination.mkdir(parents=True, exist_ok=False)
    total, seen = 0, set()
    with tarfile.open(archive, "r:") as tar:
        for member in tar:
            name = safe_name(member.name)
            if (name in seen or not member.isfile() or member.pax_headers
                    or not 0 < member.size <= MAX_FILE_BYTES or len(seen) >= MAX_FILES):
                raise ValueError("invalid archive member")
            seen.add(name)
            total += member.size
            if total > MAX_BYTES:
                raise ValueError("extracted package is too large")
            target = destination / name
            target.parent.mkdir(parents=True, exist_ok=True)
            source = tar.extractfile(member)
            if source is None:
                raise ValueError("unreadable archive member")
            with source, target.open("xb") as output:
                remaining = member.size
                while remaining:
                    block = source.read(min(1024 * 1024, remaining))
                    if not block:
                        raise ValueError("truncated archive member")
                    output.write(block)
                    remaining -= len(block)
    return validate(destination, expected, trusted)
