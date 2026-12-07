"""Host-owned inventories and read-only handoffs between verifier processes.

These hashes detect handoff mutation. The independent replay/codegen process
establishes the origin of the fresh candidate and adapter C before packaging.
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import shutil
import stat

MAX_FILES = 50000
MAX_BYTES = 4 * 1024**3


def inventory(root: Path) -> dict[str, str]:
    """Inventory every regular file, rejecting links, special files and oversize trees."""
    if root.is_symlink() or not root.is_dir():
        raise ValueError(f"missing or linked artifact directory: {root.name}")
    files, total, entries = {}, 0, 0
    pending = [root]
    while pending:
        directory = pending.pop()
        with os.scandir(directory) as scan:
            for entry in scan:
                entries += 1
                info = entry.stat(follow_symlinks=False)
                if entries > MAX_FILES:
                    raise ValueError("artifact entry budget exceeded")
                if stat.S_ISDIR(info.st_mode):
                    pending.append(Path(entry.path))
                elif stat.S_ISREG(info.st_mode):
                    total += info.st_size
                    if total > MAX_BYTES:
                        raise ValueError("artifact byte budget exceeded")
                    digest = hashlib.sha256()
                    with open(entry.path, "rb") as source:
                        for block in iter(lambda: source.read(1 << 20), b""):
                            digest.update(block)
                    files[Path(entry.path).relative_to(root).as_posix()] = digest.hexdigest()
                else:
                    raise ValueError(f"nonregular artifact: {Path(entry.path).relative_to(root)}")
    return dict(sorted(files.items()))


def require_inventory(root: Path, expected: dict[str, str], boundary: str) -> None:
    actual = inventory(root)
    if actual != expected:
        missing = sorted(expected.keys() - actual.keys())
        extra = sorted(actual.keys() - expected.keys())
        changed = sorted(k for k in expected.keys() & actual.keys() if expected[k] != actual[k])
        raise ValueError(f"{boundary} artifact mismatch: missing={missing[:5]}, "
                         f"extra={extra[:5]}, changed={changed[:5]}")


def digest(manifest: dict) -> str:
    return hashlib.sha256(json.dumps(manifest, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def write_inventory(path: Path, manifest: dict) -> None:
    path.write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n")


def frozen_mounts(trusted_build: Path, candidate_build: Path) -> list[tuple[Path, str, bool]]:
    """Copy an independent build, then hide its outputs behind read-only mounts.

    Entire organizer roots are read-only. ConsensusSim is shared with the one
    candidate-dependent Adapter module, so its individual artifacts are mounted.
    The writable parent never grants a container write access to a child mount.
    """
    if candidate_build.exists():
        raise ValueError("candidate build directory already exists")
    inventory(trusted_build)
    shutil.copytree(trusted_build, candidate_build)
    # Pin every writable ancestor as a mountpoint. Otherwise renaming `lib`
    # or `ConsensusSim` could hide a read-only child mount and replace its path.
    anchors = ("lib", "lib/lean", "ir", "lib/lean/ConsensusSim", "ir/ConsensusSim")
    mounts = [(candidate_build / name, "/project/.lake/build/" + name, True)
              for name in anchors if (candidate_build / name).is_dir()]
    for subdir in ("lib/lean", "ir"):
        base = trusted_build / subdir
        if not base.is_dir():
            raise ValueError(f"trusted build lacks {subdir}")
        for path in sorted(base.iterdir()):
            if path.name == "ConsensusSim" and path.is_dir():
                selected = sorted(p for p in path.rglob("*") if p.is_file())
            else:
                selected = [path]
            for item in selected:
                relative = item.relative_to(trusted_build).as_posix()
                mounts.append((item, "/project/.lake/build/" + relative, False))
    return mounts


def candidate_modules(submission: Path) -> list[str]:
    return sorted(".".join(p.relative_to(submission).with_suffix("").parts)
                  for p in submission.rglob("*.lean"))


def require_module_artifacts(build: Path, modules: list[str], trusted_files: dict) -> None:
    """No extra module, C, IR, plugin, or native artifact can enter the handoff.

    Lake sidecars (.trace/.hash/.setup.json) are inventoried too. Module identity
    comes from the host's accepted source layout, never a candidate-written setup.
    """
    actual = inventory(build)
    allowed = {m.replace(".", "/") for m in modules}
    for name in actual:
        if name in trusted_files:
            if actual[name] != trusted_files[name]:
                raise ValueError(f"changed trusted artifact: {name}")
            continue
        prefix = next((p for p in ("lib/lean/", "ir/") if name.startswith(p)), None)
        if prefix is None:
            raise ValueError(f"unexpected build artifact: {name}")
        relative = name[len(prefix):]
        endings = (".olean.private", ".olean.server", ".olean", ".ilean", ".ir.sig", ".ir",
                   ".c", ".trace", ".setup.json", ".ilean.hash", ".olean.hash", ".ir.hash",
                   ".c.hash", ".olean.server.hash", ".olean.private.hash", ".ir.sig.hash")
        if not any(relative.endswith(ext) and relative[:-len(ext)] in allowed for ext in endings):
            raise ValueError(f"unexpected module artifact: {name}")
    for module in modules:
        for prefix, suffix in (("lib/lean/", ".olean"), ("ir/", ".c")):
            name = prefix + module.replace(".", "/") + suffix
            if name not in actual:
                raise ValueError(f"missing module artifact: {name}")
    for name in trusted_files:
        if name not in actual:
            raise ValueError(f"missing trusted artifact: {name}")


CORE_OWNER = "lean-toolchain"


def trusted_module_owners(root: Path, trusted_build: Path) -> dict[str, str]:
    """Index only artifacts covered by setup verification or the independent build.

    In particular, Mathlib's locally built Cache tool is outside the package digest.
    Its presence on disk must not authorize an import in the accepting process.
    """
    import dependencies
    import isolation
    import protocol_package
    owners: dict[str, str] = {}

    def add(library: Path, owner: str, *, package: bool = False) -> None:
        if library.is_symlink() or not library.is_dir():
            raise ValueError("missing or linked trusted module directory")
        for path in sorted(library.rglob("*.olean")):
            relative = path.relative_to(library)
            if package and dependencies.built_on_this_host(owner, "lib/lean/" + relative.as_posix()):
                continue
            if any(p.is_symlink() for p in (path, *path.parents) if p == library or library in p.parents):
                raise ValueError("symlink in trusted module inventory")
            if not path.is_file():
                raise ValueError("nonregular trusted module artifact")
            module = ".".join(relative.with_suffix("").parts)
            if not protocol_package.MODULE.fullmatch(module):
                raise ValueError("invalid trusted module name")
            if module in owners:
                raise ValueError(f"duplicate trusted module ownership: {module}")
            owners[module] = owner

    add(isolation.lean_prefix(root) / "lib/lean", CORE_OWNER)
    add(trusted_build / "lib/lean", protocol_package.ROOT_PACKAGE)
    reviewed = dependencies.read_reviewed(root)["packages"]
    for package, directory in protocol_package.dependency_directories(root).items():
        # Cli, for example, has a reviewed empty build: it supplies no imports.
        if reviewed[package]["entries"] != 0:
            add(directory / ".lake/build/lib/lean", package, package=True)
    return dict(sorted(owners.items()))


def extraction_modules(owners: dict[str, str], imports: list[str]) -> dict[str, str]:
    """Use the same pre-import ownership set for the complete native closure.

    Core modules link from the pinned runtime. The only additional module is the
    organizer-constructed adapter, whose C is emitted by the accepting process.
    """
    import protocol_package
    result = {protocol_package.ROOT_MODULE: protocol_package.ROOT_PACKAGE}
    for module in sorted(set(imports) | {protocol_package.ROOT_MODULE}):
        if module == protocol_package.ROOT_MODULE:
            continue
        owner = owners.get(module)
        if owner is None:
            raise ValueError(f"unowned replay import: {module}")
        if owner != CORE_OWNER:
            result[module] = owner
    return result
