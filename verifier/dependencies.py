#!/usr/bin/env python3
"""Check the Lean toolchain and the downloaded dependency builds against reviewed digests.

`verifier/DEPENDENCIES.json` holds, for the toolchain and for every package of
`lake-manifest.json`, the number of entries and one SHA-256 over all of them: each
file's path and content digest, each symbolic link's path and target. For the
toolchain it also holds the address and the SHA-256 of its release archive.

`scripts/setup.sh` runs `toolchain` before anything runs the toolchain. If elan has
no directory for the toolchain that `lean-toolchain` names, it downloads the release
archive, checks its SHA-256, unpacks it into a private directory as elan would, checks
the unpacked files and only then moves them into elan's directory; a directory that
elan already has is checked in place. The directory is found from `lean-toolchain`
alone, and nothing in it runs during the check. Setup runs `packages` after
`lake exe cache get` and before `lake build`. A missing, extra or changed entry stops
setup. When both pass, setup has written `.cache/dependencies.json`, and grading
requires that record for the current manifest (`verifier/isolation.py`).

`record` rewrites the manifest for a reviewed update: the toolchain from its release
archive, which it downloads and unpacks without running anything in it, and the
packages from this host; `record toolchain` and `record packages` rewrite one of the
two. `list NAME` prints the entries of the toolchain or of one package, to compare
two hosts. See docs/grader.md#setup-inputs.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = "verifier/DEPENDENCIES.json"
RECORD = ".cache/dependencies.json"
SCHEMA_VERSION = 1
COMMENT = ("Reviewed digests of the Lean toolchain and of the dependency builds that setup downloads. "
           "Written by verifier/dependencies.py record; see docs/grader.md#setup-inputs.")


# The release archive that elan installs for a toolchain on Linux x86_64.
RELEASE_ARCHIVE = "https://github.com/{origin}/releases/download/{version}/lean-{number}-linux.tar.zst"


def elan_home() -> Path:
    return Path(os.environ.get("ELAN_HOME") or Path.home() / ".elan")


def toolchain_name(root: Path) -> str:
    name = (root / "lean-toolchain").read_text().strip()
    if not re.fullmatch(r"[\w.-]+/[\w.-]+:v[\w.-]+", name):
        raise LookupError(f"lean-toolchain does not name a release: {name!r}")
    return name


def toolchain_prefix(root: Path) -> Path:
    """Elan's directory for the toolchain that `lean-toolchain` names, found without running
    anything: elan writes the name with `--` for `/` and `---` for `:`."""
    directory = toolchain_name(root).replace("/", "--").replace(":", "---")
    return (elan_home() / "toolchains" / directory).resolve()


def release_archive(name: str) -> str:
    origin, version = name.split(":", 1)
    return RELEASE_ARCHIVE.format(origin=origin, version=version, number=version.removeprefix("v"))


def download(url: str, destination: Path) -> None:
    """Over HTTPS only, as setup downloads elan."""
    subprocess.run(["curl", "--proto", "=https", "--tlsv1.2", "-sSfL", "-o", str(destination), url],
                   check=True, timeout=3600)


def unpack(archive: Path, destination: Path) -> None:
    """Unpack a release archive as elan does: without its top directory, and with no hard
    link or entry that would land outside `destination`. Nothing in it runs."""
    if shutil.which("zstd") is None:
        raise LookupError("zstd is required to unpack the Lean release archive")
    with subprocess.Popen(["zstd", "-dcq", "--", str(archive)], stdout=subprocess.PIPE) as zstd:
        with tarfile.open(fileobj=zstd.stdout, mode="r|") as tar:
            for member in tar:
                _, _, relative = member.name.partition("/")
                relative = relative.strip("/")
                if not relative and member.isdir():
                    continue
                if not relative or member.islnk():
                    raise ValueError(f"unexpected entry {member.name!r} in the release archive")
                member.name = relative
                tar.extract(member, destination, filter="data")
        while zstd.stdout.read(1 << 20):
            pass
    if zstd.returncode:
        raise ValueError("the release archive could not be decompressed")


def staging_directory() -> Path:
    """A private directory under elan's home, from which checked files move into place."""
    parent = elan_home() / "tmp"
    parent.mkdir(parents=True, exist_ok=True)
    return Path(tempfile.mkdtemp(prefix="checked-toolchain-", dir=parent))


def fetch_release(url: str, staging: Path) -> tuple[Path, str]:
    """Download the release archive into `staging`; return it with its SHA-256."""
    archive = staging / "release.tar.zst"
    download(url, archive)
    return archive, file_sha256(str(archive))


def built_on_this_host(package: str, path: str) -> bool:
    """Files that Lake writes on the host instead of downloading: build traces, which record
    commands with host paths; module setup files and native objects of a local build;
    executables; and Mathlib's cache tool, which Lake builds from the pinned source to
    download the rest. Grading reads none of them."""
    name = path.rsplit("/", 1)[-1]
    if path.startswith("bin/") or name.endswith((".trace", ".setup.json")) or ".c.o" in name:
        return True
    return package == "mathlib" and path.startswith(
        ("lib/lean/Cache/", "lib/lean/Cache.", "ir/Cache/", "ir/Cache."))


def file_sha256(path: str) -> str:
    digest = hashlib.sha256()
    with open(path, "rb") as handle:
        for block in iter(lambda: handle.read(1 << 20), b""):
            digest.update(block)
    return digest.hexdigest()


def entries(root: Path, package: str | None = None) -> list[str]:
    """One line per file, symbolic link or other non-directory under `root`, sorted."""
    found: list[tuple[str, str]] = []
    for directory, subdirectories, files in os.walk(root):
        links = [name for name in subdirectories if os.path.islink(os.path.join(directory, name))]
        subdirectories[:] = [name for name in subdirectories if name not in links]
        for name in files + links:
            path = os.path.join(directory, name)
            relative = os.path.relpath(path, root).replace(os.sep, "/")
            if package is None or not built_on_this_host(package, relative):
                found.append((relative, path))
    def line(item: tuple[str, str]) -> str:
        relative, path = item
        if os.path.islink(path):
            return f"{relative}\tlink\t{os.readlink(path)}"
        if os.path.isfile(path):
            return f"{relative}\tfile\t{file_sha256(path)}"
        return f"{relative}\tother\t"
    with ThreadPoolExecutor(max_workers=max(2, os.cpu_count() or 1)) as pool:
        return sorted(pool.map(line, found))


def summary(lines: list[str]) -> dict:
    text = "".join(line + "\n" for line in lines)
    return {"entries": len(lines), "sha256": hashlib.sha256(text.encode()).hexdigest()}


def lake_packages(root: Path) -> dict[str, str]:
    manifest = json.loads((root / "lake-manifest.json").read_text())
    return {package["name"]: package["rev"] for package in manifest["packages"]}


def package_revision(directory: Path) -> str:
    result = subprocess.run(["git", "-C", str(directory), "rev-parse", "HEAD"],
                            capture_output=True, text=True, timeout=60)
    return result.stdout.strip() if result.returncode == 0 else ""


def measure_release(root: Path) -> dict:
    """The manifest entry of the toolchain that `lean-toolchain` names, from its release
    archive, which is unpacked in a private directory where nothing in it runs."""
    name = toolchain_name(root)
    url = release_archive(name)
    staging = staging_directory()
    try:
        archive, sha256 = fetch_release(url, staging)
        unpacked = staging / "toolchain"
        unpacked.mkdir()
        unpack(archive, unpacked)
        return {"name": name, **summary(entries(unpacked)), "archive": {"url": url, "sha256": sha256}}
    finally:
        shutil.rmtree(staging, ignore_errors=True)


def measure_packages(root: Path) -> tuple[dict, list[str]]:
    packages = {}
    base = root / ".lake/packages"
    for name in sorted(lake_packages(root)):
        directory = base / name
        if not directory.is_dir():
            continue
        build = directory / ".lake/build"
        lines = entries(build, name) if build.is_dir() else []
        packages[name] = {"rev": package_revision(directory), **summary(lines)}
    present = sorted(entry.name for entry in base.iterdir()) if base.is_dir() else []
    return packages, [name for name in present if name not in packages]


def describe(entry: dict) -> str:
    return f"{entry.get('entries')} entries with SHA-256 {entry.get('sha256')}"


def compare_toolchain(name: str, directory: Path, expected: dict, where: str) -> list[str]:
    actual = {"name": name, **summary(entries(directory))}
    if all(actual[key] == expected.get(key) for key in actual):
        return []
    return [f"toolchain {name} {where}: {describe(actual)}; reviewed {expected.get('name')}: {describe(expected)}"]


def check_toolchain(root: Path, reviewed: dict) -> tuple[Path, list[str]]:
    """Check elan's directory of the pinned toolchain in place or, if elan has none, install
    the toolchain from its reviewed release archive: the archive is checked before it is
    unpacked, and the unpacked files before they are moved into place. Nothing in the
    toolchain runs."""
    name, prefix = toolchain_name(root), toolchain_prefix(root)
    expected = reviewed.get("toolchain") or {}
    if os.path.lexists(prefix):
        return prefix, compare_toolchain(name, prefix, expected, f"at {prefix}")
    archive = expected.get("archive") or {}
    if expected.get("name") != name or not archive.get("url") or not archive.get("sha256"):
        return prefix, [f"toolchain {name} has no reviewed release archive"]
    staging = staging_directory()
    try:
        path, sha256 = fetch_release(archive["url"], staging)
        if sha256 != archive["sha256"]:
            return prefix, [f"release archive {archive['url']} has SHA-256 {sha256}; reviewed "
                            f"{archive['sha256']}. It was not unpacked."]
        unpacked = staging / "toolchain"
        unpacked.mkdir()
        unpack(path, unpacked)
        problems = compare_toolchain(name, unpacked, expected, f"from {archive['url']}")
        if problems:
            return prefix, [*problems, "It was not installed."]
        prefix.parent.mkdir(parents=True, exist_ok=True)
        unpacked.rename(prefix)
        return prefix, []
    finally:
        shutil.rmtree(staging, ignore_errors=True)


def check_packages(root: Path, reviewed: dict) -> list[str]:
    expected = reviewed.get("packages") or {}
    pinned = lake_packages(root)
    actual, unexpected = measure_packages(root)
    problems = []
    for name in sorted(set(expected) | set(pinned)):
        if name not in expected:
            problems.append(f"package {name} has no reviewed digest")
        elif name not in pinned:
            problems.append(f"package {name} is not in lake-manifest.json")
        elif name not in actual:
            problems.append(f"package {name} is missing from .lake/packages")
        elif actual[name]["rev"] != expected[name]["rev"] or expected[name]["rev"] != pinned[name]:
            problems.append(f"package {name} is at revision {actual[name]['rev'] or 'unknown'}; "
                            f"reviewed {expected[name]['rev']}, pinned {pinned[name]}")
        elif actual[name] != expected[name]:
            problems.append(f"package {name} build: {describe(actual[name])}; reviewed {describe(expected[name])}")
    problems += [f"unexpected directory .lake/packages/{name}" for name in unexpected]
    return problems


def read_reviewed(root: Path) -> dict:
    reviewed = json.loads((root / MANIFEST).read_text())
    if reviewed.get("schema_version") != SCHEMA_VERSION:
        raise ValueError(f"{MANIFEST} has an unsupported schema")
    return reviewed


def manifest_sha256(root: Path) -> str:
    return hashlib.sha256((root / MANIFEST).read_bytes()).hexdigest()


def write_record(root: Path, record: dict) -> None:
    path = root / RECORD
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_suffix(".tmp")
    temporary.write_text(json.dumps(record, sort_keys=True, indent=2) + "\n")
    temporary.replace(path)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("command", choices=("toolchain", "packages", "record", "list"))
    parser.add_argument("name", nargs="?", help="for list: toolchain or a package name; "
                        "for record: toolchain or packages, both if omitted")
    parser.add_argument("--root", type=Path, default=ROOT)
    args = parser.parse_args(argv)
    root = args.root.resolve()
    try:
        if args.command == "list":
            if args.name == "toolchain":
                lines = entries(toolchain_prefix(root))
            elif args.name in lake_packages(root):
                lines = entries(root / ".lake/packages" / args.name / ".lake/build", args.name)
            else:
                parser.error("list takes toolchain or a package of lake-manifest.json")
            sys.stdout.write("".join(line + "\n" for line in lines))
            return 0
        if args.command == "record":
            if args.name not in (None, "toolchain", "packages"):
                parser.error("record takes toolchain, packages or nothing")
            kept = read_reviewed(root) if args.name else {}
            toolchain = measure_release(root) if args.name != "packages" else kept["toolchain"]
            packages = kept.get("packages")
            if args.name != "toolchain":
                packages, unexpected = measure_packages(root)
                missing = sorted(set(lake_packages(root)) - set(packages))
                if missing or unexpected:
                    raise LookupError(f"packages missing: {missing}, unexpected: {unexpected}")
            manifest = {"_comment": COMMENT, "schema_version": SCHEMA_VERSION,
                        "toolchain": toolchain, "packages": packages}
            (root / MANIFEST).write_text(json.dumps(manifest, indent=2) + "\n")
            print(f"recorded {args.name or 'the toolchain and the packages'} in {MANIFEST}")
            return 0
        reviewed = read_reviewed(root)
        if args.command == "toolchain":
            (root / RECORD).unlink(missing_ok=True)
            prefix, problems = check_toolchain(root, reviewed)
            if not problems:
                write_record(root, {"schema_version": SCHEMA_VERSION, "manifest_sha256": manifest_sha256(root),
                                    "toolchain": str(prefix)})
        else:
            record = json.loads((root / RECORD).read_text()) if (root / RECORD).is_file() else {}
            if record.get("manifest_sha256") != manifest_sha256(root) or "toolchain" not in record:
                raise LookupError("verify the toolchain first: python3 verifier/dependencies.py toolchain")
            problems = check_packages(root, reviewed)
            if not problems:
                write_record(root, {**record, "packages": str((root / ".lake/packages").resolve())})
    except (OSError, ValueError, KeyError, LookupError, subprocess.SubprocessError, tarfile.TarError) as error:
        print(f"Dependency check failed: {error}", file=sys.stderr)
        return 1
    if problems:
        print(f"The {args.command} differ from the reviewed digests in {MANIFEST}; "
              "nothing was used. See docs/grader.md#setup-inputs.", file=sys.stderr)
        for problem in problems:
            print(f"  {problem}", file=sys.stderr)
        return 1
    print(f"verified the {args.command} against {MANIFEST}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
