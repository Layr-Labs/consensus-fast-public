#!/usr/bin/env python3
"""Build the tool image from reviewed public bytes; select it without executing it.

Only explicit setup downloads/builds. Grading requires its matching local receipt.
The local image ID may differ across builds (package scripts write timestamps);
the base, every installed package and the recipe are fixed, not resolved by apt.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import tempfile

MANIFEST = "verifier/IMAGE.json"
INVENTORY = "verifier/IMAGE_PACKAGES.tsv"
RECORD = ".cache/grader-image.json"
INPUTS = (MANIFEST, INVENTORY, "verifier/Dockerfile", "verifier/grader_image.py",
          "verifier/setup_tools.sh")
LABEL = "org.consensus-fast.build-inputs"
DIGEST = re.compile(r"sha256:[0-9a-f]{64}")
HEX = re.compile(r"[0-9a-f]{64}")


def regular_bytes(path: Path) -> bytes:
    if not stat.S_ISREG(path.lstat().st_mode):
        raise ValueError(f"missing or non-regular image input: {path}")
    return path.read_bytes()


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def object_pairs(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate image field: {key}")
        result[key] = value
    return result


def read_object(path: Path) -> dict:
    value = json.loads(regular_bytes(path), object_pairs_hook=object_pairs)
    if not isinstance(value, dict):
        raise ValueError(f"{path.name} must contain an object")
    return value


def load_inputs(root: Path) -> tuple[dict, str]:
    data = {name: regular_bytes(root / name) for name in INPUTS}
    config = read_object(root / MANIFEST)
    if (type(config.get("schema_version")) is not int or config["schema_version"] != 1
            or config.get("distribution") != "locked-packages"
            or config.get("platform") != "linux/amd64"):
        raise ValueError("unsupported image manifest or platform; require locked-packages linux/amd64")
    base = config.get("base_image")
    if not isinstance(base, str) or not re.fullmatch(r"ubuntu:24\.04@sha256:[0-9a-f]{64}", base):
        raise ValueError("base image must have an immutable digest")
    if data["verifier/Dockerfile"].decode().splitlines()[0] != f"FROM {base}":
        raise ValueError("Dockerfile base does not match image manifest")
    inventory = data[INVENTORY]
    if config.get("inventory_sha256") != sha256(inventory):
        raise ValueError("package inventory digest mismatch")
    rows = inventory.decode().splitlines()
    if not rows or rows != sorted(set(rows)) or not inventory.endswith(b"\n"):
        raise ValueError("package inventory must be nonempty, unique and sorted")
    packages = {}
    for line in rows:
        fields = line.split("\t")
        if (len(fields) != 3 or not re.fullmatch(r"[a-z0-9][a-z0-9+.-]*", fields[0])
                or not re.fullmatch(r"[0-9][A-Za-z0-9.+:~_-]*", fields[1])
                or fields[2] not in {"amd64", "all"} or fields[0] in packages):
            raise ValueError("invalid package inventory entry")
        packages[fields[0]] = fields[1:]
    snapshot = config.get("snapshot")
    if not isinstance(snapshot, str) or not re.fullmatch(r"[0-9]{8}T[0-9]{6}Z", snapshot):
        raise ValueError("snapshot timestamp missing")
    entries = config.get("packages")
    if not isinstance(entries, list) or not entries:
        raise ValueError("image manifest has no locked packages")
    seen = set()
    for entry in entries:
        if not isinstance(entry, dict):
            raise ValueError("invalid locked package")
        name, digest, url = entry.get("name"), entry.get("sha256"), entry.get("url")
        if (not isinstance(name, str) or name in seen
                or packages.get(name) != [entry.get("version"), entry.get("architecture")]
                or not isinstance(digest, str) or not HEX.fullmatch(digest)
                or type(entry.get("size")) is not int or not 0 < entry["size"] < 512 * 1024**2
                or not isinstance(url, str) or not re.fullmatch(
                    rf"https://snapshot\.ubuntu\.com/ubuntu/{snapshot}/pool/main/"
                    r"[a-z0-9+./_~%-]+\.deb", url)
                or ".." in url.split("/")):
            raise ValueError(f"invalid locked package: {name}")
        seen.add(name)
    if len({e["sha256"] for e in entries}) != len(entries):
        raise ValueError("duplicate package digest")
    digest = hashlib.sha256()
    for name, content in sorted(data.items()):
        encoded = name.encode()
        digest.update(len(encoded).to_bytes(8, "big") + encoded)
        digest.update(len(content).to_bytes(8, "big") + content)
    return config, digest.hexdigest()


def docker(*args: str, timeout: int = 30, capture: bool = True):
    return subprocess.run(["docker", *args], check=True, text=True,
                          capture_output=capture, timeout=timeout)


def require_platform() -> None:
    result = docker("info", "--format", "{{.OSType}}/{{.Architecture}}")
    if result.stdout.strip().lower() not in {"linux/amd64", "linux/x86_64"}:
        raise ValueError("Docker daemon must be linux/amd64")


def inspect_image(reference: str) -> dict:
    info = json.loads(docker("image", "inspect", reference).stdout)
    if (not isinstance(info, list) or len(info) != 1 or not isinstance(info[0], dict)
            or info[0].get("Os") != "linux" or info[0].get("Architecture") != "amd64"
            or not isinstance(info[0].get("Id"), str) or not DIGEST.fullmatch(info[0]["Id"])):
        raise ValueError("image is not a Linux/amd64 image with a content ID")
    return info[0]


def require_image(root: Path) -> str:
    """Read-only selection. Never pull, build, use tags, or start a container."""
    config, inputs = load_inputs(root)
    record = read_object(root / RECORD)
    image_id = record.get("image_id")
    if (type(record.get("schema_version")) is not int or record["schema_version"] != 2
            or record.get("inputs_sha256") != inputs
            or record.get("inventory_sha256") != config["inventory_sha256"]
            or record.get("platform") != config["platform"]
            or not isinstance(image_id, str) or not DIGEST.fullmatch(image_id)):
        raise ValueError("grader image receipt does not match the reviewed build inputs")
    require_platform()
    info = inspect_image(image_id)
    if (info["Id"] != image_id
            or (info.get("Config", {}).get("Labels") or {}).get(LABEL) != inputs):
        raise ValueError("grader image does not match the verified setup receipt")
    return image_id


def package_name(entry: dict) -> str:
    return entry["sha256"] + ".deb"


def check_package(path: Path, entry: dict) -> None:
    data = regular_bytes(path)
    if len(data) != entry["size"] or sha256(data) != entry["sha256"]:
        raise ValueError(f"package checksum/size mismatch: {entry['name']} ({path})")


def check_packages(directory: Path, config: dict, *, missing_ok: bool = False) -> None:
    if directory.is_symlink() or not directory.is_dir():
        raise ValueError("package input directory is missing or symlinked")
    expected = {package_name(entry) for entry in config["packages"]}
    actual = {p.name for p in directory.iterdir()}
    if actual - expected or (not missing_ok and actual != expected):
        raise ValueError("package input set has missing or extra files")
    for entry in config["packages"]:
        path = directory / package_name(entry)
        if path.name in actual:
            check_package(path, entry)


def download_package(directory: Path, entry: dict) -> None:
    target = directory / package_name(entry)
    if target.exists():
        check_package(target, entry)
        return
    # Partial downloads never enter the package directory or the Docker context.
    with tempfile.TemporaryDirectory(prefix="download-", dir=directory.parent) as temp:
        partial = Path(temp) / "package.deb"
        subprocess.run(["curl", "--proto", "=https", "--proto-redir", "=https", "--tlsv1.2",
                        "--fail", "--location", "--silent", "--show-error", "--retry", "3",
                        "--connect-timeout", "20", "--max-time", "180", "--output", str(partial),
                        entry["url"]], check=True, timeout=780)
        check_package(partial, entry)
        partial.replace(target)
    print(f"Verified package: {entry['name']} {entry['version']}", flush=True)


def build_image(root: Path, config: dict, inputs: str, packages: Path) -> str:
    check_packages(packages, config)
    # Pulling a base is safe only by its reviewed registry digest. A failed pull
    # never permits an unpinned local tag; a cached exact digest is sufficient.
    try:
        inspect_image(config["base_image"])
    except subprocess.CalledProcessError:
        docker("pull", "--platform=linux/amd64", config["base_image"], timeout=600, capture=False)
        inspect_image(config["base_image"])
    with tempfile.TemporaryDirectory(prefix="grader-build-", dir=root / ".cache") as temp:
        context = Path(temp)
        shutil.copyfile(root / "verifier/Dockerfile", context / "Dockerfile")
        shutil.copyfile(root / INVENTORY, context / "IMAGE_PACKAGES.tsv")
        shutil.copytree(packages, context / "packages")
        check_packages(context / "packages", config)
        (context / "SHA256SUMS").write_text("".join(
            f"{entry['sha256']}  {package_name(entry)}\n" for entry in config["packages"]))
        # Only this minimal context is sent to Docker: no protocol, credentials,
        # dependencies, host binaries, or unrelated files under verifier/.
        docker("build", "--platform=linux/amd64", "--network=none", "--pull=false",
               "--build-arg", f"INPUTS_SHA256={inputs}", "--iidfile", str(context / "image.id"),
               "--file", str(context / "Dockerfile"), str(context), timeout=600, capture=False)
        image_id = regular_bytes(context / "image.id").decode().strip()
    if not DIGEST.fullmatch(image_id):
        raise ValueError("Docker did not produce an immutable image ID")
    info = inspect_image(image_id)
    if info["Id"] != image_id or (info.get("Config", {}).get("Labels") or {}).get(LABEL) != inputs:
        raise ValueError("built image has the wrong identity or build inputs")
    return image_id


def setup(root: Path) -> str:
    cache = root / ".cache"
    cache.mkdir(exist_ok=True)
    with (cache / "grader-image.lock").open("w") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        # Failures invalidate the old receipt before downloading or using inputs.
        record_path = root / RECORD
        old = regular_bytes(record_path) if record_path.exists() and not record_path.is_symlink() else None
        record_path.unlink(missing_ok=True)
        config, inputs = load_inputs(root)
        require_platform()
        packages = cache / "grader-packages" / sha256(regular_bytes(root / MANIFEST))
        packages.mkdir(parents=True, exist_ok=True)
        check_packages(packages, config, missing_ok=True)
        if old is not None:
            # Reuse only an exact matching, still available, verified local image.
            record_path.write_bytes(old)
            try:
                return require_image(root)
            except (OSError, ValueError, subprocess.SubprocessError):
                record_path.unlink(missing_ok=True)
        with ThreadPoolExecutor(max_workers=4) as pool:
            list(pool.map(lambda entry: download_package(packages, entry), config["packages"]))
        check_packages(packages, config)
        image_id = build_image(root, config, inputs, packages)
        # Catch a concurrent edit before binding a receipt to a different recipe.
        if load_inputs(root)[1] != inputs:
            raise ValueError("image inputs changed during setup; rerun setup")
        record = {"schema_version": 2, "image_id": image_id, "inputs_sha256": inputs,
                  "inventory_sha256": config["inventory_sha256"], "platform": config["platform"]}
        temporary = cache / "grader-image.json.tmp"
        temporary.write_text(json.dumps(record, sort_keys=True) + "\n")
        temporary.replace(record_path)
        try:
            return require_image(root)
        except Exception:
            record_path.unlink(missing_ok=True)
            raise


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("setup", "check"))
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1])
    args = parser.parse_args()
    try:
        image_id = setup(args.root) if args.action == "setup" else require_image(args.root)
        print(f"Verified grader image: {image_id}")
        return 0
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        print(f"Grader image unavailable: {error}")
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
