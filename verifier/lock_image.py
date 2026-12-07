#!/usr/bin/env python3
"""Organizer-only lock proposal. Never installs packages or changes the active lock.

Authenticate snapshot indexes with the key in the digest-pinned Ubuntu base,
resolve packages offline, then write proposed IMAGE.json and IMAGE_PACKAGES.tsv
into a NEW output directory. Review and explicitly copy them into verifier/.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import lzma
from pathlib import Path
import re
import shlex
import subprocess
import tempfile
from urllib.parse import unquote

import grader_image

KEY = "F6ECB3762474EDA9D21B7022871920D1991BC93C"
SUITES = ("noble", "noble-updates", "noble-security")
REQUESTED = ("python3", "gcc", "libc6-dev", "make", "binutils", "git", "ca-certificates")


def download(url: str, path: Path) -> bytes:
    subprocess.run(["curl", "--proto", "=https", "--proto-redir", "=https", "--tlsv1.2",
                    "--fail", "--location", "--silent", "--show-error", "--retry", "3",
                    "--max-time", "180", "--output", str(path), url], check=True, timeout=780)
    return path.read_bytes()


def base_run(base: str, directory: Path, *args: str, mounts: tuple = ()) -> str:
    argv = ["run", "--rm", "--network=none", "--cap-drop=ALL", "--security-opt=no-new-privileges",
            "--mount", f"type=bind,src={directory.resolve()},dst=/input,readonly"]
    for source, destination in mounts:
        argv += ["--mount", f"type=bind,src={source.resolve()},dst={destination},readonly"]
    # The base is immutable trusted tooling. --print-uris below resolves but
    # neither installs packages nor executes their maintainer scripts.
    return grader_image.docker(*argv, base, *args, timeout=120).stdout


def index_digest(inrelease: bytes, name: str) -> tuple[str, int]:
    section = inrelease.decode().split("\nSHA256:\n", 1)[1]
    matches = []
    for line in section.splitlines():
        if not line.startswith(" "):
            break
        digest, size, path = line.split()
        if path == name:
            if not re.fullmatch(r"[0-9a-f]{64}", digest) or not size.isdigit():
                raise ValueError("invalid signed package index digest")
            matches.append((digest, int(size)))
    if len(matches) != 1:
        raise ValueError("signed metadata does not name exactly one package index")
    return matches[0]


def record(root: Path, snapshot: str, output: Path) -> None:
    if not re.fullmatch(r"[0-9]{8}T[0-9]{6}Z", snapshot):
        raise ValueError("snapshot must be YYYYMMDDTHHMMSSZ")
    if output.exists() or output.is_symlink():
        raise ValueError("lock proposal output must be a new directory")
    base = grader_image.read_object(root / grader_image.MANIFEST)["base_image"]
    if not re.fullmatch(r"ubuntu:24\.04@sha256:[0-9a-f]{64}", base):
        raise ValueError("base image must be pinned")
    grader_image.require_platform()
    try:
        grader_image.inspect_image(base)
    except subprocess.CalledProcessError:
        grader_image.docker("pull", "--platform=linux/amd64", base, timeout=600, capture=False)
        grader_image.inspect_image(base)
    origin = f"https://snapshot.ubuntu.com/ubuntu/{snapshot}/"
    with tempfile.TemporaryDirectory(prefix="consensus-image-lock-") as temp:
        directory = Path(temp)
        directory.chmod(0o755)  # base has no DAC-override capability for host-owned files
        lists = directory / "lists"
        lists.mkdir()
        metadata, by_path = [], {}
        for suite in SUITES:
            url = origin + "dists/" + suite + "/"
            prefix = "snapshot.ubuntu.com_ubuntu_" + snapshot + "_dists_" + suite
            release_path = lists / (prefix + "_InRelease")
            release = download(url + "InRelease", release_path)
            signature = base_run(base, directory, "gpgv", "--status-fd", "1", "--keyring",
                                 "/usr/share/keyrings/ubuntu-archive-keyring.gpg",
                                 "/input/lists/" + release_path.name)
            if not any(line.startswith("[GNUPG:] VALIDSIG " + KEY + " ") for line in signature.splitlines()):
                raise ValueError("snapshot lacks the reviewed Ubuntu archive signing key")
            filename = "main/binary-amd64/Packages.xz"
            expected, size = index_digest(release, filename)
            compressed = download(url + filename, directory / (suite + ".Packages.xz"))
            if len(compressed) != size or hashlib.sha256(compressed).hexdigest() != expected:
                raise ValueError("package index differs from the signed release")
            index = lzma.decompress(compressed)
            (lists / (prefix + "_main_binary-amd64_Packages")).write_bytes(index)
            metadata.append({"inrelease_url": url + "InRelease",
                             "inrelease_sha256": grader_image.sha256(release),
                             "index_url": url + filename, "index_sha256": expected})
            for paragraph in index.decode().split("\n\n"):
                fields = dict(line.split(": ", 1) for line in paragraph.splitlines()
                              if line and not line.startswith(" ") and ": " in line)
                if "Filename" in fields:
                    old = by_path.get(fields["Filename"])
                    if old and old["SHA256"] != fields["SHA256"]:
                        raise ValueError("archive indexes disagree on a package's bytes")
                    by_path[fields["Filename"]] = fields
        sources = directory / "snapshot.list"
        sources.write_text("".join(f"deb [check-valid-until=no] {origin} {s} main\n" for s in SUITES))
        resolution = base_run(base, directory, "apt-get", "-o", "Dir::Etc::sourceparts=-",
                              "--print-uris", "--no-install-recommends", "-y", "install", *REQUESTED,
                              mounts=((lists, "/var/lib/apt/lists"), (sources, "/etc/apt/sources.list")))
        installed = base_run(base, directory, "dpkg-query", "-W", "-f=${Package}\t${Version}\t${Architecture}\n")
        inventory = {line.split("\t")[0]: line for line in installed.splitlines()}
        entries = []
        for line in resolution.splitlines():
            if not line.startswith("'https:"):
                continue
            url, _, size_text, _ = shlex.split(line)
            if not url.startswith(origin):
                raise ValueError("resolver selected a package outside the pinned snapshot")
            fields = by_path[unquote(url[len(origin):])]
            if int(size_text) != int(fields["Size"]):
                raise ValueError("resolver/index size mismatch")
            entries.append({"name": fields["Package"], "version": fields["Version"],
                            "architecture": fields["Architecture"], "url": origin + fields["Filename"],
                            "sha256": fields["SHA256"], "size": int(fields["Size"])})
            inventory[fields["Package"]] = "\t".join(fields[key] for key in ("Package", "Version", "Architecture"))
        if not entries:
            raise ValueError("resolver did not select any archives")
        text = "\n".join(inventory[name] for name in sorted(inventory)) + "\n"
        proposal = {"schema_version": 1, "distribution": "locked-packages", "platform": "linux/amd64",
                    "base_image": base, "snapshot": snapshot, "archive_signing_key": KEY,
                    "archive_metadata": metadata, "requested_packages": list(REQUESTED),
                    "inventory_sha256": grader_image.sha256(text.encode()),
                    "packages": sorted(entries, key=lambda entry: entry["name"])}
        output.mkdir(parents=True)
        (output / "IMAGE.json").write_text(json.dumps(proposal, sort_keys=True, indent=2) + "\n")
        (output / "IMAGE_PACKAGES.tsv").write_text(text)
        (output / "resolution.txt").write_text(resolution)
        # Retain signatures and the compressed indexes to independently review the proposal.
        for suite in SUITES:
            prefix = "snapshot.ubuntu.com_ubuntu_" + snapshot + "_dists_" + suite
            (output / (suite + ".InRelease")).write_bytes((lists / (prefix + "_InRelease")).read_bytes())
            (output / (suite + ".Packages.xz")).write_bytes((directory / (suite + ".Packages.xz")).read_bytes())
        print(f"Review {output}: {len(entries)} archives; {len(inventory)} installed packages. Active lock unchanged.")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--snapshot", required=True)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1])
    args = parser.parse_args()
    try:
        record(args.root, args.snapshot, args.output)
        return 0
    except (OSError, ValueError, KeyError, IndexError, subprocess.SubprocessError) as error:
        print(f"Image lock proposal failed: {error}")
        if isinstance(error, subprocess.CalledProcessError) and error.stderr:
            print(error.stderr[-2000:])
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
