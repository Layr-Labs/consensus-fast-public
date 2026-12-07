"""`scripts/setup.sh` installs only pinned downloads, and checks each before using it."""
from __future__ import annotations

import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[1]
SETUP = ROOT / "scripts/setup.sh"


def test_setup_runs_no_downloaded_script_and_no_moving_reference():
    text = SETUP.read_text()
    assert not re.search(r"\|\s*(?:ba|z|da)?sh\b", text)
    urls = re.findall(r"https://[^\s\"']+", text)
    assert urls
    for url in urls:
        assert not re.search(r"/(?:master|main|latest|HEAD)(?:/|$)", url), url


def test_elan_is_pinned_by_release_and_digest():
    text = SETUP.read_text()
    assert re.search(r'^ELAN_VERSION="v\d+\.\d+\.\d+"$', text, re.M)
    assert re.search(r'^ELAN_SHA256="[0-9a-f]{64}"$', text, re.M)
    assert "/releases/download/$ELAN_VERSION/" in text
    # The digest is checked before the archive is unpacked or run.
    assert text.index("sha256sum --check") < text.index("tar -x") < text.index("elan-init\" -y")


def test_setup_rejects_an_elan_archive_with_another_digest(tmp_path):
    tools = tmp_path / "tools"
    tools.mkdir()
    unpacked = tmp_path / "unpacked"
    (tools / "python3").write_text("#!/bin/sh\nexit 0\n")  # the platform preflight passes
    (tools / "curl").write_text(
        '#!/bin/sh\nwhile [ "$#" -gt 0 ]; do\n'
        '  if [ "$1" = -o ]; then printf "not the release" > "$2"; fi\n  shift\ndone\n')
    (tools / "tar").write_text(f'#!/bin/sh\n: > "{unpacked}"\n')
    for tool in tools.iterdir():
        tool.chmod(0o755)
    home = tmp_path / "home"
    home.mkdir()
    result = subprocess.run(["bash", str(SETUP)], cwd=ROOT,
                            env={"PATH": f"{tools}:/usr/bin:/bin", "HOME": str(home)},
                            capture_output=True, text=True, timeout=30)
    assert result.returncode == 1, result.stdout + result.stderr
    assert "does not have the pinned SHA-256" in result.stderr
    assert not unpacked.exists()
    assert not (home / ".elan").exists()


def test_setup_stops_when_the_elan_download_fails(tmp_path):
    tools = tmp_path / "tools"
    tools.mkdir()
    (tools / "python3").write_text("#!/bin/sh\nexit 0\n")
    (tools / "curl").write_text("#!/bin/sh\nexit 22\n")
    for tool in tools.iterdir():
        tool.chmod(0o755)
    home = tmp_path / "home"
    home.mkdir()
    result = subprocess.run(["bash", str(SETUP)], cwd=ROOT,
                            env={"PATH": f"{tools}:/usr/bin:/bin", "HOME": str(home)},
                            capture_output=True, text=True, timeout=30)
    assert result.returncode == 22, result.stdout + result.stderr
    assert not (home / ".elan").exists()


# Reviewed digests of the toolchain and of the downloaded dependency builds.
import json
import sys
import tarfile
from types import SimpleNamespace

import pytest

sys.path.insert(0, str(ROOT / "verifier"))
import dependencies  # noqa: E402
import isolation  # noqa: E402


def test_reviewed_digests_cover_exactly_the_pinned_toolchain_and_packages():
    reviewed = json.loads((ROOT / dependencies.MANIFEST).read_text())
    assert reviewed["schema_version"] == dependencies.SCHEMA_VERSION
    assert reviewed["toolchain"]["name"] == (ROOT / "lean-toolchain").read_text().strip()
    archive = reviewed["toolchain"]["archive"]
    assert archive["url"] == dependencies.release_archive(reviewed["toolchain"]["name"])
    assert re.fullmatch(r"[0-9a-f]{64}", archive["sha256"])
    pinned = dependencies.lake_packages(ROOT)
    assert {name: entry["rev"] for name, entry in reviewed["packages"].items()} == pinned
    for entry in [reviewed["toolchain"], *reviewed["packages"].values()]:
        assert re.fullmatch(r"[0-9a-f]{64}", entry["sha256"]) and type(entry["entries"]) is int


def test_setup_checks_each_download_before_using_it():
    text = SETUP.read_text()
    # Elan's installer runs the toolchain it installs, before any check: setup installs
    # elan without a toolchain and never asks it for one.
    assert '"$installer/elan-init" -y --default-toolchain none' in text
    assert "elan toolchain" not in text
    # After the elan step, whose tests run this script in the repository and stop there.
    assert (text.index("elan-init") < text.index("rm -f .cache/dependencies.json")
            < text.index("dependencies.py toolchain") < text.index("export ELAN_TOOLCHAIN")
            < text.index("lake exe cache get") < text.index("dependencies.py packages")
            < text.index("lake build"))
    assert not re.search(r"^\s*(?:lean|lake)\b", text[:text.index("dependencies.py toolchain")], re.M)


REVISIONS = {"mathlib": "1" * 40, "batteries": "2" * 40}


def release_archive(directory: Path, ran: Path, content: bytes = b"init") -> Path:
    """A release archive of a toolchain whose programs leave a line in `ran` if they run."""
    top = directory / "lean-0.0.0-linux"
    for tool in ("lean", "lake"):
        (top / "bin").mkdir(parents=True, exist_ok=True)
        (top / "bin" / tool).write_text(f'#!/bin/sh\necho "{tool} $*" >> "{ran}"\n')
        (top / "bin" / tool).chmod(0o755)
    (top / "lib/lean").mkdir(parents=True)
    (top / "lib/lean/Init.olean").write_bytes(content)
    (top / "lib/libc++.so.1").write_bytes(b"libc++")
    (top / "lib/libc++.so").symlink_to("libc++.so.1")
    with tarfile.open(directory / "release.tar", "w") as tar:
        tar.add(top, arcname=top.name)
    subprocess.run(["zstd", "-q", "-f", str(directory / "release.tar"), "-o", str(directory / "release.tar.zst")],
                   check=True)
    return directory / "release.tar.zst"


@pytest.fixture
def tree(tmp_path, monkeypatch):
    """A repository with the reviewed digests of a toolchain release and of two dependency
    builds. Elan has no toolchain yet; downloads come from a local copy of the release."""
    t = SimpleNamespace(root=tmp_path / "repo", elan=tmp_path / "elan", ran=tmp_path / "ran",
                        revisions=dict(REVISIONS), downloads=[])
    t.archive = release_archive(tmp_path / "release", t.ran)
    t.served = t.archive
    t.prefix = (t.elan / "toolchains/leanprover--lean4---v0.0.0").resolve()
    (t.root / "verifier").mkdir(parents=True)
    (t.root / "lean-toolchain").write_text("leanprover/lean4:v0.0.0\n")
    (t.root / "lake-manifest.json").write_text(json.dumps(
        {"packages": [{"name": name, "rev": rev} for name, rev in REVISIONS.items()]}))
    for name in REVISIONS:
        build = t.root / ".lake/packages" / name / ".lake/build"
        (build / "lib/lean" / name.title()).mkdir(parents=True)
        (build / "lib/lean" / name.title() / "Basic.olean").write_bytes(name.encode())
        (build / "ir" / name.title()).mkdir(parents=True)
        (build / "ir" / name.title() / "Basic.c").write_bytes(b"/* c */")

    def download(url, destination):
        t.downloads.append(url)
        shutil.copyfile(t.served, destination)

    monkeypatch.setenv("ELAN_HOME", str(t.elan))
    monkeypatch.setattr(dependencies, "download", download)
    monkeypatch.setattr(dependencies, "package_revision", lambda directory: t.revisions.get(directory.name, ""))
    assert dependencies.main(["record", "--root", str(t.root)]) == 0
    assert t.downloads == ["https://github.com/leanprover/lean4/releases/download/v0.0.0/lean-0.0.0-linux.tar.zst"]
    assert not os.path.lexists(t.prefix) and not t.ran.exists()
    t.downloads.clear()
    return t


def run_checks(root: Path) -> tuple[int, int, dict]:
    toolchain = dependencies.main(["toolchain", "--root", str(root)])
    packages = dependencies.main(["packages", "--root", str(root)]) if toolchain == 0 else None
    record = root / dependencies.RECORD
    return toolchain, packages, json.loads(record.read_text()) if record.exists() else {}


def test_record_pins_the_release_archive_and_its_files(tree):
    reviewed = json.loads((tree.root / dependencies.MANIFEST).read_text())
    toolchain = reviewed["toolchain"]
    assert toolchain["archive"]["sha256"] == hashlib.sha256(tree.archive.read_bytes()).hexdigest()
    assert toolchain["entries"] == 5
    packages = reviewed["packages"]
    assert dependencies.main(["record", "toolchain", "--root", str(tree.root)]) == 0
    assert json.loads((tree.root / dependencies.MANIFEST).read_text())["packages"] == packages
    assert dependencies.main(["record", "packages", "--root", str(tree.root)]) == 0
    assert json.loads((tree.root / dependencies.MANIFEST).read_text()) == reviewed
    # Recording unpacks the release in a private directory and runs nothing in it.
    assert not os.path.lexists(tree.prefix) and not tree.ran.exists()
    assert list((tree.elan / "tmp").iterdir()) == []


def test_checks_accept_the_reviewed_builds_and_ignore_what_lake_builds_on_the_host(tree):
    mathlib = tree.root / ".lake/packages/mathlib/.lake/build"
    for path in ("lib/lean/Mathlib/Basic.trace", "bin/cache", "lib/lean/Cache/IO.olean", "ir/Cache/IO.c",
                 "ir/Mathlib/Basic.setup.json", "ir/Mathlib/Basic.c.o.export"):
        (mathlib / path).parent.mkdir(parents=True, exist_ok=True)
        (mathlib / path).write_bytes(b"built on this host")
    toolchain, packages, record = run_checks(tree.root)
    assert (toolchain, packages) == (0, 0)
    assert record["toolchain"] == str(tree.prefix)
    assert record["packages"] == str((tree.root / ".lake/packages").resolve())
    isolation.verified_dependencies(tree.root, tree.prefix)


def test_a_missing_toolchain_is_installed_from_the_reviewed_archive_without_running_it(tree):
    assert dependencies.main(["toolchain", "--root", str(tree.root)]) == 0
    assert tree.downloads == [dependencies.release_archive("leanprover/lean4:v0.0.0")]
    assert (tree.prefix / "lib/lean/Init.olean").read_bytes() == b"init"
    assert os.readlink(tree.prefix / "lib/libc++.so") == "libc++.so.1"
    assert os.access(tree.prefix / "bin/lean", os.X_OK)
    assert not tree.ran.exists()
    assert list((tree.elan / "tmp").iterdir()) == []
    # Once installed, it is checked in place: no download, and still nothing runs.
    tree.downloads.clear()
    assert dependencies.main(["toolchain", "--root", str(tree.root)]) == 0
    assert tree.downloads == [] and not tree.ran.exists()


@pytest.mark.parametrize("case", ["archive", "files", "no archive", "download"])
def test_a_toolchain_that_fails_its_check_is_not_installed(tree, tmp_path, capsys, monkeypatch, case):
    manifest = tree.root / dependencies.MANIFEST
    reviewed = json.loads(manifest.read_text())
    if case == "archive":
        # Another archive than the reviewed one, with harmless content.
        tree.served = release_archive(tmp_path / "other", tree.ran, content=b"other")
    elif case == "files":
        # The reviewed archive, but the reviewed files are others.
        reviewed["toolchain"]["sha256"] = "0" * 64
    elif case == "no archive":
        del reviewed["toolchain"]["archive"]
    else:
        def fail(url, destination):
            raise subprocess.CalledProcessError(22, ["curl", url])
        monkeypatch.setattr(dependencies, "download", fail)
    manifest.write_text(json.dumps(reviewed))
    assert dependencies.main(["toolchain", "--root", str(tree.root)]) == 1
    errors = capsys.readouterr().err
    assert {"archive": "It was not unpacked", "files": "It was not installed",
            "no archive": "has no reviewed release archive", "download": "Dependency check failed"}[case] in errors
    assert not os.path.lexists(tree.prefix) and not tree.ran.exists()
    assert not (tree.root / dependencies.RECORD).exists()
    assert not (tree.elan / "tmp").exists() or list((tree.elan / "tmp").iterdir()) == []


def change(t, case: str) -> None:
    mathlib = t.root / ".lake/packages/mathlib/.lake/build"
    if case == "changed file":
        (mathlib / "lib/lean/Mathlib/Basic.olean").write_bytes(b"other")
    elif case == "missing file":
        (mathlib / "ir/Mathlib/Basic.c").unlink()
    elif case == "extra file":
        (mathlib / "lib/lean/Mathlib/Extra.olean").write_bytes(b"extra")
    elif case == "extra module of the cache tool in another package":
        (t.root / ".lake/packages/batteries/.lake/build/lib/lean/Cache").mkdir()
        (t.root / ".lake/packages/batteries/.lake/build/lib/lean/Cache/IO.olean").write_bytes(b"extra")
    elif case == "other revision":
        t.revisions["batteries"] = "3" * 40
    elif case == "unexpected package":
        (t.root / ".lake/packages/extra").mkdir()
    elif case == "missing package":
        shutil.rmtree(t.root / ".lake/packages/batteries")
    elif case == "unreviewed package":
        manifest = json.loads((t.root / "lake-manifest.json").read_text())
        manifest["packages"].append({"name": "extra", "rev": "4" * 40})
        (t.root / "lake-manifest.json").write_text(json.dumps(manifest))
    elif case == "changed toolchain file":
        (t.prefix / "lib/lean/Init.olean").write_bytes(b"other")
    elif case == "changed toolchain link":
        (t.prefix / "lib/libc++.so").unlink()
        (t.prefix / "lib/libc++.so").symlink_to("/tmp/libc++.so.1")
    elif case == "extra toolchain file":
        (t.prefix / "bin/leanc").write_bytes(b"leanc")


PACKAGE_CASES = {"changed file": "package mathlib build", "missing file": "package mathlib build",
                 "extra file": "package mathlib build",
                 "extra module of the cache tool in another package": "package batteries build",
                 "other revision": "package batteries is at revision",
                 "unexpected package": "unexpected directory .lake/packages/extra",
                 "missing package": "package batteries is missing",
                 "unreviewed package": "package extra has no reviewed digest"}
TOOLCHAIN_CASES = ("changed toolchain file", "changed toolchain link", "extra toolchain file")


@pytest.mark.parametrize("case", [*PACKAGE_CASES, *TOOLCHAIN_CASES])
def test_checks_reject_missing_extra_or_changed_entries_and_leave_no_record(tree, capsys, case):
    assert dependencies.main(["toolchain", "--root", str(tree.root)]) == 0
    change(tree, case)
    toolchain, packages, record = run_checks(tree.root)
    errors = capsys.readouterr().err
    if case in TOOLCHAIN_CASES:
        assert toolchain == 1 and record == {}
        assert "toolchain leanprover/lean4:v0.0.0 at" in errors
    else:
        assert (toolchain, packages) == (0, 1) and "packages" not in record
        assert PACKAGE_CASES[case] in errors
    assert "nothing was used" in errors
    assert not tree.ran.exists()
    with pytest.raises(isolation.Unavailable, match="Run bash scripts/setup.sh"):
        isolation.verified_dependencies(tree.root, tree.prefix)


def test_package_check_requires_a_toolchain_check_of_the_same_manifest(tree, capsys):
    root = tree.root
    assert dependencies.main(["packages", "--root", str(root)]) == 1
    assert "verify the toolchain first" in capsys.readouterr().err
    assert dependencies.main(["toolchain", "--root", str(root)]) == 0
    manifest = root / dependencies.MANIFEST
    manifest.write_text(manifest.read_text().replace('"schema_version": 1', '"schema_version": 1 '))
    assert dependencies.main(["packages", "--root", str(root)]) == 1
    assert "verify the toolchain first" in capsys.readouterr().err


def test_grading_requires_the_record_and_runs_nothing_to_find_the_toolchain(tree, monkeypatch):
    root = tree.root
    def refuse(*arguments, **options):
        raise AssertionError(f"started {arguments[0] if arguments else options}")
    monkeypatch.setattr(subprocess, "run", refuse)
    monkeypatch.setattr(subprocess, "Popen", refuse)
    # Before setup checked anything, grading stops at the missing record.
    with pytest.raises(isolation.Unavailable, match="Run bash scripts/setup.sh"):
        isolation.lean_prefix(root)
    monkeypatch.undo()
    monkeypatch.setenv("ELAN_HOME", str(tree.elan))
    monkeypatch.setattr(dependencies, "package_revision", lambda directory: tree.revisions.get(directory.name, ""))
    monkeypatch.setattr(dependencies, "download", lambda url, destination: shutil.copyfile(tree.archive, destination))
    assert run_checks(root)[:2] == (0, 0)
    monkeypatch.setattr(subprocess, "run", refuse)
    monkeypatch.setattr(subprocess, "Popen", refuse)
    record_path = root / dependencies.RECORD
    good = json.loads(record_path.read_text())
    assert isolation.lean_prefix(root) == tree.prefix
    for key, value in (("manifest_sha256", "0" * 64), ("toolchain", "/elsewhere"), ("packages", None)):
        record_path.write_text(json.dumps({**good, key: value}))
        with pytest.raises(isolation.Unavailable, match="Run bash scripts/setup.sh"):
            isolation.lean_prefix(root)
    record_path.unlink()
    with pytest.raises(isolation.Unavailable, match="Run bash scripts/setup.sh"):
        isolation.lean_prefix(root)
    assert not tree.ran.exists()


def setup_run(t, tmp_path, served: Path, *, curl_version: str = "8.5.0",
              environment: dict[str, str] | None = None,
              probe_cache: bool = False) -> tuple[subprocess.CompletedProcess, Path, Path]:
    """Run a copy of setup and of the dependency check in a checkout with the fixture's pins,
    with stand-ins that log what runs: elan's proxies `lean` and `lake`, which stop setup at
    the first Lean command, `curl`, which serves `served`, and Docker for the preflight."""
    checkout, tools, home, log = tmp_path / "checkout", tmp_path / "tools", tmp_path / "home", tmp_path / "log"
    if not checkout.exists():
        for name in ("scripts/setup.sh", "scripts/preflight.py", "verifier/dependencies.py"):
            (checkout / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(ROOT / name, checkout / name)
        for name in ("lean-toolchain", "lake-manifest.json", dependencies.MANIFEST):
            shutil.copy2(t.root / name, checkout / name)
        (checkout / "verifier/mathlib-imports.txt").write_text("Mathlib.Logic.Basic\n")
        tools.mkdir()
        home.mkdir(exist_ok=True)
        (tools / "python3").symlink_to(sys.executable)
        for tool in ("elan", "lean", "lake"):
            (tools / tool).write_text(f'#!/bin/sh\necho "{tool} ELAN_TOOLCHAIN=$ELAN_TOOLCHAIN $*" >> "{log}"\nexit 3\n')
        (tools / "docker").write_text("#!/bin/sh\necho linux/x86_64\n")
    (tools / "curl").write_text(
        f'#!/bin/sh\nif [ "$1" = "--version" ]; then\n'
        f'  echo "curl --version" >> "{log}"\n  echo "curl {curl_version} test"\n  exit 0\nfi\n'
        f'while [ "$#" -gt 0 ]; do\n  case "$1" in -o) out="$2"; shift ;; -*) ;; *) url="$1" ;; esac\n'
        f'  shift\ndone\necho "curl $url" >> "{log}"\ncp "{served}" "$out"\n')
    if probe_cache:
        (tools / "lake").write_text(
            f'#!/bin/sh\nhelper="$MATHLIB_CACHE_DIR/curl-7.88.1"\n'
            f'[ -d "$MATHLIB_CACHE_DIR" ] || exit 4\n'
            f'[ "$(stat -c %a "$MATHLIB_CACHE_DIR")" = 700 ] || exit 5\n'
            f'[ -z "$(find "$MATHLIB_CACHE_DIR" -mindepth 1 -maxdepth 1 -print -quit)" ] || exit 6\n'
            f'if [ -e "$helper" ]; then "$helper"; fi\n'
            f'echo "lake cache=$MATHLIB_CACHE_DIR ELAN_TOOLCHAIN=$ELAN_TOOLCHAIN $*" >> "{log}"\n'
            f'exit 3\n')
    for tool in tools.iterdir():
        if not tool.is_symlink():
            tool.chmod(0o755)
    result = subprocess.run(["bash", str(checkout / "scripts/setup.sh")], cwd=checkout,
                            env={"PATH": f"{tools}:/usr/bin:/bin", "HOME": str(home),
                                 **(environment or {})},
                            capture_output=True, text=True, timeout=120)
    return result, checkout, log


def test_setup_runs_lean_only_after_the_toolchain_check(tree, tmp_path):
    prefix = tmp_path / "home/.elan/toolchains/leanprover--lean4---v0.0.0"
    url = dependencies.release_archive("leanprover/lean4:v0.0.0")
    # A clean host: setup installs the toolchain from the archive, then the first Lean command runs.
    result, checkout, log = setup_run(tree, tmp_path, tree.archive)
    assert result.returncode == 3, result.stdout + result.stderr
    assert log.read_text().splitlines() == [
        "curl --version", f"curl {url}",
        "lake ELAN_TOOLCHAIN=leanprover/lean4:v0.0.0 exe cache get Mathlib.Logic.Basic"]
    assert (prefix / "lib/lean/Init.olean").read_bytes() == b"init"
    assert json.loads((checkout / dependencies.RECORD).read_text())["toolchain"] == str(prefix.resolve())
    assert not tree.ran.exists()
    # The toolchain is installed: it is checked in place, without a download.
    log.unlink()
    result, _, _ = setup_run(tree, tmp_path, tree.archive)
    assert result.returncode == 3, result.stdout + result.stderr
    assert log.read_text().splitlines() == [
        "curl --version",
        "lake ELAN_TOOLCHAIN=leanprover/lean4:v0.0.0 exe cache get Mathlib.Logic.Basic"]
    assert not tree.ran.exists()
    # A changed file in the installed toolchain stops setup before anything runs.
    log.unlink()
    (prefix / "lib/lean/Init.olean").write_bytes(b"other")
    result, _, _ = setup_run(tree, tmp_path, tree.archive)
    assert result.returncode == 1 and "toolchain leanprover/lean4:v0.0.0 at" in result.stderr
    assert log.read_text().splitlines() == ["curl --version"]
    assert not (checkout / dependencies.RECORD).exists() and not tree.ran.exists()


def test_setup_stops_at_a_release_archive_that_is_not_the_reviewed_one(tree, tmp_path):
    other = release_archive(tmp_path / "other", tree.ran, content=b"other")
    result, checkout, log = setup_run(tree, tmp_path, other)
    assert result.returncode == 1, result.stdout + result.stderr
    assert "It was not unpacked" in result.stderr
    assert log.read_text().splitlines() == [
        "curl --version", f"curl {dependencies.release_archive('leanprover/lean4:v0.0.0')}"]
    assert not (tmp_path / "home/.elan/toolchains/leanprover--lean4---v0.0.0").exists()
    assert not (checkout / dependencies.RECORD).exists() and not tree.ran.exists()


def test_setup_rejects_old_curl_before_toolchain_or_cache_execution(tree, tmp_path):
    result, checkout, log = setup_run(tree, tmp_path, tree.archive, curl_version="7.83.1")
    assert result.returncode == 1
    assert "curl 7.84 or newer is required" in result.stdout
    assert log.read_text().splitlines() == ["curl --version"]
    assert not (checkout / dependencies.RECORD).exists()
    assert not tree.ran.exists()


@pytest.mark.parametrize("cache_source", ["HOME", "XDG_CACHE_HOME", "MATHLIB_CACHE_DIR"])
def test_setup_isolates_ambient_mathlib_cache_and_cleans_private_cache(
        tree, tmp_path, cache_source):
    environment = {}
    if cache_source == "HOME":
        ambient = tmp_path / "home/.cache/mathlib"
    elif cache_source == "XDG_CACHE_HOME":
        ambient = tmp_path / "xdg-cache/mathlib"
        environment[cache_source] = str(ambient.parent)
    else:
        ambient = tmp_path / "ambient-mathlib-cache"
        environment[cache_source] = str(ambient)
    ambient.mkdir(parents=True)
    helper = ambient / "curl-7.88.1"
    helper.write_text(f'#!/bin/sh\necho "ambient helper executed" >> "{tmp_path / "log"}"\n')
    helper.chmod(0o755)
    sentinel = ambient / "keep"
    sentinel.write_text("user cache")

    result, _, log = setup_run(
        tree, tmp_path, tree.archive,
        environment=environment,
        probe_cache=True)
    assert result.returncode == 3, result.stdout + result.stderr
    events = log.read_text().splitlines()
    assert events[:2] == [
        "curl --version",
        f"curl {dependencies.release_archive('leanprover/lean4:v0.0.0')}"]
    assert "ambient helper executed" not in events
    lake_event = events[2]
    assert lake_event.endswith(
        "ELAN_TOOLCHAIN=leanprover/lean4:v0.0.0 exe cache get Mathlib.Logic.Basic")
    private_cache = Path(lake_event.split(" cache=", 1)[1].split(" ", 1)[0])
    assert private_cache != ambient
    assert not private_cache.exists()
    assert helper.is_file() and sentinel.read_text() == "user cache"
