"""Image setup verifies immutable inputs before Docker can use package bytes."""
from __future__ import annotations

import copy
import json
from pathlib import Path
import shutil
import subprocess
import sys
from types import SimpleNamespace

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "verifier"))
import grader_image as image
import isolation


@pytest.fixture
def tree(tmp_path, monkeypatch):
    root = tmp_path / "repo"
    (root / "verifier").mkdir(parents=True)
    for name in image.INPUTS:
        shutil.copyfile(ROOT / name, root / name)
    package = b"fixture package bytes; never installed"
    inventory = b"gcc\t4:13.2.0-7ubuntu1\tamd64\n"
    config = json.loads((root / image.MANIFEST).read_text())
    config["inventory_sha256"] = image.sha256(inventory)
    config["packages"] = [{"name": "gcc", "version": "4:13.2.0-7ubuntu1", "architecture": "amd64",
                           "url": "https://snapshot.ubuntu.com/ubuntu/20261129T030000Z/pool/main/g/gcc/gcc.deb",
                           "sha256": image.sha256(package), "size": len(package)}]
    (root / image.MANIFEST).write_text(json.dumps(config))
    (root / image.INVENTORY).write_bytes(inventory)
    config, digest = image.load_inputs(root)
    packages = root / ".cache/grader-packages" / image.sha256((root / image.MANIFEST).read_bytes())
    packages.mkdir(parents=True)
    receipt = {"schema_version": 2, "image_id": "sha256:" + "1" * 64,
               "inputs_sha256": digest, "inventory_sha256": config["inventory_sha256"],
               "platform": "linux/amd64"}
    info = {"Id": receipt["image_id"], "Os": "linux", "Architecture": "amd64",
            "Config": {"Labels": {image.LABEL: digest}}}
    calls = []

    def docker(*args, **kwargs):
        calls.append(args)
        if args[:1] == ("info",):
            return SimpleNamespace(stdout="linux/x86_64\n")
        if args[:2] == ("image", "inspect"):
            return SimpleNamespace(stdout=json.dumps([info]))
        pytest.fail(f"unexpected Docker command: {args}")

    monkeypatch.setattr(image, "docker", docker)
    return SimpleNamespace(root=root, config=config, digest=digest, packages=packages,
                           package=package, receipt=receipt, info=info, calls=calls)


def write_receipt(tree):
    (tree.root / image.RECORD).write_text(json.dumps(tree.receipt))


def write_package(tree):
    path = tree.packages / image.package_name(tree.config["packages"][0])
    path.write_bytes(tree.package)
    return path


@pytest.mark.parametrize("field,value", [
    ("schema_version", 0), ("schema_version", True), ("platform", "linux/arm64"),
    ("base_image", "ubuntu:24.04"), ("inventory_sha256", "f" * 64),
    ("distribution", "registry"), ("packages", []), ("snapshot", "latest"),
])
def test_invalid_manifest_fails_before_docker(tree, field, value):
    tree.config[field] = value
    (tree.root / image.MANIFEST).write_text(json.dumps(tree.config))
    write_receipt(tree)
    with pytest.raises(isolation.Unavailable):
        isolation.image(tree.root)
    assert tree.calls == []


@pytest.mark.parametrize("name", image.INPUTS)
def test_missing_authoritative_input_fails_before_docker(tree, name):
    (tree.root / name).unlink()
    write_receipt(tree)
    with pytest.raises(isolation.Unavailable):
        isolation.image(tree.root)
    assert tree.calls == []


@pytest.mark.parametrize("case", ["digest", "url", "version", "size", "duplicate"])
def test_package_lock_is_complete_and_immutable(tree, case):
    entry = tree.config["packages"][0]
    if case == "digest":
        del entry["sha256"]
    elif case == "url":
        entry["url"] = entry["url"].replace("20261129T030000Z", "latest")
    elif case == "version":
        entry["version"] = "0.0"
    elif case == "size":
        entry["size"] = 0
    else:
        tree.config["packages"].append(copy.deepcopy(entry))
    (tree.root / image.MANIFEST).write_text(json.dumps(tree.config))
    with pytest.raises(ValueError):
        image.load_inputs(tree.root)
    assert tree.calls == []


@pytest.mark.parametrize("case", ["missing", "altered", "extra", "symlink", "directory"])
def test_bad_package_set_fails_before_any_build_or_base_pull(tree, case):
    path = write_package(tree)
    if case == "missing":
        path.unlink()
    elif case == "altered":
        path.write_bytes(b"other bytes")
    elif case == "extra":
        (tree.packages / "extra.deb").write_bytes(b"extra")
    elif case == "symlink":
        path.unlink()
        target = tree.root / "elsewhere"
        target.write_bytes(tree.package)
        path.symlink_to(target)
    else:
        path.unlink()
        path.mkdir()
    with pytest.raises((OSError, ValueError)):
        image.build_image(tree.root, tree.config, tree.digest, tree.packages)
    assert tree.calls == []


def test_bad_download_never_enters_build_context_or_produces_receipt(tree, monkeypatch):
    def corrupt(command, **kwargs):
        Path(command[command.index("--output") + 1]).write_bytes(b"wrong package")
    monkeypatch.setattr(image.subprocess, "run", corrupt)
    with pytest.raises(ValueError, match="checksum"):
        image.setup(tree.root)
    assert not (tree.root / image.RECORD).exists()
    assert list(tree.packages.iterdir()) == []
    assert [c[0] for c in tree.calls] == ["info"]


def test_clean_setup_verifies_downloads_then_builds_and_reuses_receipt(tree, monkeypatch):
    events = []
    def download(command, **kwargs):
        assert command[0] == "curl"
        assert "--proto-redir" in command and "=https" in command
        assert not (tree.root / image.RECORD).exists()
        events.append("download")
        Path(command[command.index("--output") + 1]).write_bytes(tree.package)
    def build(root, config, digest, directory):
        image.check_packages(directory, config)
        assert digest == tree.digest and not (root / image.RECORD).exists()
        events.append("build")
        return tree.receipt["image_id"]
    monkeypatch.setattr(image.subprocess, "run", download)
    monkeypatch.setattr(image, "build_image", build)
    assert image.setup(tree.root) == tree.receipt["image_id"]
    assert json.loads((tree.root / image.RECORD).read_text()) == tree.receipt
    assert image.setup(tree.root) == tree.receipt["image_id"]
    assert events == ["download", "build"]


@pytest.mark.parametrize("case", ["missing", "legacy", "image id", "inputs", "inventory", "platform"])
def test_missing_or_stale_receipt_cannot_select_an_image(tree, case):
    if case == "legacy":
        tree.receipt["schema_version"] = 1
    elif case == "image id":
        tree.receipt["image_id"] = "unreviewed:latest"
    elif case in {"inputs", "inventory"}:
        tree.receipt[case + "_sha256"] = "f" * 64
    elif case == "platform":
        tree.receipt["platform"] = "linux/arm64"
    if case != "missing":
        write_receipt(tree)
    with pytest.raises(isolation.Unavailable):
        isolation.image(tree.root)
    assert tree.calls == []


@pytest.mark.parametrize("case", ["wrong image", "wrong label", "arm image", "no image", "arm daemon"])
def test_selection_checks_daemon_image_platform_and_input_identity(tree, monkeypatch, case):
    write_receipt(tree)
    if case == "wrong image":
        tree.info["Id"] = "sha256:" + "2" * 64
    elif case == "wrong label":
        tree.info["Config"]["Labels"][image.LABEL] = "f" * 64
    elif case == "arm image":
        tree.info["Architecture"] = "arm64"
    elif case == "no image":
        def absent(*args, **kwargs):
            raise subprocess.CalledProcessError(1, ["docker", *args])
        monkeypatch.setattr(image, "docker", absent)
    else:
        monkeypatch.setattr(image, "docker", lambda *args, **kwargs: SimpleNamespace(stdout="linux/arm64"))
    with pytest.raises(isolation.Unavailable):
        isolation.image(tree.root)
    assert all(c[0] in {"info", "image"} for c in tree.calls)


def test_scoring_selects_only_the_verified_local_id_and_never_builds(tree):
    write_receipt(tree)
    assert isolation.image(tree.root) == tree.receipt["image_id"]
    assert [c[0] for c in tree.calls] == ["info", "image"]


def test_failed_setup_invalidates_previous_receipt(tree):
    write_receipt(tree)
    write_package(tree).write_bytes(b"corrupt cached input")
    with pytest.raises(ValueError, match="checksum"):
        image.setup(tree.root)
    assert not (tree.root / image.RECORD).exists()


def test_real_lock_and_recipe_have_no_live_resolution():
    config, _ = image.load_inputs(ROOT)
    assert len(config["packages"]) == 79
    assert len((ROOT / image.INVENTORY).read_text().splitlines()) == 168
    recipe = (ROOT / "verifier/Dockerfile").read_text()
    assert "apt-get update" not in recipe and "Dir::Etc::sourcelist=-" in recipe
    assert "Dir::Etc::sourceparts=-" in recipe
    assert recipe.index("sha256sum --check") < recipe.index("apt-get")
    assert "diff -u /expected-packages.tsv /actual-packages.tsv" in recipe


def test_image_inputs_are_part_of_the_contract_digest(monkeypatch):
    sys.path.insert(0, str(ROOT / "scripts"))
    import common
    names = []
    monkeypatch.setattr(common, "digest_paths", lambda root, paths: names.extend(paths))
    common.contract_digest(ROOT)
    assert set(image.INPUTS) <= set(names)


def test_build_context_contains_only_verified_inputs_and_has_no_network(tree, monkeypatch):
    write_package(tree)
    (tree.root / "submission").mkdir()
    (tree.root / "submission/private.lean").write_text("must not enter image context")
    inspect = image.docker
    builds = []
    def docker(*args, **kwargs):
        if args[0] != "build":
            return inspect(*args, **kwargs)
        assert "--network=none" in args and "--platform=linux/amd64" in args
        assert "--pull=false" in args
        context = Path(args[-1])
        assert {p.name for p in context.iterdir()} == {
            "Dockerfile", "IMAGE_PACKAGES.tsv", "SHA256SUMS", "packages"}
        image.check_packages(context / "packages", tree.config)
        builds.append(context)
        Path(args[args.index("--iidfile") + 1]).write_text(tree.receipt["image_id"])
        return SimpleNamespace(stdout="")
    monkeypatch.setattr(image, "docker", docker)
    assert image.build_image(tree.root, tree.config, tree.digest, tree.packages) == tree.receipt["image_id"]
    assert len(builds) == 1 and not builds[0].exists()


def test_input_edit_during_setup_cannot_create_a_receipt(tree, monkeypatch):
    write_package(tree)
    def build(root, *args):
        with (root / "verifier/Dockerfile").open("a") as output:
            output.write("# changed during build\n")
        return tree.receipt["image_id"]
    monkeypatch.setattr(image, "build_image", build)
    with pytest.raises(ValueError, match="changed during setup"):
        image.setup(tree.root)
    assert not (tree.root / image.RECORD).exists()


def test_lock_updater_requires_one_signed_index_digest():
    import lock_image
    digest = "a" * 64
    line = f" {digest} 123 main/binary-amd64/Packages.xz\n"
    signed = ("signed header\nSHA256:\n" + line + "SHA512:\nignored\n").encode()
    assert lock_image.index_digest(signed, "main/binary-amd64/Packages.xz") == (digest, 123)
    with pytest.raises(ValueError):
        lock_image.index_digest(signed, "missing/index.xz")
    with pytest.raises(ValueError):
        lock_image.index_digest(("\nSHA256:\n" + line + line).encode(), "main/binary-amd64/Packages.xz")
