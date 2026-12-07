"""Benign boundary tampering: no fixture executes candidate code."""
from pathlib import Path
import pytest
import stage_artifacts as stages


def build(tmp_path):
    root = tmp_path / "build"
    for name in ("lib/lean/Consensus/Protocol.olean", "ir/Consensus/Protocol.c",
                 "lib/lean/ConsensusSim/Runtime.olean", "ir/ConsensusSim/Runtime.c"):
        path = root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("benign artifact " + name)
    return root


@pytest.mark.parametrize("boundary", ["proof/trusted", "replay/proof", "audit/proof", "extract/proof"])
@pytest.mark.parametrize("mutation", ["missing", "changed", "extra", "symlink"])
def test_complete_inventory_rejects_boundary_tampering(tmp_path, boundary, mutation):
    root = build(tmp_path)
    expected = stages.inventory(root)
    target = root / "lib/lean/Consensus/Protocol.olean"
    if mutation == "missing":
        target.unlink()
    elif mutation == "changed":
        target.write_text("benign changed artifact")
    elif mutation == "extra":
        (root / "lib/lean/Extra.olean").write_text("benign extra artifact")
    else:
        target.unlink()
        target.symlink_to(root / "ir/Consensus/Protocol.c")
    with pytest.raises(ValueError, match="artifact"):
        stages.require_inventory(root, expected, boundary)


def test_frozen_build_is_copied_and_mounted_read_only(tmp_path):
    trusted = build(tmp_path)
    candidate = tmp_path / "candidate"
    mounts = stages.frozen_mounts(trusted, candidate)
    assert stages.inventory(trusted) == stages.inventory(candidate)
    anchors = {destination for _, destination, writable in mounts if writable}
    assert anchors == {"/project/.lake/build/" + name for name in
                       ("lib", "lib/lean", "ir", "lib/lean/ConsensusSim", "ir/ConsensusSim")}
    assert any(destination == "/project/.lake/build/lib/lean/Consensus" for _, destination, _ in mounts)
    assert any(destination == "/project/.lake/build/lib/lean/ConsensusSim/Runtime.olean"
               for _, destination, _ in mounts)
    assert all(writable for _, destination, writable in mounts if destination.endswith("ConsensusSim"))
    (candidate / "ir/Consensus/Protocol.c").write_text("independent copy")
    assert (trusted / "ir/Consensus/Protocol.c").read_text().startswith("benign")


@pytest.mark.parametrize("extra", ["lib/lean/Other.olean", "ir/Other.c", "lib/lean/plugin.so",
                                    "ir/ConsensusCandidate/Protocol.c.o", "lib/lean/Init.olean"])
def test_module_allowlist_rejects_extra_artifacts(tmp_path, extra):
    root = build(tmp_path)
    trusted = stages.inventory(root)
    for name in ("lib/lean/ConsensusCandidate/Protocol.olean", "ir/ConsensusCandidate/Protocol.c", extra):
        path = root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("benign fixture")
    with pytest.raises(ValueError, match="unexpected"):
        stages.require_module_artifacts(root, ["ConsensusCandidate.Protocol"], trusted)


def test_module_inventory_accepts_only_complete_allowed_set(tmp_path):
    root = build(tmp_path)
    trusted = stages.inventory(root)
    for name in ("lib/lean/ConsensusCandidate/Protocol.olean", "ir/ConsensusCandidate/Protocol.c"):
        path = root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("benign fixture")
    stages.require_module_artifacts(root, ["ConsensusCandidate.Protocol"], trusted)
    (root / "ir/ConsensusCandidate/Protocol.c").unlink()
    with pytest.raises(ValueError, match="missing module"):
        stages.require_module_artifacts(root, ["ConsensusCandidate.Protocol"], trusted)


@pytest.mark.parametrize("stage", ["replay", "audit", "extract", "simulate"])
def test_accepting_and_runtime_stages_have_noexec_scratch(tmp_path, monkeypatch, stage):
    import isolation
    import subprocess
    monkeypatch.setattr(isolation.os, "getuid", lambda: 1000)
    monkeypatch.setattr(isolation, "image", lambda _: "sha256:" + "a" * 64)
    monkeypatch.setattr(isolation.subprocess, "run", lambda *a, **k:
                        subprocess.CompletedProcess(a, 0, "4\n", ""))
    argv = isolation.command(tmp_path, tmp_path, stage, ["true"], [], 10, "/tmp")
    assert "noexec" in argv[argv.index("--tmpfs") + 1].split(":", 1)[1].split(",")


@pytest.mark.parametrize("mutation", ["missing", "changed", "extra"])
def test_extract_requires_exact_independently_generated_artifacts(tmp_path, mutation):
    generated = tmp_path / "audit-output"
    generated.mkdir()
    (generated / "Adapter.c").write_text("/* benign generated fixture */\n")
    (generated / "replay.json").write_text('{"fixture": true}\n')
    expected = stages.inventory(generated)
    if mutation == "missing":
        (generated / "Adapter.c").unlink()
    elif mutation == "changed":
        (generated / "Adapter.c").write_text("/* changed benign fixture */\n")
    else:
        (generated / "Extra.c").write_text("/* extra benign fixture */\n")
    with pytest.raises(ValueError, match="extract/generated artifact mismatch"):
        stages.require_inventory(generated, expected, "extract/generated")


@pytest.fixture
def module_tree(tmp_path, monkeypatch):
    import verify
    import dependencies
    monkeypatch.setattr(dependencies, "read_reviewed", lambda _: {"packages": {"mathlib": {"entries": 1}, "Cli": {"entries": 0}}})
    root, core, organizer = tmp_path / "root", tmp_path / "core", tmp_path / "organizer"
    dependency = root / ".lake/packages/mathlib"
    monkeypatch.setattr(verify.isolation, "lean_prefix", lambda _: core)
    monkeypatch.setattr(verify.protocol_package, "dependency_directories", lambda _: {
        "mathlib": dependency, "Cli": root / ".lake/packages/Cli"})
    for directory, modules in ((core / "lib/lean", ["Init"]),
                               (organizer / "lib/lean", ["ConsensusSim.Runtime"]),
                               (dependency / ".lake/build/lib/lean", ["Mathlib.Basic", "Cache.Lean", "Cache", "Cacheable"])):
        for module in modules:
            path = directory / (module.replace(".", "/") + ".olean")
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("benign artifact " + module)
    return root, core, organizer, dependency


def test_import_inventory_excludes_every_unpinned_cache_module(module_tree):
    root, _, organizer, _ = module_tree
    owners = stages.trusted_module_owners(root, organizer)
    assert owners == {"Init": stages.CORE_OWNER, "ConsensusSim.Runtime": "consensus-fast",
                      "Mathlib.Basic": "mathlib", "Cacheable": "mathlib"}
    assert stages.extraction_modules(owners, ["Init", "Mathlib.Basic", "ConsensusSim.Runtime"]) == {
        "ConsensusSim.Adapter": "consensus-fast", "ConsensusSim.Runtime": "consensus-fast", "Mathlib.Basic": "mathlib"}
    for excluded in ("Cache", "Cache.Lean", "Unknown"):
        with pytest.raises(ValueError, match="unowned replay import"):
            stages.extraction_modules(owners, [excluded])


@pytest.mark.parametrize("fault", ["duplicate", "symlink", "missing"])
def test_import_inventory_rejects_ambiguous_or_missing_ownership(module_tree, fault):
    root, core, organizer, dependency = module_tree
    target = dependency / ".lake/build/lib/lean/Init.olean"
    if fault == "duplicate":
        target.write_text("benign duplicate")
    elif fault == "symlink":
        target.symlink_to(core / "lib/lean/Init.olean")
    else:
        (organizer / "lib/lean/ConsensusSim/Runtime.olean").unlink()
        (organizer / "lib/lean/ConsensusSim").rmdir()
        (organizer / "lib/lean").rmdir()
    with pytest.raises(ValueError, match="trusted module"):
        stages.trusted_module_owners(root, organizer)
