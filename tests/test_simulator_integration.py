"""Artifact and aggregation tests use artificial data, never certify a protocol."""
import hashlib
import io
import json
from pathlib import Path
import sys
import tarfile

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "simulator"))
import common
import evaluate as sim_eval
import protocol_package as package
import executable_policy
import isolation


# The modules of the fixture package: one of each origin. None of the files is a protocol.
FIXTURE_MODULES = (("consensus-fast", "ConsensusSim.Adapter"), ("consensus-fast", "ConsensusSim.Runtime"),
                   ("consensus-fast", "Consensus.Protocol"), ("consensus-fast", "ConsensusCandidate.Protocol"),
                   ("dep", "Dep.Basic"))


def fixture_c(module):
    return f"/* fixture only, not a protocol: {module} */\n".encode()


def file_entry(extracted, owner, module, text=None):
    source = extracted / "c" / owner / (module.replace(".", "/") + ".c")
    source.parent.mkdir(parents=True, exist_ok=True)
    source.write_bytes(fixture_c(module) if text is None else text)
    return {"module": module, "package": owner, "file": source.relative_to(extracted).as_posix(),
            "bytes": source.stat().st_size, "sha256": package.sha256_file(source)}


@pytest.fixture(autouse=True)
def trusted_checkout(tmp_path, monkeypatch):
    """What a package is compared with: here a small organizer checkout of the test's own, with the pins
    of its organizer modules and one dependency package."""
    root = tmp_path / "organizer-checkout"
    (root / "simulator").mkdir(parents=True)
    organizer = [m for owner, m in FIXTURE_MODULES if owner == "consensus-fast" and m != package.ROOT_MODULE
                 and not m.startswith("ConsensusCandidate")]
    (root / package.ORGANIZER_C).write_text(json.dumps({
        "schema_version": 1, "toolchain": package.TOOLCHAIN,
        "modules": {m: hashlib.sha256(fixture_c(m)).hexdigest() for m in organizer}}))
    (root / "lake-manifest.json").write_text(json.dumps({"packagesDir": ".lake/packages", "packages": [{"name": "dep"}]}))
    built = root / ".lake/packages/dep/.lake/build/ir/Dep"
    built.mkdir(parents=True)
    (built / "Basic.c").write_bytes(fixture_c("Dep.Basic"))
    monkeypatch.setattr(package, "TRUSTED", root)
    return root


def package_fixture(tmp_path):
    extracted = tmp_path / "extracted"
    manifest = {"format": 1, "closed": True, "missing_modules": [], "root_module": package.ROOT_MODULE, "root_package": "consensus-fast",
                "root_initializer": "initialize_consensus_x2dfast_ConsensusSim_Adapter",
                "entry_points": [{"symbol": x, "module": package.EXPORT_MODULES[x]} for x in sorted(package.EXPORTS)],
                "toolchain": {"lean_toolchain_file": "leanprover/lean4:v4.35.0"},
                "files": [file_entry(extracted, owner, module) for owner, module in FIXTURE_MODULES]}
    (extracted / "MANIFEST.json").write_text(json.dumps(manifest))
    provenance = {"schema_version": 1, "protocol": "ConsensusCandidate.protocol",
                  "submission_sha256": "a" * 64, "contract_sha256": "b" * 64}
    return extracted, provenance


def test_package_roundtrip_and_determinism(tmp_path):
    extracted, provenance = package_fixture(tmp_path)
    a, b = tmp_path / "a.tar", tmp_path / "b.tar"
    assert package.pack(extracted, a, provenance) == package.pack(extracted, b, provenance)
    m, p = package.unpack(a, tmp_path / "result", provenance)
    assert m["closed"] and p == provenance
    assert m["workspace"] == {"name": "project", "git": None}


@pytest.mark.parametrize("fault", ["binding", "hash", "export", "closure", "unlisted"])
def test_package_rejects_invalid_artifacts(tmp_path, fault):
    extracted, provenance = package_fixture(tmp_path)
    path = extracted / "MANIFEST.json"
    manifest = json.loads(path.read_text())
    if fault == "hash":
        manifest["files"][0]["sha256"] = "0" * 64
    elif fault == "export":
        manifest["entry_points"].pop()
    elif fault == "closure":
        manifest["closed"] = False
    path.write_text(json.dumps(manifest))
    archive = tmp_path / "protocol.tar"
    package.pack(extracted, archive, provenance)
    expected = {**provenance, "submission_sha256": "c" * 64} if fault == "binding" else provenance
    if fault == "unlisted":
        with tarfile.open(archive, "a") as tar:
            extra = tarfile.TarInfo("c/pkg/Unlisted.c")
            extra.size = 1
            tar.addfile(extra, io.BytesIO(b"x"))
    with pytest.raises(ValueError):
        package.unpack(archive, tmp_path / "result", expected)


def packed(tmp_path, change):
    """The fixture package after `change(extracted, manifest)`, as an archive."""
    extracted, provenance = package_fixture(tmp_path)
    path = extracted / "MANIFEST.json"
    manifest = json.loads(path.read_text())
    change(extracted, manifest)
    path.write_text(json.dumps(manifest))
    archive = tmp_path / "protocol.tar"
    package.pack(extracted, archive, provenance)
    return archive, provenance


def listed(manifest, module):
    return next(e for e in manifest["files"] if e["module"] == module)


def rewrite(extracted, manifest, module, text):
    """Change the C of a module and make the manifest agree, as a build that can write both would."""
    item = listed(manifest, module)
    (extracted / item["file"]).write_bytes(text)
    item["bytes"], item["sha256"] = len(text), hashlib.sha256(text).hexdigest()


ORIGIN_FAULTS = {
    # the C of an organizer module was changed where candidate modules are built
    "organizer_changed": (lambda e, m: rewrite(e, m, "ConsensusSim.Runtime", b"int sim_node_init;\n"), "differs from its pinned C"),
    "organizer_changed_2": (lambda e, m: rewrite(e, m, "Consensus.Protocol", b"int x;\n"), "differs from its pinned C"),
    "dependency_changed": (lambda e, m: rewrite(e, m, "Dep.Basic", b"int x;\n"), "differs from the organizer's copy"),
    "dependency_module_unknown": (lambda e, m: m["files"].append(file_entry(e, "dep", "Dep.Planted")), "differs from the organizer's copy"),
    "package_unknown": (lambda e, m: m["files"].append(file_entry(e, "evil", "Evil.Code")), "unknown package"),
    "root_package_module_unknown": (lambda e, m: m["files"].append(file_entry(e, "consensus-fast", "Planted")), "unexpected module"),
    # an organizer file under a name that is not checked
    "listed_as_candidate": (lambda e, m: listed(m, "ConsensusSim.Runtime").update(module="ConsensusCandidate.Runtime"), "does not belong"),
    "listed_in_another_package": (lambda e, m: listed(m, "Dep.Basic").update(package="consensus-fast"), "does not belong"),
    "module_twice": (lambda e, m: ((e / "c/dep/Dep/Basic2.c").write_bytes(fixture_c("Dep.Basic")),
                                   m["files"].append(dict(listed(m, "Dep.Basic"), file="c/dep/Dep/Basic2.c"))), "does not belong"),
    "no_module": (lambda e, m: listed(m, "Dep.Basic").pop("module"), "does not belong"),
    "no_runtime": (lambda e, m: (m["files"].remove(listed(m, "ConsensusSim.Runtime")),
                                 (e / "c/consensus-fast/ConsensusSim/Runtime.c").unlink()), "lacks the root or the runtime"),
}


@pytest.mark.parametrize("fault", sorted(ORIGIN_FAULTS))
def test_every_c_file_comes_from_where_its_module_comes(tmp_path, fault):
    """The extractor reads the closure and the workspace's C from a directory the candidate's build
    could write. Nothing of it is taken on trust except the candidate's own modules and the root."""
    change, reason = ORIGIN_FAULTS[fault]
    archive, provenance = packed(tmp_path, change)
    with pytest.raises(ValueError, match=reason):
        package.unpack(archive, tmp_path / "result", provenance)


def test_candidate_and_root_modules_are_the_ones_not_compared(tmp_path):
    def change(extracted, manifest):
        rewrite(extracted, manifest, "ConsensusCandidate.Protocol", b"/* any candidate */\n")
        rewrite(extracted, manifest, "ConsensusSim.Adapter", b"/* compiled after the candidate */\n")
        manifest["files"].append(file_entry(extracted, "consensus-fast", "ConsensusCandidate.Specs.More"))
    archive, provenance = packed(tmp_path, change)
    manifest, _ = package.unpack(archive, tmp_path / "result", provenance)
    assert len(manifest["files"]) == len(FIXTURE_MODULES) + 1


def test_a_package_is_compared_with_the_checkout_it_is_given(tmp_path, trusted_checkout):
    extracted, provenance = package_fixture(tmp_path)
    archive = tmp_path / "protocol.tar"
    package.pack(extracted, archive, provenance)
    package.unpack(archive, tmp_path / "ok", provenance, trusted_checkout)
    with pytest.raises(ValueError):  # the pins of this repository are not those of the fixture
        package.unpack(archive, tmp_path / "other", provenance, ROOT)


@pytest.mark.parametrize("fault", ["missing", "empty", "candidate_pinned", "root_pinned", "no_runtime", "bad_digest", "toolchain"])
def test_pins_must_name_organizer_modules_only(trusted_checkout, fault):
    path = trusted_checkout / package.ORGANIZER_C
    pins = json.loads(path.read_text())
    if fault == "missing":
        path.unlink()
    else:
        {"empty": lambda: pins.update(modules={}),
         "candidate_pinned": lambda: pins["modules"].update({"ConsensusCandidate.Protocol": "0" * 64}),
         "root_pinned": lambda: pins["modules"].update({package.ROOT_MODULE: "0" * 64}),
         "no_runtime": lambda: pins["modules"].pop(package.RUNTIME_MODULE),
         "bad_digest": lambda: pins["modules"].update({"Consensus.Protocol": "xyz"}),
         "toolchain": lambda: pins.update(toolchain="leanprover/lean4:v4.34.0")}[fault]()
        path.write_text(json.dumps(pins))
    with pytest.raises(ValueError, match="organizer C"):
        package.organizer_pins(trusted_checkout)


def test_committed_pins_cover_every_organizer_module():
    import inspect
    import pin_organizer_c
    pins = package.organizer_pins(ROOT)
    assert set(pins) == set(pin_organizer_c.organizer_modules(ROOT))
    assert {"Consensus", "Consensus.Protocol", "ConsensusSim.Parameters", "ConsensusSim.Runtime"} <= set(pins)
    assert package.ROOT_MODULE not in pins and not any(m.startswith("ConsensusCandidate") for m in pins)
    # a change of the pins is a change of the contract
    assert '"simulator/ORGANIZER_C.json"' in inspect.getsource(common.contract_digest)
    dependencies = package.dependency_directories(ROOT)
    assert "mathlib" in dependencies and "consensus-fast" not in dependencies


def entry(manifest, symbol):
    return next(e for e in manifest["entry_points"] if e["symbol"] == symbol)


@pytest.mark.parametrize("fault", [
    "binding_in_runtime",    # the binding of the candidate protocol outside the root module
    "handler_in_root",       # a handler in the module that is elaborated after candidate code
    "handler_in_candidate",  # a handler supplied by a candidate module
    "sampler_in_candidate",
    "duplicate_symbol",      # 17 entries, one export twice and another one missing
    "module_not_a_string"])
def test_every_export_must_come_from_its_own_module(tmp_path, fault):
    extracted, provenance = package_fixture(tmp_path)
    path = extracted / "MANIFEST.json"
    manifest = json.loads(path.read_text())
    if fault == "binding_in_runtime":
        entry(manifest, "sim_session_new")["module"] = package.RUNTIME_MODULE
    elif fault == "handler_in_root":
        entry(manifest, "sim_handle_msg")["module"] = package.ROOT_MODULE
    elif fault == "handler_in_candidate":
        entry(manifest, "sim_handle_msg")["module"] = "ConsensusCandidate.Protocol"
    elif fault == "sampler_in_candidate":
        entry(manifest, "sim_local_step")["module"] = "ConsensusCandidate.Specs.DasProtocol"
    elif fault == "duplicate_symbol":
        entry(manifest, "sim_send")["symbol"] = "sim_propose"
    else:
        entry(manifest, "sim_send")["module"] = None
    path.write_text(json.dumps(manifest))
    archive = tmp_path / "protocol.tar"
    package.pack(extracted, archive, provenance)
    with pytest.raises(ValueError, match="export"):
        package.unpack(archive, tmp_path / "result", provenance)


def test_only_the_binding_is_defined_after_candidate_code():
    assert package.EXPORT_MODULES["sim_session_new"] == package.ROOT_MODULE == "ConsensusSim.Adapter"
    others = {module for symbol, module in package.EXPORT_MODULES.items() if symbol != "sim_session_new"}
    assert others == {"ConsensusSim.Runtime"} and len(package.EXPORT_MODULES) == 17


def lean_imports(path):
    return [line.split()[1] for line in path.read_text().splitlines() if line.startswith("import ")]


def test_runtime_is_elaborated_without_candidate_code():
    """The sampler and the ABI wrappers must not see a name, instance or notation of the candidate."""
    adapter = ROOT / "simulator/adapter/ConsensusSim"
    seen, pending = set(), ["ConsensusSim.Runtime"]
    while pending:
        module = pending.pop()
        if module in seen or not module.startswith("ConsensusSim."):
            continue
        seen.add(module)
        pending.extend(lean_imports(adapter / (module.split(".", 1)[1] + ".lean")))
    assert seen == {"ConsensusSim.Runtime", "ConsensusSim.Parameters"}
    for module in seen:
        for imported in lean_imports(adapter / (module.split(".", 1)[1] + ".lean")):
            assert imported.split(".")[0] in {"Consensus", "ConsensusSim"}, imported


def test_root_module_holds_only_the_binding_command():
    source = (ROOT / "simulator/adapter/ConsensusSim/Adapter.lean").read_text()
    assert lean_imports(ROOT / "simulator/adapter/ConsensusSim/Adapter.lean") == ["ConsensusSim.Runtime", "ConsensusCandidate.Protocol"]
    # besides the imports and one doc comment, one command: no text of the organizer is parsed after candidate code
    body, _, rest = source.partition("/-!")
    comment, closed, code = rest.partition("-/")
    assert closed and "-/" not in comment and body.strip().splitlines() == ["import ConsensusSim.Runtime", "import ConsensusCandidate.Protocol"]
    assert code.strip() == "consensus_sim_bind_candidate_protocol"


@pytest.mark.parametrize("fault", ["traversal", "symlink", "duplicate", "absolute", "pax"])
def test_archive_rejects_unsafe_members(tmp_path, fault):
    archive = tmp_path / "bad.tar"
    with tarfile.open(archive, "w", format=tarfile.PAX_FORMAT) as tar:
        member = tarfile.TarInfo({"traversal": "../escape", "absolute": "/escape"}.get(fault, "MANIFEST.json"))
        member.size = 1
        if fault == "symlink":
            member.type, member.linkname = tarfile.SYMTYPE, "../escape"
        if fault == "pax":
            member.pax_headers = {"comment": "unexpected extension"}
        tar.addfile(member, io.BytesIO(b"x"))
        if fault == "duplicate":
            tar.addfile(member, io.BytesIO(b"x"))
    with pytest.raises((ValueError, json.JSONDecodeError)):
        package.unpack(archive, tmp_path / "result", {})
    assert not (tmp_path / "escape").exists()


def result(index=0, commit=100):
    return {"run": index, "n": 4, "f": 1, "q": 3, "w": 2, "t1": 90,
            "seeds": sim_eval.execution_seeds(20261111, index),
            "completed": True, "reason": "done", "agreement": True, "validity": True,
            "validity_honest": False, "external_validity": True, "compliant": False,
            "ledger_violations": [], "adversary": {"faulty": [3]},
            "nodes": [{"id": nid, "faulty": nid == 3, "crashed": False,
                         "proposed": 50, "commit": commit, "commit_vote": True,
                         "retained_bytes": 64} for nid in range(4)]}


def parameters():
    return {"initialization_ns": 10, "master_seed": 20261111, "resources": {"max_bytes_per_node": 128}}


def test_input_origin_and_exact_mean():
    scenario = {"id": "test", "f": 1, "seeds": [0, 1], "floor_ns": 60}
    mean, detail = sim_eval.aggregate([result(1, 101), result(0, 100)], scenario, parameters())
    assert mean.numerator == 221 and mean.denominator == 2
    assert detail["latencies_ns"] == [110, 111]  # no subtraction of t1, no rounded seconds
    assert detail["floor_ns"] == 60


@pytest.mark.parametrize("commit,accepted", [(50, True), (51, True), (49, False), (0, False)])
def test_execution_cannot_end_before_one_propagation_delay(commit, accepted):
    # initialization 10 + delta 50: no required node can commit before the first datagram arrives
    scenario = {"id": "test", "f": 1, "seeds": [0], "floor_ns": 60}
    record = result(0, commit)
    for party in record["nodes"]:
        party["proposed"] = 0
    if accepted:
        assert sim_eval.run_latency(record, scenario, parameters()) == commit + 10
    else:
        with pytest.raises(ValueError, match="one-hop latency floor"):
            sim_eval.run_latency(record, scenario, parameters())


def test_one_fast_execution_fails_the_scenario_even_if_the_mean_is_plausible():
    scenario = {"id": "test", "f": 1, "seeds": [0, 1], "floor_ns": 60}
    fast = result(1, 20)
    for party in fast["nodes"]:
        party["proposed"] = 0
    with pytest.raises(ValueError, match="one-hop latency floor"):
        sim_eval.aggregate([result(0, 1000), fast], scenario, parameters())


def test_a_scenario_without_a_floor_is_never_scored():
    with pytest.raises((KeyError, ValueError)):
        sim_eval.run_latency(result(), {"id": "test", "f": 1, "seeds": [0]}, parameters())
    with pytest.raises(ValueError):
        sim_eval.run_latency(result(), {"id": "test", "f": 1, "seeds": [0], "floor_ns": True}, parameters())


@pytest.mark.parametrize("flag,value,accepted", [
    # the engine's `validity` (the decided value is some node's input) is recorded, not required
    ("validity", False, True), ("validity", True, True), ("validity", None, False), ("validity", 1, False),
    ("external_validity", False, False), ("agreement", False, False), ("agreement", 1, False)])
def test_certificate_conditions_are_agreement_and_external_validity(flag, value, accepted):
    scenario = {"id": "test", "f": 1, "seeds": [0], "floor_ns": 60}
    record = result()
    record[flag] = value
    if accepted:
        assert sim_eval.run_latency(record, scenario, parameters()) == 110
    else:
        with pytest.raises(ValueError):
            sim_eval.run_latency(record, scenario, parameters())


def test_a_record_must_state_validity():
    record = result()
    del record["validity"]
    with pytest.raises(ValueError):
        sim_eval.run_latency(record, {"id": "test", "f": 1, "seeds": [0], "floor_ns": 60}, parameters())


# The simulator's wrapper and the upload gate each read a scenario's `delta` with a parser of
# their own, since neither may depend on the other. They must read every duration alike.
@pytest.fixture(params=["upload gate", "simulator"])
def duration_ns(request):
    return {"upload gate": common.duration_ns, "simulator": sim_eval.duration_ns}[request.param]


@pytest.mark.parametrize("text,value", [("50ms", 50_000_000), ("0", None), ("0ns", 0), ("10s", 10**10), ("40us", 40_000),
                                        ("7ns", 7), ("120s", 120 * 10**9)])
def test_durations_are_exact_integers(text, value, duration_ns):
    if value is None:
        with pytest.raises(ValueError):
            duration_ns(text)
    else:
        assert duration_ns(text) == value


@pytest.mark.parametrize("text", ["50", "50 ms", "50MS", "0.05s", "5e7ns", "+50ms", "-50ms", "050ms", "1min", "50ms ",
                                  "", None, 50, 50.0, True, "9999999999999999999s"])
def test_ambiguous_durations_are_rejected(text, duration_ns):
    with pytest.raises(ValueError):
        duration_ns(text)


@pytest.mark.parametrize("fault", ["unfinished", "crashed", "fault_set", "ledger", "vote", "bool",
                                   "missing", "duplicate", "extra", "agreement", "seed"])
def test_no_required_work_can_disappear(fault):
    records, scenario = [result()], {"id": "test", "f": 1, "seeds": [0], "floor_ns": 60}
    r = records[0]
    if fault == "unfinished":
        r["completed"] = False
    elif fault == "crashed":
        r["nodes"][0]["crashed"] = True
    elif fault == "fault_set":
        r["adversary"]["faulty"] = []
    elif fault == "ledger":
        r["ledger_violations"] = [0]
    elif fault == "vote":
        r["nodes"][0]["commit_vote"] = False
    elif fault == "bool":
        r["nodes"][0]["commit"] = True
    elif fault == "missing":
        records.clear()
    elif fault == "duplicate":
        records.append(result())
    elif fault == "extra":
        records.append(result(1))
    elif fault == "seed":
        r["seeds"][0] ^= 1
    else:
        r["agreement"] = False
    with pytest.raises(ValueError):
        sim_eval.aggregate(records, scenario, parameters())


@pytest.mark.parametrize("code", ["@[extern \"x\"] def f := 1", "axiom bad : False", "#eval pure ()",
                                  "unsafe def f := 1", "run_tac pure ()", "import Lean", "attribute [csimp] f"])
def test_executable_policy_blocks_substitution_and_execution(layout, code):
    (layout.candidate / "ConsensusCandidate/Protocol.lean").write_text(code)
    assert executable_policy.check(layout.candidate)


def test_policy_ignores_nested_comments_and_strings(layout):
    (layout.candidate / "ConsensusCandidate/Protocol.lean").write_text(
        'import Lean.Elab.Tactic.Omega\n/- extern /- run_tac -/ -/\ndef x := "unsafe"\n')
    assert executable_policy.check(layout.candidate) == []


def test_container_names_are_scoped_to_the_run(tmp_path):
    assert isolation.container_name(tmp_path / "a", "proof") != isolation.container_name(tmp_path / "b", "proof")
    with pytest.raises(ValueError):
        isolation.container_name(tmp_path, "not-a-stage")


@pytest.mark.parametrize("daemon_cpus", [None, 2])
def test_actual_isolation(tmp_path, monkeypatch, daemon_cpus):
    import os
    import subprocess
    original_run = subprocess.run
    if daemon_cpus is not None:
        def run(argv, **kwargs):
            if argv == ["docker", "info", "--format", "{{.NCPU}}"]:
                return subprocess.CompletedProcess(argv, 0, str(daemon_cpus), "")
            return original_run(argv, **kwargs)
        monkeypatch.setattr(isolation.subprocess, "run", run)
    if os.environ.get("RUN_DOCKER_TESTS") != "1":
        pytest.skip("set RUN_DOCKER_TESTS=1 after verifier/setup_tools.sh")
    source = tmp_path / "input"
    source.write_text("immutable")
    host_only = tmp_path / "host-only"
    host_only.write_text("private host sentinel")
    assert host_only.is_file()
    output = tmp_path / "output"
    output.mkdir()
    script = '''
import os, pathlib, resource, socket, sys
assert os.getuid() != 0
assert not pathlib.Path('/var/run/docker.sock').exists()
assert not pathlib.Path(sys.argv[1]).exists()
status=pathlib.Path('/proc/self/status').read_text()
assert 'NoNewPrivs:\\t1' in status and 'CapEff:\\t0000000000000000' in status
assert resource.getrlimit(resource.RLIMIT_FSIZE)[0] == 1073741824
for name in ['/input', '/etc/passwd']:
    try:
        open(name, 'a').write('forbidden')
    except OSError:
        pass
    else:
        raise AssertionError('writable trusted input')
s=socket.socket()
s.settimeout(1)
try:
    s.connect(('1.1.1.1', 443))
except OSError:
    pass
else:
    raise AssertionError('network available')
pathlib.Path('/output/passed').write_text('yes')
'''
    isolation.run(ROOT, tmp_path, "probe", ["python3", "-c", script, str(host_only)],
                  [(source, "/input", False), (output, "/output", True)],
                  tmp_path / "probe.log", timeout=20, cwd="/output")
    assert source.read_text() == "immutable"
    assert host_only.read_text() == "private host sentinel"
    assert (output / "passed").read_text() == "yes"


def test_random_streams_match_engine_record():
    assert sim_eval.execution_seeds(20261111, 0) == [
        8467050673320348892, 4954944206361318247, 8081547501426144247,
        11121248476510089685, 13614677677698468584, 14060673588423310434,
        14400956554608833498,
    ]


def test_work_budget_counts_total_output_and_ignores_links(tmp_path, monkeypatch):
    work = tmp_path / "work"
    work.mkdir()
    outside = tmp_path / "outside"
    outside.write_bytes(b"x" * 100)
    (work / "link").symlink_to(outside)
    monkeypatch.setattr(isolation, "MAX_WORK_BYTES", 10)
    isolation.check_work_budget(work, work / "missing.log")
    (work / "a").write_bytes(b"a" * 6)
    (work / "b").write_bytes(b"b" * 6)
    with pytest.raises(ValueError, match="output budget"):
        isolation.check_work_budget(work, work / "missing.log")


@pytest.mark.parametrize("text", ['{"x":1,"x":2}', '{"x":NaN}', '{"x":Infinity}'])
def test_package_metadata_rejects_ambiguous_json(text):
    with pytest.raises(ValueError):
        package.strict_json(text)


def test_pack_rejects_symlinked_source_directory(tmp_path):
    extracted, provenance = package_fixture(tmp_path)
    original = extracted / "c/consensus-fast/ConsensusSim"
    moved = tmp_path / "outside"
    original.rename(moved)
    original.symlink_to(moved, target_is_directory=True)
    with pytest.raises(ValueError, match="symlink"):
        package.pack(extracted, tmp_path / "bad.tar", provenance)


def test_container_timeout_removes_descendants(tmp_path):
    import os
    import subprocess
    if os.environ.get("RUN_DOCKER_TESTS") != "1":
        pytest.skip("set RUN_DOCKER_TESTS=1 after verifier/setup_tools.sh")
    with pytest.raises(subprocess.TimeoutExpired):
        isolation.run(ROOT, tmp_path, "probe", ["python3", "-c",
            "import subprocess,time; subprocess.Popen(['sleep','30']); time.sleep(30)"],
            [], tmp_path / "timeout.log", timeout=1, cwd="/tmp")
    result = subprocess.run(["docker", "inspect", isolation.container_name(tmp_path, "probe")],
                            capture_output=True)
    assert result.returncode != 0


@pytest.mark.parametrize("cpus, expected", [(1, 1), (2, 2), (8, 4)])
def test_isolation_caps_cpu_request_to_daemon_capacity(tmp_path, monkeypatch, cpus, expected):
    import subprocess
    def inspect(argv, **kwargs):
        assert argv == ["docker", "info", "--format", "{{.NCPU}}"]
        return subprocess.CompletedProcess(argv, 0, f"{cpus}\n", "")
    monkeypatch.setattr(isolation.subprocess, "run", inspect)
    monkeypatch.setattr(isolation.os, "getuid", lambda: 1000)
    monkeypatch.setattr(isolation, "image", lambda _: "sha256:" + "a" * 64)
    command = isolation.command(ROOT, tmp_path, "probe", ["true"], [], 10, "/tmp")
    assert f"--cpus={expected}" in command
    assert "--network=none" in command and "--cap-drop=ALL" in command


@pytest.mark.parametrize("value, status", [("0", 0), ("garbled", 0), ("2", 1)])
def test_isolation_fails_closed_when_daemon_capacity_is_unknown(tmp_path, monkeypatch, value, status):
    import subprocess
    monkeypatch.setattr(isolation.subprocess, "run", lambda argv, **kwargs:
                        subprocess.CompletedProcess(argv, status, value, ""))
    monkeypatch.setattr(isolation.os, "getuid", lambda: 1000)
    with pytest.raises(isolation.Unavailable, match="CPU capacity"):
        isolation.command(ROOT, tmp_path, "probe", ["true"], [], 10, "/tmp")


@pytest.mark.parametrize("code", [
    'def quote : Char := \'"\'\n@[implemented_by replacement] def original : Nat := 0',
    'def «a"b» := 0\n@[implemented_by replacement] def original : Nat := 0',
    '@[inherit_doc Lean.Elab.Command.elabCommand] elab "harmless" : command => pure ()',
    '@[inherit_doc Lean.Elab.Term.elabTerm] macro "harmless" : command => `(command| example : True := by trivial)',
    'set_option maxRecDepth 1000 in #check True',
    'set_option debug.skipKernelTC true',
    'import\n Lean',
    'def text := s!"{(by run_tac Lean.logInfo \'x\'; exact (1 : Nat))}"',
    'def text := s! /- comment -/ "interpolated {1}"',
])
def test_policy_rejects_lexical_bypasses_before_build(layout, monkeypatch, code):
    import verify
    (layout.candidate / "ConsensusCandidate/Protocol.lean").write_text(code)
    monkeypatch.setattr(verify, "build_project", lambda *args: pytest.fail("must reject before building"))
    report = verify.verify(layout.root, layout.candidate, layout.work)
    assert report["status"] == "policy_rejected"
    assert "protocol_artifact" not in report


@pytest.mark.parametrize("literal", ["'\"'", "'\\\"'", "'\\u0022'", "'\\x22'", "'\\n'", "'λ'"])
def test_character_literals_do_not_hide_following_code(literal):
    text = f"def c : Char := {literal}\n@[extern \"example\"] def f : Nat := 0\n"
    stripped = executable_policy.strip_lean(text)
    assert stripped.count("\n") == text.count("\n")
    assert "extern" in stripped
    assert executable_policy.FORBIDDEN.search(stripped)


def test_policy_accepts_inert_literals_and_multiline_allowed_imports(layout):
    code = '''import
 Lean.Elab.Tactic.Omega
/- extern /- run_tac -/ -/
def quote : Char := '"'
def escaped : Char := '\\u0022'
def «a"b» := 0
def x' := "unsafe"
def raw := r##"string with "quotes", \\ and extern"##
'''
    (layout.candidate / "ConsensusCandidate/Protocol.lean").write_text(code)
    assert executable_policy.check(layout.candidate) == []
    assert executable_policy.strip_lean(code).count("\n") == code.count("\n")


@pytest.mark.parametrize("code", ['def x := "unterminated', 'def x := r#"unterminated',
                                   'def «unterminated', '/- unterminated'])
def test_policy_rejects_unterminated_lexical_constructs(layout, code):
    (layout.candidate / "ConsensusCandidate/Protocol.lean").write_text(code)
    assert executable_policy.check(layout.candidate)


@pytest.mark.parametrize("limit, value", [("MAX_FILE_BYTES", 1), ("MAX_FILES", 2),
                                          ("MAX_BYTES", 10239), ("MAX_METADATA_BYTES", 1)])
def test_pack_checks_budgets_before_opening_archive(tmp_path, monkeypatch, limit, value):
    extracted, provenance = package_fixture(tmp_path)
    monkeypatch.setattr(package, limit, value)
    monkeypatch.setattr(package.tarfile, "open", lambda *args, **kwargs:
                        pytest.fail("oversized package must be rejected before archive I/O"))
    archive = tmp_path / "bad.tar"
    with pytest.raises(ValueError):
        package.pack(extracted, archive, provenance)
    assert not archive.exists() and not archive.with_suffix(".partial").exists()


@pytest.mark.parametrize("name", ["r", "other", "N.r", "N.«quoted».r", "℘r", "other'"])
def test_identifier_suffixes_are_not_literal_openers(name):
    code = name + (" " if name == "r" else "") + r'"\\\""' + "\n@[extern \"example\"] def f : Nat := 0\n"
    assert "extern" in executable_policy.strip_lean(code)


@pytest.mark.parametrize("name", ["dev/profile.json", "calibration.json", "calibration-extended.json",
                                  "calibration-upstream.json"])
def test_profile_configuration_runs_with_pinned_engine(tmp_path, name):
    """Exercise generated configs against the real parser/engine, without certifying toy."""
    import subprocess
    binary = ROOT / "simulator/src/build/sim"
    if not binary.is_file():
        pytest.skip("run bash simulator/setup.sh first")
    p = sim_eval.profile(ROOT / "profiles" / name)
    for scenario in p["scenarios"]:
        text = sim_eval.configuration(p, scenario)
        cfg = tmp_path / (scenario["id"] + ".cfg")
        cfg.write_text(text)
        # A short toy run checks every profile/config path. The toy needs every
        # node, so completion under faults is deliberately not asserted here.
        output = tmp_path / scenario["id"]
        subprocess.run([str(binary), "run", "--protocol_c", "toy", "--config", str(cfg),
                        "--runs", "1", "--max_runs", "1", "--seeds", "0", "--jobs", "1",
                        "--t_max", "300ms", "--out", str(output)],
                       check=True, capture_output=True, text=True, timeout=30)
        record = json.loads((output / "runs.jsonl").read_text())
        assert (record["n"], record["f"], record["q"], record["w"]) == (
            3 * scenario["f"] + 1, scenario["f"], 2 * scenario["f"] + 1, scenario["f"] + 1)
        assert len(record["adversary"]["faulty"]) == scenario["f"]


def test_dev_profile_applies_upstream_network_costs_to_every_scored_scenario():
    p = sim_eval.profile(ROOT / "profiles/dev/profile.json")
    for scenario in p["scenarios"]:
        cfg = dict(line.split(" = ", 1) for line in sim_eval.configuration(p, scenario).splitlines())
        assert cfg["committee"] == "enumerated"
        assert (cfg["header"], cfg["packet_header"], cfg["c_msg"], cfg["c_poll"]) == ("5", "66", "40us", "20us")
        assert not {"n", "quorum", "weak_quorum", "start_skew", "valid_votes", "vote_delay"} & cfg.keys()


def test_upstream_calibration_covers_all_fault_behaviors():
    p = sim_eval.profile(ROOT / "profiles/calibration-upstream.json")
    assert p["status"] == "calibration"
    assert len(p["scenarios"]) == 4 and sum(len(s["seeds"]) for s in p["scenarios"]) == 12
    assert {s["id"] for s in p["scenarios"]} == {
        "upstream-honest-behaving-n10", "upstream-crash-n10",
        "upstream-withhold-n10", "upstream-split-brain-n10"}
    for scenario in p["scenarios"]:
        cfg = dict(line.split(" = ", 1) for line in sim_eval.configuration(p, scenario).splitlines())
        assert cfg["f"] == "3" and cfg["committee"] == "enumerated"
        assert (cfg["header"], cfg["packet_header"], cfg["c_msg"], cfg["c_poll"]) == ("5", "66", "40us", "20us")


@pytest.mark.parametrize("line", ["committee = sampled", "quorum_samples = 200"])
def test_challenge_profile_rejects_sampled_committee(tmp_path, line):
    p = json.loads((ROOT / "profiles/calibration.json").read_text())
    p["scenarios"] = [p["scenarios"][0]]
    (tmp_path / "scenarios").mkdir()
    source = ROOT / "profiles" / p["scenarios"][0]["path"]
    (tmp_path / p["scenarios"][0]["path"]).write_text(source.read_text() + line + "\n")
    profile = tmp_path / "profile.json"
    profile.write_text(json.dumps(p))
    with pytest.raises(ValueError, match="configuration key"):
        sim_eval.profile(profile)


def test_every_scored_scenario_has_a_floor_of_one_propagation_delay():
    for name, scenarios in (("dev/profile.json", 4), ("calibration.json", 7), ("calibration-upstream.json", 4)):
        p = sim_eval.profile(ROOT / "profiles" / name)
        assert len(p["scenarios"]) == scenarios
        # 10 us of modeled initialization, then one 50 ms hop
        assert {scenario["floor_ns"] for scenario in p["scenarios"]} == {50_010_000}
        floor, floors = common.latency_floor_ns(ROOT / "profiles" / name)
        assert floor == 50_010_000 and floors == {scenario["id"]: 50_010_000 for scenario in p["scenarios"]}


def one_scenario_profile(tmp_path, change=None, scenario_text=None, base="dev/profile.json"):
    """The first scenario of a profile, with the original workload unless `change` sets another."""
    p = json.loads((ROOT / "profiles" / base).read_text())
    p["scenarios"] = [p["scenarios"][0]]
    if "behaviours" in p:
        p["behaviours"] = [b for b in p["behaviours"] if b["id"] == p["scenarios"][0]["behaviour"]]
    original_workload(p)  # the options under test are added by `change`
    (tmp_path / "scenarios").mkdir()
    source = (ROOT / "profiles" / base).parent / p["scenarios"][0]["path"]
    (tmp_path / p["scenarios"][0]["path"]).write_text(scenario_text(source.read_text()) if scenario_text else source.read_text())
    if change:
        change(p)
    profile = tmp_path / "profile.json"
    profile.write_text(json.dumps(p))
    return profile


@pytest.mark.parametrize("delta,expected", [("delta = 200ms", 200_010_000), ("delta = 1s", 1_000_010_000), ("delta=7us", 17_000)])
def test_the_floor_follows_the_scenario_delay(tmp_path, delta, expected):
    profile = one_scenario_profile(tmp_path, scenario_text=lambda text: text.replace("delta = 50ms", delta))
    assert sim_eval.profile(profile)["scenarios"][0]["floor_ns"] == expected
    assert common.latency_floor_ns(profile) == (expected, {"honest-behaving-n7": expected})


@pytest.mark.parametrize("delta", ["", "delta = 0.05s", "delta = 50", "delta = 50 ms"])
def test_a_scenario_must_state_its_delay_exactly(tmp_path, delta):
    profile = one_scenario_profile(tmp_path, scenario_text=lambda text: text.replace("delta = 50ms", delta))
    with pytest.raises(ValueError):
        sim_eval.profile(profile)
    with pytest.raises(ValueError):
        common.latency_floor_ns(profile)


def test_original_workload_is_the_default(tmp_path):
    p = sim_eval.profile(ROOT / "profiles/calibration.json")
    for scenario in p["scenarios"]:
        cfg = dict(line.split(" = ", 1) for line in sim_eval.configuration(p, scenario).splitlines())
        assert cfg["inputs"] == "distinct" and not {"private_votes", "private_spread"} & cfg.keys()


def private_votes(p):
    p.update(inputs="random", private_votes=25, private_spread="10s")


def original_workload(p):
    for key in ("inputs", "private_votes", "private_spread", "input_spread", "faulty_inputs"):
        p.pop(key, None)


def test_private_votes_reach_the_engine_configuration(tmp_path):
    p = sim_eval.profile(one_scenario_profile(tmp_path, private_votes))
    cfg = dict(line.split(" = ", 1) for line in sim_eval.configuration(p, p["scenarios"][0]).splitlines())
    assert (cfg["inputs"], cfg["private_votes"], cfg["private_spread"]) == ("random", "25", "10s")


@pytest.mark.parametrize("change", [
    lambda p: p.update(private_votes=25, private_spread="10s"),                          # patterned inputs give the votes away
    lambda p: p.update(inputs="distinct", private_votes=25, private_spread="10s"),
    lambda p: p.update(inputs="random", private_votes=25),                               # the spread must be explicit
    lambda p: p.update(inputs="random", private_votes=25, private_spread="10 s"),
    lambda p: p.update(inputs="random", private_votes=25, private_spread=10),
    lambda p: p.update(inputs="random", private_votes=25, private_spread="10s", input_size=7),
    lambda p: p.update(inputs="random", private_votes=1001, private_spread="10s"),
    lambda p: p.update(inputs="random", private_votes=-1, private_spread="10s"),
    lambda p: p.update(inputs="random", private_votes=True, private_spread="10s"),
    lambda p: p.update(inputs="random", private_votes="25", private_spread="10s"),
    lambda p: p.update(private_spread="10s"),                                            # a spread of nothing
    lambda p: p.update(inputs="same"),
    lambda p: p.update(inputs="zipf")])
def test_inconsistent_workload_options_are_rejected(tmp_path, change):
    with pytest.raises(ValueError):
        sim_eval.profile(one_scenario_profile(tmp_path, change))


def test_private_votes_run_with_pinned_engine(tmp_path):
    """The generated configuration is accepted by the real engine; the toy protocol is not certified."""
    import subprocess
    binary = ROOT / "simulator/src/build/sim"
    if not binary.is_file():
        pytest.skip("run bash simulator/setup.sh first")
    p = sim_eval.profile(one_scenario_profile(tmp_path, private_votes, base="calibration.json"))
    scenario = p["scenarios"][0]
    cfg = tmp_path / "private.cfg"
    cfg.write_text(sim_eval.configuration(p, scenario))
    output = tmp_path / "out"
    subprocess.run([str(binary), "run", "--protocol_c", "toy", "--config", str(cfg), "--runs", "1", "--max_runs", "1",
                    "--seeds", "0", "--jobs", "1", "--t_max", "300ms", "--out", str(output)],
                   check=True, capture_output=True, text=True, timeout=30)
    record = json.loads((output / "runs.jsonl").read_text())
    assert record["completed"] is True and record["agreement"] is True and record["external_validity"] is True
    honest = [party for party in record["nodes"] if not party["faulty"]]
    # 3 valid votes for the honest inputs and 25 private ones, one 10 us step each (the calibration cost), before the proposal
    assert {party["proposed"] for party in honest} == {28 * 10_000}
    assert {party["steps"]["input"] for party in honest} == {29}


def test_dev_profile_spreads_the_inputs_after_one_hop():
    """A node starts with its own input. The valid votes for the other inputs reach it after the
    time one value needs from one node to another: uplink, propagation, downlink."""
    p = sim_eval.profile(ROOT / "profiles/dev/profile.json")
    for scenario in p["scenarios"]:
        cfg = dict(line.split(" = ", 1) for line in sim_eval.configuration(p, scenario).splitlines())
        assert (cfg["bw_up"], cfg["bw_down"]) == ("100Mbit", "same")
        # one value as one datagram in one packet: the value and the two headers
        wire_bytes = int(cfg["input_size"]) + int(cfg["header"]) + int(cfg["packet_header"])
        transfer_ns = wire_bytes * 8 * 10  # at 100 Mbit/s a bit takes 10 ns
        one_hop = sim_eval.duration_ns(cfg["delta"]) + 2 * transfer_ns
        assert (wire_bytes, transfer_ns, one_hop) == (135, 10_800, 50_021_600)
        assert cfg["input_spread"] == f"{one_hop}ns"
        assert sim_eval.duration_ns(cfg["input_spread"]) <= sim_eval.duration_ns(cfg["private_spread"])
        # the input of a faulty node is valid at every node, like any other input
        assert cfg["faulty_inputs"] == "valid"


def test_input_spread_runs_with_pinned_engine(tmp_path):
    """The generated configuration is accepted by the real engine; the toy protocol is not certified."""
    import subprocess
    binary = ROOT / "simulator/src/build/sim"
    if not binary.is_file():
        pytest.skip("run bash simulator/setup.sh first")

    def change(p):
        private_votes(p)
        p["input_spread"] = "50ms"

    p = sim_eval.profile(one_scenario_profile(tmp_path, change, base="calibration.json"))
    scenario = p["scenarios"][0]
    cfg = tmp_path / "spread.cfg"
    cfg.write_text(sim_eval.configuration(p, scenario))
    assert "input_spread = 50000000ns\n" in cfg.read_text()
    output = tmp_path / "out"
    subprocess.run([str(binary), "run", "--protocol_c", "toy", "--config", str(cfg), "--runs", "1", "--max_runs", "1",
                    "--seeds", "0", "--jobs", "1", "--t_max", "300ms", "--trace", "true", "--out", str(output)],
                   check=True, capture_output=True, text=True, timeout=30)
    record = json.loads((output / "runs.jsonl").read_text())
    assert record["completed"] is True and record["agreement"] is True and record["external_validity"] is True
    honest = [party for party in record["nodes"] if not party["faulty"]]
    # at time zero a node handles the valid vote for its own input, one 10 us step, and then its proposal
    assert {party["proposed"] for party in honest} == {10_000}
    # as many inputs as without the spread: the proposal, 3 valid votes for honest inputs, 25 private votes
    assert {party["steps"]["input"] for party in honest} == {29}
    # in the trace, a node is given the vote for its own input at time zero; the votes for the two
    # other honest inputs and its 25 private votes at 50 ms; the private votes of the others at 10 s
    given = {}
    for line in next(output.glob("trace-*.jsonl")).read_text().splitlines():
        event = json.loads(line)
        if event["ev"] == "assigned" and event["class"] == "valid_vote":
            given.setdefault(event["node"], []).append(event["t0"])
    ids = {party["id"] for party in honest}
    late = [10_000_000_000] * 75
    assert len(ids) == 3 and len(given) == 4
    assert all(sorted(given[node]) == [0] + [50_000_000] * 27 + late for node in ids)
    # the faulty node holds no valid vote for its own input: the three honest inputs come at 50 ms
    assert all(sorted(given[node]) == [50_000_000] * 28 + late for node in set(given) - ids)


# ---- where candidate code runs, and what it runs ----

@pytest.mark.parametrize("name", ["dev/profile.json", "calibration.json", "calibration-extended.json",
                                  "calibration-upstream.json"])
def test_candidate_code_runs_in_confined_node_processes(name):
    p = sim_eval.profile(ROOT / "profiles" / name)
    for scenario in p["scenarios"]:
        cfg = dict(line.split(" = ", 1) for line in sim_eval.configuration(p, scenario).splitlines())
        assert cfg["isolation"] == sim_eval.ISOLATION == "confined"


def toy_run(tmp_path, name, magic, *options):
    """One execution of the engine's toy protocol in fault mode `magic`, with the configuration the
    challenge generates. The toy protocol is an uncertified native test fixture."""
    import os
    import subprocess
    binary = ROOT / "simulator/src/build/sim"
    if not binary.is_file():
        pytest.skip("run bash simulator/setup.sh first")
    # four nodes with distinct inputs: the fault modes of the toy protocol are written for them
    p = sim_eval.profile(ROOT / "profiles/calibration.json")
    cfg = tmp_path / (name + ".cfg")
    cfg.write_text(sim_eval.configuration(p, p["scenarios"][0]))
    output = tmp_path / name
    subprocess.run([str(binary), "run", "--protocol_c", "toy", "--config", str(cfg), "--asks_int_max", str(magic),
                    "--runs", "1", "--max_runs", "1", "--seeds", "0", "--jobs", "1", "--t_max", "1s",
                    *options, "--out", str(output)],
                   check=True, capture_output=True, text=True, timeout=60, env=os.environ.copy())
    assert "isolation        = " + (options[1] if options[:1] == ("--isolation",) else "confined") in (output / "scenario.cfg").read_text()
    return json.loads((output / "runs.jsonl").read_text())


def test_node_failure_preserves_the_execution_record(tmp_path):
    record = toy_run(tmp_path, "panic", 666001)  # node 0 exits as a Lean panic does
    assert record["reason"] == "protocol_failure" and "the protocol code of node 0 aborted" in record["detail"]
    # the engine outlived the node: the record holds the execution up to the failure
    assert record["events"] > 0 and len(record["nodes"]) == 4


def library_cache(tmp_path, names=("a" * 64,)):
    output = tmp_path / "simulation"
    for name in names:
        (output / "cache/lib" / name).mkdir(parents=True)
        (output / "cache/lib" / name / "libprotocol.so").write_bytes(b"library " + name.encode())
    return output


def test_the_compile_stage_leaves_exactly_one_library(tmp_path):
    output = library_cache(tmp_path)
    assert sim_eval.built_library(output) == output / "cache/lib" / ("a" * 64) / "libprotocol.so"


@pytest.mark.parametrize("fault", ["none", "no_cache", "two", "name", "linked_file", "linked_directory", "linked_cache", "extra_file"])
def test_an_ambiguous_library_cache_is_rejected(tmp_path, fault):
    output = library_cache(tmp_path, {"none": (), "two": ("a" * 64, "b" * 64), "name": ("libs",)}.get(fault, ("a" * 64,)))
    directory = output / "cache/lib" / ("a" * 64)
    if fault == "none":
        (output / "cache/lib").mkdir(parents=True)
    elif fault == "linked_file":
        (directory / "libprotocol.so").unlink()
        (directory / "libprotocol.so").symlink_to(tmp_path / "elsewhere.so")
        (tmp_path / "elsewhere.so").write_bytes(b"another library")
    elif fault == "linked_directory":
        directory.rename(tmp_path / "elsewhere")
        directory.symlink_to(tmp_path / "elsewhere", target_is_directory=True)
    elif fault == "linked_cache":
        (output / "cache").rename(tmp_path / "elsewhere")
        (output / "cache").symlink_to(tmp_path / "elsewhere", target_is_directory=True)
    elif fault == "extra_file":
        (directory / "libother.so").write_bytes(b"x")
    with pytest.raises(ValueError, match="library"):
        sim_eval.built_library(tmp_path / "missing" if fault == "no_cache" else output)


def staged_simulation(tmp_path, monkeypatch, during=None):
    """`evaluate.execute` with the containers replaced: compile leaves a library, every simulate stage
    writes three good records. `during(stage, output)` runs inside each stage."""
    binary = ROOT / "simulator/src/build/sim"
    marker = ROOT / ".cache/simulator-build.json"
    if not binary.is_file() or not marker.is_file() or json.loads(marker.read_text()).get("binary_sha256") != package.sha256_file(binary):
        pytest.skip("run bash simulator/setup.sh first")
    stages = []

    def run(root, work, stage, argv, mounts, log, timeout=0, cwd=""):
        output = next(source for source, destination, writable in mounts if destination == "/output")
        stages.append((stage, {destination: writable for source, destination, writable in mounts}))
        if stage == "compile":
            library_cache(tmp_path / "built")
            (output / "cache").mkdir(exist_ok=True)  # it exists when the store gave an object
            (tmp_path / "built/simulation/cache/lib").rename(output / "cache/lib")
        else:
            target = output / argv[argv.index("--out") + 1].rsplit("/", 1)[1]
            target.mkdir()
            (target / "runs.jsonl").write_text("".join(json.dumps(result(i, 60_000_000)) + "\n" for i in range(3)))
        if during:
            during(stage, output)

    monkeypatch.setattr(sim_eval.isolation, "run", run)
    monkeypatch.setattr(sim_eval.isolation, "image", lambda root: "sha256:" + "1" * 64)
    monkeypatch.setattr(sim_eval.isolation, "lean_prefix", lambda root: tmp_path)
    monkeypatch.setattr(sim_eval, "unpack", lambda artifact, destination, expected: ({}, {"isolation_image": "sha256:" + "1" * 64}))
    # a store of its own: the test neither reads nor fills the store of this checkout
    monkeypatch.setattr(sim_eval.object_cache, "store", lambda root: tmp_path / "store")
    artifact = tmp_path / "protocol.tar"
    artifact.write_bytes(b"not read: unpack is replaced")
    (tmp_path / "profile").mkdir()
    profile = one_scenario_profile(tmp_path / "profile", base="calibration.json")  # four nodes, as `result` records
    work = tmp_path / "work"
    work.mkdir()
    verification = {"contract_sha256": common.contract_digest(ROOT), "submission_sha256": "a" * 64}
    return lambda: sim_eval.execute(ROOT, verification, artifact, profile, work), stages


def test_simulation_runs_the_library_that_was_built(tmp_path, monkeypatch):
    execute, stages = staged_simulation(tmp_path, monkeypatch)
    report = execute()
    assert [stage for stage, _ in stages] == ["compile", "simulate"]
    # the compile stage fills the cache; a simulation stage can only read it
    assert stages[0][1]["/output"] is True and "/output/cache" not in stages[0][1]
    assert stages[1][1]["/output"] is True and stages[1][1]["/output/cache"] is False
    assert report["status"] == "completed" and report["isolation"] == "confined"
    assert report["library_sha256"] == hashlib.sha256(b"library " + b"a" * 64).hexdigest()
    assert report["latency_ns"] == 60_010_000 and report["latency_floor_ns"] == 50_010_000


def test_the_compile_stage_finds_the_pinned_objects_of_the_store(tmp_path, monkeypatch):
    key, digest = next(iter(sim_eval.object_cache.pinned(ROOT).items()))
    found = []

    def during(stage, output):
        if stage == "compile":
            found.append(sorted(path.relative_to(output).as_posix() for path in (output / "cache/obj").rglob("*.o")))
            # the engine compiles one object of its own, and one that is pinned but differs from its pin
            (output / "cache/obj/ff").mkdir()
            (output / "cache/obj/ff" / ("f" * 64 + ".o")).write_bytes(b"an object of the submission")

    execute, _ = staged_simulation(tmp_path, monkeypatch, during)
    # Any bytes will do for the test: the pin is replaced by their digest.
    pins = {key: hashlib.sha256(b"pinned object").hexdigest(), "e" * 64: hashlib.sha256(b"absent").hexdigest()}
    monkeypatch.setattr(sim_eval.object_cache, "pinned", lambda root: pins)
    (tmp_path / "store").mkdir()
    (tmp_path / "store" / (key + ".o")).write_bytes(b"pinned object")
    (tmp_path / "store" / ("e" * 64 + ".o")).write_bytes(b"not what is pinned")
    report = execute()
    assert found == [[f"cache/obj/{key[:2]}/{key}.o"]]
    # schema 1 reports no store counts; the object of the submission did not reach the store
    assert "object_store" not in report
    assert sorted(path.name for path in (tmp_path / "store").iterdir()) == sorted([key + ".o", "e" * 64 + ".o"])
    assert (tmp_path / "store" / ("e" * 64 + ".o")).read_bytes() == b"not what is pinned"


@pytest.mark.parametrize("change", ["rewritten", "replaced", "second"])
def test_a_library_that_changes_after_the_build_ends_the_evaluation(tmp_path, monkeypatch, change):
    def during(stage, output):
        directory = output / "cache/lib" / ("a" * 64)
        if stage != "simulate":
            return
        if change == "rewritten":
            (directory / "libprotocol.so").write_bytes(b"another library")
        elif change == "replaced":
            directory.rename(output / "cache/lib" / ("c" * 64))
        else:
            (output / "cache/lib" / ("b" * 64)).mkdir()
            (output / "cache/lib" / ("b" * 64) / "libprotocol.so").write_bytes(b"x")
    execute, _ = staged_simulation(tmp_path, monkeypatch, during)
    with pytest.raises(ValueError, match="library"):
        execute()


@pytest.mark.parametrize("fault", ["candidate_changed", "binding_changed", "missing", "extra"])
def test_replay_package_inventory_binds_complete_candidate_and_binding_set(tmp_path, fault):
    """The host receipt survives all the way to unpack, independently of manifest edits."""
    extracted, provenance = package_fixture(tmp_path)
    path = extracted / "MANIFEST.json"
    manifest = json.loads(path.read_text())
    inventory = {item["module"]: {key: item[key] for key in ("package", "file", "sha256")}
                 for item in manifest["files"]}
    provenance["module_inventory"] = inventory
    expected = {**provenance, "module_inventory_sha256": hashlib.sha256(
        json.dumps(inventory, sort_keys=True, separators=(",", ":")).encode()).hexdigest()}
    if fault == "candidate_changed":
        rewrite(extracted, manifest, "ConsensusCandidate.Protocol", b"/* harmless changed candidate */\n")
    elif fault == "binding_changed":
        rewrite(extracted, manifest, "ConsensusSim.Adapter", b"/* harmless changed binding */\n")
    elif fault == "missing":
        item = listed(manifest, "ConsensusCandidate.Protocol")
        manifest["files"].remove(item)
        (extracted / item["file"]).unlink()
    else:
        manifest["files"].append(file_entry(extracted, "consensus-fast", "ConsensusCandidate.Extra"))
    # Even rewriting both package-local manifests cannot change the host receipt.
    provenance["module_inventory"] = {
        item["module"]: {key: item[key] for key in ("package", "file", "sha256")}
        for item in manifest["files"]}
    path.write_text(json.dumps(manifest))
    archive = tmp_path / "protocol.tar"
    package.pack(extracted, archive, provenance)
    with pytest.raises(ValueError, match="module inventory differs from verification"):
        package.unpack(archive, tmp_path / "result", expected)


@pytest.mark.parametrize("fault", [None, "old-candidate", "root", "method"])
def test_reconstructed_package_binds_fresh_root_and_excludes_old_candidate_c(tmp_path, fault):
    extracted, provenance = package_fixture(tmp_path)
    path = extracted / "MANIFEST.json"
    manifest = json.loads(path.read_text())
    if fault != "old-candidate":
        old = listed(manifest, "ConsensusCandidate.Protocol")
        (extracted / old["file"]).unlink()
        manifest["files"].remove(old)
    provenance.update(extraction_method="replayed-kernel-codegen",
                      regenerated_root_sha256=listed(manifest, package.ROOT_MODULE)["sha256"])
    if fault == "root":
        rewrite(extracted, manifest, package.ROOT_MODULE, b"/* benign changed root */")
    path.write_text(json.dumps(manifest))
    archive = tmp_path / "protocol.tar"
    package.pack(extracted, archive, provenance)
    expected = {**provenance, "extraction_method": "different"} if fault == "method" else provenance
    if fault:
        with pytest.raises(ValueError):
            package.unpack(archive, tmp_path / "checked", expected)
    else:
        package.unpack(archive, tmp_path / "checked", expected)


def test_locally_built_cache_c_is_not_a_pinned_dependency(tmp_path, trusted_checkout):
    manifest_path = trusted_checkout / "lake-manifest.json"
    manifest = json.loads(manifest_path.read_text())
    manifest["packages"].append({"name": "mathlib"})
    manifest_path.write_text(json.dumps(manifest))
    source = trusted_checkout / ".lake/packages/mathlib/.lake/build/ir/Cache/Lean.c"
    source.parent.mkdir(parents=True)
    source.write_bytes(fixture_c("Cache.Lean"))
    archive, provenance = packed(tmp_path, lambda e, m:
        m["files"].append(file_entry(e, "mathlib", "Cache.Lean")))
    # The package bytes match the host copy exactly. That copy is outside the
    # dependency digest, so matching it must still fail origin validation.
    with pytest.raises(ValueError, match="outside the pinned artifact scope"):
        package.unpack(archive, tmp_path / "result", provenance)


def test_trusted_import_scope_is_bound_to_external_verification(tmp_path):
    extracted, provenance = package_fixture(tmp_path)
    provenance["trusted_modules_sha256"] = "c" * 64
    archive = tmp_path / "protocol.tar"
    package.pack(extracted, archive, provenance)
    expected = {**provenance, "trusted_modules_sha256": "d" * 64}
    with pytest.raises(ValueError, match="trusted module scope differs"):
        package.unpack(archive, tmp_path / "result", expected)
