"""Profiles of schema 2: decoys, weights, seeds from the grading key."""
from fractions import Fraction
import copy
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

import pytest

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "scripts"), str(ROOT / "verifier"), str(ROOT / "simulator")]
import common
import evaluate as sim_eval

KEY = "k" * 40
PAIRS = [[a, b] for a in range(7) for b in range(a + 1, 7)]
# what one node asked of the functionality in one execution: 11 requests
REQUESTS = {"activate": 4, "deal": 1, "reconstruct": 2, "call_eval": 4, "crh_eval": 0}


def base_profile():
    return {
        "schema_version": 2, "id": "test-v3", "status": "ready",
        "score": dict(sim_eval.SCORE_V2), "workload": "one_shot", "fault_model": "exact_f",
        "input_origin_ns": 0, "initialization_ns": 10000, "input_size": 512, "master_seed": 7,
        "asks_int_max": 4294967296, "unfinished_runs": "reject",
        "inputs": "random", "private_votes": 25, "private_spread": "10s",
        "resources": {"accounting": "delivered_wire_bytes", "max_bytes_per_node": 268435456},
        "costs": {"c_msg": "40us", "c_poll": "20us", "c_out": "0", "c_prim": "hash=0.5us",
                  "asks_share_bytes": "64", "asks_deal_rounds": "3", "asks_recon_bytes": "64"},
        "behaviours": [{"id": "honest-behaving", "weight": 40}, {"id": "crash", "weight": 20}],
        "memoize": ["lp_pkg_committee"],
        "scenarios": [
            {"id": "honest-behaving-n7", "behaviour": "honest-behaving", "weight": 1, "f": 2,
             "path": "scenarios/honest-behaving.cfg", "decoys": PAIRS},
            {"id": "crash-n7", "behaviour": "crash", "weight": 1, "f": 2,
             "path": "scenarios/crash.cfg", "decoys": [[0, 1], [2, 3], [4, 5], [0, 6]]},
        ],
    }


def write(tmp_path, data):
    (tmp_path / "scenarios").mkdir(exist_ok=True)
    (tmp_path / "scenarios/honest-behaving.cfg").write_text("delta = 50ms\nbyzantine = crash\ncrash_at = 121s\n")
    (tmp_path / "scenarios/crash.cfg").write_text("delta = 50ms\nbyzantine = crash\ncrash_at = 0\n")
    path = tmp_path / "profile.json"
    path.write_text(json.dumps(data))
    return path


def loaded(tmp_path, data=None):
    return sim_eval.profile(write(tmp_path, data or base_profile()))


def record(scenario, index, commit, seed, faulty=None):
    faulty = scenario["decoys"][index] if faulty is None else faulty
    return {"run": index, "n": 7, "f": 2, "q": 5, "w": 3,
            "seeds": sim_eval.execution_seeds(seed, index, True),
            "completed": True, "reason": "done", "agreement": True, "validity": True,
            "external_validity": True, "ledger_violations": [], "adversary": {"faulty": faulty},
            "nodes": [{"id": nid, "faulty": nid in faulty, "crashed": False, "proposed": 0,
                       "commit": commit, "commit_vote": True, "retained_bytes": 64,
                       "func_requests": dict(REQUESTS)} for nid in range(7)]}


def test_a_decoy_profile_loads_and_every_decoy_is_an_execution(tmp_path):
    p = loaded(tmp_path)
    assert [scenario["seeds"] for scenario in p["scenarios"]] == [list(range(21)), [0, 1, 2, 3]]
    assert all(scenario["floor_ns"] == 50_010_000 for scenario in p["scenarios"])


@pytest.mark.parametrize("change", [
    lambda d: d["scenarios"][1]["decoys"].append([0, 1]),            # the same set twice
    lambda d: d["scenarios"][1]["decoys"].__setitem__(0, [1, 0]),    # not in increasing order
    lambda d: d["scenarios"][1]["decoys"].__setitem__(0, [0, 0]),    # one node twice
    lambda d: d["scenarios"][1]["decoys"].__setitem__(0, [0]),       # fewer than f nodes
    lambda d: d["scenarios"][1]["decoys"].__setitem__(0, [0, 7]),    # a node that does not exist
    lambda d: d["scenarios"][1].__setitem__("decoys", []),
    lambda d: d["scenarios"][1].__setitem__("seeds", [0, 1, 2, 3]),  # execution indices are not chosen
    lambda d: d["scenarios"][1].__setitem__("behaviour", "spike"),   # a behaviour without a weight
    lambda d: d["scenarios"][1].__setitem__("weight", 0),
    lambda d: d["scenarios"].pop(1),                                 # a weighted behaviour without scenario
    lambda d: d["behaviours"].append({"id": "crash", "weight": 1}),
    lambda d: d["behaviours"][0].__setitem__("weight", 0),
    lambda d: d.__setitem__("memoize", ["a;rm -rf /"]),
    lambda d: d.__setitem__("memoize", ["x", "x"]),
    lambda d: d.__setitem__("scenario_timeout_s", 10),
    lambda d: d["score"].__setitem__("aggregation", "equal_scenario_mean"),
    lambda d: d.__setitem__("id", "Not An Id"),
])
def test_malformed_decoy_profiles_are_rejected(tmp_path, change):
    data = base_profile()
    change(data)
    with pytest.raises(ValueError):
        loaded(tmp_path, data)


@pytest.mark.parametrize("key", ["behaviours", "memoize", "scenario_timeout_s"])
def test_schema_one_does_not_take_the_new_keys(tmp_path, key):
    data = base_profile()
    data.update(schema_version=1, score=dict(sim_eval.SCORE_V1))
    for scenario in data["scenarios"]:
        del scenario["behaviour"], scenario["weight"], scenario["decoys"]
        scenario["seeds"] = [0]
    kept = data[key] if key in data else 600
    for name in ("behaviours", "memoize", "scenario_timeout_s"):
        data.pop(name, None)
    assert sim_eval.profile(write(tmp_path, copy.deepcopy(data)))["schema_version"] == 1
    data[key] = kept
    with pytest.raises(ValueError):
        sim_eval.profile(write(tmp_path, data))


def test_seeds_come_from_the_key_and_differ_by_scenario(tmp_path):
    p = loaded(tmp_path)
    first, second = p["scenarios"]
    public = [sim_eval.scenario_seed(p, s, None) for s in (first, second)]
    secret = [sim_eval.scenario_seed(p, s, KEY.encode()) for s in (first, second)]
    other = [sim_eval.scenario_seed(p, s, ("j" * 40).encode()) for s in (first, second)]
    assert len(set(public + secret + other)) == 6
    assert all(0 <= seed < 2**64 for seed in public + secret + other)
    # the public seed is a function of the profile alone, and not the master seed itself
    assert public[0] == sim_eval.scenario_seed(p, first, None) != p["master_seed"]
    # another profile id gives other seeds under the same key
    q = dict(p, id="test-v4")
    assert sim_eval.scenario_seed(q, first, KEY.encode()) != secret[0]


def test_schema_one_keeps_its_master_seed():
    assert sim_eval.scenario_seed({"schema_version": 1, "master_seed": 20261111}, {"id": "x"}, None) == 20261111


def test_the_grading_key_is_read_from_the_environment(monkeypatch):
    monkeypatch.delenv(sim_eval.SEED_KEY_ENV, raising=False)
    assert sim_eval.seed_key() is None
    monkeypatch.setenv(sim_eval.SEED_KEY_ENV, KEY)
    assert sim_eval.seed_key() == KEY.encode()
    for bad in ("short", " " + KEY, KEY + "\n", "é" * 40):
        monkeypatch.setenv(sim_eval.SEED_KEY_ENV, bad)
        with pytest.raises(ValueError):
            sim_eval.seed_key()


def test_stream_seeds_of_the_one_way_derivation():
    expected = [int.from_bytes(hashlib.sha256(b"sim-stream-v2" + (1).to_bytes(8, "big") + (2).to_bytes(8, "big")
                                              + stream.to_bytes(8, "big")).digest()[:8], "big") for stream in range(7)]
    assert sim_eval.execution_seeds(1, 2, True) == expected
    assert sim_eval.execution_seeds(1, 2, True)[3] == 5159990962769357666
    assert sim_eval.execution_seeds(1, 2) != expected


def test_configuration_places_the_faulty_nodes_of_every_decoy(tmp_path):
    p = loaded(tmp_path)
    text = sim_eval.configuration(p, p["scenarios"][1], 99)
    lines = dict(line.split(" = ", 1) for line in text.splitlines())
    assert lines["faulty_set"] == "runs=0|1;2|3;4|5;0|6"
    assert lines["seed"] == "99" and lines["seed_derivation"] == "one_way"
    assert lines["runs"] == lines["max_runs"] == "4" and lines["seeds"] == "0,1,2,3"
    assert lines["memoize"] == "lp_pkg_committee"
    assert lines["inputs"] == "random" and lines["private_votes"] == "25"


def test_a_scenario_counts_its_worst_decoy(tmp_path):
    p = loaded(tmp_path)
    scenario = p["scenarios"][1]
    records = [record(scenario, k, commit, 5) for k, commit in enumerate([60_000_000, 90_000_000, 70_000_000, 65_000_000])]
    worst, detail = sim_eval.aggregate(records, scenario, p, 5)
    assert worst == 90_010_000 and detail["worst_ns"] == 90_010_000
    assert detail["latencies_ns"] == [60_010_000, 90_010_000, 70_010_000, 65_010_000]
    assert "seeds" not in json.dumps(detail)


def test_an_execution_must_use_the_faulty_set_of_its_decoy(tmp_path):
    p = loaded(tmp_path)
    scenario = p["scenarios"][1]
    records = [record(scenario, k, 60_000_000, 5) for k in range(4)]
    records[2] = record(scenario, 2, 60_000_000, 5, faulty=[0, 1])
    with pytest.raises(ValueError, match="different faulty set"):
        sim_eval.aggregate(records, scenario, p, 5)


def test_an_execution_must_use_the_seed_of_its_scenario(tmp_path):
    p = loaded(tmp_path)
    scenario = p["scenarios"][1]
    records = [record(scenario, k, 60_000_000, 6) for k in range(4)]
    with pytest.raises(ValueError, match="different random streams"):
        sim_eval.aggregate(records, scenario, p, 5)
    with pytest.raises(ValueError, match="missing or unexpected"):
        sim_eval.aggregate(records[:3], scenario, p, 6)


def test_behaviours_are_weighted_after_their_scenarios():
    p = {"behaviours": [{"id": "a", "weight": 40}, {"id": "b", "weight": 20}, {"id": "c", "weight": 20}, {"id": "d", "weight": 20}],
         "scenarios": [{"behaviour": "a", "weight": 1}, {"behaviour": "a", "weight": 3}, {"behaviour": "b", "weight": 1},
                       {"behaviour": "c", "weight": 1}, {"behaviour": "d", "weight": 1}]}
    value, rows = sim_eval.weighted(p, [Fraction(v) for v in (100, 200, 300, 400, 501)])
    # a = (100 + 3 * 200) / 4 = 175; score = (40 * 175 + 20 * 300 + 20 * 400 + 20 * 501) / 100
    assert value == Fraction(40 * 175 + 20 * 300 + 20 * 400 + 20 * 501, 100)
    assert [(row["id"], Fraction(row["numerator"], row["denominator"])) for row in rows] == [
        ("a", 175), ("b", 300), ("c", 400), ("d", 501)]


def test_scrub_removes_the_seeds_and_nothing_else(tmp_path):
    cfg, runs = tmp_path / "x.cfg", tmp_path / "runs.jsonl"
    cfg.write_text("delta = 50ms\nseed = 123\nseeds = 0,1\nseed_derivation = one_way\n")
    runs.write_text(json.dumps({"run": 0, "seeds": [1, 2], "commit": 5}) + "\n" + json.dumps({"run": 1, "seeds": [3]}) + "\n")
    sim_eval.scrub([cfg, runs, tmp_path / "absent.cfg"])
    assert cfg.read_text() == "delta = 50ms\nseeds = 0,1\nseed_derivation = one_way\n"
    assert [json.loads(line) for line in runs.read_text().splitlines()] == [{"run": 0, "commit": 5}, {"run": 1}]


def test_scrub_removes_the_seed_line_as_the_engine_writes_it(tmp_path):
    """The engine's copy of a configuration pads its keys (cfg_save)."""
    copy = tmp_path / "scenario.cfg"
    copy.write_text("delta            = 50ms\nseed             = 7501238509076191793\nseed_derivation  = one_way\n")
    sim_eval.scrub([copy])
    assert copy.read_text() == "delta            = 50ms\nseed_derivation  = one_way\n"


def test_scrub_removes_a_file_it_cannot_clean_and_follows_no_link(tmp_path, monkeypatch):
    binary, large, target, link = (tmp_path / name for name in ("runs.jsonl", "large.cfg", "target.cfg", "link.cfg"))
    binary.write_bytes(b'{"run": 0, "seeds": [1]}\n\xff\xfe not text\n')
    large.write_text("seed = 123\n" + "# padding\n" * 20)
    target.write_text("seed = 123\n")
    os.symlink(target, link)
    monkeypatch.setattr(sim_eval, "MAX_RESULT_BYTES", 64)
    sim_eval.scrub([binary, large, link])
    assert not binary.exists() and not large.exists()
    assert link.is_symlink() and target.read_text() == "seed = 123\n"


def keyed_run(tmp_path, monkeypatch, during=None):
    """`evaluate.execute` on the decoy profile, with a stand-in for the engine in place of the containers.

    The compile stage leaves a library. A simulation stage reads the seed from the configuration it is
    given, keeps a copy of the configuration and writes one record per decoy, as the engine does.
    `during(stage, scenario id, work)` runs inside every stage. Returns the call, the work directory and
    every seed of the run under KEY.
    """
    binary, marker = ROOT / "simulator/src/build/sim", ROOT / ".cache/simulator-build.json"
    if not binary.is_file() or not marker.is_file() or json.loads(marker.read_text()).get("binary_sha256") != sim_eval.sha256_file(binary):
        pytest.skip("run bash simulator/setup.sh first")
    (tmp_path / "profile").mkdir()
    data = base_profile()
    path = write(tmp_path / "profile", data)
    work = tmp_path / "work"
    work.mkdir()

    def run(root, work_, stage, argv, mounts, log, timeout=0, cwd=""):
        host = {destination: source for source, destination, writable in mounts}
        sid = None
        if stage == "compile":
            library = host["/output"] / "cache/lib" / ("a" * 64)
            library.mkdir(parents=True)
            (library / "libprotocol.so").write_bytes(b"library")
        else:
            sid = argv[argv.index("--out") + 1].rsplit("/", 1)[1]
            text = (host["/scenarios"] / (sid + ".cfg")).read_text()
            seed = int(dict(line.split(" = ", 1) for line in text.splitlines())["seed"])
            scenario = next(item for item in data["scenarios"] if item["id"] == sid)
            (host["/output"] / sid).mkdir()
            # the engine's copy has padded keys: `seed             = 123`
            (host["/output"] / sid / "scenario.cfg").write_text("".join(
                "{:<16} = {}\n".format(*line.split(" = ", 1)) for line in text.splitlines()))
            (host["/output"] / sid / "runs.jsonl").write_text("".join(
                json.dumps(record(scenario, k, 60_000_000, seed)) + "\n" for k in range(len(scenario["decoys"]))))
        if during:
            during(stage, sid, work)

    monkeypatch.setattr(sim_eval.isolation, "run", run)
    monkeypatch.setattr(sim_eval.isolation, "image", lambda root: "sha256:" + "1" * 64)
    monkeypatch.setattr(sim_eval.isolation, "lean_prefix", lambda root: tmp_path)
    monkeypatch.setattr(sim_eval, "unpack", lambda artifact, destination, expected: ({}, {"isolation_image": "sha256:" + "1" * 64}))
    monkeypatch.setattr(sim_eval.object_cache, "store", lambda root: tmp_path / "store")
    artifact = tmp_path / "protocol.tar"
    artifact.write_bytes(b"not read: unpack is replaced")
    verification = {"contract_sha256": common.contract_digest(ROOT), "submission_sha256": "a" * 64}
    p = sim_eval.profile(path)
    seeds = []
    for scenario in p["scenarios"]:
        seed = sim_eval.scenario_seed(p, scenario, KEY.encode())
        seeds += [seed] + [s for k in scenario["seeds"] for s in sim_eval.execution_seeds(seed, k, True)]
    return (lambda: sim_eval.execute(ROOT, verification, artifact, path, work)), work, seeds


def holding_a_seed(work, seeds):
    """The files below a work directory that hold a seed: as a number in text, as the eight bytes the
    engine writes, as a `seed` line or as the `seeds` of a record."""
    found = []
    for path in sorted(work.rglob("*")):
        if path.is_symlink() or not path.is_file():
            continue
        content = path.read_bytes()
        if (b'"seeds"' in content or re.search(rb"^seed *=", content, re.M)
                or any(str(seed).encode() in content or seed.to_bytes(8, "little") in content for seed in seeds)):
            found.append(path.relative_to(work).as_posix())
    return found


def test_a_run_with_the_key_reports_a_commitment_and_leaves_no_seed(tmp_path, monkeypatch):
    monkeypatch.setenv(sim_eval.SEED_KEY_ENV, KEY)
    execute, work, seeds = keyed_run(tmp_path, monkeypatch)
    report = execute()
    assert report["status"] == "completed" and report["seeds"] == "secret"
    assert report["seed_commitment"] == hashlib.sha256(b"consensus-seed-key-commitment\0" + KEY.encode()).hexdigest()
    assert KEY not in json.dumps(report) and not any(str(seed) in json.dumps(report) for seed in seeds)
    assert holding_a_seed(work, seeds) == []
    # what stays is the configuration without its seed and the records without theirs
    kept = (work / "scenario-configs/crash-n7.cfg").read_text()
    assert "faulty_set = " in kept and "seed_derivation = one_way" in kept
    records = [json.loads(line) for line in (work / "simulation/crash-n7/runs.jsonl").read_text().splitlines()]
    assert [r["run"] for r in records] == [0, 1, 2, 3] and all(len(r["nodes"]) == 7 for r in records)
    assert report["object_store"] == {"restored": 0, "compiled": 0, "saved": 0}


def test_the_report_counts_what_was_restored_compiled_and_saved(tmp_path, monkeypatch):
    monkeypatch.delenv(sim_eval.SEED_KEY_ENV, raising=False)
    sha = lambda data: hashlib.sha256(data).hexdigest()
    # four pinned objects: the store holds two, the build makes one as pinned and one differently
    held, also, made, differs = "1" * 64, "4" * 64, "2" * 64, "3" * 64
    pins = {held: sha(b"held"), also: sha(b"also held"), made: sha(b"made"), differs: sha(b"as pinned")}

    def during(stage, sid, work):
        if stage == "compile":
            objects = work / "simulation/cache/obj"
            assert sorted(path.name for path in objects.rglob("*.o")) == [held + ".o", also + ".o"]
            for key, data in ((made, b"made"), (differs, b"what this compiler made"), ("f" * 64, b"of the submission")):
                (objects / key[:2]).mkdir(exist_ok=True)
                (objects / key[:2] / (key + ".o")).write_bytes(data)

    execute, work, _ = keyed_run(tmp_path, monkeypatch, during)
    monkeypatch.setattr(sim_eval.object_cache, "pinned", lambda root: pins)
    (tmp_path / "store").mkdir()
    (tmp_path / "store" / (held + ".o")).write_bytes(b"held")
    (tmp_path / "store" / (also + ".o")).write_bytes(b"also held")
    assert execute()["object_store"] == {"restored": 2, "compiled": 3, "saved": 1}
    assert ({path.name: path.read_bytes() for path in (tmp_path / "store").iterdir()}
            == {held + ".o": b"held", also + ".o": b"also held", made + ".o": b"made"})


def test_a_run_without_the_key_keeps_its_public_seeds(tmp_path, monkeypatch):
    monkeypatch.delenv(sim_eval.SEED_KEY_ENV, raising=False)
    execute, work, seeds = keyed_run(tmp_path, monkeypatch)
    report = execute()
    assert report["seeds"] == "public" and "seed_commitment" not in report
    # a development run can be repeated from what it leaves
    assert "scenario-configs/crash-n7.cfg" in holding_a_seed(work, seeds)
    assert "simulation/crash-n7/runs.jsonl" in holding_a_seed(work, seeds)


@pytest.mark.parametrize("failing", ["lean_prefix", "restore", "compile", "save", "library"])
def test_a_keyed_run_that_fails_before_the_first_scenario_leaves_no_seed(tmp_path, monkeypatch, failing):
    monkeypatch.setenv(sim_eval.SEED_KEY_ENV, KEY)
    seen = []

    def during(stage, sid, work):
        if stage == "compile":
            # the compile stage has no use for the seeds: they are not on disk yet
            seen.append(sorted(path.name for path in (work / "scenario-configs").iterdir()))
            if failing == "compile":
                raise ValueError("compile failed (exit 1); see c-build.log")
            if failing == "library":
                (work / "simulation/cache/lib" / ("b" * 64)).mkdir()

    def fail(*args):
        raise ValueError("stopped by the test")

    execute, work, seeds = keyed_run(tmp_path, monkeypatch, during)
    if failing == "lean_prefix":
        monkeypatch.setattr(sim_eval.isolation, "lean_prefix", fail)
    elif failing in ("restore", "save"):
        monkeypatch.setattr(sim_eval.object_cache, failing, fail)
    with pytest.raises(ValueError):
        execute()
    assert seen == ([] if failing in ("lean_prefix", "restore") else [[]])
    assert holding_a_seed(work, seeds) == []
    assert not list((work / "scenario-configs").iterdir())


def test_a_scenario_that_is_stopped_leaves_no_seed_in_what_its_workers_had_finished(tmp_path, monkeypatch):
    monkeypatch.setenv(sim_eval.SEED_KEY_ENV, KEY)
    held = {}

    def during(stage, sid, work):
        if sid != "crash-n7":
            return
        # the host limit of the scenario is reached: no records, and what two workers had finished
        directory = work / "simulation" / sid
        (directory / "runs.jsonl").unlink()
        copy = dict(line.split("=", 1) for line in (directory / "scenario.cfg").read_text().splitlines())
        seed = int({key.strip(): value for key, value in copy.items()}["seed"])
        streams = sim_eval.execution_seeds(seed, 0, True)
        (directory / ".part-41-0.bin").write_bytes(b"".join(s.to_bytes(8, "little") for s in streams) + b"inputs")
        (directory / ".part-41-1.bin").write_bytes(b"".join(s.to_bytes(8, "little") for s in streams[::-1]))
        (directory / ".worker-41-0.err").write_text("the last message of a worker\n")
        held["before"] = holding_a_seed(work, seeds)
        raise subprocess.TimeoutExpired("simulate", 3000)

    execute, work, seeds = keyed_run(tmp_path, monkeypatch, during)
    with pytest.raises(subprocess.TimeoutExpired):
        execute()
    assert "simulation/crash-n7/.part-41-0.bin" in held["before"] and "simulation/crash-n7/scenario.cfg" in held["before"]
    assert holding_a_seed(work, seeds) == []
    assert sorted(path.name for path in (work / "simulation/crash-n7").iterdir()) == [".worker-41-0.err", "scenario.cfg"]
    # the scenario that had finished keeps its records, without their seeds
    assert len((work / "simulation/honest-behaving-n7/runs.jsonl").read_text().splitlines()) == 21


def test_the_work_directory_is_cleaned_without_following_links(tmp_path):
    work, outside = tmp_path / "work", tmp_path / "outside"
    for directory in (work / "scenario-configs", work / "simulation/a", work / "simulation/cache", outside / "b"):
        directory.mkdir(parents=True)
    (work / "scenario-configs/a.cfg").write_text("delta = 50ms\nseed = 5\n")
    (work / "simulation/a/scenario.cfg").write_text("seed = 5\n")
    (work / "simulation/a/.part-1-0.bin").write_bytes(b"x")
    (work / "simulation/a/.part-dir").mkdir()
    (work / "simulation/cache/.part-0.bin").write_bytes(b"the cache of the build is not a scenario")
    (work / "simulation/cache/scenario.cfg").write_text("seed = 5\n")
    (outside / "b/scenario.cfg").write_text("seed = 5\n")
    (outside / "b/.part-1-0.bin").write_bytes(b"x")
    os.symlink(outside / "b", work / "simulation/b", target_is_directory=True)
    sim_eval.scrub_work(work)
    assert (work / "scenario-configs/a.cfg").read_text() == "delta = 50ms\n"
    assert sorted(path.name for path in (work / "simulation/a").iterdir()) == [".part-dir", "scenario.cfg"]
    assert (work / "simulation/a/scenario.cfg").read_text() == ""
    assert (work / "simulation/cache/.part-0.bin").exists()
    assert (work / "simulation/cache/scenario.cfg").read_text() == "seed = 5\n"
    assert (outside / "b/scenario.cfg").read_text() == "seed = 5\n" and (outside / "b/.part-1-0.bin").exists()
    # a work directory without these parts, or with links in their place, is left alone
    sim_eval.scrub_work(tmp_path / "absent")
    (tmp_path / "linked").mkdir()
    os.symlink(outside, tmp_path / "linked/simulation", target_is_directory=True)
    os.symlink(outside / "b", tmp_path / "linked/scenario-configs", target_is_directory=True)
    sim_eval.scrub_work(tmp_path / "linked")
    assert (outside / "b/scenario.cfg").read_text() == "seed = 5\n"


@pytest.mark.parametrize("change,message", [
    (lambda d: d.__setitem__("input_spred", "50021600ns"), "unknown profile key: input_spred"),      # input_spread
    (lambda d: d.__setitem__("scenario_timeout", 3000), "unknown profile key: scenario_timeout"),    # scenario_timeout_s
    (lambda d: d.__setitem__("memoise", ["lp_pkg_committee"]), "unknown profile key: memoise"),      # memoize
    (lambda d: d.__setitem__("faulty_input", "valid"), "unknown profile key: faulty_input"),         # faulty_inputs
    (lambda d: d.__setitem__("_comment", "a note"), "unknown profile key: _comment"),
    (lambda d: d["scenarios"][0].__setitem__("wieght", 3), "unknown scenario key: wieght"),          # weight
    (lambda d: d["resources"].__setitem__("max_bytes", 1),
     "resources needs exactly the keys accounting, max_bytes_per_node"),
    (lambda d: d["resources"].pop("max_bytes_per_node"),
     "resources needs exactly the keys accounting, max_bytes_per_node"),
    (lambda d: d["resources"].__setitem__("accounting", "resident_bytes"), "unsupported memory accounting"),
    (lambda d: d["scenarios"].__setitem__(0, "honest-behaving"), "invalid scenario"),
])
def test_a_key_that_the_profile_loader_does_not_know_is_an_error(tmp_path, change, message):
    """The message names the key, so that a misspelt key of a profile is found at once."""
    data = base_profile()
    change(data)
    with pytest.raises(ValueError) as error:
        loaded(tmp_path, data)
    assert str(error.value) == message


@pytest.mark.parametrize("name", ["dev/profile.json", "calibration.json", "calibration-extended.json", "calibration-upstream.json"])
def test_every_profile_of_the_repository_has_known_keys_only(name):
    p = sim_eval.profile(ROOT / "profiles" / name)
    assert set(p) <= sim_eval.PROFILE_KEYS
    assert all(set(scenario) <= sim_eval.PROFILE_SCENARIO_KEYS | {"floor_ns", "configuration"} for scenario in p["scenarios"])


def test_input_spread_becomes_a_key_of_every_scenario(tmp_path):
    data = base_profile()
    data["input_spread"] = "50021600ns"
    p = loaded(tmp_path, data)
    for scenario in p["scenarios"]:
        lines = dict(line.split(" = ", 1) for line in sim_eval.configuration(p, scenario, 99).splitlines())
        assert lines["input_spread"] == "50021600ns" and lines["private_spread"] == "10s"
        assert "faulty_inputs" not in lines
    # the same time in another unit is written in nanoseconds
    data["input_spread"] = "51ms"
    p = loaded(tmp_path, data)
    assert "input_spread = 51000000ns\n" in sim_eval.configuration(p, p["scenarios"][0], 99)


def test_without_input_spread_the_workload_is_the_old_one(tmp_path):
    p = loaded(tmp_path)
    text = sim_eval.configuration(p, p["scenarios"][0], 99)
    assert "input_spread" not in text and "faulty_inputs" not in text


@pytest.mark.parametrize("value", [
    "0s",          # no spread is written by leaving the key out
    "49999999ns",  # less than the propagation delay of the scenarios
    "11s",         # later than the spread of the private votes
    "50 ms", "50.5ms", "one hop", 50000000, None,
])
def test_a_wrong_input_spread_is_rejected(tmp_path, value):
    data = base_profile()
    data["input_spread"] = value
    with pytest.raises(ValueError):
        loaded(tmp_path, data)


def test_input_spread_is_bounded_by_the_slowest_link_and_by_the_private_spread(tmp_path):
    data = base_profile()
    data["input_spread"] = "50ms"       # exactly one propagation delay
    assert loaded(tmp_path, data)["input_spread"] == "50ms"
    data["input_spread"] = "10s"        # together with the private votes
    assert loaded(tmp_path, data)["input_spread"] == "10s"
    # without private votes only the propagation delay bounds it
    del data["private_votes"], data["private_spread"]
    data["input_spread"] = "11s"
    assert loaded(tmp_path, data)["input_spread"] == "11s"


def test_valid_inputs_of_faulty_nodes_are_a_choice_of_the_profile(tmp_path):
    data = base_profile()
    data["faulty_inputs"] = "valid"
    p = loaded(tmp_path, data)
    assert "faulty_inputs = valid\n" in sim_eval.configuration(p, p["scenarios"][0], 99)
    data["faulty_inputs"] = "invalid"
    p = loaded(tmp_path, data)
    assert "faulty_inputs" not in sim_eval.configuration(p, p["scenarios"][0], 99)
    for bad in ("yes", True, "", None):
        data["faulty_inputs"] = bad
        with pytest.raises(ValueError):
            loaded(tmp_path, data)


def test_the_commitment_binds_a_report_to_the_key_without_showing_it():
    commitment = sim_eval.seed_commitment(KEY.encode())
    assert commitment == hashlib.sha256(b"consensus-seed-key-commitment\0" + KEY.encode()).hexdigest()
    assert commitment == sim_eval.seed_commitment(KEY.encode()) and len(commitment) == 64
    assert commitment != sim_eval.seed_commitment(("j" * 40).encode())
    # not the plain digest of the key, and nothing of the key or of a seed in it
    assert commitment != hashlib.sha256(KEY.encode()).hexdigest() and KEY not in commitment


def test_functionality_requests_are_counted_for_the_non_faulty_nodes(tmp_path):
    p = loaded(tmp_path)
    scenario = p["scenarios"][1]
    records = [record(scenario, k, 60_000_000, 5) for k in range(4)]
    assert sim_eval.functionality_requests(records[0]) == 5 * 11
    _, detail = sim_eval.aggregate(records, scenario, p, 5)
    assert detail["functionality_requests"] == 4 * 5 * 11


def test_zero_functionality_requests_are_reported_and_not_rejected(tmp_path):
    p = loaded(tmp_path)
    scenario = p["scenarios"][1]
    records = [record(scenario, k, 60_000_000, 5) for k in range(4)]
    for r in records:
        for party in r["nodes"]:
            party["func_requests"] = dict.fromkeys(REQUESTS, 0)
    worst, detail = sim_eval.aggregate(records, scenario, p, 5)
    assert detail["functionality_requests"] == 0 and worst == 60_010_000


def test_an_execution_record_without_request_counts_is_rejected(tmp_path):
    p = loaded(tmp_path)
    scenario = p["scenarios"][1]
    records = [record(scenario, k, 60_000_000, 5) for k in range(4)]
    del records[1]["nodes"][6]["func_requests"]
    with pytest.raises(ValueError, match="functionality request counts"):
        sim_eval.aggregate(records, scenario, p, 5)
    records = [record(scenario, k, 60_000_000, 5) for k in range(4)]
    records[1]["nodes"][6]["func_requests"]["deal"] = -1
    with pytest.raises(ValueError):
        sim_eval.aggregate(records, scenario, p, 5)
