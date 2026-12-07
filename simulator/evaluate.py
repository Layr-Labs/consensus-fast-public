"""Run a fixed suite and aggregate every required execution using integer timestamps."""
from __future__ import annotations

from fractions import Fraction
import hashlib
import hmac
import json
import os
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "scripts"), str(ROOT / "verifier"), str(ROOT / "simulator")]
from common import MAX_SCORE, contract_digest, digest_paths, read_object
import isolation
import object_cache
from protocol_package import sha256_file, strict_json, unpack

DURATION = re.compile(r"(0|[1-9][0-9]{0,17})(ns|us|ms|s)")
DURATION_UNITS = {"ns": 1, "us": 10**3, "ms": 10**6, "s": 10**9}


def duration_ns(text) -> int:
    """A scenario duration in integer nanoseconds.

    Only a decimal integer with a lower-case unit is accepted. The engine reads
    more spellings; a floor derived here must not depend on reading them alike.
    """
    match = DURATION.fullmatch(text) if isinstance(text, str) else None
    if not match:
        raise ValueError("unsupported duration; write an integer with ns, us, ms or s")
    value = int(match[1]) * DURATION_UNITS[match[2]]
    if value > MAX_SCORE:
        raise ValueError("duration exceeds the safe integer range")
    return value


COST_KEYS = {"c_msg", "c_poll", "c_out", "c_prim", "asks_share_bytes", "asks_deal_rounds", "asks_recon_bytes"}
# Where the compiled candidate runs (key `isolation` of the engine). `confined`: one
# process per node and execution, which shares no memory with another node or with
# the engine. Before it loads the library it gives up the system calls that change a
# file or reach a socket or another process, and before the first call into protocol
# code it gives up opening files as well.
ISOLATION = "confined"
SCENARIO_KEYS = {"delta", "bw_up", "bw_down", "header", "packet_header", "byzantine", "crash_at", "withhold_set", "split",
                 "fifo_links", "spike", "partition", "slow", "hold"}


# Profiles of schema 2 give every scenario a list of decoys: the same setting under
# different sets of faulty nodes, each with numbers of its own. The score takes the
# worst decoy of a scenario, the weighted mean of the scenarios of a behaviour, and
# the weighted mean of the behaviours.
SCORE_V1 = {"metric": "commit_last_from_input", "unit": "ns",
            "aggregation": "equal_scenario_mean", "rounding": "ceil"}
SCORE_V2 = {"metric": "commit_last_from_input", "unit": "ns",
            "aggregation": "behaviour_weighted_mean_of_worst_decoy", "rounding": "ceil"}
# The grading key. With it, the seed of every scenario is an HMAC of the key, which is
# known to the grader only. Without it the seeds come from the public `master_seed` of
# the profile: a development run, whose numbers anybody can compute.
SEED_KEY_ENV = "CONSENSUS_SEED_KEY"
# The report of a run with the key carries a commitment to it, and nothing else of it.
# The key stays secret while the challenge runs, so that no submission can be fitted to
# the graded executions. Once it is published, anyone can check it against the
# commitment of every report and replay the graded runs.
SEED_COMMITMENT_LABEL = b"consensus-seed-key-commitment\0"
C_IDENTIFIER = re.compile(r"[A-Za-z_][A-Za-z0-9_]{0,199}")
# Every key a profile may have. A key that is not listed is an error: a misspelt
# option would otherwise leave its default in force without a word.
PROFILE_KEYS = {"schema_version", "id", "status", "scope", "score", "workload", "fault_model", "input_origin_ns",
                "initialization_ns", "input_size", "master_seed", "asks_int_max", "unfinished_runs", "resources",
                "costs", "scenarios", "inputs", "private_votes", "private_spread", "input_spread", "faulty_inputs",
                "scenario_timeout_s", "memoize", "behaviours"}
PROFILE_SCENARIO_KEYS = {"id", "f", "path", "seeds", "behaviour", "weight", "decoys"}
RESOURCE_KEYS = {"accounting", "max_bytes_per_node"}
# The largest file of execution records that is read.
MAX_RESULT_BYTES = 32 * 1024 * 1024


def integer(value, low=0, high=MAX_SCORE):
    if type(value) is not int or not low <= value <= high:
        raise ValueError("expected bounded integer")
    return value


def profile(path: Path) -> dict:
    data = read_object(path)
    if type(data.get("schema_version")) is not int or data["schema_version"] not in (1, 2):
        raise ValueError("unsupported profile schema")
    decoyed = data["schema_version"] == 2
    if data.get("status") not in {"ready", "calibration"}:
        raise isolation.Unavailable("Evaluation profile is not ready")
    if not set(data) <= PROFILE_KEYS:
        raise ValueError("unknown profile key: " + ", ".join(sorted(set(data) - PROFILE_KEYS)))
    if data.get("score") != (SCORE_V2 if decoyed else SCORE_V1):
        raise ValueError("unsupported metric, aggregation or rounding")
    behaviours = {}
    if decoyed:
        if not isinstance(data.get("id"), str) or not re.fullmatch(r"[a-z0-9_-]{1,64}", data["id"]):
            raise ValueError("invalid profile id")
        listed = data.get("behaviours")
        if not isinstance(listed, list) or not 1 <= len(listed) <= 16:
            raise ValueError("invalid behaviour list")
        for behaviour in listed:
            if not isinstance(behaviour, dict) or set(behaviour) != {"id", "weight"}:
                raise ValueError("invalid behaviour")
            bid = behaviour["id"]
            if not isinstance(bid, str) or not re.fullmatch(r"[a-z0-9_-]{1,64}", bid) or bid in behaviours:
                raise ValueError("invalid or duplicate behaviour id")
            behaviours[bid] = integer(behaviour["weight"], 1, 1000)
        integer(data.get("scenario_timeout_s", 600), 60, 7200)
        memoize = data.get("memoize", [])
        if (not isinstance(memoize, list) or len(memoize) > 16 or len(set(map(str, memoize))) != len(memoize)
                or any(not isinstance(name, str) or not C_IDENTIFIER.fullmatch(name) for name in memoize)):
            raise ValueError("invalid list of memoized functions")
    elif any(key in data for key in ("behaviours", "memoize", "scenario_timeout_s")):
        raise ValueError("behaviours, memoize and scenario_timeout_s need profile schema 2")
    if (data.get("unfinished_runs") != "reject" or data.get("workload") != "one_shot"
            or data.get("input_origin_ns") != 0 or data.get("fault_model") != "exact_f"):
        raise ValueError("unsupported workload, time origin or fault model")
    integer(data.get("input_origin_ns"), 0, 0)
    integer(data.get("initialization_ns"))
    integer(data.get("input_size"), 1, 1024 * 1024)
    integer(data.get("master_seed"), 0, 2**64 - 1)
    integer(data.get("asks_int_max"), 2, 2**64 - 1)
    # Optional workload rules. Absent keys keep the original workload: distinct
    # inputs, and the same valid votes at every node from time zero.
    if data.get("inputs", "distinct") not in {"distinct", "random"}:
        raise ValueError("unsupported input rule")
    private_votes = integer(data.get("private_votes", 0), 0, 1000)
    if private_votes:
        # A private vote must be indistinguishable from an input, and distinct from all of them.
        if data.get("inputs") != "random" or data["input_size"] < 8:
            raise ValueError("private votes need random inputs of at least 8 bytes")
        duration_ns(data.get("private_spread"))
    elif "private_spread" in data:
        raise ValueError("private_spread is set without private votes")
    # `input_spread`: a node starts with its own input only, and receives the valid
    # votes for the inputs of the other nodes at this time, counted from time zero
    # (with private votes, its own private votes too). Absent: every node holds them
    # at time zero. The time is meant to be one hop of the scenario: its propagation
    # delay plus the transfer of one value. It is never less than the delay.
    input_spread = None
    if "input_spread" in data:
        input_spread = duration_ns(data["input_spread"])
        if input_spread == 0:
            raise ValueError("input_spread is a positive time; leave it out for none")
        if private_votes and input_spread > duration_ns(data["private_spread"]):
            raise ValueError("inputs must not spread later than private votes")
    # `faulty_inputs`: whether the input of a faulty node is a valid vote. Absent or
    # "invalid": at no node. "valid": at every node, like any other input.
    if data.get("faulty_inputs", "invalid") not in {"invalid", "valid"}:
        raise ValueError("unsupported rule for the inputs of faulty nodes")
    # Uniform ASKS outputs must not be approximated using a modulo-biased range.
    if data["asks_int_max"] & (data["asks_int_max"] - 1):
        raise ValueError("calibration requires a power-of-two ASKS range")
    costs = data.get("costs")
    if not isinstance(costs, dict) or set(costs) != COST_KEYS:
        raise ValueError("missing or unexpected cost entries")
    resources = data.get("resources", {})
    if not isinstance(resources, dict) or set(resources) != RESOURCE_KEYS:
        raise ValueError("resources needs exactly the keys " + ", ".join(sorted(RESOURCE_KEYS)))
    if resources.get("accounting") != "delivered_wire_bytes":
        raise ValueError("unsupported memory accounting")
    integer(resources.get("max_bytes_per_node"), 1)
    scenarios = data.get("scenarios")
    if not isinstance(scenarios, list) or not 1 <= len(scenarios) <= 64:
        raise ValueError("invalid scenario list")
    ids = set()
    for scenario in scenarios:
        if not isinstance(scenario, dict):
            raise ValueError("invalid scenario")
        if not set(scenario) <= PROFILE_SCENARIO_KEYS:
            raise ValueError("unknown scenario key: " + ", ".join(sorted(set(scenario) - PROFILE_SCENARIO_KEYS)))
        sid = scenario.get("id", "")
        if not isinstance(sid, str) or not re.fullmatch(r"[a-z0-9_-]{1,64}", sid) or sid in ids:
            raise ValueError("invalid or duplicate scenario id")
        ids.add(sid)
        f = integer(scenario.get("f"), 1, 3)
        if decoyed:
            # Decoy k is execution k: the listed nodes are faulty in it.
            if "seeds" in scenario or scenario.get("behaviour") not in behaviours:
                raise ValueError("a scenario of schema 2 names a listed behaviour and has no seed list")
            integer(scenario.get("weight"), 1, 1000)
            decoys = scenario.get("decoys")
            if not isinstance(decoys, list) or not 1 <= len(decoys) <= 200:
                raise ValueError("invalid decoy list")
            for decoy in decoys:
                if not isinstance(decoy, list) or len(decoy) != f:
                    raise ValueError("a decoy lists exactly f faulty nodes")
                for node in decoy:
                    integer(node, 0, 3 * f)
                if decoy != sorted(set(decoy)):
                    raise ValueError("a decoy lists distinct nodes in increasing order")
            if len({tuple(decoy) for decoy in decoys}) != len(decoys):
                raise ValueError("duplicate decoy")
            scenario["seeds"] = list(range(len(decoys)))
        elif any(key in scenario for key in ("behaviour", "weight", "decoys")):
            raise ValueError("behaviour, weight and decoys need profile schema 2")
        seeds = scenario.get("seeds")
        if not isinstance(seeds, list) or not 1 <= len(seeds) <= 200:
            raise ValueError("invalid seed list")
        for seed in seeds:
            integer(seed, 0, 2**31 - 1)
        if len(set(seeds)) != len(seeds):
            raise ValueError("duplicate execution index")
        name = scenario.get("path", "")
        if not isinstance(name, str) or not re.fullmatch(r"scenarios/[a-z0-9_-]+\.cfg", name):
            raise ValueError("invalid scenario path")
        source = path.parent / name
        if source.is_symlink() or not source.is_file():
            raise ValueError("missing or symlinked scenario")
        values = {}
        for line in source.read_text().splitlines():
            line = line.split("#", 1)[0].strip()
            if not line:
                continue
            key, sep, value = line.partition("=")
            key, value = key.strip(), value.strip()
            if not sep or key not in SCENARIO_KEYS or key in values:
                raise ValueError("unexpected or duplicate scenario configuration key")
            values[key] = value
        if values.get("byzantine") not in {"crash", "withhold", "split_brain"}:
            raise ValueError("scenario must select exactly f Byzantine-designated nodes")
        if "delta" not in values:
            raise ValueError("scenario does not state its propagation delay")
        # A scoring rule: no execution is accepted below `initialization_ns + delta`, one
        # propagation delay. It is a plausibility check on the reported timestamps. It does
        # not show that the nodes exchanged a message.
        scenario["floor_ns"] = integer(data["initialization_ns"] + duration_ns(values["delta"]))
        if input_spread is not None and input_spread < duration_ns(values["delta"]):
            raise ValueError("input_spread is shorter than the propagation delay of a scenario")
        scenario["configuration"] = values
    for value in costs.values():
        if not isinstance(value, str) or "\n" in value or "\r" in value or "#" in value:
            raise ValueError("invalid cost configuration value")
    if decoyed and {scenario["behaviour"] for scenario in scenarios} != set(behaviours):
        raise ValueError("a listed behaviour has no scenario")
    return data


def scenario_seed(p: dict, scenario: dict, key: bytes | None) -> int:
    """The master seed of one scenario; execution k derives its streams from (seed, k).

    Schema 1 uses the profile's seed as it is. Schema 2 gives every scenario a seed of
    its own: an HMAC of the grading key when there is one, else a hash of the public
    seed. Neither can be computed from anything a node is given during an execution.
    """
    if p["schema_version"] == 1:
        return p["master_seed"]
    label = (p["id"] + "\0" + scenario["id"]).encode()
    if key is None:
        digest = hashlib.sha256(b"consensus-dev-seed\0" + str(p["master_seed"]).encode() + b"\0" + label).digest()
    else:
        digest = hmac.new(key, b"consensus-scenario-seed\0" + label, hashlib.sha256).digest()
    return int.from_bytes(digest[:8], "big")


def seed_key() -> bytes | None:
    text = os.environ.get(SEED_KEY_ENV, "")
    if not text:
        return None
    if len(text) < 32 or not text.isascii() or text != text.strip():
        raise ValueError("the grading key is shorter than 32 characters or malformed")
    return text.encode()


def seed_commitment(key: bytes) -> str:
    """What a report says about the grading key: a SHA-256 over a label and the key.

    It binds the report to the key without revealing it, provided the key is random
    (the repository secret is 32 random bytes in hexadecimal).
    """
    return hashlib.sha256(SEED_COMMITMENT_LABEL + key).hexdigest()


def functionality_requests(record: dict) -> int:
    """How many requests the non-faulty nodes of one execution made to the functionality.

    Informational. The contract does not require a protocol to use the functionality:
    zero requests are not a violation, and no score or check depends on this number.
    Call it on a record that `run_latency` accepted.
    """
    faulty, total = set(record["adversary"]["faulty"]), 0
    for party in record["nodes"]:
        if party["id"] in faulty:
            continue
        counts = party.get("func_requests")
        if not isinstance(counts, dict) or not counts:
            raise ValueError("missing functionality request counts")
        for value in counts.values():
            total = integer(total + integer(value))
    return total


def run_latency(record: dict, scenario: dict, p: dict) -> int:
    if not isinstance(record, dict):
        raise ValueError("invalid execution record")
    f, n = scenario["f"], 3 * scenario["f"] + 1
    if tuple(integer(record.get(k)) for k in ("n", "f", "q", "w")) != (n, f, 2 * f + 1, f + 1):
        raise ValueError("execution used different public parameters")
    if record.get("completed") is not True or record.get("reason") != "done":
        raise ValueError("a required execution did not complete")
    # The certificate requires agreement and external validity. The engine's
    # `validity` (the decided value is some node's input) is recorded, not required:
    # the formal model lets a Byzantine node propose any value.
    for flag in ("agreement", "external_validity"):
        if record.get(flag) is not True:
            raise ValueError(f"execution violates {flag}")
    if type(record.get("validity")) is not bool:
        raise ValueError("invalid execution record")
    adversary = record.get("adversary")
    if not isinstance(adversary, dict):
        raise ValueError("invalid adversary record")
    faulty = adversary.get("faulty")
    if not isinstance(faulty, list) or len(faulty) != f:
        raise ValueError("wrong designated faulty population")
    for nid in faulty:
        integer(nid, 0, n - 1)
    if len(set(faulty)) != f:
        raise ValueError("duplicate designated faulty node")
    if "decoys" in scenario and sorted(faulty) != scenario["decoys"][integer(record.get("run"), 0, len(scenario["decoys"]) - 1)]:
        raise ValueError("execution used a different faulty set than its decoy")
    parties = record.get("nodes")
    if not isinstance(parties, list) or len(parties) != n:
        raise ValueError("missing participant records")
    by_id = {}
    for party in parties:
        if not isinstance(party, dict):
            raise ValueError("invalid participant record")
        nid = integer(party.get("id"), 0, n - 1)
        if nid in by_id or type(party.get("faulty")) is not bool or party["faulty"] != (nid in faulty):
            raise ValueError("inconsistent participant identity or fault assignment")
        by_id[nid] = party
    if record.get("ledger_violations") != []:
        raise ValueError("resource ledger limit exceeded")
    commits = []
    for nid in range(n):
        if nid in faulty:
            continue
        party = by_id[nid]
        if party.get("crashed") is not False or party.get("commit_vote") is not True:
            raise ValueError("a required honest node crashed or returned an unvalidated value")
        integer(party.get("proposed"))
        commit = integer(party.get("commit"))
        if commit < party["proposed"]:
            raise ValueError("commit precedes proposal")
        integer(party.get("retained_bytes"), 0, p["resources"]["max_bytes_per_node"])
        commits.append(commit)
    # Input is available at time zero; never subtract upstream's latest-proposal t1.
    latency = integer(max(commits) + p["initialization_ns"])
    if latency < integer(scenario["floor_ns"]):
        raise ValueError("execution finished below the one-hop latency floor")
    return latency


def aggregate(records: list[dict], scenario: dict, p: dict, seed: int | None = None) -> tuple[Fraction, dict]:
    seed = p["master_seed"] if seed is None else seed
    by_run = {}
    for record in records:
        if not isinstance(record, dict):
            raise ValueError("invalid execution record")
        index = integer(record.get("run"), 0, 2**31 - 1)
        if index in by_run:
            raise ValueError("duplicate execution result")
        actual = record.get("seeds")
        if (not isinstance(actual, list) or len(actual) != 7 or
                any(type(seed) is not int for seed in actual) or
                actual != execution_seeds(seed, index, "decoys" in scenario)):
            raise ValueError("execution used different random streams")
        by_run[index] = record
    if set(by_run) != set(scenario["seeds"]):
        raise ValueError("missing or unexpected execution result")
    values = [run_latency(by_run[index], scenario, p) for index in scenario["seeds"]]
    if "decoys" in scenario:
        # The worst decoy: a protocol gains nothing from being fast under one placement only.
        worst = Fraction(max(values))
        return worst, {"id": scenario["id"], "behaviour": scenario["behaviour"], "weight": scenario["weight"],
                       "decoys": scenario["decoys"], "latencies_ns": values,
                       "floor_ns": scenario["floor_ns"], "worst_ns": max(values),
                       "functionality_requests": sum(functionality_requests(by_run[index])
                                                     for index in scenario["seeds"])}
    mean = Fraction(sum(values), len(values))
    return mean, {"id": scenario["id"], "execution_indices": scenario["seeds"],
                  "latencies_ns": values, "floor_ns": scenario["floor_ns"],
                  "mean_numerator": mean.numerator, "mean_denominator": mean.denominator}


def weighted(p: dict, per_scenario: list[Fraction]) -> tuple[Fraction, list[dict]]:
    """Schema 2: the weighted mean over behaviours of the weighted mean over their scenarios."""
    total, rows = Fraction(), []
    weights = sum(behaviour["weight"] for behaviour in p["behaviours"])
    for behaviour in p["behaviours"]:
        own = [(scenario["weight"], value) for scenario, value in zip(p["scenarios"], per_scenario)
               if scenario["behaviour"] == behaviour["id"]]
        value = sum((weight * v for weight, v in own), Fraction()) / sum(weight for weight, _ in own)
        total += behaviour["weight"] * value
        rows.append({"id": behaviour["id"], "weight": behaviour["weight"],
                     "numerator": value.numerator, "denominator": value.denominator})
    return total / weights, rows


def execution_seeds(master: int, index: int, one_way: bool = False) -> list[int]:
    """The seven stream seeds of execution `index`, as the pinned engine derives them.

    Two derivations (key `seed_derivation` of the engine). The legacy one, three rounds
    of splitmix64 with uint64 wraparound, is what profiles of schema 1 use. The one-way
    one, a SHA-256 value, is what profiles of schema 2 use: what a node is given during
    an execution tells it nothing about the seed.
    """
    if one_way:
        return [int.from_bytes(hashlib.sha256(b"sim-stream-v2" + master.to_bytes(8, "big") + index.to_bytes(8, "big")
                                              + stream.to_bytes(8, "big")).digest()[:8], "big")
                for stream in range(7)]
    mask = 2**64 - 1

    def splitmix(x):
        z = (x + 0x9E3779B97F4A7C15) & mask
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & mask
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & mask
        return z ^ (z >> 31)

    a = splitmix(master ^ 0x2545F4914F6CDD1D)
    b = splitmix(a ^ ((index * 0x9E3779B97F4A7C15 + 0x632BE59BD9B4E019) & mask))
    return [splitmix(b ^ ((stream * 0xD1342543DE82EF95 + 0x2545F4914F6CDD1D) & mask))
            for stream in range(7)]


def configuration(p: dict, scenario: dict, seed: int | None = None) -> str:
    # The certified protocol uses the complete standard committee. Upstream's
    # sampled committee changes that instance and is not covered by this adapter.
    # Existing profiles retain their datagram accounting; packet costs are opt-in.
    # Candidate code never runs in the engine's process: every node has a confined
    # process of its own, whose only channel is the one to the engine (ISOLATION).
    values = {"f": str(scenario["f"]), "committee": "enumerated", "packet_header": "0",
              "isolation": ISOLATION,
              "workload": "one_shot", "inputs": p.get("inputs", "distinct"), "input_size": str(p["input_size"]),
              "faulty_count": "f",
              "cost": "table", "asks_int_max": str(p["asks_int_max"]),
              "memory_cap": str(p["resources"]["max_bytes_per_node"]),
              "seed": str(p["master_seed"] if seed is None else seed), "runs": str(len(scenario["seeds"])),
              "max_runs": str(len(scenario["seeds"])), "until_ci": "0", "jobs": "4",
              "seeds": ",".join(map(str, scenario["seeds"])), "t_max": "120s", "e_max": "200000000",
              "poll_period": "5ms", "call_budget": "5s", "max_payload": "1MiB",
              "trace": "false", **p["costs"], **scenario["configuration"]}
    if p.get("private_votes", 0):
        values.update(private_votes=str(p["private_votes"]), private_spread=p["private_spread"])
    if "input_spread" in p:
        values["input_spread"] = str(duration_ns(p["input_spread"])) + "ns"
    if p.get("faulty_inputs", "invalid") == "valid":
        values["faulty_inputs"] = "valid"
    if "decoys" in scenario:
        values["seed_derivation"] = "one_way"
        values["faulty_set"] = "runs=" + ";".join("|".join(map(str, decoy)) for decoy in scenario["decoys"])
    if p.get("memoize"):
        values["memoize"] = ",".join(p["memoize"])
    return "".join(f"{k} = {v}\n" for k, v in sorted(values.items()))


def built_library(output: Path) -> Path:
    """The one protocol library that the compile stage left in the cache."""
    libraries = output / "cache" / "lib"
    if any(path.is_symlink() for path in (output / "cache", libraries)) or not libraries.is_dir():
        raise ValueError("the compile stage left no library cache")
    entries = list(libraries.iterdir())
    if (len(entries) != 1 or entries[0].is_symlink() or not entries[0].is_dir()
            or not re.fullmatch(r"[0-9a-f]{64}", entries[0].name)):
        raise ValueError("the compile stage did not build exactly one protocol library")
    library = entries[0] / "libprotocol.so"
    if library.is_symlink() or not library.is_file() or [path.name for path in entries[0].iterdir()] != ["libprotocol.so"]:
        raise ValueError("the compile stage did not build exactly one protocol library")
    return library


def scrub(paths: list[Path]) -> None:
    """Remove the seeds from files that a run with the grading key leaves on disk.

    A configuration (.cfg) loses its `seed` line, a file of execution records the
    `seeds` of every record. A link is not followed. A file that cannot be cleaned,
    because it is too large or not text, is removed.
    """
    for path in paths:
        if path.is_symlink() or not path.is_file():
            continue
        try:
            if path.stat().st_size > MAX_RESULT_BYTES:
                raise ValueError("too large to clean")
            text = path.read_text()
            if path.suffix == ".cfg":
                clean = "".join(line for line in text.splitlines(keepends=True)
                                if line.split("=", 1)[0].strip() != "seed")
            else:
                lines = []
                for line in text.splitlines():
                    try:
                        record = strict_json(line)
                    except ValueError:
                        continue
                    if isinstance(record, dict):
                        record.pop("seeds", None)
                        lines.append(json.dumps(record, sort_keys=True))
                clean = "".join(line + "\n" for line in lines)
            path.write_text(clean)
        except (OSError, ValueError):
            path.unlink(missing_ok=True)


def scrub_work(work: Path) -> None:
    """Remove the seeds of a graded run from everything it left in its work directory.

    The seed of a scenario is in the configuration written for the engine and in the
    copy the engine keeps. The stream seeds of every execution are in the records and,
    when a scenario did not end normally, in the partial result files of the engine's
    worker processes. `execute` calls this when it ends, in whatever way. scripts/run.py
    calls it again once it has stopped the component: a process that is killed cleans
    nothing.
    """
    configs = work / "scenario-configs"
    if not configs.is_symlink() and configs.is_dir():
        scrub(sorted(configs.glob("*.cfg")))
    output = work / "simulation"
    if output.is_symlink() or not output.is_dir():
        return
    for directory in sorted(output.iterdir()):
        if directory.is_symlink() or not directory.is_dir() or directory.name == "cache":
            continue
        for path in sorted(directory.iterdir()):
            # what a worker of the engine had finished when it was stopped (runner.c)
            if path.name.startswith(".part-") and (path.is_symlink() or path.is_file()):
                path.unlink()
        scrub([directory / "scenario.cfg", directory / "runs.jsonl"])


def execute(root: Path, verification: dict, artifact: Path, profile_path: Path, work: Path) -> dict:
    if verification.get("contract_sha256") != contract_digest(root):
        raise ValueError("verification was produced by another organizer revision")
    p = profile(profile_path)
    profile_hash = digest_paths(profile_path.parent)
    package = work / "simulation-package"
    _, provenance = unpack(artifact, package, verification)
    image_id = isolation.image(root)
    if provenance.get("isolation_image") != image_id:
        raise ValueError("extraction and execution images differ")
    binary = root / "simulator/src/build/sim"
    marker = read_object(root / ".cache/simulator-build.json")
    if (marker.get("binary_sha256") != sha256_file(binary) or
            marker.get("upstream_manifest_sha256") != sha256_file(root / "simulator/UPSTREAM.json")):
        raise isolation.Unavailable("Run simulator/setup.sh to rebuild the pinned engine")
    for item in read_object(root / "simulator/UPSTREAM.json")["files"]:
        if sha256_file(root / item["path"]) != item["sha256"]:
            raise ValueError("vendored source differs from the pinned manifest")
    output = work / "simulation"
    output.mkdir()
    configs = work / "scenario-configs"
    configs.mkdir()
    key = seed_key() if p["schema_version"] == 2 else None
    seeds = {scenario["id"]: scenario_seed(p, scenario, key) for scenario in p["scenarios"]}
    mounts = [(package, "/package", False), (output, "/output", True),
              (binary, "/tools/sim", False), (isolation.lean_prefix(root), "/opt/lean", False),
              (configs, "/scenarios", False)]
    common = ["--protocol_c", "/package", "--lean_prefix", "/opt/lean", "--cache", "/output/cache", "--jobs", "4"]
    if p.get("memoize"):
        common += ["--memoize", ",".join(p["memoize"])]
    timeout = p.get("scenario_timeout_s", 600)
    # The objects that are the same for every submission come from the store of this
    # host when their bytes have the digest pinned in simulator/OBJECTS.json; the engine
    # compiles the others. The store saves time and decides nothing: what it holds is
    # used only bit for bit as pinned (simulator/object_cache.py).
    restored = object_cache.restore(root, output / "cache")
    isolation.run(root, work, "compile", ["/tools/sim", "build", *common], mounts,
                  work / "c-build.log", timeout=1200, cwd="/output")
    compiled = max(0, object_cache.held(output / "cache") - restored)
    saved = object_cache.save(root, output / "cache")
    # The compile stage runs no candidate code. What it built is recorded here, on the
    # host, and every simulation stage gets the cache read-only: the library that runs
    # is the one that was built from the package, in every scenario.
    library = built_library(output)
    library_sha256 = sha256_file(library)
    simulate_mounts = mounts + [(output / "cache", "/output/cache", False)]
    means, details = [], []
    try:
        # The seeds reach the disk only here, after the compile stage, which has no use
        # for them, and inside the block whose end removes them again.
        for scenario in p["scenarios"]:
            (configs / (scenario["id"] + ".cfg")).write_text(configuration(p, scenario, seeds[scenario["id"]]))
        for scenario in p["scenarios"]:
            sid = scenario["id"]
            if built_library(output) != library or sha256_file(library) != library_sha256:
                raise ValueError("the protocol library changed after it was built")
            isolation.run(root, work, "simulate",
                          ["/tools/sim", "run", "--config", "/scenarios/" + sid + ".cfg",
                           *common, "--out", "/output/" + sid], simulate_mounts,
                          work / ("simulate-" + sid + ".log"), timeout=timeout, cwd="/output")
            raw = output / sid / "runs.jsonl"
            if raw.is_symlink() or not raw.is_file() or raw.stat().st_size > MAX_RESULT_BYTES:
                raise ValueError("missing or oversized execution results")
            records = [strict_json(line) for line in raw.read_text().splitlines()]
            mean, detail = aggregate(records, scenario, p, seeds[sid])
            means.append(mean)
            details.append(detail)
    finally:
        if key is not None:
            # A graded run leaves no seed behind, whether it ends in a score or not.
            scrub_work(work)
    floors = [Fraction(scenario["floor_ns"]) for scenario in p["scenarios"]]
    if p["schema_version"] == 2:
        mean, behaviours = weighted(p, means)
        floor_mean, _ = weighted(p, floors)
    else:
        mean, behaviours = sum(means, Fraction()) / len(means), None
        floor_mean = sum(floors, Fraction()) / len(floors)
    latency = integer(-(-mean.numerator // mean.denominator))
    floor = integer(-(-floor_mean.numerator // floor_mean.denominator))
    if latency < floor:
        raise ValueError("aggregate latency is below the profile's one-hop floor")
    if (digest_paths(profile_path.parent) != profile_hash or
            contract_digest(root) != verification["contract_sha256"]):
        raise ValueError("organizer inputs changed during simulation")
    if built_library(output) != library or sha256_file(library) != library_sha256:
        raise ValueError("the protocol library changed after it was built")
    report = {"schema_version": 1, "stage": "simulation", "status": "completed",
            "submission_sha256": verification["submission_sha256"],
            "contract_sha256": verification["contract_sha256"],
            "artifact_sha256": sha256_file(artifact), "profile_sha256": profile_hash,
            "library_sha256": library_sha256, "isolation": ISOLATION,
            "profile_compliant": True, "metric": p["score"]["metric"],
            "aggregation": p["score"]["aggregation"], "latency_ns": latency,
              "latency_floor_ns": floor, "profile_status": p["status"], "scenarios": details}
    if behaviours is not None:
        # `seeds`: whether the numbers of this run came from the grading key or from the
        # public development seed. Only a run with the key is a graded result.
        # `functionality_requests`: informational, see functionality_requests().
        report.update(behaviours=behaviours, seeds="secret" if key is not None else "public",
                      functionality_requests=sum(detail["functionality_requests"] for detail in details))
        # Informational. `restored`: pinned objects copied from the store of this host
        # before the compile stage. `compiled`: objects of modules that the compile stage
        # built itself. `saved`: pinned objects that this run added to the store.
        report["object_store"] = {"restored": restored, "compiled": compiled, "saved": saved}
        if key is not None:
            report["seed_commitment"] = seed_commitment(key)
    return report
