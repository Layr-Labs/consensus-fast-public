"""Generic kernel-replay, ownership, and compiler-semantics checks.

Temporary maintainer-authored fixtures exercise exact declarations and results.
None reads or builds the repository's submission directory.
"""
import json
import os
from pathlib import Path
import subprocess
import shutil

import pytest
import verify

ROOT = Path(__file__).resolve().parents[2]
pytestmark = pytest.mark.skipif(os.environ.get("RUN_LEAN_TESTS") != "1",
                                reason="set RUN_LEAN_TESTS=1 after pinned dependency setup")


@pytest.fixture(scope="module")
def trusted_project(tmp_path_factory):
    work = tmp_path_factory.mktemp("replay-trusted")
    project = verify.trusted_project(ROOT, work)
    (project / ".lake/packages").symlink_to(ROOT / ".lake/packages", target_is_directory=True)
    prefix = verify.isolation.lean_prefix(ROOT)
    with pytest.MonkeyPatch.context() as monkeypatch:
        monkeypatch.setenv("PATH", str(prefix / "bin"), prepend=os.pathsep)
        result = subprocess.run([str(prefix / "bin/lake"), "build", "Consensus", "Consensus.Verifier.Audit", "ConsensusSim.Runtime"],
                                cwd=project, capture_output=True, text=True, timeout=300)
        assert result.returncode == 0, result.stdout + result.stderr
        assert not (project / "submission").exists()
        yield project


def replay(trusted_project, tmp_path, sources):
    library = tmp_path / "lib"
    prefix = verify.isolation.lean_prefix(ROOT)
    for module, text in sources.items():
        relative = Path(module.replace(".", "/"))
        source, artifact = tmp_path / relative.with_suffix(".lean"), library / relative.with_suffix(".olean")
        source.parent.mkdir(parents=True, exist_ok=True)
        artifact.parent.mkdir(parents=True, exist_ok=True)
        source.write_text("import Init\n" + text)
        result = subprocess.run([str(prefix / "bin/lean"), "-o", str(artifact), str(source)], cwd=tmp_path,
                                text=True, capture_output=True, timeout=60,
                                env={**os.environ, "LEAN_PATH": str(library)})
        assert result.returncode == 0, result.stdout + result.stderr
    owners = verify.stage_artifacts.trusted_module_owners(ROOT, trusted_project / ".lake/build")
    allowed = tmp_path / "trusted-modules.txt"
    allowed.write_text("".join(name + "\n" for name in sorted(owners)))
    listing = tmp_path / "modules.txt"
    listing.write_text("".join(name + "\n" for name in sources))
    command = [str(prefix / "bin/lake"), "env", "lean"]
    environment = os.environ.copy()
    return subprocess.run([*command, "--trust=0", "--run", str(ROOT / "verifier/Replay.lean"),
                           str(listing), str(library), str(allowed), str(tmp_path / "report.json")],
                          cwd=trusted_project, text=True, capture_output=True, timeout=120, env=environment)


def test_extra_axiom_rejected_even_when_unreachable(trusted_project, tmp_path):
    result = replay(trusted_project, tmp_path, {"ConsensusCandidate.Protocol": "axiom extra : Nat\n"})
    assert result.returncode != 0
    assert "candidate axiom extra" in result.stdout + result.stderr


def test_required_type_checked_again_after_kernel_replay(trusted_project, tmp_path):
    result = replay(trusted_project, tmp_path, {"ConsensusCandidate.Protocol":
        "def Consensus.Challenge.submission : Nat := 0\n"})
    assert result.returncode != 0
    assert "type mismatch" in result.stdout + result.stderr


@pytest.mark.parametrize("same", [False, True])
def test_duplicate_declarations_require_identical_kernel_data(trusted_project, tmp_path, same):
    result = replay(trusted_project, tmp_path, {
        "ConsensusCandidate.Protocol": "def repeated : Nat := 1\n",
        "Solution": "def repeated : Nat := " + ("1" if same else "2") + "\n"})
    assert result.returncode != 0
    expected = "missing required declaration" if same else "conflicting candidate declaration repeated"
    assert expected in result.stdout + result.stderr


def test_pinned_core_import_passes_ownership_gate(trusted_project, tmp_path):
    result = replay(trusted_project, tmp_path, {"ConsensusCandidate.Protocol":
        "import Lean.Data.Json\ndef replayFixtureValue : Nat := 0\n"})
    assert result.returncode != 0
    assert "missing required declaration" in result.stdout + result.stderr
    assert "unowned" not in result.stdout + result.stderr


def test_replayed_compiler_policy_preserves_shared_instance(trusted_project, tmp_path):
    """Measure repeated construction, not a timing threshold or a metadata mirror.

    Both variants independently replay the same tiny fixture; the only difference
    is the production policy. A native wrapper counts the actual List.range calls.
    """
    prefix = verify.isolation.lean_prefix(ROOT)
    library = tmp_path / "lib"
    library.mkdir()
    paths = subprocess.run([str(prefix / "bin/lake"), "env", "printenv", "LEAN_PATH"],
                           cwd=trusted_project, text=True, capture_output=True, timeout=60, check=True)
    environment = {**os.environ, "LEAN_PATH": str(library) + os.pathsep + paths.stdout.strip()}

    def run(name, args, timeout=60):
        result = subprocess.run(args, cwd=tmp_path, env=environment,
                                text=True, capture_output=True, timeout=timeout)
        (tmp_path / (name + ".log")).write_text(result.stdout + result.stderr)
        assert result.returncode == 0, result.stdout + result.stderr
        return result.stdout

    for module in ("Replay", "SharingTrusted", "SharingCandidate", "SharingReplay"):
        source = ROOT / ("verifier/Replay.lean" if module == "Replay" else f"verifier/probes/{module}.lean")
        local = tmp_path / (module + ".lean")
        shutil.copy2(source, local)
        args = [str(prefix / "bin/lean"), "-o", str(library / (module + ".olean"))]
        if module == "SharingTrusted":
            args += ["-c", str(tmp_path / "SharingTrusted.c")]
        run(module, [*args, str(local)])

    reports = []
    for policy in (False, True):
        label = "policy" if policy else "control"
        cfile = tmp_path / (label + ".c")
        driver = tmp_path / (label + ".lean")
        driver.write_text("import SharingReplay\n#eval runSharingProbe " +
                          json.dumps(str(library / "SharingCandidate.olean")) + " " +
                          json.dumps(str(cfile)) + " " + str(policy).lower() + "\n")
        run(label + "-replay", [str(prefix / "bin/lean"), str(driver)])
        executable = tmp_path / label
        run(label + "-native", [str(prefix / "bin/leanc"), "-O1", "-Werror",
            "-Wl,--wrap=l_List_range", "-o", str(executable), str(cfile),
            str(tmp_path / "SharingTrusted.c"), str(ROOT / "verifier/probes/sharing-caller.c")])
        reports.append(json.loads(run(label + "-caller", [str(executable), str(int(policy))])))
    assert reports[0]["checksum"] == reports[1]["checksum"]
    assert reports[0]["calls"] == reports[1]["calls"] == 4096
    assert reports[0]["range_calls"] == 4096
    assert reports[1]["construction_calls"] == reports[1]["range_calls"] == 1


@pytest.mark.parametrize("with_witnesses", [False, True], ids=["exact-telescope", "trusted-witness"])
def test_checked_semantic_replacements_preserve_results_and_reduce_allocations(trusted_project, tmp_path, with_witnesses):
    """Check the production equality gate, not frontend optimization metadata.

    All sources are maintainer-authored. Nonexact/conditional lemmas and a
    narrower universe instance are skipped; late proof/collision failures abort.
    The native comparison uses an actual allocator wrapper, including calls from
    precompiled trusted code, rather than an instrumented generated-code subset.
    """
    prefix = verify.isolation.lean_prefix(ROOT)
    library = tmp_path / "lib"
    library.mkdir()
    paths = subprocess.run([str(prefix / "bin/lake"), "env", "printenv", "LEAN_PATH"],
                           cwd=trusted_project, text=True, capture_output=True, timeout=60, check=True)
    environment = {**os.environ, "LEAN_PATH": str(library) + os.pathsep + paths.stdout.strip()}

    def run(name, args, *, error=None, timeout=90):
        result = subprocess.run(args, cwd=tmp_path, env=environment,
                                text=True, capture_output=True, timeout=timeout)
        output = result.stdout + result.stderr
        (tmp_path / (name + ".log")).write_text(output)
        if error is None:
            assert result.returncode == 0, output
        else:
            assert result.returncode != 0 and error in output, output
        return output

    def build(name, text):
        source = tmp_path / (name + ".lean")
        source.write_text(text)
        c_args = ["-c", str(tmp_path / "WitnessTrusted.c")] if name == "WitnessTrusted" else []
        run(name + "-build", [str(prefix / "bin/lean"), "-o", str(library / (name + ".olean")), *c_args, str(source)])

    def probe(label, module, policy, error=None, filter_name="amber", equal_name="cobalt"):
        cfile = tmp_path / (label + ".c")
        driver = tmp_path / (label + ".lean")
        driver.write_text("import SemanticReplay\n#eval runSemanticProbe " +
                          json.dumps(str(library / (module + ".olean"))) + " " +
                          json.dumps(str(cfile)) + " " + str(policy).lower() + " " +
                          json.dumps(filter_name) + " " + json.dumps(equal_name) + " " +
                          json.dumps("WitnessTrusted" if with_witnesses else "Init") + "\n")
        output = run(label + "-replay", [str(prefix / "bin/lean"), str(driver)], error=error)
        if error is not None:
            assert not cfile.exists()
        return cfile, output

    for name, source in (("Replay", ROOT / "verifier/Replay.lean"),
                         ("SemanticReplay", ROOT / "verifier/probes/SemanticReplay.lean")):
        build(name, source.read_text())
    witness_source = (ROOT / "verifier/probes/WitnessTrusted.lean").read_text()
    if with_witnesses:
        build("WitnessTrusted", witness_source)
    candidate_file = "WitnessCandidate.lean" if with_witnesses else "SemanticCandidate.lean"
    candidate = (ROOT / "verifier/probes" / candidate_file).read_text()
    build("SemanticCandidate", candidate)
    reports = []
    for policy in (False, True):
        label = "policy" if policy else "control"
        cfile, output = probe(label, "SemanticCandidate", policy)
        rewrites = json.loads(next(line.removeprefix("REWRITES ") for line in output.splitlines()
                                   if line.startswith("REWRITES ")))
        assert [r["source"] for r in rewrites] == (["amber", "cobalt", "rose"] if policy else [])
        assert all(r["witnesses"] == (["azureWitness"] if with_witnesses else []) for r in rewrites)
        executable = tmp_path / label
        run(label + "-native", [str(prefix / "bin/leanc"), "-O1", "-Werror",
            "-Wl,--wrap=lean_alloc_small_object_core", "-o", str(executable), str(cfile),
            *([str(tmp_path / "WitnessTrusted.c")] if with_witnesses else []),
            str(ROOT / "verifier/probes/semantic-caller.c")])
        reports.append(json.loads(run(label + "-caller", [str(executable)])))
    assert reports[0]["checks"] == reports[1]["checks"] == 67588
    for metric in ("mismatch_small_allocations", "equal_small_allocations", "filter_small_allocations"):
        assert reports[0][metric] > 100000
        assert reports[1][metric] == 0

    # Repeat the selector on renamed declarations to exclude name-based dispatch.
    renamed = candidate.replace("amber", "umber").replace("cobalt", "indigo").replace("rose", "mauve")
    if with_witnesses:
        renamed = renamed.replace("WitnessMark", "RenamedMark")
        build("WitnessTrusted", witness_source.replace("WitnessMark", "RenamedMark")
              .replace("azureWitness", "renamedFirst").replace("zenithWitness", "renamedSecond"))
    build("Renamed", renamed)
    _, output = probe("renamed", "Renamed", True, filter_name="umber", equal_name="indigo")
    rewrites = json.loads(next(line.removeprefix("REWRITES ") for line in output.splitlines()
                               if line.startswith("REWRITES ")))
    assert [r["source"] for r in rewrites] == ["indigo", "mauve", "umber"]
    assert all(r["witnesses"] == (["renamedFirst"] if with_witnesses else []) for r in rewrites)
    if with_witnesses:
        build("WitnessTrusted", witness_source)

    for module, extra, error in (
        ("Forbidden", "\ndef jade : List Nat → Nat\n | [] => 0\n | _ :: xs => jade xs + 1\n"
         "theorem jade_spec (xs : List Nat) : jade xs = xs.length := by sorry\n",
         "forbidden axiom in Consensus.Verifier.Semantic.jade.equality: sorryAx"),
        ("Collision", "\ndef Consensus.Verifier.Semantic.amber.replacement : Nat := 0\n",
         "compiler name collision: Consensus.Verifier.Semantic.amber.replacement"),
        ("UnsafeName", "\ndef Consensus.Verifier.Semantic.amber.replacement._unsafe_rec : Nat := 0\n",
         "compiler name collision: Consensus.Verifier.Semantic.amber.replacement._unsafe_rec"),
    ):
        build(module, candidate + extra)
        probe(module, module, True, error)

    if with_witnesses:
        # A valid theorem with a forbidden trusted witness must fail before C emission.
        build("WitnessTrusted", witness_source + "\ndef poisonWitness : WitnessPoison := by sorry\n")
        build("ForbiddenWitness", candidate + "\ndef jade : List Nat → Nat\n | [] => 0\n | _ :: xs => jade xs + 1\n"
              "theorem jade_spec (_ : WitnessPoison) (xs : List Nat) : jade xs = xs.length := by\n"
              " induction xs with\n | nil => rfl\n"
              " | cons x xs ih => simpa only [jade, List.length_cons] using congrArg (· + 1) ih\n")
        probe("forbidden-witness", "ForbiddenWitness", True, "forbidden axiom in poisonWitness: sorryAx")


def test_checked_tail_folds_preserve_results_and_reject_unsupported_shapes(trusted_project, tmp_path):
    """Exercise the production proof pass with generic authored data, never a submission.

    The native oracle checks nine concrete entries. Two universal selections are
    kernel-only tests. Safe unit aliases fill fixed ABI root names solely to run
    the actual all-fresh IR audit; this is not a simulator ABI/binding test.
    """
    import re

    prefix = verify.isolation.lean_prefix(ROOT)
    library = tmp_path / "lib"
    library.mkdir()
    paths = subprocess.run([str(prefix / "bin/lake"), "env", "printenv", "LEAN_PATH"],
                           cwd=trusted_project, text=True, capture_output=True, timeout=60, check=True)
    environment = {**os.environ, "LEAN_PATH": str(library) + os.pathsep + paths.stdout.strip(),
                   "PYTHONDONTWRITEBYTECODE": "1"}
    (tmp_path / "environment.json").write_text(json.dumps({
        "prefix": str(prefix), "LEAN_PATH": environment["LEAN_PATH"]}, indent=2) + "\n")

    def run(label, args, errors=(), timeout=90):
        result = subprocess.run(args, cwd=tmp_path, env=environment,
                                text=True, capture_output=True, timeout=timeout)
        output = result.stdout + result.stderr
        (tmp_path / (label + ".log")).write_text(output)
        if errors:
            assert result.returncode != 0 and all(error in output for error in errors), output
            assert "negative guard unexpectedly accepted" not in output, output
        else:
            assert result.returncode == 0, output
        return output

    def build(name, text):
        source = tmp_path / (name + ".lean")
        source.write_text(text)
        run(name + "-build", [str(prefix / "bin/lean"), "--trust=0", "-M", "4096",
                             "-o", str(library / (name + ".olean")), str(source)])

    build("Replay", (ROOT / "verifier/Replay.lean").read_text())
    build("TailReplay", (ROOT / "verifier/probes/TailReplay.lean").read_text())
    candidate = (ROOT / "verifier/probes/TailCandidate.lean").read_text()
    build("Candidate", candidate)
    renames = {"amber": "umber", "cobalt": "ochre", "indigo": "sienna", "universal": "polymorphic",
               "coral": "teal", "jade": "violet", "saffron": "scarlet", "constructorTail": "constructorRenamed",
               "universeConstructor": "universeRenamed", "Hue": "Tint", "pearl": "silver", "trailingMajor": "trailingRenamed"}
    renamed = re.sub(r"\b(?:" + "|".join(renames) + r")\b", lambda match: renames[match[0]], candidate)
    build("Renamed", renamed)
    build("GuardTrusted", "import Consensus.Verifier.TailFold\ndef poisonValue : Nat := by sorry\n")
    build("Poison", "import GuardTrusted\ndef amber (acc : Nat) : List Nat → Nat\n"
                   " | [] => poisonValue + acc\n | x :: xs => amber (acc + x) xs\n")

    def probe(label, module, mode, errors=(), trusted_module=None):
        cfile = tmp_path / (label + ".c")
        assert not cfile.exists()
        args = [str(library / (module + ".olean")), str(cfile), mode]
        if trusted_module:
            args.append(trusted_module)
        invocation = tmp_path / (label + ".lean")
        invocation.write_text("import TailReplay\n#eval runTailFixture " + json.dumps(args) + "\n")
        output = run(label + "-replay", [str(prefix / "bin/lean"), "--trust=0", "-M", "4096", str(invocation)], errors)
        if errors:
            assert not cfile.exists()
            return None
        assert cfile.is_file() and "FULL-FRESH-IR " in output
        assert "audited executable closure of the simulator ABI:" in output
        return json.loads(next(line.removeprefix("REWRITES ") for line in output.splitlines()
                               if line.startswith("REWRITES ")))

    selected = ["amber", "cobalt", "constructorTail", "coral", "indigo", "jade", "pearl", "saffron",
                "trailingMajor", "universal", "universeConstructor"]
    for label, module, mode, expected in (
        ("control", "Candidate", "control", []),
        ("policy", "Candidate", "policy", selected),
        ("renamed", "Renamed", "policy", sorted(renames.get(name, name) for name in selected)),
    ):
        assert [row["source"] for row in probe(label, module, mode)] == expected
    for mode, errors in (
        ("guard-collision", ("tail-fold compiler collision",)),
        ("guard-equation", ("kernel type checker failed",)),
        ("guard-cons-equation", ("kernel type checker failed",)),
        ("guard-constructor-universe", ("incorrect number of universe levels universeConstructor",)),
        ("guard-replacement", ("kernel type checker failed",)),
        ("guard-universe", ("incorrect number of universe levels universal",)),
        ("guard-primitive", ("unreviewed primitives", "unreachableUncheckedFixture")),
    ):
        probe(mode, "Candidate", mode, errors)
    probe("forbidden", "Poison", "policy", ("forbidden axiom", "sorryAx"), "GuardTrusted")
    results = []
    for label in ("control", "policy", "renamed"):
        executable = tmp_path / label
        run(label + "-native", [str(prefix / "bin/leanc"), "-O1", "-Werror",
            "-Wl,--wrap=lean_alloc_small_object_core", "-o", str(executable), str(tmp_path / (label + ".c")),
            str(trusted_project / ".lake/build/ir/Consensus/Verifier/TailFold.c"),
            str(ROOT / "verifier/probes/tail-caller.c")])
        results.append(json.loads(run(label + "-caller", [str(executable)])))
    assert results[1] == results[2]
    assert all(row["checks"] == 37008 for row in results)
    for name in ("amber", "indigo", "coral", "jade", "constructor", "trailing"):
        assert results[0][name + "_small_allocations"] > 1000000
        assert results[1][name + "_small_allocations"] == 0
    assert results[0]["cobalt_small_allocations"] > 1000000
    assert results[1]["cobalt_small_allocations"] == 3084
    for name in ("saffron", "pearl"):
        assert results[0][name + "_small_allocations"] > 1000000
        assert results[1][name + "_small_allocations"] < results[0][name + "_small_allocations"]


def test_checked_early_returns_preserve_values_and_prefix_visits(trusted_project, tmp_path):
    """Actual production pass, authored data, independent values and native work counters.

    Nine concrete entries have native oracles; two universe fixtures are kernel-only.
    Fixed ABI names are safe unit aliases only, used to exercise the full fresh-IR gate.
    Predicate visits do not count unused-suffix reclamation or establish total complexity.
    """
    import hashlib
    import re

    prefix = verify.isolation.lean_prefix(ROOT)
    library = tmp_path / "lib"
    library.mkdir()
    paths = subprocess.run([str(prefix / "bin/lake"), "env", "printenv", "LEAN_PATH"],
                           cwd=trusted_project, text=True, capture_output=True, timeout=60, check=True)
    environment = {**os.environ, "LEAN_PATH": str(library) + os.pathsep + paths.stdout.strip(),
                   "PYTHONDONTWRITEBYTECODE": "1"}
    (tmp_path / "environment.json").write_text(json.dumps({
        "prefix": str(prefix), "LEAN_PATH": environment["LEAN_PATH"]}, indent=2) + "\n")
    commands = []

    def digest(path):
        return hashlib.sha256(path.read_bytes()).hexdigest()

    def run(label, args, errors=(), timeout=90):
        result = subprocess.run(args, cwd=tmp_path, env=environment,
                                text=True, capture_output=True, timeout=timeout)
        output = result.stdout + result.stderr
        log = tmp_path / (label + ".log")
        log.write_text(output)
        commands.append({"label": label, "argv": args, "returncode": result.returncode,
                         "log_sha256": digest(log)})
        (tmp_path / "commands.json").write_text(json.dumps(commands, indent=2) + "\n")
        if errors:
            assert result.returncode != 0 and all(error in output for error in errors), output
            assert "negative guard unexpectedly accepted" not in output, output
        else:
            assert result.returncode == 0, output
        return output

    def build(name, text, emit_c=False):
        source = tmp_path / (name + ".lean")
        source.write_text(text)
        command = [str(prefix / "bin/lean"), "--trust=0", "-M", "4096",
                   "-o", str(library / (name + ".olean"))]
        if emit_c:
            command.extend(["-c", str(tmp_path / (name + ".c"))])
        run(name + "-build", [*command, str(source)])

    build("Replay", (ROOT / "verifier/Replay.lean").read_text())
    build("FixtureWork", (ROOT / "verifier/probes/EarlyWork.lean").read_text(), True)
    build("FixtureTrusted", (ROOT / "verifier/probes/EarlyTrusted.lean").read_text(), True)
    build("EarlyReplay", (ROOT / "verifier/probes/EarlyReplay.lean").read_text())
    candidate = (ROOT / "verifier/probes/EarlyCandidate.lean").read_text()
    build("Candidate", candidate)
    renames = {"amber": "umber", "cobalt": "ochre", "indigo": "sienna", "universal": "polymorphic",
               "coral": "teal", "jade": "violet", "saffron": "scarlet", "universeConstructor": "universeRenamed",
               "pearl": "silver", "trailingMajor": "trailingRenamed", "chartreuse": "vermillion",
               "Shade": "Tint", "missing": "absent", "entry": "single", "two": "double",
               "searchPredicate": "renamedPredicate"}
    renamed = re.sub(r"\b(?:" + "|".join(renames) + r")\b", lambda match: renames[match[0]], candidate)
    build("Renamed", renamed)
    build("GuardTrusted", "import FixtureTrusted\ndef poisonValue : Nat := by sorry\n")
    build("Poison", "import GuardTrusted\ndef amber : List Nat → Nat\n"
                   " | [] => poisonValue\n | x :: xs => if x == 0 then poisonValue else amber xs\n")
    compiled = {str(path.relative_to(library)): digest(path) for path in library.iterdir() if path.is_file()}
    (tmp_path / "compiled-inputs.json").write_text(json.dumps(compiled, indent=2) + "\n")

    def probe(label, module, mode, errors=(), trusted_module=None):
        cfile = tmp_path / (label + ".c")
        assert not cfile.exists()
        args = [str(library / (module + ".olean")), str(cfile), mode]
        if trusted_module:
            args.append(trusted_module)
        invocation = tmp_path / (label + ".lean")
        invocation.write_text("import EarlyReplay\n#eval runEarlyFixture " + json.dumps(args) + "\n")
        output = run(label + "-replay", [str(prefix / "bin/lean"), "--trust=0", "-M", "4096", str(invocation)], errors)
        assert compiled == {str(path.relative_to(library)): digest(path) for path in library.iterdir() if path.is_file()}
        if errors:
            assert not cfile.exists()
            return None
        assert cfile.is_file() and "FULL-FRESH-IR " in output
        assert "audited executable closure of the simulator ABI:" in output
        rows = json.loads(next(line.removeprefix("REWRITES ") for line in output.splitlines()
                               if line.startswith("REWRITES ")))
        skips = re.findall(r"^EARLY-SKIP ([^:]+):", output, re.M)
        return rows, skips

    selected = ["amber", "chartreuse", "cobalt", "coral", "indigo", "jade", "pearl", "saffron",
                "trailingMajor", "universal", "universeConstructor"]
    unsupported = ["changedFixed", "deeper", "dependentFixed", "dependentResult", "dependentTrailing",
                   "derivedTrailing", "duplicate", "duplicateBelow", "escaped", "escapedTrailing",
                   "hiddenCapture", "ihCondition", "indexedMajor", "mutualMajor", "nestedMajor", "nonzero",
                   "post", "recursiveMajor", "sortResult", "tailCondition", "tailReturn", "tailScrutinee"]
    selections = {}
    for label, module, mode, expected in (
        ("control", "Candidate", "control", []),
        ("policy", "Candidate", "policy", selected),
        ("renamed", "Renamed", "policy", sorted(renames.get(name, name) for name in selected)),
    ):
        rows, skips = probe(label, module, mode)
        assert [row["source"] for row in rows] == expected
        assert skips == (unsupported if mode == "policy" else [])
        selections[label] = {"selected": rows, "skipped": skips}
    for mode, errors in (
        ("guard-collision", ("tail-fold compiler collision",)),
        ("guard-equation", ("kernel type checker failed",)),
        ("guard-cons-equation", ("kernel type checker failed",)),
        ("guard-constructor-universe", ("incorrect number of universe levels universeConstructor",)),
        ("guard-replacement", ("kernel type checker failed",)),
        ("guard-universe", ("incorrect number of universe levels universal",)),
        ("guard-primitive", ("unreviewed primitives", "unreachableUncheckedFixture")),
    ):
        probe(mode, "Candidate", mode, errors)
    probe("forbidden", "Poison", "policy", ("forbidden axiom", "sorryAx"), "GuardTrusted")
    shutil.copyfile(trusted_project / ".lake/build/ir/Consensus/Verifier/TailFold.c", tmp_path / "TrustedTailFold.c")
    shutil.copyfile(ROOT / "verifier/probes/early-caller.c", tmp_path / "caller.c")
    hooks = ["predicate", "continuationGate", "defaultCalc", "returnCalc", "unusedCalc",
             "defaultGate", "returnGate", "unusedGate"]
    results = []
    for label in ("control", "policy", "renamed"):
        objects = []
        for unit in (label, "FixtureWork", "FixtureTrusted", "TrustedTailFold", "caller"):
            obj = tmp_path / (label + "-" + unit + ".o")
            run(label + "-" + unit + "-compile", [str(prefix / "bin/leanc"), "-O1", "-Werror", "-c",
                str(tmp_path / (unit + ".c")), "-o", str(obj)])
            objects.append(str(obj))
        executable = tmp_path / label
        run(label + "-link", [str(prefix / "bin/leanc"), "-O1", "-Werror",
            *[f"-Wl,--wrap=l_FixtureWork_{name}" for name in hooks], "-o", str(executable), *objects])
        owned = set()
        for unit in (label, "FixtureTrusted"):
            listing = run(label + "-" + unit + "-symbols", ["nm", "--defined-only",
                          str(tmp_path / (label + "-" + unit + ".o"))])
            owned.update(line.split()[-1] for line in listing.splitlines()
                         if len(line.split()) >= 3 and line.split()[-2].lower() == "t")
        disassembly = run(label + "-disassembly", ["objdump", "-d", "--no-show-raw-insn", str(executable)])
        bodies = {}
        for block in re.split(r"(?m)^([0-9a-f]+ <[^>]+>:)\n", disassembly)[1:]:
            if re.fullmatch(r"[0-9a-f]+ <[^>]+>:", block):
                name = block.split("<", 1)[1].split(">", 1)[0]
                bodies[name] = ""
            else:
                bodies[name] = block
        sites = {hook: [] for hook in hooks}
        for name in sorted(owned):
            body = bodies.get(name, "")
            for hook in hooks:
                assert not re.search(r"\b(?:callq?|jmpq?)\s+[^\n]*<l_FixtureWork_" + re.escape(hook) + r"(?:>|\+)", body)
                lines = [line.strip() for line in body.splitlines() if re.search(
                    r"\b(?:callq?|jmpq?)\s+[^\n]*<__wrap_l_FixtureWork_" + re.escape(hook) + r">", line)]
                if lines:
                    sites[hook].append({"function": name, "instructions": lines})
        for hook in hooks:
            assert sites[hook], (label, hook, "missing owned interposed call")
            assert re.search(r"\b(?:callq?|jmpq?)\s+[^\n]*<l_FixtureWork_" + re.escape(hook) + r">",
                             bodies.get("__wrap_l_FixtureWork_" + hook, "")), (label, hook, "missing forwarding call")
        (tmp_path / (label + "-interposition.json")).write_text(json.dumps({
            "sites": sites, "wrappers": {hook: bodies["__wrap_l_FixtureWork_" + hook] for hook in hooks},
            "executable_sha256": digest(executable)}, indent=2) + "\n")
        args = [str(executable)] + ([] if label == "control" else ["require-prefix"])
        row = json.loads(run(label + "-caller", args))
        assert row["checks"] == 5895 and row["calibration_checks"] == 8
        results.append(row)
    assert results[1] == results[2] and results[1]["counter_checks"] == 47160
    assert results[0]["predicate"] > results[1]["predicate"]
    assert results[0]["default"] > results[1]["default"]
    (tmp_path / "fixture-report.json").write_text(json.dumps({
        "status": "PASS", "scope": "authored production-API unit fixture; not simulator ABI/runtime evidence",
        "selections": selections, "native": results, "concrete_exports": 9, "universal_kernel_only": 2}, indent=2) + "\n")
