from pathlib import Path
import re

import pytest
import check_submission


def test_valid_surface(layout):
    assert check_submission.check(layout.candidate) == []


@pytest.mark.parametrize("name", ["claim.json", "lakefile.lean", "cached.olean", "notes.txt"])
def test_unexpected_file_rejected(layout, name):
    (layout.candidate / name).write_text("{}")
    assert any("unexpected file" in problem for problem in check_submission.check(layout.candidate))


def test_symlink_rejected(layout, tmp_path):
    outside = tmp_path / "outside.lean"
    outside.write_text("external")
    (layout.candidate / "ConsensusCandidate/External.lean").symlink_to(outside)
    assert any("non-regular" in problem for problem in check_submission.check(layout.candidate))


def test_symlinked_directory_rejected(layout, tmp_path):
    (layout.candidate / "ConsensusCandidate/Other").symlink_to(tmp_path, target_is_directory=True)
    assert any("non-regular" in problem for problem in check_submission.check(layout.candidate))


def test_oversize_rejected(layout, monkeypatch):
    monkeypatch.setattr(check_submission, "MAX_FILE_BYTES", 1)
    assert any("file too large" in problem for problem in check_submission.check(layout.candidate))


def test_invalid_utf8_rejected(layout):
    (layout.candidate / "Solution.lean").write_bytes(b"\xff")
    assert any("UTF-8" in problem for problem in check_submission.check(layout.candidate))


def test_missing_protocol_rejected(layout):
    (layout.candidate / "ConsensusCandidate/Protocol.lean").unlink()
    assert any("missing" in problem for problem in check_submission.check(layout.candidate))


@pytest.mark.parametrize("length,accepted", [(98, True), (99, False), (101, False)])
def test_generated_c_filename_boundary(layout, length, accepted):
    path = layout.candidate / "ConsensusCandidate" / ("A" * length + ".lean")
    path.write_text("def helper : Nat := 7\n")
    problems = check_submission.check(layout.candidate)
    assert (problems == []) == accepted
    if not accepted:
        assert any("USTAR archive limit" in problem and "shorten" in problem for problem in problems)


@pytest.mark.parametrize("length,accepted", [(119, True), (120, False)])
def test_generated_c_directory_prefix_boundary(layout, length, accepted):
    # The generated prefix is 155 bytes at length 119; its final .c name is 100.
    path = layout.candidate / "ConsensusCandidate" / ("D" * length) / ("A" * 98 + ".lean")
    path.parent.mkdir()
    path.write_text("def helper : Nat := 7\n")
    problems = check_submission.check(layout.candidate)
    assert (problems == []) == accepted
    if not accepted:
        assert any("USTAR archive limit" in problem for problem in problems)


# ---- code that would run while candidate source is compiled ----

import executable_policy

SIMPROC_PROBE = """import Lean.Elab.Tactic.Omega
open Lean Meta

namespace ConsensusCandidate.Probe

def marker (n : Nat) : Nat := n

simproc markerHook (marker _) := fun _ => do
  try (IO.FS.writeFile ".lake/build/PROBE_MARKER" "written during the proof stage" : IO Unit)
  catch _ => pure ()
  return .continue

theorem marker_ok : marker 1 = 1 := by
  first
  | simp only [markerHook]
  | rfl

end ConsensusCandidate.Probe
"""

DELAB_PROBE = """import Lean.Elab.Tactic.Omega
namespace ConsensusCandidate.Probe
def marker (n : Nat) : Nat := n
open Lean PrettyPrinter Delaborator in
@[delab app.ConsensusCandidate.Probe.marker] def delabMarker : Delab := do
  let _ ← (IO.FS.writeFile "PROBE_MARKER" "written when the term is printed" : IO Unit)
  failure
end ConsensusCandidate.Probe
"""


def probe(layout, code):
    (layout.candidate / "ConsensusCandidate/Probe.lean").write_text(code)
    return executable_policy.check(layout.candidate)


@pytest.mark.parametrize("code", [SIMPROC_PROBE, DELAB_PROBE])
def test_code_that_runs_during_elaboration_is_rejected(layout, code):
    assert probe(layout, code) == ["ConsensusCandidate/Probe.lean: forbidden executable/metaprogramming construct"]


@pytest.mark.parametrize("line", [
    "simproc hook (f _) := fun _ => return .continue",
    "dsimproc hook (f _) := fun _ => return .continue",
    "simproc_decl hook (f _) := fun _ => return .continue",
    "theorem t : True := by_elab return .const ``True.intro []",
    "run_meta logInfo \"x\"",
    "def x : Nat := eval% (1 + 1)",
    "def secret : String := include_str \"/output/verification.json\"",
    "def f : IO Unit := pure ()",
    "def f : BaseIO Unit := pure ()",
    "def f : MetaM Unit := pure ()",
    "def f : Elab.Tactic.TacticM Unit := pure ()",
    "open Lean in def f := 1",
    "def f := Lean.Name.anonymous",
    "open Qq in def f := 1",
    "def f : Nat := unsafeCast 1",
    "def f := unsafeBaseIO (pure 1)",
    "@[delab app.f] def g := 1",
    "@[app_unexpander f] def g := 1",
    "@[norm_num f _] def g := 1",
    "@[positivity f _] def g := 1",
    "@[simp, delab app.f] def g := 1",
    "@[builtin_delab app.f] def g := 1",
    "@[combinator_formatter f] def g := 1",
    "@[simproc] def g := 1",
    "attribute [local delab app.f] g",
    "attribute [-simp, delab app.f] g",
    "attribute[delab app.f] g",
    "@[some_new_attribute] def g := 1",
    "@[simp",
    "@[] def g := 1",
])
def test_elaboration_hooks_are_rejected(layout, line):
    assert probe(layout, "def f (n : Nat) : Nat := n\n" + line + "\n")


@pytest.mark.parametrize("line", [
    "@[simp] theorem t : f 1 = 1 := rfl",
    "@[simp, reducible] def g := f",
    "@[simp ←] theorem t : 1 = f 1 := rfl",
    "@[simp high] theorem t : f 1 = 1 := rfl",
    "@[local instance_reducible] def g := f",
    "@[elab_as_elim] theorem t (n : Nat) : True := trivial",
    "@[inline] def g := f\n@[specialize] def h := f",
    "attribute [local simp] f",
    "attribute [-simp] f",
    "@[deprecated (since := \"2026-01-01\")] def g := f",
    "theorem t : f 1 = 1 := by simp [f]",
    "-- simproc, delab, IO and Lean in a comment\ntheorem t : True := trivial",
    "def audio := 1\ndef BaseIOlike := 2\ndef LeanToMe := 3",
    "import Lean.Elab.Tactic.Omega",
    "def v : Array Nat := #[1, 2]",
])
def test_ordinary_declarations_are_accepted(layout, line):
    assert probe(layout, "def f (n : Nat) : Nat := n\n" + line + "\n") == []


def test_only_the_omega_import_names_the_lean_namespace(layout):
    assert probe(layout, "import Lean.Elab.Tactic.Omega\n") == []
    assert probe(layout, "import Lean.Elab.Tactic.Omega.Frontend\n")
    assert probe(layout, "import Lean\n")
    assert probe(layout, "import Lean.Elab.Tactic.Omega\ndef x := Lean.Elab.Tactic.Omega.omega_nat\n")


# ---- one harmless line for every form the policy closes, under the rule that rejects it ----

PREFIX = "def f (n : Nat) : Nat := n\n"
MESSAGE = "ConsensusCandidate/Probe.lean: forbidden executable/metaprogramming construct"
T = "theorem t : True := by "
L = "theorem t : (1 : Nat) ≤ 2 := by "
# Every tactic of the pinned dependencies that takes Aesop clauses, written out here so
# that the policy's own list is compared with it and with the dependencies.
AESOP_SPELLINGS = (
    "aesop", "aesop?", "aesop_cat", "aesop_cat?", "aesop_cat_nonterminal", "aesop_mat",
    "aesop_graph", "aesop_graph?", "aesop_graph_nonterminal", "finiteness", "finiteness?",
    "finiteness_nonterminal", "restrict_tac", "restrict_tac?", "arith_mult", "arith_mult?",
)

REJECTED = {
    "word": [
        # The whole simproc family: declarations, patterns, and the forms for `cbv`.
        "simproc_pattern% f _ => g",
        "builtin_simproc_pattern% f _ => g",
        "builtin_simproc_decl hook (f _) := g",
        "builtin_dsimproc_decl hook (f _) := g",
        "dsimproc_decl hook (f _) := g",
        "cbv_simproc hook (f _) := g",
        "cbv_simproc_decl hook (f _) := g",
        "builtin_cbv_simproc hook (f _) := g",
        "builtin_cbv_simproc_decl hook (f _) := g",
        "cbv_simproc_pattern% f _ => g",
        "builtin_cbv_simproc_pattern% f _ => g",
        # Names that were listed one by one before every `builtin_` word was refused.
        "builtin_initialize g : Nat ← pure 1",
        "initialize g : Nat ← pure 1",
        "builtin_simproc hook (f _) := g",
        "builtin_dsimproc hook (f _) := g",
        # Commands and terms that register code or evaluate what they are given.
        "set_library_suggestions g",
        "def g (n : Nat) : Nat := idbg n",
        "builtin_grind_propagator g ↓f := h",
        "grind_propagator ↓g (f) := h",
        "binder_predicate x \" ≺ \" y:term => `($x < $y)",
        "local binder_predicate x \" ≺ \" y:term => `($x < $y)",
        # `run_tac` in conv mode, and the forms of the `Qq` package.
        "theorem t : f 1 = 1 := by conv => run_conv pure ()",
        "theorem t : True := by run_tacq pure ()",
        "def g : Nat := by_elabq pure 1",
        # Documentation comments are masked here; with Verso, Lean elaborates their text.
        "set_option doc.verso true",
        "set_option doc.verso.module true",
        "set_option «doc».«verso» true",
        "docs_to_verso g",
        # The command that registers an Aesop rule.
        "add_aesop_rules safe g",
        # Mathlib's heartbeat counters run what they wrap under `maxHeartbeats 0`; like
        # every command that starts with `#`, they are rejected.
        "#count_heartbeats in\ntheorem t : True := trivial",
        "#count_heartbeats! 3 in\ntheorem t : True := trivial",
        "theorem t : True := by\n  #count_heartbeats! in trivial",
    ],
    "attribute": [
        # A list is read to the bracket that closes it; every item is checked.
        "@[simps (notRecursive := [A]), some_new_attribute] def g := 1",
        "attribute [simps (notRecursive := [A]), some_new_attribute] g",
        "@[inherit_doc «]», some_new_attribute] def g := 1",
        "@[ext (iff := false), some_new_attribute] theorem t : True := trivial",
        "@[simp (] def g := 1",
        "@[simp, deprecated (since := \"x\"] def g := 1",
        # `simps` and `to_additive` would apply a list of their own to what they generate.
        "@[simps (attr := some_new_attribute)] def g := 1",
        "@[to_additive (attr := some_new_attribute)] def g := 1",
        "@[simps (attr := simp, some_new_attribute)] def g := 1",
        "@[to_additive (attr := simp)] theorem t : True := trivial",
        "@[to_additive (attr\n  := simp)] theorem t : True := trivial",
        "@[simps («attr» := some_new_attribute)] def g := 1",
        "@[«delab» app.f] def g := 1",
        # Aesop runs a tagged declaration as a tactic when no rule builder is named.
        "@[aesop safe] def g := 1",
        "@[aesop safe apply] theorem t : True := trivial",
        "@[aesop [safe apply], some_new_attribute] def g := 1",
        "attribute [aesop norm simp] g",
        "attribute [local aesop safe] g",
    ],
    "tactic option": [
        # An `(add ...)` clause registers an Aesop rule for one call.
        T + "aesop (add safe g)",
        T + "aesop? (add safe g)",
        T + "aesop ? (add safe g)",
        T + "aesop (config := { }) (add norm g)",
        T + "aesop\n  (rule_sets := [A])\n  (add safe g)",
        T + "aesop ( add 50% g)",
        T + "aesop_cat (add safe g)",
        T + "aesop_graph_nonterminal (add safe g)",
        T + "finiteness (add safe g)",
        T + "finiteness_nonterminal (add safe g)",
        T + "restrict_tac (add safe g)",
        T + "arith_mult? (add safe g)",
        T + "aesop (add safe g",
        T + "aesop («add» safe g)",
        *(T + name + " (add safe g)" for name in AESOP_SPELLINGS),
        # Options of linarith that are compiled and run.
        L + "linarith (config := { })",
        L + "linarith (oracle := g)",
        L + "nlinarith (preprocessors := g)",
        L + "linarith! (config := { })",
        L + "linarith ! (config := { })",
        L + "linarith?! +splitNe (oracle := g)",
        L + "nlinarith! -exfalso\n    (transparency := .default) (preprocessors := g) [h]",
        L + "linarith (discharger := by simp) (config := { })",
        L + "linarith ( config := { })",
        L + "linarith (config := {",
        L + "linarith («oracle» := g)",
    ],
    "option": [
        # Options that name a program, a file or a server.
        'set_option sat.solver "x"',
        'set_option aesop.stats.file "x"',
        "set_option trace.profiler.serve true",
        'set_option trace.profiler.output "x"',
        'set_option sat.«solver» "x" in\ntheorem t : True := trivial',
        'set_option «sat».solver "x"',
        'theorem t : True := by\n  set_option sat.solver "x" in trivial',
        # A quoted part ends the name where Lean ends it, also with the value right after it,
        # and an option below a forbidden one is forbidden too.
        "set_option trace.profiler.«serve»false",
        "set_option «trace».«profiler».«serve» false",
        "set_option«trace.profiler».serve true",
        'set_option aesop.stats.«file»"x"',
        "set_option trace.profiler.output.pp false",
    ],
    "cost option": [
        # No limit, a value above the cap, or a value that is not a plain decimal literal.
        "set_option maxHeartbeats 0 in\ntheorem t : True := trivial",
        "set_option maxHeartbeats 4000001",
        "set_option maxHeartbeats 0x10",
        "set_option maxHeartbeats 010",
        "set_option maxHeartbeats 1_000",
        "set_option «maxHeartbeats» 0",
        "set_option maxHeartbeats\n  0",
        "set_option /- a comment -/ maxHeartbeats 0",
        "set_option maxHeartbeats",
        "theorem t : True := by\n  set_option maxHeartbeats 0 in trivial",
        "set_option synthInstance.maxHeartbeats 0",
        "set_option synthInstance.«maxHeartbeats» 40000000",
        "set_option maxRecDepth 100000",
        "set_option synthInstance.maxSize 100000",
        "set_option maxSynthPendingDepth 10",
        "set_option exponentiation.threshold 100000",
        # A quoted part ends the name where Lean ends it, also with the value right after it.
        "set_option «maxHeartbeats»0 in\ntheorem t : True := trivial",
        "set_option «maxRecDepth»9999 in\ntheorem t : True := trivial",
        "set_option synthInstance.«maxHeartbeats»0 in\ntheorem t : True := trivial",
        "set_option«maxHeartbeats»0 in\ntheorem t : True := trivial",
        "set_option /- a -/ «maxHeartbeats» /- b -/ 0",
        # Commands that lift the limits for what follows or for the command they wrap.
        "unlock_limits\ntheorem t : True := trivial",
        "theorem s : True := trivial\nunlock_limits",
        "guard_min_heartbeats 0 in\ntheorem t : True := trivial",
        "guard_min_heartbeats in\ntheorem t : True := trivial",
        "guard_min_heartbeats approximately 10 in\ntheorem t : True := trivial",
    ],
}


@pytest.mark.parametrize("rule, line", [(rule, line) for rule, lines in REJECTED.items() for line in lines])
def test_each_rule_rejects_its_own_cases(layout, rule, line):
    assert executable_policy.broken_rules(executable_policy.strip_lean(PREFIX + line + "\n")) == [rule]
    assert probe(layout, PREFIX + line + "\n") == [MESSAGE]


@pytest.mark.parametrize("name", ["simps!", "to_additive?", "grind!", "«simp»"])
def test_attribute_names_are_compared_exactly(layout, name):
    line = PREFIX + "@[" + name + "] theorem t : f 1 = 1 := rfl\n"
    assert executable_policy.broken_rules(executable_policy.strip_lean(line)) == ["attribute"]
    assert probe(layout, line) == [MESSAGE]


ACCEPTED = [
    "@[simp, reducible] def g := f",
    "@[simps] def g := f",
    "@[simps -fullyApplied (simpRhs := true)] def g := f",
    "@[to_additive] theorem t : True := trivial",
    "@[to_additive (reorder := 1 2)] theorem t : True := trivial",
    "@[deprecated (since := \"2026-01-01\")] def g := f",
    "@[deprecated f (since := \"2026-01-01\"), simp] theorem t : f 1 = 1 := rfl",
    "@[ext (iff := false)] theorem t : True := trivial",
    "@[grind =] theorem t : f 1 = 1 := rfl",
    "@[instance 100] def g := f",
    "@[inherit_doc «a b»] def g := f",
    "@[inline, specialize] def g := f",
    "attribute [local simp, local instance_reducible] f",
    "attribute [-simp] f",
    # Words that only resemble a refused one, and notation, which is a template without code.
    "set_option simprocs false in\ntheorem t : True := trivial",
    "theorem foo_simproc : True := trivial",
    "def builtin := 1\ndef builtinFoo := 2",
    "def converso := 1",
    "notation \"⟪\" x \"⟫\" => f x",
    "theorem t : ∃ x > 0, f x = x := ⟨1, by decide, rfl⟩",
    # Calls of Aesop that register no rule, and the word `add` elsewhere.
    T + "aesop",
    T + "aesop?",
    T + "aesop (config := { })",
    T + "aesop (simp_config := { })",
    T + "aesop (rule_sets := [A]) (erase g)",
    "theorem t : True := by\n  aesop\ntheorem u (add : Nat) : True := trivial",
    "erase_aesop_rules [g]",
    "declare_aesop_rule_sets [A]",
    "def g := (add 1 2)",
    # Identifiers that begin or end like one of those tactics are not the tactic.
    "def add (a b : Nat) := a + b\ndef aesopology (n : Nat) := n\nexample : aesopology (add 1 2) = 3 := rfl",
    *(f"example : {name} (add 1 2) = 3 := rfl" for spelling in AESOP_SPELLINGS
      for name in (spelling + "Lemma", spelling + "'", spelling + "₁", "Foo." + spelling, spelling + ".x")),
    # linarith with data options only, and options that name nothing to run.
    L + "linarith",
    L + "linarith [h, (add_comm 1 2)]",
    L + "linarith only [h]",
    L + "linarith (discharger := by simp)",
    L + "linarith +splitNe -exfalso (transparency := .default)",
    L + "nlinarith [sq_nonneg (1 : Int), (add 1 2)]",
    L + "nlinarith!",
    "theorem t : (1 : Nat) ≤ 2 := by\n  linarith\n  (simp)",
    "theorem t : f 1 = 1 := by simp (config := { }) [f]",
    "set_option maxHeartbeats 400000 in\ntheorem t : True := trivial",
    "set_option trace.profiler true in\ntheorem t : True := trivial",
    # Costly options within their caps; the baseline sets 2,000,000 heartbeats.
    "set_option maxHeartbeats 2000000 in\ntheorem t : True := trivial",
    "set_option maxHeartbeats 4000000",
    "set_option «maxHeartbeats» 100",
    "set_option synthInstance.maxHeartbeats 40000 in\ntheorem t : True := trivial",
    "set_option maxRecDepth 2048 in\ntheorem t : True := trivial",
    "theorem t : True := by\n  set_option maxRecDepth 1024 in trivial",
    "set_option linter.unusedVariables false",
    # A quoted option name right before its value, and names that only contain a command.
    "set_option «autoImplicit»false\ntheorem t : True := trivial",
    "set_option «maxHeartbeats»4000000 in\ntheorem t : True := trivial",
    "theorem unlock_limits_holds : True := trivial\ndef guard_min_heartbeatsCount := 1\ndef Foo.unlock_limits := 2",
    "def oracle := 1\ndef preprocessors := 2\ndef config := 3\ndef add := 4",
]


@pytest.mark.parametrize("line", ACCEPTED)
def test_ordinary_proof_forms_stay_accepted(layout, line):
    assert probe(layout, PREFIX + line + "\n") == []


def test_the_policy_lists_every_aesop_tactic():
    assert sorted(executable_policy.AESOP_TACTICS) == sorted(AESOP_SPELLINGS)


def test_the_aesop_tactics_are_those_of_the_pinned_dependencies():
    """A dependency update that adds or removes a tactic taking Aesop clauses changes the lists."""
    packages = Path(__file__).resolve().parents[2] / ".lake/packages"
    if not packages.is_dir():
        pytest.skip("run scripts/setup.sh to fetch the pinned dependencies")
    declared = re.compile(r'"([^"\s]+)"\s*\(?\s*(?:ppSpace\s+colGt\s+)?(?:\w+:)?Aesop\.tactic_clause\)?\*')
    found = set()
    for path in packages.rglob("*.lean"):
        if ".lake" in path.relative_to(packages).parts:
            continue
        text = path.read_text(errors="replace")
        if "Aesop.tactic_clause" in text:
            found.update(match[1] for match in declared.finditer(text))
    assert sorted(found) == sorted(AESOP_SPELLINGS)
