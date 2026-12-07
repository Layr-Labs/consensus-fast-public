"""Generic declaration and executable-interface checks in temporary fixtures.

RUN_LEAN_TESTS=1 requires setup.sh first. These fixtures are maintainer-owned;
this test runner is not a security sandbox for arbitrary candidate metaprograms.
"""
import os
from pathlib import Path
import shutil
import subprocess

import pytest

import executable_policy

ROOT = Path(__file__).resolve().parents[2]
pytestmark = pytest.mark.skipif(os.environ.get("RUN_LEAN_TESTS") != "1",
                                reason="set RUN_LEAN_TESTS=1 after installing Lean dependencies")
IDLE = (Path(__file__).parent / "fixtures/Idle.lean").read_text()


def elaborate(tmp_path, body):
    source = tmp_path / "Fixture.lean"
    source.write_text("import Consensus\nimport Consensus.Verifier.Audit\n" + body)
    return subprocess.run(["lake", "env", "lean", "--trust=0", str(source)],
                          cwd=ROOT, text=True, capture_output=True, timeout=180)


def test_audit_accepts_allowed_proof(tmp_path):
    result = elaborate(tmp_path, IDLE + "\ntheorem allowed : True := trivial\naudit_decl allowed : True\n")
    assert result.returncode == 0, result.stdout + result.stderr


@pytest.mark.parametrize("certificate", [
    "theorem certificate : True := trivial",
    "theorem certificate (extra : False) : Consensus.Certificate submission := False.elim extra",
    "theorem certificate {extra : False} : Consensus.Certificate submission := False.elim extra",
    # Different protocol family (different local-state type); type mismatch precedes axiom audit.
    "axiom other : Consensus.Submission\naxiom certificate : Consensus.Certificate other",
])
def test_weaker_or_different_statement_is_rejected(tmp_path, certificate):
    result = elaborate(tmp_path, IDLE + "\nnamespace Consensus.Challenge\n"
        "def submission : Consensus.Submission := idleProtocol\n" + certificate +
        "\nend Consensus.Challenge\n"
        "audit_decl Consensus.Challenge.certificate : Consensus.Certificate Consensus.Challenge.submission\n")
    assert result.returncode != 0
    assert "declaration type mismatch" in result.stdout, result.stdout + result.stderr


@pytest.mark.parametrize("proof, axiom", [
    ("theorem rejected : True := by sorry", "sorryAx"),
    ("axiom rejected : True", "rejected"),
    ("theorem rejected : True := by native_decide", "native_decide.ax_"),
])
def test_axiom_audit_rejects_unsupported_proofs(tmp_path, proof, axiom):
    result = elaborate(tmp_path, proof + "\naudit_decl rejected : True\n")
    assert result.returncode != 0
    assert "forbidden axiom" in result.stdout and axiom in result.stdout, result.stdout + result.stderr


def test_frozen_contract_cannot_be_redeclared(tmp_path):
    result = elaborate(tmp_path, "def Consensus.Certificate (_ : Consensus.Submission) : Prop := True\n")
    assert result.returncode != 0
    assert "already been declared" in result.stdout, result.stdout + result.stderr


@pytest.mark.parametrize("different", [False, True])
def test_exported_term_must_equal_certified_term(tmp_path, different):
    other = IDLE.replace("idleProtocol", "otherProtocol").replace("Unit", "Nat").replace("fun _ => ()", "fun _ => 0")
    identity_check = next(line for line in (ROOT / "verifier/Challenge.lean.in").read_text().splitlines()
                          if line == "audit_protocol_identity")
    body = IDLE + "\n" + other + "\nnamespace Consensus.Challenge\n" \
        "def submission : Consensus.Submission := idleProtocol\nend Consensus.Challenge\n" \
        "namespace ConsensusCandidate\ndef protocol : Consensus.Submission := " + \
        ("otherProtocol" if different else "idleProtocol") + "\nend ConsensusCandidate\n"
    body += identity_check
    result = elaborate(tmp_path, body)
    assert (result.returncode == 0) is (not different), result.stdout + result.stderr


def test_a_quoted_option_name_ends_before_an_adjacent_value(tmp_path):
    """Lean reads `«autoImplicit»false` as the name `autoImplicit` and the value `false`, and
    so does the policy: the same spelling of a forbidden option is rejected
    (verifier/tests/test_policy.py), and this harmless one compiles and is accepted."""
    body = "set_option «autoImplicit»false\ntheorem probe_ran : True := trivial"
    result = elaborate(tmp_path, body)
    assert result.returncode == 0, result.stdout + result.stderr
    assert executable_policy.set_options(executable_policy.strip_lean(body)) == [("autoImplicit", "false")]
    assert executable_policy.broken_rules(executable_policy.strip_lean(body)) == []


def build_runtime():
    # Compile trusted organizer modules only; never read or build the live submission.
    built = subprocess.run(["lake", "build", "ConsensusSim.Runtime"], cwd=ROOT,
                           text=True, capture_output=True, timeout=600)
    assert built.returncode == 0, built.stdout + built.stderr


def test_runtime_references_no_candidate_declaration(tmp_path):
    """Every export but the binding lives in a module whose imports contain no candidate module."""
    build_runtime()
    body = "import ConsensusSim.Runtime\n" + r"""
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for module in env.header.moduleNames do
    if module.getRoot == `ConsensusCandidate || module == `Solution then
      throwError "the runtime imports the candidate module {module}"
  let exports := #[`nodeInit, `addValidVote, `propose, `handleMsg, `localStep, `send, `asksActivate, `asksDeal,
    `asksReconstruct, `asksCallEval, `crhCallEval, `asksDelivDeal, `asksDelivEval, `crhDelivEval, `tryReturn, `markReturned]
  for short in exports do
    let name := `ConsensusSim.Runtime ++ short
    unless (getExportNameFor? env name).isSome do
      throwError "{name} is not exported"
    unless env.getModuleFor? name == some `ConsensusSim.Runtime do
      throwError "{name} is not defined in the runtime"
  if (env.find? `ConsensusSim.Adapter.sessionNew).isSome then
    throwError "the binding exists without a candidate"
"""
    result = elaborate(tmp_path, body)
    assert result.returncode == 0, result.stdout + result.stderr


def lean_first(library: Path, *args: str):
    """`lean` with a fixture library before the project's modules on the search path."""
    return subprocess.run(["lake", "env", "sh", "-c", 'LEAN_PATH="$0:$LEAN_PATH" exec "$LEAN" "$@"',
                           str(library), *args], cwd=ROOT, text=True, capture_output=True, timeout=300)


def compile_modules(tmp_path, modules: dict) -> Path:
    """Compile fixture modules, in order, into a library that also holds the organizer's runtime.
    A module root such as `ConsensusSim` resolves to one search-path entry, so the library
    carries copies of the runtime's compiled modules next to a fixture adapter."""
    build_runtime()
    source, library = tmp_path / "src", tmp_path / "lib"
    (library / "ConsensusSim").mkdir(parents=True)
    for name in ("Parameters", "Runtime"):
        shutil.copy2(ROOT / ".lake/build/lib/lean/ConsensusSim" / f"{name}.olean", library / "ConsensusSim")
    for module, text in modules.items():
        path = Path(*module.split("."))
        (source / path).parent.mkdir(parents=True, exist_ok=True)
        (library / path).parent.mkdir(parents=True, exist_ok=True)
        (source / path).with_suffix(".lean").write_text(text)
        result = lean_first(library, "-R", str(source), "-o", str((library / path).with_suffix(".olean")),
                            str((source / path).with_suffix(".lean")))
        assert result.returncode == 0, module + "\n" + result.stdout + result.stderr
    return library


def run_audits(tmp_path, library: Path, commands: str):
    source = tmp_path / "Audits.lean"
    source.write_text("import Consensus\nimport Consensus.Verifier.Audit\nimport Solution\n"
                      "import ConsensusSim.Adapter\n" + commands)
    return lean_first(library, "--trust=0", str(source))


TEMPLATE_AUDITS = [line for line in (ROOT / "verifier/Challenge.lean.in").read_text().splitlines()
                   if line.startswith("audit_")]
CANDIDATE = "import Consensus\n" + IDLE + "\ndef ConsensusCandidate.protocol : Consensus.Submission := idleProtocol\n"
SOLUTION = """import Consensus
import ConsensusCandidate.Protocol
namespace Consensus.Challenge
def submission : Consensus.Submission := ConsensusCandidate.protocol
end Consensus.Challenge
"""
BINDING = """import ConsensusSim.Runtime
import ConsensusCandidate.Protocol
@[export sim_session_new]
def ConsensusSim.Adapter.sessionNew (n q w m samples _seed : UInt64) : ConsensusSim.Runtime.Session :=
  ConsensusSim.Runtime.sessionOf ConsensusCandidate.protocol n q w m samples
"""
# Declarations the starter's kind of submission makes: root namespaces of its own, private and
# hygienic names, an auxiliary definition under a required export, an organizer equation lemma
# that Lean realizes in the candidate module, and instances of organizer classes.
LEGITIMATE = """
namespace Das
def helper : Nat := 1
private def hidden : Nat := 2
theorem certificate_unfolds (s : Consensus.Submission) (h : Consensus.Certificate s) :
    Consensus.Certificate s := by
  rw [Consensus.Certificate] at h ⊢
  exact h
end Das
namespace MvaImplWithRBC
instance : Inhabited Consensus.Submission := ⟨idleProtocol⟩
end MvaImplWithRBC
"""


def test_template_runs_only_audits_without_arguments():
    lines = [line for line in (ROOT / "verifier/Challenge.lean.in").read_text().splitlines()
             if line and not line.startswith(("import ", "/-!", " ", "types", "what"))]
    assert TEMPLATE_AUDITS == ["audit_required_declarations", "audit_protocol_identity",
                               "audit_adapter_binding", "audit_organizer_namespaces",
                               "audit_executable_closure"]
    assert all(line in TEMPLATE_AUDITS for line in lines), lines


def test_audits_accept_the_real_adapter_over_a_legitimate_candidate(tmp_path):
    adapter = (ROOT / "simulator/adapter/ConsensusSim/Adapter.lean").read_text()
    library = compile_modules(tmp_path, {
        "ConsensusCandidate.Protocol": CANDIDATE + LEGITIMATE.replace("import Consensus\n", ""),
        "Solution": SOLUTION.replace("def submission : Consensus.Submission := ConsensusCandidate.protocol",
                                     "def submission : Consensus.Submission := go\nwhere go := ConsensusCandidate.protocol"),
        "ConsensusSim.Adapter": adapter})
    result = run_audits(tmp_path, library, "\n".join(TEMPLATE_AUDITS[1:]) + "\n")
    assert result.returncode == 0, result.stdout + result.stderr
    for report in ("audited certified/exported protocol identity", "audited adapter binding sim_session_new",
                   "audited organizer namespaces of 2 candidate modules", "audited executable closure"):
        assert report in result.stdout, result.stdout


def test_required_declarations_audit_rejects_an_admitted_certificate(tmp_path):
    library = compile_modules(tmp_path, {
        "ConsensusCandidate.Protocol": CANDIDATE,
        "Solution": SOLUTION.replace("end Consensus.Challenge",
                                     "theorem certificate : Consensus.Certificate submission := sorry\n"
                                     "end Consensus.Challenge"),
        "ConsensusSim.Adapter": BINDING})
    result = run_audits(tmp_path, library, "\n".join(TEMPLATE_AUDITS) + "\n")
    assert result.returncode != 0
    assert "forbidden axiom in Consensus.Challenge.certificate: sorryAx" in result.stdout, result.stdout
    # Lean goes on with the next command after an error; the run as a whole fails.
    assert "audited required declarations" not in result.stdout, result.stdout


@pytest.mark.parametrize("certificate, message", [
    ("theorem certificate : True := trivial", "declaration type mismatch for Consensus.Challenge.certificate"),
    ("theorem certificate (extra : False) : Consensus.Certificate submission := False.elim extra",
     "declaration type mismatch for Consensus.Challenge.certificate"),
    ("", "missing required declaration Consensus.Challenge.certificate"),
])
def test_required_declarations_audit_rejects_other_statements(tmp_path, certificate, message):
    body = CANDIDATE.replace("import Consensus\n", "") + "\nnamespace Consensus.Challenge\n" \
        "def submission : Consensus.Submission := idleProtocol\n" + certificate + "\nend Consensus.Challenge\n" \
        "audit_required_declarations\n"
    result = elaborate(tmp_path, body)
    assert result.returncode != 0
    assert message in result.stdout, result.stdout + result.stderr


@pytest.mark.parametrize("declaration, name", [
    ("def Consensus.extra : Nat := 0", "Consensus.extra"),
    ("namespace ConsensusSim.Runtime\ndef helper : Nat := 0\nend ConsensusSim.Runtime", "ConsensusSim.Runtime.helper"),
    ("theorem Consensus.Challenge.extra : True := trivial", "Consensus.Challenge.extra"),
    ("private def Consensus.hidden : Nat := 0", "Consensus.hidden"),
    ("namespace Das\ndef _root_.Consensus.viaRoot : Nat := 0\nend Das", "Consensus.viaRoot"),
    ("instance Consensus.instExtra : Inhabited Nat := ⟨0⟩", "Consensus.instExtra"),
    ("structure ConsensusSim.Extra where\n  x : Nat", "ConsensusSim.Extra"),
])
def test_namespace_audit_rejects_candidate_declarations_in_organizer_namespaces(tmp_path, declaration, name):
    library = compile_modules(tmp_path, {
        "ConsensusCandidate.Protocol": CANDIDATE + declaration + "\n", "Solution": SOLUTION,
        "ConsensusSim.Adapter": BINDING})
    result = run_audits(tmp_path, library, "audit_organizer_namespaces\n")
    assert result.returncode != 0
    assert "candidate module ConsensusCandidate.Protocol declares " + name in result.stdout, \
        result.stdout + result.stderr


# A protocol whose initial node state is `probe n`, so the compiled code of `probe` runs.
PROBE_CANDIDATE = "import Consensus\n{probe}\n" + IDLE.replace("idleProtocol", "probeProtocol") \
    .replace("Unit", "Nat").replace("nodeInit := fun _ => ()", "nodeInit := fun n => probe n") \
    .replace("fun _ => ()", "fun _ => 0") + \
    "\ndef ConsensusCandidate.protocol : Consensus.Submission := probeProtocol\n"

def test_executable_closure_accepts_reviewed_arithmetic(tmp_path):
    probe = "def probe (n : Nat) : Nat := n * n + n / 2 % 3 + (n.toUInt64 ^^^ 5).toNat"
    library = compile_modules(tmp_path, {"ConsensusCandidate.Protocol": PROBE_CANDIDATE.replace("{probe}", probe),
                                         "Solution": SOLUTION, "ConsensusSim.Adapter": BINDING})
    result = run_audits(tmp_path, library, "audit_executable_closure\n")
    assert result.returncode == 0, result.stdout + result.stderr
    assert "audited executable closure of the simulator ABI" in result.stdout, result.stdout


def test_pinned_organizer_c_is_what_the_compiler_emits_without_candidate_code():
    """The package check compares the organizer's extracted C with simulator/ORGANIZER_C.json.
    The pins must be the output of the pinned compiler on the organizer's sources alone."""
    result = subprocess.run(["python3", str(ROOT / "simulator/pin_organizer_c.py"), "--check"],
                            cwd=ROOT, text=True, capture_output=True, timeout=1500)
    assert result.returncode == 0, result.stdout + result.stderr
    assert "organizer modules match their pins" in result.stdout


def test_identifiers_that_resemble_aesop_tactics_compile_and_are_accepted(tmp_path):
    """With Aesop's tactics in scope, Lean reads these names as identifiers, so the
    policy accepts their application to `(add ...)`. The Mathlib modules that declare
    the other tactics taking Aesop clauses are not among the prebuilt ones."""
    names = [name for spelling in executable_policy.AESOP_TACTICS
             for name in (spelling + "Lemma", spelling + "'", spelling + "₁", "Foo." + spelling, spelling + ".x")]
    source = tmp_path / "Fixture.lean"
    source.write_text("import Aesop\nnamespace ConsensusCandidate.PolicyProbe\ndef add (a b : Nat) := a + b\n"
                      + "".join(f"def {name} (n : Nat) := n\nexample : {name} (add 1 2) = 3 := rfl\n" for name in names)
                      + "end ConsensusCandidate.PolicyProbe\n")
    result = subprocess.run(["lake", "env", "lean", "--trust=0", str(source)],
                            cwd=ROOT, text=True, capture_output=True, timeout=180)
    assert result.returncode == 0, result.stdout + result.stderr
    assert executable_policy.broken_rules(executable_policy.strip_lean(source.read_text())) == []
