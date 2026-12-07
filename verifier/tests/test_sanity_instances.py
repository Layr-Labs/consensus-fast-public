"""The organizer sanity proofs cover a Byzantine participant and two values.

``ConsensusTests.lean`` checks the fixed requirements on two examples. The first has one
honest participant and one value. The second, ``ConsensusTests.F1``, has four participants,
of which participant 3 is Byzantine, and Boolean values. These tests keep the second one in
place and pin what its theorems say.
"""
import os
from pathlib import Path
import re
import subprocess

import pytest

import executable_policy

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "ConsensusTests.lean"
needs_lean = pytest.mark.skipif(os.environ.get("RUN_LEAN_TESTS") != "1",
                                reason="set RUN_LEAN_TESTS=1 after building Lean dependencies")

# Boolean values, 3f + 1 = 4 participants with f = 1, participant 3 Byzantine.
INSTANCE = ("⟨Bool, inferInstance⟩", "standardParticipant 1", "standardCommittee 1",
            "if n = 3 then .byzantine else .honest")
THEOREMS = ("input_execution", "never_return_fails", "any_value_can_be_chosen",
            "echo_disagrees", "echo_has_no_refinement", "stubborn_agrees",
            "stubborn_has_no_refinement", "premises_satisfiable", "silent_safe_not_live",
            "no_certificate_of_never_return")
ADMISSIONS = ("sorry", "admit", "axiom", "native_decide", "unsafe", "opaque", "implemented_by")

# Lean checks every statement below against the compiled declaration of the same name, and
# walks its dependencies for axioms. The file is outside `ConsensusTests.F1`, so the
# instances of the first example are the ambient ones. The first block therefore names
# every instance. The second block selects the instances of `F1` again, after it has shown
# that they are the ones of `F1.parameters` and `F1.faults`.
AUDIT = r"""
import ConsensusTests
import Consensus.Verifier.Audit

open Semantics Byzantine

example : ConsensusTests.F1.parameters.f = 1 := rfl
example : @ConsensusVal ConsensusTests.F1.parameters.input = Bool := rfl
example : ConsensusTests.F1.faults.assignment.nodeAssump 0 = NodeType.honest := rfl
example : ConsensusTests.F1.faults.assignment.nodeAssump 1 = NodeType.honest := rfl
example : ConsensusTests.F1.faults.assignment.nodeAssump 2 = NodeType.honest := rfl
example : ConsensusTests.F1.faults.assignment.nodeAssump 3 = NodeType.byzantine := rfl

audit_decl ConsensusTests.F1.no_certificate_of_never_return :
  ∀ (submission : Consensus.Submission),
    (∀ n s, @MvaImpl.tryReturn ConsensusTests.F1.parameters.input
      (submission ConsensusTests.F1.parameters) n s = none) → ¬ Consensus.Certificate submission

example : ConsensusTests.F1.parameters.input = ConsensusTests.F1.input := rfl
example : standardParticipant ConsensusTests.F1.parameters.f = ConsensusTests.F1.part := rfl
example : ConsensusTests.F1.parameters.asks = ConsensusTests.F1.asks := rfl
example : ConsensusTests.F1.faults.assignment = ConsensusTests.F1.assump := rfl

attribute [local instance high] ConsensusTests.F1.input ConsensusTests.F1.part
  ConsensusTests.F1.committee ConsensusTests.F1.assump ConsensusTests.F1.asks

example : participants = [0, 1, 2, 3] := by decide
example : ConsensusTests.F1.ready.proposals = [(2, true), (1, false), (0, true)] := rfl
example (n : ℕ) (s : Option ConsensusVal) : ConsensusTests.F1.silent.tryReturn n s = none := rfl
example (n : ℕ) (s : Option ConsensusVal) : ConsensusTests.F1.echo.tryReturn n s = s := rfl
example (n : ℕ) (s : Option ConsensusVal) :
    ConsensusTests.F1.stubborn.tryReturn n s = some true := rfl

audit_decl ConsensusTests.F1.any_value_can_be_chosen :
  ∀ (st : MvaState), st.value = none → ∀ (v : ConsensusVal),
    mvaProbLSem.Reachable [(st, 1)] [((st.propose 3 v).setValue v, 1)]

audit_decl ConsensusTests.F1.input_execution :
  ∀ {I : MvaImpl} (R : MvaRefinement I),
    ∃ (m : ℕ → List (Dist I.State)) (mM : ℕ → List (Dist MvaState)),
      m 0 = [[(ConsensusTests.F1.seed I, 1)]] ∧ FairNetworkTrace I m 1 1 ∧
      SegmentTrace mvaProbSem mM ∧ SgtRefinement m mM R.refine ∧
      Always mM Consensus.AllProposed ∧ ∀ d, BoundedEventual mM Consensus.ValidationSpread d

audit_decl ConsensusTests.F1.never_return_fails :
  ∀ {I : MvaImpl} (R : MvaRefinement I),
    (∀ n s, I.tryReturn n s = none) → ¬ Consensus.Termination I R

audit_decl ConsensusTests.F1.echo_disagrees : ¬ Consensus.Agreement ConsensusTests.F1.echo

audit_decl ConsensusTests.F1.echo_has_no_refinement :
  MvaRefinement ConsensusTests.F1.echo → False

audit_decl ConsensusTests.F1.stubborn_agrees : Consensus.Agreement ConsensusTests.F1.stubborn

audit_decl ConsensusTests.F1.stubborn_has_no_refinement :
  MvaRefinement ConsensusTests.F1.stubborn → False

audit_decl ConsensusTests.F1.premises_satisfiable :
  ∃ (I : MvaImpl) (R : MvaRefinement I) (m : ℕ → List (Dist I.State))
    (mM : ℕ → List (Dist MvaState)),
    FairNetworkTrace I m 1 1 ∧ SegmentTrace mvaProbSem mM ∧ SgtRefinement m mM R.refine ∧
    Always mM Consensus.AllProposed ∧ ∀ d, BoundedEventual mM Consensus.ValidationSpread d

audit_decl ConsensusTests.F1.silent_safe_not_live :
  Consensus.Agreement ConsensusTests.F1.silent ∧
    Consensus.Validity ConsensusTests.F1.silent ConsensusTests.F1.silentRefinement ∧
    ¬ Consensus.Termination ConsensusTests.F1.silent ConsensusTests.F1.silentRefinement
"""


def code() -> str:
    """The file with comments and string literals blanked."""
    return executable_policy.strip_lean(SOURCE.read_text(encoding="utf-8"))


def second_example() -> str:
    text = code()
    start = text.index("namespace F1")
    return text[start:text.index("end F1", start)]


def test_sanity_proofs_cover_a_byzantine_participant_and_two_values():
    block = second_example()
    for fragment in INSTANCE:
        assert fragment in block, fragment
    for name in THEOREMS:
        assert re.search(rf"^theorem {name}\b", block, re.M), name


def test_sanity_proofs_admit_nothing():
    text = code()
    for word in ADMISSIONS:
        assert not re.search(rf"\b{word}\b", text), word
    # A command such as `#exit` would end the file before the proofs that follow it.
    assert not re.search(r"#[A-Za-z_]", text)


@needs_lean
def test_f1_statements_are_exact_and_axiom_clean(tmp_path):
    source = tmp_path / "SanityF1.lean"
    source.write_text(AUDIT, encoding="utf-8")
    result = subprocess.run(["lake", "env", "lean", "--trust=0", str(source)],
                            cwd=ROOT, capture_output=True, text=True, timeout=180)
    assert result.returncode == 0, result.stdout + result.stderr
    for name in THEOREMS:
        assert f"audited ConsensusTests.F1.{name};" in result.stdout, name
