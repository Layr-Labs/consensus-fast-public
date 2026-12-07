"""Compile organizer-owned regressions for the imported Byzantine CRH contract."""
import os
from pathlib import Path
import subprocess

import pytest

ROOT = Path(__file__).resolve().parents[2]
pytestmark = pytest.mark.skipif(os.environ.get("RUN_LEAN_TESTS") != "1",
                                reason="set RUN_LEAN_TESTS=1 after building Lean dependencies")


def test_byzantine_requests_and_fair_trace_budget(tmp_path):
    source = tmp_path / "CrhRegression.lean"
    source.write_text(r"""
import Consensus

open Byzantine Semantics

-- A fresh digest cannot be fixed without an explicit request.
example (str : ByteString) (h : Digest) : ¬ CrhFixable CrhState.init str h := by
  simp [CrhFixable, CrhState.Requested, CrhState.init, CrhState.evalOf]

-- Either kind of request authorizes fixing the fresh digest.
example (nid : ℕ) (str : ByteString) (h : Digest) :
    CrhFixable (CrhState.init.byzCall nid str) str h := by
  simp [CrhFixable, CrhState.Requested, CrhState.init, CrhState.byzCall, CrhState.evalOf]

example (nid : ℕ) (str : ByteString) (h : Digest) :
    CrhFixable (CrhState.init.callEval nid str) str h := by
  simp [CrhFixable, CrhState.Requested, CrhState.init, CrhState.callEval, CrhState.evalOf]

-- Repeated queries and different Byzantine callers consume the same global budget.
example (st : CrhState) (n₁ n₂ : ℕ) (str : ByteString) :
    ((st.byzCall n₁ str).byzCall n₂ str).byzCalls.length = st.byzCalls.length + 2 := by
  simp [CrhState.byzCall, Nat.add_assoc]

-- The limit is inclusive; the next request crosses it even for a different caller.
example (st : CrhState) (nid : ℕ) (str : ByteString)
    (h : st.byzCalls.length = 2 ^ 128) :
    st.byzCalls.length ≤ 2 ^ 128 ∧ ¬ (st.byzCall nid str).byzCalls.length ≤ 2 ^ 128 := by
  simp [CrhState.byzCall, h]

section
variable [ConsensusInputConfig] [ConsensusParticipant] [ConsensusNodeAssump] [AsksConfig]

-- Byzantine queries are real network steps, rather than unrestricted digest fixing.
example (I : MvaImpl) (st : I.State) (nid : ℕ) (str : ByteString)
    (hp : nid ∈ participants) (hb : nodeIsByz nid = true) :
    I.LocalProbStep st [(I.doCrhByzCall nid str st, 1)] := .crhByzCall hp hb

-- Every admitted fair trace supplies the aggregate bound to the liveness proof.
example (I : MvaImpl) (m : ℕ → List (Dist I.State)) (bigStep smallStep : ℕ)
    (hf : FairNetworkTrace I m bigStep smallStep) :
    Always m (fun st => st.crh.byzCalls.length ≤ 2 ^ 128) := hf.crhByzBound
end
""")
    result = subprocess.run(["lake", "env", "lean", "--trust=0", str(source)],
                            cwd=ROOT, capture_output=True, text=True, timeout=180)
    assert result.returncode == 0, result.stdout + result.stderr
