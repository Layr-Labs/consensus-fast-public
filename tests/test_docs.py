from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def test_agents_and_claude_are_identical():
    assert (ROOT / "AGENTS.md").read_bytes() == (ROOT / "CLAUDE.md").read_bytes()


def test_comparator_declarations_are_the_audited_required_declarations():
    import json
    cfg = json.loads((ROOT / "verifier" / "comparator.json").read_text())
    audit = (ROOT / "Consensus" / "Verifier" / "Audit.lean").read_text()
    required = audit[audit.index("def requiredDeclarations"):audit.index('elab "audit_required_declarations"')]
    for name in cfg["theorem_names"] + cfg["definition_names"]:
        assert f"(`{name}," in required, name
    assert "audit_required_declarations" in (ROOT / "verifier" / "Challenge.lean.in").read_text()
