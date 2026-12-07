#!/usr/bin/env python3
"""Isolated exact-certificate checking and extraction of the same protocol term."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import shutil
import sys
import uuid
import subprocess
import tarfile
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from common import contract_digest, digest_paths, exit_code, write_json
import check_submission
import executable_policy
import isolation
import stage_artifacts
sys.path.insert(0, str(ROOT / "simulator"))
import protocol_package

TRUSTED_FILES = ("lean-toolchain", "lakefile.lean", "lake-manifest.json",
                 "Consensus.lean", "ConsensusTests.lean")
# What each command of verifier/Challenge.lean.in reports when its audit passes. The audit
# stage must exit 0 and report every one of them.
AUDIT_REPORTS = ("audited required declarations", "audited certified/exported protocol identity",
                 "audited adapter binding", "audited organizer namespaces",
                 "audited executable closure")
# The wall-clock budget of the extraction stage.
EXTRACTION_SECONDS = 1250


def missing_audit_reports(log: Path) -> list[str]:
    """The audit reports that start no line of the audit log. Lean prints an information
    message of the file it checks without a position."""
    text = log.read_text(errors="replace")
    return [report for report in AUDIT_REPORTS if not re.search("^" + re.escape(report), text, re.M)]


def require_audit_reports(log: Path) -> None:
    missing = missing_audit_reports(log)
    if missing:
        raise ValueError(f"the audit did not report: {', '.join(missing)}; see {log.name}")


def build_project(trusted: Path, submission: Path, work: Path) -> Path:
    project = work / "project"
    project.mkdir(parents=True, exist_ok=False)
    for name in TRUSTED_FILES:
        shutil.copy2(trusted / name, project / name)
    shutil.copytree(trusted / "Consensus", project / "Consensus")
    # Keep the source layout identical to the srcDir entries in lakefile.lean.
    shutil.copytree(submission, project / "submission")
    shutil.copy2(trusted / "verifier/Challenge.lean.in", project / "Consensus/Challenge.lean")
    shutil.copytree(trusted / "simulator/adapter", project / "simulator/adapter")
    # Only organizer package configuration is cached; no candidate .olean is accepted.
    config = trusted / ".lake/config"
    if config.is_dir():
        shutil.copytree(config, project / ".lake/config")
    # No candidate .olean files or candidate-provided Lake configuration are accepted.
    return project


def trusted_project(trusted: Path, work: Path) -> Path:
    """A separate source/build tree that never contains candidate modules."""
    target = work / "trusted-project"
    target.mkdir()
    for name in TRUSTED_FILES:
        shutil.copy2(trusted / name, target / name)
    shutil.copytree(trusted / "Consensus", target / "Consensus")
    shutil.copytree(trusted / "simulator/adapter", target / "simulator/adapter")
    (target / "simulator/adapter/ConsensusSim/Adapter.lean").unlink()
    if (trusted / ".lake/config").is_dir():
        shutil.copytree(trusted / ".lake/config", target / ".lake/config")
    return target


def check_proof(trusted: Path, project: Path, work: Path) -> dict:
    """Replay exact certificate/term identity and regenerate the executable from checked declarations.

    `stage_seconds` gives the wall time of every isolated stage that started, also when
    one failed or ran out of time.
    """
    seconds: dict[str, float] = {}

    def run(stage: str, argv: list[str], mounts: list, log: Path, timeout: int) -> None:
        start = time.monotonic()
        try:
            isolation.run(trusted, work, stage, argv, mounts, log, timeout=timeout)
        finally:
            seconds[stage] = round(time.monotonic() - start, 1)

    try:
        image_id = isolation.image(trusted)
        outputs = {stage: work / (stage + "-output")
                   for stage in ("trusted", "proof", "replay", "audit", "extract")}
        for output in outputs.values():
            output.mkdir()
        frozen = (*TRUSTED_FILES, "Consensus", "simulator/adapter", "submission")
        before = digest_paths(project, frozen)
        tools = trusted_project(trusted, work)
        organizer_modules = ["Consensus"] + sorted(
            ".".join(p.relative_to(tools).with_suffix("").parts)
            for p in (tools / "Consensus").rglob("*.lean"))
        organizer_modules += ["ConsensusSim.Parameters", "ConsensusSim.Runtime"]
        run("trusted", ["lake", "build", *("+" + m + ":c" for m in organizer_modules)],
            isolation.project_mounts(trusted, tools, outputs["trusted"]),
            work / "trusted-build.log", 1800)
        trusted_build = tools / ".lake/build"
        trusted_inventory = stage_artifacts.inventory(trusted_build)
        stage_artifacts.write_inventory(work / "trusted-artifacts.json", trusted_inventory)
        trusted_owners = stage_artifacts.trusted_module_owners(trusted, trusted_build)
        stage_artifacts.write_inventory(work / "trusted-modules.json", trusted_owners)
        trusted_list = work / "trusted-modules.txt"
        trusted_list.write_text("".join(m + "\n" for m in trusted_owners))
        protected = stage_artifacts.frozen_mounts(trusted_build, project / ".lake/build")
        modules = stage_artifacts.candidate_modules(project / "submission")
        proof_modules = modules
        mounts = isolation.project_mounts(trusted, project, outputs["proof"]) + protected
        run("proof", ["lake", "build", *("+" + m + ":c" for m in proof_modules)],
            mounts, work / "proof-build.log", 1800)
        stage_artifacts.require_inventory(trusted_build, trusted_inventory, "proof/trusted")
        stage_artifacts.require_module_artifacts(project / ".lake/build", proof_modules, trusted_inventory)
        proof_inventory = stage_artifacts.inventory(project / ".lake/build")
        stage_artifacts.write_inventory(work / "proof-artifacts.json", proof_inventory)
        module_list = work / "candidate-modules.txt"
        module_list.write_text("".join(m + "\n" for m in modules))
        # Candidate artifacts are data only. They are not on this process's Lean search path.
        replay_mounts = isolation.project_mounts(trusted, tools, outputs["replay"], writable_build=False) + [
            (project / ".lake/build/lib/lean", "/candidate", False),
            (module_list, "/candidate-modules.txt", False),
            (trusted_list, "/trusted-modules.txt", False),
            (trusted / "verifier/Replay.lean", "/tools/Replay.lean", False)]
        run("replay", ["lake", "env", "lean", "--trust=0", "-M", "8192", "--run",
                       "/tools/Replay.lean", "/candidate-modules.txt", "/candidate",
                       "/trusted-modules.txt", "/output/replay.json"],
            replay_mounts, work / "replay.log", 900)
        replay = json.loads((outputs["replay"] / "replay.json").read_text())
        if replay.get("modules") != modules or replay.get("schema_version") != 1:
            raise ValueError("independent replay module inventory mismatch")
        # The second process independently replays the same declarations and emits
        # candidate/binding code. Its search path still excludes candidate modules.
        stage_artifacts.require_inventory(project / ".lake/build", proof_inventory, "audit/proof")
        stage_artifacts.require_inventory(trusted_build, trusted_inventory, "audit/trusted")
        audit_mounts = isolation.project_mounts(trusted, tools, outputs["audit"], writable_build=False) + [
            (project / ".lake/build/lib/lean", "/candidate", False),
            (module_list, "/candidate-modules.txt", False),
            (trusted_list, "/trusted-modules.txt", False),
            (trusted / "verifier/Replay.lean", "/tools/Replay.lean", False)]
        run("audit", ["lake", "env", "lean", "--trust=0", "-M", "8192", "--run",
                      "/tools/Replay.lean", "/candidate-modules.txt", "/candidate",
                      "/trusted-modules.txt", "/output/replay.json", "/output/Adapter.c"],
            audit_mounts, work / "proof-audit.log", 900)
        require_audit_reports(work / "proof-audit.log")
        generated = json.loads((outputs["audit"] / "replay.json").read_text())
        for key in ("modules", "trusted_imports", "runtime_imports", "replayed_declarations", "skipped_unchecked"):
            if generated.get(key) != replay.get(key):
                raise ValueError("independent codegen replay differs from proof acceptance: " + key)
        if generated.get("extraction_method") != "replayed-kernel-codegen" or not generated.get("regenerated_code"):
            raise ValueError("independent codegen did not produce its audit report")
        generated_inventory = stage_artifacts.inventory(outputs["audit"])
        if set(generated_inventory) != {"Adapter.c", "replay.json"}:
            raise ValueError("unexpected regenerated artifact set")
        stage_artifacts.write_inventory(work / "regenerated-artifacts.json", generated_inventory)
        extraction_modules = stage_artifacts.extraction_modules(trusted_owners, generated["trusted_imports"])
        extraction_inventory = work / "extraction-modules.json"
        stage_artifacts.write_inventory(extraction_inventory, extraction_modules)
        stage_artifacts.require_inventory(project / ".lake/build", proof_inventory, "extract/proof")
        stage_artifacts.require_inventory(trusted_build, trusted_inventory, "extract/trusted")
        stage_artifacts.require_inventory(outputs["audit"], generated_inventory, "extract/generated")
        # Extraction cannot see the earlier candidate IR/C or Lake setup files.
        extraction_mounts = isolation.project_mounts(trusted, tools, outputs["extract"], writable_build=False) + [
            (trusted / "simulator/extraction", "/tools/extraction", False),
            (trusted / "simulator/scripts", "/tools/scripts", False),
            (extraction_inventory, "/extraction-modules.json", False),
            (outputs["audit"] / "Adapter.c", "/regenerated/Adapter.c", False)]
        run("extract", ["python3", "/tools/extraction/extract_c.py", "--workspace", "/project",
                        "--root", protocol_package.ROOT_MODULE, "--out", "/output/extracted",
                        "--no-build", "--module-inventory", "/extraction-modules.json",
                        "--regenerated-root", "/regenerated/Adapter.c", "--lean-prefix", "/opt/lean",
                        "--timeout", str(EXTRACTION_SECONDS + 60)],
            extraction_mounts, work / "extraction.log", EXTRACTION_SECONDS)
        stage_artifacts.require_inventory(project / ".lake/build", proof_inventory, "extract/after-proof")
        stage_artifacts.require_inventory(trusted_build, trusted_inventory, "extract/after-trusted")
        stage_artifacts.require_inventory(outputs["audit"], generated_inventory, "extract/after-generated")
        output = outputs["extract"]
        if digest_paths(project, frozen) != before:
            raise ValueError("staged sources changed during verification/extraction")
        provenance = {"schema_version": 1, "protocol": "ConsensusCandidate.protocol",
                      "submission_sha256": digest_paths(project / "submission"),
                      "contract_sha256": contract_digest(trusted),
                      "isolation_image": image_id,
                      "kernel_replay": replay,
                      "trusted_artifacts_sha256": stage_artifacts.digest(trusted_inventory),
                      "trusted_modules_sha256": stage_artifacts.digest(trusted_owners),
                      "proof_artifacts_sha256": stage_artifacts.digest(proof_inventory),
                      "extraction_method": "replayed-kernel-codegen",
                      "regenerated_artifacts_sha256": stage_artifacts.digest(generated_inventory),
                      "regenerated_root_sha256": generated_inventory["Adapter.c"],
                      "regenerated_code": generated["regenerated_code"],
                      "simulator_revision": json.loads((trusted / "simulator/UPSTREAM.json").read_text())["revision"]}
        extracted_manifest = json.loads((output / "extracted/MANIFEST.json").read_text())
        if {item["module"]: item["package"] for item in extracted_manifest["files"]} != extraction_modules:
            raise ValueError("extraction module set differs from independent replay")
        root_c = next(item for item in extracted_manifest["files"] if item["module"] == protocol_package.ROOT_MODULE)
        if root_c["sha256"] != generated_inventory["Adapter.c"]:
            raise ValueError("extracted root differs from independently regenerated C")
        provenance["module_inventory"] = {
            item["module"]: {key: item[key] for key in ("package", "file", "sha256")}
            for item in extracted_manifest["files"]}
        artifact = work / "protocol.tar"
        digest = protocol_package.pack(output / "extracted", artifact, provenance)
        protocol_package.unpack(artifact, work / "checked-package", provenance)
        return {"status": "verified", "isolation": "docker", "stage_seconds": seconds,
                "protocol_artifact": {"path": "protocol.tar", "sha256": digest},
                "module_inventory_sha256": stage_artifacts.digest(provenance["module_inventory"]),
                "trusted_modules_sha256": provenance["trusted_modules_sha256"],
                "kernel_replay": replay, "extraction_method": "replayed-kernel-codegen",
                "regenerated_code": generated["regenerated_code"]}
    except isolation.Unavailable as error:
        return {"status": "unavailable", "reason": str(error), "stage_seconds": seconds}
    except subprocess.TimeoutExpired as error:
        # The budget of the stage that ran out of time, which the outer runner keeps.
        return {"status": "timeout", "reason": str(error), "stage_seconds": seconds,
                "budget_seconds": error.timeout}
    except (OSError, ValueError, KeyError, TypeError, tarfile.TarError) as error:
        return {"status": "rejected", "reason": str(error), "stage_seconds": seconds}


def verify(trusted: Path, submission: Path, work: Path) -> dict:
    start = time.monotonic()
    report = {"schema_version": 1, "stage": "verification", "status": "failed"}
    work.mkdir(parents=True, exist_ok=True)
    try:
        problems = check_submission.check(submission)
        if not problems:
            problems = executable_policy.check(submission)
        if problems:
            report.update(status="policy_rejected", problems=problems)
        else:
            report.update(submission_sha256=digest_paths(submission),
                          contract_sha256=contract_digest(trusted))
            project = build_project(trusted, submission, work)
            report.update(check_proof(trusted, project, work))
            if report["status"] == "verified" and (
                    digest_paths(submission) != report["submission_sha256"]
                    or contract_digest(trusted) != report["contract_sha256"]):
                report.update(status="rejected", reason="verification inputs changed")
                report.pop("protocol_artifact", None)
    except (OSError, ValueError) as error:
        report.update(status="failed", reason=str(error))
    report["seconds"] = round(time.monotonic() - start, 1)
    write_json(work / "verify.log", report)
    return report


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local", type=Path, default=ROOT / "submission")
    parser.add_argument("--trusted", type=Path, default=ROOT)
    parser.add_argument("--work", type=Path, default=ROOT / ".work" / uuid.uuid4().hex)
    args = parser.parse_args()
    report = verify(args.trusted.resolve(), args.local.absolute(), args.work.resolve())
    print(json.dumps(report, sort_keys=True))
    return exit_code(report["status"])


if __name__ == "__main__":
    raise SystemExit(main())
