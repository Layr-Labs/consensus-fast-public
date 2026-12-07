#!/usr/bin/env python3
"""Exercise the challenge ABI against a real, already verified calibration artifact."""
from pathlib import Path
import argparse
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / name) for name in ("scripts", "simulator", "verifier")]
from common import checked_artifact, contract_digest, read_object
from protocol_package import validate
import isolation


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True)
    args = parser.parse_args()
    work = args.work.resolve()
    receipt = read_object(work / "verification.json")
    if receipt.get("status") != "verified" or receipt.get("contract_sha256") != contract_digest(ROOT):
        raise ValueError("a verification receipt from this organizer revision is required")
    checked_artifact(receipt, work)
    package = work / "simulation-package"
    validate(package, receipt)
    src = ROOT / "simulator/src/src"
    files = [p for directory in ("common", "protocol_layer/driver", "protocol_layer/package")
             for p in sorted((src / directory).glob("*.c"))
             if not p.name.startswith("test_") and p.name != "main.c" and not p.name.endswith("_glue.c")]
    binary = ROOT / ".cache/test-adapter"
    subprocess.run(["cc", "-std=c11", "-D_GNU_SOURCE", "-O2", "-g", "-rdynamic", "-I" + str(src),
                    str(ROOT / "simulator/tests/test_adapter.c"), *map(str, files),
                    str(ROOT / "simulator/src/build/gen/glue_embed.c"), "-lm", "-ldl", "-o", str(binary)], check=True)
    isolation.run(ROOT, work, "probe", ["env", "DAS_PACKAGE=/package", "LEAN_PREFIX=/opt/lean",
                  "SIM_CACHE=/output/cache", "/tools/test-adapter"],
                  [(package, "/package", False), (work / "simulation", "/output", True),
                   (binary, "/tools/test-adapter", False), (isolation.lean_prefix(ROOT), "/opt/lean", False)],
                  work / "adapter-tests.log", timeout=1200, cwd="/output")
    print((work / "adapter-tests.log").read_text())
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
