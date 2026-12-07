#!/usr/bin/env python3
"""Pin the C that the Lean compiler emits for the organizer's own modules.

usage: pin_organizer_c.py [--check] [--keep DIR]

A protocol package holds the C of every module in the import closure of the export
module. The modules of the workspace itself are compiled where candidate modules are
built, so their C cannot be trusted as found there. This tool builds the organizer's
modules (`Consensus`, every `Consensus.*`, `ConsensusSim.Parameters`,
`ConsensusSim.Runtime`) in a new workspace that holds no submission, so that no
candidate code exists while they are compiled, and records the SHA-256 of each C file
in simulator/ORGANIZER_C.json. `protocol_package.validate` compares.

Run it in the organizer's checkout after `bash scripts/setup.sh`, whenever the
toolchain, the dependency lock, `Consensus/` or `simulator/adapter/` changes.

  --check     compare with the committed file instead of writing it (exit 1 on a difference)
  --keep DIR  build in DIR and leave it there (DIR must not exist)

The compiler's output depends on the sources, the toolchain and the dependency
packages only: the same pins hold on every machine.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "simulator"), str(ROOT / "verifier")]
import protocol_package

SOURCES = ("lean-toolchain", "lakefile.lean", "lake-manifest.json", "Consensus.lean", "ConsensusTests.lean")
ADAPTER = "simulator/adapter"


def organizer_modules(root: Path) -> list[str]:
    """Every module the organizer owns that is compiled without candidate code."""
    modules = ["Consensus"]
    for source in sorted((root / "Consensus").rglob("*.lean")):
        modules.append(".".join(source.relative_to(root).with_suffix("").parts))
    for source in sorted((root / ADAPTER).rglob("*.lean")):
        module = ".".join(source.relative_to(root / ADAPTER).with_suffix("").parts)
        if module != protocol_package.ROOT_MODULE:  # the root module imports the candidate
            modules.append(module)
    return modules


def workspace(root: Path, target: Path) -> None:
    """The organizer's sources and locked dependencies, and nothing of a submission."""
    target.mkdir(parents=True)
    for name in SOURCES:
        shutil.copy2(root / name, target / name)
    shutil.copytree(root / "Consensus", target / "Consensus")
    shutil.copytree(root / ADAPTER, target / ADAPTER)
    (target / ADAPTER / (protocol_package.ROOT_MODULE.replace(".", "/") + ".lean")).unlink()
    (target / ".lake").mkdir()
    packages = root / ".lake/packages"
    if not packages.is_dir():
        raise SystemExit("no dependency packages: run bash scripts/setup.sh first")
    (target / ".lake/packages").symlink_to(packages, target_is_directory=True)
    if (root / ".lake/config").is_dir():
        shutil.copytree(root / ".lake/config", target / ".lake/config")


def build(root: Path, target: Path) -> dict:
    modules = organizer_modules(root)
    workspace(root, target)
    command = ["lake", "build", *(f"+{module}:c" for module in modules)]
    result = subprocess.run(command, cwd=target, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if result.returncode:
        raise SystemExit("lake build failed:\n" + "\n".join(result.stdout.splitlines()[-30:]))
    pins = {}
    for module in modules:
        source = target / ".lake/build/ir" / (module.replace(".", "/") + ".c")
        if source.is_symlink() or not source.is_file():
            raise SystemExit(f"no C was emitted for {module}")
        pins[module] = hashlib.sha256(source.read_bytes()).hexdigest()
    return pins


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--keep", type=Path)
    args = parser.parse_args()
    if args.keep:
        pins = build(ROOT, args.keep.resolve())
    else:
        with tempfile.TemporaryDirectory(prefix="organizer-c-") as temporary:
            pins = build(ROOT, Path(temporary) / "workspace")
    record = {"schema_version": 1, "toolchain": protocol_package.TOOLCHAIN, "modules": dict(sorted(pins.items()))}
    path = ROOT / protocol_package.ORGANIZER_C
    if args.check:
        committed = protocol_package.organizer_pins(ROOT)
        changed = sorted(m for m in set(pins) | set(committed) if pins.get(m) != committed.get(m))
        if changed:
            print("the pinned organizer C differs from this build: " + ", ".join(changed))
            return 1
        print(f"{len(pins)} organizer modules match their pins")
        return 0
    path.write_text(json.dumps(record, indent=2) + "\n")
    print(f"pinned the C of {len(pins)} organizer modules in {protocol_package.ORGANIZER_C}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
