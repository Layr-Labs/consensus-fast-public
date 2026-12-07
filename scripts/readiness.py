#!/usr/bin/env python3
"""Report integration availability. Ready flags never substitute for verification."""
from __future__ import annotations

import argparse
import json
from pathlib import Path

from baseline_source import load, require_receipt
from common import profile_ready, read_object, validate_schema, write_json

from evaluation_mode import (MODES, DEV_COMPONENTS, OFFICIAL_COMPONENTS,
                             pipeline_ready, paths)

ROOT = Path(__file__).resolve().parents[1]
COMPONENTS = OFFICIAL_COMPONENTS


def inspect(root: Path, mode: str = "official") -> dict:
    problems = []
    try:
        profile_path, config_path, _ = paths(root, mode)
        config = read_object(config_path)
        validate_schema(config, "integration")
        for name in DEV_COMPONENTS if mode == "dev" else OFFICIAL_COMPONENTS:
            if config.get("components", {}).get(name) != "ready":
                problems.append(f"{name} is not ready")
        profile = read_object(profile_path)
        if not profile_ready(profile):
            problems.append(f"{mode} evaluation profile is not ready")
        if not pipeline_ready(root, mode):
            problems.append(f"{mode} pipeline is not ready")
        baseline, _ = load(root)
        require_receipt(root, baseline, profile_path)
    except (OSError, ValueError, TypeError, AttributeError) as error:
        problems.append(str(error))
    return {"schema_version": 1, "mode": mode, "ready": not problems,
            "status": "ready" if not problems else "unavailable", "blockers": problems}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--github-output", type=Path)
    parser.add_argument("--mode", choices=MODES, default="official")
    args = parser.parse_args()
    report = inspect(ROOT, args.mode)
    if args.output:
        write_json(args.output, report)
    if args.github_output:
        with args.github_output.open("a") as output:
            output.write(f"ready={str(report['ready']).lower()}\n")
    print(json.dumps(report, sort_keys=True))
    return 0  # Reports availability; scripts/run.py decides acceptance.


if __name__ == "__main__":
    raise SystemExit(main())
