#!/usr/bin/env python3
"""Exercise positive and negative public configuration-reference checks."""
import argparse
import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile

import check_docs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sim", default="build/sim")
    args = parser.parse_args()
    original = json.loads(Path("configuration/reference.json").read_text())

    def key(reference, name="delta"):
        return next(row for row in reference["keys"] if row["name"] == name)

    cases = [
        ("missing key", lambda r: r.update(keys=[row for row in r["keys"] if row["name"] != "delta"]), "missing key: delta"),
        ("extra key", lambda r: r["keys"].append({"name": "no_such_key", "default": "", "component": "network", "description": "test"}), "unknown key: no_such_key"),
        ("duplicate key", lambda r: r["keys"].append(copy.deepcopy(key(r))), "order or multiplicity"),
        ("key order", lambda r: r["keys"].reverse(), "order or multiplicity"),
        ("default", lambda r: key(r).update(default="60ms"), "delta: default"),
        ("component", lambda r: key(r).update(component="unknown"), "delta: component"),
        ("description", lambda r: key(r).update(description="changed"), "delta: description"),
        ("profile delay", lambda r: r["profile"]["values"].update(delta="60ms"), "profile values differ"),
        ("profile input size", lambda r: r["profile"]["values"].update(input_size="100"), "profile values differ"),
        ("file inventory", lambda r: r["configuration_files"].pop(), "file inventory differs"),
        ("master fixture", lambda r: r.update(master_file=r["master_file"] + "# changed\n"), "master file differs"),
        ("master key", lambda r: r.update(master_file=r["master_file"] + "no_such_key = 1\n"), "unknown master file key"),
        ("schema", lambda r: r.update(schema_version=True), "unsupported reference schema"),
    ]
    with tempfile.TemporaryDirectory(prefix="configuration-reference-") as temporary:
        reference = Path(temporary) / "reference.json"
        for label, mutate, expected in [("unchanged", lambda r: None, ""), *cases]:
            data = copy.deepcopy(original)
            mutate(data)
            reference.write_text(json.dumps(data))
            result = subprocess.run([sys.executable, "scripts/check_docs.py", "--sim", args.sim,
                                     "--reference", str(reference)], capture_output=True, text=True, timeout=30)
            if result.returncode != (1 if expected else 0) or expected not in result.stdout:
                print(label + ": unexpected checker result\n" + result.stdout + result.stderr, file=sys.stderr)
                return 1
        reference.write_text("{")
        result = subprocess.run([sys.executable, "scripts/check_docs.py", "--sim", args.sim,
                                 "--reference", str(reference)], capture_output=True, text=True, timeout=30)
        if result.returncode != 2:
            print("malformed JSON did not fail closed", file=sys.stderr)
            return 1
    registry = check_docs.registry(args.sim)
    duplicate = registry + [registry[0]]
    if "sim params contains duplicate key names" not in check_docs.check(original, duplicate):
        print("duplicate CLI registry key did not fail closed", file=sys.stderr)
        return 1
    print("Public configuration reference: positive, 14 negative and malformed-input checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
