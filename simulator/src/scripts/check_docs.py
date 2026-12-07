#!/usr/bin/env python3
"""Check the public engine reference against its CLI, configuration files and C fixture.

The reference is an organizer-maintained publication of configuration data. It
covers every CLI key in order, its default, component and description, the full
sample profile, the configuration inventory and the exact master-file fixture.
The competition's scored profile is separately frozen under profiles/dev/.
"""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys

PROFILE = "configuration/profile.cfg"
REFERENCE = "configuration/reference.json"
MASTER_TEST = "src/configuration_loader/test_configuration_loader.c"


def registry(sim):
    """The keys of the simulator, in order: [(key, default as listed, component, description)]."""
    out = subprocess.run([sim, "params"], capture_output=True, text=True, check=True).stdout
    keys, component = [], None
    for line in out.splitlines():
        m = re.match(r"^  --(\S+)\s+\[(.*?)\]\s+(.*)$", line)
        if m:
            keys.append((m.group(1), m.group(2), component, m.group(3)))
        elif line.strip():
            component = line.strip()
    return keys


def same_default(listed, value):
    """`sim params` cuts a default of more than 24 characters to 21 and three dots."""
    if listed.endswith("...") and len(listed) == 24:
        return value.startswith(listed[:-3])
    return listed == value


def cfg_pairs(text):
    """The (key, value) pairs of the `key = value` lines of a configuration text."""
    pairs = []
    for line in text.splitlines():
        line = line.split("#", 1)[0]
        if "=" in line:
            key, value = line.split("=", 1)
            pairs.append((key.strip(), value.strip()))
    return pairs


def c_string(source, name):
    """The value of `static const char name[] = "..." "...";` in a C source."""
    m = re.search(r"static const char %s\[\] =\s*((?:\s*\"(?:[^\"\\]|\\.)*\")+)\s*;" % re.escape(name), source)
    if not m:
        return None
    text = "".join(re.findall(r"\"((?:[^\"\\]|\\.)*)\"", m.group(1)))
    return text.replace("\\n", "\n").replace("\\\"", "\"").replace("\\\\", "\\")


def check(reference, keys):
    problems = []
    if not isinstance(reference, dict) or type(reference.get("schema_version")) is not int or reference["schema_version"] != 1:
        return ["unsupported reference schema"]
    listed = reference.get("keys")
    fields = ("name", "default", "component", "description")
    if (not isinstance(listed, list) or not listed
            or any(not isinstance(row, dict) or any(not isinstance(row.get(k), str) for k in fields) for row in listed)):
        return ["invalid configuration key reference"]
    registry_names = [key for key, _, _, _ in keys]
    if len(registry_names) != len(set(registry_names)):
        problems.append("sim params contains duplicate key names")
    known = {key: (default, component, description) for key, default, component, description in keys}
    names = [row["name"] for row in listed]
    for key in known:
        if key not in names:
            problems.append("missing key: " + key)
    for key in names:
        if key not in known:
            problems.append("unknown key: " + key)
    if names != registry_names:
        problems.append("configuration key order or multiplicity differs")
    for row in listed:
        name = row["name"]
        if name not in known:
            continue
        default, component, description = known[name]
        if not same_default(default, row["default"]):
            problems.append(name + ": default differs from sim params")
        if row["component"] != component:
            problems.append(name + ": component differs from sim params")
        if row["description"] != description:
            problems.append(name + ": description differs from sim params")
    profile = reference.get("profile")
    if (not isinstance(profile, dict) or profile.get("path") != PROFILE
            or profile.get("values") != dict(cfg_pairs(Path(PROFILE).read_text()))):
        problems.append("profile values differ from " + PROFILE)
    configurations = sorted(path.as_posix() for pattern in ("configuration/*.cfg", "experiments/*/configuration/*.cfg")
                            for path in Path(".").glob(pattern))
    if reference.get("configuration_files") != configurations:
        problems.append("configuration file inventory differs")
    for filename in configurations:
        for key, _ in cfg_pairs(Path(filename).read_text()):
            if key not in known:
                problems.append(filename + ": unknown configuration key: " + key)
    master = reference.get("master_file")
    fixture = c_string(Path(MASTER_TEST).read_text(), "master_file")
    if not isinstance(master, str) or not fixture or master != fixture:
        problems.append("master file differs from the C configuration fixture")
    if isinstance(master, str):
        for key, _ in cfg_pairs(master):
            if key not in known:
                problems.append("unknown master file key: " + key)
    return problems


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sim", default="build/sim")
    parser.add_argument("--reference", default=REFERENCE)
    parser.add_argument("--quiet", action="store_true")
    args = parser.parse_args(argv)
    try:
        keys = registry(args.sim)
        if not keys:
            raise ValueError("sim params lists no keys")
        reference = json.loads(Path(args.reference).read_text())
        problems = check(reference, keys)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        print("Cannot check the configuration reference: " + str(error), file=sys.stderr)
        return 2
    if problems:
        for problem in problems:
            print(problem)
        return 1
    if not args.quiet:
        print("The configuration reference agrees with the simulator: %d keys, %d configuration files" %
              (len(keys), len(reference["configuration_files"])))
    return 0


if __name__ == "__main__":
    sys.exit(main())
