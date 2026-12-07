#!/usr/bin/env python3
"""Check the supported host before installing tools or compiling a submission."""
from __future__ import annotations

import argparse
import os
import platform
import re
import shutil
import subprocess


class UnsupportedHost(ValueError):
    pass


CURL_MINIMUM = (7, 84)


def command_output(command: list[str]) -> str:
    try:
        result = subprocess.run(command, text=True, capture_output=True, timeout=15)
    except (OSError, subprocess.TimeoutExpired) as error:
        raise UnsupportedHost(f"Cannot run {command[0]}: {error}") from error
    if result.returncode:
        raise UnsupportedHost(f"{command[0]} is unavailable: {result.stderr.strip()[:500]}")
    return result.stdout.strip()


def require_curl() -> None:
    output = command_output(["curl", "--version"])
    match = re.match(r"^curl ([0-9]+)\.([0-9]+)(?:\.|$)", output)
    if match is None:
        raise UnsupportedHost("Cannot determine the curl version from `curl --version`.")
    version = tuple(int(part) for part in match.groups())
    if version < CURL_MINIMUM:
        found = ".".join(match.groups())
        required = ".".join(str(part) for part in CURL_MINIMUM)
        raise UnsupportedHost(f"curl {required} or newer is required (found {found}).")


def require_host(bash_version: str | None = None) -> None:
    system, machine = platform.system(), platform.machine().lower()
    if system != "Linux" or machine not in {"x86_64", "amd64"}:
        raise UnsupportedHost(
            f"Unsupported host {system}/{machine}. Use Linux x86_64 with a Linux x86_64 "
            "Docker daemon. The grader mounts the host's Lean binaries into Linux containers; "
            "run setup and evaluation on a supported Linux machine.")
    if os.geteuid() == 0:
        raise UnsupportedHost("Run setup and evaluation as a non-root user with Docker access.")
    for tool in ("bash", "curl", "docker"):
        if shutil.which(tool) is None:
            raise UnsupportedHost(f"Required tool '{tool}' is missing from PATH.")
    version = bash_version or command_output(["bash", "-c", 'printf "%s" "$BASH_VERSION"'])
    try:
        supported = tuple(int(part) for part in version.split(".")[:2]) >= (3, 2)
    except ValueError:
        supported = False
    if not supported:
        raise UnsupportedHost(f"Bash 3.2 or newer is required (found {version!r}).")
    require_curl()
    daemon = command_output(["docker", "info", "--format", "{{.OSType}}/{{.Architecture}}"])
    if daemon.lower() not in {"linux/x86_64", "linux/amd64"}:
        raise UnsupportedHost(f"Docker must run Linux x86_64 containers (daemon reports {daemon!r}).")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bash-version", help="version of the Bash invoking setup")
    args = parser.parse_args()
    try:
        require_host(args.bash_version)
    except UnsupportedHost as error:
        print(f"Platform preflight failed: {error}")
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
