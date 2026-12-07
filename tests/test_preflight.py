"""Platform failures must precede downloads and candidate compilation."""
import json
from pathlib import Path
import subprocess
import sys
from types import SimpleNamespace

import pytest
import preflight
import run as runner

ROOT = Path(__file__).resolve().parents[1]


@pytest.fixture
def supported_host(monkeypatch):
    monkeypatch.setattr(preflight.platform, "system", lambda: "Linux")
    monkeypatch.setattr(preflight.platform, "machine", lambda: "x86_64")
    monkeypatch.setattr(preflight.os, "geteuid", lambda: 1000)
    monkeypatch.setattr(preflight.shutil, "which", lambda name: f"/usr/bin/{name}")
    monkeypatch.setattr(preflight.subprocess, "run", lambda command, **kw:
                        SimpleNamespace(
                            returncode=0,
                            stdout=("linux/x86_64" if command[0] == "docker" else
                                    "curl 7.84.0 (x86_64-pc-linux-gnu)" if command[0] == "curl"
                                    else "3.2.57(1)-release"),
                            stderr=""))


def test_supported_host_and_portable_bash(supported_host):
    preflight.require_host()


@pytest.mark.parametrize("system,machine", [("Darwin", "arm64"), ("Windows", "AMD64"),
                                           ("Linux", "aarch64")])
def test_unsupported_host_stops_before_tools(supported_host, monkeypatch, system, machine):
    monkeypatch.setattr(preflight.platform, "system", lambda: system)
    monkeypatch.setattr(preflight.platform, "machine", lambda: machine)
    def unexpected(*args, **kwargs):
        pytest.fail("unsupported host attempted to invoke a tool")
    monkeypatch.setattr(preflight.subprocess, "run", unexpected)
    with pytest.raises(preflight.UnsupportedHost, match="Use Linux x86_64"):
        preflight.require_host()


def test_root_is_rejected(supported_host, monkeypatch):
    monkeypatch.setattr(preflight.os, "geteuid", lambda: 0)
    with pytest.raises(preflight.UnsupportedHost, match="non-root"):
        preflight.require_host()


@pytest.mark.parametrize("version", ["2.05", "3.1", "invalid"])
def test_old_or_invalid_bash_is_rejected(supported_host, version):
    with pytest.raises(preflight.UnsupportedHost, match="Bash 3.2"):
        preflight.require_host(version)


def test_missing_docker_is_rejected(supported_host, monkeypatch):
    monkeypatch.setattr(preflight.shutil, "which", lambda name: None if name == "docker" else "/bin/bash")
    with pytest.raises(preflight.UnsupportedHost, match="'docker' is missing"):
        preflight.require_host()


def test_missing_curl_is_rejected(supported_host, monkeypatch):
    monkeypatch.setattr(preflight.shutil, "which", lambda name: None if name == "curl" else f"/bin/{name}")
    with pytest.raises(preflight.UnsupportedHost, match="'curl' is missing"):
        preflight.require_host()


@pytest.mark.parametrize("version", ["7.83.1", "6.99.0", "invalid"])
def test_old_or_invalid_curl_is_rejected_before_docker(supported_host, monkeypatch, version):
    events = []

    def output(command, **kwargs):
        events.append(command[0])
        if command[0] == "curl":
            stdout = version if version == "invalid" else f"curl {version} test"
            return SimpleNamespace(returncode=0, stdout=stdout, stderr="")
        pytest.fail(f"curl rejection reached {command[0]}")

    monkeypatch.setattr(preflight.subprocess, "run", output)
    message = "determine the curl version" if version == "invalid" else "curl 7.84 or newer"
    with pytest.raises(preflight.UnsupportedHost, match=message):
        preflight.require_host("5.2")
    assert events == ["curl"]


@pytest.mark.parametrize("version", ["7.84.0", "8.0.0", "10.2.3"])
def test_supported_curl_versions_are_accepted(supported_host, monkeypatch, version):
    def output(command, **kwargs):
        stdout = "linux/x86_64" if command[0] == "docker" else f"curl {version} test"
        return SimpleNamespace(returncode=0, stdout=stdout, stderr="")

    monkeypatch.setattr(preflight.subprocess, "run", output)
    preflight.require_host("5.2")


@pytest.mark.parametrize("daemon", ["linux/aarch64", "windows/amd64", ""])
def test_incompatible_daemon_is_rejected(supported_host, monkeypatch, daemon):
    monkeypatch.setattr(preflight.subprocess, "run", lambda command, **kw:
                        SimpleNamespace(returncode=0, stdout=(
                            daemon if command[0] == "docker" else "curl 8.5.0 test"), stderr=""))
    with pytest.raises(preflight.UnsupportedHost, match="Docker must run Linux x86_64"):
        preflight.require_host("5.2")


@pytest.mark.parametrize("timeout", [False, True])
def test_unreachable_docker_is_a_clear_failure(supported_host, monkeypatch, timeout):
    def unavailable(command, **kwargs):
        if command[0] == "curl":
            return SimpleNamespace(returncode=0, stdout="curl 8.5.0 test", stderr="")
        if timeout:
            raise subprocess.TimeoutExpired(command, kwargs["timeout"])
        return SimpleNamespace(returncode=1, stdout="", stderr="Cannot connect to the Docker daemon")
    monkeypatch.setattr(preflight.subprocess, "run", unavailable)
    with pytest.raises(preflight.UnsupportedHost, match="docker"):
        preflight.require_host("5.2")


def test_run_preflight_clears_stale_score_without_compiling(layout, monkeypatch):
    score = layout.root / "scripts/score.json"
    score.write_text('{"score": 123}')
    layout.results.mkdir()
    for name in ("verification.json", "simulation.json", "evaluation.json"):
        (layout.results / name).write_text('{"stale": true}')
    def unsupported():
        raise preflight.UnsupportedHost("unsupported test platform")
    def unexpected(*args):
        pytest.fail("preflight failure reached candidate evaluation")
    monkeypatch.setattr(runner, "ROOT", layout.root)
    monkeypatch.setattr(runner, "require_host", unsupported)
    monkeypatch.setattr(runner, "evaluate", unexpected)
    monkeypatch.setattr(sys, "argv", ["run.py", "--mode", "dev"])
    assert runner.main() == 3
    report = json.loads((layout.results / "evaluation.json").read_text())
    assert report["status"] == "unavailable" and report["mode"] == "dev"
    assert "Platform preflight failed" in report["reason"]
    assert not score.exists()
    assert not (layout.results / "verification.json").exists()
    assert not (layout.results / "simulation.json").exists()
    assert not layout.work.exists()


def test_setup_stops_before_downloading_when_preflight_fails(tmp_path):
    tools = tmp_path / "tools"
    tools.mkdir()
    marker = tmp_path / "preflight-called"
    python = tools / "python3"
    python.write_text(f'#!/bin/sh\n: > "{marker}"\nexit 42\n')
    python.chmod(0o755)
    import os
    result = subprocess.run(["bash", "scripts/setup.sh"], cwd=ROOT,
                            env={**os.environ, "PATH": str(tools) + ":/usr/bin:/bin"},
                            capture_output=True, text=True, timeout=10)
    assert result.returncode == 42, result.stdout + result.stderr
    assert marker.exists()
