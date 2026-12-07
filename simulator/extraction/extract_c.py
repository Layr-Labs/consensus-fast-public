#!/usr/bin/env python3
"""Extract the C code of a Lean specification into a C package.

The Lean compiler writes one C file per module when Lake builds a workspace. This script builds a root
module, collects the generated C of that module and of every module in its import closure (the
workspace's own modules and those of its dependency packages), and writes them with a manifest into one
directory: the C package of docs/architecture.md section 3.2.3. The files are copied byte for byte and
never edited.

Everything it needs lives in this repository: the contest workspace (`contest/`) holds the framework and
the contract, and a submission is staged into it. The only outside dependency is Mathlib, which Lake
fetches at the revision pinned in `contest/lake-manifest.json`.

Typical use:

  # a submission: stage it into the contest workspace, build, extract
  python3 extraction/extract_c.py --submission submissions/Das --cache --out extraction/out/Das

  # any other Lake workspace and root module
  python3 extraction/extract_c.py --workspace <dir> --root <Module> --out <dir>

The default root is `Check`, the module that holds `Check.entry : Contest.Entry := Submission.entry`.
Once the export module exists, `--root Contest.Adapter` gives the package with the `sim_*` entry points.

Requirements: the Lean toolchain named in the workspace's `lean-toolchain` (`lean` and `lake` on PATH, or
--lean-prefix / $LEAN_PREFIX pointing at the toolchain directory). For workspaces that depend on Mathlib,
pass --cache so that the prebuilt Mathlib artifacts, which include the generated C, are downloaded instead
of built.

Exit codes: 0 package written (and closed), 1 build or extraction error, 2 usage or environment error,
3 package written but not closed (only with --allow-missing).

The script uses only the Python standard library.
"""

import argparse
import concurrent.futures
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "scripts"))
import staging  # noqa: E402

MANIFEST_FORMAT = 1
INIT_DEF_RE = re.compile(r"^LEAN_EXPORT lean_object\* (initialize_\w+)\(uint8_t builtin\) \{", re.M)
EXPORT_DEF_RE = re.compile(r"^LEAN_EXPORT [^;{()]*?\b([A-Za-z_]\w*)\([^;{]*\)\s*\{", re.M)
INTERNAL_PREFIXES = ("l_", "lp_", "initialize_", "meta_initialize_", "_init_")
INTERNAL_NAMES = {"_lean_main", "main"}


def die(msg: str, code: int = 1):
    print(f"extract_c: error: {msg}", file=sys.stderr)
    sys.exit(code)


def info(msg: str):
    print(f"extract_c: {msg}")


# ----------------------------------------------------------------------------------------------------
# Toolchain


def find_toolchain(prefix_arg):
    """Return (prefix, env) where env has the toolchain's bin directory first on PATH."""
    prefix = prefix_arg or os.environ.get("LEAN_PREFIX")
    env = dict(os.environ)
    if prefix:
        prefix = Path(prefix).expanduser().resolve()
        if not (prefix / "bin" / "lean").exists():
            die(f"{prefix} is not a Lean toolchain directory (no bin/lean)", 2)
        env["PATH"] = f"{prefix / 'bin'}{os.pathsep}{env.get('PATH', '')}"
    else:
        lean = shutil.which("lean")
        if not lean:
            die("no `lean` on PATH; pass --lean-prefix or set LEAN_PREFIX", 2)
        out = subprocess.run([lean, "--print-prefix"], capture_output=True, text=True, env=env)
        if out.returncode != 0:
            die(f"`lean --print-prefix` failed: {out.stderr.strip()}", 2)
        prefix = Path(out.stdout.strip())
    if not shutil.which("lake", path=env["PATH"]):
        die("no `lake` next to `lean`", 2)
    return prefix, env


def lean_version(env) -> str:
    out = subprocess.run(["lean", "--version"], capture_output=True, text=True, env=env)
    return out.stdout.strip().splitlines()[0] if out.stdout.strip() else "unknown"


def check_toolchain(workspace: Path, version: str):
    f = workspace / "lean-toolchain"
    if not f.is_file():
        return None
    wanted = f.read_text(encoding="utf-8").strip()
    m = re.search(r"v?(\d+\.\d+\.\d+(?:-[\w.]+)?)$", wanted)
    if m and m.group(1) not in version:
        die(f"workspace wants toolchain `{wanted}` but `lean --version` says `{version}`", 2)
    return wanted


# ----------------------------------------------------------------------------------------------------
# Build


def run_logged(cmd, cwd: Path, env, log: Path, timeout: float):
    t0 = time.monotonic()
    try:
        p = subprocess.run(cmd, cwd=str(cwd), env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           text=True, errors="replace", timeout=timeout)
        out, rc = p.stdout, p.returncode
    except subprocess.TimeoutExpired as e:
        out = e.stdout if isinstance(e.stdout, str) else (e.stdout or b"").decode("utf-8", "replace")
        out += f"\n[timed out after {timeout:.0f}s]"
        rc = 124
    with log.open("a", encoding="utf-8") as fh:
        fh.write(f"$ {' '.join(cmd)}   (cwd {cwd}, {time.monotonic() - t0:.1f}s, rc {rc})\n{out}\n")
    return rc, out


def build(workspace: Path, root: str, env, log: Path, timeout: float, use_cache: bool):
    if use_cache:
        info("fetching prebuilt dependency artifacts (lake exe cache get)")
        rc, out = run_logged(["lake", "exe", "cache", "get"], workspace, env, log, timeout)
        if rc != 0:
            die("`lake exe cache get` failed:\n" + "\n".join(out.splitlines()[-15:]))
    info(f"building {root} and its imports (lake build +{root}:c)")
    rc, out = run_logged(["lake", "build", f"+{root}:c"], workspace, env, log, timeout)
    if rc != 0:
        die(f"`lake build +{root}:c` failed (full log: {log}):\n" + "\n".join(out.splitlines()[-25:]))


# ----------------------------------------------------------------------------------------------------
# Import closure and file collection


def module_rel(module: str, ext: str) -> Path:
    return Path(*module.split(".")).with_suffix(ext)


def package_labels(workspace: Path, root_package: str) -> dict:
    """Map package directory -> Lake package name, from the workspace's manifest."""
    labels = {workspace.resolve(): root_package}
    mf = workspace / "lake-manifest.json"
    if mf.is_file():
        try:
            m = json.loads(mf.read_text(encoding="utf-8"))
            pkgs_dir = workspace / m.get("packagesDir", ".lake/packages")
            for p in m.get("packages", []):
                d = (workspace / p["dir"]) if p.get("dir") else (pkgs_dir / p["name"])
                labels[d.resolve()] = p["name"]
        except (ValueError, KeyError, TypeError):
            pass
    return labels


def locate(olean: str, workspace: Path):
    """Locate the package directory of a module from the path of its .olean as recorded by Lake.
    Falls back to relocating a path recorded on another machine into this workspace."""
    marker = "/.lake/build/lib/lean/"
    candidates = [olean]
    if "/.lake/" in olean:
        candidates.append(str(workspace) + "/.lake/" + olean.split("/.lake/", 1)[1])
    for cand in candidates:
        if marker in cand:
            pkgdir = Path(cand.rsplit(marker, 1)[0])
            if pkgdir.is_dir():
                return pkgdir
    return None


def closure(workspace: Path, root: str):
    """Return (root package name, {module: package dir or None}) for the root and its import closure."""
    setup = workspace / ".lake" / "build" / "ir" / module_rel(root, ".setup.json")
    if not setup.is_file():
        die(f"{setup} not found: build the root module first (drop --no-build), "
            "or check --workspace and --root")
    data = json.loads(setup.read_text(encoding="utf-8"))
    root_pkg = data.get("package", workspace.name)
    mods = {root: workspace.resolve()}
    for mod, arts in data.get("importArts", {}).items():
        paths = [p for group in arts for p in (group if isinstance(group, list) else [group])]
        olean = next((p for p in paths if p.endswith(".olean")), None)
        mods[mod] = locate(olean, workspace.resolve()) if olean else None
    return root_pkg, mods


def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def git_revision(d: Path):
    try:
        rev = subprocess.run(["git", "-C", str(d), "rev-parse", "HEAD"], capture_output=True, text=True)
        if rev.returncode != 0:
            return None
        dirty = subprocess.run(["git", "-C", str(d), "status", "--porcelain", "--untracked-files=no"],
                               capture_output=True, text=True).stdout.strip() != ""
        return {"revision": rev.stdout.strip(), "dirty": dirty}
    except OSError:
        return None


def dependency_revisions(workspace: Path):
    mf = workspace / "lake-manifest.json"
    if not mf.is_file():
        return []
    try:
        m = json.loads(mf.read_text(encoding="utf-8"))
    except ValueError:
        return []
    out = []
    for p in m.get("packages", []):
        out.append({k: p[k] for k in ("name", "type", "url", "rev", "inputRev", "dir") if p.get(k) is not None})
    return sorted(out, key=lambda x: x["name"])


# ----------------------------------------------------------------------------------------------------
# Optional compile check


def compile_check(files, include: Path, cc: str, jobs: int):
    tmp = Path(tempfile.mkdtemp(prefix="extract_c_cc_"))
    failures = []

    def one(item):
        i, src = item
        p = subprocess.run([cc, "-std=gnu11", "-O1", "-fPIC", "-I", str(include), "-c", str(src),
                            "-o", str(tmp / f"{i}.o")], capture_output=True, text=True)
        return src, p.returncode, p.stderr

    t0 = time.monotonic()
    try:
        with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
            for src, rc, err in ex.map(one, enumerate(files)):
                if rc != 0:
                    failures.append((src, err.strip().splitlines()[:5]))
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    return failures, time.monotonic() - t0


# ----------------------------------------------------------------------------------------------------


def main(argv=None) -> int:
    repo = Path(__file__).resolve().parent.parent
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--workspace", type=Path, default=repo / "contest",
                    help="Lake workspace to build (default: <repo>/contest)")
    ap.add_argument("--root", default="Check", help="root module (default: Check)")
    ap.add_argument("--out", type=Path, default=None, help="output directory (default extraction/out/<root>)")
    ap.add_argument("--submission", type=Path, default=None,
                    help="stage this submission directory into the contest workspace before building")
    ap.add_argument("--lean-prefix", default=None, help="Lean toolchain directory (default: from PATH)")
    ap.add_argument("--cache", action="store_true", help="run `lake exe cache get` first (Mathlib workspaces)")
    ap.add_argument("--module-inventory", type=Path, help="host-owned replay import inventory (requires --no-build)")
    ap.add_argument("--no-build", action="store_true", help="use the existing build products, do not run lake")
    ap.add_argument("--allow-missing", action="store_true",
                    help="write the package even if some modules have no generated C (not closed)")
    ap.add_argument("--check-compile", action="store_true", help="compile every extracted file with --cc")
    ap.add_argument("--cc", default="cc", help="C compiler for --check-compile (default cc)")
    ap.add_argument("--jobs", type=int, default=os.cpu_count() or 2, help="parallel compiles")
    ap.add_argument("--timeout", type=float, default=6 * 3600, help="seconds allowed for each lake command")
    ap.add_argument("--regenerated-root", type=Path,
                    help="trusted regenerated C replacing only the root unit (requires explicit inventory)")
    args = ap.parse_args(argv)

    ws = args.workspace.expanduser().resolve()
    if not ((ws / "lakefile.toml").is_file() or (ws / "lakefile.lean").is_file()):
        die(f"{ws} is not a Lake workspace (no lakefile)", 2)
    if not re.fullmatch(r"[A-Za-z_][\w']*(\.[A-Za-z_][\w']*)*", args.root):
        die(f"`{args.root}` is not a module name", 2)
    default_name = args.submission.resolve().name if args.submission else args.root.replace(".", "-").lower()
    out = (args.out or repo / "extraction" / "out" / default_name).expanduser().resolve()

    prefix, env = find_toolchain(args.lean_prefix)
    version = lean_version(env)
    wanted = check_toolchain(ws, version)
    info(f"toolchain: {version}")

    staged = None
    if args.submission:
        sub = args.submission.expanduser().resolve()
        if not (sub / staging.ENTRY_FILE).is_file():
            die(f"{sub / staging.ENTRY_FILE} not found", 2)
        problems = staging.framework_problems(ws, sub)
        if problems:
            die("submission cannot be staged:\n  " + "\n  ".join(problems))
        staged = staging.stage(ws, sub)
        staged["name"] = sub.name
        info(f"staged {sub.name}: Protocol.lean and {len(staged['protocol_modules'])} protocol modules")

    out.mkdir(parents=True, exist_ok=True)
    log = out / "extract.log"
    log.write_text("", encoding="utf-8")
    if not args.no_build:
        build(ws, args.root, env, log, args.timeout, args.cache)

    if args.regenerated_root and not (args.no_build and args.module_inventory):
        die("--regenerated-root requires --no-build and --module-inventory")
    if args.module_inventory:
        if not args.no_build:
            die("--module-inventory requires --no-build")
        inventory = json.loads(args.module_inventory.read_text())
        root_pkg = "consensus-fast"
        labels = package_labels(ws, root_pkg)
        directories = {label: directory for directory, label in labels.items()}
        mods = {module: directories[owner] for module, owner in inventory.items()}
    else:
        root_pkg, mods = closure(ws, args.root)
        labels = package_labels(ws, root_pkg)

    cdir = out / "c"
    if cdir.exists():
        shutil.rmtree(cdir)
    entries, missing = [], []
    for mod in sorted(mods):
        pkgdir = mods[mod]
        src = (pkgdir / ".lake" / "build" / "ir" / module_rel(mod, ".c")) if pkgdir else None
        if args.regenerated_root and mod == args.root:
            src = args.regenerated_root
        if src is None or not src.is_file():
            missing.append(mod)
            continue
        label = labels.get(pkgdir.resolve(), pkgdir.name)
        rel = Path("c") / label / module_rel(mod, ".c")
        dst = out / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, dst)
        entries.append({"module": mod, "package": label, "file": rel.as_posix(),
                        "bytes": dst.stat().st_size, "sha256": sha256(dst)})

    if missing and not args.allow_missing:
        shown = ", ".join(missing[:8]) + (" …" if len(missing) > 8 else "")
        die(f"{len(missing)} of {len(mods)} modules have no generated C ({shown}). For Mathlib workspaces "
            "run with --cache; to write a partial package anyway pass --allow-missing")

    root_entry = next((e for e in entries if e["module"] == args.root), None)
    root_init = None
    if root_entry:
        m = INIT_DEF_RE.findall((out / root_entry["file"]).read_text(encoding="utf-8", errors="replace"))
        root_init = m[-1] if m else None

    # Entry points are the functions the root package exports under fixed names with @[export].
    # Dependency packages may export names of their own; those are not part of the interface.
    entry_points = []
    for e in entries:
        if e["package"] != root_pkg:
            continue
        text = (out / e["file"]).read_text(encoding="utf-8", errors="replace")
        for name in EXPORT_DEF_RE.findall(text):
            if name.startswith(INTERNAL_PREFIXES) or name in INTERNAL_NAMES:
                continue
            entry_points.append({"symbol": name, "module": e["module"]})
    entry_points.sort(key=lambda x: (x["symbol"], x["module"]))

    per_package = {}
    for e in entries:
        per_package[e["package"]] = per_package.get(e["package"], 0) + 1

    manifest = {
        "format": MANIFEST_FORMAT,
        "root_module": args.root,
        "root_package": root_pkg,
        "root_initializer": root_init,
        "entry_points": entry_points,
        "closed": not missing,
        "missing_modules": missing,
        "toolchain": {"lean_version": version, "lean_toolchain_file": wanted},
        "workspace": {"name": ws.name, "git": git_revision(ws)},
        "submission": staged,
        "dependencies": dependency_revisions(ws),
        "modules_per_package": dict(sorted(per_package.items())),
        "files": entries,
    }
    (out / "MANIFEST.json").write_text(json.dumps(manifest, indent=1, sort_keys=True) + "\n", encoding="utf-8")

    total = sum(e["bytes"] for e in entries)
    info(f"package: {out}")
    info(f"  modules: {len(entries)} extracted, {len(missing)} missing; {total / 1e6:.1f} MB of C")
    info(f"  by package: {dict(sorted(per_package.items()))}")
    info(f"  root initializer: {root_init}")
    info(f"  entry points: {[e['symbol'] for e in entry_points] or 'none (only mangled symbols)'}")

    if args.check_compile:
        include = prefix / "include"
        if not (include / "lean" / "lean.h").is_file():
            die(f"{include}/lean/lean.h not found; cannot run --check-compile", 2)
        failures, secs = compile_check([out / e["file"] for e in entries], include, args.cc, args.jobs)
        info(f"  compile check with `{args.cc}`: {len(entries) - len(failures)} ok, {len(failures)} failed "
             f"in {secs:.0f}s")
        for src, err in failures[:5]:
            print(f"    {src}: " + " | ".join(err), file=sys.stderr)
        if failures:
            return 1
    return 3 if missing else 0


if __name__ == "__main__":
    sys.exit(main())
