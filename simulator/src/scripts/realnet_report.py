#!/usr/bin/env python3
"""Compare the executions on real machines (scripts/realnet.py) with the simulator.

usage: realnet_report.py [--dir results/realnet] [--sim build/sim] [--lan-delay 0.15ms] [-o FILE]

Every file DIR/n<N>_<network>.jsonl is one case: <network> is `unshaped` or `<delay>_<bandwidth>`
(for example 50ms_5mbit). For every case and protocol the simulator is run with the same number of
nodes, delay and bandwidth, every node honest, twice: with the cost table of the profile, and with the
mean host time of a step that the machines measured. The report is a Markdown text.
"""
import argparse
import glob
import json
import os
import re
import subprocess
import tempfile


def mean(xs):
    return sum(xs) / len(xs) if xs else float("nan")


def simulate(sim, protocol, f, delay, bw, costs, lean_prefix):
    out = tempfile.mkdtemp(prefix="realnet_sim_")
    cmd = [sim, "run", "--protocol_c", protocol, "--config", "configuration/profile.cfg", "--f", str(f), "--byzantine", "none",
           "--runs", "1", "--until_ci", "0", "--jobs", "1", "--delta", delay, "--bw_up", bw, "--out", out]
    if costs:
        cmd += ["--c_msg", "%.3fus" % (costs[0] / 1e3), "--c_poll", "%.3fus" % (costs[1] / 1e3), "--c_prim", "hash=0"]
    r = subprocess.run(cmd, capture_output=True, text=True, env=dict(os.environ, LEAN_PREFIX=lean_prefix))
    try:
        rec = json.loads(open(os.path.join(out, "runs.jsonl")).readline())
    except OSError:
        raise SystemExit("the simulator failed: %s\n%s" % (" ".join(cmd), (r.stdout + r.stderr)[-400:]))
    node = rec["nodes"][0]
    return {"commit_last": rec["t_end"] / 1e9, "completed": rec["completed"], "payloads": mean([x["payloads"] for x in rec["nodes"]]),
            "share": mean([x["dg_sent"].get("asks_share", 0) for x in rec["nodes"]]), "recon": mean([x["dg_sent"].get("asks_recon", 0) for x in rec["nodes"]]),
            "steps": node["steps"]}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--dir", default="results/realnet")
    ap.add_argument("--sim", default="build/sim")
    ap.add_argument("--lan-delay", default="0.15ms", help="one-way delay of the unshaped network")
    ap.add_argument("--lean-prefix", default=os.environ.get("LEAN_PREFIX", os.path.expanduser("~/.cache/lean-toolchains/lean-4.35.0-linux")))
    ap.add_argument("-o", "--output")
    args = ap.parse_args()
    lines = ["# Real machines against the simulator", ""]
    def order(p):  # by number of nodes; the unshaped network first, then from the widest bandwidth down
        name = os.path.basename(p)
        bw = re.search(r"_([0-9.]+)(k|m|g)bit\.jsonl$", name)
        rate = float(bw.group(1)) * {"k": 1e3, "m": 1e6, "g": 1e9}[bw.group(2)] if bw else float("inf")
        return (int(re.match(r"n(\d+)", name).group(1)), -rate, name)

    for path in sorted(glob.glob(os.path.join(args.dir, "n*_*.jsonl")), key=order):
        tag = os.path.basename(path)[:-6]
        m = re.match(r"n(\d+)_(unshaped|([0-9.]+[a-z]+)_([0-9.]+)([a-z]+))$", tag)
        if not m:
            continue
        n = int(m.group(1))
        f = (n - 1) // 3
        if m.group(2) == "unshaped":
            delay, bw, what = args.lan_delay, "0", "unshaped network (about %s one way, no bandwidth limit)" % args.lan_delay
        else:
            unit = {"mbit": "Mbit", "kbit": "Kbit", "gbit": "Gbit"}[m.group(5)]
            delay, bw, what = m.group(3), m.group(4) + unit, "%s one way, %s %s/s per node and direction" % (m.group(3), m.group(4), unit)
        runs = [json.loads(l) for l in open(path)]
        lines += ["## %d nodes, %s" % (n, what), "",
                  "| Protocol | Machines: executions | Machines: `commit_last` mean (min to max) | Simulator, cost table | Difference | Simulator, measured cost | Difference | Payloads per node: machines / simulator | Secret-sharing datagrams per node: machines / simulator |",
                  "|---|---|---|---|---|---|---|---|---|"]
        protocols = []
        for r in runs:
            if r["protocol"] not in protocols:
                protocols.append(r["protocol"])
        for protocol in protocols:
            mine = [r for r in runs if r["protocol"] == protocol]
            done = [r for r in mine if r["completed"]]
            if not done:
                lines.append("| `%s` | 0 of %d | not completed | | | | | | |" % (protocol, len(mine)))
                continue
            lat = [r["commit_last"] for r in done]
            nodes = [x for r in done for x in r["nodes"]]
            c_msg = sum(x["host_ns"]["input"] + x["host_ns"]["msg"] for x in nodes) / max(1, sum(x["steps"]["input"] + x["steps"]["msg"] for x in nodes))
            c_poll = sum(x["host_ns"]["callback"] + x["host_ns"]["poll"] for x in nodes) / max(1, sum(x["steps"]["callback"] + x["steps"]["poll"] for x in nodes))
            table = simulate(args.sim, protocol, f, delay, bw, None, args.lean_prefix)
            measured = simulate(args.sim, protocol, f, delay, bw, (c_msg, c_poll), args.lean_prefix)
            real = mean(lat)
            agree = all(r["agreement"] for r in mine)
            lines.append("| `%s` | %d of %d%s | %.4f s (%.4f to %.4f) | %.4f s | %+.1f%% | %.4f s | %+.1f%% | %.1f / %.1f | %.0f + %.0f / %.0f + %.0f |"
                         % (protocol, len(done), len(mine), "" if agree else ", DISAGREEMENT", real, min(lat), max(lat), table["commit_last"],
                            100 * (table["commit_last"] - real) / real, measured["commit_last"], 100 * (measured["commit_last"] - real) / real,
                            mean([x["payloads"] for x in nodes]), table["payloads"], mean([x["share_dg"] for x in nodes]),
                            mean([x["recon_dg"] for x in nodes]), table["share"], table["recon"]))
            lines.append("<!-- %s %s: measured cost per step %.1f us (messages and inputs), %.1f us (callbacks and polls) -->" % (tag, protocol, c_msg / 1e3, c_poll / 1e3))
        lines.append("")
    text = "\n".join(lines) + "\n"
    if args.output:
        open(args.output, "w", encoding="utf-8").write(text)
    print(text)


if __name__ == "__main__":
    main()
