#!/usr/bin/env python3
"""Validation on real machines (src/test/README.md): run build/realnode on a set of machines and
compare the latency with the simulator's.

usage: realnet.py setup                         copy realnode, the protocol libraries and the Lean
                                                runtime to every machine (~/realnet)
       realnet.py shape off | DELAY BW          network of the machines: unshaped, or one-way DELAY
                                                (e.g. 50ms) and BW per node and direction (e.g. 5mbit)
       realnet.py run --f F [--protocols A,B] [--runs N] [--tag NAME] [--out DIR]
                                                N executions of every protocol; one record per
                                                execution in DIR/<tag>.jsonl
       realnet.py status                        what the machines have

The machines are the lines of --hosts (default EC2-instances/ip_addresses.txt): number, instance id,
public address, private address. Node i runs on machine i mod (number of machines); with more nodes
than machines several nodes share a machine. Run from the repository root. The key file is --key.
"""
import argparse
import json
import os
import re
import subprocess
import sys
import time

REMOTE = "realnet"
PORT = 9100
OUT_BASE = 0x5000


def hosts_of(path):
    out = []
    for line in open(path, encoding="utf-8"):
        p = line.split()
        if len(p) >= 4 and not line.startswith("#"):
            out.append({"no": p[0], "public": p[2], "private": p[3]})
    return out


class Fleet:
    def __init__(self, args):
        self.hosts = hosts_of(args.hosts)
        self.key = args.key
        os.chmod(self.key, 0o600)
        self.ctl = os.path.expanduser("~/.ssh/realnet-%r@%h:%p")
        os.makedirs(os.path.expanduser("~/.ssh"), exist_ok=True)

    def opts(self):
        return ["-i", self.key, "-o", "IdentitiesOnly=yes", "-o", "StrictHostKeyChecking=accept-new", "-o", "ConnectTimeout=10",
                "-o", "ControlMaster=auto", "-o", "ControlPath=" + self.ctl, "-o", "ControlPersist=600", "-o", "LogLevel=ERROR"]

    def popen(self, host, command):
        return subprocess.Popen(["ssh"] + self.opts() + ["ubuntu@" + host["public"], command], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)

    def all(self, command, check=True):
        procs = [self.popen(h, command) for h in self.hosts]
        outs = []
        for h, p in zip(self.hosts, procs):
            o, e = p.communicate()
            if check and p.returncode != 0:
                sys.exit("machine %s: `%s` failed: %s" % (h["no"], command[:60], (e or o).strip()[:400]))
            outs.append(o)
        return outs

    def copy(self, files, dest):
        procs = [subprocess.Popen(["scp", "-q"] + self.opts() + files + ["ubuntu@%s:%s" % (h["public"], dest)]) for h in self.hosts]
        for h, p in zip(self.hosts, procs):
            if p.wait() != 0:
                sys.exit("copy to machine %s failed" % h["no"])


def library_of(protocol, lean_prefix):
    env = dict(os.environ, LEAN_PREFIX=lean_prefix)
    out = subprocess.run(["build/sim", "build", "--protocol_c", protocol], capture_output=True, text=True, env=env)
    m = re.search(r"(\S*libprotocol\.so)", out.stdout + out.stderr)
    if not m:
        sys.exit("no library for %s: %s" % (protocol, (out.stdout + out.stderr)[-300:]))
    return m.group(1)


def cmd_setup(fleet, args):
    fleet.all("mkdir -p %s/lib %s/proto && sudo sysctl -q -w net.ipv4.tcp_tw_reuse=1" % (REMOTE, REMOTE))
    import glob
    libdir = os.path.join(args.lean_prefix, "lib", "lean")
    runtime = [os.path.join(libdir, "libleanshared.so")] + sorted(f for f in glob.glob(os.path.join(libdir, "*.so")) if not f.endswith("/libleanshared.so"))
    have = fleet.all("ls -l %s/lib/libleanshared.so 2>/dev/null | awk '{print $5}'" % REMOTE)
    count = fleet.all("ls %s/lib/*.so 2>/dev/null | wc -l" % REMOTE)
    if any(h.strip() != str(os.path.getsize(runtime[0])) for h in have) or any(int(c) != len(runtime) for c in count):
        print("copying the Lean runtime (%d MB) ..." % (sum(os.path.getsize(f) for f in runtime) >> 20))
        fleet.copy(runtime, REMOTE + "/lib/")
    for protocol in args.protocols.split(","):
        lib = library_of(protocol, args.lean_prefix)
        tmp = "/tmp/realnet-%s.so" % protocol
        subprocess.run(["cp", lib, tmp], check=True)
        fleet.copy([tmp], "%s/proto/%s.so" % (REMOTE, protocol))
        os.remove(tmp)
        print("library of %s copied" % protocol)
    fleet.copy(["build/realnode"], REMOTE + "/realnode")
    print(fleet.all("cd %s && LD_LIBRARY_PATH=lib ./realnode 2>&1 | head -1; ls proto | tr '\\n' ' '" % REMOTE)[0].strip())


def shape_script(delay, bw, peers, ports):
    """Shell commands for one machine: every node of the machine gets its own class for what it sends
    (delay, then rate) and its own class for what it receives (rate). `ports` are the listening ports
    of the nodes on this machine, `peers` the private addresses of all machines."""
    dev = "$(ip -o -4 route show to default | awk '{print $5}' | head -1)"
    off = ("for d in %s lo ifb0; do sudo tc qdisc del dev $d root 2>/dev/null; sudo tc qdisc del dev $d ingress 2>/dev/null; done; true" % dev)
    if delay is None:
        return off
    lines = [off, "sudo modprobe ifb numifbs=1", "sudo ip link set ifb0 up", "DEV=%s" % dev]
    for d in ("$DEV", "lo"):
        lines += ["sudo tc qdisc add dev %s root handle 1: htb default 1" % d,
                  "sudo tc class add dev %s parent 1: classid 1:1 htb rate 10gbit" % d,
                  "sudo tc qdisc add dev %s handle ffff: ingress" % d]
    lines += ["sudo tc qdisc add dev ifb0 root handle 2: htb default 1", "sudo tc class add dev ifb0 parent 2: classid 2:1 htb rate 10gbit"]
    for k, port in enumerate(ports):
        cid = 10 + k
        base = OUT_BASE + (port - PORT) * 1024  # the block of source ports of this node's connections
        for d in ("$DEV", "lo"):
            # netem's rate is a link: every packet takes its length / rate, one after the other. A token
            # bucket (htb, tbf) would let the first 1600 bytes of every burst through at once.
            lines += ["sudo tc class add dev %s parent 1: classid 1:%d htb rate 10gbit" % (d, cid),
                      "sudo tc qdisc add dev %s parent 1:%d handle %d: netem delay %s rate %s limit 1000000" % (d, cid, cid, delay, bw),
                      "sudo tc filter add dev %s parent 1: protocol ip prio 1 u32 match ip protocol 6 0xff match ip sport %d 0xfc00 flowid 1:%d" % (d, base, cid),
                      "sudo tc filter add dev %s parent ffff: protocol ip prio 1 u32 match ip protocol 6 0xff match ip dport %d 0xffff action mirred egress redirect dev ifb0" % (d, port)]
        lines += ["sudo tc class add dev ifb0 parent 2: classid 2:%d htb rate 10gbit" % cid,
                  "sudo tc qdisc add dev ifb0 parent 2:%d handle %d: netem rate %s limit 1000000" % (cid, 100 + cid, bw),
                  "sudo tc filter add dev ifb0 parent 2: protocol ip prio 1 u32 match ip protocol 6 0xff match ip dport %d 0xffff flowid 2:%d" % (port, cid)]
    return off + "; " + " && ".join(lines[1:])


def cmd_shape(fleet, args):
    delay, bw = (None, None) if args.spec[0] == "off" else (args.spec[0], args.spec[1])
    m = len(fleet.hosts)
    procs = []
    for k, h in enumerate(fleet.hosts):
        ports = [PORT + i for i in range(args.nodes) if i % m == k]
        procs.append(fleet.popen(h, shape_script(delay, bw, [x["private"] for x in fleet.hosts], ports)))
    for h, p in zip(fleet.hosts, procs):
        o, e = p.communicate()
        if p.returncode != 0:
            sys.exit("shaping machine %s failed: %s" % (h["no"], (e or o).strip()[:500]))
    print("network: %s" % ("unshaped" if delay is None else "%s one way, %s per node and direction, %d nodes" % (delay, bw, args.nodes)))


def one_run(fleet, protocol, f, seed, timeout, extra, salt=0):
    n, m = 3 * f + 1, len(fleet.hosts)
    peers = ",".join("%s:%d" % (fleet.hosts[i % m]["private"], PORT + i) for i in range(n))
    start = time.time_ns() + int(args_lead * 1e9)
    lib = "toy" if protocol == "toy" else "proto/%s.so" % protocol
    per_host = {}
    for i in range(n):
        per_host.setdefault(i % m, []).append(
            "./realnode --lib %s --id %d --f %d --peers %s --start-at %d --seed %d --timeout-s %d --out-port-base %d --out-port-salt %d %s"
            % (lib, i, f, peers, start, seed, timeout, OUT_BASE + i * 1024, salt, extra))
    procs = []
    for k, cmds in per_host.items():
        script = "cd %s || exit 1; export LD_LIBRARY_PATH=lib; " % REMOTE + " ".join("( %s ) &" % c for c in cmds) + " wait"
        procs.append(fleet.popen(fleet.hosts[k], script))
    nodes, errors = [], []
    for p in procs:
        o, e = p.communicate()
        for line in o.splitlines():
            if line.startswith("{"):
                nodes.append(json.loads(line))
        if e.strip():
            errors.append(e.strip()[:300])
    nodes.sort(key=lambda r: r["id"])
    ok = len(nodes) == n and all(r["committed"] and not r["failed"] for r in nodes)
    values = {r["value_sha256"] for r in nodes if r["committed"]}
    return {"protocol": protocol, "n": n, "f": f, "seed": seed, "completed": ok, "agreement": len(values) <= 1,
            "commit_last": max(r["latency_ns"] for r in nodes) / 1e9 if ok else None,
            "commit_first": min(r["latency_ns"] for r in nodes) / 1e9 if ok else None, "nodes": nodes, "errors": errors}


args_lead = 2.0


def cmd_run(fleet, args):
    global args_lead
    args_lead = args.lead
    os.makedirs(args.out, exist_ok=True)
    path = os.path.join(args.out, args.tag + ".jsonl")
    with open(path, "a", encoding="utf-8") as out:
        for protocol in args.protocols.split(","):
            lat = []
            for k in range(args.runs):
                r = one_run(fleet, protocol, args.f, args.seed + k, args.timeout, args.extra, salt=int(time.time()) // 3)
                r["tag"] = args.tag
                out.write(json.dumps(r) + "\n")
                out.flush()
                if r["completed"]:
                    lat.append(r["commit_last"])
                else:
                    print("  %s run %d: not completed %s %s" % (protocol, k, [x.get("reason") for x in r["nodes"]], r["errors"][:1]))
            if lat:
                lat.sort()
                print("%-8s n=%d %-14s %d/%d completed  commit_last mean %.4f  min %.4f  median %.4f  max %.4f"
                      % (protocol, 3 * args.f + 1, args.tag, len(lat), args.runs, sum(lat) / len(lat), lat[0], lat[len(lat) // 2], lat[-1]))
            else:
                print("%-8s n=%d %-14s 0/%d completed" % (protocol, 3 * args.f + 1, args.tag, args.runs))
    print("records in", path)


def cmd_status(fleet, args):
    for h, o in zip(fleet.hosts, fleet.all("ls %s/proto 2>/dev/null | tr '\\n' ' '; tc qdisc show | grep -c netem; chronyc tracking | grep 'System time'" % REMOTE, check=False)):
        print("machine %s: %s" % (h["no"], " | ".join(o.split("\n")[:3])))


def main():
    ap = argparse.ArgumentParser(description="Run build/realnode on real machines.")
    ap.add_argument("--hosts", default="EC2-instances/ip_addresses.txt")
    ap.add_argument("--key", default="EC2-instances/simulator-c7i-xlarge.pem")
    ap.add_argument("--lean-prefix", default=os.environ.get("LEAN_PREFIX", os.path.expanduser("~/.cache/lean-toolchains/lean-4.35.0-linux")))
    sub = ap.add_subparsers(dest="cmd", required=True)
    s = sub.add_parser("setup")
    s.add_argument("--protocols", default="Das,Dumbo,DumboNG,Jumbo")
    s = sub.add_parser("shape")
    s.add_argument("spec", nargs="+")
    s.add_argument("--nodes", type=int, default=4)
    s = sub.add_parser("run")
    s.add_argument("--f", type=int, default=1)
    s.add_argument("--protocols", default="Das,Dumbo,DumboNG,Jumbo")
    s.add_argument("--runs", type=int, default=30)
    s.add_argument("--seed", type=int, default=1)
    s.add_argument("--timeout", type=int, default=120)
    s.add_argument("--lead", type=float, default=2.0, help="seconds between launching and the common start time")
    s.add_argument("--tag", default="unshaped")
    s.add_argument("--out", default="results/realnet")
    s.add_argument("--extra", default="")
    sub.add_parser("status")
    args = ap.parse_args()
    fleet = Fleet(args)
    {"setup": cmd_setup, "shape": cmd_shape, "run": cmd_run, "status": cmd_status}[args.cmd](fleet, args)


if __name__ == "__main__":
    main()
