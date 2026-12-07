#!/usr/bin/env python3
"""Check the invariants of a simulator event trace, without any simulator code.

usage: check_trace.py TRACE.jsonl [--quiet]

TRACE.jsonl is the JSON-lines trace of one execution, written by the trace observer when the
configuration has `trace = true` (and `trace_format = jsonl`, the default). Every line is one
event: {"t": <ns>, "ev": "<kind>", "node": <i>, ...}. The fields of each kind are listed in
src/observers/README.md. The checker reads the file once and re-derives these invariants:

  1. Time never decreases from one line to the next.
  2. Every `delivered` or `dropped` datagram has an earlier `sent` with the same `id`, sender and
     receiver; its `t0` is the time of that `sent`; it happens no earlier than the arrival time
     (`t0`) of that `sent`, which itself is no earlier than the send time.
  3. Per node, `cpu_begin` and `cpu_done` strictly alternate with the same step `id`, and
     cpu_done.t = cpu_begin.t + cpu_begin.t0 (the cost of the step).
  4. `emitted`, `committed`, `returned` and `func_request` events of a node occur only at the time
     of a `cpu_done` of that node (outputs are released when a step ends).
  5. Every `sent` of class `protocol` refers to an `emitted` `id` of the same node.
  6. A node has at most one `committed` and at most one `returned` event.
  7. After `crashed`, a node has no further event except `dropped` (and `assigned`, which only
     announces an input of the workload and is no action of the node).
  8. Every `func_delivered` has an earlier `func_reveal` with the same `id` and node, and its `t0`
     is the time of that reveal.
  9. Every `sent` of class `protocol` has at least the `size` of the `emitted` payload it carries: on
     the wire a datagram is its payload and, possibly, headers; it is never shorter.
 10. Every `assigned` event is at time 0: all inputs of the workload, the proposals and the valid
     votes, are announced at the start of the execution. Its `t0` is the time at which the input is
     given to the node: 0, or a later time for the spread of the inputs or of private votes.
 11. Every `proposed` and every `valid_vote` event of a node handles an input that was `assigned` to
     that node, with the same value (and, for a vote, the same source), no earlier than the `t0` of
     the assignment. An assignment is handled at most once.

For invariants 4, 5 and 9 the order of the lines inside one instant does not matter: the `cpu_done`
(or the `emitted`) may come before or after the event that needs it, as long as both carry the same
time. A line that is not an event of a known kind, or lacks a field an invariant needs, is a
violation too.

Every violation is printed as TRACE:LINE: message. Exit status: 0 if every invariant holds (a
one-line summary with the number of events, nodes, datagrams and steps is printed unless --quiet is
given), 1 if there is a violation, 2 if the trace cannot be read.
"""
import argparse
import json
import sys

KINDS = (
    "assigned", "proposed", "valid_vote", "emitted", "sent", "self_delivered", "delivered", "dropped",
    "cpu_begin", "cpu_done", "polled", "func_request", "func_reveal", "func_delivered", "committed",
    "returned", "crashed",
)
OUTPUTS = ("emitted", "committed", "returned", "func_request")  # released at the end of a step
AFTER_CRASH = ("dropped", "assigned")


def is_int(v):
    return isinstance(v, int) and not isinstance(v, bool)


class Checker:
    def __init__(self):
        self.violations = []  # (line, message)
        self.events = 0
        self.nodes = set()
        self.datagrams = 0
        self.steps = 0
        self.last_t = None
        self.sent = {}       # (id, sender, receiver) -> [(send time, arrival time)]
        self.step = {}       # node -> (line, begin time, cost, step id) of its step in progress
        self.done_at = {}    # node -> time of its last cpu_done
        self.emitted = {}    # (node, msg id) -> payload size
        self.committed = {}  # node -> line of its committed event
        self.returned = {}   # node -> line of its returned event
        self.crashed = {}    # node -> line of its crashed event
        self.reveals = {}    # (cb id, node) -> time of the func_reveal
        self.assigned = {}   # (node, class, source, value, value length) -> the t0 of its assignments not handled yet
        # checks that an event later in the same instant may still satisfy
        self.instant = None
        self.need_done = []     # (line, node, kind): needs a cpu_done of node at this instant
        self.need_emitted = []  # (line, node, msg id, wire size): needs an emitted with this id of node

    def bad(self, line, message):
        self.violations.append((line, message))

    def fields(self, line, e, *names):
        """The integer fields `names` of event e, or None (after reporting) if one is missing."""
        values = []
        for name in names:
            v = e.get(name)
            if not is_int(v):
                self.bad(line, "%s without an integer `%s`" % (e["ev"], name))
                return None
            values.append(v)
        return values

    def close_instant(self):
        """Time moves on: what was still needed at the previous instant did not come."""
        for line, node, kind in self.need_done:
            self.bad(line, "%s of node %d at %d, which is not the time of a cpu_done of that node"
                     % (kind, node, self.instant))
        for line, node, mid, _ in self.need_emitted:
            self.bad(line, "sent: protocol datagram %d of node %d has no emitted event" % (mid, node))
        self.need_done = []
        self.need_emitted = []

    def feed(self, line, text):
        try:
            e = json.loads(text)
        except ValueError as err:
            self.bad(line, "not JSON: %s" % err)
            return
        if not isinstance(e, dict) or not is_int(e.get("t")) or not is_int(e.get("node")) \
                or not isinstance(e.get("ev"), str):
            self.bad(line, "not an event: an object with integer `t` and `node` and a string `ev` is expected")
            return
        t, kind, node = e["t"], e["ev"], e["node"]
        if kind not in KINDS:
            self.bad(line, "unknown event kind `%s`" % kind)
            return
        self.events += 1
        self.nodes.add(node)
        if self.last_t is not None and t < self.last_t:                              # invariant 1
            self.bad(line, "time goes backwards: %d after %d" % (t, self.last_t))
        if t != self.instant:
            self.close_instant()
            self.instant = t
        self.last_t = t
        if node in self.crashed and kind not in AFTER_CRASH:                         # invariant 7
            self.bad(line, "%s of node %d after it crashed (line %d)" % (kind, node, self.crashed[node]))
        if kind in OUTPUTS and self.done_at.get(node) != t:                          # invariant 4
            self.need_done.append((line, node, kind))
        getattr(self, "on_" + kind, lambda *a: None)(line, t, node, e)

    # ---- per kind ----

    def on_assigned(self, line, t, node, e):
        if t != 0:                                                                   # invariant 10
            self.bad(line, "assigned: an input of node %d at %d, but every input is given at time 0" % (node, t))
        f = self.fields(line, e, "peer", "t0")
        if f is not None:
            key = (node, e.get("class"), f[0], e.get("value"), e.get("value_len"))
            self.assigned.setdefault(key, []).append(f[1])

    def handled(self, line, t, node, what, cls, source, e):
        """Node handles an input: an assignment of it that is due must be left."""
        due = self.assigned.get((node, cls, source, e.get("value"), e.get("value_len")), [])
        ready = [t0 for t0 in due if t0 <= t]
        if not ready:                                                                # invariant 11
            self.bad(line, "%s: node %d handles an input at %d that was not assigned to it by then%s"
                     % (what, node, t, " (it is assigned for %d)" % min(due) if due else ""))
        else:
            due.remove(min(ready))

    def on_proposed(self, line, t, node, e):
        self.handled(line, t, node, "proposed", "propose", node, e)

    def on_valid_vote(self, line, t, node, e):
        f = self.fields(line, e, "peer")
        if f is not None:
            self.handled(line, t, node, "valid_vote", "valid_vote", f[0], e)

    def wire_size(self, line, node, mid, wire, payload):
        if wire < payload:                                                           # invariant 9
            self.bad(line, "sent: protocol datagram %d of node %d has %d bytes on the wire, fewer than the %d of its payload"
                     % (mid, node, wire, payload))

    def on_sent(self, line, t, node, e):
        self.datagrams += 1
        f = self.fields(line, e, "peer", "id", "t0")
        if f is None:
            return
        peer, mid, arrive = f
        if arrive < t:                                                               # invariant 2
            self.bad(line, "sent: the arrival time %d is earlier than the send time %d" % (arrive, t))
        self.sent.setdefault((mid, node, peer), []).append((t, arrive))
        if e.get("class") != "protocol":
            return
        f = self.fields(line, e, "size")
        if f is None:
            return
        if (node, mid) in self.emitted:
            self.wire_size(line, node, mid, f[0], self.emitted[(node, mid)])
        else:                                                                        # invariant 5
            self.need_emitted.append((line, node, mid, f[0]))

    def arrival(self, line, t, node, e):
        f = self.fields(line, e, "peer", "id", "t0")
        if f is None:
            return
        peer, mid, sent_at = f
        kind = e["ev"]
        sends = self.sent.get((mid, peer, node))
        if not sends:                                                                # invariant 2
            self.bad(line, "%s: no earlier sent with id %d from node %d to node %d" % (kind, mid, peer, node))
            return
        matching = [arrive for (when, arrive) in sends if when == sent_at]
        if not matching:
            self.bad(line, "%s: t0 %d is not the send time %d of datagram %d from node %d to node %d"
                     % (kind, sent_at, sends[0][0], mid, peer, node))
        elif t < min(matching):
            self.bad(line, "%s at %d, before the arrival time %d of datagram %d from node %d to node %d"
                     % (kind, t, min(matching), mid, peer, node))

    on_delivered = arrival
    on_dropped = arrival

    def on_cpu_begin(self, line, t, node, e):
        self.steps += 1
        f = self.fields(line, e, "id", "t0")
        if node in self.step:                                                        # invariant 3
            self.bad(line, "cpu_begin of node %d while its step %d (line %d) is not done"
                     % (node, self.step[node][3], self.step[node][0]))
        if f is not None:
            self.step[node] = (line, t, f[1], f[0])

    def on_cpu_done(self, line, t, node, e):
        f = self.fields(line, e, "id")
        current = self.step.pop(node, None)
        if current is None:                                                          # invariant 3
            self.bad(line, "cpu_done of node %d without a cpu_begin before it" % node)
        elif f is not None:
            begun_line, begun, cost, sid = current
            if f[0] != sid:
                self.bad(line, "cpu_done of step %d, but the step in progress of node %d is %d (line %d)"
                         % (f[0], node, sid, begun_line))
            if t != begun + cost:
                self.bad(line, "cpu_done at %d, but step %d began at %d with cost %d: %d expected"
                         % (t, sid, begun, cost, begun + cost))
        self.done_at[node] = t
        self.need_done = [x for x in self.need_done if x[1] != node]

    def on_emitted(self, line, t, node, e):
        f = self.fields(line, e, "id", "size")
        if f is not None:
            mid, payload = f
            self.emitted[(node, mid)] = payload
            for sent_line, sender, sent_id, wire in self.need_emitted:
                if (sender, sent_id) == (node, mid):
                    self.wire_size(sent_line, node, mid, wire, payload)
            self.need_emitted = [x for x in self.need_emitted if (x[1], x[2]) != (node, mid)]

    def on_committed(self, line, t, node, e):
        if node in self.committed:                                                   # invariant 6
            self.bad(line, "second committed event of node %d (the first is at line %d)" % (node, self.committed[node]))
        else:
            self.committed[node] = line

    def on_returned(self, line, t, node, e):
        if node in self.returned:                                                    # invariant 6
            self.bad(line, "second returned event of node %d (the first is at line %d)" % (node, self.returned[node]))
        else:
            self.returned[node] = line

    def on_crashed(self, line, t, node, e):
        self.crashed.setdefault(node, line)

    def on_func_reveal(self, line, t, node, e):
        f = self.fields(line, e, "id")
        if f is not None:
            self.reveals[(f[0], node)] = t

    def on_func_delivered(self, line, t, node, e):
        f = self.fields(line, e, "id", "t0")
        if f is None:
            return
        due = self.reveals.get((f[0], node))
        if due is None:                                                              # invariant 8
            self.bad(line, "func_delivered: no earlier func_reveal with id %d for node %d" % (f[0], node))
        elif f[1] != due:
            self.bad(line, "func_delivered: t0 %d is not the time %d of the func_reveal of callback %d"
                     % (f[1], due, f[0]))


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.replace("usage: check_trace.py TRACE.jsonl [--quiet]\n\n", ""),
                                 formatter_class=argparse.RawDescriptionHelpFormatter,
                                 usage="check_trace.py TRACE.jsonl [--quiet]")
    ap.add_argument("trace", metavar="TRACE.jsonl", help="the JSON-lines trace of one execution")
    ap.add_argument("--quiet", action="store_true", help="print nothing when every invariant holds")
    args = ap.parse_args(argv)

    checker = Checker()
    try:
        with open(args.trace, encoding="utf-8", errors="replace") as f:
            for number, text in enumerate(f, 1):
                text = text.strip()
                if not text:
                    continue
                if checker.events == 0 and not checker.violations and not text.startswith("{"):
                    print("%s: not a JSON-lines trace (a text trace cannot be checked)" % args.trace, file=sys.stderr)
                    return 2
                checker.feed(number, text)
    except OSError as err:
        print("%s: %s" % (args.trace, err.strerror or err), file=sys.stderr)
        return 2
    checker.close_instant()

    if checker.violations:
        for line, message in sorted(checker.violations):
            print("%s:%d: %s" % (args.trace, line, message))
        print("%s: %d violation%s in %d events" % (args.trace, len(checker.violations),
                                                   "" if len(checker.violations) == 1 else "s", checker.events))
        return 1
    if not args.quiet:
        print("%s: all invariants hold (%d events, %d nodes, %d datagrams, %d steps)"
              % (args.trace, checker.events, len(checker.nodes), checker.datagrams, checker.steps))
    return 0


if __name__ == "__main__":
    sys.exit(main())
