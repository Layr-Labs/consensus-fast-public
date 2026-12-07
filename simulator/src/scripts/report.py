#!/usr/bin/env python3
"""Write a Markdown report of a results directory of the simulator.

usage: report.py RESULTS_DIR [-o REPORT.md]

The script walks RESULTS_DIR and writes one section for every directory that holds a `summary.csv`
(the output directory of a scenario, or the root of a sweep or of an experiment, whose summary has
more columns in front of `label`). A section contains:

  - the parameters of the scenario, from `scenario.cfg` when the directory has one;
  - the completion counts: executions, completed, compliant, from `compliance.csv` (a directory
    without one, such as the root of a sweep, has them in the `completed` column of its table);
  - one table with the metric rows of `summary.csv`: for every group (all executions, and each
    drawn adversary behaviour) and every metric, the number of contributing executions, the
    completed/total count, mean, standard deviation, 95% confidence half-width, percentiles,
    minimum and maximum, in seconds. The headline metric named in `scenario.cfg` is in bold;
  - the executions of `compliance.csv` that are not compliant, with their reason (at most 50 are
    listed; the counts per reason cover all of them);
  - the SVG plots found in the directory (scripts/plot_svg.py), as images.

The report is written to REPORT.md inside RESULTS_DIR unless -o names another file. It contains no
date and no host name: the same results give the same report. Exit status: 0 on success, 1 if
RESULTS_DIR holds no summary.csv or the report cannot be written.

Only the Python standard library is used.
"""
import argparse
import csv
import os
import sys
from urllib.parse import quote

FIXED = ["label", "metric", "count", "completed", "mean", "std", "ci95", "p50", "p90", "p95", "p99", "min", "max"]
NUMERIC = ["mean", "std", "ci95", "p50", "p90", "p95", "p99", "min", "max"]
# the parameters shown under a scenario's title, in this order, when scenario.cfg has them
PARAMETERS = ["protocol_c", "f", "workload", "inputs", "input_size", "delta", "bw_up", "bw_down", "packet_header", "header", "cost", "c_msg",
              "c_poll", "byzantine", "faulty_count", "crash_at", "poll_period", "t_max", "runs", "seed", "headline"]
MAX_LISTED = 50


def read_csv(path):
    """The rows of a CSV file as dictionaries and its column names; (None, None) if it cannot be read."""
    try:
        with open(path, newline="", encoding="utf-8", errors="replace") as f:
            reader = csv.DictReader(f)
            rows = [row for row in reader]
            return rows, list(reader.fieldnames or [])
    except (OSError, csv.Error):
        return None, None


def read_cfg(path):
    """The `key = value` lines of a scenario.cfg; {} if there is no such file."""
    cfg = {}
    try:
        with open(path, encoding="utf-8", errors="replace") as f:
            for line in f:
                line = line.split("#", 1)[0]
                if "=" in line:
                    key, value = line.split("=", 1)
                    cfg[key.strip()] = value.strip()
    except OSError:
        pass
    return cfg


def cell(text):
    """A value as the content of a Markdown table cell."""
    text = "" if text is None else str(text)
    return text.replace("\\", "\\\\").replace("|", "\\|").replace("\n", " ").replace("\r", " ")


def number(text):
    """A number of summary.csv with four decimals; a dash where the cell is empty."""
    try:
        return "%.4f" % float(text)
    except (TypeError, ValueError):
        return "-"


def table(header, rows):
    lines = ["| " + " | ".join(header) + " |", "|" + "|".join(" --- " for _ in header) + "|"]
    lines += ["| " + " | ".join(row) + " |" for row in rows]
    return "\n".join(lines)


def metric_table(rows, columns, headline):
    extra = [c for c in columns if c not in FIXED]  # the swept keys, or protocol and scenario
    header = extra + ["label", "metric", "count", "completed", "mean (s)", "std", "ci95", "p50", "p90", "p95", "p99",
                      "min", "max"]
    body = []
    for row in rows:
        metric = cell(row.get("metric"))
        if headline and row.get("metric") == headline:
            metric = "**%s**" % metric
        body.append([cell(row.get(c)) for c in extra] + [cell(row.get("label")), metric, cell(row.get("count")),
                                                       cell(row.get("completed"))] + [number(row.get(c)) for c in NUMERIC])
    return table(header, body)


def completion(compliance_rows):
    """One sentence with the completion counts of a scenario, from its compliance.csv."""
    total = len(compliance_rows)
    completed = sum(1 for r in compliance_rows if r.get("completed") == "true")
    compliant = sum(1 for r in compliance_rows if r.get("compliant") == "true")
    return "Executions: %d, completed: %d, compliant: %d." % (total, completed, compliant)


def violated(row):
    names = [("agreement", "agreement"), ("validity", "validity"), ("external_validity", "external validity")]
    return ", ".join(text for key, text in names if row.get(key) == "false")


def noncompliant_section(rows):
    bad = [r for r in rows if r.get("compliant") != "true"]
    if not bad:
        return "Every execution is compliant."
    reasons = {}
    for r in bad:
        reason = r.get("compliance_reason") or "not evaluated"
        reasons[reason] = reasons.get(reason, 0) + 1
    out = ["Not compliant: %d of %d executions (%s)." % (
        len(bad), len(rows), "; ".join("%s: %d" % (cell(k), v) for k, v in reasons.items())), ""]
    body = [[cell(r.get("run")), cell(r.get("behaviour")), cell(r.get("completed")), cell(r.get("reason")),
             cell(r.get("compliance_reason") or "not evaluated"), cell(violated(r)) or "-",
             cell(r.get("ledger_violations")) or "-"] for r in bad[:MAX_LISTED]]
    out.append(table(["run", "behaviour", "completed", "end reason", "why not compliant", "safety violated",
                      "ledger violations"], body))
    if len(bad) > MAX_LISTED:
        out += ["", "%d more are listed in `compliance.csv`." % (len(bad) - MAX_LISTED)]
    return "\n".join(out)


def section(directory, title, report_dir):
    """The Markdown of one directory with a summary.csv, as a list of paragraphs."""
    rows, columns = read_csv(os.path.join(directory, "summary.csv"))
    parts = ["## %s" % title]
    if rows is None or "label" not in columns or "metric" not in columns:
        parts.append("`summary.csv` cannot be read as a summary (columns `label` and `metric` are expected).")
        return parts
    cfg = read_cfg(os.path.join(directory, "scenario.cfg"))
    shown = ["`%s = %s`" % (key, cfg[key]) for key in PARAMETERS if cfg.get(key)]
    if shown:
        parts.append("Parameters (`scenario.cfg`): " + ", ".join(shown) + ".")
    compliance, compliance_columns = read_csv(os.path.join(directory, "compliance.csv"))
    if compliance is not None and "compliant" not in (compliance_columns or []):
        compliance = None
    if compliance is not None:
        parts.append(completion(compliance))
    elif rows:  # a sweep or experiment root: the `completed` column of the table carries the counts
        parts.append("Completion counts: see the `completed` column (completed/all executions of each label).")
    if rows:
        parts.append(metric_table(rows, columns, cfg.get("headline")))
    else:
        parts.append("`summary.csv` has no row.")
    if compliance is not None:
        parts.append(noncompliant_section(compliance))
    for name in sorted(os.listdir(directory)):
        if name.lower().endswith(".svg"):
            link = os.path.relpath(os.path.join(directory, name), report_dir).replace(os.sep, "/")
            parts.append("![%s](%s)" % (cell(os.path.splitext(name)[0]), quote(link, safe="/=;,+@")))
    return parts


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.replace("usage: report.py RESULTS_DIR [-o REPORT.md]\n\n", ""),
                                 formatter_class=argparse.RawDescriptionHelpFormatter,
                                 usage="report.py RESULTS_DIR [-o REPORT.md]")
    ap.add_argument("results", metavar="RESULTS_DIR", help="a results directory of the simulator")
    ap.add_argument("-o", "--output", metavar="REPORT.md", help="the report to write (default: RESULTS_DIR/REPORT.md)")
    args = ap.parse_args(argv)

    root = args.results
    if not os.path.isdir(root):
        print("report.py: %s is not a directory" % root, file=sys.stderr)
        return 1
    output = args.output or os.path.join(root, "REPORT.md")
    report_dir = os.path.dirname(os.path.abspath(output))
    name = os.path.basename(os.path.abspath(root))

    parts = ["# Simulation results: %s" % name,
             "Generated by `scripts/report.py` from the `summary.csv`, `scenario.cfg` and `compliance.csv` files of the "
             "results directory `%s`. Latencies are simulated seconds between t1, the time at which every non-faulty node has proposed, "
             "and the commit of a non-faulty node: `commit_first`, `commit_median`, `commit_mean` and `commit_last` over "
             "the nodes of one execution, then aggregated over the executions. Only compliant executions enter the "
             "aggregates: `count` is their number, `completed` is completed/all executions, `ci95` is the half-width of "
             "the 95%% confidence interval of the mean." % cell(name)]
    sections = 0
    for directory, subdirs, files in os.walk(root):
        subdirs.sort()
        if "summary.csv" not in files:
            continue
        rel = os.path.relpath(directory, root).replace(os.sep, "/")
        parts += section(directory, name if rel == "." else rel, report_dir)
        sections += 1
    if sections == 0:
        print("report.py: no summary.csv under %s" % root, file=sys.stderr)
        return 1
    try:
        with open(output, "w", encoding="utf-8") as f:
            f.write("\n\n".join(parts) + "\n")
    except OSError as err:
        print("report.py: cannot write %s: %s" % (output, err.strerror or err), file=sys.stderr)
        return 1
    print("wrote %s (%d section%s)" % (output, sections, "" if sections == 1 else "s"))
    return 0


if __name__ == "__main__":
    sys.exit(main())
