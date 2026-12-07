#!/usr/bin/env python3
"""Plot one metric of a summary.csv as an SVG bar chart: the mean per label with 95% CI whiskers.

usage: plot_svg.py SUMMARY.csv -o OUT.svg [--metric commit_last]

SUMMARY.csv is a summary written by the simulator: the `summary.csv` of a scenario, or the one at
the root of a sweep or of an experiment (which has more columns in front of `label`; their values
are put in front of the label unless the label already contains them as `key=value`). Every row
of the chosen metric becomes one horizontal bar, in the order of the file:

  - the bar is the mean of the metric over the compliant executions of that label, in seconds;
  - the whisker spans mean - ci95 .. mean + ci95, the 95% confidence interval of the mean (a label
    with a single execution has no whisker). The axis starts at zero and covers every mean; a
    whisker that reaches more than half the span of the means beyond them is cut at the end of the
    axis and ends in an arrowhead instead of a cap (the written value is never cut);
  - the value is written at the end of the bar as `mean ± ci95`;
  - a label without any compliant execution keeps its row and says so.

The chart is one self-contained SVG file: no script, no external font or style sheet. All bars have
one colour, because the labels are names, not a scale. The colours follow the viewer's light or dark
setting where the SVG is shown by a browser; plain attribute colours (the light set) are the
fallback elsewhere. Hovering a row in a browser shows its numbers (count, completed, percentiles);
the means, intervals and counts are also in the description of the SVG, for screen readers.

Exit status: 0 on success, 1 if the file cannot be read, has no row of the metric, or the SVG
cannot be written. Only the Python standard library is used.
"""
import argparse
import csv
import math
import os
import sys
from xml.sax.saxutils import escape, quoteattr

FIXED = ["label", "metric", "count", "completed", "mean", "std", "ci95", "p50", "p90", "p95", "p99", "min", "max"]

# Colours: (light, dark). One series, so one hue for every bar; text and rules use ink tones.
SURFACE = ("#fcfcfb", "#1a1a19")
INK = ("#0b0b0b", "#f0efec")        # title, whiskers
INK_2 = ("#52514e", "#c3c2b7")      # labels, values
MUTED = ("#898781", "#898781")      # axis ticks, notes
GRID = ("#e1e0d9", "#2c2c2a")
AXIS = ("#c3c2b7", "#383835")
SERIES = ("#2a78d6", "#3987e5")

FONT = 'system-ui, -apple-system, "Segoe UI", sans-serif'
LABEL_MAX = 48      # longer labels are cut (the tooltip has the whole label)
PLOT_W = 420        # width of the value axis
ROW = 30            # height of a row
BAR = 16            # thickness of a bar
TOP, BOTTOM = 64, 46
VALUE_ROOM = 150    # room right of the plot for "mean ± ci95"


# Character widths in em of a wide UI sans-serif font, by class; see text_width.
WIDTHS = (("ijl.,;:|'", 0.34), ("frt()[]/\\- !", 0.42), ("mwMW@%…", 1.0), ("=+±~<>#&^", 0.84))


def text_width(text, size=12.0):
    """An upper estimate of the width of a text in pixels. An SVG file cannot measure its texts, so
    room is reserved with this estimate; it is generous enough for the wide system fonts."""
    em = 0.0
    for ch in text:
        for chars, width in WIDTHS:
            if ch in chars:
                em += width
                break
        else:
            em += 1.0 if ord(ch) >= 0x1100 else 0.79 if ch.isupper() else 0.67
    return em * size


def to_float(text):
    try:
        v = float(text)
    except (TypeError, ValueError):
        return None
    return v if math.isfinite(v) else None


def display_label(row, extra):
    """The label of a row; the values of the leading columns are added unless the label has them."""
    label = row.get("label") or ""
    missing = [row.get(c) or "" for c in extra if "%s=%s" % (c, row.get(c) or "") not in label]
    return " / ".join([v for v in missing if v] + [label]) if missing else label


def nice_axis(lo, hi):
    """Lower end, upper end, step and decimals of an axis of about five steps that covers lo .. hi."""
    span = hi - lo
    if span <= 0:
        span = abs(hi) if hi else 1.0
    raw = span / 5.0
    power = math.floor(math.log10(raw))
    step, decimals = 10.0 ** (power + 1), max(0, -(power + 1))
    for mult, extra in ((1, 0), (2, 0), (2.5, 1), (5, 0)):
        if mult * 10.0 ** power >= raw * (1 - 1e-9):
            step, decimals = mult * 10.0 ** power, max(0, -power + extra)
            break
    return math.floor(lo / step + 1e-9) * step, math.ceil(hi / step - 1e-9) * step, step, decimals


def read_rows(path, metric):
    with open(path, newline="", encoding="utf-8", errors="replace") as f:
        reader = csv.DictReader(f)
        columns = list(reader.fieldnames or [])
        if "label" not in columns or "metric" not in columns or "mean" not in columns:
            raise ValueError("not a summary: the columns label, metric and mean are expected")
        extra = [c for c in columns if c not in FIXED]
        rows, metrics = [], []
        for row in reader:
            if row.get("metric") not in metrics:
                metrics.append(row.get("metric"))
            if row.get("metric") != metric:
                continue
            mean = to_float(row.get("mean"))
            rows.append({"label": display_label(row, extra), "mean": mean,
                         "ci": (to_float(row.get("ci95")) or 0.0) if mean is not None else 0.0,
                         "count": row.get("count") or "0", "completed": row.get("completed") or "",
                         "p50": to_float(row.get("p50")), "p90": to_float(row.get("p90")), "max": to_float(row.get("max"))})
    if not rows:
        raise ValueError("no row of metric %s (the file has: %s)" % (metric, ", ".join(m for m in metrics if m) or "no metric"))
    return rows


def num(v):
    return "%.4f" % v


def value_text(r):
    if r["mean"] is None:
        return "no compliant execution"
    return "%s ± %s" % (num(r["mean"]), num(r["ci"])) if r["ci"] > 0 else num(r["mean"])


def tooltip(r):
    if r["mean"] is None:
        return "%s\nno compliant execution (completed %s)" % (r["label"], r["completed"] or "0/0")
    lines = [r["label"], "mean %s s, 95%% CI ± %s s" % (num(r["mean"]), num(r["ci"])),
             "%s compliant executions (completed %s)" % (r["count"], r["completed"])]
    if r["p50"] is not None and r["p90"] is not None and r["max"] is not None:
        lines.append("p50 %s s, p90 %s s, max %s s" % (num(r["p50"]), num(r["p90"]), num(r["max"])))
    return "\n".join(lines)


def bar_path(x0, x1, y, h):
    """A bar from the baseline x0 to the value x1: square at the baseline, rounded at the data end."""
    w = abs(x1 - x0)
    if w < 0.5:  # too short to see: one pixel on the value's side of the baseline
        w, x1 = 1.0, x0 + (1.0 if x1 >= x0 else -1.0)
    r = min(4.0, w, h / 2.0)
    s = 1 if x1 >= x0 else -1  # direction of growth
    return ("M%.1f,%.1f H%.1f A%.1f,%.1f 0 0 %d %.1f,%.1f V%.1f A%.1f,%.1f 0 0 %d %.1f,%.1f H%.1f Z"
            % (x0, y, x1 - s * r, r, r, 1 if s > 0 else 0, x1, y + r, y + h - r, r, r, 1 if s > 0 else 0, x1 - s * r, y + h, x0))


def render(rows, metric, source):
    shown = [r["label"] if len(r["label"]) <= LABEL_MAX else r["label"][:LABEL_MAX - 1] + "…" for r in rows]
    left = int(math.ceil(max(text_width(s) for s in shown))) + 26
    height = TOP + ROW * len(rows) + BOTTOM
    values = [r for r in rows if r["mean"] is not None]
    # The axis starts at zero and covers every mean. A whisker is covered as long as it stays within
    # half the span of the means beyond them; a wider one (two executions give a very wide interval)
    # is cut at the end of the axis and gets an arrowhead, so that it does not flatten every bar.
    m_lo = min([0.0] + [r["mean"] for r in values])
    m_hi = max([0.0] + [r["mean"] for r in values])
    span = (m_hi - m_lo) or 1.0
    lo = max(min([0.0] + [r["mean"] - r["ci"] for r in values]), m_lo - span / 2.0) if m_lo < 0 else 0.0
    hi = min(max([0.0] + [r["mean"] + r["ci"] for r in values]), m_hi + span / 2.0)
    if hi <= lo:
        hi = lo + 1.0
    lo, hi, step, decimals = nice_axis(lo, hi)
    slack = (hi - lo) * 1e-9
    cut = any(r["mean"] - r["ci"] < lo - slack or r["mean"] + r["ci"] > hi + slack for r in values)

    def x(v):
        return left + (min(max(v, lo), hi) - lo) / (hi - lo) * PLOT_W

    title = "Mean %s per label" % metric
    subtitle = "seconds; whiskers: 95% confidence interval of the mean"
    if cut:
        subtitle += "; arrow: continues beyond the axis"
    width = max(left + PLOT_W + VALUE_ROOM, int(text_width(subtitle)) + 32)
    described = "; ".join("%s: %s" % (r["label"], value_text(r) + (" s, n = %s" % r["count"] if r["mean"] is not None else ""))
                          for r in rows)
    light = dict(surface=SURFACE[0], ink=INK[0], ink2=INK_2[0], muted=MUTED[0], grid=GRID[0], axis=AXIS[0], series=SERIES[0])
    dark = dict(surface=SURFACE[1], ink=INK[1], ink2=INK_2[1], muted=MUTED[1], grid=GRID[1], axis=AXIS[1], series=SERIES[1])
    variables = "--surface:{surface};--ink:{ink};--ink-2:{ink2};--muted:{muted};--grid:{grid};--axis:{axis};--series-1:{series}"

    o = []
    o.append('<svg xmlns="http://www.w3.org/2000/svg" width="%d" height="%d" viewBox="0 0 %d %d" role="img" '
             'aria-labelledby="chart-title chart-desc">' % (width, height, width, height))
    o.append('<title id="chart-title">%s (%s)</title>' % (escape(title), escape(subtitle)))
    o.append('<desc id="chart-desc">Source: %s. %s</desc>' % (escape(source), escape(described)))
    # The attributes carry the light colours; where style sheets work, the variables replace them
    # and follow the viewer's colour scheme.
    o.append("<style>")
    o.append(".viz{%s}" % variables.format(**light))
    o.append("@media (prefers-color-scheme: dark){.viz{%s}}" % variables.format(**dark))
    o.append(".surface{fill:var(--surface)}.ink{fill:var(--ink)}.ink-2{fill:var(--ink-2)}.muted{fill:var(--muted)}")
    o.append(".grid{stroke:var(--grid)}.axis{stroke:var(--axis)}.bar{fill:var(--series-1)}")
    o.append(".whisker{stroke:var(--ink)}.halo{stroke:var(--surface)}.band{fill:var(--ink);fill-opacity:0}")
    o.append(".row:hover .band{fill-opacity:0.05}.row:hover .bar{filter:brightness(1.12)}")
    o.append(".num{font-variant-numeric:tabular-nums}")
    o.append("</style>")
    o.append('<g class="viz" font-family=%s font-size="12">' % quoteattr(FONT))
    o.append('<rect class="surface" width="%d" height="%d" fill="%s"/>' % (width, height, SURFACE[0]))
    o.append('<text class="ink" x="16" y="28" font-size="15" font-weight="600" fill="%s">%s</text>' % (INK[0], escape(title)))
    o.append('<text class="ink-2" x="16" y="46" fill="%s">%s</text>' % (INK_2[0], escape(subtitle)))

    # value axis: hairline grid and tick labels, under the bars
    bottom = TOP + ROW * len(rows)
    ticks = int(round((hi - lo) / step))
    for k in range(ticks + 1):
        v = lo + k * step
        o.append('<line class="grid" x1="%.1f" y1="%d" x2="%.1f" y2="%d" stroke="%s" stroke-width="1"/>' % (x(v), TOP, x(v), bottom, GRID[0]))
        o.append('<text class="muted num" x="%.1f" y="%d" text-anchor="middle" font-size="11" fill="%s">%.*f</text>'
                 % (x(v), bottom + 16, MUTED[0], decimals, v if abs(v) > step / 1e6 else 0.0))
    o.append('<text class="muted" x="%.1f" y="%d" text-anchor="middle" font-size="11" fill="%s">%s (s)</text>'
             % (left + PLOT_W / 2.0, bottom + 34, MUTED[0], escape(metric)))

    base = x(0.0)
    for i, r in enumerate(rows):
        top = TOP + ROW * i
        mid = top + ROW / 2.0
        o.append('<g class="row">')
        o.append("<title>%s</title>" % escape(tooltip(r)))
        # the whole row is the hover target, not only the painted bar
        o.append('<rect class="band" x="0" y="%d" width="%d" height="%d" fill="%s" fill-opacity="0"/>' % (top, width, ROW, INK[0]))
        o.append('<text class="ink-2" x="%d" y="%.1f" text-anchor="end" dominant-baseline="central" fill="%s">%s</text>'
                 % (left - 10, mid, INK_2[0], escape(shown[i])))
        if r["mean"] is None:
            note = value_text(r)
            o.append('<rect class="surface" x="%.1f" y="%.1f" width="%.1f" height="16" fill="%s"/>'
                     % (base + 5, mid - 8, text_width(note) + 6, SURFACE[0]))
            o.append('<text class="muted" x="%.1f" y="%.1f" dominant-baseline="central" fill="%s">%s</text>'
                     % (base + 8, mid, MUTED[0], escape(note)))
        else:
            o.append('<path class="bar" d="%s" fill="%s"/>' % (bar_path(base, x(r["mean"]), mid - BAR / 2.0, BAR), SERIES[0]))
            end = x(r["mean"])
            if r["ci"] > 0:
                v0, v1 = r["mean"] - r["ci"], r["mean"] + r["ci"]
                a, b = x(v0), x(v1)  # x() stops at the ends of the axis
                shape = "M%.1f,%.1f H%.1f" % (a, mid, b)
                # an end inside the axis is a cap; an end cut by the axis is an arrowhead
                if v0 >= lo - slack:
                    shape += " M%.1f,%.1f V%.1f" % (a, mid - 4, mid + 4)
                else:
                    shape += " M%.1f,%.1f L%.1f,%.1f L%.1f,%.1f" % (a + 4, mid - 4, a, mid, a + 4, mid + 4)
                if v1 <= hi + slack:
                    shape += " M%.1f,%.1f V%.1f" % (b, mid - 4, mid + 4)
                else:
                    shape += " M%.1f,%.1f L%.1f,%.1f L%.1f,%.1f" % (b - 4, mid - 4, b, mid, b - 4, mid + 4)
                # a ring in the surface colour keeps the whisker readable where it lies on the bar
                o.append('<path class="halo" d="%s" fill="none" stroke="%s" stroke-width="4.5" stroke-linecap="round" stroke-linejoin="round"/>'
                         % (shape, SURFACE[0]))
                o.append('<path class="whisker" d="%s" fill="none" stroke="%s" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round"/>'
                         % (shape, INK[0]))
                end = max(end, b)
            at = max(end, base) + 8
            # the grid is interrupted behind the value, so that no rule runs through the digits
            o.append('<rect class="surface" x="%.1f" y="%.1f" width="%.1f" height="16" fill="%s"/>'
                     % (at - 3, mid - 8, text_width(value_text(r)) + 6, SURFACE[0]))
            o.append('<text class="ink-2 num" x="%.1f" y="%.1f" dominant-baseline="central" fill="%s">%s</text>'
                     % (at, mid, INK_2[0], escape(value_text(r))))
        o.append("</g>")
    # the baseline all bars grow from, over the bars' square ends
    o.append('<line class="axis" x1="%.1f" y1="%d" x2="%.1f" y2="%d" stroke="%s" stroke-width="1"/>' % (base, TOP, base, bottom, AXIS[0]))
    o.append("</g>")
    o.append("</svg>")
    return "\n".join(o) + "\n"


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.replace("usage: plot_svg.py SUMMARY.csv -o OUT.svg [--metric commit_last]\n\n", ""),
                                 formatter_class=argparse.RawDescriptionHelpFormatter,
                                 usage="plot_svg.py SUMMARY.csv -o OUT.svg [--metric commit_last]")
    ap.add_argument("summary", metavar="SUMMARY.csv", help="a summary.csv of the simulator")
    ap.add_argument("-o", "--out", metavar="OUT.svg", required=True, help="the SVG file to write")
    ap.add_argument("--metric", default="commit_last",
                    help="commit_first, commit_median, commit_mean or commit_last (default: commit_last)")
    args = ap.parse_args(argv)
    try:
        rows = read_rows(args.summary, args.metric)
    except (OSError, ValueError, csv.Error) as err:
        print("plot_svg.py: %s: %s" % (args.summary, getattr(err, "strerror", None) or err), file=sys.stderr)
        return 1
    try:
        with open(args.out, "w", encoding="utf-8") as f:
            # the description names the file by its directory and name, not by where the results lie
            source = os.path.join(os.path.basename(os.path.dirname(os.path.abspath(args.summary))), os.path.basename(args.summary))
            f.write(render(rows, args.metric, source.replace(os.sep, "/")))
    except OSError as err:
        print("plot_svg.py: cannot write %s: %s" % (args.out, err.strerror or err), file=sys.stderr)
        return 1
    print("wrote %s (%d bars of %s)" % (args.out, len(rows), args.metric))
    return 0


if __name__ == "__main__":
    sys.exit(main())
