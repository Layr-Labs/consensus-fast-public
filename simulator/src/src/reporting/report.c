/* Reporting (docs/architecture.md 3.10): execution records and aggregates as files. Everything here is
 * formatting: the numbers come from the records and from src/statistics. README.md gives the exact
 * layout of every file. */
#include "reporting/report.h"

#include <inttypes.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

const char *const report_summary_header = "label,metric,count,completed,mean,std,ci95,p50,p90,p95,p99,min,max";

static const char *const compliance_header =
    "label,run,behaviour,completed,reason,agreement,validity,external_validity,compliant,compliance_reason,ledger_violations";
static const char *const fairness_header = "label,run,big_step,poll_gap,callback_wait,small_step,deal_delay,evals_prompt";

#define HEX_BYTES 8 /* how much of a value is shown */

/* ---- text ---- */

/* Length of the UTF-8 sequence that starts at s, or 0 if the bytes there are not a valid one. The
 * string is NUL-terminated, and a NUL is never a continuation byte, so nothing is read past its end. */
static int utf8_len(const unsigned char *s) {
  if (s[0] < 0x80) return 1;
  if (s[0] >= 0xc2 && s[0] <= 0xdf) return (s[1] & 0xc0) == 0x80 ? 2 : 0;
  if (s[0] >= 0xe0 && s[0] <= 0xef) {
    if ((s[1] & 0xc0) != 0x80 || (s[2] & 0xc0) != 0x80) return 0;
    if ((s[0] == 0xe0 && s[1] < 0xa0) || (s[0] == 0xed && s[1] > 0x9f)) return 0; /* overlong, surrogate */
    return 3;
  }
  if (s[0] >= 0xf0 && s[0] <= 0xf4) {
    if ((s[1] & 0xc0) != 0x80 || (s[2] & 0xc0) != 0x80 || (s[3] & 0xc0) != 0x80) return 0;
    if ((s[0] == 0xf0 && s[1] < 0x90) || (s[0] == 0xf4 && s[1] > 0x8f)) return 0; /* overlong, too large */
    return 4;
  }
  return 0;
}

/* A copy of s that is valid UTF-8: a byte that does not belong to a valid sequence becomes '?' (texts
 * of the record may have been cut in the middle of a character). With `flat`, control characters
 * become spaces, so that the text stays on one line. */
static char *clean_text(const char *s, bool flat) {
  if (!s) s = "";
  size_t n = strlen(s);
  char *out = xmalloc(n + 1);
  const unsigned char *p = (const unsigned char *)s;
  size_t k = 0;
  while (*p) {
    int len = utf8_len(p);
    if (len == 0) {
      out[k++] = '?';
      p++;
    } else if (len == 1 && flat && (*p < 0x20 || *p == 0x7f)) {
      out[k++] = ' ';
      p++;
    } else {
      memcpy(out + k, p, (size_t)len);
      k += (size_t)len, p += len;
    }
  }
  out[k] = 0;
  return out;
}

static void add_json_string(struct strbuf *b, const char *s) {
  char *c = clean_text(s, false);
  strbuf_add_json(b, c);
  free(c);
}

/* A text cell of a CSV file: quoted (inner quotes doubled) when it contains a comma or a quote or is
 * empty. Control characters were replaced before, so a cell never spans lines. */
static void add_csv_cell(struct strbuf *b, const char *s) {
  char *c = clean_text(s, true);
  if (*c && !strpbrk(c, ",\"")) {
    strbuf_add(b, c);
  } else {
    strbuf_add(b, "\"");
    for (const char *p = c; *p; p++) {
      if (*p == '"') strbuf_add(b, "\"\"");
      else strbuf_addn(b, p, 1);
    }
    strbuf_add(b, "\"");
  }
  free(c);
}

void report_csv_cell(struct strbuf *out, const char *text) { add_csv_cell(out, text ? text : ""); }

static const char *truth(bool v) { return v ? "true" : "false"; }

/* ---- JSON pieces ---- */

static void add_json_time(struct strbuf *b, sim_time t) {
  if (t == SIM_TIME_NEVER) strbuf_add(b, "null");
  else strbuf_addf(b, "%" PRId64, (int64_t)t);
}

/* A number, or null when it is not finite. `fixed`: six decimals; otherwise nine significant digits. */
static void add_json_double(struct strbuf *b, double v, bool fixed) {
  if (!isfinite(v)) strbuf_add(b, "null");
  else if (fixed) strbuf_addf(b, "%.6f", v);
  else strbuf_addf(b, "%.9g", v);
}

static void add_json_hex(struct strbuf *b, struct bytes v) {
  char hex[2 * HEX_BYTES + 1];
  strbuf_addf(b, "\"%s\"", bytes_hex(v, HEX_BYTES, hex, sizeof hex));
}

static void add_json_nodes(struct strbuf *b, const sim_node *list, int n) {
  strbuf_add(b, "[");
  for (int i = 0; i < n; i++) strbuf_addf(b, "%s%d", i ? "," : "", (int)list[i]);
  strbuf_add(b, "]");
}

/* {"name":count,...} */
static void add_json_counts(struct strbuf *b, const char *const *names, int n, const int64_t *counts) {
  strbuf_add(b, "{");
  for (int k = 0; k < n; k++) strbuf_addf(b, "%s\"%s\":%" PRId64, k ? "," : "", names[k], counts[k]);
  strbuf_add(b, "}");
}

static void add_json_node(struct strbuf *b, const struct party_result *p) {
  strbuf_addf(b, "{\"id\":%d,\"faulty\":%s,\"crashed\":%s,\"proposed\":", (int)p->id, truth(p->faulty), truth(p->crashed));
  add_json_time(b, p->proposed);
  strbuf_add(b, ",\"commit\":");
  add_json_time(b, p->commit);
  strbuf_add(b, ",\"returned\":");
  add_json_time(b, p->returned);
  strbuf_add(b, ",\"input\":");
  if (p->input.len) add_json_hex(b, p->input);
  else strbuf_add(b, "null");
  strbuf_add(b, ",\"value\":");
  if (p->commit != SIM_TIME_NEVER) add_json_hex(b, p->commit_value);
  else strbuf_add(b, "null");
  strbuf_addf(b, ",\"commit_vote\":%s,\"steps\":", truth(p->commit_vote));
  add_json_counts(b, step_kind_names, STEP_KINDS, p->steps);
  strbuf_addf(b, ",\"payloads\":%" PRId64 ",\"payload_bytes\":%" PRId64 ",\"dg_sent\":", p->payloads, p->payload_bytes);
  add_json_counts(b, datagram_class_names, DG_CLASSES, p->dg_sent);
  strbuf_add(b, ",\"bytes_sent\":");
  add_json_counts(b, datagram_class_names, DG_CLASSES, p->bytes_sent);
  strbuf_add(b, ",\"dg_recv\":");
  add_json_counts(b, datagram_class_names, DG_CLASSES, p->dg_recv);
  strbuf_add(b, ",\"bytes_recv\":");
  add_json_counts(b, datagram_class_names, DG_CLASSES, p->bytes_recv);
  strbuf_addf(b, ",\"dg_dropped\":%" PRId64 ",\"func_requests\":", p->dg_dropped);
  add_json_counts(b, func_op_names, FOP_COUNT, p->func_requests);
  strbuf_addf(b, ",\"func_dropped\":%" PRId64 ",\"callbacks\":", p->func_dropped);
  add_json_counts(b, cb_kind_names, CB_KINDS, p->callbacks);
  strbuf_addf(b, ",\"cpu_ns\":%" PRId64 ",\"measured_ns\":%" PRId64 ",\"retained_bytes\":%" PRId64 "}", p->cpu_ns, p->measured_ns,
              p->retained_bytes);
}

char *report_run_json(const struct result_run *r, const struct run_metrics *m) {
  struct strbuf b = {0};
  strbuf_addf(&b, "{\"run\":%d,\"seeds\":[", r->run_id);
  for (int k = 0; k < SIM_STREAMS; k++) strbuf_addf(&b, "%s%" PRIu64, k ? "," : "", r->seeds[k]);
  strbuf_addf(&b, "],\"n\":%d,\"f\":%d,\"q\":%d,\"w\":%d,\"completed\":%s,\"reason\":", r->n, r->f, r->q, r->w, truth(r->completed));
  add_json_string(&b, r->reason);
  strbuf_add(&b, ",\"detail\":");
  add_json_string(&b, r->detail);
  strbuf_addf(&b, ",\"t_end\":%" PRId64 ",\"events\":%" PRId64 ",\"wall\":", (int64_t)r->t_end, r->events);
  add_json_double(&b, r->wall, true);
  strbuf_add(&b, ",\"trace_hash\":");
  add_json_string(&b, r->trace_hash);
  strbuf_addf(&b, ",\"t1\":%" PRId64 ",\"decided\":", (int64_t)r->t1);
  if (r->decided) {
    strbuf_addf(&b, "{\"len\":%zu,\"hex\":", r->decided_value.len);
    add_json_hex(&b, r->decided_value);
    strbuf_add(&b, ",\"proposers\":");
    add_json_nodes(&b, r->proposers, r->n_proposers);
    strbuf_add(&b, "}");
  } else {
    strbuf_add(&b, "null");
  }
  strbuf_addf(&b, ",\"agreement\":%s,\"validity\":%s,\"validity_honest\":%s,\"external_validity\":%s,\"compliant\":%s", truth(r->agreement),
              truth(r->validity), truth(r->validity_honest), truth(r->external_validity),
              r->compliant < 0 ? "null" : truth(r->compliant != 0));
  strbuf_add(&b, ",\"compliance_reason\":");
  add_json_string(&b, r->compliance_reason);

  const struct adversary_draw *a = &r->adversary;
  strbuf_add(&b, ",\"adversary\":{\"behaviour\":");
  add_json_string(&b, a->behaviour);
  strbuf_addf(&b, ",\"garbage\":%s,\"faulty\":", truth(a->garbage));
  add_json_nodes(&b, a->faulty, a->n_faulty);
  strbuf_addf(&b, ",\"crash_at\":%" PRId64 ",\"targets\":", (int64_t)a->crash_at);
  add_json_nodes(&b, a->targets, a->n_targets);
  strbuf_add(&b, ",\"group_a\":");
  add_json_nodes(&b, a->group_a, a->n_group_a);
  strbuf_add(&b, ",\"group_b\":");
  add_json_nodes(&b, a->group_b, a->n_group_b);
  strbuf_add(&b, ",\"split_input\":");
  if (a->split_input.len) add_json_hex(&b, a->split_input);
  else strbuf_add(&b, "null");

  const struct fairness_result *f = &r->fairness;
  strbuf_add(&b, "},\"fairness\":{\"big_step\":");
  add_json_time(&b, f->big_step);
  strbuf_add(&b, ",\"poll_gap\":");
  add_json_time(&b, f->poll_gap);
  strbuf_add(&b, ",\"callback_wait\":");
  add_json_time(&b, f->callback_wait);
  strbuf_add(&b, ",\"small_step\":");
  add_json_time(&b, f->small_step);
  strbuf_add(&b, ",\"deal_delay\":");
  add_json_time(&b, f->deal_delay);
  strbuf_addf(&b, ",\"late_evals\":%" PRId64 ",\"evals_prompt\":%s},\"ledger_violations\":", f->late_evals, truth(f->evals_prompt));
  add_json_nodes(&b, r->ledger_violations, r->n_ledger_violations);

  strbuf_add(&b, ",\"metrics\":{");
  for (int k = 0; k < STATS_METRICS; k++) {
    strbuf_addf(&b, "%s\"%s\":", k ? "," : "", stats_metric_names[k]);
    if (m && m->has[k]) add_json_double(&b, m->v[k], false);
    else strbuf_add(&b, "null");
  }

  /* totals: the sums of the per-node counters over all nodes */
  int64_t steps[STEP_KINDS] = {0}, dg[DG_CLASSES] = {0}, bytes[DG_CLASSES] = {0}, reqs[FOP_COUNT] = {0}, cbs[CB_KINDS] = {0};
  int64_t payloads = 0, payload_bytes = 0, func_dropped = 0;
  for (int i = 0; i < r->n; i++) {
    const struct party_result *p = &r->parties[i];
    for (int k = 0; k < STEP_KINDS; k++) steps[k] += p->steps[k];
    for (int k = 0; k < DG_CLASSES; k++) dg[k] += p->dg_sent[k], bytes[k] += p->bytes_sent[k];
    for (int k = 0; k < FOP_COUNT; k++) reqs[k] += p->func_requests[k];
    for (int k = 0; k < CB_KINDS; k++) cbs[k] += p->callbacks[k];
    payloads += p->payloads, payload_bytes += p->payload_bytes, func_dropped += p->func_dropped;
  }
  strbuf_add(&b, "},\"totals\":{\"steps\":");
  add_json_counts(&b, step_kind_names, STEP_KINDS, steps);
  strbuf_addf(&b, ",\"payloads\":%" PRId64 ",\"payload_bytes\":%" PRId64 ",\"datagrams\":", payloads, payload_bytes);
  add_json_counts(&b, datagram_class_names, DG_CLASSES, dg);
  strbuf_add(&b, ",\"bytes\":");
  add_json_counts(&b, datagram_class_names, DG_CLASSES, bytes);
  strbuf_add(&b, ",\"func_requests\":");
  add_json_counts(&b, func_op_names, FOP_COUNT, reqs);
  strbuf_addf(&b, ",\"func_dropped\":%" PRId64 ",\"callbacks\":", func_dropped);
  add_json_counts(&b, cb_kind_names, CB_KINDS, cbs);

  strbuf_add(&b, "},\"nodes\":[");
  for (int i = 0; i < r->n; i++) {
    if (i) strbuf_add(&b, ",");
    add_json_node(&b, &r->parties[i]);
  }
  strbuf_add(&b, "]}");
  return b.s;
}

/* ---- groups: all executions, then one group per drawn behaviour when there is more than one ---- */

struct group {
  char *label;
  size_t *runs; /* indices into the executions, in order */
  size_t n, completed;
};

static void group_add(struct group *g, size_t run, bool completed) {
  g->runs[g->n++] = run;
  if (completed) g->completed++;
}

static size_t groups_build(const char *label, const struct result_run *runs, size_t n, struct group **out) {
  /* the distinct behaviours, in order of first appearance */
  const char **behaviours = xmalloc((n ? n : 1) * sizeof *behaviours);
  size_t n_behaviours = 0;
  for (size_t i = 0; i < n; i++) {
    size_t k = 0;
    while (k < n_behaviours && strcmp(behaviours[k], runs[i].adversary.behaviour) != 0) k++;
    if (k == n_behaviours) behaviours[n_behaviours++] = runs[i].adversary.behaviour;
  }
  size_t n_groups = 1 + (n_behaviours > 1 ? n_behaviours : 0);
  struct group *g = xcalloc(n_groups, sizeof *g);
  for (size_t k = 0; k < n_groups; k++) {
    g[k].runs = xmalloc((n ? n : 1) * sizeof *g[k].runs);
    g[k].label = k == 0 ? xstrdup(label) : xasprintf("%s;behaviour=%s", label, behaviours[k - 1]);
  }
  for (size_t i = 0; i < n; i++) {
    group_add(&g[0], i, runs[i].completed);
    for (size_t k = 1; k < n_groups; k++)
      if (strcmp(behaviours[k - 1], runs[i].adversary.behaviour) == 0) group_add(&g[k], i, runs[i].completed);
  }
  free(behaviours);
  *out = g;
  return n_groups;
}

static void groups_free(struct group *g, size_t n_groups) {
  for (size_t k = 0; k < n_groups; k++) {
    free(g[k].label);
    free(g[k].runs);
  }
  free(g);
}

/* The aggregate of one metric over the compliant executions of a group; false if none has it. */
static bool group_aggregate(const struct group *g, int metric, const struct result_run *runs, const struct run_metrics *metrics,
                            struct stats_agg *out) {
  double *values = xmalloc((g->n ? g->n : 1) * sizeof *values);
  size_t k = 0;
  for (size_t j = 0; j < g->n; j++) {
    size_t i = g->runs[j];
    if (runs[i].compliant == 1 && metrics[i].has[metric]) values[k++] = metrics[i].v[metric];
  }
  bool ok = stats_aggregate(values, k, out);
  free(values);
  return ok;
}

/* ---- summary.csv ---- */

void report_summary_rows(struct strbuf *out, const char *prefix, const char *label, const struct result_run *runs,
                         const struct run_metrics *metrics, size_t n) {
  struct group *groups;
  size_t n_groups = groups_build(label ? label : "", runs, n, &groups);
  for (size_t gi = 0; gi < n_groups; gi++) {
    const struct group *g = &groups[gi];
    for (int k = 0; k < STATS_METRICS; k++) {
      struct stats_agg a;
      strbuf_add(out, prefix ? prefix : "");
      add_csv_cell(out, g->label);
      strbuf_addf(out, ",%s,", stats_metric_names[k]);
      if (group_aggregate(g, k, runs, metrics, &a))
        strbuf_addf(out, "%d,%zu/%zu,%.6f,%.6f,%.6f,%.6f,%.6f,%.6f,%.6f,%.6f,%.6f\n", a.count, g->completed, g->n, a.mean, a.std,
                    a.ci95, a.p50, a.p90, a.p95, a.p99, a.min, a.max);
      else strbuf_addf(out, "0,%zu/%zu,,,,,,,,,\n", g->completed, g->n);
    }
  }
  groups_free(groups, n_groups);
}

/* ---- summary.txt ---- */

/* "name 0.051000 s", or "name -" when no execution has a sample. */
static void add_largest(struct strbuf *b, const char *name, sim_time largest) {
  if (largest == SIM_TIME_NEVER) strbuf_addf(b, "%s -", name);
  else strbuf_addf(b, "%s %.6f s", name, units_sec(largest));
}

/* What the summary lists as a safety violation: agreement, validity or external validity is false. */
static bool unsafe(const struct result_run *r) { return !r->agreement || !r->validity || !r->external_validity; }

static void keep_largest(sim_time *largest, sim_time v) {
  if (v != SIM_TIME_NEVER && (*largest == SIM_TIME_NEVER || v > *largest)) *largest = v;
}

char *report_summary_text(const char *label, const struct stats_profile *profile, const struct result_run *runs,
                          const struct run_metrics *metrics, size_t n) {
  struct strbuf b = {0};
  char *name = clean_text(label, true);
  size_t completed = 0, violations = 0, noncompliant = 0;
  for (size_t i = 0; i < n; i++) {
    if (runs[i].completed) completed++;
    if (unsafe(&runs[i])) violations++;
    if (runs[i].compliant == 0) noncompliant++;
  }

  strbuf_addf(&b, "scenario %s: %zu executions, %zu completed", name, n, completed);
  if (completed < n) {
    strbuf_add(&b, " (UNFINISHED:");
    for (size_t i = 0; i < n; i++) {
      if (runs[i].completed) continue;
      char *reason = clean_text(runs[i].reason, true);
      strbuf_addf(&b, " run %d:%s", runs[i].run_id, reason);
      free(reason);
    }
    strbuf_add(&b, ")");
  }
  strbuf_add(&b, "\n");

  if (violations) {
    const char *sep = " ";
    strbuf_add(&b, "  SAFETY VIOLATION in runs:");
    for (size_t i = 0; i < n; i++) {
      if (!unsafe(&runs[i])) continue;
      strbuf_addf(&b, "%s%d", sep, runs[i].run_id);
      sep = ",";
    }
    strbuf_add(&b, "\n");
  }

  if (noncompliant) {
    /* the distinct reasons, in order of first appearance */
    const char *sep = "";
    strbuf_addf(&b, "  NOT COMPLIANT: %zu of %zu executions (", noncompliant, n);
    for (size_t i = 0; i < n; i++) {
      if (runs[i].compliant != 0) continue;
      bool seen = false;
      for (size_t j = 0; j < i && !seen; j++)
        seen = runs[j].compliant == 0 && strcmp(runs[j].compliance_reason, runs[i].compliance_reason) == 0;
      if (seen) continue;
      char *reason = clean_text(runs[i].compliance_reason, true);
      strbuf_addf(&b, "%s%s", sep, reason);
      free(reason);
      sep = "; ";
    }
    strbuf_add(&b, ")\n");
  }

  struct group *groups;
  size_t n_groups = groups_build(name, runs, n, &groups);
  for (size_t gi = 0; gi < n_groups; gi++) {
    const struct group *g = &groups[gi];
    if (gi > 0) strbuf_addf(&b, "  [%s: %zu executions, %zu completed]\n", g->label, g->n, g->completed);
    strbuf_addf(&b, "  %-14s %6s %10s %10s %10s %10s %10s %10s %10s\n", "metric (s)", "count", "mean", "ci95", "p50", "p90", "p95", "p99",
                "max");
    for (int k = 0; k < STATS_METRICS; k++) {
      struct stats_agg a;
      if (group_aggregate(g, k, runs, metrics, &a))
        strbuf_addf(&b, "  %-14s %6d %10.4f %10.4f %10.4f %10.4f %10.4f %10.4f %10.4f", stats_metric_names[k], a.count, a.mean, a.ci95,
                    a.p50, a.p90, a.p95, a.p99, a.max);
      else
        strbuf_addf(&b, "  %-14s %6d %10s %10s %10s %10s %10s %10s %10s", stats_metric_names[k], 0, "-", "-", "-", "-", "-", "-", "-");
      if (profile && strcmp(profile->headline, stats_metric_names[k]) == 0) strbuf_add(&b, " *");
      strbuf_add(&b, "\n");
    }
  }
  groups_free(groups, n_groups);

  /* totals of the first completed execution, per node of the population */
  for (size_t i = 0; i < n; i++) {
    const struct result_run *r = &runs[i];
    if (!r->completed) continue;
    double steps = 0, payloads = 0, dg = 0, bytes = 0;
    int population = 0;
    for (int j = 0; j < r->n; j++) {
      const struct party_result *p = &r->parties[j];
      if (!party_counts(p)) continue;
      population++;
      for (int k = 0; k < STEP_KINDS; k++) steps += (double)p->steps[k];
      for (int k = 0; k < DG_CLASSES; k++) dg += (double)p->dg_sent[k], bytes += (double)p->bytes_sent[k];
      payloads += (double)p->payloads;
    }
    double per = population > 0 ? population : 1;
    strbuf_addf(&b,
                "  first completed execution (run %d), per non-faulty node: %.1f steps, %.1f payloads, %.1f datagrams sent, "
                "%.1f bytes sent; %" PRId64 " events, wall %.3f s\n",
                r->run_id, steps / per, payloads / per, dg / per, bytes / per, r->events, isfinite(r->wall) ? r->wall : 0.0);
    break;
  }

  sim_time big = SIM_TIME_NEVER, small = SIM_TIME_NEVER, deal = SIM_TIME_NEVER;
  for (size_t i = 0; i < n; i++) {
    keep_largest(&big, runs[i].fairness.big_step);
    keep_largest(&small, runs[i].fairness.small_step);
    keep_largest(&deal, runs[i].fairness.deal_delay);
  }
  strbuf_add(&b, "  largest realized fairness constants: ");
  add_largest(&b, "big_step", big);
  strbuf_add(&b, ", ");
  add_largest(&b, "small_step", small);
  strbuf_add(&b, ", ");
  add_largest(&b, "deal_delay", deal);
  strbuf_add(&b, "\n");
  free(name);
  return b.s;
}

/* ---- compliance.csv, fairness.csv ---- */

static void add_compliance_row(struct strbuf *b, const char *label, const struct result_run *r) {
  struct strbuf v = {0};
  add_csv_cell(b, label);
  strbuf_addf(b, ",%d,", r->run_id);
  add_csv_cell(b, r->adversary.behaviour);
  strbuf_addf(b, ",%s,", truth(r->completed));
  add_csv_cell(b, r->reason);
  strbuf_addf(b, ",%s,%s,%s,%s,", truth(r->agreement), truth(r->validity), truth(r->external_validity),
              r->compliant < 0 ? "" : truth(r->compliant != 0));
  add_csv_cell(b, r->compliance_reason);
  strbuf_add(b, ",");
  for (int i = 0; i < r->n_ledger_violations; i++) strbuf_addf(&v, "%s%d", i ? "|" : "", (int)r->ledger_violations[i]);
  add_csv_cell(b, v.s ? v.s : "");
  strbuf_add(b, "\n");
  strbuf_free(&v);
}

static void add_csv_seconds(struct strbuf *b, sim_time t) {
  if (t != SIM_TIME_NEVER) strbuf_addf(b, "%.6f", units_sec(t));
}

static void add_fairness_row(struct strbuf *b, const char *label, const struct result_run *r) {
  const struct fairness_result *f = &r->fairness;
  add_csv_cell(b, label);
  strbuf_addf(b, ",%d,", r->run_id);
  add_csv_seconds(b, f->big_step);
  strbuf_add(b, ",");
  add_csv_seconds(b, f->poll_gap);
  strbuf_add(b, ",");
  add_csv_seconds(b, f->callback_wait);
  strbuf_add(b, ",");
  add_csv_seconds(b, f->small_step);
  strbuf_add(b, ",");
  add_csv_seconds(b, f->deal_delay);
  strbuf_addf(b, ",%s\n", truth(f->evals_prompt));
}

/* ---- the files of a scenario ---- */

static int write_file(const char *dir, const char *name, const char *content) {
  char *path = path_join(dir, name);
  int rc = file_write(path, content ? content : "");
  free(path);
  return rc;
}

int report_write_scenario(const char *out_dir, const char *label, const struct stats_profile *profile,
                          const struct result_run *runs, const struct run_metrics *metrics, size_t n, char **summary) {
  struct strbuf jsonl = {0}, csv = {0}, compliance = {0}, fairness = {0};
  if (!label) label = "";

  for (size_t i = 0; i < n; i++) {
    char *line = report_run_json(&runs[i], &metrics[i]);
    strbuf_add(&jsonl, line);
    strbuf_add(&jsonl, "\n");
    free(line);
  }
  strbuf_addf(&csv, "%s\n", report_summary_header);
  report_summary_rows(&csv, "", label, runs, metrics, n);
  strbuf_addf(&compliance, "%s\n", compliance_header);
  strbuf_addf(&fairness, "%s\n", fairness_header);
  for (size_t i = 0; i < n; i++) {
    add_compliance_row(&compliance, label, &runs[i]);
    add_fairness_row(&fairness, label, &runs[i]);
  }
  char *text = report_summary_text(label, profile, runs, metrics, n);

  int rc = mkdir_p(out_dir);
  if (rc == 0) {
    /* every file is attempted, so that one failure does not hide the others */
    if (write_file(out_dir, "runs.jsonl", jsonl.s) != 0) rc = -1;
    if (write_file(out_dir, "summary.csv", csv.s) != 0) rc = -1;
    if (write_file(out_dir, "summary.txt", text) != 0) rc = -1;
    if (write_file(out_dir, "compliance.csv", compliance.s) != 0) rc = -1;
    if (write_file(out_dir, "fairness.csv", fairness.s) != 0) rc = -1;
  }
  strbuf_free(&jsonl);
  strbuf_free(&csv);
  strbuf_free(&compliance);
  strbuf_free(&fairness);
  if (summary) *summary = text;
  else free(text);
  return rc;
}
