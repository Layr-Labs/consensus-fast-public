/* Statistics (docs/architecture.md 3.9): the latency metrics and the compliance verdict of one execution,
 * and the aggregate of one metric over many executions. Pure functions of their arguments. */
#include "statistics/stats.h"

#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "common/util.h"

const char *const stats_metric_names[STATS_METRICS] = {"commit_first", "commit_median", "commit_mean", "commit_last"};

int stats_metric_index(const char *name) {
  if (!name) return -1;
  for (int k = 0; k < STATS_METRICS; k++)
    if (strcmp(name, stats_metric_names[k]) == 0) return k;
  return -1;
}

static int cmp_double(const void *a, const void *b) {
  double x = *(const double *)a, y = *(const double *)b;
  return (x > y) - (x < y);
}

/* ---- first layer ---- */

void stats_run_metrics(const struct result_run *r, struct run_metrics *m) {
  memset(m, 0, sizeof *m);
  if (!r->completed || r->n <= 0) return;
  double *lat = xmalloc((size_t)r->n * sizeof *lat);
  size_t k = 0;
  double sum = 0;
  for (int i = 0; i < r->n; i++) {
    const struct party_result *p = &r->parties[i];
    if (!party_counts(p) || p->commit == SIM_TIME_NEVER) continue;
    lat[k] = units_sec(p->commit - r->t1);
    sum += lat[k++];
  }
  if (k > 0) {
    qsort(lat, k, sizeof *lat, cmp_double);
    m->v[M_COMMIT_FIRST] = lat[0];
    m->v[M_COMMIT_MEDIAN] = k % 2 ? lat[k / 2] : (lat[k / 2 - 1] + lat[k / 2]) / 2;
    m->v[M_COMMIT_MEAN] = sum / (double)k;
    m->v[M_COMMIT_LAST] = lat[k - 1];
    for (int j = 0; j < STATS_METRICS; j++) m->has[j] = true;
  }
  free(lat);
}

void stats_compliance(struct result_run *r) {
  char *why = r->compliance_reason;
  size_t cap = sizeof r->compliance_reason;
  const char *fail = NULL;
  r->compliant = 0;
  if (strcmp(r->reason, "protocol_failure") == 0) {
    /* the detail is cut so that the reason always fits */
    if (r->detail[0]) snprintf(why, cap, "protocol failure: %.100s", r->detail);
    else snprintf(why, cap, "protocol failure");
    return;
  }
  if (!r->completed) {
    if (r->reason[0]) snprintf(why, cap, "not completed: %.23s", r->reason);
    else snprintf(why, cap, "not completed");
    return;
  }
  int population = 0, committed = 0;
  for (int i = 0; i < r->n; i++) {
    const struct party_result *p = &r->parties[i];
    if (!party_counts(p)) continue;
    population++;
    if (p->commit != SIM_TIME_NEVER) committed++;
  }
  if (population == 0) fail = "no non-faulty node";
  else if (committed < population) fail = "a non-faulty node did not commit";
  else if (!r->agreement) fail = "agreement violated";
  else if (!r->validity) fail = "validity violated";
  else if (!r->validity_honest && !r->faulty_origin_allowed) fail = "decided value proposed only by faulty nodes";
  else if (!r->external_validity) fail = "external validity violated";
  if (fail) {
    snprintf(why, cap, "%s", fail);
    return;
  }
  r->compliant = 1;
  snprintf(why, cap, "ok");
}

/* ---- second layer ---- */

double stats_t_quantile(int df) {
  static const double t975[30] = {12.706, 4.303, 3.182, 2.776, 2.571, 2.447, 2.365, 2.306, 2.262, 2.228,
                                  2.201,  2.179, 2.160, 2.145, 2.131, 2.120, 2.110, 2.101, 2.093, 2.086,
                                  2.080,  2.074, 2.069, 2.064, 2.060, 2.056, 2.052, 2.048, 2.045, 2.042};
  if (df < 1) return INFINITY;
  if (df <= 30) return t975[df - 1];
  if (df <= 40) return 2.021;
  if (df <= 60) return 2.000;
  if (df <= 120) return 1.980;
  return 1.960;
}

/* Nearest rank: the k-th smallest value with k = ceil(q * n), clipped to 1 .. n. */
static double percentile(const double *sorted, size_t n, double q) {
  double k = ceil(q * (double)n);
  size_t idx = k < 1 ? 0 : (size_t)k - 1;
  if (idx >= n) idx = n - 1;
  return sorted[idx];
}

bool stats_aggregate(const double *values, size_t n, struct stats_agg *out) {
  if (n == 0) return false;
  double *sorted = xmalloc(n * sizeof *sorted);
  memcpy(sorted, values, n * sizeof *sorted);
  qsort(sorted, n, sizeof *sorted, cmp_double);
  double sum = 0;
  for (size_t i = 0; i < n; i++) sum += values[i];
  double mean = sum / (double)n, std = 0;
  if (n >= 2) {
    double ss = 0;
    for (size_t i = 0; i < n; i++) ss += (values[i] - mean) * (values[i] - mean);
    std = sqrt(ss / (double)(n - 1));
  }
  out->count = (int)n;
  out->mean = mean;
  out->std = std;
  out->ci95 = n >= 2 ? stats_t_quantile((int)n - 1) * std / sqrt((double)n) : 0;
  out->p50 = percentile(sorted, n, 0.50);
  out->p90 = percentile(sorted, n, 0.90);
  out->p95 = percentile(sorted, n, 0.95);
  out->p99 = percentile(sorted, n, 0.99);
  out->min = sorted[0];
  out->max = sorted[n - 1];
  free(sorted);
  return true;
}
