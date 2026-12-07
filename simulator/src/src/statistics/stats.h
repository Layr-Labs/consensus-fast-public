/* Statistics (docs/architecture.md 3.9): pure functions in two layers. The first turns one execution
 * record into the latency metrics of that execution and its compliance verdict; the second aggregates
 * a metric across executions. The definition of latency exists only here.
 *
 * Latency of a node = its commit time - t1, where t1 is the time at which every non-faulty node has
 * proposed. The population is the non-faulty, non-crashed nodes (party_counts). Per execution:
 *   commit_first, commit_median, commit_mean, commit_last   in seconds
 * An execution that is not completed has no metrics. */
#ifndef SIM_STATS_H
#define SIM_STATS_H

#include "common/result.h"

enum stats_metric { M_COMMIT_FIRST, M_COMMIT_MEDIAN, M_COMMIT_MEAN, M_COMMIT_LAST, STATS_METRICS };
/* "commit_first", "commit_median", "commit_mean", "commit_last" */
extern const char *const stats_metric_names[STATS_METRICS];
/* Index of a metric name, or -1. */
int stats_metric_index(const char *name);

/* Measurement rules of the profile. */
struct stats_profile {
  char headline[32];  /* main metric of the reports */
  char ci_metric[32]; /* metric that drives the CI stopping rule */
};

struct run_metrics {
  bool has[STATS_METRICS];
  double v[STATS_METRICS]; /* seconds; meaningful where has[] is true */
};

/* First layer: the metrics of one execution. */
void stats_run_metrics(const struct result_run *r, struct run_metrics *m);

/* First layer: the compliance verdict, written into r->compliant and r->compliance_reason. An
 * execution is compliant when it completed, every node of the population committed, and agreement,
 * validity and external validity hold. The reason of a non-compliant execution names the first of
 * these that fails ("not completed: t_max", "protocol failure: ...", "agreement violated", ...); a
 * compliant one has the reason "ok". */
void stats_compliance(struct result_run *r);

struct stats_agg {
  int count;
  double mean, std; /* sample standard deviation, 0 for one value */
  double ci95;      /* half-width of the 95% confidence interval of the mean (Student t), 0 for one value */
  double p50, p90, p95, p99; /* nearest-rank percentiles */
  double min, max;
};

/* Second layer: one metric over many executions. Returns false (and leaves *out untouched) for n == 0. */
bool stats_aggregate(const double *values, size_t n, struct stats_agg *out);

/* Two-sided 97.5% quantile of Student's t distribution with df degrees of freedom. */
double stats_t_quantile(int df);

#endif
