/* Tests of src/statistics: the metric names, Student's t table, the aggregate of a metric, the latency
 * metrics of one execution and the compliance verdict with every reason in its priority order. The
 * expected values are computed by hand from the definitions in stats.h. */
#include <math.h>

#include "common/result.h"
#include "common/test_util.h"
#include "statistics/stats.h"

#define MS SIM_NS_PER_MS

static void test_names(void) {
  T_SECTION("statistics: metric names");
  T_CHECK_INT("four metrics", STATS_METRICS, 4);
  T_CHECK_STR("commit_first", stats_metric_names[M_COMMIT_FIRST], "commit_first");
  T_CHECK_STR("commit_median", stats_metric_names[M_COMMIT_MEDIAN], "commit_median");
  T_CHECK_STR("commit_mean", stats_metric_names[M_COMMIT_MEAN], "commit_mean");
  T_CHECK_STR("commit_last", stats_metric_names[M_COMMIT_LAST], "commit_last");
  T_CHECK_INT("index of commit_first", stats_metric_index("commit_first"), M_COMMIT_FIRST);
  T_CHECK_INT("index of commit_median", stats_metric_index("commit_median"), M_COMMIT_MEDIAN);
  T_CHECK_INT("index of commit_mean", stats_metric_index("commit_mean"), M_COMMIT_MEAN);
  T_CHECK_INT("index of commit_last", stats_metric_index("commit_last"), M_COMMIT_LAST);
  T_CHECK_INT("unknown name", stats_metric_index("output_mean"), -1);
  T_CHECK_INT("a prefix of a name is not a name", stats_metric_index("commit"), -1);
  T_CHECK_INT("empty name", stats_metric_index(""), -1);
  T_CHECK_INT("NULL name", stats_metric_index(NULL), -1);
}

static void test_t_quantile(void) {
  T_SECTION("statistics: Student t, two-sided 95%");
  /* the usual table, df = 1 .. 30 */
  static const double table[30] = {12.706, 4.303, 3.182, 2.776, 2.571, 2.447, 2.365, 2.306, 2.262, 2.228,
                                   2.201,  2.179, 2.160, 2.145, 2.131, 2.120, 2.110, 2.101, 2.093, 2.086,
                                   2.080,  2.074, 2.069, 2.064, 2.060, 2.056, 2.052, 2.048, 2.045, 2.042};
  bool exact = true, decreasing = true;
  for (int df = 1; df <= 30; df++) {
    exact = exact && stats_t_quantile(df) == table[df - 1];
    decreasing = decreasing && stats_t_quantile(df + 1) < stats_t_quantile(df);
  }
  T_CHECK("df 1 .. 30 are the table values", exact);
  T_CHECK("the quantile decreases with df up to 31", decreasing);
  T_CHECK_NEAR("df 1", stats_t_quantile(1), 12.706, 0);
  T_CHECK_NEAR("df 4", stats_t_quantile(4), 2.776, 0);
  T_CHECK_NEAR("df 29", stats_t_quantile(29), 2.045, 0);
  T_CHECK_NEAR("df 30", stats_t_quantile(30), 2.042, 0);
  T_CHECK_NEAR("df 31", stats_t_quantile(31), 2.021, 0);
  T_CHECK_NEAR("df 40", stats_t_quantile(40), 2.021, 0);
  T_CHECK_NEAR("df 41", stats_t_quantile(41), 2.000, 0);
  T_CHECK_NEAR("df 60", stats_t_quantile(60), 2.000, 0);
  T_CHECK_NEAR("df 61", stats_t_quantile(61), 1.980, 0);
  T_CHECK_NEAR("df 120", stats_t_quantile(120), 1.980, 0);
  T_CHECK_NEAR("df 121", stats_t_quantile(121), 1.960, 0);
  T_CHECK_NEAR("df 1000000", stats_t_quantile(1000000), 1.960, 0);
  T_CHECK("df 0 is infinite", isinf(stats_t_quantile(0)) && stats_t_quantile(0) > 0);
  T_CHECK("df -3 is infinite", isinf(stats_t_quantile(-3)) && stats_t_quantile(-3) > 0);
}

static void test_aggregate(void) {
  struct stats_agg a;

  T_SECTION("statistics: aggregate of {3, 1, 2, 4, 5}");
  const double v5[5] = {3, 1, 2, 4, 5};
  memset(&a, 0, sizeof a);
  T_CHECK("aggregate returns true", stats_aggregate(v5, 5, &a));
  T_CHECK_INT("count", a.count, 5);
  T_CHECK_NEAR("mean = 15 / 5", a.mean, 3.0, 1e-12);
  T_CHECK_NEAR("std = sqrt(10 / 4)", a.std, 1.5811388300841898, 1e-12);
  T_CHECK_NEAR("ci95 = 2.776 * std / sqrt(5)", a.ci95, 1.9629284245738559, 1e-12);
  T_CHECK_NEAR("p50: k = ceil(2.5) = 3", a.p50, 3.0, 0);
  T_CHECK_NEAR("p90: k = ceil(4.5) = 5", a.p90, 5.0, 0);
  T_CHECK_NEAR("p95: k = ceil(4.75) = 5", a.p95, 5.0, 0);
  T_CHECK_NEAR("p99: k = ceil(4.95) = 5", a.p99, 5.0, 0);
  T_CHECK_NEAR("min", a.min, 1.0, 0);
  T_CHECK_NEAR("max", a.max, 5.0, 0);
  T_CHECK("the input array is not modified", v5[0] == 3 && v5[1] == 1 && v5[2] == 2 && v5[3] == 4 && v5[4] == 5);

  T_SECTION("statistics: aggregate of 1 .. 10 in scrambled order");
  double v10[10] = {7, 2, 9, 4, 1, 10, 3, 8, 5, 6};
  T_CHECK("aggregate returns true", stats_aggregate(v10, 10, &a));
  T_CHECK_INT("count", a.count, 10);
  T_CHECK_NEAR("mean", a.mean, 5.5, 1e-12);
  T_CHECK_NEAR("std = sqrt(82.5 / 9)", a.std, 3.0276503540974917, 1e-12);
  T_CHECK_NEAR("ci95 = 2.262 * std / sqrt(10)", a.ci95, 2.1657001177448367, 1e-12);
  T_CHECK_NEAR("p50: k = 5", a.p50, 5.0, 0);
  T_CHECK_NEAR("p90: k = 9", a.p90, 9.0, 0);
  T_CHECK_NEAR("p95: k = ceil(9.5) = 10", a.p95, 10.0, 0);
  T_CHECK_NEAR("p99: k = ceil(9.9) = 10", a.p99, 10.0, 0);
  T_CHECK_NEAR("min", a.min, 1.0, 0);
  T_CHECK_NEAR("max", a.max, 10.0, 0);
  T_CHECK("the input array keeps its order", v10[0] == 7 && v10[5] == 10 && v10[9] == 6);

  T_SECTION("statistics: aggregate of 1 .. 20 (q * n is an integer)");
  double v20[20];
  for (int i = 0; i < 20; i++) v20[i] = 20 - i;
  T_CHECK("aggregate returns true", stats_aggregate(v20, 20, &a));
  T_CHECK_NEAR("mean", a.mean, 10.5, 1e-12);
  T_CHECK_NEAR("std = sqrt(665 / 19) = sqrt(35)", a.std, 5.916079783099616, 1e-12);
  T_CHECK_NEAR("ci95 = 2.093 * sqrt(35) / sqrt(20)", a.ci95, 2.768778747029094, 1e-12);
  T_CHECK_NEAR("p50: k = 10", a.p50, 10.0, 0);
  T_CHECK_NEAR("p90: k = 18", a.p90, 18.0, 0);
  T_CHECK_NEAR("p95: k = 19, not 20", a.p95, 19.0, 0);
  T_CHECK_NEAR("p99: k = ceil(19.8) = 20", a.p99, 20.0, 0);

  T_SECTION("statistics: nearest rank rounds up, also when the fraction of q * n is small");
  const double v7[7] = {70, 10, 50, 30, 20, 60, 40};
  T_CHECK("seven values", stats_aggregate(v7, 7, &a));
  T_CHECK_NEAR("mean = 280 / 7", a.mean, 40.0, 1e-12);
  T_CHECK_NEAR("std = sqrt(2800 / 6)", a.std, 21.602468994692867, 1e-12);
  T_CHECK_NEAR("ci95 = 2.447 * std / sqrt(7)", a.ci95, 19.97967133530146, 1e-11);
  T_CHECK_NEAR("p50: k = ceil(3.5) = 4", a.p50, 40.0, 0);
  T_CHECK_NEAR("p90: k = ceil(6.3) = 7, not 6", a.p90, 70.0, 0);
  T_CHECK_NEAR("p95: k = ceil(6.65) = 7", a.p95, 70.0, 0);
  T_CHECK_NEAR("p99: k = ceil(6.93) = 7", a.p99, 70.0, 0);
  double v12[12];
  for (int i = 0; i < 12; i++) v12[i] = (i * 5) % 12 + 1; /* a permutation of 1 .. 12 */
  T_CHECK("twelve values", stats_aggregate(v12, 12, &a));
  T_CHECK_NEAR("p50: k = 6", a.p50, 6.0, 0);
  T_CHECK_NEAR("p90: k = ceil(10.8) = 11", a.p90, 11.0, 0);
  T_CHECK_NEAR("p95: k = ceil(11.4) = 12, not 11", a.p95, 12.0, 0);
  T_CHECK_NEAR("p99: k = ceil(11.88) = 12", a.p99, 12.0, 0);

  T_SECTION("statistics: aggregate of 1 .. 100");
  double v100[100];
  for (int i = 0; i < 100; i++) v100[i] = (i * 37) % 100 + 1; /* a permutation of 1 .. 100 */
  T_CHECK("aggregate returns true", stats_aggregate(v100, 100, &a));
  T_CHECK_INT("count", a.count, 100);
  T_CHECK_NEAR("mean", a.mean, 50.5, 1e-12);
  T_CHECK_NEAR("std = sqrt(83325 / 99)", a.std, 29.011491975882016, 1e-11);
  T_CHECK_NEAR("ci95 = 1.980 * std / 10 (99 degrees of freedom)", a.ci95, 5.744275411224639, 1e-11);
  T_CHECK_NEAR("p50", a.p50, 50.0, 0);
  T_CHECK_NEAR("p90", a.p90, 90.0, 0);
  T_CHECK_NEAR("p95", a.p95, 95.0, 0);
  T_CHECK_NEAR("p99", a.p99, 99.0, 0);
  T_CHECK_NEAR("min", a.min, 1.0, 0);
  T_CHECK_NEAR("max", a.max, 100.0, 0);

  T_SECTION("statistics: aggregate of small and degenerate samples");
  const double one[1] = {2.5};
  T_CHECK("one value", stats_aggregate(one, 1, &a));
  T_CHECK_INT("count 1", a.count, 1);
  T_CHECK_NEAR("mean of one value", a.mean, 2.5, 0);
  T_CHECK_NEAR("std of one value is 0", a.std, 0.0, 0);
  T_CHECK_NEAR("ci95 of one value is 0", a.ci95, 0.0, 0);
  T_CHECK("every percentile, min and max of one value are that value",
          a.p50 == 2.5 && a.p90 == 2.5 && a.p95 == 2.5 && a.p99 == 2.5 && a.min == 2.5 && a.max == 2.5);
  const double two[2] = {3, 1};
  T_CHECK("two values", stats_aggregate(two, 2, &a));
  T_CHECK_NEAR("mean of {3, 1}", a.mean, 2.0, 1e-12);
  T_CHECK_NEAR("std of {3, 1} = sqrt(2)", a.std, 1.4142135623730951, 1e-12);
  T_CHECK_NEAR("ci95 of {3, 1} = 12.706 * sqrt(2) / sqrt(2)", a.ci95, 12.706, 1e-12);
  T_CHECK_NEAR("p50 of two values: k = 1", a.p50, 1.0, 0);
  T_CHECK_NEAR("p90 of two values: k = ceil(1.8) = 2", a.p90, 3.0, 0);
  const double neg[3] = {-1, 4, -1};
  T_CHECK("negative and repeated values", stats_aggregate(neg, 3, &a));
  T_CHECK_NEAR("mean of {-1, 4, -1}", a.mean, 2.0 / 3.0, 1e-12);
  T_CHECK_NEAR("std = sqrt((50 / 3) / 2)", a.std, 2.886751345948129, 1e-12);
  T_CHECK_NEAR("ci95 = 4.303 * std / sqrt(3)", a.ci95, 7.171666666666668, 1e-12);
  T_CHECK_NEAR("p50: k = ceil(1.5) = 2", a.p50, -1.0, 0);
  T_CHECK_NEAR("p90: k = ceil(2.7) = 3", a.p90, 4.0, 0);
  T_CHECK_NEAR("min of negative values", a.min, -1.0, 0);
  T_CHECK_NEAR("max", a.max, 4.0, 0);
  const double same[4] = {0.25, 0.25, 0.25, 0.25};
  T_CHECK("equal values", stats_aggregate(same, 4, &a));
  T_CHECK("equal values: std 0, ci95 0, mean the value", a.std == 0 && a.ci95 == 0 && a.mean == 0.25 && a.p99 == 0.25);

  struct stats_agg untouched, before;
  memset(&untouched, 0x5a, sizeof untouched);
  memset(&before, 0x5a, sizeof before);
  T_CHECK("no value: returns false", !stats_aggregate(v5, 0, &untouched));
  T_CHECK("no value: *out is untouched", memcmp(&untouched, &before, sizeof before) == 0);
  T_CHECK("no value and a NULL array", !stats_aggregate(NULL, 0, &untouched));
}

/* A completed record of n nodes that all committed at `commit_ms` milliseconds. */
static void make_run(struct result_run *r, int n, sim_time t1, const sim_time *commit_ms) {
  result_run_init(r, 0, NULL, n, (n - 1) / 3, n - (n - 1) / 3, (n - 1) / 3 + 1);
  r->completed = true;
  snprintf(r->reason, sizeof r->reason, "done");
  r->t1 = t1;
  for (int i = 0; i < n; i++) r->parties[i].commit = commit_ms[i] < 0 ? SIM_TIME_NEVER : commit_ms[i] * MS;
}

static bool no_metric(const struct run_metrics *m) {
  for (int k = 0; k < STATS_METRICS; k++)
    if (m->has[k] || m->v[k] != 0) return false;
  return true;
}

static bool all_metrics(const struct run_metrics *m) {
  for (int k = 0; k < STATS_METRICS; k++)
    if (!m->has[k]) return false;
  return true;
}

static void test_run_metrics(void) {
  struct result_run r;
  struct run_metrics m;

  T_SECTION("statistics: metrics of one execution (5 nodes, one crashed, one faulty)");
  /* t1 = 100 ms; commits at 1600, 1800, 50 (crashed), 0.000001 (faulty), 2000 ms */
  const sim_time c5[5] = {1600, 1800, 50, 0, 2000};
  make_run(&r, 5, 100 * MS, c5);
  r.parties[2].crashed = true;
  r.parties[3].faulty = true;
  r.parties[3].commit = 1;
  memset(&m, 0xff, sizeof m);
  stats_run_metrics(&r, &m);
  T_CHECK("every metric exists", all_metrics(&m));
  T_CHECK_NEAR("commit_first = 1.6 - 0.1", m.v[M_COMMIT_FIRST], 1.5, 1e-12);
  T_CHECK_NEAR("commit_median of {1.5, 1.7, 1.9}", m.v[M_COMMIT_MEDIAN], 1.7, 1e-12);
  T_CHECK_NEAR("commit_mean of {1.5, 1.7, 1.9}", m.v[M_COMMIT_MEAN], 1.7, 1e-12);
  T_CHECK_NEAR("commit_last = 2.0 - 0.1", m.v[M_COMMIT_LAST], 1.9, 1e-12);

  T_SECTION("statistics: a member of the population that did not commit has no latency");
  r.parties[4].commit = SIM_TIME_NEVER;
  stats_run_metrics(&r, &m);
  T_CHECK("every metric exists", all_metrics(&m));
  T_CHECK_NEAR("commit_first", m.v[M_COMMIT_FIRST], 1.5, 1e-12);
  T_CHECK_NEAR("commit_median of two values is their average", m.v[M_COMMIT_MEDIAN], 1.6, 1e-12);
  T_CHECK_NEAR("commit_mean", m.v[M_COMMIT_MEAN], 1.6, 1e-12);
  T_CHECK_NEAR("commit_last", m.v[M_COMMIT_LAST], 1.7, 1e-12);
  r.parties[1].commit = SIM_TIME_NEVER;
  stats_run_metrics(&r, &m);
  T_CHECK("one committed node: the four metrics are its latency",
          all_metrics(&m) && fabs(m.v[M_COMMIT_FIRST] - 1.5) < 1e-12 && fabs(m.v[M_COMMIT_MEDIAN] - 1.5) < 1e-12 &&
              fabs(m.v[M_COMMIT_MEAN] - 1.5) < 1e-12 && fabs(m.v[M_COMMIT_LAST] - 1.5) < 1e-12);
  r.parties[0].commit = SIM_TIME_NEVER;
  memset(&m, 0xff, sizeof m);
  stats_run_metrics(&r, &m);
  T_CHECK("no member of the population committed: no metric (the faulty and the crashed node do not count)", no_metric(&m));
  result_run_free(&r);

  T_SECTION("statistics: metrics of one execution (4 nodes, commit order differs from node order)");
  /* latencies 0.8, 0.2, 0.4, 0.3 */
  const sim_time c4[4] = {900, 300, 500, 400};
  make_run(&r, 4, 100 * MS, c4);
  stats_run_metrics(&r, &m);
  T_CHECK_NEAR("commit_first", m.v[M_COMMIT_FIRST], 0.2, 1e-12);
  T_CHECK_NEAR("commit_median = (0.3 + 0.4) / 2", m.v[M_COMMIT_MEDIAN], 0.35, 1e-12);
  T_CHECK_NEAR("commit_mean = 1.7 / 4", m.v[M_COMMIT_MEAN], 0.425, 1e-12);
  T_CHECK_NEAR("commit_last", m.v[M_COMMIT_LAST], 0.8, 1e-12);
  r.t1 = 0;
  stats_run_metrics(&r, &m);
  T_CHECK_NEAR("with t1 = 0 the latency is the commit time", m.v[M_COMMIT_LAST], 0.9, 1e-12);
  r.t1 = 300 * MS;
  stats_run_metrics(&r, &m);
  T_CHECK("a node that committed at t1 has latency 0, and the metric exists", m.has[M_COMMIT_FIRST] && m.v[M_COMMIT_FIRST] == 0);

  T_SECTION("statistics: an execution that is not completed has no metrics");
  r.completed = false;
  snprintf(r.reason, sizeof r.reason, "t_max");
  memset(&m, 0xff, sizeof m);
  stats_run_metrics(&r, &m);
  T_CHECK("no metric", no_metric(&m));
  result_run_free(&r);
}

static void test_compliance(void) {
  struct result_run r;
  const sim_time c4[4] = {500, 600, 700, 800};

  T_SECTION("statistics: compliance, the compliant case");
  make_run(&r, 4, 0, c4);
  T_CHECK_INT("a fresh record is not evaluated", r.compliant, -1);
  stats_compliance(&r);
  T_CHECK_INT("compliant", r.compliant, 1);
  T_CHECK_STR("reason ok", r.compliance_reason, "ok");
  r.parties[3].faulty = true;
  r.parties[3].commit = SIM_TIME_NEVER;
  r.parties[2].crashed = true;
  r.parties[2].commit = SIM_TIME_NEVER;
  stats_compliance(&r);
  T_CHECK_INT("faulty and crashed nodes need not commit", r.compliant, 1);
  T_CHECK_STR("reason ok again", r.compliance_reason, "ok");

  T_SECTION("statistics: compliance, every reason in its priority order");
  /* everything is wrong at once; the conditions are then repaired one by one, first to last */
  r.completed = false;
  snprintf(r.reason, sizeof r.reason, "protocol_failure");
  snprintf(r.detail, sizeof r.detail, "node 2: handler took 1500 ms");
  r.parties[0].faulty = r.parties[1].faulty = true; /* the population is empty */
  r.parties[1].commit = SIM_TIME_NEVER;
  r.agreement = r.validity = r.validity_honest = r.external_validity = false;
  stats_compliance(&r);
  T_CHECK_INT("1. protocol failure", r.compliant, 0);
  T_CHECK_STR("1. reason with the detail", r.compliance_reason, "protocol failure: node 2: handler took 1500 ms");
  r.detail[0] = 0;
  stats_compliance(&r);
  T_CHECK_STR("1. reason without detail", r.compliance_reason, "protocol failure");
  r.completed = true;
  stats_compliance(&r);
  T_CHECK_STR("1. a protocol failure is reported even if the record says completed", r.compliance_reason, "protocol failure");
  T_CHECK_INT("1. and it is not compliant", r.compliant, 0);

  r.completed = false;
  snprintf(r.reason, sizeof r.reason, "t_max");
  stats_compliance(&r);
  T_CHECK_INT("2. not completed", r.compliant, 0);
  T_CHECK_STR("2. reason t_max", r.compliance_reason, "not completed: t_max");
  snprintf(r.reason, sizeof r.reason, "starved");
  stats_compliance(&r);
  T_CHECK_STR("2. reason starved", r.compliance_reason, "not completed: starved");
  snprintf(r.reason, sizeof r.reason, "e_max");
  stats_compliance(&r);
  T_CHECK_STR("2. reason e_max", r.compliance_reason, "not completed: e_max");

  r.completed = true;
  snprintf(r.reason, sizeof r.reason, "done");
  stats_compliance(&r);
  T_CHECK_INT("3. empty population", r.compliant, 0);
  T_CHECK_STR("3. reason", r.compliance_reason, "no non-faulty node");

  r.parties[0].faulty = r.parties[1].faulty = false; /* node 1 has not committed */
  stats_compliance(&r);
  T_CHECK_INT("4. a member of the population did not commit", r.compliant, 0);
  T_CHECK_STR("4. reason", r.compliance_reason, "a non-faulty node did not commit");

  r.parties[1].commit = 600 * MS;
  stats_compliance(&r);
  T_CHECK_INT("5. agreement", r.compliant, 0);
  T_CHECK_STR("5. reason", r.compliance_reason, "agreement violated");

  r.agreement = true;
  stats_compliance(&r);
  T_CHECK_INT("6. validity", r.compliant, 0);
  T_CHECK_STR("6. reason", r.compliance_reason, "validity violated");

  r.validity = true;
  stats_compliance(&r);
  T_CHECK_INT("7. honest validity", r.compliant, 0);
  T_CHECK_STR("7. reason", r.compliance_reason, "decided value proposed only by faulty nodes");

  r.validity_honest = true;
  stats_compliance(&r);
  T_CHECK_INT("8. external validity", r.compliant, 0);
  T_CHECK_STR("8. reason", r.compliance_reason, "external validity violated");

  r.external_validity = true;
  stats_compliance(&r);
  T_CHECK_INT("9. everything holds", r.compliant, 1);
  T_CHECK_STR("9. reason ok", r.compliance_reason, "ok");

  T_SECTION("statistics: compliance, each condition alone");
  r.agreement = false;
  stats_compliance(&r);
  T_CHECK("only agreement fails", r.compliant == 0 && strcmp(r.compliance_reason, "agreement violated") == 0);
  r.agreement = true, r.validity = false;
  stats_compliance(&r);
  T_CHECK("only validity fails", r.compliant == 0 && strcmp(r.compliance_reason, "validity violated") == 0);
  r.validity = true, r.validity_honest = false;
  stats_compliance(&r);
  T_CHECK("only honest validity fails",
          r.compliant == 0 && strcmp(r.compliance_reason, "decided value proposed only by faulty nodes") == 0);
  r.faulty_origin_allowed = true;
  stats_compliance(&r);
  T_CHECK("which is no failure when the inputs of faulty nodes are valid", r.compliant == 1 && strcmp(r.compliance_reason, "ok") == 0);
  r.validity = false;
  stats_compliance(&r);
  T_CHECK("a decided value that no node proposed still is", r.compliant == 0 && strcmp(r.compliance_reason, "validity violated") == 0);
  r.validity = true, r.faulty_origin_allowed = false;
  r.validity_honest = true, r.external_validity = false;
  stats_compliance(&r);
  T_CHECK("only external validity fails", r.compliant == 0 && strcmp(r.compliance_reason, "external validity violated") == 0);
  r.external_validity = true;
  r.parties[0].commit = SIM_TIME_NEVER;
  stats_compliance(&r);
  T_CHECK("only a missing commit", r.compliant == 0 && strcmp(r.compliance_reason, "a non-faulty node did not commit") == 0);
  r.parties[0].crashed = true; /* a crashed node is outside the population */
  stats_compliance(&r);
  T_CHECK("the same node crashed: compliant again", r.compliant == 1 && strcmp(r.compliance_reason, "ok") == 0);
  r.parties[1].crashed = true; /* nodes 0, 1, 2 crashed, node 3 faulty */
  stats_compliance(&r);
  T_CHECK("every node faulty or crashed", r.compliant == 0 && strcmp(r.compliance_reason, "no non-faulty node") == 0);

  T_SECTION("statistics: compliance, long and empty texts");
  snprintf(r.reason, sizeof r.reason, "protocol_failure");
  memset(r.detail, 'x', sizeof r.detail - 1);
  r.detail[sizeof r.detail - 1] = 0;
  stats_compliance(&r);
  T_CHECK_INT("a 199-character detail is cut to 100 characters", strlen(r.compliance_reason), 118);
  T_CHECK("the cut reason keeps its prefix", strncmp(r.compliance_reason, "protocol failure: xxxx", 22) == 0);
  r.completed = false;
  r.reason[0] = 0;
  stats_compliance(&r);
  T_CHECK_STR("not completed without a reason", r.compliance_reason, "not completed");
  T_CHECK_INT("and not compliant", r.compliant, 0);
  result_run_free(&r);
}

int main(void) {
  test_names();
  test_t_quantile();
  test_aggregate();
  test_run_metrics();
  test_compliance();
  return T_DONE();
}
