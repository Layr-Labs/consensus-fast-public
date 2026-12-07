/* Tests of src/reporting: the JSON record of an execution, the summary rows and their groups, the text
 * summary, CSV quoting, the five files of a scenario. The records are built by hand; the expected
 * texts are written out from the formats in README.md with numbers computed by hand. */
#include <ctype.h>
#include <math.h>

#include "common/test_util.h"
#include "common/util.h"
#include "reporting/report.h"

#define MS SIM_NS_PER_MS
#define STR(s) bytes_of((s), sizeof(s) - 1)

/* ---- a small JSON validator (RFC 8259 grammar; no interpretation of the values) ---- */

static const char *js_value(const char *p, int depth);

static const char *js_ws(const char *p) {
  while (*p == ' ' || *p == '\t' || *p == '\n' || *p == '\r') p++;
  return p;
}

static const char *js_string(const char *p) {
  if (*p != '"') return NULL;
  p++;
  while (*p != '"') {
    if ((unsigned char)*p < 0x20) return NULL; /* a control character, or the end of the text */
    if (*p == '\\') {
      p++;
      if (*p == 'u') {
        for (int k = 1; k <= 4; k++)
          if (!isxdigit((unsigned char)p[k])) return NULL;
        p += 4;
      } else if (!*p || !strchr("\"\\/bfnrt", *p)) {
        return NULL;
      }
    }
    p++;
  }
  return p + 1;
}

static const char *js_digits(const char *p) {
  if (!isdigit((unsigned char)*p)) return NULL;
  while (isdigit((unsigned char)*p)) p++;
  return p;
}

static const char *js_number(const char *p) {
  if (*p == '-') p++;
  if (*p == '0') p++;
  else if (!(p = js_digits(p))) return NULL;
  if (*p == '.' && !(p = js_digits(p + 1))) return NULL;
  if (*p == 'e' || *p == 'E') {
    p++;
    if (*p == '+' || *p == '-') p++;
    if (!(p = js_digits(p))) return NULL;
  }
  return p;
}

static const char *js_value(const char *p, int depth) {
  if (depth > 32) return NULL;
  p = js_ws(p);
  if (*p == '{' || *p == '[') {
    char close = *p == '{' ? '}' : ']';
    bool object = *p == '{';
    p = js_ws(p + 1);
    if (*p == close) return p + 1;
    for (;;) {
      if (object) {
        if (!(p = js_string(js_ws(p)))) return NULL;
        p = js_ws(p);
        if (*p != ':') return NULL;
        p++;
      }
      if (!(p = js_value(p, depth + 1))) return NULL;
      p = js_ws(p);
      if (*p == close) return p + 1;
      if (*p != ',') return NULL;
      p++;
    }
  }
  if (*p == '"') return js_string(p);
  if (strncmp(p, "true", 4) == 0) return p + 4;
  if (strncmp(p, "false", 5) == 0) return p + 5;
  if (strncmp(p, "null", 4) == 0) return p + 4;
  return js_number(p);
}

static bool json_valid(const char *text) {
  const char *p = js_value(text, 0);
  return p && *js_ws(p) == 0;
}

static bool utf8_valid(const char *s) {
  const unsigned char *p = (const unsigned char *)s;
  while (*p) {
    int more = *p < 0x80 ? 0 : (*p & 0xe0) == 0xc0 ? 1 : (*p & 0xf0) == 0xe0 ? 2 : (*p & 0xf8) == 0xf0 ? 3 : -1;
    if (more < 0) return false;
    for (p++; more > 0; more--, p++)
      if ((*p & 0xc0) != 0x80) return false;
  }
  return true;
}

static void test_validator(void) {
  T_SECTION("reporting test: the JSON validator accepts JSON and nothing else");
  T_CHECK("an object with every kind of value",
          json_valid("{\"a\":1,\"b\":-0.5e+09,\"c\":[true,false,null,[]],\"d\":{},\"e\":\"x\\n\\u00e9\\\"\"}"));
  T_CHECK("numbers", json_valid("0") && json_valid("-12") && json_valid("1.5e-07") && json_valid("18446744073709551615"));
  T_CHECK("an empty value is rejected", !json_valid("{\"a\":}"));
  T_CHECK("a trailing comma is rejected", !json_valid("{\"a\":1,}") && !json_valid("[1,]"));
  T_CHECK("a missing comma is rejected", !json_valid("[1 2]"));
  T_CHECK("nan and inf are rejected", !json_valid("{\"a\":nan}") && !json_valid("[inf]") && !json_valid("[-inf]"));
  T_CHECK("a leading zero and a bare dot are rejected", !json_valid("01") && !json_valid("1.") && !json_valid(".5"));
  T_CHECK("an unterminated string is rejected", !json_valid("\"abc") && !json_valid("{\"a\":\"b}"));
  T_CHECK("a raw newline in a string is rejected", !json_valid("\"a\nb\""));
  T_CHECK("a bad escape is rejected", !json_valid("\"a\\x\"") && !json_valid("\"\\u12g4\""));
  T_CHECK("text after the value is rejected", !json_valid("{} {}") && !json_valid("1,2"));
  T_CHECK("an unclosed object is rejected", !json_valid("{\"a\":1") && !json_valid("[1,2"));
}

/* ---- records ---- */

/* A completed, compliant record of 4 nodes: t1 = 100 ms, commit of node i at commit_ms[i] milliseconds
 * (negative: never). The verdict and the metrics come from src/statistics, as in the runner. */
static void make_run(struct result_run *r, int run_id, const char *behaviour, const sim_time commit_ms[4]) {
  const uint64_t seeds[SIM_STREAMS] = {1, 2, 3, 4, 5, 6, 7};
  result_run_init(r, run_id, seeds, 4, 1, 3, 2);
  r->completed = true;
  snprintf(r->reason, sizeof r->reason, "done");
  snprintf(r->adversary.behaviour, sizeof r->adversary.behaviour, "%s", behaviour);
  r->t1 = 100 * MS;
  for (int i = 0; i < 4; i++) r->parties[i].commit = commit_ms[i] < 0 ? SIM_TIME_NEVER : commit_ms[i] * MS;
}

#define N_RUNS 7

/* The scenario of the tests. Latencies (commit - t1) in seconds:
 *   run 10  none         0.6, 0.4, 1.0, 0.4          first 0.4  median 0.5  mean 0.6  last 1.0
 *   run 11  crash        0.5, 0.6, 0.7, node 3 out   first 0.5  median 0.6  mean 0.6  last 0.7
 *   run 12  none         0.3 four times              all 0.3
 *   run 13  crash        not completed (t_max)       no metric
 *   run 14  none         9.0 four times, agreement violated: not compliant, excluded from the aggregates
 *   run 15  split_brain  1.0 three times, node 3 faulty: all 1.0
 *   run 16  withhold     not completed (starved)     no metric */
static void make_scenario(struct result_run *runs, struct run_metrics *metrics) {
  const sim_time c10[4] = {700, 500, 1100, 500}, c11[4] = {600, 700, 800, -1}, c12[4] = {400, 400, 400, 400};
  const sim_time c13[4] = {500, -1, -1, -1}, c14[4] = {9100, 9100, 9100, 9100}, c15[4] = {1100, 1100, 1100, -1};
  const sim_time c16[4] = {-1, -1, -1, -1};
  make_run(&runs[0], 10, "none", c10);
  make_run(&runs[1], 11, "crash", c11);
  make_run(&runs[2], 12, "none", c12);
  make_run(&runs[3], 13, "crash", c13);
  make_run(&runs[4], 14, "none", c14);
  make_run(&runs[5], 15, "split_brain", c15);
  make_run(&runs[6], 16, "withhold", c16);
  /* run 10: the counters of its nodes, and its fairness constants */
  for (int i = 0; i < 4; i++) {
    struct party_result *p = &runs[0].parties[i];
    p->steps[STEP_INPUT] = 1, p->steps[STEP_MSG] = 10 + i, p->steps[STEP_CALLBACK] = 2, p->steps[STEP_POLL] = 5;
    p->payloads = 3;
    p->dg_sent[DG_PROTOCOL] = 9, p->dg_sent[DG_ASKS_SHARE] = 3;
    p->bytes_sent[DG_PROTOCOL] = 900 + i, p->bytes_sent[DG_ASKS_SHARE] = 276;
  }
  runs[0].events = 4321, runs[0].wall = 0.25;
  runs[0].fairness.big_step = 51 * MS, runs[0].fairness.poll_gap = 5 * MS, runs[0].fairness.callback_wait = 1 * MS;
  runs[0].fairness.small_step = 5 * MS, runs[0].fairness.deal_delay = 153 * MS;
  /* run 11: node 3 crashed; two ledger violations; a late evaluation */
  runs[1].parties[3].faulty = runs[1].parties[3].crashed = true;
  runs[1].parties[3].steps[STEP_POLL] = 1000000; /* not part of any average */
  sim_node over[2] = {1, 2};
  result_set_nodes(&runs[1].ledger_violations, &runs[1].n_ledger_violations, over, 2);
  runs[1].fairness.big_step = 60 * MS, runs[1].fairness.poll_gap = 4 * MS, runs[1].fairness.callback_wait = 7 * MS;
  runs[1].fairness.small_step = 7 * MS;
  runs[1].fairness.late_evals = 2, runs[1].fairness.evals_prompt = false;
  /* run 13: ran into the time limit; its fairness constants count like those of the others */
  runs[3].parties[3].faulty = runs[3].parties[3].crashed = true;
  runs[3].fairness.big_step = 90 * MS, runs[3].fairness.deal_delay = 200 * MS;
  runs[3].completed = false;
  snprintf(runs[3].reason, sizeof runs[3].reason, "t_max");
  /* run 14: disagreement */
  runs[4].agreement = false;
  /* run 15: node 3 is faulty and commits nothing */
  runs[5].parties[3].faulty = true;
  /* run 16: starved */
  runs[6].completed = false;
  snprintf(runs[6].reason, sizeof runs[6].reason, "starved");
  for (int i = 0; i < N_RUNS; i++) {
    stats_compliance(&runs[i]);
    stats_run_metrics(&runs[i], &metrics[i]);
  }
}

static void free_scenario(struct result_run *runs) {
  for (int i = 0; i < N_RUNS; i++) result_run_free(&runs[i]);
}

/* ---- runs.jsonl ---- */

static void test_run_json(void) {
  struct result_run r;
  struct run_metrics m;
  const uint64_t seeds[SIM_STREAMS] = {1, 2, 3, 4, 5, 6, UINT64_MAX};

  T_SECTION("reporting: the JSON record of an execution");
  result_run_init(&r, 3, seeds, 2, 0, 2, 1);
  r.completed = true;
  snprintf(r.reason, sizeof r.reason, "done");
  r.t_end = 650 * MS, r.events = 1234, r.wall = 0.25;
  snprintf(r.trace_hash, sizeof r.trace_hash, "0123456789abcdef0123456789abcdef");
  r.t1 = 100 * MS;
  r.decided = true;
  result_set_bytes(&r.decided_value, STR("value-of-0"));
  sim_node zero[1] = {0}, one[1] = {1};
  result_set_nodes(&r.proposers, &r.n_proposers, zero, 1);
  snprintf(r.adversary.behaviour, sizeof r.adversary.behaviour, "withhold");
  r.adversary.garbage = true;
  result_set_nodes(&r.adversary.faulty, &r.adversary.n_faulty, one, 1);
  result_set_nodes(&r.adversary.targets, &r.adversary.n_targets, zero, 1);
  r.fairness.big_step = 51 * MS, r.fairness.poll_gap = 5 * MS, r.fairness.small_step = 5 * MS;
  result_set_nodes(&r.ledger_violations, &r.n_ledger_violations, one, 1);
  struct party_result *p = &r.parties[0];
  p->proposed = 100 * MS, p->commit = 600 * MS, p->returned = 600 * MS;
  result_set_bytes(&p->input, STR("value-of-0"));
  result_set_bytes(&p->commit_value, STR("value-of-0"));
  p->commit_vote = true;
  p->steps[STEP_INPUT] = 1, p->steps[STEP_MSG] = 2, p->steps[STEP_CALLBACK] = 3, p->steps[STEP_POLL] = 4;
  p->payloads = 5, p->payload_bytes = 600;
  p->dg_sent[0] = 7, p->dg_sent[1] = 8, p->dg_sent[2] = 9;
  p->bytes_sent[0] = 70, p->bytes_sent[1] = 80, p->bytes_sent[2] = 90;
  p->dg_recv[0] = 1, p->dg_recv[1] = 2, p->dg_recv[2] = 3;
  p->bytes_recv[0] = 10, p->bytes_recv[1] = 20, p->bytes_recv[2] = 30;
  p->func_requests[FOP_ACTIVATE] = 1, p->func_requests[FOP_DEAL] = 1, p->func_requests[FOP_RECONSTRUCT] = 1;
  p->func_requests[FOP_CALL_EVAL] = 2, p->func_requests[FOP_CRH_EVAL] = 3;
  p->func_dropped = 1;
  p->callbacks[CB_DEAL] = 1, p->callbacks[CB_EVAL] = 2, p->callbacks[CB_CRH] = 3;
  p->cpu_ns = 12345, p->measured_ns = 678, p->retained_bytes = 60;
  p = &r.parties[1]; /* faulty, crashed, never proposed although it has an input */
  p->faulty = p->crashed = true;
  result_set_bytes(&p->input, STR("\x01\x02"));
  p->steps[STEP_POLL] = 10;
  p->payloads = 1, p->payload_bytes = 40;
  p->dg_sent[0] = 1, p->bytes_sent[0] = 5;
  p->dg_dropped = 4;
  p->func_requests[FOP_CRH_EVAL] = 1, p->func_dropped = 2;
  p->callbacks[CB_CRH] = 4;
  stats_compliance(&r);
  stats_run_metrics(&r, &m); /* one latency: 0.6 - 0.1 */
  char *json = report_run_json(&r, &m);
  T_CHECK_STR(
      "the whole line", json,
      "{\"run\":3,\"seeds\":[1,2,3,4,5,6,18446744073709551615],\"n\":2,\"f\":0,\"q\":2,\"w\":1,\"completed\":true,"
      "\"reason\":\"done\",\"detail\":\"\",\"t_end\":650000000,\"events\":1234,\"wall\":0.250000,"
      "\"trace_hash\":\"0123456789abcdef0123456789abcdef\",\"t1\":100000000,"
      "\"decided\":{\"len\":10,\"hex\":\"76616c75652d6f66\",\"proposers\":[0]},"
      "\"agreement\":true,\"validity\":true,\"validity_honest\":true,\"external_validity\":true,"
      "\"compliant\":true,\"compliance_reason\":\"ok\","
      "\"adversary\":{\"behaviour\":\"withhold\",\"garbage\":true,\"faulty\":[1],\"crash_at\":0,\"targets\":[0],\"group_a\":[],"
      "\"group_b\":[],\"split_input\":null},"
      "\"fairness\":{\"big_step\":51000000,\"poll_gap\":5000000,\"callback_wait\":null,\"small_step\":5000000,\"deal_delay\":null,"
      "\"late_evals\":0,\"evals_prompt\":true},"
      "\"ledger_violations\":[1],"
      "\"metrics\":{\"commit_first\":0.5,\"commit_median\":0.5,\"commit_mean\":0.5,\"commit_last\":0.5},"
      "\"totals\":{\"steps\":{\"input\":1,\"msg\":2,\"callback\":3,\"poll\":14},\"payloads\":6,\"payload_bytes\":640,"
      "\"datagrams\":{\"protocol\":8,\"asks_share\":8,\"asks_recon\":9},\"bytes\":{\"protocol\":75,\"asks_share\":80,\"asks_recon\":90},"
      "\"func_requests\":{\"activate\":1,\"deal\":1,\"reconstruct\":1,\"call_eval\":2,\"crh_eval\":4},\"func_dropped\":3,"
      "\"callbacks\":{\"deal\":1,\"eval\":2,\"crh\":7}},"
      "\"nodes\":["
      "{\"id\":0,\"faulty\":false,\"crashed\":false,\"proposed\":100000000,\"commit\":600000000,\"returned\":600000000,"
      "\"input\":\"76616c75652d6f66\",\"value\":\"76616c75652d6f66\",\"commit_vote\":true,"
      "\"steps\":{\"input\":1,\"msg\":2,\"callback\":3,\"poll\":4},\"payloads\":5,\"payload_bytes\":600,"
      "\"dg_sent\":{\"protocol\":7,\"asks_share\":8,\"asks_recon\":9},\"bytes_sent\":{\"protocol\":70,\"asks_share\":80,\"asks_recon\":90},"
      "\"dg_recv\":{\"protocol\":1,\"asks_share\":2,\"asks_recon\":3},\"bytes_recv\":{\"protocol\":10,\"asks_share\":20,\"asks_recon\":30},"
      "\"dg_dropped\":0,\"func_requests\":{\"activate\":1,\"deal\":1,\"reconstruct\":1,\"call_eval\":2,\"crh_eval\":3},\"func_dropped\":1,"
      "\"callbacks\":{\"deal\":1,\"eval\":2,\"crh\":3},\"cpu_ns\":12345,\"measured_ns\":678,\"retained_bytes\":60},"
      "{\"id\":1,\"faulty\":true,\"crashed\":true,\"proposed\":null,\"commit\":null,\"returned\":null,"
      "\"input\":\"0102\",\"value\":null,\"commit_vote\":false,"
      "\"steps\":{\"input\":0,\"msg\":0,\"callback\":0,\"poll\":10},\"payloads\":1,\"payload_bytes\":40,"
      "\"dg_sent\":{\"protocol\":1,\"asks_share\":0,\"asks_recon\":0},\"bytes_sent\":{\"protocol\":5,\"asks_share\":0,\"asks_recon\":0},"
      "\"dg_recv\":{\"protocol\":0,\"asks_share\":0,\"asks_recon\":0},\"bytes_recv\":{\"protocol\":0,\"asks_share\":0,\"asks_recon\":0},"
      "\"dg_dropped\":4,\"func_requests\":{\"activate\":0,\"deal\":0,\"reconstruct\":0,\"call_eval\":0,\"crh_eval\":1},\"func_dropped\":2,"
      "\"callbacks\":{\"deal\":0,\"eval\":0,\"crh\":4},\"cpu_ns\":0,\"measured_ns\":0,\"retained_bytes\":0}"
      "]}");
  T_CHECK("it is valid JSON on one line", json_valid(json) && strchr(json, '\n') == NULL);
  free(json);

  T_SECTION("reporting: the JSON record of an execution that failed");
  r.completed = false;
  snprintf(r.reason, sizeof r.reason, "protocol_failure");
  /* quotes, a backslash, control characters, a two-byte character and one cut in the middle */
  snprintf(r.detail, sizeof r.detail, "node 1 said \"no\"\n\ttab \\ caf\xc3\xa9 caf\xc3");
  r.decided = false;
  r.agreement = r.validity_honest = false;
  r.compliant = -1;
  r.compliance_reason[0] = 0;
  r.fairness.big_step = r.fairness.poll_gap = r.fairness.small_step = SIM_TIME_NEVER;
  r.fairness.late_evals = 3, r.fairness.evals_prompt = false;
  r.wall = NAN;
  result_set_bytes(&r.adversary.split_input, STR("\x01\x02\x03"));
  sim_node none[1] = {0};
  result_set_nodes(&r.ledger_violations, &r.n_ledger_violations, none, 0);
  r.parties[0].commit_value.len = 0; /* committed the empty value (the bytes stay owned by the record) */
  stats_run_metrics(&r, &m);
  json = report_run_json(&r, &m);
  T_CHECK("valid JSON on one line", json_valid(json) && strchr(json, '\n') == NULL);
  T_CHECK("valid UTF-8", utf8_valid(json));
  T_CHECK("completed false and the reason", strstr(json, "\"completed\":false,\"reason\":\"protocol_failure\",") != NULL);
  T_CHECK("the detail is escaped; the cut character became a question mark",
          strstr(json, "\"detail\":\"node 1 said \\\"no\\\"\\n\\ttab \\\\ caf\xc3\xa9 caf?\",") != NULL);
  T_CHECK("a wall time that is not a number is null", strstr(json, "\"wall\":null,") != NULL);
  T_CHECK("not decided", strstr(json, "\"decided\":null,") != NULL);
  T_CHECK("the safety flags", strstr(json, "\"agreement\":false,\"validity\":true,\"validity_honest\":false,\"external_validity\":true,") != NULL);
  T_CHECK("a verdict that was not evaluated is null", strstr(json, "\"compliant\":null,\"compliance_reason\":\"\",") != NULL);
  T_CHECK("the second input of a split-brain node", strstr(json, "\"split_input\":\"010203\"}") != NULL);
  T_CHECK("fairness constants without a sample are null",
          strstr(json, "\"fairness\":{\"big_step\":null,\"poll_gap\":null,\"callback_wait\":null,\"small_step\":null,\"deal_delay\":null,"
                       "\"late_evals\":3,\"evals_prompt\":false},") != NULL);
  T_CHECK("no ledger violation", strstr(json, "\"ledger_violations\":[],") != NULL);
  T_CHECK("no metric", strstr(json, "\"metrics\":{\"commit_first\":null,\"commit_median\":null,\"commit_mean\":null,\"commit_last\":null},") != NULL);
  T_CHECK("a committed empty value is the empty string, not null", strstr(json, "\"value\":\"\",\"commit_vote\":true,") != NULL);
  bytes_free(&r.parties[1].input);
  free(json);
  json = report_run_json(&r, &m);
  T_CHECK("a node without input has input null", strstr(json, "\"id\":1,\"faulty\":true,\"crashed\":true,\"proposed\":null,\"commit\":null,"
                                                               "\"returned\":null,\"input\":null,\"value\":null,") != NULL);
  free(json);
  json = report_run_json(&r, NULL);
  T_CHECK("without metrics every metric is null", json_valid(json) && strstr(json, "\"commit_last\":null}") != NULL);
  free(json);
  r.parties[0].commit_value.len = 10;
  result_run_free(&r);

  T_SECTION("reporting: metric values in JSON");
  const sim_time c[4] = {100, 100, 100, 1600};
  make_run(&r, 0, "none", c);
  r.t1 = 100 * MS - 1; /* latencies 1 ns three times and 1.500000001 s */
  stats_run_metrics(&r, &m);
  json = report_run_json(&r, &m);
  T_CHECK("nine significant digits, exponents allowed",
          strstr(json, "\"metrics\":{\"commit_first\":1e-09,\"commit_median\":1e-09,\"commit_mean\":0.375000001,\"commit_last\":1.5},") != NULL);
  T_CHECK("still valid JSON", json_valid(json));
  free(json);
  result_run_free(&r);
}

/* ---- summary.csv ---- */

static const char *const summary_rows =
    "lbl,commit_first,4,5/7,0.550000,0.310913,0.494662,0.400000,1.000000,1.000000,1.000000,0.300000,1.000000\n"
    "lbl,commit_median,4,5/7,0.600000,0.294392,0.468378,0.500000,1.000000,1.000000,1.000000,0.300000,1.000000\n"
    "lbl,commit_mean,4,5/7,0.625000,0.287228,0.456980,0.600000,1.000000,1.000000,1.000000,0.300000,1.000000\n"
    "lbl,commit_last,4,5/7,0.750000,0.331662,0.527675,0.700000,1.000000,1.000000,1.000000,0.300000,1.000000\n"
    "lbl;behaviour=none,commit_first,2,3/3,0.350000,0.070711,0.635300,0.300000,0.400000,0.400000,0.400000,0.300000,0.400000\n"
    "lbl;behaviour=none,commit_median,2,3/3,0.400000,0.141421,1.270600,0.300000,0.500000,0.500000,0.500000,0.300000,0.500000\n"
    "lbl;behaviour=none,commit_mean,2,3/3,0.450000,0.212132,1.905900,0.300000,0.600000,0.600000,0.600000,0.300000,0.600000\n"
    "lbl;behaviour=none,commit_last,2,3/3,0.650000,0.494975,4.447100,0.300000,1.000000,1.000000,1.000000,0.300000,1.000000\n"
    "lbl;behaviour=crash,commit_first,1,1/2,0.500000,0.000000,0.000000,0.500000,0.500000,0.500000,0.500000,0.500000,0.500000\n"
    "lbl;behaviour=crash,commit_median,1,1/2,0.600000,0.000000,0.000000,0.600000,0.600000,0.600000,0.600000,0.600000,0.600000\n"
    "lbl;behaviour=crash,commit_mean,1,1/2,0.600000,0.000000,0.000000,0.600000,0.600000,0.600000,0.600000,0.600000,0.600000\n"
    "lbl;behaviour=crash,commit_last,1,1/2,0.700000,0.000000,0.000000,0.700000,0.700000,0.700000,0.700000,0.700000,0.700000\n"
    "lbl;behaviour=split_brain,commit_first,1,1/1,1.000000,0.000000,0.000000,1.000000,1.000000,1.000000,1.000000,1.000000,1.000000\n"
    "lbl;behaviour=split_brain,commit_median,1,1/1,1.000000,0.000000,0.000000,1.000000,1.000000,1.000000,1.000000,1.000000,1.000000\n"
    "lbl;behaviour=split_brain,commit_mean,1,1/1,1.000000,0.000000,0.000000,1.000000,1.000000,1.000000,1.000000,1.000000,1.000000\n"
    "lbl;behaviour=split_brain,commit_last,1,1/1,1.000000,0.000000,0.000000,1.000000,1.000000,1.000000,1.000000,1.000000,1.000000\n"
    "lbl;behaviour=withhold,commit_first,0,0/1,,,,,,,,,\n"
    "lbl;behaviour=withhold,commit_median,0,0/1,,,,,,,,,\n"
    "lbl;behaviour=withhold,commit_mean,0,0/1,,,,,,,,,\n"
    "lbl;behaviour=withhold,commit_last,0,0/1,,,,,,,,,\n";

/* The first line of a text, in a static buffer. */
static const char *first_line(const char *text) {
  static char buf[512];
  size_t n = strcspn(text ? text : "", "\n");
  if (n >= sizeof buf) n = sizeof buf - 1;
  memcpy(buf, text ? text : "", n);
  buf[n] = 0;
  return buf;
}

static int count_lines(const char *text) {
  int n = 0;
  for (const char *p = text; p && *p; p++) n += *p == '\n';
  return n;
}

static void test_summary_rows(void) {
  struct result_run runs[N_RUNS];
  struct run_metrics metrics[N_RUNS];
  struct strbuf out = {0};
  make_scenario(runs, metrics);

  T_SECTION("reporting: summary rows, overall and per behaviour");
  T_CHECK_STR("the header", report_summary_header, "label,metric,count,completed,mean,std,ci95,p50,p90,p95,p99,min,max");
  report_summary_rows(&out, "", "lbl", runs, metrics, N_RUNS);
  T_CHECK_STR("all rows: 5 groups in order of first appearance, 4 metrics each", out.s, summary_rows);
  T_CHECK_INT("20 rows", count_lines(out.s), 20);
  strbuf_free(&out);

  T_SECTION("reporting: one behaviour gives one group");
  report_summary_rows(&out, "", "solo", &runs[5], &metrics[5], 1);
  T_CHECK_STR("only the rows of the label itself", out.s,
              "solo,commit_first,1,1/1,1.000000,0.000000,0.000000,1.000000,1.000000,1.000000,1.000000,1.000000,1.000000\n"
              "solo,commit_median,1,1/1,1.000000,0.000000,0.000000,1.000000,1.000000,1.000000,1.000000,1.000000,1.000000\n"
              "solo,commit_mean,1,1/1,1.000000,0.000000,0.000000,1.000000,1.000000,1.000000,1.000000,1.000000,1.000000\n"
              "solo,commit_last,1,1/1,1.000000,0.000000,0.000000,1.000000,1.000000,1.000000,1.000000,1.000000,1.000000\n");
  strbuf_free(&out);
  /* runs 10, 12 and 14 all drew "none" */
  struct result_run same[3] = {runs[0], runs[2], runs[4]};
  struct run_metrics same_m[3] = {metrics[0], metrics[2], metrics[4]};
  report_summary_rows(&out, "", "lbl", same, same_m, 3);
  T_CHECK_INT("three executions with one behaviour: 4 rows", count_lines(out.s), 4);
  T_CHECK_STR("the non-compliant execution (9.0 s) is not in the aggregate", first_line(out.s),
              "lbl,commit_first,2,3/3,0.350000,0.070711,0.635300,0.300000,0.400000,0.400000,0.400000,0.300000,0.400000");
  strbuf_free(&out);

  T_SECTION("reporting: only executions with a positive verdict contribute");
  same[0].compliant = -1; /* not evaluated */
  report_summary_rows(&out, "", "lbl", same, same_m, 3);
  T_CHECK_STR("one value left", first_line(out.s),
              "lbl,commit_first,1,3/3,0.300000,0.000000,0.000000,0.300000,0.300000,0.300000,0.300000,0.300000,0.300000");
  strbuf_free(&out);
  same[1].compliant = 0;
  report_summary_rows(&out, "", "lbl", same, same_m, 3);
  T_CHECK_STR("no value left: empty numeric cells", out.s,
              "lbl,commit_first,0,3/3,,,,,,,,,\nlbl,commit_median,0,3/3,,,,,,,,,\nlbl,commit_mean,0,3/3,,,,,,,,,\n"
              "lbl,commit_last,0,3/3,,,,,,,,,\n");
  strbuf_free(&out);
  report_summary_rows(&out, "", "lbl", runs, metrics, 0);
  T_CHECK_STR("no execution at all", first_line(out.s), "lbl,commit_first,0,0/0,,,,,,,,,");
  T_CHECK_INT("still one row per metric", count_lines(out.s), 4);
  strbuf_free(&out);

  T_SECTION("reporting: prefix and CSV quoting of the label");
  strbuf_add(&out, "kept\n");
  report_summary_rows(&out, "das,lockstep,", "lbl", &runs[5], &metrics[5], 1);
  T_CHECK("rows are appended to what the buffer holds", strncmp(out.s, "kept\ndas,lockstep,lbl,commit_first,1,1/1,", 41) == 0);
  T_CHECK("every row has the prefix", strstr(out.s, "\ndas,lockstep,lbl,commit_last,1,1/1,1.000000,") != NULL && count_lines(out.s) == 5);
  strbuf_free(&out);
  report_summary_rows(&out, "", "delta=50ms,f=1", &runs[5], &metrics[5], 1);
  T_CHECK("a label with a comma is quoted", strncmp(out.s, "\"delta=50ms,f=1\",commit_first,1,1/1,", 36) == 0);
  strbuf_free(&out);
  report_summary_rows(&out, "", "the \"fast\" one", &runs[5], &metrics[5], 1);
  T_CHECK("a quote is doubled inside a quoted label", strncmp(out.s, "\"the \"\"fast\"\" one\",commit_first,1,1/1,", 38) == 0);
  strbuf_free(&out);
  report_summary_rows(&out, "", "", &runs[5], &metrics[5], 1);
  T_CHECK("an empty label is quoted", strncmp(out.s, "\"\",commit_first,1,1/1,", 22) == 0);
  strbuf_free(&out);
  report_summary_rows(&out, "", "a;b=c d", &runs[5], &metrics[5], 1);
  T_CHECK("semicolons, equal signs and blanks need no quotes", strncmp(out.s, "a;b=c d,commit_first,1,1/1,", 27) == 0);
  strbuf_free(&out);
  report_summary_rows(&out, "", "x,y", runs, metrics, N_RUNS);
  T_CHECK("the label of a behaviour group is quoted as a whole", strstr(out.s, "\n\"x,y;behaviour=crash\",commit_first,1,1/2,") != NULL);
  strbuf_free(&out);
  report_summary_rows(&out, "", "two\nlines", &runs[5], &metrics[5], 1);
  T_CHECK("a line break in a label becomes a blank", strncmp(out.s, "two lines,commit_first,", 23) == 0 && count_lines(out.s) == 4);
  strbuf_free(&out);
  /* the cells a caller puts in front of the rows (the swept values of a sweep) */
  report_csv_cell(&out, "100Mbit");
  strbuf_add(&out, ",");
  report_csv_cell(&out, "senders=50%,parity=odd,delay=300ms");
  strbuf_add(&out, ",");
  report_csv_cell(&out, "");
  strbuf_add(&out, ",");
  report_csv_cell(&out, "say \"hi\"");
  strbuf_add(&out, ",");
  report_csv_cell(&out, NULL);
  T_CHECK_STR("report_csv_cell: plain, with commas, empty, with quotes, NULL",
              out.s, "100Mbit,\"senders=50%,parity=odd,delay=300ms\",\"\",\"say \"\"hi\"\"\",\"\"");
  strbuf_free(&out);
  free_scenario(runs);
}

/* ---- summary.txt ---- */

static const char *const summary_text =
    "scenario lbl: 7 executions, 5 completed (UNFINISHED: run 13:t_max run 16:starved)\n"
    "  SAFETY VIOLATION in runs: 14\n"
    "  NOT COMPLIANT: 3 of 7 executions (not completed: t_max; agreement violated; not completed: starved)\n"
    "  metric (s)      count       mean       ci95        p50        p90        p95        p99        max\n"
    "  commit_first        4     0.5500     0.4947     0.4000     1.0000     1.0000     1.0000     1.0000\n"
    "  commit_median       4     0.6000     0.4684     0.5000     1.0000     1.0000     1.0000     1.0000\n"
    "  commit_mean         4     0.6250     0.4570     0.6000     1.0000     1.0000     1.0000     1.0000\n"
    "  commit_last         4     0.7500     0.5277     0.7000     1.0000     1.0000     1.0000     1.0000 *\n"
    "  [lbl;behaviour=none: 3 executions, 3 completed]\n"
    "  metric (s)      count       mean       ci95        p50        p90        p95        p99        max\n"
    "  commit_first        2     0.3500     0.6353     0.3000     0.4000     0.4000     0.4000     0.4000\n"
    "  commit_median       2     0.4000     1.2706     0.3000     0.5000     0.5000     0.5000     0.5000\n"
    "  commit_mean         2     0.4500     1.9059     0.3000     0.6000     0.6000     0.6000     0.6000\n"
    "  commit_last         2     0.6500     4.4471     0.3000     1.0000     1.0000     1.0000     1.0000 *\n"
    "  [lbl;behaviour=crash: 2 executions, 1 completed]\n"
    "  metric (s)      count       mean       ci95        p50        p90        p95        p99        max\n"
    "  commit_first        1     0.5000     0.0000     0.5000     0.5000     0.5000     0.5000     0.5000\n"
    "  commit_median       1     0.6000     0.0000     0.6000     0.6000     0.6000     0.6000     0.6000\n"
    "  commit_mean         1     0.6000     0.0000     0.6000     0.6000     0.6000     0.6000     0.6000\n"
    "  commit_last         1     0.7000     0.0000     0.7000     0.7000     0.7000     0.7000     0.7000 *\n"
    "  [lbl;behaviour=split_brain: 1 executions, 1 completed]\n"
    "  metric (s)      count       mean       ci95        p50        p90        p95        p99        max\n"
    "  commit_first        1     1.0000     0.0000     1.0000     1.0000     1.0000     1.0000     1.0000\n"
    "  commit_median       1     1.0000     0.0000     1.0000     1.0000     1.0000     1.0000     1.0000\n"
    "  commit_mean         1     1.0000     0.0000     1.0000     1.0000     1.0000     1.0000     1.0000\n"
    "  commit_last         1     1.0000     0.0000     1.0000     1.0000     1.0000     1.0000     1.0000 *\n"
    "  [lbl;behaviour=withhold: 1 executions, 0 completed]\n"
    "  metric (s)      count       mean       ci95        p50        p90        p95        p99        max\n"
    "  commit_first        0          -          -          -          -          -          -          -\n"
    "  commit_median       0          -          -          -          -          -          -          -\n"
    "  commit_mean         0          -          -          -          -          -          -          -\n"
    "  commit_last         0          -          -          -          -          -          -          - *\n"
    /* run 10: steps 18 + 19 + 20 + 21 = 78, payloads 12, datagrams 48, bytes 4 * 1176 + 6 = 4710, over 4 nodes */
    "  first completed execution (run 10), per non-faulty node: 19.5 steps, 3.0 payloads, 12.0 datagrams sent, 1177.5 bytes sent; "
    "4321 events, wall 0.250 s\n"
    /* big_step and deal_delay of run 13 (not completed), small_step of run 11 (its callback wait, not a poll gap) */
    "  largest realized fairness constants: big_step 0.090000 s, small_step 0.007000 s, deal_delay 0.200000 s\n";

/* The line of a text that contains `needle`, in a static buffer ("" if there is none). */
static const char *line_with(const char *text, const char *needle) {
  static char buf[512];
  buf[0] = 0;
  const char *hit = text ? strstr(text, needle) : NULL;
  if (!hit) return buf;
  const char *start = hit;
  while (start > text && start[-1] != '\n') start--;
  size_t n = strcspn(start, "\n");
  if (n >= sizeof buf) n = sizeof buf - 1;
  memcpy(buf, start, n);
  buf[n] = 0;
  return buf;
}

static void test_summary_text(void) {
  struct result_run runs[N_RUNS];
  struct run_metrics metrics[N_RUNS];
  struct stats_profile profile = {"commit_last", "commit_last"};
  make_scenario(runs, metrics);

  T_SECTION("reporting: the text summary of the scenario");
  char *text = report_summary_text("lbl", &profile, runs, metrics, N_RUNS);
  T_CHECK_STR("the whole text", text, summary_text);
  free(text);

  T_SECTION("reporting: the text summary, variations");
  snprintf(profile.headline, sizeof profile.headline, "commit_median");
  text = report_summary_text("lbl", &profile, runs, metrics, N_RUNS);
  T_CHECK_STR("the headline mark follows the profile", line_with(text, "commit_median       4"),
              "  commit_median       4     0.6000     0.4684     0.5000     1.0000     1.0000     1.0000     1.0000 *");
  T_CHECK_STR("and leaves the other rows", line_with(text, "commit_last         4"),
              "  commit_last         4     0.7500     0.5277     0.7000     1.0000     1.0000     1.0000     1.0000");
  free(text);
  text = report_summary_text("lbl", NULL, runs, metrics, N_RUNS);
  T_CHECK("without a profile no row is marked", strstr(text, " *\n") == NULL && strstr(text, "commit_last         4") != NULL);
  free(text);

  /* three completed, compliant executions of one behaviour */
  struct result_run good[3] = {runs[0], runs[2], runs[2]};
  struct run_metrics good_m[3] = {metrics[0], metrics[2], metrics[2]};
  text = report_summary_text("quiet", &profile, good, good_m, 3);
  T_CHECK_STR("all completed: nothing in parentheses", first_line(text), "scenario quiet: 3 executions, 3 completed");
  T_CHECK("no warning line and no behaviour group",
          strstr(text, "SAFETY") == NULL && strstr(text, "NOT COMPLIANT") == NULL && strstr(text, "behaviour=") == NULL);
  T_CHECK_INT("first line, table of 5 lines, totals, fairness", count_lines(text), 8);
  free(text);

  /* the population of the totals: run 11 is the first completed one; its node 3 is faulty and crashed */
  for (int i = 0; i < 3; i++) {
    struct party_result *p = &runs[1].parties[i];
    p->steps[STEP_MSG] = 7 + i, p->payloads = 2 * i, p->dg_sent[DG_PROTOCOL] = 3, p->bytes_sent[DG_PROTOCOL] = 100;
  }
  runs[1].events = 77, runs[1].wall = 1.5;
  text = report_summary_text("lbl", &profile, &runs[1], &metrics[1], 1);
  T_CHECK_STR("averages over the three nodes that are neither faulty nor crashed", line_with(text, "first completed execution"),
              "  first completed execution (run 11), per non-faulty node: 8.0 steps, 2.0 payloads, 3.0 datagrams sent, 100.0 bytes sent; "
              "77 events, wall 1.500 s");
  T_CHECK_STR("fairness constants without a sample are shown as a dash", line_with(text, "largest realized"),
              "  largest realized fairness constants: big_step 0.060000 s, small_step 0.007000 s, deal_delay -");
  free(text);

  /* a verdict that was not evaluated is not a negative verdict */
  good[0].compliant = -1;
  text = report_summary_text("quiet", &profile, good, good_m, 3);
  T_CHECK("an execution that was not evaluated is not listed as not compliant", strstr(text, "NOT COMPLIANT") == NULL);
  T_CHECK_STR("but it contributes to no aggregate", line_with(text, "commit_first"),
              "  commit_first        2     0.3000     0.0000     0.3000     0.3000     0.3000     0.3000     0.3000");
  free(text);
  good[0].compliant = 1;

  /* safety: an execution whose only violation is external validity is listed */
  good[1].external_validity = false;
  text = report_summary_text("quiet", &profile, good, good_m, 3);
  T_CHECK_STR("external validity alone", line_with(text, "SAFETY"), "  SAFETY VIOLATION in runs: 12");
  free(text);
  good[1].external_validity = true;
  good[2].validity = false;
  text = report_summary_text("quiet", &profile, good, good_m, 3);
  T_CHECK_STR("validity alone", line_with(text, "SAFETY"), "  SAFETY VIOLATION in runs: 12");
  free(text);
  good[2].validity = true;
  good[0].validity_honest = false;
  text = report_summary_text("quiet", &profile, good, good_m, 3);
  T_CHECK("honest validity alone is no safety violation", strstr(text, "SAFETY") == NULL);
  free(text);

  /* safety: validity and external validity count too, honest validity does not */
  runs[0].validity = false;
  runs[2].external_validity = false;
  runs[5].validity_honest = false;
  for (int i = 0; i < N_RUNS; i++) stats_compliance(&runs[i]);
  text = report_summary_text("lbl", &profile, runs, metrics, N_RUNS);
  T_CHECK_STR("the runs with a safety violation", line_with(text, "SAFETY"), "  SAFETY VIOLATION in runs: 10,12,14");
  T_CHECK_STR("the distinct reasons, each once, in order of first appearance", line_with(text, "NOT COMPLIANT"),
              "  NOT COMPLIANT: 6 of 7 executions (validity violated; external validity violated; not completed: t_max; "
              "agreement violated; decided value proposed only by faulty nodes; not completed: starved)");
  free(text);
  snprintf(runs[6].reason, sizeof runs[6].reason, "t_max");
  stats_compliance(&runs[6]);
  text = report_summary_text("lbl", &profile, runs, metrics, N_RUNS);
  T_CHECK_STR("a repeated reason is listed once", line_with(text, "NOT COMPLIANT"),
              "  NOT COMPLIANT: 6 of 7 executions (validity violated; external validity violated; not completed: t_max; "
              "agreement violated; decided value proposed only by faulty nodes)");
  T_CHECK_STR("every unfinished run is listed", first_line(text),
              "scenario lbl: 7 executions, 5 completed (UNFINISHED: run 13:t_max run 16:t_max)");
  free(text);

  /* the totals are those of the first completed execution, which need not be the first one */
  struct result_run late[3] = {runs[3], runs[6], runs[2]};
  struct run_metrics late_m[3] = {metrics[3], metrics[6], metrics[2]};
  runs[2].events = 55;
  late[2].events = 55;
  text = report_summary_text("lbl", &profile, late, late_m, 3);
  T_CHECK_STR("two unfinished executions come first", line_with(text, "first completed execution"),
              "  first completed execution (run 12), per non-faulty node: 0.0 steps, 0.0 payloads, 0.0 datagrams sent, 0.0 bytes sent; "
              "55 events, wall 0.000 s");
  free(text);

  text = report_summary_text("none", &profile, &runs[3], &metrics[3], 1);
  T_CHECK_STR("no completed execution: first line", first_line(text), "scenario none: 1 executions, 0 completed (UNFINISHED: run 13:t_max)");
  T_CHECK("no totals line", strstr(text, "first completed execution") == NULL);
  T_CHECK_STR("the constants of an unfinished execution are shown", line_with(text, "largest realized"),
              "  largest realized fairness constants: big_step 0.090000 s, small_step -, deal_delay 0.200000 s");
  free(text);
  text = report_summary_text("empty", &profile, runs, metrics, 0);
  T_CHECK_STR("no execution", first_line(text), "scenario empty: 0 executions, 0 completed");
  T_CHECK_STR("its table has rows without values", line_with(text, "commit_first"),
              "  commit_first        0          -          -          -          -          -          -          -");
  free(text);
  free_scenario(runs);
}

/* ---- the files of a scenario ---- */

static const char *const compliance_csv =
    "label,run,behaviour,completed,reason,agreement,validity,external_validity,compliant,compliance_reason,ledger_violations\n"
    "lbl,10,none,true,done,true,true,true,true,ok,\"\"\n"
    "lbl,11,crash,true,done,true,true,true,true,ok,1|2\n"
    "lbl,12,none,true,done,true,true,true,true,ok,\"\"\n"
    "lbl,13,crash,false,t_max,true,true,true,false,not completed: t_max,\"\"\n"
    "lbl,14,none,true,done,false,true,true,false,agreement violated,\"\"\n"
    "lbl,15,split_brain,true,done,true,true,true,true,ok,\"\"\n"
    "lbl,16,withhold,false,starved,true,true,true,false,not completed: starved,\"\"\n";

static const char *const fairness_csv =
    "label,run,big_step,poll_gap,callback_wait,small_step,deal_delay,evals_prompt\n"
    "lbl,10,0.051000,0.005000,0.001000,0.005000,0.153000,true\n"
    "lbl,11,0.060000,0.004000,0.007000,0.007000,,false\n"
    "lbl,12,,,,,,true\n"
    "lbl,13,0.090000,,,,0.200000,true\n"
    "lbl,14,,,,,,true\n"
    "lbl,15,,,,,,true\n"
    "lbl,16,,,,,,true\n";

static char *read_file(const char *dir, const char *name) {
  char *path = path_join(dir, name);
  char *text = file_read(path, NULL);
  free(path);
  return text;
}

static void test_files(void) {
  struct result_run runs[N_RUNS];
  struct run_metrics metrics[N_RUNS];
  const struct stats_profile profile = {"commit_last", "commit_last"};
  const char *tmp = t_temp_dir("simc-reporting");
  char *dir = path_join(tmp, "results/sweep/scenario-1");
  char *summary = NULL, *text;
  make_scenario(runs, metrics);

  T_SECTION("reporting: the five files of a scenario");
  T_CHECK("the output directory does not exist yet", !dir_exists(dir));
  T_CHECK_INT("report_write_scenario succeeds", report_write_scenario(dir, "lbl", &profile, runs, metrics, N_RUNS, &summary), 0);
  T_CHECK("it created the directory and its parents", dir_exists(dir));
  T_CHECK_STR("the returned summary is the text summary", summary, summary_text);

  text = read_file(dir, "summary.txt");
  T_CHECK_STR("summary.txt holds the same text", text, summary_text);
  free(text);

  text = read_file(dir, "summary.csv");
  T_CHECK("summary.csv starts with the header line",
          text && strncmp(text, "label,metric,count,completed,mean,std,ci95,p50,p90,p95,p99,min,max\n", 67) == 0);
  T_CHECK_STR("followed by the summary rows", text && strlen(text) > 67 ? text + 67 : "", summary_rows);
  free(text);

  text = read_file(dir, "compliance.csv");
  T_CHECK_STR("compliance.csv", text, compliance_csv);
  free(text);

  text = read_file(dir, "fairness.csv");
  T_CHECK_STR("fairness.csv", text, fairness_csv);
  free(text);

  text = read_file(dir, "runs.jsonl");
  T_CHECK_INT("runs.jsonl has one line per execution", count_lines(text), N_RUNS);
  bool valid = text != NULL, in_order = text != NULL, same = text != NULL;
  char *line = text;
  for (int i = 0; i < N_RUNS && line && *line; i++) {
    char *nl = strchr(line, '\n'), want[64];
    if (nl) *nl = 0;
    valid = valid && json_valid(line);
    snprintf(want, sizeof want, "{\"run\":%d,\"seeds\":[1,2,", 10 + i);
    in_order = in_order && strncmp(line, want, strlen(want)) == 0;
    char *json = report_run_json(&runs[i], &metrics[i]);
    same = same && strcmp(line, json) == 0;
    free(json);
    line = nl ? nl + 1 : NULL;
  }
  T_CHECK("every line is valid JSON", valid);
  T_CHECK("the executions are in the order given", in_order);
  T_CHECK("every line is report_run_json of its execution", same);
  free(text);
  text = read_file(dir, "runs.jsonl");
  T_CHECK("run 10: metrics in seconds",
          strstr(text, "\"metrics\":{\"commit_first\":0.4,\"commit_median\":0.5,\"commit_mean\":0.6,\"commit_last\":1},") != NULL);
  T_CHECK("run 13: no metrics, not compliant",
          strstr(text, "\"compliant\":false,\"compliance_reason\":\"not completed: t_max\",") != NULL &&
              strstr(text, "\"metrics\":{\"commit_first\":null,") != NULL);
  free(text);
  free(summary);

  T_SECTION("reporting: writing again replaces the files; the summary is optional");
  T_CHECK_INT("one execution, no summary wanted", report_write_scenario(dir, "again", &profile, &runs[5], &metrics[5], 1, NULL), 0);
  text = read_file(dir, "compliance.csv");
  T_CHECK_STR("compliance.csv was replaced", text,
              "label,run,behaviour,completed,reason,agreement,validity,external_validity,compliant,compliance_reason,ledger_violations\n"
              "again,15,split_brain,true,done,true,true,true,true,ok,\"\"\n");
  free(text);
  text = read_file(dir, "runs.jsonl");
  T_CHECK_INT("runs.jsonl was replaced", count_lines(text), 1);
  free(text);

  T_SECTION("reporting: no execution");
  char *empty_dir = path_join(tmp, "empty");
  T_CHECK_INT("report_write_scenario with no execution", report_write_scenario(empty_dir, "nothing", &profile, runs, metrics, 0, &summary), 0);
  T_CHECK_STR("the summary", first_line(summary), "scenario nothing: 0 executions, 0 completed");
  free(summary);
  text = read_file(empty_dir, "runs.jsonl");
  T_CHECK_STR("runs.jsonl is empty", text, "");
  free(text);
  text = read_file(empty_dir, "fairness.csv");
  T_CHECK_STR("fairness.csv has only its header", text, "label,run,big_step,poll_gap,callback_wait,small_step,deal_delay,evals_prompt\n");
  free(text);
  text = read_file(empty_dir, "compliance.csv");
  T_CHECK_INT("compliance.csv has only its header", count_lines(text), 1);
  free(text);
  text = read_file(empty_dir, "summary.csv");
  T_CHECK_INT("summary.csv: header and one row per metric", count_lines(text), 5);
  free(text);
  free(empty_dir);

  T_SECTION("reporting: CSV cells of the per-execution files");
  struct result_run odd;
  struct run_metrics odd_m;
  const sim_time c[4] = {500, 500, 500, 500};
  make_run(&odd, 2, "none", c);
  snprintf(odd.reason, sizeof odd.reason, "protocol_failure");
  snprintf(odd.detail, sizeof odd.detail, "node 2 said \"stop\", then left");
  odd.completed = false;
  stats_compliance(&odd);
  stats_run_metrics(&odd, &odd_m);
  char *odd_dir = path_join(tmp, "odd");
  T_CHECK_INT("written", report_write_scenario(odd_dir, "a,b", &profile, &odd, &odd_m, 1, NULL), 0);
  text = read_file(odd_dir, "compliance.csv");
  T_CHECK_STR("commas and quotes are quoted, inner quotes doubled", line_with(text, ",2,"),
              "\"a,b\",2,none,false,protocol_failure,true,true,true,false,\"protocol failure: node 2 said \"\"stop\"\", then left\",\"\"");
  free(text);
  text = read_file(odd_dir, "fairness.csv");
  T_CHECK_STR("the label is quoted in fairness.csv too", line_with(text, ",2,"), "\"a,b\",2,,,,,,true");
  free(text);
  odd.compliant = -1; /* a record whose verdict was never evaluated */
  odd.compliance_reason[0] = 0;
  odd.reason[0] = 0;
  odd.validity = odd.external_validity = false;
  T_CHECK_INT("written again", report_write_scenario(odd_dir, "", &profile, &odd, &odd_m, 1, NULL), 0);
  text = read_file(odd_dir, "compliance.csv");
  T_CHECK_STR("empty texts are quoted, a missing verdict is an empty cell", line_with(text, ",2,"),
              "\"\",2,none,false,\"\",true,false,false,,\"\",\"\"");
  free(text);
  result_run_free(&odd);
  free(odd_dir);

  T_SECTION("reporting: failures are reported");
  char *file = path_join(tmp, "a-file");
  T_CHECK("a regular file", file_write(file, "x") == 0);
  char *under = path_join(file, "scenario");
  summary = NULL;
  T_CHECK_INT("a directory that cannot be created", report_write_scenario(under, "lbl", &profile, runs, metrics, N_RUNS, &summary), -1);
  T_CHECK_STR("the summary is returned all the same", summary, summary_text);
  free(summary);
  free(under);
  free(file);
  char *blocked = path_join(tmp, "blocked");
  char *in_the_way = path_join(blocked, "runs.jsonl");
  T_CHECK("a directory where runs.jsonl should be", mkdir_p(in_the_way) == 0);
  T_CHECK_INT("one file that cannot be written", report_write_scenario(blocked, "lbl", &profile, runs, metrics, N_RUNS, NULL), -1);
  text = read_file(blocked, "summary.txt");
  T_CHECK_STR("the other files are written all the same", text, summary_text);
  free(text);
  free(in_the_way);
  free(blocked);
  free(dir);
  free_scenario(runs);
}

int main(void) {
  test_validator();
  test_run_json();
  test_summary_rows();
  test_summary_text();
  test_files();
  return T_DONE();
}
