/* Tests of the runner with the toy protocol (no Lean toolchain needed): parameter loading, seeds, one
 * execution in the calling process, a scenario in worker processes (results independent of `jobs`),
 * the files of a scenario, executions that kill their worker (reported, the others still run), the
 * same with every node in a process of its own (key `isolation`), the stopping rule, sweeps, replay,
 * experiments.
 *
 * The test program is its own node host: its workers start it with `protocol-host`, as those of `sim`
 * start `sim`. */
#include <sys/stat.h>

#include "common/test_util.h"
#include "common/util.h"
#include "protocol_layer/driver/confine.h"
#include "protocol_layer/driver/driver.h"
#include "protocol_layer/driver/isolated.h"
#include "runner/runner.h"

static char err[1024];

/* A table with the defaults and the given overrides ("key", "value", ..., NULL). */
static struct cfg *table(const char *first, ...) {
  struct cfg *c = cfg_new();
  char cerr[CFG_ERR];
  va_list ap;
  va_start(ap, first);
  for (const char *k = first; k; k = va_arg(ap, const char *)) {
    const char *v = va_arg(ap, const char *);
    if (cfg_set(c, k, v, cerr) != 0) {
      printf("    cfg_set(%s, %s): %s\n", k, v, cerr);
      exit(2);
    }
  }
  va_end(ap);
  return c;
}

static bool exists(const char *dir, const char *name) {
  char *p = path_join(dir, name);
  bool ok = file_exists(p);
  free(p);
  return ok;
}

static size_t lines_of(const char *dir, const char *name) {
  char *p = path_join(dir, name), *text = file_read(p, NULL);
  size_t n = 0;
  for (char *q = text; q && *q; q++) n += *q == '\n';
  free(text);
  free(p);
  return n;
}

int main(int argc, char **argv) {
  if (argc >= 2 && !strcmp(argv[1], "protocol-host")) return driver_host_main(argc - 2, argv + 2);
  const char *base = t_temp_dir("simc-runner");
  char out[600];

  T_SECTION("runner: parameters");
  struct cfg *c = table("protocol_c", "toy", NULL);
  struct sim_params p;
  char cerr[CFG_ERR] = "";
  T_CHECK("the defaults load", sim_params_load(c, &p, cerr) == 0);
  T_CHECK("committee, network and limits come from their keys", p.committee.n == 4 && p.committee.f == 1 && p.committee.q == 3 && p.committee.w == 2 &&
                                                                    p.network.delta == 50 * SIM_NS_PER_MS && p.run.poll_period == 5 * SIM_NS_PER_MS && p.func.asks_deal_rounds == 3);
  sim_params_free(&p);
  cfg_free(c);
  c = table("protocol_c", "toy", "f", "3", NULL);
  T_CHECK("the committee follows from f alone: f = 3 gives 10 nodes, quorums of 7 and weak quorums of 4",
          sim_params_load(c, &p, cerr) == 0 && p.committee.n == 10 && p.committee.f == 3 && p.committee.q == 7 && p.committee.w == 4);
  sim_params_free(&p);
  cfg_free(c);
  c = table("protocol_c", "toy", "delta", "fifty", NULL);
  T_CHECK("a bad value is an error that names its key", sim_params_load(c, &p, cerr) == -1 && strstr(cerr, "delta") != NULL);
  cfg_free(c);

  T_SECTION("runner: seeds");
  uint64_t s1[SIM_STREAMS], s2[SIM_STREAMS], s3[SIM_STREAMS];
  runner_seeds(1, 0, s1);
  runner_seeds(1, 0, s2);
  runner_seeds(1, 1, s3);
  T_CHECK("the seeds of an execution are a function of (master seed, execution)", memcmp(s1, s2, sizeof s1) == 0);
  bool differ = true;
  for (int i = 0; i < SIM_STREAMS; i++) differ = differ && s1[i] != s3[i];
  T_CHECK("another execution has other seeds, stream by stream", differ);
  bool distinct = true;
  for (int i = 0; i < SIM_STREAMS; i++)
    for (int j = i + 1; j < SIM_STREAMS; j++) distinct = distinct && s1[i] != s1[j];
  T_CHECK("the seven streams of an execution differ", distinct);

  T_SECTION("runner: one execution in this process");
  c = table("protocol_c", "toy", "cost", "zero", "bw_up", "0", "bw_down", "0", NULL);
  sim_params_load(c, &p, cerr);
  struct protocol_lib *lib = protocol_lib_open("toy", err, sizeof err);
  struct protocol_session *session = protocol_session_new(lib, p.committee.n, p.committee.q, p.committee.w, p.func.asks_int_max);
  struct result_run r, r2;
  runner_execute(lib, session, &p, 0, NULL, &r);
  T_CHECK("the toy protocol completes in the lock-step environment", r.completed && !strcmp(r.reason, "done"));
  bool at_4d = true;
  for (int i = 0; i < 4; i++) at_4d = at_4d && r.parties[i].commit == 200 * SIM_NS_PER_MS;
  T_CHECK("every node commits at 4 delta = 200 ms", at_4d);
  T_CHECK("the record is complete: committee, safety, verdict, hash, adversary", r.q == 3 && r.w == 2 && r.agreement && r.validity && r.external_validity && r.compliant == 1 &&
                                                                                    !strcmp(r.compliance_reason, "ok") && strlen(r.trace_hash) == 32 && !strcmp(r.adversary.behaviour, "none") && r.t1 == 0);
  T_CHECK("the fairness monitor measured the run", r.fairness.big_step == 50 * SIM_NS_PER_MS && r.fairness.poll_gap == 5 * SIM_NS_PER_MS && r.fairness.evals_prompt);
  runner_execute(lib, session, &p, 0, NULL, &r2);
  T_CHECK("the same execution again gives the same trace hash", !strcmp(r.trace_hash, r2.trace_hash) && r.events == r2.events);
  T_CHECK_INT("no node state is left in the library", protocol_lib_live_states(lib), 0);
  result_run_free(&r);
  result_run_free(&r2);
  sim_params_free(&p);
  cfg_free(c);
  /* a split-brain execution uses two drivers on the session */
  c = table("protocol_c", "toy", "byzantine", "split_brain", "t_max", "500ms", NULL);
  sim_params_load(c, &p, cerr);
  runner_execute(lib, session, &p, 3, NULL, &r);
  T_CHECK("with a split-brain node the record says who was faulty and how the honest nodes were split",
          !strcmp(r.adversary.behaviour, "split_brain") && r.adversary.n_faulty == 1 && r.parties[r.adversary.faulty[0]].faulty &&
              r.adversary.n_group_a + r.adversary.n_group_b == 3 && r.adversary.split_input.len == 512 && (r.completed || r.compliant == 0));
  T_CHECK_INT("both drivers released their states", protocol_lib_live_states(lib), 0);
  result_run_free(&r);
  sim_params_free(&p);
  cfg_free(c);
  protocol_session_free(session);
  protocol_lib_close(lib);

  T_SECTION("runner: a scenario in worker processes");
  struct scenario_result a, b;
  snprintf(out, sizeof out, "%s/jobs1", base);
  /* a random half of the senders is held back in every execution, so the executions differ */
  c = table("protocol_c", "toy", "runs", "6", "jobs", "1", "until_ci", "0", "hold", "senders=50%,parity=odd,delay=20ms", "out", out, NULL);
  T_CHECK("six executions with one worker", runner_run_scenario(c, true, &a, err, sizeof err) == 0 && a.n == 6);
  cfg_free(c);
  T_CHECK("the files of a scenario are written", exists(out, "scenario.cfg") && exists(out, "runs.jsonl") && exists(out, "summary.csv") && exists(out, "summary.txt") &&
                                                     exists(out, "compliance.csv") && exists(out, "fairness.csv"));
  T_CHECK_INT("one line per execution in runs.jsonl", lines_of(out, "runs.jsonl"), 6);
  T_CHECK_INT("a header and one line per execution in compliance.csv", lines_of(out, "compliance.csv"), 7);
  T_CHECK("no worker file is left behind", !exists(out, ".part-0-0.bin"));
  snprintf(out, sizeof out, "%s/jobs3", base);
  c = table("protocol_c", "toy", "runs", "6", "jobs", "3", "until_ci", "0", "hold", "senders=50%,parity=odd,delay=20ms", "out", out, NULL);
  T_CHECK("the same with three workers", runner_run_scenario(c, true, &b, err, sizeof err) == 0 && b.n == 6);
  cfg_free(c);
  bool same = a.n == b.n, sorted = true, vary = false;
  for (size_t i = 0; same && i < a.n; i++) {
    same = !strcmp(a.runs[i].trace_hash, b.runs[i].trace_hash) && a.runs[i].run_id == b.runs[i].run_id && a.metrics[i].v[M_COMMIT_LAST] == b.metrics[i].v[M_COMMIT_LAST];
    sorted = sorted && a.runs[i].run_id == (int)i;
    vary = vary || strcmp(a.runs[i].trace_hash, a.runs[0].trace_hash) != 0;
  }
  T_CHECK("the records do not depend on the number of workers", same);
  T_CHECK("they are sorted by execution number", sorted);
  T_CHECK("executions with randomly held senders differ from each other", vary);
  T_CHECK("every execution has its metrics", a.metrics[0].has[M_COMMIT_LAST] && a.metrics[5].has[M_COMMIT_FIRST] && a.metrics[0].v[M_COMMIT_LAST] > 0.19);
  scenario_result_free(&a);
  scenario_result_free(&b);

  T_SECTION("runner: executions that kill their worker");
  snprintf(out, sizeof out, "%s/panic", base);
  c = table("protocol_c", "toy", "asks_int_max", "666001", "runs", "5", "jobs", "2", "until_ci", "0", "out", out, NULL);
  T_CHECK("a protocol that panics in every execution still gives five records", runner_run_scenario(c, true, &a, err, sizeof err) == 0 && a.n == 5);
  cfg_free(c);
  bool all_failed = true, ids = true;
  for (size_t i = 0; i < a.n; i++) {
    all_failed = all_failed && !a.runs[i].completed && !strcmp(a.runs[i].reason, "protocol_failure") && a.runs[i].compliant == 0 &&
                 strstr(a.runs[i].detail, "PANIC") != NULL && !a.metrics[i].has[M_COMMIT_LAST];
    ids = ids && a.runs[i].run_id == (int)i;
  }
  T_CHECK("each is a protocol failure with the panic message; none is dropped", all_failed && ids);
  T_CHECK("the verdict names the failure", strstr(a.runs[0].compliance_reason, "protocol failure") != NULL);
  scenario_result_free(&a);
  snprintf(out, sizeof out, "%s/hang", base);
  c = table("protocol_c", "toy", "asks_int_max", "666002", "call_budget", "20ms", "runs", "2", "jobs", "2", "until_ci", "0", "out", out, NULL);
  T_CHECK("a handler that never returns", runner_run_scenario(c, true, &a, err, sizeof err) == 0 && a.n == 2);
  cfg_free(c);
  T_CHECK("is stopped by the watchdog and reported as a call-budget failure", !strcmp(a.runs[0].reason, "protocol_failure") && strstr(a.runs[0].detail, "call_budget") != NULL &&
                                                                                 !strcmp(a.runs[1].reason, "protocol_failure"));
  scenario_result_free(&a);
  snprintf(out, sizeof out, "%s/slow", base);
  c = table("protocol_c", "toy", "asks_int_max", "666003", "call_budget", "10ms", "runs", "1", "until_ci", "0", "out", out, NULL);
  runner_run_scenario(c, true, &a, err, sizeof err);
  cfg_free(c);
  T_CHECK("a handler that returns late is reported by the engine, with its name", a.n == 1 && !strcmp(a.runs[0].reason, "protocol_failure") && strstr(a.runs[0].detail, "localStep") != NULL);
  scenario_result_free(&a);
  snprintf(out, sizeof out, "%s/disagree", base);
  c = table("protocol_c", "toy", "asks_int_max", "666005", "runs", "1", "until_ci", "0", "out", out, NULL);
  runner_run_scenario(c, true, &a, err, sizeof err);
  cfg_free(c);
  T_CHECK("nodes that return different values: completed, but not compliant", a.n == 1 && a.runs[0].completed && !a.runs[0].agreement && a.runs[0].compliant == 0 &&
                                                                                  !strcmp(a.runs[0].compliance_reason, "agreement violated"));
  scenario_result_free(&a);

  T_SECTION("runner: every node in a process of its own");
  c = table("protocol_c", "toy", "isolation", "process", "cost", "zero", "bw_up", "0", "bw_down", "0", NULL);
  sim_params_load(c, &p, cerr);
  lib = protocol_lib_open("toy", err, sizeof err);
  session = protocol_session_new(lib, p.committee.n, p.committee.q, p.committee.w, p.func.asks_int_max);
  runner_execute(lib, session, &p, 0, NULL, &r);
  runner_execute_isolated("toy", &p, 0, NULL, &r2);
  T_CHECK("one execution with node hosts completes, every node at 4 delta",
          r2.completed && r2.compliant == 1 && r2.parties[0].commit == 200 * SIM_NS_PER_MS && r2.parties[3].commit == 200 * SIM_NS_PER_MS);
  T_CHECK("its record is the one of the execution in one process", !strcmp(r.trace_hash, r2.trace_hash) && r.events == r2.events && r.t_end == r2.t_end);
  T_CHECK("every host could be started", driver_isolated_take_setup_error() == NULL);
  result_run_free(&r);
  result_run_free(&r2);
  sim_params_free(&p);
  cfg_free(c);
  c = table("protocol_c", "toy", "isolation", "process", "byzantine", "split_brain", "t_max", "500ms", NULL);
  sim_params_load(c, &p, cerr);
  runner_execute(lib, session, &p, 3, NULL, &r);
  runner_execute_isolated("toy", &p, 3, NULL, &r2);
  T_CHECK("a split-brain node has a host for each of its two states, and the record is the same again",
          !strcmp(r2.adversary.behaviour, "split_brain") && r2.adversary.n_faulty == 1 && !strcmp(r.trace_hash, r2.trace_hash) && r.events == r2.events);
  result_run_free(&r);
  result_run_free(&r2);
  sim_params_free(&p);
  cfg_free(c);
  protocol_session_free(session);
  protocol_lib_close(lib);

  bool can_confine = confine_available();
  static const char *const isolations[] = {"none", "process", "confined"};
  struct scenario_result by_mode[3];
  for (int m = 0; m < 3; m++) {
    memset(&by_mode[m], 0, sizeof by_mode[m]);
    if (m == 2 && !can_confine) continue;
    snprintf(out, sizeof out, "%s/isolation-%s", base, isolations[m]);
    c = table("protocol_c", "toy", "runs", "6", "jobs", "3", "until_ci", "0", "hold", "senders=50%,parity=odd,delay=20ms", "byzantine", "crash", "crash_at", "60ms", "isolation",
              isolations[m], "out", out, NULL);
    int rc = runner_run_scenario(c, true, &by_mode[m], err, sizeof err);
    cfg_free(c);
    if (rc != 0) printf("    isolation = %s: %s\n", isolations[m], err);
  }
  for (int m = 1; m < 3; m++) {
    if (m == 2 && !can_confine) {
      printf("  (this system cannot confine a process: isolation = confined is not tested)\n");
      continue;
    }
    same = by_mode[0].n == 6 && by_mode[m].n == 6;
    for (size_t i = 0; same && i < 6; i++)
      same = !strcmp(by_mode[0].runs[i].trace_hash, by_mode[m].runs[i].trace_hash) && by_mode[0].runs[i].events == by_mode[m].runs[i].events &&
             by_mode[0].runs[i].compliant == by_mode[m].runs[i].compliant && by_mode[0].metrics[i].v[M_COMMIT_LAST] == by_mode[m].metrics[i].v[M_COMMIT_LAST];
    T_CHECK(m == 1 ? "a scenario with a node that crashes and held senders: isolation = process gives the records of isolation = none"
                   : "... and so does isolation = confined",
            same);
  }
  for (int m = 0; m < 3; m++) scenario_result_free(&by_mode[m]);

  snprintf(out, sizeof out, "%s/isolated-panic", base);
  c = table("protocol_c", "toy", "asks_int_max", "666001", "runs", "5", "jobs", "2", "until_ci", "0", "isolation", "process", "out", out, NULL);
  T_CHECK("a protocol that panics in every execution: five records", runner_run_scenario(c, true, &a, err, sizeof err) == 0 && a.n == 5);
  cfg_free(c);
  all_failed = true, ids = true;
  bool kept = true;
  for (size_t i = 0; i < a.n; i++) {
    all_failed = all_failed && !a.runs[i].completed && !strcmp(a.runs[i].reason, "protocol_failure") && a.runs[i].compliant == 0 &&
                 strstr(a.runs[i].detail, "the protocol code of node 0 aborted") != NULL && strstr(a.runs[i].detail, "PANIC") != NULL;
    ids = ids && a.runs[i].run_id == (int)i;
    kept = kept && a.runs[i].events > 0 && a.runs[i].t_end > 0 && strlen(a.runs[i].trace_hash) == 32;
  }
  T_CHECK("each is a protocol failure that names the node and quotes its panic; none is dropped", all_failed && ids);
  T_CHECK("the engine outlived the node: the record holds the execution up to the failure", kept);
  scenario_result_free(&a);
  snprintf(out, sizeof out, "%s/isolated-hang", base);
  c = table("protocol_c", "toy", "asks_int_max", "666002", "call_budget", "20ms", "runs", "2", "jobs", "2", "until_ci", "0", "isolation", "process", "out", out, NULL);
  T_CHECK("a handler that never returns", runner_run_scenario(c, true, &a, err, sizeof err) == 0 && a.n == 2);
  cfg_free(c);
  T_CHECK("is stopped in its host and reported as a call-budget failure of its node",
          !strcmp(a.runs[0].reason, "protocol_failure") && strstr(a.runs[0].detail, "call_budget: a handler call of node 0 did not return") != NULL &&
              !strcmp(a.runs[1].reason, "protocol_failure"));
  scenario_result_free(&a);
  T_SECTION("runner: errors of the run are errors, not results");
  c = table("protocol_c", "/nonexistent/package", "out", out, NULL);
  T_CHECK("a protocol that is no package", runner_run_scenario(c, true, NULL, err, sizeof err) == -1 && strstr(err, "protocol_c") != NULL);
  cfg_free(c);
  c = table("protocol_c", "toy", "f", "0", "out", out, NULL);
  T_CHECK("an invalid committee", runner_run_scenario(c, true, NULL, err, sizeof err) == -1 && strstr(err, "f: must be between 1 and") != NULL);
  cfg_free(c);

  T_SECTION("runner: stopping rule");
  snprintf(out, sizeof out, "%s/ci", base);
  /* a random half of the senders is held back in every execution, so the latency varies */
  c = table("protocol_c", "toy", "runs", "4", "max_runs", "37", "until_ci", "0.000001", "hold", "senders=50%,parity=odd,delay=30ms", "jobs", "2", "out", out, NULL);
  T_CHECK("an unreachable CI target runs up to max_runs", runner_run_scenario(c, true, &a, err, sizeof err) == 0 && a.n == 37);
  cfg_free(c);
  bool consecutive = true;
  for (size_t i = 0; i < a.n; i++) consecutive = consecutive && a.runs[i].run_id == (int)i;
  T_CHECK("the added executions continue the numbering", consecutive);
  scenario_result_free(&a);
  c = table("protocol_c", "toy", "runs", "4", "max_runs", "37", "until_ci", "0.05", "jobs", "2", "out", out, NULL);
  T_CHECK("identical executions meet any target at once", runner_run_scenario(c, true, &a, err, sizeof err) == 0 && a.n == 4);
  cfg_free(c);
  scenario_result_free(&a);
  c = table("protocol_c", "toy", "seeds", "7,2", "until_ci", "0.000001", "hold", "senders=50%,parity=odd,delay=30ms", "out", out, NULL);
  T_CHECK("explicit execution numbers switch the rule off", runner_run_scenario(c, true, &a, err, sizeof err) == 0 && a.n == 2 && a.runs[0].run_id == 2 && a.runs[1].run_id == 7);
  cfg_free(c);
  scenario_result_free(&a);

  T_SECTION("runner: sweep, replay, experiment");
  char *file = path_join(base, "sweep.cfg");
  snprintf(out, sizeof out, "protocol_c = toy\nruns = 2\nuntil_ci = 0\nf = {1, 2}\ndelta = {10ms, 20ms}\nout = %s/sweep\n", base);
  file_write(file, out);
  T_CHECK("a sweep of two lists runs", runner_run_sweep(file, NULL, 0, true, err, sizeof err) == 0);
  snprintf(out, sizeof out, "%s/sweep", base);
  T_CHECK("one directory per combination", exists(out, "f=1;delta=10ms/runs.jsonl") && exists(out, "f=2;delta=20ms/summary.csv") && exists(out, "f=1;delta=20ms/scenario.cfg"));
  T_CHECK_INT("the sweep's summary: a header and 4 combinations of 4 metrics", lines_of(out, "summary.csv"), 17);
  char *sp = path_join(out, "summary.csv"), *st = file_read(sp, NULL);
  T_CHECK("its rows start with the swept values", st && str_starts(st, "f,delta,label,metric,") && strstr(st, "\n2,20ms,f=2;delta=20ms,commit_last,2,2/2,0.08") != NULL);
  free(st);
  free(sp);
  struct cfg_pair ov[1] = {{(char *)"delta", (char *)"30ms"}};
  snprintf(out, sizeof out, "protocol_c = toy\nruns = 1\nuntil_ci = 0\nf = {1, 2}\ndelta = {10ms, 20ms}\nout = %s/sweep2\n", base);
  file_write(file, out);
  T_CHECK("an override takes a key out of the sweep", runner_run_sweep(file, ov, 1, true, err, sizeof err) == 0);
  snprintf(out, sizeof out, "%s/sweep2", base);
  T_CHECK("two combinations are left", exists(out, "f=1/runs.jsonl") && exists(out, "f=2/runs.jsonl") && lines_of(out, "summary.csv") == 9);
  free(file);

  snprintf(out, sizeof out, "%s/jobs1", base);
  T_CHECK("replay of execution 4 of a finished scenario", runner_replay(out, "4", NULL, 0, true, err, sizeof err) == 0);
  snprintf(out, sizeof out, "%s/jobs1/replay-4", base);
  T_CHECK("it writes a trace next to its results", exists(out, "trace-4.jsonl") && lines_of(out, "runs.jsonl") == 1 && lines_of(out, "trace-4.jsonl") > 500);
  snprintf(out, sizeof out, "%s/jobs1", base);
  c = table("protocol_c", "toy", "seeds", "4", "until_ci", "0", "hold", "senders=50%,parity=odd,delay=20ms", "out", out, NULL);
  runner_run_scenario(c, true, &a, err, sizeof err);
  cfg_free(c);
  char *rp = path_join(out, "replay-4/runs.jsonl"), *rt = file_read(rp, NULL);
  T_CHECK("the replayed execution has the trace hash of the original", rt && a.n == 1 && strstr(rt, a.runs[0].trace_hash) != NULL);
  free(rt);
  free(rp);
  scenario_result_free(&a);
  T_CHECK("replay of a directory that is no scenario", runner_replay(base, "0", NULL, 0, true, err, sizeof err) == -1);

  char *exp = path_join(base, "exp1"), *pc = path_join(base, "exp1/protocols.cfg"), *s1c = path_join(base, "exp1/a.cfg"), *s2c = path_join(base, "exp1/b.cfg"),
       *results = path_join(base, "results");
  mkdir(exp, 0755);
  file_write(pc, "# the protocols\ntoy\n");
  file_write(s1c, "runs = 2\nuntil_ci = 0\n");
  file_write(s2c, "runs = 1\nuntil_ci = 0\nf = {1, 2}\n");
  T_CHECK("an experiment: one protocol, two scenario files", runner_experiment(exp, results, NULL, 0, true, err, sizeof err) == 0);
  T_CHECK("results are filed by experiment, protocol and scenario",
          exists(results, "exp1/toy/a/scenario/runs.jsonl") && exists(results, "exp1/toy/b/f=1/runs.jsonl") && exists(results, "exp1/toy/b/f=2/runs.jsonl") &&
              exists(results, "exp1/summary.csv") && exists(results, "exp1/summary.txt"));
  T_CHECK_INT("the experiment's table: a header and 3 scenarios of 4 metrics", lines_of(results, "exp1/summary.csv"), 13);
  file_write(pc, "nosuchprotocol\n");
  T_CHECK("an unknown protocol is refused before anything runs", runner_experiment(exp, results, NULL, 0, true, err, sizeof err) == -1 && strstr(err, "nosuchprotocol") != NULL);
  T_CHECK("a directory without protocols.cfg is no experiment", runner_experiment(base, results, NULL, 0, true, err, sizeof err) == -1);
  free(exp);
  free(pc);
  free(s1c);
  free(s2c);
  free(results);
  return T_DONE();
}
