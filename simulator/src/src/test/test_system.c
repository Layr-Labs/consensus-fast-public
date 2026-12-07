/* The full test of the simulator, through its command line, with the toy protocol (no Lean toolchain
 * needed): configuration files and overrides, one scenario from the configuration to the result
 * files, the lock-step oracle, determinism across invocations and numbers of workers, fault
 * behaviours, the trace and its independent check (scripts/check_trace.py), replay, sweeps,
 * experiments, protocol failures, and the reporting scripts.
 *
 * Run from the repository root (`make test-system`): the test calls $SIM_BIN (default build/sim) and
 * the scripts under scripts/. */
#include <sys/stat.h>
#include <sys/wait.h>

#include "common/test_util.h"
#include "common/util.h"

static const char *sim;
static const char *base;

/* Runs a command line built with printf; output goes to <base>/last.out. Returns the exit status. */
static int run(const char *fmt, ...) __attribute__((format(printf, 1, 2)));
static int run(const char *fmt, ...) {
  char cmd[4096], full[4400];
  va_list ap;
  va_start(ap, fmt);
  vsnprintf(cmd, sizeof cmd, fmt, ap);
  va_end(ap);
  snprintf(full, sizeof full, "{ %s ; } > '%s/last.out' 2>&1", cmd, base);
  int status = system(full);
  return WIFEXITED(status) ? WEXITSTATUS(status) : 1000;
}

static char *slurp(const char *fmt, ...) __attribute__((format(printf, 1, 2)));
static char *slurp(const char *fmt, ...) {
  char path[2048];
  va_list ap;
  va_start(ap, fmt);
  vsnprintf(path, sizeof path, fmt, ap);
  va_end(ap);
  char *text = file_read(path, NULL);
  return text ? text : xstrdup("");
}

static bool has(const char *text, const char *needle) { return strstr(text, needle) != NULL; }

static size_t count(const char *text, const char *needle) {
  size_t n = 0;
  for (const char *p = text; (p = strstr(p, needle)); p += strlen(needle)) n++;
  return n;
}

/* The values of "trace_hash" in a runs.jsonl text, concatenated. */
static char *hashes(const char *jsonl) {
  struct strbuf b = {0};
  strbuf_addn(&b, "", 0);
  for (const char *p = jsonl; (p = strstr(p, "\"trace_hash\":\"")); p += 14) strbuf_addn(&b, p + 14, 32);
  return b.s;
}

/* Field `col` (0-based) of the first line of a CSV text that starts with `prefix`. */
static const char *csv_field(const char *text, const char *prefix, int col) {
  static char cell[128];
  cell[0] = 0;
  for (const char *line = text; line && *line; line = strchr(line, '\n') ? strchr(line, '\n') + 1 : NULL) {
    if (strncmp(line, prefix, strlen(prefix)) != 0) continue;
    const char *p = line;
    for (int k = 0; k < col && p; k++) p = strchr(p, ',') ? strchr(p, ',') + 1 : NULL;
    if (!p) return cell;
    size_t len = strcspn(p, ",\n");
    if (len >= sizeof cell) len = sizeof cell - 1;
    memcpy(cell, p, len);
    cell[len] = 0;
    return cell;
  }
  return cell;
}

int main(void) {
  sim = getenv("SIM_BIN");
  if (!sim || !*sim) sim = "build/sim";
  base = t_temp_dir("simc-system");
  char *t, *u;

  T_SECTION("command line");
  T_CHECK_INT("help", run("%s help", sim), 0);
  t = slurp("%s/last.out", base);
  T_CHECK("... lists the commands", has(t, "sim run") && has(t, "sim sweep") && has(t, "sim replay") && has(t, "sim experiment") && has(t, "sim build"));
  free(t);
  T_CHECK_INT("no argument prints the usage and fails", run("%s", sim), 2);
  T_CHECK_INT("an unknown command", run("%s frobnicate", sim), 2);
  T_CHECK_INT("params", run("%s params", sim), 0);
  t = slurp("%s/last.out", base);
  T_CHECK("... lists every component's keys with defaults", has(t, "protocol_c") && has(t, "poll_period") && has(t, "asks_deal_rounds") && has(t, "byzantine") &&
                                                               has(t, "trace_split") && has(t, "fifo_links") && has(t, "[50ms]"));
  T_CHECK("... the sizes of the committee follow from the fault bound, with the default 1", has(t, "--f                 [1]") && !has(t, "--n ") && !has(t, "--quorum ") && !has(t, "--weak_quorum"));
  T_CHECK("... there is no key for start times or valid votes", !has(t, "start_skew") && !has(t, "valid_votes") && !has(t, "vote_delay"));
  T_CHECK("... a datagram has a header of 5 bytes and a packet one of 66", has(t, "--header            [5]") && has(t, "--packet_header     [66]"));
  free(t);
  T_CHECK_INT("an unknown key is an error", run("%s run --protocol_c toy --no_such_key 1", sim), 1);
  t = slurp("%s/last.out", base);
  T_CHECK("... that names the key", has(t, "error:") && has(t, "no_such_key"));
  free(t);
  /* what is fixed cannot be configured: not on the command line, not in a file */
  static const char *const fixed[] = {"n", "quorum", "weak_quorum", "start_skew", "valid_votes", "vote_delay"};
  int refused = 0, named = 0;
  for (size_t k = 0; k < sizeof fixed / sizeof fixed[0]; k++) {
    refused += run("%s run --protocol_c toy --%s 1 --out '%s/x'", sim, fixed[k], base) == 1;
    t = slurp("%s/last.out", base);
    char want[64];
    snprintf(want, sizeof want, "unknown key \"%s\"", fixed[k]);
    named += has(t, want);
    free(t);
  }
  T_CHECK_INT("the number of nodes, the quorum sizes, a start skew and vote options are no keys: all six are refused", refused, 6);
  T_CHECK_INT("... each with a message that names it as an unknown key", named, 6);
  char fixed_cfg[1024];
  snprintf(fixed_cfg, sizeof fixed_cfg, "%s/fixed.cfg", base);
  file_write(fixed_cfg, "protocol_c = toy\nruns = 1\nvote_delay = 0\n");
  T_CHECK_INT("... and in a configuration file", run("%s run --config '%s' --out '%s/x'", sim, fixed_cfg, base), 1);
  t = slurp("%s/last.out", base);
  T_CHECK("... with the file and the line", has(t, "fixed.cfg:3: unknown key \"vote_delay\""));
  free(t);
  T_CHECK_INT("a bad value is an error", run("%s run --protocol_c toy --delta 50parsecs --out '%s/x'", sim, base), 1);
  T_CHECK_INT("a protocol that is no package is an error", run("%s run --protocol_c /nonexistent --out '%s/x'", sim, base), 1);

  T_SECTION("one scenario, from a configuration file to the result files");
  char cfg[1024];
  snprintf(cfg, sizeof cfg, "%s/lock.cfg", base);
  file_write(cfg, "# lock-step: nothing costs anything but the propagation delay\n"
                  "protocol_c = toy\nruns = 3\nuntil_ci = 0\njobs = 2\n"
                  "delta = 50ms\nbw_up = 0\nbw_down = 0\ncost = zero\nheader = 0\npacket_header = 0\n");
  T_CHECK_INT("sim run --config", run("%s run --config '%s' --out '%s/lock'", sim, cfg, base), 0);
  t = slurp("%s/lock/summary.csv", base);
  T_CHECK_STR("lock-step oracle: the toy protocol commits at 4 delta = 0.2 s", csv_field(t, "n=4,commit_last,", 4), "0.200000");
  T_CHECK_STR("... in all three executions, which all completed", csv_field(t, "n=4,commit_last,", 3), "3/3");
  T_CHECK_STR("... first and last node alike", csv_field(t, "n=4,commit_first,", 4), "0.200000");
  free(t);
  t = slurp("%s/lock/scenario.cfg", base);
  T_CHECK("scenario.cfg records every effective parameter", has(t, "protocol_c") && has(t, "= toy") && has(t, "cost") && has(t, "= zero") && has(t, "asks_deal_rounds"));
  free(t);
  t = slurp("%s/lock/compliance.csv", base);
  T_CHECK("compliance.csv: one compliant row per execution", count(t, ",true,done,true,true,true,true,ok,") == 3);
  free(t);
  t = slurp("%s/lock/fairness.csv", base);
  T_CHECK("fairness.csv: the realized constants (big step = delta, small step = poll period)", count(t, ",0.050000,0.005000,") == 3);
  free(t);
  t = slurp("%s/lock/summary.txt", base);
  T_CHECK("summary.txt names the scenario and marks the headline metric", has(t, "scenario n=4: 3 executions, 3 completed") && has(t, "commit_last") && has(t, " *"));
  free(t);
  T_CHECK_INT("runs.jsonl is valid JSON, one object per execution",
              run("python3 -c \"import json,sys; rows=[json.loads(l) for l in open(sys.argv[1])]; assert len(rows)==3 and all(r['compliant'] for r in rows) "
                  "and rows[2]['run']==2 and rows[0]['metrics']['commit_last']==0.2 and len(rows[0]['nodes'])==4\" '%s/lock/runs.jsonl'",
                  base),
              0);
  /* a toy node broadcasts one payload of 513 bytes; a secret-sharing datagram has 64 bytes */
  T_CHECK_INT("in every record a node proposes at time 0 and sends exactly its payload bytes: three copies of 513 bytes and 64 bytes per secret-sharing datagram",
              run("python3 -c \"import json,sys; rows=[json.loads(l) for l in open(sys.argv[1])]; ns=[x for r in rows for x in r['nodes']]; "
                  "assert len(ns)==12 and all(r['t1']==0 for r in rows) and all(x['proposed']==0 for x in ns), rows[0]['t1']; "
                  "assert all(x['payloads']==1 and x['payload_bytes']==513 and x['dg_sent']['protocol']==3 and x['bytes_sent']['protocol']==1539 for x in ns), ns[0]; "
                  "assert all(x['bytes_sent']['asks_share']==64*x['dg_sent']['asks_share']>0 and x['bytes_sent']['asks_recon']==64*x['dg_sent']['asks_recon']>0 for x in ns), ns[0]; "
                  "assert all(x['bytes_recv']['protocol']==1539 and x['bytes_recv']['asks_share']==64*x['dg_recv']['asks_share'] for x in ns), ns[0]\" '%s/lock/runs.jsonl'",
                  base),
              0);
  T_CHECK_INT("a later --key value wins over the file", run("%s run --config '%s' --delta 10ms --runs 1 --out '%s/lock10'", sim, cfg, base), 0);
  t = slurp("%s/lock10/summary.csv", base);
  T_CHECK_STR("... 4 delta is now 40 ms", csv_field(t, "n=4,commit_last,", 4), "0.040000");
  free(t);

  T_SECTION("determinism");
  /* a random half of the senders is held back in every execution, so the executions differ */
  T_CHECK_INT("a scenario with randomly held senders, 6 executions, 1 worker",
              run("%s run --protocol_c toy --runs 6 --until_ci 0 --hold 'senders=50%%,parity=odd,delay=30ms' --jobs 1 --out '%s/det1'", sim, base), 0);
  T_CHECK_INT("the same with 4 workers",
              run("%s run --protocol_c toy --runs 6 --until_ci 0 --hold 'senders=50%%,parity=odd,delay=30ms' --jobs 4 --out '%s/det4'", sim, base), 0);
  t = slurp("%s/det1/runs.jsonl", base);
  u = slurp("%s/det4/runs.jsonl", base);
  char *h1 = hashes(t), *h4 = hashes(u);
  T_CHECK("same configuration and seed: the same trace hashes, whatever the number of workers", strlen(h1) == 6 * 32 && !strcmp(h1, h4));
  T_CHECK("the executions of a scenario differ from each other", strncmp(h1, h1 + 32, 32) != 0);
  free(u);
  T_CHECK_INT("another master seed",
              run("%s run --protocol_c toy --runs 6 --until_ci 0 --hold 'senders=50%%,parity=odd,delay=30ms' --seed 2 --out '%s/det-seed2'", sim, base), 0);
  u = slurp("%s/det-seed2/runs.jsonl", base);
  char *h2 = hashes(u);
  T_CHECK("... gives other executions", strcmp(h1, h2) != 0);
  free(t);
  free(u);
  free(h4);
  free(h2);

  T_SECTION("trace, its independent check, replay");
  T_CHECK_INT("replay of execution 3 with a trace", run("%s replay --out '%s/det1' --seeds 3", sim, base), 0);
  t = slurp("%s/det1/replay-3/runs.jsonl", base);
  char *hr = hashes(t);
  T_CHECK("the replay reproduces the execution: same trace hash", strlen(hr) == 32 && !strncmp(hr, h1 + 3 * 32, 32));
  free(t);
  free(hr);
  free(h1);
  t = slurp("%s/det1/replay-3/trace-3.jsonl", base);
  T_CHECK("the trace has one JSON object per event", count(t, "\n") > 500 && has(t, "\"ev\":\"committed\"") && has(t, "\"ev\":\"sent\"") && has(t, "\"ev\":\"func_reveal\""));
  free(t);
  T_CHECK_INT("scripts/check_trace.py re-derives the invariants without simulator code", run("python3 scripts/check_trace.py '%s/det1/replay-3/trace-3.jsonl'", base), 0);
  T_CHECK_INT("in the trace every node is given its proposal and the four valid votes at time 0, and a datagram has its payload, its 5 bytes and, when it starts a packet, 66 more",
              run("python3 -c \"import json,sys; ev=[json.loads(l) for l in open(sys.argv[1])]; a=[e for e in ev if e['ev']=='assigned']; "
                  "assert len(a)==20 and all(e['t']==0 for e in a), a; "
                  "assert sorted((e['node'],e['class']) for e in a)==sorted([(i,'propose') for i in range(4)]+[(i,'valid_vote') for i in range(4)]*4), a; "
                  "em={(e['node'],e['id']):e['size'] for e in ev if e['ev']=='emitted'}; s=[e for e in ev if e['ev']=='sent' and e['class']=='protocol']; "
                  "assert s and all(e['size']-em[(e['node'],e['id'])] in (5, 71) for e in s) and any(e['size']-em[(e['node'],e['id'])]==71 for e in s); "
                  "f=[e for e in ev if e['ev']=='sent' and e['class']!='protocol']; assert f and all(e['size'] in (69, 135) for e in f) and any(e['size']==69 for e in f), f[:3]\" "
                  "'%s/det1/replay-3/trace-3.jsonl'",
                  base),
              0);
  T_CHECK_INT("a text trace, split per node",
              run("%s run --protocol_c toy --runs 1 --until_ci 0 --trace true --trace_format text --trace_split true --out '%s/text'", sim, base), 0);
  t = slurp("%s/text/trace-0.txt", base);
  u = slurp("%s/text/trace-0-node-2.txt", base);
  T_CHECK("... one line per event, and node 2's own file", has(t, "t=0.000000 node=0 ") && count(t, "\n") > 500 && count(u, "\n") > 100 && !has(u, " node=1 "));
  free(t);
  free(u);
  /* a corrupted trace must be caught by the checker */
  T_CHECK_INT("the checker rejects a trace with a delivery that was never sent",
              run("sed '0,/\"ev\":\"delivered\"/{/\"ev\":\"delivered\"/s/\"id\":[0-9]*/\"id\":999999/}' '%s/det1/replay-3/trace-3.jsonl' > '%s/bad.jsonl'; "
                  "python3 scripts/check_trace.py '%s/bad.jsonl'",
                  base, base, base),
              1);
  /* a datagram with fewer bytes than its payload */
  T_CHECK_INT("the checker rejects a trace in which a datagram is shorter than its payload",
              run("python3 -c \"import json,sys; rows=[json.loads(l) for l in open(sys.argv[1])]; "
                  "e=next(r for r in rows if r['ev']=='sent' and r['class']=='protocol'); e['size']-=100; "
                  "open(sys.argv[2],'w').write(''.join(json.dumps(r)+chr(10) for r in rows))\" '%s/det1/replay-3/trace-3.jsonl' '%s/bad-size.jsonl'; "
                  "python3 scripts/check_trace.py '%s/bad-size.jsonl' > '%s/bad-size.out'; test $? -eq 1 && grep -q 'bytes on the wire, fewer than the' '%s/bad-size.out'",
                  base, base, base, base, base),
              0);
  /* an input that comes later than time 0, as a start offset or a vote delay would make it */
  T_CHECK_INT("the checker rejects a trace in which an input is not given at time 0",
              run("python3 -c \"import json,sys; rows=[json.loads(l) for l in open(sys.argv[1])]; "
                  "k=max(i for i,r in enumerate(rows) if r['ev']=='assigned'); e=rows.pop(k); e['t']=rows[-1]['t']; rows.append(e); "
                  "open(sys.argv[2],'w').write(''.join(json.dumps(r)+chr(10) for r in rows))\" '%s/det1/replay-3/trace-3.jsonl' '%s/bad-input.jsonl'; "
                  "python3 scripts/check_trace.py '%s/bad-input.jsonl' > '%s/bad-input.out'; test $? -eq 1 && grep -q 'every input is given at time 0' '%s/bad-input.out'",
                  base, base, base, base, base),
              0);

  T_SECTION("faults");
  T_CHECK_INT("crash: one node never starts (the toy protocol needs all of them)",
              run("%s run --protocol_c toy --runs 4 --until_ci 0 --byzantine crash --t_max 1s --out '%s/crash'", sim, base), 0);
  t = slurp("%s/crash/compliance.csv", base);
  T_CHECK("every execution is reported as unfinished at t_max, none is dropped", count(t, ",crash,false,t_max,") == 4 && count(t, "not completed: t_max") == 4);
  free(t);
  t = slurp("%s/crash/summary.txt", base);
  T_CHECK("the summary says so and has no latency", has(t, "4 executions, 0 completed") && has(t, "UNFINISHED") && has(t, "NOT COMPLIANT: 4 of 4"));
  free(t);
  t = slurp("%s/crash/summary.csv", base);
  T_CHECK_STR("no value enters the aggregates", csv_field(t, "n=4,commit_last,", 2), "0");
  free(t);
  T_CHECK_INT("behaviours drawn per execution, with garbage and a memory cap",
              run("%s run --protocol_c toy --runs 12 --until_ci 0 --byzantine 'none|crash|withhold|split_brain' --garbage_bytes 64 --garbage_period 10ms "
                  "--memory_cap 1000 --t_max 500ms --jobs 3 --out '%s/mix'",
                  sim, base),
              0);
  t = slurp("%s/mix/compliance.csv", base);
  T_CHECK("all four behaviours were drawn", has(t, ",none,") && has(t, ",crash,") && has(t, ",withhold,") && has(t, ",split_brain,"));
  /* the toy protocol needs a message from every node: it cannot finish when one is silent */
  T_CHECK("the honest executions complete, those with a silent node cannot (toy)", count(t, ",none,true,done,") >= 1 && !has(t, ",crash,true,") && !has(t, ",withhold,true,"));
  T_CHECK("the ledger reports the nodes above the memory cap", has(t, "0|1|2|3"));
  free(t);
  t = slurp("%s/mix/summary.csv", base);
  T_CHECK("the summary has a group per behaviour", has(t, "n=4;behaviour=none,commit_last,") && has(t, "n=4;behaviour=split_brain,commit_last,") &&
                                                       has(t, "n=4;behaviour=crash,commit_last,0,") && has(t, "n=4;behaviour=withhold,commit_last,0,"));
  free(t);

  T_SECTION("private votes");
  /* four nodes: a node handles its 4 + 25 valid votes of time 0, one step of c_msg = 40 us each, and
   * then its proposal; the 3 * 25 votes of the spread reach it at 100 ms, before the toy protocol ends */
  T_CHECK_INT("25 private votes that spread at 100 ms, random inputs, 3 executions, 1 worker",
              run("%s run --protocol_c toy --runs 3 --until_ci 0 --inputs random --private_votes 25 --private_spread 100ms --jobs 1 --out '%s/priv1'", sim,
                  base),
              0);
  t = slurp("%s/priv1/runs.jsonl", base);
  T_CHECK("the executions complete, with agreement and external validity",
          count(t, "\"completed\":true") == 3 && count(t, "\"agreement\":true") == 3 && count(t, "\"external_validity\":true") == 3);
  T_CHECK("a node proposes after the 29 steps of its votes of time 0", count(t, "\"proposed\":1160000") == 12);
  T_CHECK("and has handled the votes of the spread when it commits: 29 + 1 + 75 input steps", count(t, "\"input\":105") == 12);
  T_CHECK_INT("the same with 3 workers",
              run("%s run --protocol_c toy --runs 3 --until_ci 0 --inputs random --private_votes 25 --private_spread 100ms --jobs 3 --out '%s/priv3'", sim,
                  base),
              0);
  u = slurp("%s/priv3/runs.jsonl", base);
  char *hp1 = hashes(t), *hp3 = hashes(u);
  T_CHECK("private votes are drawn from the seed: the same trace hashes, whatever the number of workers", strlen(hp1) == 3 * 32 && !strcmp(hp1, hp3));
  T_CHECK("and differ from one execution to the next", strncmp(hp1, hp1 + 32, 32) != 0);
  free(t);
  free(u);
  free(hp1);
  free(hp3);
  T_CHECK_INT("a trace with private votes", run("%s replay --out '%s/priv1' --seeds 1", sim, base), 0);
  T_CHECK_INT("scripts/check_trace.py accepts it: every vote is handled no earlier than it is given",
              run("python3 scripts/check_trace.py '%s/priv1/replay-1/trace-1.jsonl'", base), 0);
  /* a vote of the spread that a node handles before the spread */
  T_CHECK_INT("the checker rejects a trace in which a node handles a private vote of another node before the spread",
              run("python3 -c \"import json,sys; rows=[json.loads(l) for l in open(sys.argv[1])]; "
                  "e=next(r for r in rows if r['ev']=='valid_vote' and r['t']>=100000000); k=rows.index(e); rows.pop(k); e['t']=0; "
                  "i=max(j for j,r in enumerate(rows) if r['t']==0); rows.insert(i+1,e); "
                  "open(sys.argv[2],'w').write(''.join(json.dumps(r)+chr(10) for r in rows))\" '%s/priv1/replay-1/trace-1.jsonl' '%s/bad-spread.jsonl'; "
                  "python3 scripts/check_trace.py '%s/bad-spread.jsonl' > '%s/bad-spread.out'; test $? -eq 1 && grep -q 'was not assigned to it by then' '%s/bad-spread.out'",
                  base, base, base, base, base),
              0);
  T_CHECK_INT("the default spread, at 10 s, comes after the end of these executions",
              run("%s run --protocol_c toy --runs 2 --until_ci 0 --private_votes 25 --out '%s/priv-late'", sim, base), 0);
  t = slurp("%s/priv-late/runs.jsonl", base);
  T_CHECK("which then complete without it: 29 + 1 input steps", count(t, "\"completed\":true") == 2 && count(t, "\"input\":30") == 8);
  free(t);
  T_CHECK("private votes with inputs below 8 bytes are a configuration error",
          run("%s run --protocol_c toy --runs 1 --private_votes 3 --input_size 4 --out '%s/priv-bad'", sim, base) != 0);
  t = slurp("%s/last.out", base);
  T_CHECK("the message names the key and the size", has(t, "private_votes") && has(t, "input_size of at least 8 bytes"));
  free(t);

  T_SECTION("the spread of the inputs");
  /* four nodes: at time 0 a node handles its proposal and the valid vote for its own input; the votes
   * for the three other inputs reach it at 50 ms, before the toy protocol ends */
  T_CHECK_INT("inputs that spread at 50 ms, random inputs, 3 executions",
              run("%s run --protocol_c toy --runs 3 --until_ci 0 --inputs random --input_spread 50ms --jobs 1 --out '%s/spread1'", sim, base), 0);
  t = slurp("%s/spread1/runs.jsonl", base);
  T_CHECK("the executions complete, with agreement and external validity",
          count(t, "\"completed\":true") == 3 && count(t, "\"agreement\":true") == 3 && count(t, "\"external_validity\":true") == 3);
  T_CHECK("a node proposes at time 0 and handles 1 + 1 + 3 inputs, as many as without the spread",
          count(t, "\"proposed\":0,\"commit\"") == 12 && count(t, "\"input\":5") == 12);
  free(t);
  T_CHECK_INT("a trace with the spread", run("%s replay --out '%s/spread1' --seeds 1", sim, base), 0);
  T_CHECK_INT("scripts/check_trace.py accepts it", run("python3 scripts/check_trace.py '%s/spread1/replay-1/trace-1.jsonl'", base), 0);
  T_CHECK_INT("in the trace a node handles the valid vote for its own input before 50 ms and the three others no earlier than 50 ms",
              run("python3 -c \"import json,sys; v=[r for r in map(json.loads, open(sys.argv[1])) if r['ev']=='valid_vote']; "
                  "sys.exit(0 if len(v)==16 and all((r['peer']==r['node'])==(r['t']<50000000) for r in v) else 1)\" "
                  "'%s/spread1/replay-1/trace-1.jsonl'",
                  base),
              0);
  T_CHECK_INT("the checker rejects a trace in which a node handles the vote for another node's input before the spread",
              run("python3 -c \"import json,sys; rows=[json.loads(l) for l in open(sys.argv[1])]; "
                  "e=next(r for r in rows if r['ev']=='valid_vote' and r['t']>=50000000); k=rows.index(e); rows.pop(k); e['t']=0; "
                  "i=max(j for j,r in enumerate(rows) if r['t']==0); rows.insert(i+1,e); "
                  "open(sys.argv[2],'w').write(''.join(json.dumps(r)+chr(10) for r in rows))\" '%s/spread1/replay-1/trace-1.jsonl' '%s/bad-input-spread.jsonl'; "
                  "python3 scripts/check_trace.py '%s/bad-input-spread.jsonl' > '%s/bad-input-spread.out'; test $? -eq 1 && grep -q 'was not assigned to it by then' "
                  "'%s/bad-input-spread.out'",
                  base, base, base, base, base),
              0);
  T_CHECK_INT("the same with 25 private votes that spread at 100 ms, 3 workers",
              run("%s run --protocol_c toy --runs 3 --until_ci 0 --inputs random --private_votes 25 --private_spread 100ms --input_spread 50ms --jobs 3 "
                  "--out '%s/spread-priv'",
                  sim, base),
              0);
  t = slurp("%s/spread-priv/runs.jsonl", base);
  T_CHECK("the executions complete, with agreement and external validity",
          count(t, "\"completed\":true") == 3 && count(t, "\"agreement\":true") == 3 && count(t, "\"external_validity\":true") == 3);
  T_CHECK("a node proposes after the one step of the vote for its own input, and handles the 105 inputs of the run without the spread of the inputs",
          count(t, "\"proposed\":40000,\"commit\"") == 12 && count(t, "\"input\":105") == 12);
  free(t);
  T_CHECK_INT("a trace of it", run("%s replay --out '%s/spread-priv' --seeds 1", sim, base), 0);
  T_CHECK_INT("at 50 ms a node receives the 3 other inputs and its 25 private votes; nothing but its own input before",
              run("python3 scripts/check_trace.py '%s/spread-priv/replay-1/trace-1.jsonl' && python3 -c \"import json,sys; "
                  "a=[r for r in map(json.loads, open(sys.argv[1])) if r['ev']=='assigned' and r['class']=='valid_vote']; "
                  "t0=lambda n: sorted(r['t0'] for r in a if r['node']==n); "
                  "sys.exit(0 if all(t0(n)==[0]+[50000000]*28+[100000000]*75 for n in range(4)) else 1)\" '%s/spread-priv/replay-1/trace-1.jsonl'",
                  base, base),
              0);
  T_CHECK("inputs that spread later than the private votes are a configuration error",
          run("%s run --protocol_c toy --runs 1 --private_votes 3 --input_spread 11s --out '%s/spread-bad'", sim, base) != 0);
  t = slurp("%s/last.out", base);
  T_CHECK("the message names the two keys", has(t, "input_spread") && has(t, "must not be later than private_spread"));
  free(t);

  T_SECTION("protocol failures are results");
  T_CHECK_INT("a protocol that panics", run("%s run --protocol_c toy --asks_int_max 666001 --runs 3 --until_ci 0 --jobs 2 --out '%s/panic'", sim, base), 0);
  t = slurp("%s/panic/compliance.csv", base);
  T_CHECK("three executions, three protocol failures with the reason", count(t, ",false,protocol_failure,") == 3 && count(t, "protocol failure: ") == 3);
  free(t);
  T_CHECK_INT("a protocol that sends an oversized payload", run("%s run --protocol_c toy --asks_int_max 666004 --runs 1 --until_ci 0 --out '%s/big'", sim, base), 0);
  t = slurp("%s/big/runs.jsonl", base);
  T_CHECK("... is a protocol failure naming max_payload", has(t, "\"reason\":\"protocol_failure\"") && has(t, "max_payload"));
  free(t);
  T_CHECK_INT("... unless the profile allows it", run("%s run --protocol_c toy --asks_int_max 666004 --max_payload 4MiB --runs 1 --until_ci 0 --out '%s/big2'", sim, base), 0);
  t = slurp("%s/big2/compliance.csv", base);
  T_CHECK("then the execution is compliant", has(t, ",true,done,true,true,true,true,ok,"));
  free(t);
  T_CHECK_INT("nodes that return different values", run("%s run --protocol_c toy --asks_int_max 666005 --runs 1 --until_ci 0 --out '%s/split'", sim, base), 0);
  t = slurp("%s/split/summary.txt", base);
  T_CHECK("the safety violation is flagged", has(t, "SAFETY VIOLATION in runs: 0") && has(t, "agreement violated"));
  free(t);

  T_SECTION("the protocol code outside the engine's process");
  T_CHECK_INT("the scenario of the determinism test with a process per node",
              run("%s run --protocol_c toy --runs 6 --until_ci 0 --hold 'senders=50%%,parity=odd,delay=30ms' --jobs 4 --isolation process --out '%s/det-process'", sim, base), 0);
  t = slurp("%s/det1/runs.jsonl", base);
  u = slurp("%s/det-process/runs.jsonl", base);
  char *hn = hashes(t), *hp = hashes(u);
  T_CHECK("isolation = process: the same trace hashes as in one process", strlen(hp) == 6 * 32 && !strcmp(hn, hp));
  free(u);
  free(hp);
  u = slurp("%s/det-process/scenario.cfg", base);
  T_CHECK("the mode is part of the saved configuration", has(u, "isolation") && has(u, "process"));
  free(u);
  T_CHECK_INT("a protocol that panics, a process per node", run("%s run --protocol_c toy --asks_int_max 666001 --runs 3 --until_ci 0 --jobs 2 --isolation process --out '%s/panic-process'", sim, base), 0);
  u = slurp("%s/panic-process/compliance.csv", base);
  T_CHECK("three protocol failures that name the node", count(u, ",false,protocol_failure,") == 3 && count(u, "protocol failure: the protocol code of node 0 aborted") == 3);
  free(u);
  if (run("%s run --protocol_c toy --runs 6 --until_ci 0 --hold 'senders=50%%,parity=odd,delay=30ms' --jobs 4 --isolation confined --out '%s/det-confined'", sim, base) == 0) {
    u = slurp("%s/det-confined/runs.jsonl", base);
    hp = hashes(u);
    T_CHECK("isolation = confined: the same trace hashes again", strlen(hp) == 6 * 32 && !strcmp(hn, hp));
    free(u);
    free(hp);
  } else {
    u = slurp("%s/last.out", base);
    T_CHECK("where a process cannot be confined, isolation = confined is an error that says so", has(u, "confine"));
    free(u);
    printf("  (this system cannot confine a process: isolation = confined is not tested)\n");
  }
  free(t);
  free(hn);
  T_CHECK_INT("an unknown mode is refused", run("%s run --protocol_c toy --isolation jail --runs 1 --out '%s/jail'", sim, base) != 0, 1);
  u = slurp("%s/last.out", base);
  T_CHECK("... with the modes there are", has(u, "isolation: expected none | process | confined"));
  free(u);

  T_SECTION("sweep and experiment");
  snprintf(cfg, sizeof cfg, "%s/sweep.cfg", base);
  file_write(cfg, "protocol_c = toy\nruns = 2\nuntil_ci = 0\nf = {1, 2, 3}\nbw_up = {100Mbit, 1Mbit}\n");
  T_CHECK_INT("sim sweep: 3 x 2 scenarios", run("%s sweep '%s' --out '%s/sweep'", sim, cfg, base), 0);
  t = slurp("%s/sweep/summary.csv", base);
  T_CHECK("the sweep's summary has the swept keys as columns and 6 x 4 rows", str_starts(t, "f,bw_up,label,metric,") && count(t, "\n") == 25);
  T_CHECK("n follows f", has(t, "3,1Mbit,f=3;bw_up=1Mbit,commit_last,2,2/2,"));
  u = slurp("%s/sweep/f=3;bw_up=1Mbit/runs.jsonl", base);
  T_CHECK("... and so do the quorum sizes: f = 3 runs with 10 nodes, quorums of 7 and weak quorums of 4", count(u, "\"n\":10,\"f\":3,\"q\":7,\"w\":4,") == 2);
  free(u);
  u = slurp("%s/sweep/f=2;bw_up=1Mbit/runs.jsonl", base);
  T_CHECK("... f = 2 with 7 nodes, quorums of 5 and weak quorums of 3", count(u, "\"n\":7,\"f\":2,\"q\":5,\"w\":3,") == 2);
  free(u);
  double fast = atof(csv_field(t, "1,100Mbit,f=1;bw_up=100Mbit,commit_last,", 6)), slow = atof(csv_field(t, "1,1Mbit,f=1;bw_up=1Mbit,commit_last,", 6));
  T_CHECK("less bandwidth, more latency", fast > 0.2 && slow > fast);
  free(t);
  t = slurp("%s/sweep/f=3;bw_up=1Mbit/scenario.cfg", base);
  T_CHECK("each scenario directory has its own scenario.cfg", has(t, "= 1Mbit") && has(t, "f=3;bw_up=1Mbit"));
  free(t);
  /* swept values that contain commas: the summary must stay a table */
  snprintf(cfg, sizeof cfg, "%s/sweep2.cfg", base);
  file_write(cfg, "protocol_c = toy\nruns = 2\nuntil_ci = 0\nhold = {\"\", \"senders=50%,parity=odd,delay=30ms\"}\n");
  T_CHECK_INT("a sweep over values with commas", run("%s sweep '%s' --out '%s/sweep2'", sim, cfg, base), 0);
  T_CHECK_INT("every row of its summary.csv has the columns of the header, and the value is one cell",
              run("python3 -c \"import csv,sys; rows=list(csv.reader(open(sys.argv[1]))); "
                  "assert rows[0][:2]==['hold','label'], rows[0]; assert all(len(r)==len(rows[0]) for r in rows), [len(r) for r in rows]; "
                  "assert sorted(set(r[0] for r in rows[1:]))==['', 'senders=50%%,parity=odd,delay=30ms'], rows\" '%s/sweep2/summary.csv'",
                  base),
              0);
  char dir[1024], file[1100];
  snprintf(dir, sizeof dir, "%s/myexp", base);
  mkdir(dir, 0755);
  snprintf(file, sizeof file, "%s/protocols.cfg", dir);
  file_write(file, "toy\n");
  snprintf(file, sizeof file, "%s/honest.cfg", dir);
  file_write(file, "runs = 2\nuntil_ci = 0\nf = {1, 2}\n");
  /* the experiment runs from another directory: the simulator's path must be absolute there */
  char sim_abs[4096];
  if (sim[0] == '/') {
    snprintf(sim_abs, sizeof sim_abs, "%s", sim);
  } else {
    char cwd[2048];
    if (!getcwd(cwd, sizeof cwd)) snprintf(cwd, sizeof cwd, ".");
    snprintf(sim_abs, sizeof sim_abs, "%s/%s", cwd, sim);
  }
  T_CHECK_INT("sim experiment", run("cd '%s' && '%s' experiment myexp", base, sim_abs), 0);
  t = slurp("%s/results/myexp/summary.txt", base);
  T_CHECK("the experiment's summary compares protocols and scenarios", has(t, "experiment myexp") && has(t, "toy") && has(t, "honest") && has(t, "f=2"));
  free(t);

  T_SECTION("reporting scripts");
  T_CHECK_INT("scripts/report.py writes a Markdown report of a results directory", run("python3 scripts/report.py '%s/sweep' -o '%s/REPORT.md'", base, base), 0);
  t = slurp("%s/REPORT.md", base);
  T_CHECK("... with the metric rows", has(t, "commit_last") && has(t, "f=2;bw_up=100Mbit"));
  free(t);
  T_CHECK_INT("scripts/plot_svg.py draws the headline metric", run("python3 scripts/plot_svg.py '%s/sweep/summary.csv' -o '%s/plot.svg' --metric commit_last", base, base), 0);
  t = slurp("%s/plot.svg", base);
  T_CHECK("... as an SVG", has(t, "<svg") && has(t, "</svg>"));
  free(t);

  T_SECTION("the two tests of the benchmark");
  T_CHECK_INT("the second test, configuration/large.cfg, runs: 31 nodes with a sampled committee",
              run("%s run --protocol_c toy --config configuration/large.cfg --out '%s/large'", sim, base), 0);
  t = slurp("%s/large/scenario.cfg", base);
  T_CHECK("... its scenario file records the committee", has(t, "f                = 10") && has(t, "committee        = sampled") && has(t, "quorum_samples   = 200") && has(t, "byzantine        = none"));
  free(t);
  t = slurp("%s/large/summary.csv", base);
  T_CHECK_STR("... and the execution completes", csv_field(t, "n=31,commit_last,", 3), "1/1");
  free(t);
  T_CHECK_INT("a sampled committee with faulty nodes is refused", run("%s run --protocol_c toy --committee sampled --byzantine crash --out '%s/x'", sim, base), 1);
  t = slurp("%s/last.out", base);
  T_CHECK("... with the reason", has(t, "a sampled committee needs byzantine = none"));
  free(t);
  T_CHECK_INT("an unknown kind of committee is refused", run("%s run --protocol_c toy --committee some --out '%s/x'", sim, base), 1);
  T_CHECK_INT("the first test, configuration/profile.cfg, is one scenario of 10 nodes with faulty nodes",
              run("%s run --protocol_c toy --config configuration/profile.cfg --runs 2 --until_ci 0 --jobs 2 --t_max 2s --out '%s/prof'", sim, base), 0);
  t = slurp("%s/prof/scenario.cfg", base);
  T_CHECK("... 3 of them, with an enumerated committee", has(t, "f                = 3") && has(t, "committee        = enumerated") && has(t, "faulty_count     = f"));
  free(t);

  T_SECTION("public configuration reference");
  T_CHECK_INT("the public keys, defaults, components, descriptions, profile, file inventory and master fixture agree",
              run("python3 scripts/check_docs.py --sim '%s'", sim), 0);
  T_CHECK_INT("the reference checker rejects missing, extra, reordered and stale data",
              run("python3 scripts/test_check_docs.py --sim '%s'", sim), 0);
  return T_DONE();
}
