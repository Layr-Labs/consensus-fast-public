/* Test of realnode: nodes of the toy protocol as real processes on this machine, connected over the
 * loopback interface. The toy protocol needs no Lean toolchain. The simulator runs the same protocol,
 * and what a node sends must be the same in both. */
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#include "common/test_util.h"
#include "common/util.h"

static char base[1024], realnode[1024], sim[1024];

static int run(const char *fmt, ...) __attribute__((format(printf, 1, 2)));
static int run(const char *fmt, ...) {
  char cmd[8192], full[8600];
  va_list ap;
  va_start(ap, fmt);
  vsnprintf(cmd, sizeof cmd, fmt, ap);
  va_end(ap);
  snprintf(full, sizeof full, "{ %s ; } > '%s/last.out' 2>&1", cmd, base);
  int status = system(full);
  return WIFEXITED(status) ? WEXITSTATUS(status) : 1000;
}

static bool has(const char *text, const char *needle) { return strstr(text, needle) != NULL; }

/* Runs n = 3f + 1 nodes on ports from `port`; the records go to base/<tag>-<i>.json. Returns the
 * number of nodes that ended with status 0. */
static int nodes(const char *tag, int f, int port, const char *more) {
  int n = 3 * f + 1;
  char peers[2048] = "", cmd[8192] = "";
  for (int i = 0; i < n; i++) snprintf(peers + strlen(peers), sizeof peers - strlen(peers), "%s127.0.0.1:%d", i ? "," : "", port + i);
  struct timespec t;
  clock_gettime(CLOCK_REALTIME, &t);
  long long start = (long long)t.tv_sec * 1000000000LL + t.tv_nsec + 600000000LL;
  snprintf(cmd, sizeof cmd, "ok=0; pids=''; ");
  for (int i = 0; i < n; i++)
    snprintf(cmd + strlen(cmd), sizeof cmd - strlen(cmd), "'%s' --lib toy --id %d --f %d --peers %s --start-at %lld --timeout-s 15 --out '%s/%s-%d.json' %s & pids=\"$pids $!\"; ",
             realnode, i, f, peers, start, base, tag, i, more);
  snprintf(cmd + strlen(cmd), sizeof cmd - strlen(cmd), "for p in $pids; do wait $p && ok=$((ok+1)); done; exit $ok");
  return run("%s", cmd);
}

int main(void) {
  const char *sim_bin = getenv("SIM_BIN") ? getenv("SIM_BIN") : "build/sim";
  snprintf(sim, sizeof sim, "%s", sim_bin);
  snprintf(realnode, sizeof realnode, "%s", sim_bin);
  char *slash = strrchr(realnode, '/');
  snprintf(slash ? slash + 1 : realnode, 32, "realnode");
  snprintf(base, sizeof base, "/tmp/sim_realnet_%d", (int)getpid());
  mkdir_p(base);
  int port = 20000 + (int)(getpid() % 20000);

  T_SECTION("command line");
  T_CHECK_INT("without arguments realnode explains its usage and fails", run("'%s'", realnode), 1);
  T_CHECK_INT("a list of peers that is not n = 3f + 1 long is refused",
              run("'%s' --lib toy --id 0 --f 1 --peers 127.0.0.1:1,127.0.0.1:2 --start-at 0", realnode), 1);
  T_CHECK_INT("a library that does not exist is refused",
              run("'%s' --lib /no/such.so --id 0 --f 0 --peers 127.0.0.1:%d --start-at 0", realnode, port + 90), 1);

  T_SECTION("four nodes on the loopback interface");
  T_CHECK_INT("the four processes all commit", nodes("a", 1, port, ""), 4);
  char *rec[4];
  bool same = true, counts = true;
  for (int i = 0; i < 4; i++) {
    char path[1200];
    snprintf(path, sizeof path, "%s/a-%d.json", base, i);
    rec[i] = file_read(path, NULL);
    if (!rec[i]) rec[i] = xstrdup("");
    /* the toy node: one payload, a sharing of three rounds (27 datagrams), 12 reconstruction datagrams */
    counts = counts && has(rec[i], "\"payloads\": 1,") && has(rec[i], "\"share_dg\": 27,") && has(rec[i], "\"recon_dg\": 12,") &&
             has(rec[i], "\"steps\": {\"input\": 5, \"msg\": 4, \"callback\": 12,") && has(rec[i], "\"committed\": true");
  }
  for (int i = 1; i < 4; i++) {
    const char *a = strstr(rec[0], "\"value_sha256\""), *b = strstr(rec[i], "\"value_sha256\"");
    same = same && a && b && strncmp(a, b, 84) == 0;
  }
  T_CHECK("they agree on the value", same);
  T_CHECK("every node takes the steps and sends the messages the toy protocol prescribes: 5 inputs, 4 messages, 12 callbacks; 1 payload, 27 sharing and 12 reconstruction datagrams", counts);
  T_CHECK_INT("the simulator, on the same protocol and size",
              run("'%s' run --protocol_c toy --f 1 --runs 1 --until_ci 0 --cost zero --bw_up 0 --out '%s/sim'", sim, base), 0);
  T_CHECK_INT("... reports the same steps and the same numbers of messages for its nodes",
              run("python3 -c \"import json,sys; r=json.loads(open(sys.argv[1]).readline()); "
                  "assert all(x['steps']['input']==5 and x['steps']['msg']==4 and x['steps']['callback']==12 and x['payloads']==1 "
                  "and x['dg_sent']['asks_share']==27 and x['dg_sent']['asks_recon']==12 for x in r['nodes']), r['nodes'][0]\" '%s/sim/runs.jsonl'",
                  base),
              0);
  T_CHECK("without any delay the processes commit within a second", !has(rec[0], "\"latency_ns\": -1") && strstr(rec[0], "\"latency_ns\": ") && atoll(strstr(rec[0], "\"latency_ns\": ") + 14) < 1000000000LL);

  T_SECTION("other sizes and options");
  T_CHECK_INT("seven nodes commit", nodes("b", 2, port + 10, ""), 7);
  T_CHECK_INT("ten nodes commit", nodes("c", 3, port + 20, ""), 10);
  T_CHECK_INT("one round of sharing instead of three", nodes("d", 1, port + 40, "--rounds 1"), 4);
  char path[1200];
  snprintf(path, sizeof path, "%s/d-0.json", base);
  char *one = file_read(path, NULL);
  T_CHECK("... is 3 sharing datagrams per dealer", one && has(one, "\"share_dg\": 3,"));
  free(one);

  T_SECTION("a node that is missing");
  {
    /* three of four nodes: the toy protocol needs every node, so the three time out and say so */
    char peers[256];
    snprintf(peers, sizeof peers, "127.0.0.1:%d,127.0.0.1:%d,127.0.0.1:%d,127.0.0.1:%d", port + 50, port + 51, port + 52, port + 53);
    struct timespec t;
    clock_gettime(CLOCK_REALTIME, &t);
    long long start = (long long)t.tv_sec * 1000000000LL + t.tv_nsec + 300000000LL;
    int rc = run("'%s' --lib toy --id 0 --f 1 --peers %s --start-at %lld --timeout-s 2 --out '%s/e-0.json' & "
                 "'%s' --lib toy --id 1 --f 1 --peers %s --start-at %lld --timeout-s 2 --out '%s/e-1.json' & "
                 "'%s' --lib toy --id 2 --f 1 --peers %s --start-at %lld --timeout-s 2 --out '%s/e-2.json'; rc=$?; wait; exit $rc",
                 realnode, peers, start, base, realnode, peers, start, base, realnode, peers, start, base);
    T_CHECK_INT("the others end with status 2 at the timeout", rc, 2);
    snprintf(path, sizeof path, "%s/e-2.json", base);
    char *e = file_read(path, NULL);
    T_CHECK("... and their record says timeout, not committed", e && has(e, "\"committed\": false") && has(e, "\"reason\": \"timeout\""));
    free(e);
  }
  for (int i = 0; i < 4; i++) free(rec[i]);
  run("rm -rf '%s'", base);
  return T_DONE();
}
