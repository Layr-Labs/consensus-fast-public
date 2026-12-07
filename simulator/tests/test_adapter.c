/* Challenge adaptation of the pinned upstream test_export_module.c.
 * Exercise all 17 ABI exports, byte/result shapes, ownership and parameter rejection.
 * Run through scripts/check_adapter.py after a verified calibration run. */
#include <sys/wait.h>
#include <unistd.h>
#include "common/sigs.h"
#include "common/test_util.h"
#include "common/util.h"
#include "protocol_layer/driver/driver.h"
#include "protocol_layer/package/package.h"

static struct step_result step(struct step_result handler, struct protocol *p, sim_node i) {
  struct step_result poll = p->poll(p->self, i, 7);
  step_result_absorb(&handler, &poll);
  return handler;
}

int main(void) {
  const char *pkg = getenv("DAS_PACKAGE");
  if (!pkg || !*pkg) pkg = "/package";
  char err[600];

  T_SECTION("package: build of the Das package");
  if (!dir_exists(pkg)) {
    printf("  the package %s does not exist; extract it first:\n    python3 scripts/check_adapter.py --help (after verifying the bundled fixture)\n", pkg);
    T_CHECK("the Das package is present", false);
    return T_DONE();
  }
  struct package_opts o = {.dir = pkg, .lean_prefix = getenv("LEAN_PREFIX"), .cache = getenv("SIM_CACHE")};
  struct package_info info, again;
  int rc = package_build(&o, &info, err, sizeof err);
  if (rc != 0) printf("  %s\n", err);
  T_CHECK("the package builds", rc == 0);
  if (rc != 0) return T_DONE();
  printf("  %zu files, %.1f MB of C, %zu compiled, %zu from the cache, %s, %.1f s\n", info.n_files, (double)info.total_bytes / 1e6, info.compiled, info.cached,
         info.linked ? "linked" : "library from the cache", info.seconds);
  T_CHECK("the manifest was read", !strcmp(info.root_module, "ConsensusSim.Adapter") && !strcmp(info.root_initializer, "initialize_consensus_x2dfast_ConsensusSim_Adapter") &&
                                       !strcmp(info.submission, "candidate") && info.n_files > 1000);
  T_CHECK("the library exists", info.library && file_exists(info.library));
  o.quiet = true;
  T_CHECK("a second build finds everything in the cache", package_build(&o, &again, err, sizeof err) == 0 && again.compiled == 0 && !again.linked &&
                                                              !strcmp(again.library, info.library));
  package_info_free(&again);

  T_SECTION("export module: start-up and session");
  struct protocol_lib *lib = protocol_lib_open(info.library, err, sizeof err);
  if (!lib) printf("  %s\n", err);
  T_CHECK("the library loads and its runtime starts", lib != NULL);
  if (!lib) return T_DONE();
  printf("  %s\n", protocol_lib_describe(lib));
  T_CHECK("it names its root initializer", strstr(protocol_lib_describe(lib), "initialize_consensus_x2dfast_ConsensusSim_Adapter") != NULL);
  struct protocol_session *s = protocol_session_new(lib, 4, 3, 2, 1ULL << 32);
  struct driver_opts dopts = {.call_budget_ns = 1000000000, .max_payload = 1 << 20};
  struct protocol p = driver_create(s, &dopts);
  for (sim_node i = 0; i < 4; i++) p.node_init(p.self, i);
  T_CHECK_INT("four node states are alive", protocol_lib_live_states(lib), 4);

  T_SECTION("export module: handlers and result shapes (Das, n = 4)");
  uint8_t value[4][512];
  struct step_result r;
  size_t payloads = 0, payload_bytes = 0, activations = 0;
  bool dealers_ok = true, tags_ok = true, no_fail = true;
  struct bytes first_payload[4] = {{0}};
  static uint8_t store[4][2048];
  for (sim_node i = 0; i < 4; i++) {
    sim_distinct_value((uint64_t)i, value[i], 512);
    r = step(p.propose(p.self, i, bytes_of(value[i], 512)), &p, i);
    no_fail = no_fail && !r.failed;
    payloads += r.n_payloads;
    for (size_t k = 0; k < r.n_payloads; k++) payload_bytes += r.payloads[k].data.len;
    if (r.n_payloads == 1 && r.payloads[0].data.len <= sizeof store[i]) {
      memcpy(store[i], r.payloads[0].data.ptr, r.payloads[0].data.len);
      first_payload[i] = bytes_of(store[i], r.payloads[0].data.len);
    }
    activations += r.reqs.n_activate;
    for (size_t k = 0; k < r.reqs.n_activate; k++) {
      dealers_ok = dealers_ok && r.reqs.activate[k].dealer < 4;
      tags_ok = tags_ok && r.reqs.activate[k].tag.len > 0 && r.reqs.activate[k].tag.len < 16;
    }
    if (i == 0) T_CHECK("tryReturn gives none at the start (Option shape)", !r.committed);
    step_result_free(&r);
  }
  T_CHECK("no call failed or exceeded its budget", no_fail);
  /* Das starts its first reliable broadcast with the proposal: one payload per node that carries the
   * 512-byte value */
  T_CHECK_INT("one payload per proposal (list of ByteArray)", payloads, 4);
  T_CHECK("each payload carries the 512-byte value plus a short header", payload_bytes > 4 * 512 && payload_bytes < 4 * 560);
  T_CHECK("deal ids are read as (dealer, tag) pairs", activations >= 4 && dealers_ok && tags_ok);
  for (sim_node i = 0; i < 4; i++)
    for (sim_node j = 0; j < 4; j++) {
      r = step(p.add_valid_vote(p.self, i, bytes_of(value[j], 512)), &p, i);
      no_fail = no_fail && !r.failed;
      step_result_free(&r);
    }
  /* deliver every first payload to every node: the echo phase of the broadcasts follows */
  size_t echoes = 0;
  for (sim_node i = 0; i < 4; i++)
    for (sim_node j = 0; j < 4; j++) {
      r = step(p.deliver(p.self, i, j, first_payload[j]), &p, i);
      no_fail = no_fail && !r.failed;
      echoes += r.n_payloads;
      step_result_free(&r);
    }
  T_CHECK_INT("every node answers every broadcast with one payload", echoes, 16);
  r = step(p.deliver(p.self, 0, 1, bytes_of("\x00\xff garbage that is no message", 30)), &p, 0);
  T_CHECK("an undecodable payload is ignored", !r.failed && r.n_payloads == 0);
  step_result_free(&r);
  r = step(p.deliver(p.self, 0, 9, first_payload[1]), &p, 0);
  T_CHECK("a payload of a node that is no participant does not break anything", !r.failed);
  step_result_free(&r);
  /* callbacks with made-up content must be accepted as well */
  struct deal_id d = {1, bytes_of("x", 1)};
  struct eval_id e = {d, bytes_of("y", 1)};
  uint8_t digest[32] = {0};
  r = step(p.asks_deliv_deal(p.self, 0, d), &p, 0);
  no_fail = no_fail && !r.failed;
  step_result_free(&r);
  r = step(p.asks_deliv_eval(p.self, 0, e, 12345), &p, 0);
  no_fail = no_fail && !r.failed;
  step_result_free(&r);
  r = step(p.crh_deliv_eval(p.self, 0, bytes_of("z", 1), digest), &p, 0);
  no_fail = no_fail && !r.failed;
  step_result_free(&r);
  T_CHECK("the three callbacks accept arbitrary arguments", no_fail);

  T_SECTION("export module: ownership");
  int64_t total_ns = 0;
  bool stable = true;
  for (int k = 0; k < 2000; k++) {
    r = p.poll(p.self, k % 4, (uint64_t)k * 0x9e3779b97f4a7c15ULL);
    stable = stable && !r.failed && r.abi_calls == 8;
    total_ns += r.measured_ns;
    step_result_free(&r);
  }
  T_CHECK("2000 poll cycles on the same states", stable);
  printf("  a poll cycle of Das (n = 4) takes %.1f us of host time\n", (double)total_ns / 2000 / 1e3);
  T_CHECK_INT("still four states", protocol_lib_live_states(lib), 4);
  p.node_drop(p.self, 3);
  T_CHECK_INT("a dropped node's state is released", protocol_lib_live_states(lib), 3);
  p.destroy(p.self);
  T_CHECK_INT("every state is released exactly once", protocol_lib_live_states(lib), 0);
  protocol_session_free(s);

  T_SECTION("export module: the session binds the configuration");
  const uint64_t bad[][5] = {{4, 2, 2, 1ULL << 32, 0}, {5, 3, 2, 1ULL << 32, 0},
                             {4, 3, 2, 1, 0}, {4, 3, 2, 1ULL << 32, 200},
                             {31, 21, 11, 1ULL << 32, 200}};
  for (size_t k = 0; k < sizeof bad / sizeof bad[0]; k++) {
    fflush(NULL);
    pid_t child = fork();
    T_CHECK("parameter rejection child starts", child >= 0);
    if (child == 0) {
      protocol_session_new_sampled(lib, bad[k][0], bad[k][1], bad[k][2], bad[k][3], bad[k][4], 42);
      _exit(0);
    }
    if (child > 0) {
      int status = 0;
      T_CHECK("unsupported parameters terminate the worker",
              waitpid(child, &status, 0) == child &&
              (WIFSIGNALED(status) || (WIFEXITED(status) && WEXITSTATUS(status) != 0)));
    }
  }
  s = protocol_session_new(lib, 7, 5, 3, 1ULL << 32);
  p = driver_create(s, &dopts);
  for (sim_node i = 0; i < 7; i++) p.node_init(p.self, i);
  r = step(p.propose(p.self, 6, bytes_of(value[0], 512)), &p, 6);
  T_CHECK("under n = 7 the protocol runs and activates one deal per participant", !r.failed && r.n_payloads == 1 && r.reqs.n_activate >= 7);
  step_result_free(&r);
  p.destroy(p.self);
  protocol_session_free(s);
  s = protocol_session_new_sampled(lib, 10, 7, 4, 1ULL << 32, 0, 42);
  p = driver_create(s, &dopts);
  for (sim_node i = 0; i < 10; i++) p.node_init(p.self, i);
  r = step(p.propose(p.self, 9, bytes_of(value[0], 512)), &p, 9);
  T_CHECK("the six-argument ABI runs n = 10 with the enumerated committee",
          !r.failed && r.n_payloads == 1 && r.reqs.n_activate >= 10);
  step_result_free(&r);
  p.destroy(p.self);
  protocol_session_free(s);
  T_CHECK_INT("no state is left", protocol_lib_live_states(lib), 0);
  protocol_lib_close(lib);
  package_info_free(&info);
  return T_DONE();
}
