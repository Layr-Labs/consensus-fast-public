/* Tests of the protocol driver on the toy protocol: loading a library, sessions, the handlers, the
 * poll cycle and its counters, commit detection, the runtime limits (payload length, call budget,
 * watchdog, panic) and the release of every node state; then the same protocol with every node in a
 * process of its own (isolated.h): what the nodes no longer share, hosts that fail or do not keep to
 * the exchange, and hosts that are confined. No Lean toolchain is needed.
 *
 * The test program is its own node host: started with `protocol-host` it serves a node, as `sim`
 * does. */
#include <fcntl.h>
#include <libgen.h>
#include <sys/wait.h>

#include "common/hash.h"
#include "common/sigs.h"
#include "common/test_util.h"
#include "common/util.h"
#include "protocol_layer/driver/confine.h"
#include "protocol_layer/driver/driver.h"
#include "protocol_layer/driver/isolated.h"

static char lib_path[1024];

static struct bytes val(int i) {
  static uint8_t v[8][16];
  sim_distinct_value((uint64_t)i, v[i], 16);
  return bytes_of(v[i], 16);
}

/* Step = handler result merged with the poll cycle that follows it, as the node runtime does. */
static struct step_result step(struct step_result handler, struct protocol *p, sim_node i) {
  struct step_result poll = p->poll(p->self, i, 42);
  step_result_absorb(&handler, &poll);
  return handler;
}

/* Runs four nodes of the toy protocol to commitment by hand, playing network and functionalities.
 * Returns a fingerprint of everything the nodes produced. */
static uint64_t run_to_commit(struct protocol *p, bool check) {
  enum { N = 4 };
  uint64_t fp = BYTES_FNV_INIT;
  struct step_result r;
  for (sim_node i = 0; i < N; i++) p->node_init(p->self, i);

  /* inputs: the proposal, then valid votes for every input */
  for (sim_node i = 0; i < N; i++) {
    r = p->propose(p->self, i, val(i));
    if (check && i == 0) T_CHECK("a handler result carries only counters", r.n_payloads == 0 && r.abi_calls == 1 && !r.committed && !r.failed);
    r = step(r, p, i);
    if (check && i == 0) {
      T_CHECK_INT("propose + poll cycle: 1 handler and 8 cycle calls", r.abi_calls, 9);
      T_CHECK("the poll cycle sends HELLO(v)", r.n_payloads == 1 && r.payloads[0].data.len == 17 && r.payloads[0].data.ptr[0] == 'H' && r.payloads[0].allow == NULL &&
                                                   memcmp(r.payloads[0].data.ptr + 1, val(0).ptr, 16) == 0);
      T_CHECK("... activates the deal of every node", r.reqs.n_activate == 4 && r.reqs.activate[3].dealer == 3 && bytes_eq(r.reqs.activate[3].tag, bytes_of("c", 1)));
      T_CHECK("... and deals its own", r.reqs.n_deal == 1 && bytes_eq(r.reqs.deal_tags[0], bytes_of("c", 1)));
      T_CHECK("requests are counted as primitive calls", r.prims.n[PRIM_ASKS_ACTIVATE] == 4 && r.prims.n[PRIM_ASKS_SHARE] == 1 && r.prims.n[PRIM_HASH] == 0);
      T_CHECK("host time is measured", r.measured_ns >= 0);
    }
    fp ^= step_result_fingerprint(&r) + (uint64_t)i;
    step_result_free(&r);
    for (sim_node j = 0; j < N; j++) {
      r = step(p->add_valid_vote(p->self, i, val(j)), p, i);
      if (check && i == 0 && j == 0) T_CHECK("a valid vote produces nothing new", r.n_payloads == 0 && r.reqs.n_activate == 0 && r.abi_calls == 9);
      step_result_free(&r);
    }
  }
  /* every HELLO reaches every node; each asks for the digest of the value and gets it */
  for (sim_node i = 0; i < N; i++)
    for (sim_node j = 0; j < N; j++) {
      uint8_t hello[17] = {'H'};
      memcpy(hello + 1, val(j).ptr, 16);
      r = step(p->deliver(p->self, i, j, bytes_of(hello, 17)), p, i);
      if (check && i == 1 && j == 2) T_CHECK("a delivered HELLO makes the node ask for one digest", r.reqs.n_crh == 1 && bytes_eq(r.reqs.crh_eval[0], val(2)) && r.prims.n[PRIM_HASH] == 1);
      fp ^= step_result_fingerprint(&r) * 3;
      step_result_free(&r);
      uint8_t digest[32];
      sha256(val(j).ptr, 16, digest);
      r = step(p->crh_deliv_eval(p->self, i, val(j), digest), p, i);
      step_result_free(&r);
    }
  /* garbage and a message of an unknown sender are ignored */
  r = step(p->deliver(p->self, 0, 2, bytes_of("\xff\x00garbage", 9)), p, 0);
  if (check) T_CHECK("a garbage payload changes nothing", r.n_payloads == 0 && r.reqs.n_crh == 0 && !r.failed);
  step_result_free(&r);
  r = step(p->deliver(p->self, 0, 77, bytes_of("Hxxxxxxxxxxxxxxxx", 17)), p, 0);
  if (check) T_CHECK("a HELLO of a non-participant is ignored", r.reqs.n_crh == 0 && !r.failed);
  step_result_free(&r);
  /* the deals are learned; with the last one the node asks for reconstruction and evaluations */
  for (sim_node i = 0; i < N; i++)
    for (sim_node j = 0; j < N; j++) {
      struct deal_id d = {(uint64_t)j, bytes_of("c", 1)};
      r = step(p->asks_deliv_deal(p->self, i, d), p, i);
      if (check && i == 0 && j < 3) T_CHECK("no reconstruction before all deals are learned", r.reqs.n_reconstruct == 0 && r.reqs.n_call_eval == 0);
      if (check && i == 0 && j == 3)
        T_CHECK("after the last deal: reconstruction and evaluation of every deal, in one cycle",
                r.reqs.n_reconstruct == 4 && r.reqs.n_call_eval == 4 && r.reqs.call_eval[2].deal.dealer == 2 && bytes_eq(r.reqs.call_eval[2].data, bytes_of("r", 1)) &&
                    r.prims.n[PRIM_ASKS_RECON] == 4 && r.prims.n[PRIM_ASKS_EVAL] == 4);
      fp ^= step_result_fingerprint(&r) * 5;
      step_result_free(&r);
    }
  /* evaluations 10, 20, 30, 41: sum 101, leader 101 mod 4 = 1 */
  const uint64_t evals[N] = {10, 20, 30, 41};
  for (sim_node i = 0; i < N; i++)
    for (sim_node j = 0; j < N; j++) {
      struct eval_id e = {{(uint64_t)j, bytes_of("c", 1)}, bytes_of("r", 1)};
      r = step(p->asks_deliv_eval(p->self, i, e, evals[j]), p, i);
      if (check && j < 3) T_CHECK("no commit before the last evaluation", !r.committed);
      if (check && j == 3) {
        T_CHECK("the node commits the leader's value", r.committed && bytes_eq(r.value, val(1)));
        T_CHECK_INT("the committing cycle also calls markReturned", r.abi_calls, 10);
      }
      fp ^= step_result_fingerprint(&r) * 7;
      step_result_free(&r);
    }
  r = p->poll(p->self, 0, 1);
  if (check) T_CHECK("after the commit: tryReturn is not asked again", !r.committed && r.abi_calls == 7 && r.n_payloads == 0);
  step_result_free(&r);
  return fp;
}

/* Runs fn in a child process and returns its exit status (or 1000 + signal). */
static int in_child(void (*fn)(void)) {
  fflush(stdout);
  pid_t pid = fork();
  if (pid == 0) {
    int devnull = open("/dev/null", 1);
    if (devnull >= 0) dup2(devnull, 2);
    fn();
    _exit(0);
  }
  int status = 0;
  waitpid(pid, &status, 0);
  return WIFEXITED(status) ? WEXITSTATUS(status) : 1000 + WTERMSIG(status);
}

static void node0_gets_a_message(uint64_t magic, int64_t budget_ns, bool watchdog) {
  char err[200];
  struct protocol_lib *lib = protocol_lib_open(lib_path, err, sizeof err);
  if (!lib) _exit(3);
  struct protocol_session *s = protocol_session_new(lib, 4, 3, 2, magic);
  struct driver_opts o = {.call_budget_ns = budget_ns};
  struct protocol p = driver_create(s, &o);
  if (watchdog) driver_watchdog_install(budget_ns);
  p.node_init(p.self, 0);
  struct step_result r = p.deliver(p.self, 0, 1, bytes_of("Hx", 2));
  step_result_free(&r);
}

static void child_panic(void) { node0_gets_a_message(666001, 0, false); }
static void child_hang(void) { node0_gets_a_message(666002, 20 * 1000 * 1000, true); }

/* ---- a node host that does not keep to the exchange ----
 * The frames of isolated.c, written by hand: a header (the magic "SIM1", an operation, the length of
 * the body) and the body, whose integers have 64 bits. A result is: flags (1 committed, 2 failed),
 * the reason if failed, six lists each preceded by its length (payloads, activations, deals,
 * reconstructions, evaluations, digests), the value if committed. */
enum { W_MAGIC = 0x314d4953, W_PROPOSE = 2, W_POLL = 8, W_HELLO = 101, W_READY = 102, W_SETUP_ERROR = 103, W_RESULT = 104, W_PROTOCOL = 106 };

static void w_send(int fd, uint32_t magic, uint32_t op, uint64_t announced, const void *body, size_t len) {
  uint8_t head[16];
  memcpy(head, &magic, 4);
  memcpy(head + 4, &op, 4);
  memcpy(head + 8, &announced, 8);
  if (write(fd, head, sizeof head) != (ssize_t)sizeof head) _exit(0);
  while (len) {
    ssize_t k = write(fd, body, len);
    if (k <= 0) _exit(0);
    body = (const uint8_t *)body + k, len -= (size_t)k;
  }
}

/* Reads one frame and returns its operation, or 0 when the engine is gone. */
static uint32_t w_recv(int fd) {
  uint8_t head[16], sink[4096];
  for (size_t got = 0; got < sizeof head;) {
    ssize_t k = read(fd, head + got, sizeof head - got);
    if (k <= 0) return 0;
    got += (size_t)k;
  }
  uint32_t op;
  uint64_t len;
  memcpy(&op, head + 4, 4);
  memcpy(&len, head + 8, 8);
  while (len) {
    ssize_t k = read(fd, sink, len < sizeof sink ? (size_t)len : sizeof sink);
    if (k <= 0) return 0;
    len -= (uint64_t)k;
  }
  return op;
}

static int bad_host(const char *mode, int fd) {
  uint64_t version = !strcmp(mode, "version") ? 999 : 1;
  w_send(fd, W_MAGIC, W_HELLO, sizeof version, &version, sizeof version);
  if (w_recv(fd) == 0) return 0;
  if (!strcmp(mode, "no-library")) {
    w_send(fd, W_MAGIC, W_SETUP_ERROR, 14, "cannot load it", 14);
    return 3;
  }
  if (!strcmp(mode, "dies-loading")) return 9;
  w_send(fd, W_MAGIC, W_PROTOCOL, 0, NULL, 0);
  if (!strcmp(mode, "false-alarm")) { /* protocol code that claims the simulator failed */
    w_send(fd, W_MAGIC, W_SETUP_ERROR, 14, "cannot load it", 14);
    return 3;
  }
  if (!strcmp(mode, "dies-starting")) return 1;
  w_send(fd, W_MAGIC, W_READY, 0, NULL, 0);
  static uint64_t body[(2 << 20) / 8];
  for (;;) {
    uint32_t op = w_recv(fd);
    if (op == 0) return 0;
    memset(body, 0, 9 * sizeof body[0]);
    size_t len = 7 * sizeof body[0]; /* an empty result */
    if (op == W_PROPOSE && !strcmp(mode, "handler-output")) {
      body[1] = 1, len += sizeof body[0]; /* one payload, of no bytes */
    } else if (op == W_POLL && !strcmp(mode, "garbage")) {
      w_send(fd, 0x12345678, W_RESULT, len, body, len);
      continue;
    } else if (op == W_POLL && !strcmp(mode, "huge")) {
      w_send(fd, W_MAGIC, W_RESULT, (uint64_t)1 << 40, body, len);
      continue;
    } else if (op == W_POLL && !strcmp(mode, "trailing")) {
      len += 3;
    } else if (op == W_POLL && !strcmp(mode, "short")) {
      len -= 8;
    } else if (op == W_POLL && !strcmp(mode, "count")) {
      body[1] = UINT64_MAX; /* more payloads than there are bytes */
    } else if (op == W_POLL && !strcmp(mode, "twice")) {
      body[0] = 1, len += sizeof body[0]; /* committed, the empty value */
    } else if (op == W_POLL && !strcmp(mode, "payload")) {
      body[1] = 1, body[2] = (1 << 20) + 1, len += sizeof body[0] + (1 << 20) + 1; /* one byte above max_payload */
    } else if (op == W_POLL && !strcmp(mode, "hangup")) {
      return 0;
    } else if (op == W_POLL && !strcmp(mode, "silent")) {
      for (;;) pause();
    }
    w_send(fd, W_MAGIC, W_RESULT, len, body, len);
  }
}

static bool has(const char *text, const char *what) { return strstr(text, what) != NULL; }

/* The first calls of node 0 through a driver whose host program is this test in the mode `bad`. */
struct bad_run {
  struct step_result propose, poll1, poll2;
  char setup[400];
};

static struct bad_run with_bad_host(const char *bad, const struct isolated_opts *base) {
  struct bad_run b;
  setenv("TEST_BAD_HOST", bad, 1);
  struct protocol p = driver_isolated_create(base);
  p.node_init(p.self, 0);
  b.propose = p.propose(p.self, 0, val(0));
  b.poll1 = p.poll(p.self, 0, 1);
  b.poll2 = p.poll(p.self, 0, 2);
  p.destroy(p.self);
  unsetenv("TEST_BAD_HOST");
  const char *e = driver_isolated_take_setup_error();
  snprintf(b.setup, sizeof b.setup, "%s", e ? e : "");
  return b;
}

static void bad_run_free(struct bad_run *b) {
  step_result_free(&b->propose);
  step_result_free(&b->poll1);
  step_result_free(&b->poll2);
}

int main(int argc, char **argv) {
  if (argc >= 3 && !strcmp(argv[1], "protocol-host")) {
    const char *bad = getenv("TEST_BAD_HOST");
    return bad && *bad ? bad_host(bad, atoi(argv[2])) : driver_host_main(argc - 2, argv + 2);
  }
  char self[1024];
  snprintf(self, sizeof self, "%s", argv[0]);
  snprintf(lib_path, sizeof lib_path, "%s/libtoyglue.so", dirname(self));
  char err[256];

  T_SECTION("driver: loading a protocol library");
  T_CHECK("a missing file is an error with a message", protocol_lib_open("/nonexistent/libprotocol.so", err, sizeof err) == NULL && strstr(err, "cannot load") != NULL);
  T_CHECK("a library without the glue interface is refused", protocol_lib_open("libm.so.6", err, sizeof err) == NULL && strstr(err, "glue_") != NULL);
  struct protocol_lib *lib = protocol_lib_open(lib_path, err, sizeof err);
  T_CHECK("the toy library loads", lib != NULL);
  if (!lib) {
    printf("    %s\n", err);
    return T_DONE();
  }
  T_CHECK("it describes itself", strstr(protocol_lib_describe(lib), "toy") != NULL);
  struct protocol_lib *builtin = protocol_lib_open("toy", err, sizeof err);
  T_CHECK("the built-in toy protocol needs no file", builtin != NULL);

  T_SECTION("driver: handlers and the poll cycle (4 nodes of the toy protocol, by hand)");
  struct protocol_session *s = protocol_session_new(lib, 4, 3, 2, 1000);
  struct driver_opts opts = {.call_budget_ns = 1000000000, .max_payload = 1 << 20};
  struct protocol p = driver_create(s, &opts);
  T_CHECK("an honest driver restricts no functionality datagram", p.func_allow == NULL);
  struct step_result r = p.poll(p.self, 0, 0);
  T_CHECK("a node that was not initialised does nothing", r.abi_calls == 0 && r.n_payloads == 0);
  step_result_free(&r);
  uint64_t fp1 = run_to_commit(&p, true);
  T_CHECK_INT("four states are alive", protocol_lib_live_states(lib), 4);
  p.node_drop(p.self, 2);
  T_CHECK_INT("dropping a node releases its state", protocol_lib_live_states(lib), 3);
  r = p.poll(p.self, 2, 0);
  T_CHECK("a dropped node does nothing", r.abi_calls == 0);
  step_result_free(&r);
  p.destroy(p.self);
  T_CHECK_INT("destroying the driver releases every state exactly once", protocol_lib_live_states(lib), 0);

  T_SECTION("driver: determinism and independence");
  struct protocol p2 = driver_create(s, &opts), p3 = driver_create(s, &opts);
  uint64_t fp2 = run_to_commit(&p2, false);
  T_CHECK("the same inputs give the same outputs", fp1 == fp2);
  p3.node_init(p3.self, 0);
  r = p3.poll(p3.self, 0, 0);
  T_CHECK("a second driver on the same session has its own states", r.n_payloads == 0 && r.reqs.n_activate == 0 && protocol_lib_live_states(lib) == 5);
  step_result_free(&r);
  p2.destroy(p2.self);
  p3.destroy(p3.self);
  struct protocol_session *sb = protocol_session_new(builtin, 4, 3, 2, 1000);
  struct protocol pb = driver_create(sb, &opts);
  T_CHECK("the built-in toy protocol behaves like the shared library", run_to_commit(&pb, false) == fp1);
  pb.destroy(pb.self);
  T_CHECK_INT("... and releases its states", protocol_lib_live_states(builtin), 0);
  protocol_session_free(sb);
  protocol_session_free(s);

  T_SECTION("driver: runtime limits");
  s = protocol_session_new(lib, 4, 3, 2, 666004); /* node 0 sends a 3 MiB payload */
  p = driver_create(s, &opts);
  p.node_init(p.self, 0);
  r = step(p.propose(p.self, 0, val(0)), &p, 0);
  T_CHECK("a payload above max_payload is a protocol failure", r.failed && strstr(r.fail_reason, "max_payload") != NULL);
  T_CHECK("the oversized payload is not released, the others are", r.n_payloads == 1 && r.payloads[0].data.len == 17);
  step_result_free(&r);
  p.destroy(p.self);
  struct driver_opts unlimited = {0};
  p = driver_create(s, &unlimited);
  p.node_init(p.self, 0);
  r = step(p.propose(p.self, 0, val(0)), &p, 0);
  T_CHECK("without a limit the payload passes", !r.failed && r.n_payloads == 2 && r.payloads[1].data.len == (3u << 20));
  step_result_free(&r);
  p.destroy(p.self);
  protocol_session_free(s);

  s = protocol_session_new(lib, 4, 3, 2, 666003); /* every local step of node 0 takes 30 ms */
  struct driver_opts tight = {.call_budget_ns = 10 * 1000 * 1000};
  p = driver_create(s, &tight);
  p.node_init(p.self, 0);
  p.node_init(p.self, 1);
  r = p.poll(p.self, 0, 0);
  T_CHECK("a call above the budget that returns is a protocol failure", r.failed && strstr(r.fail_reason, "call_budget") != NULL && strstr(r.fail_reason, "localStep") != NULL);
  T_CHECK("its host time was measured", r.measured_ns >= 30 * 1000 * 1000);
  step_result_free(&r);
  r = p.poll(p.self, 1, 0);
  T_CHECK("a fast node is not affected", !r.failed);
  step_result_free(&r);
  p.destroy(p.self);
  protocol_session_free(s);

  T_CHECK_INT("a panic in a handler ends the process with status 1", in_child(child_panic), 1);
  int64_t t0 = wall_ns();
  T_CHECK_INT("a handler that never returns is stopped by the watchdog", in_child(child_hang), DRIVER_EXIT_BUDGET);
  T_CHECK("... after about four budgets, not later than a second", wall_ns() - t0 < 1000000000);

  /* ---- every node in a process of its own ---- */
  const char *tmp = t_temp_dir("simc-driver");
  char errlog[700];
  snprintf(errlog, sizeof errlog, "%s/stderr.txt", tmp);
  /* what the hosts print goes where the engine's standard error goes: here, into a file */
  fflush(stderr);
  int saved_stderr = dup(2), errfd = open(errlog, O_WRONLY | O_CREAT | O_TRUNC | O_APPEND, 0600);
  dup2(errfd, 2);
  close(errfd);

  T_SECTION("isolated driver: the same handlers and poll cycle, every node in its own process");
  struct isolated_opts io = {.library = lib_path, .n = 4, .q = 3, .w = 2, .asks_int_max = 1000, .driver = opts};
  struct protocol pi = driver_isolated_create(&io);
  T_CHECK("an honest driver restricts no functionality datagram", pi.func_allow == NULL);
  r = pi.poll(pi.self, 0, 0);
  T_CHECK("a node that was not initialised does nothing", r.abi_calls == 0 && r.n_payloads == 0 && !r.failed);
  step_result_free(&r);
  uint64_t fpi = run_to_commit(&pi, true);
  T_CHECK("the outputs are those of the driver in one process", fpi == fp1);
  pi.node_init(pi.self, 1);
  r = pi.poll(pi.self, 1, 0);
  T_CHECK("a node is initialised once", r.abi_calls == 7 && !r.failed);
  step_result_free(&r);
  pi.node_drop(pi.self, 2);
  r = pi.poll(pi.self, 2, 0);
  T_CHECK("a dropped node does nothing", r.abi_calls == 0 && !r.failed);
  step_result_free(&r);
  pi.destroy(pi.self);
  T_CHECK_INT("every host released its state", driver_isolated_take_leaks(), 0);
  T_CHECK("every host could be started", driver_isolated_take_setup_error() == NULL);
  io.library = "toy";
  pi = driver_isolated_create(&io);
  T_CHECK("the built-in toy protocol behaves the same", run_to_commit(&pi, false) == fp1);
  pi.destroy(pi.self);
  io.library = lib_path;

  T_SECTION("isolated driver: a host that fails is a failed step of its node");
  io.asks_int_max = 666001; /* node 0 exits with status 1 in handle_msg */
  pi = driver_isolated_create(&io);
  pi.node_init(pi.self, 0);
  pi.node_init(pi.self, 1);
  r = pi.deliver(pi.self, 0, 1, bytes_of("Hx", 2));
  T_CHECK("a panic: the step fails and says which node", r.failed && has(r.fail_reason, "the protocol code of node 0 aborted"));
  T_CHECK("... with the last words of its process", has(r.fail_reason, "toy: PANIC injected in handle_msg"));
  step_result_free(&r);
  r = pi.poll(pi.self, 0, 0);
  T_CHECK("the node stays failed", r.failed && has(r.fail_reason, "node 0 aborted") && r.abi_calls == 0);
  step_result_free(&r);
  r = pi.deliver(pi.self, 1, 0, bytes_of("Hx", 2));
  T_CHECK("the other nodes are not affected", !r.failed && r.abi_calls == 1);
  step_result_free(&r);
  /* a host writes into a pipe of its own; the engine's standard error is not a file the nodes share */
  char *logged = file_read(errlog, NULL);
  T_CHECK("what a host printed is not in the engine's log while other hosts run", logged && !has(logged, "PANIC"));
  free(logged);
  pi.destroy(pi.self);
  logged = file_read(errlog, NULL);
  T_CHECK("it is there once the driver is destroyed", logged && has(logged, "toy: PANIC injected in handle_msg"));
  free(logged);
  io.asks_int_max = 666002; /* node 0 never returns from handle_msg */
  io.driver.call_budget_ns = 20 * 1000 * 1000;
  pi = driver_isolated_create(&io);
  pi.node_init(pi.self, 0);
  t0 = wall_ns();
  r = pi.deliver(pi.self, 0, 1, bytes_of("Hx", 2));
  T_CHECK("a handler that never returns: the watchdog of the host ends it", r.failed && has(r.fail_reason, "call_budget: a handler call of node 0 did not return") &&
                                                                                 has(r.fail_reason, "handleMsg"));
  T_CHECK("... after about four budgets, not later than a second", wall_ns() - t0 < 1000000000);
  step_result_free(&r);
  pi.destroy(pi.self);
  io.asks_int_max = 666003; /* every local step of node 0 takes 30 ms */
  io.driver.call_budget_ns = 10 * 1000 * 1000;
  pi = driver_isolated_create(&io);
  pi.node_init(pi.self, 0);
  pi.node_init(pi.self, 1);
  r = pi.poll(pi.self, 0, 0);
  T_CHECK("a call above the budget that returns is a protocol failure", r.failed && has(r.fail_reason, "call_budget") && has(r.fail_reason, "localStep"));
  T_CHECK("the time the node took was measured by the engine", r.measured_ns >= 30 * 1000 * 1000);
  step_result_free(&r);
  r = pi.poll(pi.self, 1, 0);
  T_CHECK("a fast node is not affected", !r.failed);
  step_result_free(&r);
  pi.destroy(pi.self);
  io.asks_int_max = 666004; /* node 0 sends a 3 MiB payload */
  io.driver = opts;
  pi = driver_isolated_create(&io);
  pi.node_init(pi.self, 0);
  r = step(pi.propose(pi.self, 0, val(0)), &pi, 0);
  T_CHECK("a payload above max_payload is a protocol failure", r.failed && has(r.fail_reason, "max_payload") && r.n_payloads == 1 && r.payloads[0].data.len == 17);
  step_result_free(&r);
  pi.destroy(pi.self);
  io.driver.max_payload = 0;
  pi = driver_isolated_create(&io);
  pi.node_init(pi.self, 0);
  r = step(pi.propose(pi.self, 0, val(0)), &pi, 0);
  T_CHECK("without a limit a payload of 3 MiB crosses the processes", !r.failed && r.n_payloads == 2 && r.payloads[1].data.len == (3u << 20));
  step_result_free(&r);
  uint8_t *big = xcalloc(1, 5u << 20);
  big[0] = 'H';
  r = pi.deliver(pi.self, 0, 1, bytes_of(big, 5u << 20));
  T_CHECK("... and so does a message of 5 MiB", !r.failed && r.abi_calls == 1);
  step_result_free(&r);
  free(big);
  pi.destroy(pi.self);
  T_CHECK_INT("the states of the failed hosts are not counted as leaks", driver_isolated_take_leaks(), 0);
  T_CHECK("none of this was a failure to start a host", driver_isolated_take_setup_error() == NULL);
  io.driver = opts;
  io.asks_int_max = 1000;

  T_SECTION("isolated driver: a host is not trusted");
  static const struct {
    const char *mode, *what, *reason;
    int at; /* the call that fails: 0 propose, 1 the first poll, 2 the second */
  } bad[] = {
      {"garbage", "an answer that is no frame", "sent a malformed result", 1},
      {"huge", "an answer announced as 1 TiB", "sent a malformed result", 1},
      {"trailing", "a result with bytes after its end", "sent a malformed result", 1},
      {"short", "a result that ends too early", "sent a malformed result", 1},
      {"count", "a list longer than the result", "sent a malformed result", 1},
      {"handler-output", "a handler that sends a payload", "sent a malformed result", 0},
      {"twice", "a node that returns twice", "sent a malformed result", 2},
      {"hangup", "a host that leaves", "the process of node 0 exited with status 0", 1},
  };
  for (size_t k = 0; k < sizeof bad / sizeof bad[0]; k++) {
    struct bad_run b = with_bad_host(bad[k].mode, &io);
    const struct step_result *calls[3] = {&b.propose, &b.poll1, &b.poll2};
    bool ok = b.setup[0] == 0;
    for (int c = 0; c < 3; c++) ok = ok && (c < bad[k].at ? !calls[c]->failed : calls[c]->failed && has(calls[c]->fail_reason, bad[k].reason));
    T_CHECK(bad[k].what, ok);
    if (!ok) printf("    %s: propose \"%s\", poll \"%s\", poll \"%s\", setup \"%s\"\n", bad[k].mode, b.propose.fail_reason, b.poll1.fail_reason, b.poll2.fail_reason, b.setup);
    bad_run_free(&b);
  }
  struct bad_run b = with_bad_host("twice", &io);
  T_CHECK("the first return of a node is taken", b.poll1.committed && b.poll1.abi_calls == 9 && !b.poll2.committed);
  bad_run_free(&b);
  b = with_bad_host("payload", &io);
  T_CHECK("the engine checks max_payload itself", !b.propose.failed && b.poll1.failed && has(b.poll1.fail_reason, "max_payload: node 0 sent a payload of 1048577 bytes") && b.poll1.n_payloads == 0);
  bad_run_free(&b);
  struct isolated_opts quick = io;
  quick.driver.call_budget_ns = 5 * 1000 * 1000;
  t0 = wall_ns();
  b = with_bad_host("silent", &quick);
  T_CHECK("a host that does not answer and does not stop itself is stopped by the engine", !b.propose.failed && b.poll1.failed && has(b.poll1.fail_reason, "call_budget: node 0 did not answer"));
  T_CHECK("... within a few seconds", wall_ns() - t0 < 5000000000);
  bad_run_free(&b);

  T_SECTION("isolated driver: a host that cannot be started is an error of the run");
  b = with_bad_host("version", &io);
  T_CHECK("a host program of another version", b.propose.failed && has(b.propose.fail_reason, "the simulator could not start the process of node 0") &&
                                                    has(b.setup, "is not the node host of this simulator"));
  bad_run_free(&b);
  b = with_bad_host("no-library", &io);
  T_CHECK("a host that cannot load the library", b.propose.failed && has(b.setup, "cannot load it"));
  bad_run_free(&b);
  b = with_bad_host("dies-loading", &io);
  T_CHECK("a host that dies while it loads the library is a failure of the protocol: a library can run code when it is loaded",
          b.propose.failed && has(b.propose.fail_reason, "the process of node 0 exited with status 9") && b.setup[0] == 0);
  bad_run_free(&b);
  b = with_bad_host("false-alarm", &io);
  T_CHECK("once protocol code runs, its claim that the simulator failed is a failure of the protocol",
          b.propose.failed && has(b.propose.fail_reason, "the protocol library did not start for node 0: cannot load it") && b.setup[0] == 0);
  bad_run_free(&b);
  b = with_bad_host("dies-starting", &io);
  T_CHECK("... and so is its death while it starts", b.propose.failed && has(b.propose.fail_reason, "the protocol code of node 0 aborted") && b.setup[0] == 0);
  bad_run_free(&b);
  struct isolated_opts wrong = io;
  wrong.host_program = "/bin/true";
  b = with_bad_host("", &wrong);
  T_CHECK("a program that is no node host", b.propose.failed && b.poll1.failed && has(b.setup, "/bin/true is not the node host"));
  bad_run_free(&b);
  wrong.host_program = "/nonexistent/sim";
  b = with_bad_host("", &wrong);
  T_CHECK("a program that does not exist", b.propose.failed && has(b.setup, "/nonexistent/sim is not the node host"));
  bad_run_free(&b);
  wrong = io;
  wrong.library = "/nonexistent/libprotocol.so";
  b = with_bad_host("", &wrong);
  T_CHECK("a library that cannot be loaded", b.propose.failed && has(b.propose.fail_reason, "could not start") && has(b.setup, "cannot load /nonexistent/libprotocol.so"));
  bad_run_free(&b);
  b = with_bad_host("", &io);
  T_CHECK("once the error is taken, hosts are started again", !b.propose.failed && !b.poll1.failed && b.setup[0] == 0);
  bad_run_free(&b);

  T_SECTION("isolated driver: confined hosts");
  io.confine = true;
  if (confine_available()) {
    pi = driver_isolated_create(&io);
    T_CHECK("a confined host runs the protocol as before", run_to_commit(&pi, false) == fp1);
    pi.destroy(pi.self);
    T_CHECK("... and releases its state", driver_isolated_take_leaks() == 0 && driver_isolated_take_setup_error() == NULL);
    io.asks_int_max = 666002;
    io.driver.call_budget_ns = 20 * 1000 * 1000;
    pi = driver_isolated_create(&io);
    pi.node_init(pi.self, 0);
    r = pi.deliver(pi.self, 0, 1, bytes_of("Hx", 2));
    T_CHECK("its watchdog still works", r.failed && has(r.fail_reason, "call_budget: a handler call of node 0 did not return"));
    step_result_free(&r);
    pi.destroy(pi.self);
    io.driver = opts;
  } else {
    printf("  (this system cannot confine a process: the confined hosts are not tested)\n");
    pi = driver_isolated_create(&io);
    pi.node_init(pi.self, 0);
    r = pi.poll(pi.self, 0, 0);
    T_CHECK("where a process cannot be confined, a confined host does not start", r.failed && driver_isolated_take_setup_error() != NULL);
    step_result_free(&r);
    pi.destroy(pi.self);
  }

  fflush(stderr);
  dup2(saved_stderr, 2);
  close(saved_stderr);
  protocol_lib_close(lib);
  protocol_lib_close(builtin);
  return T_DONE();
}
