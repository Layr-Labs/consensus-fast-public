/* The simulation core as a whole (docs/architecture.md 3.7): scheduler, node runtime and engine run
 * executions of the toy protocol in 160 random environments, and the contracts of section 4 that the
 * core is responsible for are checked on every event of every one of them.
 *
 * The engine's own test (engine/test_engine.c) pins hand-derived numbers for a few fixed
 * environments. This one varies everything around the core at once: system size, propagation delay,
 * bandwidth, computation cost, sharing rounds, input size, timer period, delay spikes, partitions,
 * held messages, FIFO links, CPU speeds, and a node that crashes or never starts.
 * In each environment:
 *
 *   contract 2   the same environment and seeds give the same events (run twice, compare)
 *   contract 3   a datagram enters an inbox no earlier than its send time plus the propagation delay;
 *                payloads, requests and commits appear only at the end of a step
 *   contract 4   one step at a time per node; callbacks before anything else
 *   contract 7   the execution ends with a reason; without a crash it is `done` and every node
 *                returned the same input value
 *   contract 11  a live node begins a step at least every (cost of its last step + poll_period)
 *
 * and no node acts after it crashed. The observer is defined here, so the test does not depend on
 * src/observers. */
#include "common/rng.h"
#include "common/test_util.h"
#include "common/util.h"
#include "protocol_layer/driver/driver.h"
#include "resource_models/compute/compute.h"
#include "resource_models/functionality/func.h"
#include "resource_models/network/network.h"
#include "resource_models/size/size.h"
#include "scenario_layer/scenario/scenario.h"
#include "scenario_layer/workload/workload.h"
#include "simulator_core/engine/engine.h"

#define MS SIM_NS_PER_MS
#define US 1000LL
#define MAXN 8

/* ---- one random environment ---- */

struct env {
  int n, f;
  struct network_params net;
  struct compute_params comp;
  int rounds;
  struct workload_params work;
  bool spike, partition, hold, fifo, speeds;
  sim_time spike_delta, part_from, part_to, hold_delay;
  double cpu_speed[MAXN];
  sim_time poll_period, t_max;
  int crash_node; /* -1 = none */
  sim_time crash_at;
  uint64_t seed;
};

static struct env random_env(struct rng *g, uint64_t seed) {
  static const int64_t bws[] = {0, 100000, 1000000, 10000000, 100000000};
  static const sim_time polls[] = {1 * MS, 5 * MS, 20 * MS};
  static const double factors[] = {0.25, 0.5, 1.0, 2.0};
  struct env e;
  memset(&e, 0, sizeof e);
  e.seed = seed;
  e.f = 1 + (int)rng_below(g, 2);
  e.n = 3 * e.f + 1;
  e.net.delta = 1 * MS + (sim_time)rng_below(g, 80 * MS);
  e.net.bw_up = bws[rng_below(g, 5)];
  e.net.bw_down = rng_below(g, 2) ? e.net.bw_up : bws[rng_below(g, 5)];
  if (rng_below(g, 3)) {
    e.comp.model = COMPUTE_TABLE;
    e.comp.c_msg = (sim_time)rng_below(g, 200 * US);
    e.comp.c_poll = (sim_time)rng_below(g, 50 * US);
    e.comp.c_out = (sim_time)rng_below(g, 20 * US);
    e.comp.c_prim[PRIM_ASKS_SHARE] = (sim_time)rng_below(g, 100 * US);
    e.comp.c_prim[PRIM_HASH] = (sim_time)rng_below(g, 2 * US);
  } else {
    e.comp.model = COMPUTE_ZERO;
  }
  e.rounds = 1 + (int)rng_below(g, 3);
  e.work.inputs = INPUTS_DISTINCT;
  e.work.input_size = 16 + (sim_bytes)rng_below(g, 600);
  e.spike = rng_below(g, 3) == 0;
  e.spike_delta = (sim_time)rng_below(g, 100 * MS);
  e.partition = rng_below(g, 3) == 0;
  e.part_from = (sim_time)rng_below(g, 100 * MS);
  e.part_to = e.part_from + 1 + (sim_time)rng_below(g, 300 * MS);
  e.hold = rng_below(g, 3) == 0;
  e.hold_delay = (sim_time)rng_below(g, 200 * MS);
  e.fifo = rng_below(g, 2) == 0;
  e.speeds = rng_below(g, 3) == 0;
  for (int i = 0; i < MAXN; i++) e.cpu_speed[i] = factors[rng_below(g, 4)];
  e.poll_period = polls[rng_below(g, 3)];
  e.t_max = 60 * SIM_NS_PER_S;
  e.crash_node = -1;
  if (rng_below(g, 5) == 0) {
    e.crash_node = (int)rng_below(g, (uint64_t)e.n);
    e.crash_at = rng_below(g, 2) ? 0 : 1 + (sim_time)rng_below(g, 300 * MS);
    e.t_max = 2 * SIM_NS_PER_S; /* the toy protocol waits for every node */
  }
  return e;
}

/* ---- the observer: checks every event ---- */

struct rec {
  const struct env *env;
  uint64_t hash;
  sim_time last_time;
  bool order_ok, cpu_ok, emit_ok, causal_ok, cb_ok, gap_ok, crash_ok;
  bool busy[MAXN], started[MAXN], crashed[MAXN];
  sim_time begin[MAXN], cost[MAXN], busy_until[MAXN];
  int pending_cb[MAXN];
  sim_time proposed[MAXN], commit[MAXN];
  int commit_id[MAXN];
  int sent[DG_CLASSES], delivered[DG_CLASSES], dropped;
  int64_t steps;
};

static void rec_on(void *self, sim_time now, const struct event *e) {
  struct rec *r = self;
  const struct env *env = r->env;
  uint64_t h[6] = {(uint64_t)now, (uint64_t)e->kind, (uint64_t)e->node, (uint64_t)e->peer, (uint64_t)e->cls, e->id};
  r->hash = bytes_fnv(r->hash ? r->hash : BYTES_FNV_INIT, h, sizeof h);
  r->hash = bytes_fnv(r->hash, &e->size, sizeof e->size);
  r->hash = bytes_fnv(r->hash, &e->t0, sizeof e->t0);
  if (e->kind != EV_CPU_BEGIN) r->hash = bytes_fnv(r->hash, &e->num, sizeof e->num); /* there num is host time */
  r->hash = bytes_fnv(r->hash, e->value.ptr, e->value.len);
  if (now < r->last_time) r->order_ok = false;
  r->last_time = now;
  sim_node i = e->node;
  if (i < 0 || i >= env->n) {
    r->order_ok = false;
    return;
  }
  /* a crashed node does nothing; inputs are still announced for it and datagrams to it are dropped */
  if (r->crashed[i] && e->kind != EV_ASSIGNED && e->kind != EV_DROPPED && e->kind != EV_FUNC_REVEAL) r->crash_ok = false;
  switch (e->kind) {
    case EV_PROPOSED: r->proposed[i] = now; break;
    case EV_SENT:
      r->sent[e->cls]++;
      if (e->t0 < now + env->net.delta) r->causal_ok = false; /* t0: arrival at the receiver's link */
      if (r->crashed[e->peer] && false) r->crash_ok = false;  /* sending to a crashed node is allowed */
      break;
    case EV_DELIVERED:
      r->delivered[e->cls]++;
      if (now < e->t0 + env->net.delta) r->causal_ok = false; /* t0: the send time */
      break;
    case EV_DROPPED:
      r->dropped++;
      if (!r->crashed[i]) r->crash_ok = false; /* only a crashed receiver drops */
      break;
    case EV_CPU_BEGIN:
      r->steps++;
      if (r->busy[i]) r->cpu_ok = false;
      /* fair trace: the previous step, then at most one timer period */
      if (r->started[i] ? now - r->begin[i] > r->cost[i] + env->poll_period : now > env->poll_period) r->gap_ok = false;
      r->started[i] = true;
      r->busy[i] = true;
      r->begin[i] = now;
      r->cost[i] = e->t0;
      r->busy_until[i] = now + e->t0;
      if (e->t0 < 0) r->cpu_ok = false;
      if (e->cls != STEP_CALLBACK && r->pending_cb[i] > 0) r->cb_ok = false;
      break;
    case EV_CPU_DONE:
      if (!r->busy[i] || now != r->busy_until[i]) r->cpu_ok = false;
      r->busy[i] = false;
      break;
    case EV_EMITTED:
    case EV_FUNC_REQUEST:
    case EV_COMMITTED:
    case EV_RETURNED:
      if (r->busy[i] || now != r->busy_until[i]) r->emit_ok = false;
      if (e->kind == EV_COMMITTED) {
        if (r->commit[i] != SIM_TIME_NEVER) r->emit_ok = false; /* a node commits once */
        r->commit[i] = now;
        r->commit_id[i] = e->value.len >= 4 ? e->value.ptr[3] : -1;
      }
      break;
    case EV_FUNC_REVEAL: r->pending_cb[i]++; break;
    case EV_FUNC_DELIVERED:
      r->pending_cb[i]--;
      if (now < e->t0) r->causal_ok = false; /* t0: the time the callback became due */
      break;
    case EV_CRASHED: r->crashed[i] = true; break;
    default: break;
  }
}

static void rec_reset(struct rec *r, const struct env *env) {
  memset(r, 0, sizeof *r);
  r->env = env;
  for (int i = 0; i < MAXN; i++) r->proposed[i] = r->commit[i] = SIM_TIME_NEVER, r->commit_id[i] = -1;
  r->order_ok = r->cpu_ok = r->emit_ok = r->causal_ok = r->cb_ok = r->gap_ok = r->crash_ok = true;
}

/* ---- one execution in an environment ---- */

static struct result_run run(const struct env *e, struct rec *rec) {
  static struct protocol_lib *lib;
  char err[200];
  if (!lib) lib = protocol_lib_open("toy", err, sizeof err);
  int q = 2 * e->f + 1, w = e->f + 1;
  bool faulty[MAXN] = {false};
  struct crash_event crash = {.node = e->crash_node, .at = e->crash_at};
  if (e->crash_node >= 0) faulty[e->crash_node] = true;

  struct protocol_session *session = protocol_session_new(lib, e->n, q, w, 1000);
  struct driver_opts dopts = {.call_budget_ns = 0, .max_payload = 1 << 20};
  struct protocol proto = driver_create(session, &dopts);
  struct func_params fp = {.asks_int_max = 1000, .asks_share_bytes = 64, .asks_deal_rounds = e->rounds, .asks_recon_bytes = 64};
  int group[MAXN];
  for (int i = 0; i < MAXN; i++) group[i] = i % 2;
  struct scenario_window win[2];
  size_t n_win = 0;
  if (e->spike) {
    struct scenario_window s = {.kind = WIN_SPIKE, .from = 0, .to = 300 * MS, .delta = e->spike_delta, .links = LINKS_ALL};
    win[n_win++] = s;
  }
  if (e->partition) {
    struct scenario_window p = {.kind = WIN_PARTITION, .from = e->part_from, .to = e->part_to, .group = group};
    win[n_win++] = p;
  }
  struct scenario_params scp = {.windows = win, .n_windows = n_win, .fifo = e->fifo, .cpu_speed = e->speeds ? (double *)e->cpu_speed : NULL};
  if (e->hold) {
    struct scenario_hold hold = {.enabled = true, .frac = 0.5, .parity = HOLD_ODD, .delay = e->hold_delay};
    scp.hold = hold;
  }
  uint64_t seeds[SIM_STREAMS];
  for (int k = 0; k < SIM_STREAMS; k++) seeds[k] = rng_derive(e->seed, 0, (uint64_t)k);
  struct network net = network_create(&e->net, e->n, seeds[STREAM_NETWORK]);
  struct size size = size_create(&(struct size_params){.header = 0});
  struct compute comp = compute_create(&e->comp);
  struct func_servers func = func_create(&fp, e->n, q, w, faulty, seeds[STREAM_FUNCTIONALITY]);
  struct workload work = workload_create(&e->work, e->n, faulty, seeds[STREAM_WORKLOAD]);
  struct scenario scen = scenario_create(&scp, e->n, faulty, seeds[STREAM_SCENARIO]);
  rec_reset(rec, e);
  struct observer obs = {.self = rec, .on = rec_on};
  struct engine_deps deps = {.protocol = &proto, .network = &net, .size = &size, .compute = &comp, .func = &func, .workload = &work, .scenario = &scen,
                             .observers = &obs, .n_observers = 1, .crashes = &crash, .n_crashes = e->crash_node >= 0 ? 1 : 0, .faulty = faulty};
  struct engine_limits lim = {.t_max = e->t_max, .e_max = 50000000, .poll_period = e->poll_period, .call_budget_ns = 0, .max_payload = 1 << 20};
  struct result_run r = engine_run(&deps, 0, seeds, e->n, e->f, &lim);
  proto.destroy(proto.self);
  net.destroy(net.self);
  size.destroy(size.self);
  comp.destroy(comp.self);
  func.destroy(func.self);
  work.destroy(work.self);
  scen.destroy(scen.self);
  protocol_session_free(session);
  return r;
}

static void describe(const struct env *e) {
  printf("    environment %llu: n=%d delta=%.3fms bw=%lld/%lld cost=%s rounds=%d input=%lldB poll=%lldms%s%s%s%s%s", (unsigned long long)e->seed, e->n,
         (double)e->net.delta / 1e6, (long long)e->net.bw_up, (long long)e->net.bw_down, e->comp.model == COMPUTE_ZERO ? "zero" : "table",
         e->rounds, (long long)e->work.input_size, (long long)(e->poll_period / MS), e->spike ? " spike" : "",
         e->partition ? " partition" : "", e->hold ? " hold" : "", e->fifo ? " fifo" : "", e->speeds ? " speeds" : "");
  if (e->crash_node >= 0) printf(" crash(node %d at %.3fms)", e->crash_node, (double)e->crash_at / 1e6);
  printf("\n");
}

int main(void) {
  enum { ENVS = 160 };
  static struct rec rec, rec2;
  struct rng g;
  rng_seed(&g, 20261110);

  /* one flag per property: an environment that breaks one is printed, with its seed */
  int bad_order = 0, bad_cpu = 0, bad_emit = 0, bad_causal = 0, bad_cb = 0, bad_gap = 0, bad_crash = 0, bad_determinism = 0;
  int bad_end = 0, bad_agreement = 0, bad_bound = 0, bad_datagrams = 0, bad_never_started = 0;
  int n_plain = 0, n_crash = 0, n_done = 0, n_incomplete = 0, n7 = 0;
  int64_t steps = 0, events = 0;

  for (int k = 0; k < ENVS; k++) {
    struct env e = random_env(&g, 1000 + (uint64_t)k);
    struct result_run r = run(&e, &rec);
    struct result_run r2 = run(&e, &rec2);
    bool ok = true;
#define REQUIRE(counter, cond) \
  do {                         \
    if (!(cond)) {             \
      counter++;               \
      ok = false;              \
    }                          \
  } while (0)
    REQUIRE(bad_order, rec.order_ok);
    REQUIRE(bad_cpu, rec.cpu_ok);
    REQUIRE(bad_emit, rec.emit_ok);
    REQUIRE(bad_causal, rec.causal_ok);
    REQUIRE(bad_cb, rec.cb_ok);
    REQUIRE(bad_gap, rec.gap_ok);
    REQUIRE(bad_crash, rec.crash_ok);
    REQUIRE(bad_determinism, rec.hash == rec2.hash && r.events == r2.events && r.t_end == r2.t_end && !strcmp(r.reason, r2.reason));
    REQUIRE(bad_datagrams, rec.delivered[DG_PROTOCOL] <= rec.sent[DG_PROTOCOL] && rec.delivered[DG_ASKS_SHARE] <= rec.sent[DG_ASKS_SHARE] &&
                               rec.delivered[DG_ASKS_RECON] <= rec.sent[DG_ASKS_RECON] && (e.crash_node >= 0 || rec.dropped == 0));

    /* how the execution ended */
    bool done = !strcmp(r.reason, "done");
    sim_time last_commit = 0, last_start = 0;
    int committed = 0, live = 0, value = -1;
    bool same = true;
    for (int i = 0; i < e.n; i++) {
      if (i == e.crash_node) continue;
      live++;
      if (rec.proposed[i] > last_start) last_start = rec.proposed[i];
      if (rec.commit[i] == SIM_TIME_NEVER) continue;
      committed++;
      if (rec.commit[i] > last_commit) last_commit = rec.commit[i];
      if (value < 0) value = rec.commit_id[i];
      if (rec.commit_id[i] != value) same = false;
    }
    if (e.crash_node < 0) {
      n_plain++;
      /* every node is honest and every message is released: the protocol must finish */
      REQUIRE(bad_end, done && r.completed && committed == e.n && r.t_end == last_commit);
      /* its pattern: the deals need `rounds` delays after the last start, the reconstruction one more */
      for (int i = 0; i < e.n; i++) REQUIRE(bad_bound, rec.commit[i] >= last_start + (e.rounds + 1) * e.net.delta);
    } else {
      n_crash++;
      REQUIRE(bad_end, done ? (r.completed && committed == live && r.t_end == last_commit) : (!r.completed && (!strcmp(r.reason, "t_max") || !strcmp(r.reason, "starved"))));
      /* nothing of a node that never started reaches the others: they cannot finish */
      if (e.crash_at == 0) REQUIRE(bad_never_started, !done && committed == 0 && rec.commit[e.crash_node] == SIM_TIME_NEVER && rec.proposed[e.crash_node] == SIM_TIME_NEVER);
    }
    REQUIRE(bad_agreement, same && (committed == 0 || (value >= 0 && value < e.n)));
    if (done) n_done++;
    else n_incomplete++;
    if (e.n == 7) n7++;
    steps += rec.steps;
    events += r.events;
    if (!ok) describe(&e);
    result_run_free(&r);
    result_run_free(&r2);
  }

  T_SECTION("simulation core: 160 random environments, each run twice");
  printf("    %d without a crash, %d with a node that crashes or never starts; %d with seven nodes; %d ended `done`, %d did not; %lld steps, %lld events\n", n_plain,
         n_crash, n7, n_done, n_incomplete, (long long)steps, (long long)events);
  T_CHECK("the generator covers both kinds of environment and both sizes", n_plain >= 100 && n_crash >= 15 && n7 >= 40 && n_incomplete >= 5);
  T_CHECK_INT("contract 2: the same environment and seeds give the same events", bad_determinism, 0);
  T_CHECK_INT("events are in time order", bad_order, 0);
  T_CHECK_INT("contract 3: no datagram is faster than the propagation delay, no callback earlier than due", bad_causal, 0);
  T_CHECK_INT("contract 3: payloads, requests and commits appear only when a step ends; a node commits once", bad_emit, 0);
  T_CHECK_INT("contract 4: one step at a time per node, ending exactly its cost after it began", bad_cpu, 0);
  T_CHECK_INT("contract 4: a waiting callback is handled before anything else", bad_cb, 0);
  T_CHECK_INT("contract 11: a live node begins a step within (cost of its last step + poll_period)", bad_gap, 0);
  T_CHECK_INT("contract 7: without a crash the execution is `done` and ends at the last commit; with one it has a reason", bad_end, 0);
  T_CHECK_INT("every node that returns, returns the same input value", bad_agreement, 0);
  T_CHECK_INT("no node returns before (rounds + 1) delays after the last start", bad_bound, 0);
  T_CHECK_INT("a crashed node does nothing; only a crashed receiver drops datagrams", bad_crash, 0);
  T_CHECK_INT("when a node never starts, nobody returns", bad_never_started, 0);
  T_CHECK_INT("datagrams delivered never exceed datagrams sent", bad_datagrams, 0);
  return T_DONE();
}
