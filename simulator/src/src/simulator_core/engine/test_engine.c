/* Tests of the engine with the toy protocol and the real resource models: the lock-step oracle (the
 * exact commit time derived by hand), determinism, causality and the single CPU of a node, the timer
 * poll, crashes, the end reasons, destination masks, the CPU speed factor. Observations are taken by
 * a recording observer defined here, so the test does not depend on src/observers. */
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

#define D (50 * SIM_NS_PER_MS) /* the propagation delay of every test */
enum { N = 4 };

/* ---- a recording observer ---- */

struct rec {
  int count[EV_KINDS];
  sim_time commit[16], proposed[16];
  uint8_t commit_first_byte[16];
  uint64_t hash; /* over every event: the determinism witness */
  int sent[DG_CLASSES], delivered[DG_CLASSES], dropped;
  int steps[16][STEP_KINDS];
  bool busy[16];
  sim_time busy_until[16], last_time;
  bool cpu_ok, causal_ok, order_ok, emit_ok;
  int sent_to[16][16][DG_CLASSES];
  sim_time max_cost, last_cost;
  int callbacks_before_msgs_violations, pending_cb[16];
  sim_time first_bare_poll, last_event[16];
};

static void rec_on(void *self, sim_time now, const struct event *e) {
  struct rec *r = self;
  r->count[e->kind]++;
  uint64_t h[6] = {(uint64_t)now, (uint64_t)e->kind, (uint64_t)e->node, (uint64_t)e->peer, (uint64_t)e->cls, e->id};
  r->hash = bytes_fnv(r->hash ? r->hash : BYTES_FNV_INIT, h, sizeof h);
  r->hash = bytes_fnv(r->hash, &e->size, sizeof e->size);
  if (e->kind != EV_CPU_BEGIN) r->hash = bytes_fnv(r->hash, &e->num, sizeof e->num); /* there num is host time */
  r->hash = bytes_fnv(r->hash, e->value.ptr, e->value.len);
  if (now < r->last_time) r->order_ok = false;
  r->last_time = now;
  sim_node i = e->node;
  switch (e->kind) {
    case EV_PROPOSED: r->proposed[i] = now; break;
    case EV_COMMITTED:
      r->commit[i] = now;
      r->commit_first_byte[i] = e->value.len >= 4 ? e->value.ptr[3] : 0xff;
      break;
    case EV_SENT:
      r->sent[e->cls]++;
      r->sent_to[i][e->peer][e->cls]++;
      if (e->t0 < now + D) r->causal_ok = false; /* arrival at the link is at least a propagation delay later */
      break;
    case EV_DELIVERED:
      r->delivered[e->cls]++;
      if (now < e->t0 + D) r->causal_ok = false; /* e->t0 is the send time here */
      break;
    case EV_DROPPED: r->dropped++; break;
    case EV_CPU_BEGIN:
      if (r->busy[i]) r->cpu_ok = false; /* one step at a time */
      r->busy[i] = true;
      r->busy_until[i] = now + e->t0;
      r->steps[i][e->cls]++;
      if (e->t0 > r->max_cost) r->max_cost = e->t0;
      r->last_cost = e->t0;
      if (e->cls != STEP_CALLBACK && r->pending_cb[i] > 0) r->callbacks_before_msgs_violations++;
      if (e->cls == STEP_POLL && r->first_bare_poll < 0) r->first_bare_poll = now;
      break;
    case EV_CPU_DONE:
      if (!r->busy[i] || now != r->busy_until[i]) r->cpu_ok = false;
      r->busy[i] = false;
      break;
    case EV_EMITTED:
    case EV_FUNC_REQUEST:
      /* outputs appear only at the end of a step of that node */
      if (r->busy[i] || now != r->busy_until[i]) r->emit_ok = false;
      break;
    case EV_FUNC_REVEAL: r->pending_cb[i]++; break;
    case EV_FUNC_DELIVERED: r->pending_cb[i]--; break;
    default: break;
  }
  r->last_event[i] = now;
}

static void rec_reset(struct rec *r) {
  memset(r, 0, sizeof *r);
  for (int i = 0; i < 16; i++) r->commit[i] = r->proposed[i] = SIM_TIME_NEVER;
  r->cpu_ok = r->causal_ok = r->order_ok = r->emit_ok = true;
  r->first_bare_poll = -1;
}

/* ---- one execution of the toy protocol ---- */

struct setup {
  int n;
  struct network_params net;
  struct compute_params comp;
  struct engine_limits lim;
  uint64_t magic;                /* asks_int_max of the session; 1000 unless a toy fault is injected */
  const struct crash_event *crashes;
  size_t n_crashes;
  const double *cpu_speed;
  const uint8_t *payload_allow0; /* mask put on every payload of node 0 */
  const uint8_t *func_allow0;    /* mask of node 0's functionality datagrams */
  uint64_t protocol_seed;
};

static struct setup lockstep(void) {
  struct setup s = {.n = N,
                    .net = {.delta = D, .bw_up = 0, .bw_down = 0},
                    .comp = {.model = COMPUTE_ZERO},
                    .lim = {.t_max = 10 * SIM_NS_PER_S, .e_max = 10000000, .poll_period = 5 * SIM_NS_PER_MS, .call_budget_ns = SIM_NS_PER_S, .max_payload = 1 << 20},
                    .magic = 1000};
  return s;
}

/* A wrapper that restricts what node 0 sends, as the adversary does for a faulty node. */
struct masked {
  struct protocol inner;
  const uint8_t *payload_allow0, *func_allow0;
};
static void mk_init(void *self, sim_node i) { ((struct masked *)self)->inner.node_init(((struct masked *)self)->inner.self, i); }
static struct step_result mk_propose(void *self, sim_node i, struct bytes v) { return ((struct masked *)self)->inner.propose(((struct masked *)self)->inner.self, i, v); }
static struct step_result mk_vote(void *self, sim_node i, struct bytes v) { return ((struct masked *)self)->inner.add_valid_vote(((struct masked *)self)->inner.self, i, v); }
static struct step_result mk_deliver(void *self, sim_node i, sim_node from, struct bytes p) { return ((struct masked *)self)->inner.deliver(((struct masked *)self)->inner.self, i, from, p); }
static struct step_result mk_deal(void *self, sim_node i, struct deal_id d) { return ((struct masked *)self)->inner.asks_deliv_deal(((struct masked *)self)->inner.self, i, d); }
static struct step_result mk_eval(void *self, sim_node i, struct eval_id e, uint64_t v) { return ((struct masked *)self)->inner.asks_deliv_eval(((struct masked *)self)->inner.self, i, e, v); }
static struct step_result mk_crh(void *self, sim_node i, struct bytes s, const uint8_t d[32]) { return ((struct masked *)self)->inner.crh_deliv_eval(((struct masked *)self)->inner.self, i, s, d); }
static struct step_result mk_poll(void *self, sim_node i, uint64_t rand) {
  struct masked *m = self;
  struct step_result r = m->inner.poll(m->inner.self, i, rand);
  if (i == 0 && m->payload_allow0)
    for (size_t k = 0; k < r.n_payloads; k++) r.payloads[k].allow = m->payload_allow0;
  return r;
}
static const uint8_t *mk_func_allow(void *self, sim_node src) { return src == 0 ? ((struct masked *)self)->func_allow0 : NULL; }
static void mk_drop(void *self, sim_node i) { ((struct masked *)self)->inner.node_drop(((struct masked *)self)->inner.self, i); }

static struct result_run run(const struct setup *s, struct rec *rec) {
  static struct protocol_lib *lib;
  char err[200];
  if (!lib) lib = protocol_lib_open("toy", err, sizeof err);
  struct protocol_session *session = protocol_session_new(lib, s->n, 3, 2, s->magic);
  struct driver_opts dopts = {.call_budget_ns = s->lim.call_budget_ns, .max_payload = s->lim.max_payload};
  struct masked m = {.inner = driver_create(session, &dopts), .payload_allow0 = s->payload_allow0, .func_allow0 = s->func_allow0};
  struct protocol proto = {.self = &m, .node_init = mk_init, .propose = mk_propose, .add_valid_vote = mk_vote, .deliver = mk_deliver, .asks_deliv_deal = mk_deal,
                           .asks_deliv_eval = mk_eval, .crh_deliv_eval = mk_crh, .poll = mk_poll, .func_allow = mk_func_allow, .node_drop = mk_drop};
  struct func_params fp = {.asks_int_max = 1000, .asks_share_bytes = 64, .asks_deal_rounds = 3, .asks_recon_bytes = 64};
  struct workload_params wp = {.inputs = INPUTS_DISTINCT, .input_size = 32};
  struct scenario_params scp = {.cpu_speed = (double *)s->cpu_speed};
  struct network net = network_create(&s->net, s->n, 1);
  struct size size = size_create(&(struct size_params){.header = 0});
  struct compute comp = compute_create(&s->comp);
  struct func_servers func = func_create(&fp, s->n, 3, 2, NULL, 7);
  struct workload work = workload_create(&wp, s->n, NULL, 3);
  struct scenario scen = scenario_create(&scp, s->n, NULL, 4);
  rec_reset(rec);
  struct observer obs = {.self = rec, .on = rec_on};
  struct engine_deps deps = {.protocol = &proto, .network = &net, .size = &size, .compute = &comp, .func = &func, .workload = &work, .scenario = &scen,
                             .observers = &obs, .n_observers = 1, .crashes = s->crashes, .n_crashes = s->n_crashes};
  uint64_t seeds[SIM_STREAMS] = {s->protocol_seed, 7, 3, 1, 4, 5, 6};
  struct result_run r = engine_run(&deps, 0, seeds, s->n, 1, &s->lim);
  m.inner.destroy(m.inner.self);
  net.destroy(net.self);
  size.destroy(size.self);
  comp.destroy(comp.self);
  func.destroy(func.self);
  work.destroy(work.self);
  scen.destroy(scen.self);
  protocol_session_free(session);
  return r;
}

static bool all_commit_at(const struct rec *r, int n, sim_time t) {
  for (int i = 0; i < n; i++)
    if (r->commit[i] != t) return false;
  return true;
}

int main(void) {
  static struct rec rec, rec2;
  struct setup s;
  struct result_run r;

  T_SECTION("engine: lock-step oracle (toy protocol, D = 50 ms, no cost, unlimited bandwidth)");
  /* By hand: every node proposes at 0 and its step releases HELLO, the activations and its deal. HELLO
   * and round 1 of every sharing arrive at D, round 2 at 2D, round 3 at 3D: every node learns the four
   * deals at 3D and its step releases the reconstruction requests, which reach every node at 4D: the
   * deals are revealed, the evaluations delivered, and every node commits at exactly 4D = 200 ms. */
  s = lockstep();
  r = run(&s, &rec);
  T_CHECK_STR("the execution completes", r.reason, "done");
  T_CHECK("completed, no failure detail", r.completed && r.detail[0] == 0);
  T_CHECK("every node proposes at time 0", rec.proposed[0] == 0 && rec.proposed[1] == 0 && rec.proposed[2] == 0 && rec.proposed[3] == 0);
  T_CHECK("every node commits at exactly 4 D", all_commit_at(&rec, N, 4 * D));
  T_CHECK_INT("the execution ends at the last commit", r.t_end, 4 * D);
  T_CHECK("all nodes commit the same value, one of the inputs", rec.commit_first_byte[0] == rec.commit_first_byte[1] && rec.commit_first_byte[1] == rec.commit_first_byte[2] &&
                                                                  rec.commit_first_byte[2] == rec.commit_first_byte[3] && rec.commit_first_byte[0] < N);
  /* datagrams: 4 HELLO broadcasts = 12; per deal 3 + 12 + 12 = 27 share datagrams, 4 deals = 108;
   * 4 nodes request the reconstruction of 4 deals, 3 datagrams each = 48 */
  T_CHECK_INT("12 protocol datagrams", rec.sent[DG_PROTOCOL], 12);
  T_CHECK_INT("108 share datagrams", rec.sent[DG_ASKS_SHARE], 108);
  T_CHECK_INT("48 reconstruction datagrams", rec.sent[DG_ASKS_RECON], 48);
  T_CHECK("every protocol and share datagram was delivered", rec.delivered[DG_PROTOCOL] == 12 && rec.delivered[DG_ASKS_SHARE] == 108 && rec.dropped == 0);
  T_CHECK_INT("four payloads emitted and self-delivered", rec.count[EV_EMITTED] * 10 + rec.count[EV_SELF_DELIVERED], 44);
  T_CHECK_INT("every input was assigned: 4 proposals and 16 valid votes", rec.count[EV_ASSIGNED], 20);
  T_CHECK("... and handled", rec.count[EV_PROPOSED] == 4 && rec.count[EV_VALID_VOTE] == 16);
  /* requests: 4 * (4 activate + 1 deal + 4 hash + 4 reconstruct + 4 evaluations) */
  T_CHECK_INT("68 functionality requests", rec.count[EV_FUNC_REQUEST], 68);
  /* callbacks: 16 digests, 16 deals learned, 16 evaluations */
  T_CHECK("48 callbacks became due and were handled", rec.count[EV_FUNC_REVEAL] == 48 && rec.count[EV_FUNC_DELIVERED] == 48);
  T_CHECK("committed and returned once per node", rec.count[EV_COMMITTED] == 4 && rec.count[EV_RETURNED] == 4);
  T_CHECK("events are in time order", rec.order_ok);
  T_CHECK("one step at a time per node; a step ends exactly its cost after it began", rec.cpu_ok);
  T_CHECK("outputs are released only when a step ends", rec.emit_ok);
  T_CHECK("deliver >= arrive >= send + propagation", rec.causal_ok);
  T_CHECK_INT("callbacks are handled before any other waiting item", rec.callbacks_before_msgs_violations, 0);
  /* steps of one node: 1 proposal + 4 votes; 4 HELLO (its own included); 4 + 4 + 4 callbacks */
  T_CHECK("steps of a node by kind", rec.steps[2][STEP_INPUT] == 5 && rec.steps[2][STEP_MSG] == 4 && rec.steps[2][STEP_CALLBACK] == 12);
  /* ticks at 5, 10, ..., 195 ms find the node idle except at the instants of activity: D, 3D; the
   * tick of 4D = 200 ms comes after the execution ended or finds the node busy */
  T_CHECK("the timer polls an idle node every poll_period", rec.steps[2][STEP_POLL] >= 36 && rec.steps[2][STEP_POLL] <= 40 && rec.first_bare_poll == 5 * SIM_NS_PER_MS);
  T_CHECK_INT("every step holds one poll cycle", rec.count[EV_POLLED], rec.count[EV_CPU_BEGIN]);
  uint64_t h1 = rec.hash;
  int64_t events1 = r.events;
  result_run_free(&r);

  T_SECTION("engine: determinism");
  r = run(&s, &rec2);
  T_CHECK("the same dependencies and seeds give the same events", rec2.hash == h1 && r.events == events1);
  result_run_free(&r);
  s.protocol_seed = 99;
  r = run(&s, &rec2);
  T_CHECK("the toy protocol ignores its random number: another protocol seed changes nothing", rec2.hash == h1);
  result_run_free(&r);

  T_SECTION("engine: without a timer");
  s = lockstep();
  s.lim.poll_period = 0;
  r = run(&s, &rec);
  T_CHECK("the result is the same, with no bare poll", all_commit_at(&rec, N, 4 * D) && rec.steps[0][STEP_POLL] == 0 && !strcmp(r.reason, "done"));
  result_run_free(&r);

  T_SECTION("engine: computation cost");
  s = lockstep();
  s.comp = (struct compute_params){.model = COMPUTE_TABLE, .c_msg = 10000, .c_poll = 10000, .c_out = 0};
  s.comp.c_prim[PRIM_ASKS_SHARE] = 50000;
  r = run(&s, &rec);
  T_CHECK("with a cost per step every commit is later than 4 D, by less than a millisecond", rec.commit[0] > 4 * D && rec.commit[3] > 4 * D && rec.commit[0] < 4 * D + SIM_NS_PER_MS && rec.commit[3] < 4 * D + SIM_NS_PER_MS);
  T_CHECK_INT("the dearest step is the proposal: c_msg + one sharing", rec.max_cost, 60000);
  T_CHECK("still one step at a time, outputs at the end of the step", rec.cpu_ok && rec.emit_ok);
  /* the first HELLO leaves when the proposal step ends, 60 us after 0, so it arrives at D + 60 us */
  T_CHECK_INT("the proposal is still handled at time 0", rec.proposed[1], 0);
  sim_time with_cost = rec.commit[0];
  result_run_free(&r);
  const double half[N] = {0.5, 1, 1, 1};
  s.cpu_speed = half;
  r = run(&s, &rec);
  T_CHECK_INT("a speed factor of 0.5 doubles the cost of the node's steps", rec.max_cost, 120000);
  T_CHECK("... and delays the execution", rec.commit[0] > with_cost);
  result_run_free(&r);

  T_SECTION("engine: bandwidth");
  s = lockstep();
  s.net.bw_up = s.net.bw_down = 1000000; /* 1 Mbit/s: a 64-byte datagram takes 512 us */
  r = run(&s, &rec);
  T_CHECK("limited bandwidth delays every commit", rec.commit[0] > 4 * D && rec.commit[1] > 4 * D && !strcmp(r.reason, "done"));
  T_CHECK("causality holds under queueing", rec.causal_ok && rec.order_ok);
  result_run_free(&r);

  T_SECTION("engine: crashes");
  s = lockstep();
  s.lim.t_max = SIM_NS_PER_S;
  struct crash_event never[1] = {{.node = 3, .at = 0}};
  s.crashes = never, s.n_crashes = 1;
  r = run(&s, &rec);
  T_CHECK_STR("the toy protocol needs every node: with one that never starts it runs into t_max", r.reason, "t_max");
  T_CHECK("not completed; the clock stopped at or before t_max", !r.completed && r.t_end <= SIM_NS_PER_S && r.t_end > SIM_NS_PER_S - 10 * SIM_NS_PER_MS);
  T_CHECK("the crash is reported once, at time 0", rec.count[EV_CRASHED] == 1);
  T_CHECK("the crashed node takes no step and proposes nothing", rec.steps[3][STEP_INPUT] == 0 && rec.steps[3][STEP_MSG] == 0 && rec.steps[3][STEP_POLL] == 0 && rec.proposed[3] == SIM_TIME_NEVER);
  T_CHECK("datagrams that reach it are dropped", rec.dropped > 0 && rec.sent_to[0][3][DG_PROTOCOL] == 1);
  T_CHECK("nobody commits", rec.count[EV_COMMITTED] == 0);
  T_CHECK("the live nodes are polled until the end", rec.steps[0][STEP_POLL] > 150);
  result_run_free(&r);
  struct crash_event later[1] = {{.node = 2, .at = 120 * SIM_NS_PER_MS}};
  s.crashes = later;
  r = run(&s, &rec);
  T_CHECK("a node that crashes at 120 ms worked before", rec.steps[2][STEP_MSG] == 4 && rec.proposed[2] == 0);
  T_CHECK("... and does nothing after", rec.last_event[2] <= 120 * SIM_NS_PER_MS + 1 || rec.dropped > 0);
  T_CHECK_STR("the others never finish", r.reason, "t_max");
  result_run_free(&r);
  s.lim.poll_period = 0;
  r = run(&s, &rec);
  T_CHECK_STR("without a timer the event queue runs empty: starved", r.reason, "starved");
  result_run_free(&r);

  T_SECTION("engine: limits and failures");
  s = lockstep();
  s.lim.e_max = 50;
  r = run(&s, &rec);
  T_CHECK("e_max ends the execution after that many events", !strcmp(r.reason, "e_max") && r.events == 50 && !r.completed);
  result_run_free(&r);
  s = lockstep();
  s.lim.t_max = 60 * SIM_NS_PER_MS;
  r = run(&s, &rec);
  T_CHECK("t_max: no event beyond the limit is executed", !strcmp(r.reason, "t_max") && r.t_end <= 60 * SIM_NS_PER_MS && rec.last_time <= 60 * SIM_NS_PER_MS);
  result_run_free(&r);
  s = lockstep();
  s.magic = 666004; /* node 0 sends a 3 MiB payload */
  r = run(&s, &rec);
  T_CHECK_STR("a step marked failed ends the execution as a protocol failure", r.reason, "protocol_failure");
  T_CHECK("the reason is kept", strstr(r.detail, "max_payload") != NULL && !r.completed);
  result_run_free(&r);
  s = lockstep();
  s.magic = 666005; /* every node returns its own input */
  r = run(&s, &rec);
  T_CHECK("a disagreement is not the engine's business: the execution completes", !strcmp(r.reason, "done") && rec.commit_first_byte[0] == 0 && rec.commit_first_byte[3] == 3);
  result_run_free(&r);

  T_SECTION("engine: destination masks of a faulty node");
  s = lockstep();
  s.lim.t_max = SIM_NS_PER_S;
  const uint8_t no3[N] = {1, 1, 1, 0}, not_self[N] = {0, 1, 1, 1};
  s.payload_allow0 = no3;
  r = run(&s, &rec);
  T_CHECK("a masked payload is sent to the allowed nodes only", rec.sent_to[0][1][DG_PROTOCOL] == 1 && rec.sent_to[0][2][DG_PROTOCOL] == 1 && rec.sent_to[0][3][DG_PROTOCOL] == 0);
  T_CHECK("other senders are not affected", rec.sent_to[1][3][DG_PROTOCOL] == 1 && rec.sent_to[1][0][DG_PROTOCOL] == 1);
  T_CHECK_INT("the mask allows the self-delivery", rec.count[EV_SELF_DELIVERED], 4);
  result_run_free(&r);
  s.payload_allow0 = not_self;
  r = run(&s, &rec);
  T_CHECK_INT("a mask without the sender suppresses the self-delivery", rec.count[EV_SELF_DELIVERED], 3);
  result_run_free(&r);
  s.payload_allow0 = NULL;
  s.func_allow0 = no3;
  r = run(&s, &rec);
  T_CHECK("functionality datagrams sent on behalf of the node obey its mask", rec.sent_to[0][3][DG_ASKS_SHARE] == 0 && rec.sent_to[0][1][DG_ASKS_SHARE] > 0 && rec.sent_to[1][3][DG_ASKS_SHARE] > 0);
  result_run_free(&r);

  T_SECTION("engine: seven nodes");
  s = lockstep();
  s.n = 7;
  r = run(&s, &rec);
  /* quorum 3 of 7 in the functionality server: the timing argument is unchanged */
  T_CHECK("seven nodes commit at 4 D as well", !strcmp(r.reason, "done") && all_commit_at(&rec, 7, 4 * D));
  T_CHECK_INT("42 protocol datagrams", rec.sent[DG_PROTOCOL], 42);
  result_run_free(&r);
  return T_DONE();
}
