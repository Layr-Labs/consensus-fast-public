/* Tests of src/observers. Every observer is fed hand-written event sequences and every field it owns is
 * compared with a value derived by hand from the rules in README.md:
 *   metrics    timestamps, values, every counter, t1, the decided value and its proposers
 *   safety     agreement, validity, honest validity, external validity, commit_vote
 *   hashchain  the digest of known lines, which fields enter it and which do not
 *   trace      the files line by line, JSON and text, with and without per-node files
 *   fairness   each realized constant, the late-evaluation rule, the empty case
 *   ledger     retained bytes, cap 0 and caps around the retained amounts
 * and, for all of them, that finish writes only the fields the observer owns, in any order. */
#include "common/test_util.h"
#include "common/util.h"
#include "observers/observers.h"

_Static_assert(STEP_KINDS == 4 && DG_CLASSES == 3 && FOP_COUNT == 5 && CB_KINDS == 3, "the tests list these enums");

/* ---- helpers ---- */

#define STR(s) bytes_of((s), sizeof(s) - 1)
static const struct bytes NONE = {NULL, 0};

/* One event at time t to every observer of the list `obs` (n_obs of them). */
#define AT(t, e)                          \
  do {                                    \
    struct event at_ev_ = (e);            \
    observers_emit(obs, n_obs, (t), &at_ev_); \
  } while (0)

static struct event ev_assigned(sim_node node, sim_node source, int input_kind, sim_time at, struct bytes value) {
  struct event e = event_make(EV_ASSIGNED, node);
  e.peer = source, e.cls = input_kind, e.size = (sim_bytes)value.len, e.t0 = at, e.value = value;
  return e;
}

static struct event ev_proposed(sim_node node, uint64_t step, struct bytes value) {
  struct event e = event_make(EV_PROPOSED, node);
  e.id = step, e.size = (sim_bytes)value.len, e.value = value;
  return e;
}

static struct event ev_valid_vote(sim_node node, sim_node source, uint64_t step, struct bytes value) {
  struct event e = event_make(EV_VALID_VOTE, node);
  e.peer = source, e.id = step, e.size = (sim_bytes)value.len, e.value = value;
  return e;
}

static struct event ev_emitted(sim_node node, uint64_t msg, struct bytes payload, bool restricted) {
  struct event e = event_make(EV_EMITTED, node);
  e.id = msg, e.size = (sim_bytes)payload.len, e.value = payload, e.flag = restricted;
  return e;
}

static struct event ev_sent(sim_node src, sim_node dst, int cls, uint64_t msg, sim_bytes wire, sim_time arrive) {
  struct event e = event_make(EV_SENT, src);
  e.peer = dst, e.cls = cls, e.id = msg, e.size = wire, e.t0 = arrive;
  return e;
}

static struct event ev_self_delivered(sim_node node, uint64_t msg, sim_bytes len, int32_t inbox) {
  struct event e = event_make(EV_SELF_DELIVERED, node);
  e.peer = node, e.cls = DG_PROTOCOL, e.id = msg, e.size = len, e.count = inbox;
  return e;
}

static struct event ev_delivered(sim_node dst, sim_node src, int cls, uint64_t msg, sim_bytes wire, sim_time sent_at,
                                 int32_t inbox) {
  struct event e = event_make(EV_DELIVERED, dst);
  e.peer = src, e.cls = cls, e.id = msg, e.size = wire, e.t0 = sent_at, e.count = inbox;
  return e;
}

static struct event ev_dropped(sim_node dst, sim_node src, int cls, uint64_t msg, sim_bytes wire, sim_time sent_at) {
  struct event e = event_make(EV_DROPPED, dst);
  e.peer = src, e.cls = cls, e.id = msg, e.size = wire, e.t0 = sent_at;
  return e;
}

static struct event ev_cpu_begin(sim_node node, sim_node sender, int step_kind, uint64_t step, sim_time cost, uint64_t host_ns,
                                 int32_t payloads, int32_t requests, const struct prim_calls *prims) {
  struct event e = event_make(EV_CPU_BEGIN, node);
  e.peer = sender, e.cls = step_kind, e.id = step, e.t0 = cost, e.num = host_ns, e.count = payloads, e.count2 = requests;
  e.prims = prims;
  return e;
}

static struct event ev_cpu_done(sim_node node, int step_kind, uint64_t step, sim_time cost, int32_t payloads) {
  struct event e = event_make(EV_CPU_DONE, node);
  e.cls = step_kind, e.id = step, e.t0 = cost, e.count = payloads;
  return e;
}

static struct event ev_polled(sim_node node, int step_kind, uint64_t step, uint64_t fingerprint, int32_t payloads,
                              int32_t requests, bool bare) {
  struct event e = event_make(EV_POLLED, node);
  e.cls = step_kind, e.id = step, e.num = fingerprint, e.count = payloads, e.count2 = requests, e.flag = bare;
  return e;
}

static struct event ev_func_request(sim_node node, sim_node dealer, int op, uint64_t step, struct bytes tag, struct bytes data,
                                    int verdict) {
  struct event e = event_make(EV_FUNC_REQUEST, node);
  e.peer = dealer, e.cls = op, e.id = step, e.value = tag, e.data = data, e.count = verdict;
  return e;
}

static struct event ev_func_reveal(sim_node node, sim_node dealer, int cb, uint64_t cb_id, struct bytes tag, struct bytes data,
                                   uint64_t value) {
  struct event e = event_make(EV_FUNC_REVEAL, node);
  e.peer = dealer, e.cls = cb, e.id = cb_id, e.value = tag, e.data = data, e.num = value;
  return e;
}

static struct event ev_func_delivered(sim_node node, sim_node dealer, int cb, uint64_t cb_id, sim_time due, struct bytes tag,
                                      struct bytes data, uint64_t value) {
  struct event e = event_make(EV_FUNC_DELIVERED, node);
  e.peer = dealer, e.cls = cb, e.id = cb_id, e.t0 = due, e.value = tag, e.data = data, e.num = value;
  return e;
}

static struct event ev_committed(sim_node node, uint64_t step, struct bytes value) {
  struct event e = event_make(EV_COMMITTED, node);
  e.id = step, e.size = (sim_bytes)value.len, e.value = value;
  return e;
}

static struct event ev_returned(sim_node node, uint64_t step) {
  struct event e = event_make(EV_RETURNED, node);
  e.id = step;
  return e;
}

static struct event ev_crashed(sim_node node) { return event_make(EV_CRASHED, node); }

/* "1,2,3" for an array of counters, so that a failed check shows the whole array. */
static const char *arr(const int64_t *a, int n) {
  static char bufs[4][128];
  static int next;
  char *buf = bufs[next++ & 3];
  size_t len = 0;
  buf[0] = 0;
  for (int i = 0; i < n; i++) len += (size_t)snprintf(buf + len, sizeof bufs[0] - len, "%s%lld", i ? "," : "", (long long)a[i]);
  return buf;
}

/* "0,3" for a node list. */
static const char *nodes(const sim_node *a, int n) {
  static char bufs[4][128];
  static int next;
  char *buf = bufs[next++ & 3];
  size_t len = 0;
  buf[0] = 0;
  for (int i = 0; i < n; i++) len += (size_t)snprintf(buf + len, sizeof bufs[0] - len, "%s%d", i ? "," : "", (int)a[i]);
  return buf;
}

static void fresh(struct result_run *r, int n) { result_run_init(r, 0, NULL, n, (n - 1) / 3, n - (n - 1) / 3, (n - 1) / 3 + 1); }

/* ---- the main sequence: 4 nodes, node 3 faulty, node 1 crashes at t = 200 ----
 *
 * inputs       node 0 "value-of-0", node 1 "value-of-1", node 2 "value-of-2", node 3 (faulty) "value-of-0"
 * proposals    node 0 at 10, node 2 at 20, node 1 at 22, node 3 at 30
 * steps        node 0 runs five steps; nodes 2 and 3 one each; node 1 one, and a second it never finishes
 * traffic      node 0 broadcasts one 20-byte payload (3 datagrams of 48 bytes) and causes three
 *              functionality datagrams (2 shares of 92 bytes, 1 reconstruction datagram of 80 bytes);
 *              node 2 sends one 30-byte payload to node 0 (58 bytes)
 * commits      node 3 "value-of-3" at 250, node 0 "value-of-0" at 300, node 2 "value-of-0" at 320
 *              (node 2 returns at 325) */
#define VA STR("value-of-0")
#define VB STR("value-of-1")
#define VC STR("value-of-2")
#define VD STR("value-of-3")

static const bool faulty3[4] = {false, false, false, true};
static const struct prim_calls prims_hash2 = {{[PRIM_HASH] = 2}};

static void feed_main(const struct observer *obs, size_t n_obs) {
  AT(0, ev_assigned(0, 0, IN_PROPOSE, 10, VA));
  AT(0, ev_assigned(1, 1, IN_PROPOSE, 22, VB));
  AT(0, ev_assigned(2, 2, IN_PROPOSE, 20, VC));
  AT(0, ev_assigned(3, 3, IN_PROPOSE, 30, VA));
  AT(0, ev_assigned(0, 2, IN_VALID_VOTE, 10, VC)); /* a valid vote is not the input of node 0 */
  /* node 0 proposes: step 1 costs 5, 7 ns of host time, 1 payload, 2 requests */
  AT(10, ev_cpu_begin(0, -1, STEP_INPUT, 1, 5, 7, 1, 2, &prims_hash2));
  AT(10, ev_proposed(0, 1, VA));
  AT(10, ev_polled(0, STEP_INPUT, 1, 0x1111, 1, 2, false));
  AT(15, ev_cpu_done(0, STEP_INPUT, 1, 5, 1));
  AT(15, ev_emitted(0, 100, STR("twenty-payload-bytes"), false));
  AT(15, ev_sent(0, 1, DG_PROTOCOL, 100, 48, 65));
  AT(15, ev_sent(0, 2, DG_PROTOCOL, 100, 48, 65));
  AT(15, ev_sent(0, 3, DG_PROTOCOL, 100, 48, 65));
  AT(15, ev_self_delivered(0, 100, 20, 1));
  AT(15, ev_func_request(0, -1, FOP_CRH_EVAL, 1, STR("s1"), NONE, FUNC_ACCEPTED));
  AT(15, ev_func_request(0, 0, FOP_ACTIVATE, 1, STR("tg"), NONE, FUNC_ACCEPTED));
  AT(15, ev_func_request(0, 0, FOP_DEAL, 1, STR("tg"), NONE, FUNC_ACCEPTED));
  AT(15, ev_func_request(0, 2, FOP_RECONSTRUCT, 1, STR("zz"), NONE, FUNC_DROPPED));
  AT(15, ev_func_request(0, 0, FOP_CALL_EVAL, 1, STR("tg"), STR("d1"), FUNC_REPEATED));
  AT(15, ev_func_request(0, 0, FOP_CALL_EVAL, 1, STR("tg"), STR("d2"), FUNC_DROPPED));
  AT(15, ev_sent(0, 1, DG_ASKS_SHARE, 500, 92, 70));
  AT(15, ev_sent(0, 2, DG_ASKS_SHARE, 501, 92, 70));
  AT(15, ev_sent(0, 2, DG_ASKS_RECON, 502, 80, 71));
  /* nodes 2, 1 and 3 propose */
  AT(20, ev_cpu_begin(2, -1, STEP_INPUT, 2, 6, 9, 1, 0, NULL));
  AT(20, ev_proposed(2, 2, VC));
  AT(20, ev_polled(2, STEP_INPUT, 2, 0x2222, 1, 0, false));
  AT(22, ev_cpu_begin(1, -1, STEP_INPUT, 3, 4, 3, 0, 0, NULL));
  AT(22, ev_proposed(1, 3, VB));
  AT(22, ev_polled(1, STEP_INPUT, 3, 0x3333, 0, 0, false));
  AT(26, ev_cpu_done(2, STEP_INPUT, 2, 6, 1));
  AT(26, ev_emitted(2, 101, STR("a-payload-of-thirty-bytes-here"), false));
  AT(26, ev_sent(2, 0, DG_PROTOCOL, 101, 58, 76));
  AT(26, ev_cpu_done(1, STEP_INPUT, 3, 4, 0));
  AT(30, ev_cpu_begin(3, -1, STEP_INPUT, 4, 5, 4, 0, 0, NULL));
  AT(30, ev_proposed(3, 4, VA));
  AT(30, ev_polled(3, STEP_INPUT, 4, 0x4444, 0, 0, false));
  AT(35, ev_cpu_done(3, STEP_INPUT, 4, 5, 0));
  AT(40, ev_proposed(0, 5, VA)); /* a second proposal event does not move the proposal time */
  /* valid votes: node 0 holds "value-of-0" and "value-of-2", node 2 holds "value-of-0" */
  AT(50, ev_valid_vote(0, 0, 6, VA));
  AT(51, ev_valid_vote(0, 2, 7, VC));
  AT(52, ev_valid_vote(2, 0, 8, VA));
  /* deliveries */
  AT(66, ev_delivered(1, 0, DG_PROTOCOL, 100, 48, 15, 1));
  AT(66, ev_delivered(2, 0, DG_PROTOCOL, 100, 48, 15, 1));
  AT(67, ev_delivered(3, 0, DG_PROTOCOL, 100, 48, 15, 1));
  AT(71, ev_delivered(1, 0, DG_ASKS_SHARE, 500, 92, 15, 2));
  AT(71, ev_delivered(2, 0, DG_ASKS_SHARE, 501, 92, 15, 2));
  AT(72, ev_delivered(2, 0, DG_ASKS_RECON, 502, 80, 15, 3));
  AT(77, ev_delivered(0, 2, DG_PROTOCOL, 101, 58, 26, 1));
  /* node 0: a message step, two timer polls, a callback step */
  AT(80, ev_cpu_begin(0, 2, STEP_MSG, 9, 3, 2, 0, 0, NULL));
  AT(80, ev_polled(0, STEP_MSG, 9, 0x6666, 0, 0, false));
  AT(83, ev_cpu_done(0, STEP_MSG, 9, 3, 0));
  AT(90, ev_cpu_begin(0, -1, STEP_POLL, 10, 1, 1, 0, 0, NULL));
  AT(90, ev_polled(0, STEP_POLL, 10, 0x7777, 0, 0, true));
  AT(91, ev_cpu_done(0, STEP_POLL, 10, 1, 0));
  AT(95, ev_cpu_begin(0, -1, STEP_POLL, 11, 1, 1, 0, 0, NULL));
  AT(95, ev_polled(0, STEP_POLL, 11, 0x8888, 0, 0, true));
  AT(96, ev_cpu_done(0, STEP_POLL, 11, 1, 0));
  AT(100, ev_func_reveal(0, 0, CB_DEAL, 1, STR("tg"), NONE, 0));
  AT(100, ev_cpu_begin(0, 0, STEP_CALLBACK, 12, 2, 5, 0, 0, NULL));
  AT(100, ev_func_delivered(0, 0, CB_DEAL, 1, 100, STR("tg"), NONE, 0));
  AT(100, ev_polled(0, STEP_CALLBACK, 12, 0x9999, 0, 0, false));
  AT(102, ev_cpu_done(0, STEP_CALLBACK, 12, 2, 0));
  AT(102, ev_func_delivered(0, 0, CB_EVAL, 2, 101, STR("tg"), STR("d1"), 77));
  AT(103, ev_func_delivered(0, 0, CB_EVAL, 3, 101, STR("tg"), STR("d2"), 78));
  AT(104, ev_func_delivered(0, -1, CB_CRH, 4, 15, STR("s1"), NONE, 0));
  /* node 1 begins a message step of cost 100 and crashes before its end; two datagrams reach it afterwards */
  AT(150, ev_cpu_begin(1, 2, STEP_MSG, 13, 100, 6, 0, 0, NULL));
  AT(150, ev_polled(1, STEP_MSG, 13, 0x5555, 0, 0, false));
  AT(200, ev_crashed(1));
  AT(210, ev_dropped(1, 2, DG_PROTOCOL, 103, 58, 150));
  AT(211, ev_dropped(1, 0, DG_ASKS_SHARE, 503, 92, 151));
  /* commits: the faulty node first, with a value of its own */
  AT(250, ev_committed(3, 20, VD));
  AT(250, ev_returned(3, 20));
  AT(300, ev_committed(0, 21, VA));
  AT(300, ev_returned(0, 21));
  AT(320, ev_committed(2, 22, VA));
  AT(325, ev_returned(2, 22)); /* a return time of its own, to tell it from the commit time */
  AT(330, ev_committed(0, 23, VC)); /* only the first commit and the first return of a node count */
  AT(330, ev_returned(0, 23));
}

/* ---- metrics ---- */

static void test_metrics(void) {
  struct result_run r;
  struct observer m = obs_metrics_create(4, faulty3);
  const struct observer *obs = &m;
  size_t n_obs = 1;
  feed_main(obs, n_obs);
  fresh(&r, 4);
  m.finish(m.self, &r);

  T_SECTION("metrics: node 0 of the main sequence");
  const struct party_result *p = &r.parties[0];
  T_CHECK("not faulty, not crashed", !p->faulty && !p->crashed);
  T_CHECK_INT("proposed at 10 (the event at 40 is ignored)", p->proposed, 10);
  T_CHECK_INT("commit at 300 (the event at 330 is ignored)", p->commit, 300);
  T_CHECK_INT("returned at 300", p->returned, 300);
  T_CHECK("input is its propose input, not the valid vote", bytes_eq(p->input, VA));
  T_CHECK("committed value is the first one", bytes_eq(p->commit_value, VA));
  T_CHECK_STR("steps: input 1, msg 1, callback 1, poll 2", arr(p->steps, STEP_KINDS), "1,1,1,2");
  T_CHECK_INT("cpu_ns = 5 + 3 + 1 + 1 + 2", p->cpu_ns, 12);
  T_CHECK_INT("measured_ns = 7 + 2 + 1 + 1 + 5", p->measured_ns, 16);
  T_CHECK_INT("payloads", p->payloads, 1);
  T_CHECK_INT("payload_bytes", p->payload_bytes, 20);
  T_CHECK_STR("datagrams sent: protocol 3, asks_share 2, asks_recon 1", arr(p->dg_sent, DG_CLASSES), "3,2,1");
  T_CHECK_STR("bytes sent: 3 * 48, 2 * 92, 80", arr(p->bytes_sent, DG_CLASSES), "144,184,80");
  T_CHECK_STR("datagrams received: one protocol datagram (the self-delivery is not one)", arr(p->dg_recv, DG_CLASSES), "1,0,0");
  T_CHECK_STR("bytes received", arr(p->bytes_recv, DG_CLASSES), "58,0,0");
  T_CHECK_INT("nothing dropped", p->dg_dropped, 0);
  T_CHECK_STR("requests: activate 1, deal 1, reconstruct 1, call_eval 2, crh_eval 1", arr(p->func_requests, FOP_COUNT), "1,1,1,2,1");
  T_CHECK_INT("two of them dropped (a repeated request is not a dropped one)", p->func_dropped, 2);
  T_CHECK_STR("callbacks: deal 1, eval 2, crh 1", arr(p->callbacks, CB_KINDS), "1,2,1");

  T_SECTION("metrics: node 1 (crashes at 200)");
  p = &r.parties[1];
  T_CHECK("crashed, not faulty", p->crashed && !p->faulty);
  T_CHECK_INT("proposed at 22", p->proposed, 22);
  T_CHECK_INT("never committed", p->commit, SIM_TIME_NEVER);
  T_CHECK_INT("never returned", p->returned, SIM_TIME_NEVER);
  T_CHECK("input", bytes_eq(p->input, VB));
  T_CHECK("no committed value", p->commit_value.len == 0 && p->commit_value.ptr == NULL);
  T_CHECK_STR("steps: counted when they begin, also the one that never ended", arr(p->steps, STEP_KINDS), "1,1,0,0");
  T_CHECK_INT("cpu_ns = 4 + 100", p->cpu_ns, 104);
  T_CHECK_INT("measured_ns = 3 + 6", p->measured_ns, 9);
  T_CHECK("no payload", p->payloads == 0 && p->payload_bytes == 0);
  T_CHECK_STR("nothing sent", arr(p->dg_sent, DG_CLASSES), "0,0,0");
  T_CHECK_STR("no bytes sent", arr(p->bytes_sent, DG_CLASSES), "0,0,0");
  T_CHECK_STR("received one protocol datagram and one share", arr(p->dg_recv, DG_CLASSES), "1,1,0");
  T_CHECK_STR("bytes received (dropped datagrams are not received)", arr(p->bytes_recv, DG_CLASSES), "48,92,0");
  T_CHECK_INT("two datagrams dropped after the crash", p->dg_dropped, 2);
  T_CHECK_STR("no request", arr(p->func_requests, FOP_COUNT), "0,0,0,0,0");
  T_CHECK_INT("no dropped request", p->func_dropped, 0);
  T_CHECK_STR("no callback", arr(p->callbacks, CB_KINDS), "0,0,0");

  T_SECTION("metrics: node 2");
  p = &r.parties[2];
  T_CHECK("not faulty, not crashed", !p->faulty && !p->crashed);
  T_CHECK_INT("proposed at 20", p->proposed, 20);
  T_CHECK_INT("commit at 320", p->commit, 320);
  T_CHECK_INT("returned at 325, the time of its returned event", p->returned, 325);
  T_CHECK("input", bytes_eq(p->input, VC));
  T_CHECK("committed the value of node 0", bytes_eq(p->commit_value, VA));
  T_CHECK_STR("steps", arr(p->steps, STEP_KINDS), "1,0,0,0");
  T_CHECK_INT("cpu_ns", p->cpu_ns, 6);
  T_CHECK_INT("measured_ns", p->measured_ns, 9);
  T_CHECK_INT("payloads", p->payloads, 1);
  T_CHECK_INT("payload_bytes", p->payload_bytes, 30);
  T_CHECK_STR("datagrams sent", arr(p->dg_sent, DG_CLASSES), "1,0,0");
  T_CHECK_STR("bytes sent", arr(p->bytes_sent, DG_CLASSES), "58,0,0");
  T_CHECK_STR("one datagram of each class received", arr(p->dg_recv, DG_CLASSES), "1,1,1");
  T_CHECK_STR("bytes received by class", arr(p->bytes_recv, DG_CLASSES), "48,92,80");
  T_CHECK_INT("nothing dropped", p->dg_dropped, 0);

  T_SECTION("metrics: node 3 (faulty)");
  p = &r.parties[3];
  T_CHECK("faulty, not crashed", p->faulty && !p->crashed);
  T_CHECK_INT("proposed at 30", p->proposed, 30);
  T_CHECK_INT("commit at 250", p->commit, 250);
  T_CHECK_INT("returned at 250", p->returned, 250);
  T_CHECK("input equals the input of node 0", bytes_eq(p->input, VA));
  T_CHECK("committed a value of its own", bytes_eq(p->commit_value, VD));
  T_CHECK_STR("steps", arr(p->steps, STEP_KINDS), "1,0,0,0");
  T_CHECK_INT("cpu_ns", p->cpu_ns, 5);
  T_CHECK_INT("measured_ns", p->measured_ns, 4);
  T_CHECK_STR("datagrams received", arr(p->dg_recv, DG_CLASSES), "1,0,0");
  T_CHECK_STR("bytes received", arr(p->bytes_recv, DG_CLASSES), "48,0,0");
  T_CHECK_STR("nothing sent", arr(p->dg_sent, DG_CLASSES), "0,0,0");

  T_SECTION("metrics: the execution");
  T_CHECK_INT("t1 = 22: the last proposal of a non-faulty node (node 1 crashed later; node 3 at 30 is faulty)", r.t1, 22);
  T_CHECK("decided", r.decided);
  T_CHECK("the decided value is the value of node 0, not of the faulty node that committed first", bytes_eq(r.decided_value, VA));
  T_CHECK_STR("proposers: nodes 0 and 3, faulty or not", nodes(r.proposers, r.n_proposers), "0,3");
  T_CHECK("the record owns its copies", r.parties[0].input.ptr != NULL && r.decided_value.ptr != r.parties[0].commit_value.ptr);

  T_SECTION("metrics: finish can be repeated and events may follow");
  m.finish(m.self, &r);
  T_CHECK_STR("same proposers after a second finish", nodes(r.proposers, r.n_proposers), "0,3");
  T_CHECK_INT("same t1", r.t1, 22);
  AT(400, ev_emitted(2, 104, STR("xyz"), false));
  m.finish(m.self, &r);
  T_CHECK_INT("a later payload is counted by the next finish", r.parties[2].payloads, 2);
  T_CHECK_INT("and its bytes", r.parties[2].payload_bytes, 33);
  result_run_free(&r);
  m.destroy(m.self);

  T_SECTION("metrics: nothing happened");
  m = obs_metrics_create(3, NULL);
  fresh(&r, 3);
  r.t1 = 99; /* finish must overwrite what it owns */
  m.finish(m.self, &r);
  T_CHECK_INT("t1 is 0 when nobody proposed", r.t1, 0);
  T_CHECK("not decided, no value, no proposer", !r.decided && r.decided_value.len == 0 && r.n_proposers == 0 && r.proposers == NULL);
  T_CHECK("no node is faulty when the flags are NULL", !r.parties[0].faulty && !r.parties[1].faulty && !r.parties[2].faulty);
  T_CHECK("timestamps are SIM_TIME_NEVER",
          r.parties[1].proposed == SIM_TIME_NEVER && r.parties[1].commit == SIM_TIME_NEVER && r.parties[1].returned == SIM_TIME_NEVER);
  T_CHECK("no input, no value", r.parties[1].input.len == 0 && r.parties[1].commit_value.len == 0);
  result_run_free(&r);
  m.destroy(m.self);

  T_SECTION("metrics: the decided value is that of the lowest-numbered non-faulty node that committed");
  /* node 0 is faulty; node 2 commits "value-of-2" at 100, node 1 commits "value-of-1" at 200 */
  const bool faulty0[4] = {true, false, false, false};
  m = obs_metrics_create(4, faulty0);
  AT(0, ev_assigned(0, 0, IN_PROPOSE, 0, VA));
  AT(0, ev_assigned(1, 1, IN_PROPOSE, 0, VB));
  AT(0, ev_assigned(2, 2, IN_PROPOSE, 0, VC));
  AT(0, ev_assigned(3, 3, IN_PROPOSE, 0, VB));
  AT(5, ev_proposed(0, 1, VA));
  AT(50, ev_committed(0, 2, VA));
  AT(100, ev_committed(2, 3, VC));
  AT(200, ev_committed(1, 4, VB));
  fresh(&r, 4);
  m.finish(m.self, &r);
  T_CHECK("decided value of node 1, although node 2 committed earlier and node 0 is lower", r.decided && bytes_eq(r.decided_value, VB));
  T_CHECK_STR("proposers of that value", nodes(r.proposers, r.n_proposers), "1,3");
  T_CHECK_INT("t1 is 0: only the faulty node proposed", r.t1, 0);
  result_run_free(&r);
  m.destroy(m.self);

  T_SECTION("metrics: only a faulty node committed");
  m = obs_metrics_create(4, faulty3);
  AT(0, ev_assigned(3, 3, IN_PROPOSE, 0, VD));
  AT(10, ev_committed(3, 1, VD));
  fresh(&r, 4);
  m.finish(m.self, &r);
  T_CHECK("not decided", !r.decided && r.decided_value.len == 0 && r.n_proposers == 0);
  T_CHECK_INT("the faulty node's own commit is still recorded", r.parties[3].commit, 10);
  result_run_free(&r);
  m.destroy(m.self);

  T_SECTION("metrics: an empty value is a value, a missing input is not an input");
  m = obs_metrics_create(3, NULL);
  AT(0, ev_assigned(0, 0, IN_PROPOSE, 0, VA));
  AT(0, ev_assigned(1, 1, IN_PROPOSE, 0, NONE)); /* node 1 proposes the empty value; node 2 gets no input */
  AT(10, ev_committed(0, 1, NONE));
  fresh(&r, 3);
  m.finish(m.self, &r);
  T_CHECK("decided the empty value", r.decided && r.decided_value.len == 0);
  T_CHECK_STR("its proposer is node 1, not the node without input", nodes(r.proposers, r.n_proposers), "1");
  result_run_free(&r);
  m.destroy(m.self);

  T_SECTION("metrics: events outside the node range or the class range are ignored");
  m = obs_metrics_create(2, NULL);
  AT(1, ev_committed(2, 1, VA));
  AT(1, ev_committed(-1, 1, VA));
  AT(1, ev_sent(0, 1, DG_CLASSES, 1, 10, 2));
  AT(1, ev_sent(0, 1, -1, 1, 10, 2));
  AT(1, ev_delivered(1, 0, DG_CLASSES, 1, 10, 1, 1));
  AT(1, ev_cpu_begin(0, -1, STEP_KINDS, 1, 3, 4, 0, 0, NULL));
  AT(1, ev_func_request(0, -1, FOP_COUNT, 1, NONE, NONE, FUNC_DROPPED));
  AT(1, ev_func_delivered(0, -1, CB_KINDS, 1, 1, NONE, NONE, 0));
  fresh(&r, 2);
  m.finish(m.self, &r);
  T_CHECK("no commit recorded", !r.decided && r.parties[0].commit == SIM_TIME_NEVER && r.parties[1].commit == SIM_TIME_NEVER);
  T_CHECK_STR("no datagram counted as sent", arr(r.parties[0].dg_sent, DG_CLASSES), "0,0,0");
  T_CHECK_STR("no datagram counted as received", arr(r.parties[1].dg_recv, DG_CLASSES), "0,0,0");
  T_CHECK_STR("no step counted", arr(r.parties[0].steps, STEP_KINDS), "0,0,0,0");
  T_CHECK("the cost of the step is still charged", r.parties[0].cpu_ns == 3 && r.parties[0].measured_ns == 4);
  T_CHECK("no request and no callback counted",
          r.parties[0].func_dropped == 0 && strcmp(arr(r.parties[0].func_requests, FOP_COUNT), "0,0,0,0,0") == 0 &&
              strcmp(arr(r.parties[0].callbacks, CB_KINDS), "0,0,0") == 0);
  result_run_free(&r);
  m.destroy(m.self);
}

/* ---- safety ---- */

/* Inputs of the safety cases: nodes 0, 1, 2 propose VA, VB, VC; the faulty node 3 proposes VD. */
static void feed_inputs(const struct observer *obs, size_t n_obs) {
  AT(0, ev_assigned(0, 0, IN_PROPOSE, 0, VA));
  AT(0, ev_assigned(1, 1, IN_PROPOSE, 0, VB));
  AT(0, ev_assigned(2, 2, IN_PROPOSE, 0, VC));
  AT(0, ev_assigned(3, 3, IN_PROPOSE, 0, VD));
}

static const char *flags(const struct result_run *r) {
  static char buf[64];
  snprintf(buf, sizeof buf, "agreement=%d validity=%d honest=%d external=%d", r->agreement, r->validity, r->validity_honest,
           r->external_validity);
  return buf;
}

static const char *votes(const struct result_run *r) {
  static char buf[32];
  size_t len = 0;
  for (int i = 0; i < r->n; i++) len += (size_t)snprintf(buf + len, sizeof buf - len, "%d", r->parties[i].commit_vote);
  return buf;
}

static void test_safety(void) {
  struct result_run r;
  struct observer s;
  const struct observer *obs = &s;
  size_t n_obs = 1;

  T_SECTION("safety: the main sequence");
  s = obs_safety_create(4, faulty3);
  feed_main(obs, n_obs);
  fresh(&r, 4);
  r.agreement = r.validity = r.validity_honest = r.external_validity = false; /* finish must overwrite them */
  s.finish(s.self, &r);
  T_CHECK_STR("everything holds", flags(&r), "agreement=1 validity=1 honest=1 external=1");
  T_CHECK_STR("commit_vote: nodes 0 and 2 held a valid vote; node 1 never committed; node 3 had none", votes(&r), "1010");
  result_run_free(&r);
  s.destroy(s.self);

  T_SECTION("safety: disagreement");
  s = obs_safety_create(4, faulty3);
  feed_inputs(obs, n_obs);
  AT(10, ev_valid_vote(0, 0, 1, VA));
  AT(10, ev_valid_vote(2, 2, 2, VC));
  AT(20, ev_committed(0, 3, VA));
  AT(30, ev_committed(2, 4, VC));
  fresh(&r, 4);
  s.finish(s.self, &r);
  T_CHECK_STR("agreement fails; both values are inputs with valid votes", flags(&r), "agreement=0 validity=1 honest=1 external=1");
  T_CHECK_STR("commit_vote", votes(&r), "1010");
  result_run_free(&r);
  s.destroy(s.self);

  T_SECTION("safety: a node that committed and then crashed still counts");
  s = obs_safety_create(4, faulty3);
  feed_inputs(obs, n_obs);
  AT(10, ev_valid_vote(0, 0, 1, VA));
  AT(10, ev_valid_vote(1, 1, 2, VB));
  AT(10, ev_valid_vote(2, 0, 3, VA));
  AT(20, ev_committed(1, 4, VB));
  AT(25, ev_crashed(1));
  AT(30, ev_committed(0, 5, VA));
  AT(30, ev_committed(2, 6, VA));
  fresh(&r, 4);
  s.finish(s.self, &r);
  T_CHECK_STR("agreement fails", flags(&r), "agreement=0 validity=1 honest=1 external=1");
  T_CHECK_STR("commit_vote", votes(&r), "1110");
  result_run_free(&r);
  s.destroy(s.self);

  T_SECTION("safety: the faulty node may commit anything");
  s = obs_safety_create(4, faulty3);
  feed_inputs(obs, n_obs);
  AT(10, ev_valid_vote(0, 0, 1, VA));
  AT(10, ev_valid_vote(2, 0, 2, VA));
  AT(15, ev_committed(3, 3, STR("nobody proposed this")));
  AT(20, ev_committed(0, 4, VA));
  AT(30, ev_committed(2, 5, VA));
  fresh(&r, 4);
  s.finish(s.self, &r);
  T_CHECK_STR("everything holds", flags(&r), "agreement=1 validity=1 honest=1 external=1");
  T_CHECK_STR("commit_vote of the faulty node is false", votes(&r), "1010");
  result_run_free(&r);
  s.destroy(s.self);

  T_SECTION("safety: a value that nobody proposed");
  s = obs_safety_create(4, faulty3);
  feed_inputs(obs, n_obs);
  AT(10, ev_valid_vote(0, 0, 1, STR("value-of-9")));
  AT(10, ev_valid_vote(2, 0, 2, STR("value-of-9")));
  AT(20, ev_committed(0, 3, STR("value-of-9")));
  AT(30, ev_committed(2, 4, STR("value-of-9")));
  fresh(&r, 4);
  s.finish(s.self, &r);
  T_CHECK_STR("validity and honest validity fail", flags(&r), "agreement=1 validity=0 honest=0 external=1");
  T_CHECK_STR("commit_vote", votes(&r), "1010");
  result_run_free(&r);
  s.destroy(s.self);

  T_SECTION("safety: a value proposed only by the faulty node");
  s = obs_safety_create(4, faulty3);
  feed_inputs(obs, n_obs);
  AT(10, ev_valid_vote(0, 3, 1, VD));
  AT(10, ev_valid_vote(1, 3, 2, VD));
  AT(20, ev_committed(0, 3, VD));
  AT(30, ev_committed(1, 4, VD));
  fresh(&r, 4);
  s.finish(s.self, &r);
  T_CHECK_STR("validity holds, honest validity fails", flags(&r), "agreement=1 validity=1 honest=0 external=1");
  T_CHECK_STR("commit_vote", votes(&r), "1100");
  result_run_free(&r);
  s.destroy(s.self);

  T_SECTION("safety: the validity of the lowest-numbered node decides");
  /* node 1 commits a value nobody proposed, node 2 an input: validity is judged on node 1 */
  s = obs_safety_create(4, faulty3);
  feed_inputs(obs, n_obs);
  AT(10, ev_valid_vote(1, 1, 1, STR("value-of-9")));
  AT(10, ev_valid_vote(2, 2, 2, VC));
  AT(20, ev_committed(2, 3, VC));
  AT(30, ev_committed(1, 4, STR("value-of-9")));
  fresh(&r, 4);
  s.finish(s.self, &r);
  T_CHECK_STR("agreement and validity fail", flags(&r), "agreement=0 validity=0 honest=0 external=1");
  result_run_free(&r);
  s.destroy(s.self);

  T_SECTION("safety: a commit without a valid vote for exactly that value");
  s = obs_safety_create(4, faulty3);
  feed_inputs(obs, n_obs);
  AT(10, ev_valid_vote(0, 2, 1, VC));                   /* a vote for another value */
  AT(10, ev_valid_vote(0, 0, 2, STR("value-of-0!")));   /* the value is a prefix of the voted one */
  AT(10, ev_valid_vote(0, 0, 3, STR("value-of-")));     /* the voted value is a prefix of it */
  AT(10, ev_valid_vote(1, 0, 4, VA));                   /* a vote at another node */
  AT(10, ev_valid_vote(2, 0, 5, VA));
  AT(20, ev_committed(0, 6, VA));
  AT(21, ev_valid_vote(0, 0, 7, VA));                   /* the right vote, after the commit */
  AT(30, ev_committed(2, 8, VA));
  fresh(&r, 4);
  s.finish(s.self, &r);
  T_CHECK_STR("external validity fails", flags(&r), "agreement=1 validity=1 honest=1 external=0");
  T_CHECK_STR("commit_vote: node 0 had no vote for the value at its commit, node 2 had", votes(&r), "0010");
  result_run_free(&r);
  s.destroy(s.self);

  T_SECTION("safety: a vote handled in the step of the commit counts, and only the first commit is judged");
  s = obs_safety_create(4, faulty3);
  feed_inputs(obs, n_obs);
  AT(20, ev_valid_vote(0, 0, 1, VA));
  AT(20, ev_valid_vote(0, 0, 2, VA)); /* a repeated vote */
  AT(20, ev_committed(0, 2, VA));
  AT(30, ev_committed(0, 3, VB)); /* a second commit event of node 0, without vote, is ignored */
  fresh(&r, 4);
  s.finish(s.self, &r);
  T_CHECK_STR("everything holds", flags(&r), "agreement=1 validity=1 honest=1 external=1");
  T_CHECK_STR("commit_vote", votes(&r), "1000");
  result_run_free(&r);
  s.destroy(s.self);

  T_SECTION("safety: no non-faulty node committed");
  s = obs_safety_create(4, faulty3);
  feed_inputs(obs, n_obs);
  AT(15, ev_committed(3, 1, STR("nobody proposed this")));
  fresh(&r, 4);
  r.agreement = r.validity = r.validity_honest = r.external_validity = false;
  r.parties[3].commit_vote = true;
  s.finish(s.self, &r);
  T_CHECK_STR("all four hold", flags(&r), "agreement=1 validity=1 honest=1 external=1");
  T_CHECK_STR("commit_vote is false everywhere", votes(&r), "0000");
  result_run_free(&r);
  s.destroy(s.self);

  T_SECTION("safety: empty values and missing inputs");
  /* nodes 0 and 1 commit the empty value; no node has it as input (node 2 has no input at all) */
  s = obs_safety_create(3, NULL);
  AT(0, ev_assigned(0, 0, IN_PROPOSE, 0, VA));
  AT(0, ev_assigned(1, 1, IN_PROPOSE, 0, VB));
  AT(10, ev_valid_vote(0, 0, 1, NONE));
  AT(20, ev_committed(0, 2, NONE));
  AT(20, ev_committed(1, 3, NONE));
  fresh(&r, 3);
  s.finish(s.self, &r);
  T_CHECK_STR("the empty value is not the input of a node without input", flags(&r), "agreement=1 validity=0 honest=0 external=0");
  T_CHECK_STR("the valid vote for the empty value counts at node 0", votes(&r), "100");
  AT(25, ev_assigned(2, 2, IN_PROPOSE, 0, NONE)); /* now node 2 does propose the empty value */
  s.finish(s.self, &r);
  T_CHECK_STR("once a node proposes the empty value, validity holds", flags(&r), "agreement=1 validity=1 honest=1 external=0");
  result_run_free(&r);
  s.destroy(s.self);
}

/* ---- hash chain ---- */

static bool is_hex32(const char *s) {
  if (strlen(s) != 32) return false;
  for (int i = 0; i < 32; i++)
    if (!((s[i] >= '0' && s[i] <= '9') || (s[i] >= 'a' && s[i] <= 'f'))) return false;
  return true;
}

/* The digest of a chain of one event. */
static const char *hash_one(sim_time now, struct event e) {
  static char bufs[4][33];
  static int next;
  char *buf = bufs[next++ & 3];
  struct observer h = obs_hashchain_create();
  struct result_run r;
  h.on(h.self, now, &e);
  fresh(&r, 1);
  h.finish(h.self, &r);
  memcpy(buf, r.trace_hash, 33);
  result_run_free(&r);
  h.destroy(h.self);
  return buf;
}

static void test_hashchain(void) {
  struct result_run r, r2;
  struct observer h, h2;
  const struct observer *obs;
  size_t n_obs = 1;

  T_SECTION("hash chain: the main sequence");
  /* The 25 lines of the main sequence, MD5 computed outside the simulator:
   *   P10|0|0|1|2|0000000000001111|0   P20|2|0|1|0|0000000000002222|0   P22|1|0|0|0|0000000000003333|0
   *   P30|3|0|0|0|0000000000004444|0   D66|1|0|0|48|100   D66|2|0|0|48|100   D67|3|0|0|48|100
   *   D71|1|0|1|92|500   D71|2|0|1|92|501   D72|2|0|2|80|502   D77|0|2|0|58|101
   *   P80|0|1|0|0|0000000000006666|0   P90|0|3|0|0|0000000000007777|1   P95|0|3|0|0|0000000000008888|1
   *   P100|0|2|0|0|0000000000009999|0   P150|1|1|0|0|0000000000005555|0   X200|1
   *   C250|3|10|87a6564311184704   R250|3
   *   C300|0|10|87a6594311184c1d   R300|0   C320|2|10|87a6594311184c1d   R325|2
   *   C330|0|10|87a65743111848b7   R330|0
   * FNV-1a: "value-of-0" 87a6594311184c1d, "value-of-2" 87a65743111848b7, "value-of-3" 87a6564311184704 */
  h = obs_hashchain_create();
  obs = &h;
  feed_main(obs, n_obs);
  fresh(&r, 4);
  h.finish(h.self, &r);
  T_CHECK_STR("digest of the known lines", r.trace_hash, "9e50e59c4bd08160144b7dd77f7a4a59");
  T_CHECK("32 lower-case hexadecimal characters", is_hex32(r.trace_hash));
  h2 = obs_hashchain_create();
  obs = &h2;
  feed_main(obs, n_obs);
  fresh(&r2, 4);
  h2.finish(h2.self, &r2);
  T_CHECK_STR("the same events give the same digest", r2.trace_hash, r.trace_hash);
  h.finish(h.self, &r2);
  T_CHECK_STR("finish can be repeated", r2.trace_hash, "9e50e59c4bd08160144b7dd77f7a4a59");
  /* one more event on the second chain only */
  AT(340, ev_returned(1, 30));
  h2.finish(h2.self, &r2);
  T_CHECK("one more event changes the digest", strcmp(r2.trace_hash, r.trace_hash) != 0 && is_hex32(r2.trace_hash));
  result_run_free(&r);
  result_run_free(&r2);
  h.destroy(h.self);
  h2.destroy(h2.self);

  T_SECTION("hash chain: one line per kind");
  h = obs_hashchain_create();
  fresh(&r, 1);
  h.finish(h.self, &r);
  T_CHECK_STR("the empty chain is the MD5 of nothing", r.trace_hash, "d41d8cd98f00b204e9800998ecf8427e");
  result_run_free(&r);
  h.destroy(h.self);
  T_CHECK_STR("D5|1|0|0|48|7", hash_one(5, ev_delivered(1, 0, DG_PROTOCOL, 7, 48, 3, 2)), "86fe2fe264aad86bcb192799085c72b3");
  T_CHECK_STR("P6|1|3|2|5|00000000deadbeef|1", hash_one(6, ev_polled(1, STEP_POLL, 9, 0xdeadbeef, 2, 5, true)),
              "d860217def228e7d8408eb935492803b");
  T_CHECK_STR("C7|2|10|87a6594311184c1d", hash_one(7, ev_committed(2, 4, VA)), "f2a888aacad3a15176ee4240a9d717fc");
  T_CHECK_STR("C7|2|0|cbf29ce484222325 (the empty value)", hash_one(7, ev_committed(2, 4, NONE)), "0c2d8d5720a05c6debe0efd138b49404");
  struct event sized = ev_committed(2, 4, VA);
  sized.size = 99; /* the line carries the size field of the event */
  T_CHECK_STR("C7|2|99|87a6594311184c1d", hash_one(7, sized), "aea68c2980f95547e9b25d09db486395");
  T_CHECK_STR("R7|2", hash_one(7, ev_returned(2, 4)), "1b2a1fc81dde1ca8b1d6eb86717546bf");
  T_CHECK_STR("X8|3", hash_one(8, ev_crashed(3)), "456bce0832eba347b837eadf901f8e1d");
  struct event big = ev_delivered(2147483647, -1, DG_ASKS_RECON, UINT64_MAX, INT64_MAX, 0, 0);
  T_CHECK_STR("D9223372036854775807|2147483647|-1|2|9223372036854775807|18446744073709551615", hash_one(INT64_MAX, big),
              "cb79213cc2ee9d2fc94c58c07163f08f");
  h = obs_hashchain_create();
  obs = &h;
  AT(5, ev_delivered(1, 0, DG_PROTOCOL, 7, 48, 3, 2));
  AT(7, ev_returned(2, 4));
  fresh(&r, 1);
  h.finish(h.self, &r);
  T_CHECK_STR("two lines are chained in order", r.trace_hash, "2773135a6bd14c0e79437003e0d42f6a");
  result_run_free(&r);
  h.destroy(h.self);

  T_SECTION("hash chain: every field of a line changes the digest");
  char d[33], p[33], c[33]; /* copies: hash_one reuses its buffers */
  strcpy(d, hash_one(5, ev_delivered(1, 0, DG_PROTOCOL, 7, 48, 3, 2)));
  T_CHECK("delivered: time", strcmp(d, hash_one(6, ev_delivered(1, 0, DG_PROTOCOL, 7, 48, 3, 2))) != 0);
  T_CHECK("delivered: receiver", strcmp(d, hash_one(5, ev_delivered(2, 0, DG_PROTOCOL, 7, 48, 3, 2))) != 0);
  T_CHECK("delivered: sender", strcmp(d, hash_one(5, ev_delivered(1, 3, DG_PROTOCOL, 7, 48, 3, 2))) != 0);
  T_CHECK("delivered: class", strcmp(d, hash_one(5, ev_delivered(1, 0, DG_ASKS_SHARE, 7, 48, 3, 2))) != 0);
  T_CHECK("delivered: size", strcmp(d, hash_one(5, ev_delivered(1, 0, DG_PROTOCOL, 7, 49, 3, 2))) != 0);
  T_CHECK("delivered: id", strcmp(d, hash_one(5, ev_delivered(1, 0, DG_PROTOCOL, 8, 48, 3, 2))) != 0);
  T_CHECK("delivered: the send time and the inbox length are not in the line",
          strcmp(d, hash_one(5, ev_delivered(1, 0, DG_PROTOCOL, 7, 48, 4, 9))) == 0);
  strcpy(p, hash_one(6, ev_polled(1, STEP_POLL, 9, 0xdeadbeef, 2, 5, true)));
  T_CHECK("polled: time", strcmp(p, hash_one(7, ev_polled(1, STEP_POLL, 9, 0xdeadbeef, 2, 5, true))) != 0);
  T_CHECK("polled: node", strcmp(p, hash_one(6, ev_polled(0, STEP_POLL, 9, 0xdeadbeef, 2, 5, true))) != 0);
  T_CHECK("polled: step kind", strcmp(p, hash_one(6, ev_polled(1, STEP_MSG, 9, 0xdeadbeef, 2, 5, true))) != 0);
  T_CHECK("polled: payloads", strcmp(p, hash_one(6, ev_polled(1, STEP_POLL, 9, 0xdeadbeef, 3, 5, true))) != 0);
  T_CHECK("polled: requests", strcmp(p, hash_one(6, ev_polled(1, STEP_POLL, 9, 0xdeadbeef, 2, 6, true))) != 0);
  T_CHECK("polled: fingerprint", strcmp(p, hash_one(6, ev_polled(1, STEP_POLL, 9, 0xdeadbeee, 2, 5, true))) != 0);
  T_CHECK("polled: bare flag", strcmp(p, hash_one(6, ev_polled(1, STEP_POLL, 9, 0xdeadbeef, 2, 5, false))) != 0);
  T_CHECK("polled: the step id is not in the line", strcmp(p, hash_one(6, ev_polled(1, STEP_POLL, 10, 0xdeadbeef, 2, 5, true))) == 0);
  strcpy(c, hash_one(7, ev_committed(2, 4, VA)));
  T_CHECK("committed: time", strcmp(c, hash_one(8, ev_committed(2, 4, VA))) != 0);
  T_CHECK("committed: node", strcmp(c, hash_one(7, ev_committed(1, 4, VA))) != 0);
  T_CHECK("committed: value", strcmp(c, hash_one(7, ev_committed(2, 4, VB))) != 0);
  T_CHECK("committed: the step id is not in the line", strcmp(c, hash_one(7, ev_committed(2, 5, VA))) == 0);
  T_CHECK("returned: time and node", strcmp(hash_one(7, ev_returned(2, 4)), hash_one(8, ev_returned(2, 4))) != 0 &&
                                         strcmp(hash_one(7, ev_returned(2, 4)), hash_one(7, ev_returned(3, 4))) != 0);
  T_CHECK("crashed: time and node", strcmp(hash_one(8, ev_crashed(3)), hash_one(9, ev_crashed(3))) != 0 &&
                                        strcmp(hash_one(8, ev_crashed(3)), hash_one(8, ev_crashed(2))) != 0);
  T_CHECK("returned and crashed lines differ", strcmp(hash_one(7, ev_returned(2, 4)), hash_one(7, ev_crashed(2))) != 0);

  T_SECTION("hash chain: the other kinds do not enter the chain");
  const char *empty = "d41d8cd98f00b204e9800998ecf8427e";
  T_CHECK_STR("assigned", hash_one(1, ev_assigned(0, 0, IN_PROPOSE, 1, VA)), empty);
  T_CHECK_STR("proposed", hash_one(1, ev_proposed(0, 1, VA)), empty);
  T_CHECK_STR("valid_vote", hash_one(1, ev_valid_vote(0, 1, 1, VA)), empty);
  T_CHECK_STR("emitted", hash_one(1, ev_emitted(0, 1, VA, false)), empty);
  T_CHECK_STR("sent", hash_one(1, ev_sent(0, 1, DG_PROTOCOL, 1, 48, 2)), empty);
  T_CHECK_STR("self_delivered", hash_one(1, ev_self_delivered(0, 1, 20, 1)), empty);
  T_CHECK_STR("dropped", hash_one(1, ev_dropped(0, 1, DG_PROTOCOL, 1, 48, 0)), empty);
  T_CHECK_STR("cpu_begin", hash_one(1, ev_cpu_begin(0, -1, STEP_POLL, 1, 1, 1, 0, 0, NULL)), empty);
  T_CHECK_STR("cpu_done", hash_one(1, ev_cpu_done(0, STEP_POLL, 1, 1, 0)), empty);
  T_CHECK_STR("func_request", hash_one(1, ev_func_request(0, 0, FOP_DEAL, 1, VA, NONE, FUNC_ACCEPTED)), empty);
  T_CHECK_STR("func_reveal", hash_one(1, ev_func_reveal(0, 0, CB_EVAL, 1, VA, VB, 3)), empty);
  T_CHECK_STR("func_delivered", hash_one(1, ev_func_delivered(0, 0, CB_EVAL, 1, 1, VA, VB, 3)), empty);
}

/* ---- trace ---- */

/* The trace sequence: 3 nodes, at least one event of every kind, every optional field once present and
 * once absent. V is ten bytes, of which eight are shown. */
static void feed_trace(const struct observer *obs, size_t n_obs) {
  const struct bytes v = STR("0123456789");
  const struct prim_calls prims = {{[PRIM_HASH] = 2, [PRIM_ASKS_SHARE] = 1}};
  AT(0, ev_assigned(1, 1, IN_PROPOSE, 1000, v));
  AT(0, ev_assigned(0, 1, IN_VALID_VOTE, 2000, v));
  AT(1000, ev_cpu_begin(1, -1, STEP_INPUT, 1, 1000, 123456, 1, 3, &prims));
  AT(1000, ev_proposed(1, 1, v));
  AT(1000, ev_polled(1, STEP_INPUT, 1, 0xfedcba9876543210ULL, 1, 3, false));
  AT(2000, ev_cpu_done(1, STEP_INPUT, 1, 1000, 1));
  AT(2000, ev_emitted(1, 7, STR("\xde\xad\xbe\xef"), true));
  AT(2000, ev_sent(1, 0, DG_PROTOCOL, 7, 32, 52000));
  AT(2000, ev_self_delivered(1, 7, 4, 1));
  AT(2000, ev_func_request(1, 1, FOP_DEAL, 1, NONE, NONE, FUNC_ACCEPTED));
  AT(2000, ev_func_request(1, 2, FOP_CALL_EVAL, 1, STR("tg"), STR("d1"), FUNC_DROPPED));
  AT(2000, ev_sent(1, 2, DG_ASKS_SHARE, 8, 92, 52100));
  AT(3000, ev_crashed(2));
  AT(52100, ev_dropped(2, 1, DG_ASKS_SHARE, 8, 92, 2000));
  AT(52700, ev_delivered(0, 1, DG_PROTOCOL, 7, 32, 2000, 2));
  AT(52700, ev_cpu_begin(0, 1, STEP_MSG, 2, 300, 0, 0, 0, NULL));
  AT(52700, ev_valid_vote(0, 1, 2, v));
  AT(53000, ev_func_reveal(0, 2, CB_EVAL, 3, STR("tg"), STR("d1"), 4000000000ULL));
  AT(54000, ev_func_delivered(0, 2, CB_EVAL, 3, 53000, STR("tg"), STR("d1"), 4000000000ULL));
  AT(54000, ev_func_reveal(0, -1, CB_CRH, 4, STR("abc"), NONE, 0));
  AT(1500000000, ev_polled(0, STEP_POLL, 9, 0, 0, 0, true));
  AT(1600000000, ev_committed(0, 10, v));
  AT(1600000000, ev_returned(0, 10));
  AT(1600001000, ev_sent(0, 1, 7, 11, 5, 1600002000)); /* 7 is not a datagram class */
}

#define TRACE_LINES 24

static const char *const trace_json[TRACE_LINES] = {
    "{\"t\":0,\"ev\":\"assigned\",\"node\":1,\"peer\":1,\"class\":\"propose\",\"size\":10,\"t0\":1000,\"value\":\"3031323334353637\",\"value_len\":10}",
    "{\"t\":0,\"ev\":\"assigned\",\"node\":0,\"peer\":1,\"class\":\"valid_vote\",\"size\":10,\"t0\":2000,\"value\":\"3031323334353637\",\"value_len\":10}",
    "{\"t\":1000,\"ev\":\"cpu_begin\",\"node\":1,\"peer\":-1,\"class\":\"input\",\"id\":1,\"t0\":1000,\"num\":123456,\"count\":1,\"count2\":3,\"prims\":{\"hash\":2,\"asks_share\":1}}",
    "{\"t\":1000,\"ev\":\"proposed\",\"node\":1,\"id\":1,\"size\":10,\"value\":\"3031323334353637\",\"value_len\":10}",
    "{\"t\":1000,\"ev\":\"polled\",\"node\":1,\"class\":\"input\",\"id\":1,\"num\":18364758544493064720,\"count\":1,\"count2\":3,\"flag\":false}",
    "{\"t\":2000,\"ev\":\"cpu_done\",\"node\":1,\"class\":\"input\",\"id\":1,\"t0\":1000,\"count\":1}",
    "{\"t\":2000,\"ev\":\"emitted\",\"node\":1,\"id\":7,\"size\":4,\"value\":\"deadbeef\",\"value_len\":4,\"flag\":true}",
    "{\"t\":2000,\"ev\":\"sent\",\"node\":1,\"peer\":0,\"class\":\"protocol\",\"id\":7,\"size\":32,\"t0\":52000}",
    "{\"t\":2000,\"ev\":\"self_delivered\",\"node\":1,\"peer\":1,\"class\":\"protocol\",\"id\":7,\"size\":4,\"count\":1}",
    "{\"t\":2000,\"ev\":\"func_request\",\"node\":1,\"peer\":1,\"class\":\"deal\",\"id\":1,\"value\":\"\",\"value_len\":0,\"count\":1}",
    "{\"t\":2000,\"ev\":\"func_request\",\"node\":1,\"peer\":2,\"class\":\"call_eval\",\"id\":1,\"value\":\"7467\",\"value_len\":2,\"data\":\"6431\",\"count\":0}",
    "{\"t\":2000,\"ev\":\"sent\",\"node\":1,\"peer\":2,\"class\":\"asks_share\",\"id\":8,\"size\":92,\"t0\":52100}",
    "{\"t\":3000,\"ev\":\"crashed\",\"node\":2}",
    "{\"t\":52100,\"ev\":\"dropped\",\"node\":2,\"peer\":1,\"class\":\"asks_share\",\"id\":8,\"size\":92,\"t0\":2000}",
    "{\"t\":52700,\"ev\":\"delivered\",\"node\":0,\"peer\":1,\"class\":\"protocol\",\"id\":7,\"size\":32,\"t0\":2000,\"count\":2}",
    "{\"t\":52700,\"ev\":\"cpu_begin\",\"node\":0,\"peer\":1,\"class\":\"msg\",\"id\":2,\"t0\":300,\"num\":0,\"count\":0,\"count2\":0,\"prims\":{}}",
    "{\"t\":52700,\"ev\":\"valid_vote\",\"node\":0,\"peer\":1,\"id\":2,\"size\":10,\"value\":\"3031323334353637\",\"value_len\":10}",
    "{\"t\":53000,\"ev\":\"func_reveal\",\"node\":0,\"peer\":2,\"class\":\"eval\",\"id\":3,\"value\":\"7467\",\"value_len\":2,\"data\":\"6431\",\"num\":4000000000}",
    "{\"t\":54000,\"ev\":\"func_delivered\",\"node\":0,\"peer\":2,\"class\":\"eval\",\"id\":3,\"t0\":53000,\"value\":\"7467\",\"value_len\":2,\"data\":\"6431\",\"num\":4000000000}",
    "{\"t\":54000,\"ev\":\"func_reveal\",\"node\":0,\"peer\":-1,\"class\":\"crh\",\"id\":4,\"value\":\"616263\",\"value_len\":3,\"num\":0}",
    "{\"t\":1500000000,\"ev\":\"polled\",\"node\":0,\"class\":\"poll\",\"id\":9,\"num\":0,\"count\":0,\"count2\":0,\"flag\":true}",
    "{\"t\":1600000000,\"ev\":\"committed\",\"node\":0,\"id\":10,\"size\":10,\"value\":\"3031323334353637\",\"value_len\":10}",
    "{\"t\":1600000000,\"ev\":\"returned\",\"node\":0,\"id\":10}",
    "{\"t\":1600001000,\"ev\":\"sent\",\"node\":0,\"peer\":1,\"class\":\"7\",\"id\":11,\"size\":5,\"t0\":1600002000}",
};

static const char *const trace_text[TRACE_LINES] = {
    "t=0.000000 node=1 assigned peer=1 class=propose size=10 t0=1000 value=3031323334353637 value_len=10",
    "t=0.000000 node=0 assigned peer=1 class=valid_vote size=10 t0=2000 value=3031323334353637 value_len=10",
    "t=0.000001 node=1 cpu_begin peer=-1 class=input id=1 t0=1000 num=123456 count=1 count2=3 prims=hash:2,asks_share:1",
    "t=0.000001 node=1 proposed id=1 size=10 value=3031323334353637 value_len=10",
    "t=0.000001 node=1 polled class=input id=1 num=18364758544493064720 count=1 count2=3 flag=false",
    "t=0.000002 node=1 cpu_done class=input id=1 t0=1000 count=1",
    "t=0.000002 node=1 emitted id=7 size=4 value=deadbeef value_len=4 flag=true",
    "t=0.000002 node=1 sent peer=0 class=protocol id=7 size=32 t0=52000",
    "t=0.000002 node=1 self_delivered peer=1 class=protocol id=7 size=4 count=1",
    "t=0.000002 node=1 func_request peer=1 class=deal id=1 value=- value_len=0 count=1",
    "t=0.000002 node=1 func_request peer=2 class=call_eval id=1 value=7467 value_len=2 data=6431 count=0",
    "t=0.000002 node=1 sent peer=2 class=asks_share id=8 size=92 t0=52100",
    "t=0.000003 node=2 crashed",
    "t=0.000052 node=2 dropped peer=1 class=asks_share id=8 size=92 t0=2000",
    "t=0.000053 node=0 delivered peer=1 class=protocol id=7 size=32 t0=2000 count=2",
    "t=0.000053 node=0 cpu_begin peer=1 class=msg id=2 t0=300 num=0 count=0 count2=0 prims=-",
    "t=0.000053 node=0 valid_vote peer=1 id=2 size=10 value=3031323334353637 value_len=10",
    "t=0.000053 node=0 func_reveal peer=2 class=eval id=3 value=7467 value_len=2 data=6431 num=4000000000",
    "t=0.000054 node=0 func_delivered peer=2 class=eval id=3 t0=53000 value=7467 value_len=2 data=6431 num=4000000000",
    "t=0.000054 node=0 func_reveal peer=-1 class=crh id=4 value=616263 value_len=3 num=0",
    "t=1.500000 node=0 polled class=poll id=9 num=0 count=0 count2=0 flag=true",
    "t=1.600000 node=0 committed id=10 size=10 value=3031323334353637 value_len=10",
    "t=1.600000 node=0 returned id=10",
    "t=1.600001 node=0 sent peer=1 class=7 id=11 size=5 t0=1600002000",
};

/* The node each line of the trace sequence is about. */
static const int trace_node[TRACE_LINES] = {1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0};

/* The lines of a file (without their newlines); *count is -1 if the file cannot be read. A file that
 * does not end with a newline counts one more (partial) line. */
static char **read_lines(const char *path, int *count) {
  char *text = file_read(path, NULL);
  *count = -1;
  if (!text) return NULL;
  char **lines = NULL;
  size_t n = 0, cap = 0;
  for (char *p = text; *p;) {
    char *nl = strchr(p, '\n');
    VEC_RESERVE(lines, n, cap);
    lines[n++] = p;
    if (!nl) break;
    *nl = 0;
    p = nl + 1;
  }
  VEC_RESERVE(lines, n, cap);
  lines[n] = text; /* kept for free_lines */
  *count = (int)n;
  return lines;
}

static void free_lines(char **lines, int count) {
  if (!lines) return;
  free(lines[count]);
  free(lines);
}

/* Compares a trace file with the expected lines of the nodes selected by `only` (-1 = every node). */
static void check_trace_file(const char *what, const char *path, const char *const *want, int only) {
  int count, expected = 0;
  char name[160];
  char **lines = read_lines(path, &count);
  for (int i = 0; i < TRACE_LINES; i++) expected += only < 0 || trace_node[i] == only;
  snprintf(name, sizeof name, "%s: %d lines", what, expected);
  T_CHECK_INT(name, count, expected);
  int k = 0;
  for (int i = 0; i < TRACE_LINES; i++) {
    if (only >= 0 && trace_node[i] != only) continue;
    snprintf(name, sizeof name, "%s: line %d is event %d", what, k + 1, i + 1);
    T_CHECK_STR(name, k < count ? lines[k] : "(missing)", want[i]);
    k++;
  }
  free_lines(lines, count);
}

static void test_trace(void) {
  const char *dir = t_temp_dir("simc-observers");
  struct observer t;
  const struct observer *obs = &t;
  size_t n_obs = 1;
  struct result_run r;
  char *path, *n0, *n1, *n2;

  T_SECTION("trace: JSON lines with per-node files");
  path = path_join(dir, "trace-3.jsonl");
  n0 = path_join(dir, "trace-3-node-0.jsonl");
  n1 = path_join(dir, "trace-3-node-1.jsonl");
  n2 = path_join(dir, "trace-3-node-2.jsonl");
  t = obs_trace_create(path, false, true);
  T_CHECK("the observer is created", t.self != NULL && t.on != NULL && t.destroy != NULL);
  T_CHECK("the trace file exists, no per-node file yet", file_exists(path) && !file_exists(n0) && !file_exists(n1) && !file_exists(n2));
  AT(0, ev_assigned(1, 1, IN_PROPOSE, 1000, STR("0123456789")));
  T_CHECK("the file of node 1 is created by its first event, the others are not", file_exists(n1) && !file_exists(n0) && !file_exists(n2));
  t.destroy(t.self);
  t = obs_trace_create(path, false, true); /* a new observer starts the files again */
  feed_trace(obs, n_obs);
  fresh(&r, 3);
  struct result_run before;
  memcpy(&before, &r, sizeof r);
  if (t.finish) t.finish(t.self, &r);
  T_CHECK("finish writes nothing into the record", memcmp(&before, &r, sizeof r) == 0);
  check_trace_file("after finish, before destroy", path, trace_json, -1);
  t.destroy(t.self);
  result_run_free(&r);
  check_trace_file("trace-3.jsonl", path, trace_json, -1);
  check_trace_file("trace-3-node-0.jsonl", n0, trace_json, 0);
  check_trace_file("trace-3-node-1.jsonl", n1, trace_json, 1);
  check_trace_file("trace-3-node-2.jsonl", n2, trace_json, 2);
  free(path), free(n0), free(n1), free(n2);

  T_SECTION("trace: text lines with per-node files");
  path = path_join(dir, "t.txt");
  n0 = path_join(dir, "t-node-0.txt");
  n1 = path_join(dir, "t-node-1.txt");
  n2 = path_join(dir, "t-node-2.txt");
  t = obs_trace_create(path, true, true);
  feed_trace(obs, n_obs);
  t.destroy(t.self);
  check_trace_file("t.txt", path, trace_text, -1);
  check_trace_file("t-node-0.txt", n0, trace_text, 0);
  check_trace_file("t-node-1.txt", n1, trace_text, 1);
  check_trace_file("t-node-2.txt", n2, trace_text, 2);
  free(path), free(n0), free(n1), free(n2);

  T_SECTION("trace: without per-node files");
  path = path_join(dir, "single.jsonl");
  n0 = path_join(dir, "single-node-0.jsonl");
  n1 = path_join(dir, "single-node-1.jsonl");
  t = obs_trace_create(path, false, false);
  feed_trace(obs, n_obs);
  t.destroy(t.self);
  check_trace_file("single.jsonl", path, trace_json, -1);
  T_CHECK("no per-node file is written", !file_exists(n0) && !file_exists(n1));
  free(path), free(n0), free(n1);

  T_SECTION("trace: names of the per-node files");
  char *sub = path_join(dir, "run.d");
  T_CHECK("a directory with a dot in its name", mkdir_p(sub) == 0);
  path = path_join(sub, "trace"); /* no extension: the dot of the directory is not one */
  n1 = path_join(sub, "trace-node-1");
  t = obs_trace_create(path, true, true);
  feed_trace(obs, n_obs);
  t.destroy(t.self);
  check_trace_file("run.d/trace-node-1", n1, trace_text, 1);
  free(path), free(n1);
  path = path_join(sub, ".hidden"); /* a leading dot is not an extension either */
  n2 = path_join(sub, ".hidden-node-2");
  t = obs_trace_create(path, false, true);
  feed_trace(obs, n_obs);
  t.destroy(t.self);
  check_trace_file("run.d/.hidden-node-2", n2, trace_json, 2);
  free(path), free(n2);
  path = path_join(sub, "a.b.jsonl"); /* only the last extension is moved */
  n0 = path_join(sub, "a.b-node-0.jsonl");
  t = obs_trace_create(path, false, true);
  feed_trace(obs, n_obs);
  t.destroy(t.self);
  check_trace_file("run.d/a.b-node-0.jsonl", n0, trace_json, 0);
  free(path), free(n0), free(sub);

  T_SECTION("trace: a file that cannot be created");
  path = path_join(dir, "no-such-directory/trace.jsonl");
  t = obs_trace_create(path, false, true);
  T_CHECK("self is NULL", t.self == NULL);
  feed_trace(obs, n_obs); /* using it anyway is harmless */
  fresh(&r, 3);
  if (t.finish) t.finish(t.self, &r);
  if (t.destroy) t.destroy(t.self);
  T_CHECK("nothing was written", !file_exists(path));
  result_run_free(&r);
  free(path);

  T_SECTION("trace: a node outside every range gets no file of its own");
  path = path_join(dir, "odd.jsonl");
  n0 = path_join(dir, "odd-node--1.jsonl");
  t = obs_trace_create(path, false, true);
  AT(5, ev_crashed(-1));
  t.destroy(t.self);
  int count;
  char **lines = read_lines(path, &count);
  T_CHECK_INT("one line", count, 1);
  T_CHECK_STR("the event is in the main file", count == 1 ? lines[0] : "", "{\"t\":5,\"ev\":\"crashed\",\"node\":-1}");
  T_CHECK("no file for node -1", !file_exists(n0));
  free_lines(lines, count);
  free(path), free(n0);
}

/* ---- fairness ---- */

static struct fairness_result fairness_of(struct observer f) {
  struct result_run r;
  fresh(&r, 4);
  /* finish must overwrite every field */
  r.fairness.big_step = r.fairness.poll_gap = r.fairness.callback_wait = r.fairness.small_step = r.fairness.deal_delay = 4242;
  r.fairness.late_evals = 4242;
  f.finish(f.self, &r);
  struct fairness_result out = r.fairness;
  result_run_free(&r);
  return out;
}

static void test_fairness(void) {
  struct observer f;
  const struct observer *obs = &f;
  size_t n_obs = 1;
  struct fairness_result fr;

  T_SECTION("fairness: no event");
  f = obs_fairness_create(4, faulty3);
  fr = fairness_of(f);
  T_CHECK_INT("big_step has no sample", fr.big_step, SIM_TIME_NEVER);
  T_CHECK_INT("poll_gap has no sample", fr.poll_gap, SIM_TIME_NEVER);
  T_CHECK_INT("callback_wait has no sample", fr.callback_wait, SIM_TIME_NEVER);
  T_CHECK_INT("small_step has no sample", fr.small_step, SIM_TIME_NEVER);
  T_CHECK_INT("deal_delay has no sample", fr.deal_delay, SIM_TIME_NEVER);
  T_CHECK_INT("no late evaluation", fr.late_evals, 0);
  T_CHECK("evaluations are prompt", fr.evals_prompt);
  f.destroy(f.self);

  T_SECTION("fairness: only events that give no sample");
  f = obs_fairness_create(4, faulty3);
  AT(10, ev_polled(3, STEP_POLL, 1, 0, 0, 0, true));                        /* a faulty node polls */
  AT(20, ev_delivered(3, 0, DG_PROTOCOL, 1, 48, 5, 1));                     /* to a faulty node */
  AT(20, ev_delivered(0, 3, DG_PROTOCOL, 2, 48, 5, 1));                     /* from a faulty node */
  AT(20, ev_delivered(1, 0, DG_ASKS_SHARE, 3, 92, 5, 1));                   /* not a protocol datagram */
  AT(30, ev_func_delivered(3, 0, CB_DEAL, 1, 10, STR("tg"), NONE, 0));      /* a callback of a faulty node */
  AT(40, ev_dropped(1, 0, DG_PROTOCOL, 4, 48, 5));
  AT(40, ev_self_delivered(0, 5, 20, 1));
  fr = fairness_of(f);
  T_CHECK("every constant is still SIM_TIME_NEVER",
          fr.big_step == SIM_TIME_NEVER && fr.poll_gap == SIM_TIME_NEVER && fr.callback_wait == SIM_TIME_NEVER &&
              fr.small_step == SIM_TIME_NEVER && fr.deal_delay == SIM_TIME_NEVER);
  T_CHECK("and evaluations are prompt", fr.late_evals == 0 && fr.evals_prompt);
  f.destroy(f.self);

  T_SECTION("fairness: big_step");
  f = obs_fairness_create(4, faulty3);
  AT(100, ev_delivered(1, 0, DG_PROTOCOL, 1, 48, 40, 1));    /* 60 */
  AT(150, ev_delivered(2, 0, DG_PROTOCOL, 1, 48, 50, 1));    /* 100: the largest between non-faulty nodes */
  AT(160, ev_delivered(0, 2, DG_PROTOCOL, 2, 48, 90, 1));    /* 70 */
  AT(400, ev_delivered(3, 0, DG_PROTOCOL, 1, 48, 100, 1));   /* 300, receiver faulty */
  AT(500, ev_delivered(0, 3, DG_PROTOCOL, 3, 48, 100, 1));   /* 400, sender faulty */
  AT(600, ev_delivered(1, 0, DG_ASKS_SHARE, 4, 92, 100, 1)); /* 500, a functionality datagram */
  AT(700, ev_delivered(1, 0, DG_ASKS_RECON, 5, 80, 100, 1)); /* 600, a functionality datagram */
  AT(800, ev_dropped(1, 0, DG_PROTOCOL, 6, 48, 100));        /* 700, dropped */
  AT(900, ev_delivered(1, 7, DG_PROTOCOL, 7, 48, 0, 1));     /* 900, the sender is not a node */
  fr = fairness_of(f);
  T_CHECK_INT("big_step = 150 - 50", fr.big_step, 100);
  T_CHECK("the other constants have no sample", fr.poll_gap == SIM_TIME_NEVER && fr.callback_wait == SIM_TIME_NEVER &&
                                                    fr.small_step == SIM_TIME_NEVER && fr.deal_delay == SIM_TIME_NEVER);
  f.destroy(f.self);

  T_SECTION("fairness: poll_gap");
  f = obs_fairness_create(4, faulty3);
  AT(30, ev_polled(0, STEP_INPUT, 1, 0, 0, 0, false));  /* node 0: 30 since time 0 */
  AT(40, ev_polled(1, STEP_INPUT, 2, 0, 0, 0, false));  /* node 1: 40 */
  AT(50, ev_polled(0, STEP_MSG, 3, 0, 0, 0, false));    /* node 0: 20 */
  AT(60, ev_polled(3, STEP_POLL, 4, 0, 0, 0, true));    /* faulty */
  AT(90, ev_polled(2, STEP_POLL, 5, 0, 0, 0, true));    /* node 2: 90, the largest */
  AT(100, ev_crashed(2));
  AT(120, ev_polled(0, STEP_CALLBACK, 6, 0, 0, 0, false)); /* node 0: 70 */
  AT(125, ev_polled(1, STEP_POLL, 7, 0, 0, 0, true));      /* node 1: 85 */
  AT(1000, ev_polled(3, STEP_POLL, 8, 0, 0, 0, true));     /* faulty: 940 */
  AT(1100, ev_polled(2, STEP_POLL, 9, 0, 0, 0, true));     /* crashed: 1010 */
  fr = fairness_of(f);
  T_CHECK_INT("poll_gap = 90: the first poll of node 2, before it crashed", fr.poll_gap, 90);
  T_CHECK_INT("small_step is poll_gap when no callback was handled", fr.small_step, 90);
  T_CHECK_INT("no callback", fr.callback_wait, SIM_TIME_NEVER);
  AT(1200, ev_polled(1, STEP_POLL, 10, 0, 0, 0, true)); /* node 1: 1200 - 125 */
  fr = fairness_of(f);
  T_CHECK_INT("a later, longer gap of a live node replaces it", fr.poll_gap, 1075);
  f.destroy(f.self);

  T_SECTION("fairness: callback_wait and small_step");
  f = obs_fairness_create(4, faulty3);
  AT(200, ev_func_delivered(0, 0, CB_DEAL, 1, 150, STR("tg"), NONE, 0));  /* 50 */
  AT(300, ev_func_delivered(1, -1, CB_CRH, 2, 290, STR("s"), NONE, 0));   /* 10 */
  AT(310, ev_func_delivered(2, 0, CB_EVAL, 3, 310, STR("tg"), STR("d"), 5)); /* 0 */
  AT(400, ev_func_delivered(3, 0, CB_DEAL, 4, 100, STR("tg"), NONE, 0));  /* 300, faulty */
  AT(450, ev_func_reveal(0, 0, CB_DEAL, 5, STR("tg"), NONE, 0));          /* due, never handled: no sample */
  fr = fairness_of(f);
  T_CHECK_INT("callback_wait = 200 - 150", fr.callback_wait, 50);
  T_CHECK_INT("small_step is callback_wait when no node polled", fr.small_step, 50);
  T_CHECK_INT("no poll", fr.poll_gap, SIM_TIME_NEVER);
  AT(460, ev_polled(0, STEP_POLL, 1, 0, 0, 0, true)); /* gap 460 */
  fr = fairness_of(f);
  T_CHECK_INT("poll_gap", fr.poll_gap, 460);
  T_CHECK_INT("small_step is the larger one: poll_gap", fr.small_step, 460);
  AT(1000, ev_func_delivered(1, 0, CB_DEAL, 6, 400, STR("tg"), NONE, 0)); /* 600 */
  fr = fairness_of(f);
  T_CHECK_INT("callback_wait grows", fr.callback_wait, 600);
  T_CHECK_INT("small_step is the larger one: callback_wait", fr.small_step, 600);
  T_CHECK_INT("poll_gap is unchanged", fr.poll_gap, 460);
  f.destroy(f.self);

  T_SECTION("fairness: deal_delay");
  f = obs_fairness_create(4, faulty3);
  AT(10, ev_func_request(1, 0, FOP_ACTIVATE, 1, STR("tg"), NONE, FUNC_ACCEPTED)); /* node 1 activates (0, tg) at 10 */
  AT(15, ev_func_request(0, 0, FOP_DEAL, 2, STR("tg"), NONE, FUNC_REPEATED));     /* not accepted: not the deal time */
  AT(20, ev_func_request(0, 0, FOP_ACTIVATE, 2, STR("tg"), NONE, FUNC_ACCEPTED)); /* node 0 activates it at 20 */
  AT(20, ev_func_request(0, 0, FOP_DEAL, 2, STR("tg"), NONE, FUNC_ACCEPTED));     /* node 0 deals at 20 */
  AT(25, ev_func_request(0, 0, FOP_DEAL, 3, STR("tg"), NONE, FUNC_REPEATED));
  AT(30, ev_func_request(2, 0, FOP_ACTIVATE, 4, STR("tg"), NONE, FUNC_DROPPED));  /* not an activation */
  AT(35, ev_func_request(2, 0, FOP_ACTIVATE, 4, STR("tg"), NONE, FUNC_REPEATED)); /* not an activation either */
  AT(60, ev_func_request(0, 0, FOP_DEAL, 4, STR("tg"), NONE, FUNC_ACCEPTED));     /* the first accepted deal request counts */
  AT(70, ev_func_request(2, 0, FOP_ACTIVATE, 5, STR("tg"), NONE, FUNC_ACCEPTED)); /* node 2 activates at 70 */
  AT(75, ev_func_request(2, 0, FOP_ACTIVATE, 6, STR("tg"), NONE, FUNC_REPEATED));
  AT(80, ev_func_request(1, 0, FOP_ACTIVATE, 7, STR("tg"), NONE, FUNC_ACCEPTED)); /* the first activation counts */
  AT(100, ev_func_delivered(2, 0, CB_DEAL, 1, 95, STR("tg"), NONE, 0));           /* 100 - max(20, 70) = 30 */
  fr = fairness_of(f);
  T_CHECK_INT("node 2: since its own accepted activation (70), which is later than the deal (20)", fr.deal_delay, 30);
  AT(110, ev_func_delivered(1, 0, CB_DEAL, 2, 105, STR("tg"), NONE, 0));          /* 110 - max(20, 10) = 90 */
  fr = fairness_of(f);
  T_CHECK_INT("node 1: since the accepted deal (20), which is later than its first activation (10)", fr.deal_delay, 90);
  AT(140, ev_func_delivered(0, 0, CB_DEAL, 3, 138, STR("tg"), NONE, 0));          /* 140 - 20 = 120 */
  fr = fairness_of(f);
  T_CHECK_INT("node 0: 140 - 20", fr.deal_delay, 120);
  AT(500, ev_func_delivered(3, 0, CB_DEAL, 4, 100, STR("tg"), NONE, 0));          /* faulty: 480 */
  /* the same tag with another dealer is another deal: dealt at 130, activated by node 0 at 140 */
  AT(530, ev_func_request(1, 1, FOP_DEAL, 8, STR("tg"), NONE, FUNC_ACCEPTED));
  AT(540, ev_func_request(0, 1, FOP_ACTIVATE, 9, STR("tg"), NONE, FUNC_ACCEPTED));
  AT(550, ev_func_delivered(0, 1, CB_DEAL, 5, 549, STR("tg"), NONE, 0));          /* 550 - 540 = 10; 530 with deal (0, tg) */
  /* another tag of the same dealer is another deal too: dealt at 560 */
  AT(560, ev_func_request(0, 0, FOP_DEAL, 10, STR("tgx"), NONE, FUNC_ACCEPTED));
  AT(570, ev_func_delivered(1, 0, CB_DEAL, 6, 569, STR("tgx"), NONE, 0));         /* 570 - 560 = 10; 550 with deal (0, tg) */
  /* evaluation callbacks are not deals */
  AT(900, ev_func_delivered(1, 0, CB_EVAL, 7, 899, STR("tg"), STR("d"), 1));
  fr = fairness_of(f);
  T_CHECK_INT("deal_delay stays 120: faulty receivers, other deals and evaluations do not raise it", fr.deal_delay, 120);
  f.destroy(f.self);

  T_SECTION("fairness: deal_delay with missing requests");
  f = obs_fairness_create(4, faulty3);
  AT(90, ev_func_delivered(1, 2, CB_DEAL, 1, 85, STR("xx"), NONE, 0));
  fr = fairness_of(f);
  T_CHECK_INT("neither request seen: both count as time 0", fr.deal_delay, 90);
  f.destroy(f.self);
  f = obs_fairness_create(4, faulty3);
  AT(30, ev_func_request(2, 2, FOP_DEAL, 1, STR("xx"), NONE, FUNC_ACCEPTED));
  AT(90, ev_func_delivered(1, 2, CB_DEAL, 1, 85, STR("xx"), NONE, 0));
  fr = fairness_of(f);
  T_CHECK_INT("only the deal request seen: 90 - 30", fr.deal_delay, 60);
  f.destroy(f.self);
  f = obs_fairness_create(4, faulty3);
  AT(50, ev_func_request(1, 2, FOP_ACTIVATE, 1, STR("xx"), NONE, FUNC_ACCEPTED));
  AT(60, ev_func_request(0, 2, FOP_ACTIVATE, 2, STR("xx"), NONE, FUNC_ACCEPTED)); /* another node's activation */
  AT(90, ev_func_delivered(1, 2, CB_DEAL, 1, 85, STR("xx"), NONE, 0));
  fr = fairness_of(f);
  T_CHECK_INT("only the node's activation seen: 90 - 50", fr.deal_delay, 40);
  f.destroy(f.self);

  T_SECTION("fairness: prompt evaluations");
  f = obs_fairness_create(4, faulty3);
  /* A: due, then handled by the next step of the node, a callback step */
  AT(100, ev_func_reveal(0, 0, CB_EVAL, 1, STR("tg"), STR("d1"), 7));
  AT(100, ev_func_delivered(0, 0, CB_EVAL, 1, 100, STR("tg"), STR("d1"), 7));
  AT(100, ev_polled(0, STEP_CALLBACK, 1, 0, 0, 0, false));
  /* B: two callbacks due at once; the second waits for the callback step of the first */
  AT(200, ev_func_reveal(0, 0, CB_EVAL, 2, STR("tg"), STR("d2"), 8));
  AT(200, ev_func_reveal(0, -1, CB_CRH, 3, STR("s"), NONE, 0));
  AT(200, ev_func_delivered(0, 0, CB_EVAL, 2, 200, STR("tg"), STR("d2"), 8));
  AT(200, ev_polled(0, STEP_CALLBACK, 2, 0, 0, 0, false));
  AT(205, ev_func_delivered(0, -1, CB_CRH, 3, 200, STR("s"), NONE, 0));
  AT(205, ev_polled(0, STEP_CALLBACK, 3, 0, 0, 0, false));
  /* C: another node polls in between */
  AT(300, ev_func_reveal(1, 0, CB_EVAL, 4, STR("tg"), STR("d1"), 7));
  AT(301, ev_polled(0, STEP_POLL, 4, 0, 0, 0, true));
  AT(301, ev_polled(2, STEP_MSG, 5, 0, 0, 0, false));
  AT(302, ev_func_delivered(1, 0, CB_EVAL, 4, 300, STR("tg"), STR("d1"), 7));
  /* D: the node polls at the time of the reveal, but before it */
  AT(400, ev_polled(1, STEP_MSG, 6, 0, 0, 0, false));
  AT(400, ev_func_reveal(1, 0, CB_EVAL, 5, STR("tg"), STR("d2"), 8));
  AT(403, ev_func_delivered(1, 0, CB_EVAL, 5, 400, STR("tg"), STR("d2"), 8));
  AT(403, ev_polled(1, STEP_CALLBACK, 7, 0, 0, 0, false));
  /* E: a deal callback is not an evaluation, whatever happens in between */
  AT(500, ev_func_reveal(0, 0, CB_DEAL, 6, STR("tg"), NONE, 0));
  AT(501, ev_polled(0, STEP_MSG, 8, 0, 0, 0, false));
  AT(502, ev_func_delivered(0, 0, CB_DEAL, 6, 500, STR("tg"), NONE, 0));
  /* F: an evaluation handled without a reveal event has nothing in between */
  AT(600, ev_func_delivered(2, 0, CB_EVAL, 7, 600, STR("tg"), STR("d1"), 7));
  /* G: due and never handled */
  AT(700, ev_func_reveal(2, 0, CB_EVAL, 8, STR("tg"), STR("d3"), 9));
  AT(701, ev_polled(2, STEP_MSG, 9, 0, 0, 0, false));
  fr = fairness_of(f);
  T_CHECK_INT("no late evaluation", fr.late_evals, 0);
  T_CHECK("evaluations are prompt", fr.evals_prompt);

  T_SECTION("fairness: late evaluations");
  /* H: a message step of the node between the reveal and the callback */
  AT(800, ev_func_reveal(1, 0, CB_EVAL, 10, STR("tg"), STR("d1"), 7));
  AT(801, ev_polled(1, STEP_MSG, 10, 0, 0, 0, false));
  AT(805, ev_func_delivered(1, 0, CB_EVAL, 10, 800, STR("tg"), STR("d1"), 7));
  fr = fairness_of(f);
  T_CHECK_INT("a message step in between: 1 late", fr.late_evals, 1);
  T_CHECK("evaluations are not prompt any more", !fr.evals_prompt);
  /* I: a timer poll at the time of the reveal, but after it; a CRH result */
  AT(900, ev_func_reveal(2, -1, CB_CRH, 11, STR("s"), NONE, 0));
  AT(900, ev_polled(2, STEP_POLL, 11, 0, 0, 0, true));
  AT(901, ev_func_delivered(2, -1, CB_CRH, 11, 900, STR("s"), NONE, 0));
  fr = fairness_of(f);
  T_CHECK_INT("a timer poll in between: 2 late", fr.late_evals, 2);
  /* J: two callbacks due, an input step in between: both are late, also the one handled second */
  AT(1000, ev_func_reveal(0, 0, CB_EVAL, 12, STR("tg"), STR("d1"), 7));
  AT(1000, ev_func_reveal(0, 0, CB_EVAL, 13, STR("tg"), STR("d2"), 8));
  AT(1001, ev_polled(0, STEP_INPUT, 12, 0, 0, 0, false));
  AT(1002, ev_func_delivered(0, 0, CB_EVAL, 12, 1000, STR("tg"), STR("d1"), 7));
  AT(1002, ev_polled(0, STEP_CALLBACK, 13, 0, 0, 0, false));
  AT(1003, ev_func_delivered(0, 0, CB_EVAL, 13, 1000, STR("tg"), STR("d2"), 8));
  fr = fairness_of(f);
  T_CHECK_INT("two callbacks behind an input step: 4 late", fr.late_evals, 4);
  /* K: the callbacks of a faulty node are counted like the others */
  AT(1100, ev_func_reveal(3, 0, CB_EVAL, 14, STR("tg"), STR("d1"), 7));
  AT(1101, ev_polled(3, STEP_MSG, 14, 0, 0, 0, false));
  AT(1102, ev_func_delivered(3, 0, CB_EVAL, 14, 1100, STR("tg"), STR("d1"), 7));
  fr = fairness_of(f);
  T_CHECK_INT("a faulty node: 5 late", fr.late_evals, 5);
  /* L: a prompt one afterwards does not count, and a callback id may be used again */
  AT(1200, ev_func_reveal(1, 0, CB_EVAL, 10, STR("tg"), STR("d9"), 1));
  AT(1200, ev_func_delivered(1, 0, CB_EVAL, 10, 1200, STR("tg"), STR("d9"), 1));
  fr = fairness_of(f);
  T_CHECK_INT("still 5", fr.late_evals, 5);
  T_CHECK("not prompt", !fr.evals_prompt);
  f.destroy(f.self);

  T_SECTION("fairness: many pending callbacks and many deals");
  /* 3000 evaluation callbacks of node 0: the first 1500 become due before a message step of node 0,
   * the others after it; they are handled in an order that differs from the order of the reveals */
  f = obs_fairness_create(4, faulty3);
  for (uint64_t k = 0; k < 1500; k++) AT(1, ev_func_reveal(0, 0, CB_EVAL, 1 + k * 7919, STR("tg"), STR("d"), k));
  AT(2, ev_polled(0, STEP_MSG, 1, 0, 0, 0, false));
  for (uint64_t k = 1500; k < 3000; k++) AT(3, ev_func_reveal(0, 0, CB_EVAL, 1 + k * 7919, STR("tg"), STR("d"), k));
  for (uint64_t j = 0; j < 3000; j++) {
    uint64_t k = (j * 1009 + 17) % 3000; /* a permutation: 1009 and 3000 are coprime */
    AT(4, ev_func_delivered(0, 0, CB_EVAL, 1 + k * 7919, k < 1500 ? 1 : 3, STR("tg"), STR("d"), k));
  }
  fr = fairness_of(f);
  T_CHECK_INT("exactly the first 1500 are late", fr.late_evals, 1500);
  T_CHECK_INT("callback_wait = 4 - 1", fr.callback_wait, 3);
  for (uint64_t k = 0; k < 3000; k++) AT(5, ev_func_delivered(0, 0, CB_EVAL, 1 + k * 7919, 5, STR("tg"), STR("d"), k));
  fr = fairness_of(f);
  T_CHECK_INT("handling them again finds nothing pending", fr.late_evals, 1500);
  f.destroy(f.self);
  /* 300 deals (dealer k mod 4, tag k): node 1 activates deal k at time k, the dealer deals at
   * 1000 + 2k, node 1 learns it at 10000 + k: delay 9000 - k, at most 9000. A deal that is not found
   * again would give a delay of 10000 or more. */
  f = obs_fairness_create(4, NULL);
  for (uint32_t k = 0; k < 300; k++) AT(k, ev_func_request(1, (sim_node)(k % 4), FOP_ACTIVATE, k, bytes_of(&k, sizeof k), NONE, FUNC_ACCEPTED));
  for (uint32_t k = 0; k < 300; k++)
    AT(1000 + 2 * k, ev_func_request((sim_node)(k % 4), (sim_node)(k % 4), FOP_DEAL, k, bytes_of(&k, sizeof k), NONE, FUNC_ACCEPTED));
  for (uint32_t k = 0; k < 300; k++) AT(10000 + k, ev_func_delivered(1, (sim_node)(k % 4), CB_DEAL, k, 10000 + k, bytes_of(&k, sizeof k), NONE, 0));
  fr = fairness_of(f);
  T_CHECK_INT("deal_delay = 10000 - 1000", fr.deal_delay, 9000);
  T_CHECK_INT("callback_wait is 0", fr.callback_wait, 0);
  f.destroy(f.self);
}

/* ---- ledger ---- */

static void ledger_case(sim_bytes cap, const char *want_violations, const char *name) {
  struct observer l = obs_ledger_create(4, cap);
  const struct observer *obs = &l;
  size_t n_obs = 1;
  struct result_run r;
  feed_main(obs, n_obs);
  fresh(&r, 4);
  sim_node stale[2] = {2, 3};
  result_set_nodes(&r.ledger_violations, &r.n_ledger_violations, stale, 2); /* finish must replace the list */
  l.finish(l.self, &r);
  int64_t retained[4] = {r.parties[0].retained_bytes, r.parties[1].retained_bytes, r.parties[2].retained_bytes,
                         r.parties[3].retained_bytes};
  char label[160];
  snprintf(label, sizeof label, "%s: retained bytes 58, 48 + 92, 48 + 92 + 80, 48", name);
  T_CHECK_STR(label, arr(retained, 4), "58,140,220,48");
  snprintf(label, sizeof label, "%s: violations", name);
  T_CHECK_STR(label, nodes(r.ledger_violations, r.n_ledger_violations), want_violations);
  if (!*want_violations) T_CHECK("an empty list is NULL", r.ledger_violations == NULL);
  result_run_free(&r);
  l.destroy(l.self);
}

static void test_ledger(void) {
  T_SECTION("ledger: the main sequence");
  ledger_case(0, "", "cap 0 (off)");
  ledger_case(100, "1,2", "cap 100");
  ledger_case(140, "2", "cap 140 (node 1 is at the cap, not above it)");
  ledger_case(139, "1,2", "cap 139");
  ledger_case(47, "0,1,2,3", "cap 47");
  ledger_case(220, "", "cap 220");
  ledger_case(1000000, "", "a large cap");

  T_SECTION("ledger: what counts");
  struct observer l = obs_ledger_create(2, 10);
  const struct observer *obs = &l;
  size_t n_obs = 1;
  struct result_run r;
  AT(1, ev_sent(0, 1, DG_PROTOCOL, 1, 500, 2));
  AT(2, ev_dropped(1, 0, DG_PROTOCOL, 1, 500, 1));
  AT(2, ev_self_delivered(0, 2, 500, 1));
  AT(2, ev_emitted(0, 3, STR("0123456789abcdef"), false));
  AT(3, ev_delivered(5, 0, DG_PROTOCOL, 4, 500, 1, 1)); /* not a node */
  fresh(&r, 2);
  l.finish(l.self, &r);
  T_CHECK("sent, dropped, self-delivered and emitted bytes are not retained", r.parties[0].retained_bytes == 0 && r.parties[1].retained_bytes == 0);
  T_CHECK_INT("no violation", r.n_ledger_violations, 0);
  AT(4, ev_delivered(1, 0, DG_ASKS_RECON, 5, 11, 1, 1));
  l.finish(l.self, &r);
  T_CHECK_INT("a delivered datagram of any class is retained", r.parties[1].retained_bytes, 11);
  T_CHECK_STR("11 bytes exceed the cap of 10", nodes(r.ledger_violations, r.n_ledger_violations), "1");
  result_run_free(&r);
  l.destroy(l.self);
}

/* ---- every observer writes its own fields, in any order ---- */

enum {
  G_METRICS_NODE = 1 << 0,
  G_METRICS_RUN = 1 << 1,
  G_SAFETY_NODE = 1 << 2,
  G_SAFETY_RUN = 1 << 3,
  G_HASH = 1 << 4,
  G_FAIRNESS = 1 << 5,
  G_LEDGER_NODE = 1 << 6,
  G_LEDGER_RUN = 1 << 7,
  G_OTHER = 1 << 8, /* the fields of the engine, the runner and the statistics */
  G_ALL_OBSERVERS = (1 << 8) - 1
};

static bool same_nodes(const sim_node *a, int na, const sim_node *b, int nb) {
  return na == nb && (na == 0 || memcmp(a, b, (size_t)na * sizeof *a) == 0);
}

/* The groups of fields in which two records differ. */
static unsigned diff_groups(const struct result_run *a, const struct result_run *b) {
  unsigned d = 0;
  const struct adversary_draw *x = &a->adversary, *y = &b->adversary;
  if (a->run_id != b->run_id || memcmp(a->seeds, b->seeds, sizeof a->seeds) != 0 || a->n != b->n || a->f != b->f || a->q != b->q ||
      a->w != b->w || a->completed != b->completed || strcmp(a->reason, b->reason) != 0 || strcmp(a->detail, b->detail) != 0 ||
      a->t_end != b->t_end || a->events != b->events || a->wall != b->wall || strcmp(x->behaviour, y->behaviour) != 0 ||
      x->garbage != y->garbage || !same_nodes(x->faulty, x->n_faulty, y->faulty, y->n_faulty) || x->crash_at != y->crash_at ||
      !same_nodes(x->targets, x->n_targets, y->targets, y->n_targets) || !same_nodes(x->group_a, x->n_group_a, y->group_a, y->n_group_a) ||
      !same_nodes(x->group_b, x->n_group_b, y->group_b, y->n_group_b) || !bytes_eq(x->split_input, y->split_input) ||
      a->compliant != b->compliant || strcmp(a->compliance_reason, b->compliance_reason) != 0)
    d |= G_OTHER;
  for (int i = 0; i < a->n && i < b->n; i++) {
    const struct party_result *p = &a->parties[i], *q = &b->parties[i];
    if (p->id != q->id) d |= G_OTHER;
    if (p->faulty != q->faulty || p->crashed != q->crashed || p->proposed != q->proposed || p->commit != q->commit ||
        p->returned != q->returned || !bytes_eq(p->input, q->input) || !bytes_eq(p->commit_value, q->commit_value) ||
        memcmp(p->steps, q->steps, sizeof p->steps) != 0 || p->payloads != q->payloads || p->payload_bytes != q->payload_bytes ||
        memcmp(p->dg_sent, q->dg_sent, sizeof p->dg_sent) != 0 || memcmp(p->bytes_sent, q->bytes_sent, sizeof p->bytes_sent) != 0 ||
        memcmp(p->dg_recv, q->dg_recv, sizeof p->dg_recv) != 0 || memcmp(p->bytes_recv, q->bytes_recv, sizeof p->bytes_recv) != 0 ||
        p->dg_dropped != q->dg_dropped || memcmp(p->func_requests, q->func_requests, sizeof p->func_requests) != 0 ||
        p->func_dropped != q->func_dropped || memcmp(p->callbacks, q->callbacks, sizeof p->callbacks) != 0 || p->cpu_ns != q->cpu_ns ||
        p->measured_ns != q->measured_ns)
      d |= G_METRICS_NODE;
    if (p->commit_vote != q->commit_vote) d |= G_SAFETY_NODE;
    if (p->retained_bytes != q->retained_bytes) d |= G_LEDGER_NODE;
  }
  if (a->t1 != b->t1 || a->decided != b->decided || !bytes_eq(a->decided_value, b->decided_value) ||
      !same_nodes(a->proposers, a->n_proposers, b->proposers, b->n_proposers))
    d |= G_METRICS_RUN;
  if (a->agreement != b->agreement || a->validity != b->validity || a->validity_honest != b->validity_honest ||
      a->external_validity != b->external_validity)
    d |= G_SAFETY_RUN;
  if (strcmp(a->trace_hash, b->trace_hash) != 0) d |= G_HASH;
  const struct fairness_result *u = &a->fairness, *v = &b->fairness;
  if (u->big_step != v->big_step || u->poll_gap != v->poll_gap || u->callback_wait != v->callback_wait || u->small_step != v->small_step ||
      u->deal_delay != v->deal_delay || u->late_evals != v->late_evals || u->evals_prompt != v->evals_prompt)
    d |= G_FAIRNESS;
  if (!same_nodes(a->ledger_violations, a->n_ledger_violations, b->ledger_violations, b->n_ledger_violations)) d |= G_LEDGER_RUN;
  return d;
}

/* A record in which every field holds a value that no observer writes for the main sequence, as if
 * other code had filled it before. */
static void prefilled(struct result_run *r) {
  const uint64_t seeds[SIM_STREAMS] = {11, 12, 13, 14, 15, 16, 17};
  result_run_init(r, 7, seeds, 4, 1, 3, 2);
  r->completed = true;
  snprintf(r->reason, sizeof r->reason, "done");
  snprintf(r->detail, sizeof r->detail, "detail");
  r->t_end = 999, r->events = 888, r->wall = 0.5;
  snprintf(r->trace_hash, sizeof r->trace_hash, "sentinel");
  for (int i = 0; i < 4; i++) {
    struct party_result *p = &r->parties[i];
    p->faulty = p->crashed = true;
    p->proposed = 777, p->commit = 778, p->returned = 779;
    result_set_bytes(&p->input, STR("sentinel-input"));
    result_set_bytes(&p->commit_value, STR("sentinel-value"));
    p->commit_vote = true;
    for (int k = 0; k < STEP_KINDS; k++) p->steps[k] = 1000 + k;
    p->payloads = 1001, p->payload_bytes = 1002;
    for (int k = 0; k < DG_CLASSES; k++) p->dg_sent[k] = 1010 + k, p->bytes_sent[k] = 1020 + k, p->dg_recv[k] = 1030 + k, p->bytes_recv[k] = 1040 + k;
    p->dg_dropped = 1050;
    for (int k = 0; k < FOP_COUNT; k++) p->func_requests[k] = 1060 + k;
    p->func_dropped = 1070;
    for (int k = 0; k < CB_KINDS; k++) p->callbacks[k] = 1080 + k;
    p->cpu_ns = 1090, p->measured_ns = 1091, p->retained_bytes = 5555;
  }
  r->t1 = 4242;
  r->decided = false;
  result_set_bytes(&r->decided_value, STR("sentinel-decided"));
  sim_node nine[1] = {9}, seven_eight[2] = {7, 8}, three[1] = {3};
  result_set_nodes(&r->proposers, &r->n_proposers, nine, 1);
  r->agreement = r->validity = r->validity_honest = r->external_validity = false;
  snprintf(r->adversary.behaviour, sizeof r->adversary.behaviour, "withhold");
  result_set_nodes(&r->adversary.faulty, &r->adversary.n_faulty, three, 1);
  result_set_nodes(&r->adversary.targets, &r->adversary.n_targets, nine, 1);
  r->fairness.big_step = r->fairness.poll_gap = r->fairness.callback_wait = r->fairness.small_step = r->fairness.deal_delay = 31337;
  r->fairness.late_evals = 31337;
  r->fairness.evals_prompt = false;
  result_set_nodes(&r->ledger_violations, &r->n_ledger_violations, seven_eight, 2);
  r->compliant = 1;
  snprintf(r->compliance_reason, sizeof r->compliance_reason, "ok");
}

#define N_ALL 6

/* The six observers, created for the main sequence and fed with it. */
static void make_all(struct observer *all, const char *trace_path) {
  all[0] = obs_metrics_create(4, faulty3);
  all[1] = obs_safety_create(4, faulty3);
  all[2] = obs_hashchain_create();
  all[3] = obs_trace_create(trace_path, false, false);
  all[4] = obs_fairness_create(4, faulty3);
  all[5] = obs_ledger_create(4, 100);
  feed_main(all, N_ALL);
}

static void test_ownership(void) {
  static const unsigned owned[N_ALL] = {G_METRICS_NODE | G_METRICS_RUN, G_SAFETY_NODE | G_SAFETY_RUN, G_HASH, 0, G_FAIRNESS,
                                        G_LEDGER_NODE | G_LEDGER_RUN};
  static const char *const names[N_ALL] = {"metrics", "safety", "hashchain", "trace", "fairness", "ledger"};
  const char *dir = t_temp_dir("simc-observers-own");
  char *trace_path = path_join(dir, "trace.jsonl");
  struct observer all[N_ALL];
  struct result_run base, r, fwd, rev;
  char name[96];

  T_SECTION("observers: finish writes the fields the observer owns and no other");
  prefilled(&base);
  make_all(all, trace_path);
  for (int i = 0; i < N_ALL; i++) {
    prefilled(&r);
    if (all[i].finish) all[i].finish(all[i].self, &r);
    snprintf(name, sizeof name, "%s changes exactly its own groups of fields", names[i]);
    T_CHECK_INT(name, diff_groups(&base, &r), owned[i]);
    result_run_free(&r);
  }

  T_SECTION("observers: finishing in either order gives the same record");
  prefilled(&fwd);
  prefilled(&rev);
  observers_finish(all, N_ALL, &fwd);
  for (int i = N_ALL - 1; i >= 0; i--)
    if (all[i].finish) all[i].finish(all[i].self, &rev);
  T_CHECK_INT("all six, first to last and last to first: no difference", diff_groups(&fwd, &rev), 0);
  T_CHECK_INT("together they replace every observer field and nothing else", diff_groups(&base, &fwd), G_ALL_OBSERVERS);
  for (int i = 0; i < N_ALL; i++)
    for (int j = i + 1; j < N_ALL; j++) {
      struct result_run ab, ba;
      prefilled(&ab);
      prefilled(&ba);
      if (all[i].finish) all[i].finish(all[i].self, &ab);
      if (all[j].finish) all[j].finish(all[j].self, &ab);
      if (all[j].finish) all[j].finish(all[j].self, &ba);
      if (all[i].finish) all[i].finish(all[i].self, &ba);
      snprintf(name, sizeof name, "%s then %s = %s then %s", names[i], names[j], names[j], names[i]);
      T_CHECK(name, diff_groups(&ab, &ba) == 0 && diff_groups(&base, &ab) == (owned[i] | owned[j]));
      result_run_free(&ab);
      result_run_free(&ba);
    }

  T_SECTION("observers: the combined record of the main sequence");
  T_CHECK_INT("t1", rev.t1, 22);
  T_CHECK("decided value", rev.decided && bytes_eq(rev.decided_value, VA));
  T_CHECK_STR("proposers", nodes(rev.proposers, rev.n_proposers), "0,3");
  T_CHECK_STR("safety flags", flags(&rev), "agreement=1 validity=1 honest=1 external=1");
  T_CHECK_STR("commit_vote", votes(&rev), "1010");
  T_CHECK_STR("trace hash", rev.trace_hash, "9e50e59c4bd08160144b7dd77f7a4a59");
  T_CHECK_INT("big_step: 66 - 15, 66 - 15 and 77 - 26 between non-faulty nodes", rev.fairness.big_step, 51);
  T_CHECK_INT("poll_gap: node 1 between 22 and 150, before it crashed", rev.fairness.poll_gap, 128);
  T_CHECK_INT("callback_wait: the CRH result due at 15, handled at 104", rev.fairness.callback_wait, 89);
  T_CHECK_INT("small_step = max(128, 89)", rev.fairness.small_step, 128);
  T_CHECK_INT("deal_delay: dealt and activated at 15, learned at 100", rev.fairness.deal_delay, 85);
  T_CHECK("no late evaluation", rev.fairness.late_evals == 0 && rev.fairness.evals_prompt);
  T_CHECK_STR("ledger violations above 100 bytes", nodes(rev.ledger_violations, rev.n_ledger_violations), "1,2");
  T_CHECK("the fields of other components are untouched",
          rev.run_id == 7 && rev.seeds[6] == 17 && rev.completed && strcmp(rev.reason, "done") == 0 && rev.events == 888 &&
              strcmp(rev.adversary.behaviour, "withhold") == 0 && rev.compliant == 1);
  int count;
  observers_destroy(all, N_ALL);
  char **lines = read_lines(trace_path, &count);
  T_CHECK_INT("the trace has one line per event of the main sequence", count, 78);
  free_lines(lines, count);
  result_run_free(&base);
  result_run_free(&fwd);
  result_run_free(&rev);
  free(trace_path);
}

int main(void) {
  test_metrics();
  test_safety();
  test_hashchain();
  test_trace();
  test_fairness();
  test_ledger();
  test_ownership();
  return T_DONE();
}
