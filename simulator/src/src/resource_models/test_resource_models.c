/* The resource models together, composed the way the engine composes them (docs/architecture.md 3.4):
 *
 *   size.bytes -> network.send -> network.receive -> (functionality) datagram_arrived -> callbacks
 *
 * Each model has its own test in its directory. This one checks what only shows when they are put
 * together, with times derived by hand:
 *   - a broadcast under limited bandwidth: wire size, uplink queue, propagation, downlink;
 *   - principle P6 for the functionalities: the datagrams of a sharing queue behind protocol
 *     datagrams on the same uplink and downlink, so a deal is later on a busy network;
 *   - a three-round sharing over the real network takes exactly three message delays, and the
 *     reconstruction one more; limited bandwidth only adds to that;
 *   - the cost of the step that deals, from the computation model, moves the whole sharing.
 *
 * The test has a small event queue of its own (the models do not depend on the simulation core). */
#include "common/test_util.h"
#include "common/util.h"
#include "resource_models/compute/compute.h"
#include "resource_models/functionality/func.h"
#include "resource_models/network/network.h"
#include "resource_models/size/size.h"

#define MS 1000000LL
#define US 1000LL
#define MAXN 8

enum { ARRIVE, DELIVER };

struct ev {
  sim_time t;
  uint64_t seq;
  int type;
  struct datagram dg;
  sim_bytes wire;
};

struct world {
  int n;
  struct network net;
  struct size size;
  struct func_servers func;
  struct func_out out;
  struct ev *q;
  size_t nq, cap;
  uint64_t seq;
  /* what the callbacks said */
  sim_time learned[MAXN];
  int learn_count[MAXN];
  sim_time eval_at[MAXN];
  uint64_t eval_value[MAXN];
  int eval_count[MAXN];
  /* what went over the network */
  int64_t datagrams[DG_CLASSES], wire_bytes;
};

static void world_init(struct world *w, int n, int q, int wq, sim_time delta, int64_t bw, int rounds, uint64_t seed) {
  memset(w, 0, sizeof *w);
  w->n = n;
  struct network_params np = {.delta = delta, .bw_up = bw, .bw_down = bw};
  struct func_params fp = {.asks_int_max = 1000003, .asks_share_bytes = 64, .asks_deal_rounds = rounds, .asks_recon_bytes = 64};
  w->net = network_create(&np, n, seed);
  w->size = size_create(&(struct size_params){.header = 0});
  w->func = func_create(&fp, n, q, wq, NULL, seed);
  func_out_init(&w->out);
  for (int i = 0; i < MAXN; i++) w->learned[i] = w->eval_at[i] = SIM_TIME_NEVER;
}

static void world_free(struct world *w) {
  w->net.destroy(w->net.self);
  w->size.destroy(w->size.self);
  w->func.destroy(w->func.self);
  func_out_free(&w->out);
  free(w->q);
}

static void push(struct world *w, sim_time t, int type, const struct datagram *dg, sim_bytes wire) {
  VEC_RESERVE(w->q, w->nq, w->cap);
  struct ev e = {t, w->seq++, type, *dg, wire};
  w->q[w->nq++] = e;
}

/* The earliest event, the first inserted among equal times. */
static struct ev pop(struct world *w) {
  size_t best = 0;
  for (size_t i = 1; i < w->nq; i++)
    if (w->q[i].t < w->q[best].t || (w->q[i].t == w->q[best].t && w->q[i].seq < w->q[best].seq)) best = i;
  struct ev e = w->q[best];
  w->q[best] = w->q[--w->nq];
  return e;
}

/* What the engine does with the output of a server call made at `now`. */
static void absorb(struct world *w, sim_time now) {
  for (size_t i = 0; i < w->out.n_cbs; i++) {
    const struct callback *cb = &w->out.cbs[i];
    if (cb->kind == CB_DEAL) {
      w->learned[cb->node] = now;
      w->learn_count[cb->node]++;
    } else if (cb->kind == CB_EVAL) {
      w->eval_at[cb->node] = now;
      w->eval_value[cb->node] = cb->value;
      w->eval_count[cb->node]++;
    }
  }
  for (size_t i = 0; i < w->out.n_dgs; i++) {
    const struct datagram *dg = &w->out.dgs[i];
    sim_bytes wire = w->size.bytes(w->size.self, dg->cls, dg->payload_len);
    sim_time eligible = w->net.send(w->net.self, now, dg->src, dg->dst, wire);
    w->datagrams[dg->cls]++;
    w->wire_bytes += wire;
    push(w, eligible, ARRIVE, dg, wire);
  }
  func_out_reset(&w->out);
}

/* Runs until no datagram is in flight; returns the time of the last event. */
static sim_time run(struct world *w) {
  sim_time last = 0;
  while (w->nq) {
    struct ev e = pop(w);
    last = e.t;
    if (e.type == ARRIVE) {
      push(w, w->net.receive(w->net.self, e.t, e.dg.dst, e.wire), DELIVER, &e.dg, e.wire);
    } else {
      w->func.datagram_arrived(w->func.self, e.t, &e.dg, &w->out);
      absorb(w, e.t);
    }
  }
  return last;
}

#define TAG bytes_of("s", 1)

/* Every node activates the deal (0, "s") and node 0 deals it, all at `now`. */
static void deal(struct world *w, sim_time now) {
  struct deal_id d = {0, TAG};
  for (sim_node i = 0; i < w->n; i++) {
    w->func.asks_activate(w->func.self, now, i, d, &w->out);
    absorb(w, now);
  }
  w->func.asks_deal(w->func.self, now, 0, TAG, &w->out);
  absorb(w, now);
}

static void test_broadcast_and_p6(void) {
  T_SECTION("resource models: a broadcast, and a deal behind it on the same links (P6)");
  /* 1 Mbit/s both ways, 50 ms propagation, no header: a 1000 B payload is 1000 B = 8 ms on a link,
   * a share datagram is 64 B = 0.512 ms */
  struct world w;
  world_init(&w, 4, 3, 2, 50 * MS, 1000000, 1, 7);
  sim_bytes wire = w.size.bytes(w.size.self, DG_PROTOCOL, 1000);
  T_CHECK_INT("a 1000 B payload is 1000 B on the wire", wire, 1000);
  T_CHECK_INT("a share datagram is 64 B on the wire", w.size.bytes(w.size.self, DG_ASKS_SHARE, 64), 64);
  sim_time e1 = w.net.send(w.net.self, 0, 0, 1, wire), e2 = w.net.send(w.net.self, 0, 0, 2, wire), e3 = w.net.send(w.net.self, 0, 0, 3, wire);
  T_CHECK("the three datagrams of a broadcast leave one after the other: 58, 66, 74 ms", e1 == 58 * MS && e2 == 66 * MS && e3 == 74 * MS);

  /* the deal of node 0, requested at the same instant: one round, so a node learns it when the
   * dealer's datagram enters its inbox */
  deal(&w, 0);
  T_CHECK("the dealer learns its own deal at once", w.learned[0] == 0 && w.learn_count[0] == 1);
  T_CHECK_INT("three share datagrams are in flight", (long long)w.nq, 3);
  /* uplink of node 0 is busy until 24 ms: 24 + 0.512 k + 50 ms */
  sim_time a1 = w.q[0].t, a2 = w.q[1].t, a3 = w.q[2].t;
  T_CHECK("they queue behind the protocol datagrams on the uplink: 74.512, 75.024, 75.536 ms",
          a1 == 74512 * US && a2 == 75024 * US && a3 == 75536 * US);
  /* the protocol datagrams pass the downlinks first: inbox at 66, 74, 82 ms */
  sim_time d1 = w.net.receive(w.net.self, e1, 1, wire), d2 = w.net.receive(w.net.self, e2, 2, wire), d3 = w.net.receive(w.net.self, e3, 3, wire);
  T_CHECK("the protocol datagrams enter the inboxes at 66, 74, 82 ms", d1 == 66 * MS && d2 == 74 * MS && d3 == 82 * MS);
  run(&w);
  T_CHECK_INT("node 1 learns the deal at 75.024 ms (free downlink)", w.learned[1], 75024 * US);
  T_CHECK_INT("node 2 at 75.536 ms", w.learned[2], 75536 * US);
  T_CHECK_INT("node 3 at 82.512 ms: its downlink was busy with the protocol datagram until 82 ms", w.learned[3], 82512 * US);
  world_free(&w);

  /* the same deal on an idle network */
  world_init(&w, 4, 3, 2, 50 * MS, 1000000, 1, 7);
  deal(&w, 0);
  run(&w);
  T_CHECK("on an idle network the same deal is learned at 51.024, 51.536, 52.048 ms",
          w.learned[1] == 51024 * US && w.learned[2] == 51536 * US && w.learned[3] == 52048 * US);
  T_CHECK("three datagrams, 192 B: the payloads and nothing else", w.datagrams[DG_ASKS_SHARE] == 3 && w.wire_bytes == 192 && w.datagrams[DG_PROTOCOL] == 0);
  world_free(&w);
}

static void reconstruct_all(struct world *w, sim_time now) {
  struct deal_id d = {0, TAG};
  struct eval_id e = {d, bytes_of("x", 1)};
  for (sim_node i = 0; i < w->n; i++) {
    w->func.asks_reconstruct(w->func.self, now, i, d, &w->out);
    absorb(w, now);
    w->func.asks_call_eval(w->func.self, now, i, e, &w->out);
    absorb(w, now);
  }
}

static void test_sharing_delays(void) {
  T_SECTION("resource models: a three-round sharing and a reconstruction over the network");
  struct world w;
  world_init(&w, 4, 3, 2, 50 * MS, 0, 3, 11);
  deal(&w, 0);
  sim_time end = run(&w);
  bool all150 = true, once = true;
  for (int i = 0; i < 4; i++) {
    all150 = all150 && w.learned[i] == 150 * MS;
    once = once && w.learn_count[i] == 1;
  }
  T_CHECK("unlimited bandwidth: every node learns the deal at exactly three delays (150 ms)", all150);
  T_CHECK("each node learns it once", once);
  T_CHECK_INT("dealer, echo, ready: 3 + 12 + 12 datagrams", w.datagrams[DG_ASKS_SHARE], 27);
  T_CHECK_INT("of 64 B each", w.wire_bytes, 27 * 64);
  T_CHECK_INT("the last datagram arrives with the last round", end, 150 * MS);

  reconstruct_all(&w, 200 * MS);
  T_CHECK("no value before the requests have reached the other nodes", w.eval_count[0] + w.eval_count[1] + w.eval_count[2] + w.eval_count[3] == 0);
  end = run(&w);
  uint64_t want = func_asks_value(11, 1000003, 0, TAG, bytes_of("x", 1));
  bool all250 = true, same = true;
  for (int i = 0; i < 4; i++) {
    all250 = all250 && w.eval_at[i] == 250 * MS && w.eval_count[i] == 1;
    same = same && w.eval_value[i] == want;
  }
  T_CHECK("the value is revealed one delay after the requests (250 ms), to every node", all250);
  T_CHECK("every node gets the value of the functionality seed", same && want < 1000003);
  T_CHECK_INT("twelve reconstruction datagrams", w.datagrams[DG_ASKS_RECON], 12);
  struct func_stats st;
  func_get_stats(&w.func, &st);
  T_CHECK("the servers' own counts agree", st.deals == 1 && st.deals_learned == 4 && st.reconstructions == 4 && st.effective_reconstructions == 4 &&
                                               st.reveals == 1 && st.eval_delivered == 4);
  world_free(&w);

  T_SECTION("resource models: bandwidth can only add to the delays");
  /* each of the three rounds needs one transmission on an uplink and one on a downlink: at least
   * 3 * (50 ms + 2 * 0.512 ms) = 153.072 ms at 1 Mbit/s */
  sim_time worst[2] = {0, 0};
  int64_t bws[2] = {1000000, 100000};
  for (int k = 0; k < 2; k++) {
    world_init(&w, 4, 3, 2, 50 * MS, bws[k], 3, 11);
    deal(&w, 0);
    run(&w);
    sim_time floor_ns = 3 * (50 * MS + 2 * units_tx_time(64, bws[k]));
    bool above = true;
    for (int i = 0; i < 4; i++) {
      above = above && w.learn_count[i] == 1 && w.learned[i] >= floor_ns;
      if (w.learned[i] > worst[k]) worst[k] = w.learned[i];
    }
    T_CHECK(k == 0 ? "1 Mbit/s: every node learns the deal, none before 153.072 ms" : "100 kbit/s: none before 3 * (50 ms + 2 * 5.12 ms)", above);
    T_CHECK("the same 27 datagrams and bytes", w.datagrams[DG_ASKS_SHARE] == 27 && w.wire_bytes == 27 * 64);
    world_free(&w);
  }
  T_CHECK("the slower the links, the later the last node learns the deal", worst[0] > 150 * MS && worst[1] > worst[0]);
}

static void test_cost_moves_the_sharing(void) {
  T_SECTION("resource models: the cost of the dealing step");
  struct compute_params cp = {.model = COMPUTE_TABLE, .c_msg = 10 * US, .c_poll = 10 * US, .c_out = 2 * US};
  cp.c_prim[PRIM_ASKS_SHARE] = 50 * US;
  cp.c_prim[PRIM_HASH] = 500; /* 0.5 us */
  struct compute c = compute_create(&cp);
  /* the step that handles the input, activates and deals, and releases one payload */
  struct prim_calls prims = {{0}};
  prims.n[PRIM_ASKS_ACTIVATE] = 1;
  prims.n[PRIM_ASKS_SHARE] = 1;
  sim_time cost = c.cost(c.self, STEP_INPUT, &prims, 1, 0);
  T_CHECK_INT("c_msg + one sharing + one payload = 62 us", cost, 62 * US);
  /* its requests take effect when the step ends: the one-round deal is learned one delay later */
  struct world w;
  world_init(&w, 4, 3, 2, 50 * MS, 0, 1, 3);
  deal(&w, cost);
  run(&w);
  T_CHECK("the deal is learned at 50 ms + 62 us by the other nodes", w.learned[1] == 50 * MS + 62 * US && w.learned[2] == w.learned[1] && w.learned[3] == w.learned[1]);
  /* a step that asks for two digests */
  struct prim_calls hashes = {{0}};
  hashes.n[PRIM_HASH] = 2;
  T_CHECK_INT("a message step with two hash requests: 10 us + 2 * 0.5 us", c.cost(c.self, STEP_MSG, &hashes, 0, 0), 11 * US);
  struct func_out out;
  func_out_init(&out);
  int v = w.func.crh_call_eval(w.func.self, 123, 2, bytes_of("abc", 3), &out);
  T_CHECK("a digest needs no network: the callback is due in the call", v == FUNC_ACCEPTED && out.n_cbs == 1 && out.n_dgs == 0 && out.cbs[0].kind == CB_CRH && out.cbs[0].node == 2);
  func_out_free(&out);
  c.destroy(c.self);
  world_free(&w);
}

int main(void) {
  test_broadcast_and_p6();
  test_sharing_delays();
  test_cost_moves_the_sharing();
  return T_DONE();
}
