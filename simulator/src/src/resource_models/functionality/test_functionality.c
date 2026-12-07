/* Tests of the functionality servers: the rules of ASKS (preconditions, sharing rounds, effective
 * reconstruction requests, reveal, evaluations) and of CRH, driven by a hand-made network. */
#include "common/hash.h"
#include "common/test_util.h"
#include "common/util.h"
#include "resource_models/functionality/func.h"
#include "resource_models/functionality/func_internal.h"

/* ---- a tiny network: a FIFO of datagrams, delivered on request, with an optional filter ---- */

static struct datagram queue[100000];
static size_t q_head, q_tail;
static struct callback cbs[10000]; /* every callback seen, bytes copied to static storage */
static uint8_t cb_store[1 << 20];
static size_t n_cbs, cb_used;
static int dg_count[DG_CLASSES];
static bool (*drop)(const struct datagram *d); /* datagrams the "network" loses (crash, withhold) */

static struct bytes keep(struct bytes b) {
  if (b.len) memcpy(cb_store + cb_used, b.ptr, b.len);
  struct bytes r = {cb_store + cb_used, b.len};
  cb_used += b.len;
  return r;
}

/* Takes what a server call produced: datagrams go to the queue, callbacks to the log. */
static void take(struct func_out *o) {
  for (size_t i = 0; i < o->n_dgs; i++) {
    dg_count[o->dgs[i].cls]++;
    if (drop && drop(&o->dgs[i])) continue;
    queue[q_tail++] = o->dgs[i];
  }
  for (size_t i = 0; i < o->n_cbs; i++) {
    struct callback c = o->cbs[i];
    c.deal.tag = keep(c.deal.tag);
    c.data = keep(c.data);
    c.str = keep(c.str);
    cbs[n_cbs++] = c;
  }
  func_out_reset(o);
}

/* Delivers queued datagrams (and what they trigger) until none is left; returns how many. */
static size_t pump(struct func_servers *f, struct func_out *o) {
  size_t k = 0;
  while (q_head < q_tail) {
    struct datagram d = queue[q_head++];
    f->datagram_arrived(f->self, 0, &d, o);
    take(o);
    k++;
  }
  return k;
}

static void reset_net(void) {
  q_head = q_tail = n_cbs = cb_used = 0;
  memset(dg_count, 0, sizeof dg_count);
  drop = NULL;
}

static int count_cb(enum cb_kind kind, sim_node node) {
  int k = 0;
  for (size_t i = 0; i < n_cbs; i++) k += cbs[i].kind == kind && (node < 0 || cbs[i].node == node);
  return k;
}

static bool drop_from_0_to_3(const struct datagram *d) { return d->src == 0 && d->dst == 3; }
static bool drop_to_3(const struct datagram *d) { return d->dst == 3; }
static bool drop_from_3(const struct datagram *d) { return d->src == 3; }

static const struct func_params P = {.asks_int_max = 1000, .asks_share_bytes = 64, .asks_deal_rounds = 3, .asks_recon_bytes = 48};

#define TAG(s) bytes_of(s, sizeof(s) - 1)

static void test_bmap(void) {
  T_SECTION("bmap");
  struct bmap m;
  bmap_init(&m);
  bool added;
  T_CHECK("find in an empty map", bmap_find(&m, TAG("x")) == -1);
  T_CHECK("first key gets index 0", bmap_put(&m, TAG("x"), &added) == 0 && added);
  T_CHECK("the same key again", bmap_put(&m, TAG("x"), &added) == 0 && !added);
  T_CHECK("the empty key is a key", bmap_put(&m, TAG(""), &added) == 1 && added && bmap_find(&m, TAG("")) == 1);
  bool ok = true;
  for (int i = 0; i < 5000; i++) {
    char k[16];
    int len = snprintf(k, sizeof k, "key-%d", i);
    ok = ok && bmap_put(&m, bytes_of(k, (size_t)len), &added) == i + 2 && added;
  }
  for (int i = 0; i < 5000; i++) {
    char k[16];
    int len = snprintf(k, sizeof k, "key-%d", i);
    ok = ok && bmap_find(&m, bytes_of(k, (size_t)len)) == i + 2;
  }
  T_CHECK("5000 keys keep their indices through growth", ok && m.count == 5002);
  T_CHECK("a key that was never added", bmap_find(&m, TAG("key-5000")) == -1);
  bmap_free(&m);
}

static void test_preconditions(void) {
  T_SECTION("ASKS: preconditions, as the batched requests of the specification");
  reset_net();
  struct func_servers f = func_create(&P, 4, 3, 2, NULL, 11);
  struct func_out o;
  func_out_init(&o);
  struct deal_id d0 = {0, TAG("t")};
  T_CHECK_INT("deal without activation is dropped", f.asks_deal(f.self, 0, 0, TAG("t"), &o), FUNC_DROPPED);
  T_CHECK_INT("reconstruct of an unknown deal is dropped", f.asks_reconstruct(f.self, 0, 1, d0, &o), FUNC_DROPPED);
  struct eval_id e0 = {d0, TAG("data")};
  T_CHECK_INT("call_eval of an unknown deal is dropped", f.asks_call_eval(f.self, 0, 1, e0, &o), FUNC_DROPPED);
  T_CHECK("nothing was produced", o.n_cbs == 0 && o.n_dgs == 0);
  T_CHECK_INT("activate is accepted", f.asks_activate(f.self, 0, 0, d0, &o), FUNC_ACCEPTED);
  T_CHECK_INT("a second activate is a repetition", f.asks_activate(f.self, 0, 0, d0, &o), FUNC_REPEATED);
  T_CHECK_INT("node 1 cannot deal node 0's deal: its own (1, t) is not activated", f.asks_deal(f.self, 0, 1, TAG("t"), &o), FUNC_DROPPED);
  T_CHECK_INT("the dealer deals", f.asks_deal(f.self, 0, 0, TAG("t"), &o), FUNC_ACCEPTED);
  T_CHECK("round 1 goes to the three other nodes (the dealer's round-2 datagrams follow)",
          o.n_dgs == 6 && o.dgs[0].cls == DG_ASKS_SHARE && o.dgs[0].src == 0 && o.dgs[0].dst == 1 && o.dgs[0].payload_len == 64 && o.dgs[0].aux == 1 && o.dgs[2].dst == 3);
  take(&o);
  T_CHECK_INT("dealing twice is a repetition", f.asks_deal(f.self, 0, 0, TAG("t"), &o), FUNC_REPEATED);
  T_CHECK("... which sends nothing", o.n_dgs == 0);
  T_CHECK_INT("reconstruct before learning the deal is dropped", f.asks_reconstruct(f.self, 0, 0, d0, &o), FUNC_DROPPED);
  struct func_stats st;
  func_get_stats(&f, &st);
  T_CHECK("statistics count each verdict", st.activations == 1 && st.deals == 1 && st.dropped == 5 && st.repeated == 2);
  func_out_free(&o);
  f.destroy(f.self);
}

static void test_sharing(void) {
  T_SECTION("ASKS: a sharing of three rounds among four nodes, quorum 3");
  reset_net();
  struct func_servers f = func_create(&P, 4, 3, 2, NULL, 11);
  struct func_out o;
  func_out_init(&o);
  struct deal_id d0 = {0, TAG("t")};
  for (sim_node i = 0; i < 3; i++) f.asks_activate(f.self, 0, i, d0, &o); /* node 3 activates later */
  f.asks_deal(f.self, 0, 0, TAG("t"), &o);
  take(&o);
  size_t delivered = pump(&f, &o);
  /* round 1: 3 datagrams; rounds 2 and 3: every node broadcasts to the 3 others: 12 each */
  T_CHECK_INT("27 share datagrams in all", dg_count[DG_ASKS_SHARE], 27);
  T_CHECK_INT("all were delivered", delivered, 27);
  T_CHECK("the three nodes that activated learn the deal, once each", count_cb(CB_DEAL, -1) == 3 && count_cb(CB_DEAL, 0) == 1 && count_cb(CB_DEAL, 1) == 1 && count_cb(CB_DEAL, 2) == 1);
  T_CHECK("the callback names the deal", cbs[0].deal.dealer == 0 && bytes_eq(cbs[0].deal.tag, TAG("t")));
  T_CHECK_INT("node 3 has its share but has not activated: no callback", count_cb(CB_DEAL, 3), 0);
  T_CHECK_INT("node 3 activates and learns the deal inside that call", f.asks_activate(f.self, 0, 3, d0, &o), FUNC_ACCEPTED);
  T_CHECK("the callback is due immediately", o.n_cbs == 1 && o.cbs[0].kind == CB_DEAL && o.cbs[0].node == 3);
  take(&o);
  struct func_stats st;
  func_get_stats(&f, &st);
  T_CHECK_INT("four nodes learned it", st.deals_learned, 4);
  func_out_free(&o);
  f.destroy(f.self);

  T_SECTION("ASKS: sharing rounds are sequential");
  reset_net();
  f = func_create(&P, 4, 3, 2, NULL, 11);
  func_out_init(&o);
  for (sim_node i = 0; i < 4; i++) f.asks_activate(f.self, 0, i, d0, &o);
  f.asks_deal(f.self, 0, 0, TAG("t"), &o);
  /* the dealer completes round 1 itself and already sends its round-2 datagram */
  T_CHECK("after the deal: 3 datagrams of round 1 and the dealer's 3 of round 2", o.n_dgs == 6 && o.dgs[2].aux == 1 && o.dgs[3].aux == 2 && o.dgs[3].src == 0);
  take(&o);
  /* deliver only round 1 */
  size_t i_r1 = 0;
  for (; i_r1 < 3; i_r1++) {
    struct datagram d = queue[q_head++];
    f.datagram_arrived(f.self, 0, &d, &o);
    T_CHECK("a node that completes round 1 broadcasts round 2 and nothing else", o.n_dgs == 3 && o.dgs[0].aux == 2 && o.dgs[0].src == d.dst && o.n_cbs == 0);
    take(&o);
  }
  T_CHECK_INT("nobody learned the deal after one round", count_cb(CB_DEAL, -1), 0);
  /* now round 2 circulates: a node completes it with 3 datagrams, its own included, and sends round 3 */
  pump(&f, &o);
  T_CHECK_INT("everybody learned it at the end", count_cb(CB_DEAL, -1), 4);
  func_out_free(&o);
  f.destroy(f.self);

  T_SECTION("ASKS: one round only");
  reset_net();
  struct func_params p1 = P;
  p1.asks_deal_rounds = 1;
  f = func_create(&p1, 4, 3, 2, NULL, 11);
  func_out_init(&o);
  for (sim_node i = 0; i < 4; i++) f.asks_activate(f.self, 0, i, d0, &o);
  f.asks_deal(f.self, 0, 0, TAG("t"), &o);
  T_CHECK("the dealer learns its own deal at once", o.n_cbs == 1 && o.cbs[0].node == 0 && o.n_dgs == 3);
  take(&o);
  pump(&f, &o);
  T_CHECK("3 datagrams, 4 nodes learned", dg_count[DG_ASKS_SHARE] == 3 && count_cb(CB_DEAL, -1) == 4);
  func_out_free(&o);
  f.destroy(f.self);

  T_SECTION("ASKS: a dealer that withholds from one node, and a silent node");
  reset_net();
  f = func_create(&P, 4, 3, 2, NULL, 11);
  func_out_init(&o);
  drop = drop_from_0_to_3;
  for (sim_node i = 0; i < 4; i++) f.asks_activate(f.self, 0, i, d0, &o);
  f.asks_deal(f.self, 0, 0, TAG("t"), &o);
  take(&o);
  pump(&f, &o);
  /* node 3 never completes round 1, so it sends no round 2; it completes round 2 with the datagrams
   * of nodes 1 and 2 ... only two: not a quorum. It gets no share. The other three finish. */
  T_CHECK("the three served nodes learn the deal", count_cb(CB_DEAL, 0) == 1 && count_cb(CB_DEAL, 1) == 1 && count_cb(CB_DEAL, 2) == 1);
  T_CHECK_INT("the node the dealer withheld from holds only two round-2 datagrams: no share", count_cb(CB_DEAL, 3), 0);
  func_out_free(&o);
  f.destroy(f.self);

  reset_net();
  f = func_create(&P, 4, 3, 2, NULL, 11);
  func_out_init(&o);
  drop = drop_from_3; /* node 3 receives everything but sends nothing (its datagrams are lost) */
  for (sim_node i = 0; i < 4; i++) f.asks_activate(f.self, 0, i, d0, &o);
  f.asks_deal(f.self, 0, 0, TAG("t"), &o);
  take(&o);
  pump(&f, &o);
  T_CHECK_INT("with one silent node the other three still form the quorum and everyone learns", count_cb(CB_DEAL, -1), 4);
  func_out_free(&o);
  f.destroy(f.self);

  reset_net();
  f = func_create(&P, 4, 3, 2, NULL, 11);
  func_out_init(&o);
  drop = drop_to_3; /* node 3 crashed: nothing reaches it */
  for (sim_node i = 0; i < 3; i++) f.asks_activate(f.self, 0, i, d0, &o);
  f.asks_deal(f.self, 0, 0, TAG("t"), &o);
  take(&o);
  pump(&f, &o);
  T_CHECK_INT("with a crashed node the three live ones learn", count_cb(CB_DEAL, -1), 3);
  func_out_free(&o);
  f.destroy(f.self);
}

/* A server in which the deal (0, "t") is shared and learned by all n nodes. */
static struct func_servers shared_deal(int n, int q, int w, const bool *faulty, uint64_t seed, struct func_out *o) {
  reset_net();
  struct func_servers f = func_create(&P, n, q, w, faulty, seed);
  func_out_init(o);
  struct deal_id d0 = {0, TAG("t")};
  for (sim_node i = 0; i < n; i++) f.asks_activate(f.self, 0, i, d0, o);
  f.asks_deal(f.self, 0, 0, TAG("t"), o);
  take(o);
  pump(&f, o);
  n_cbs = 0;
  return f;
}

static void test_reconstruction(void) {
  T_SECTION("ASKS: reconstruction requests, reveal, evaluations");
  struct func_out o;
  struct func_servers f = shared_deal(4, 3, 2, NULL, 11, &o);
  struct deal_id d0 = {0, TAG("t")};
  struct eval_id e1 = {d0, TAG("a")}, e2 = {d0, TAG("b")};
  T_CHECK_INT("call_eval before the node's own reconstruction request is dropped", f.asks_call_eval(f.self, 0, 1, e1, &o), FUNC_DROPPED);
  T_CHECK_INT("node 1 requests reconstruction", f.asks_reconstruct(f.self, 0, 1, d0, &o), FUNC_ACCEPTED);
  T_CHECK("one datagram to each other node", o.n_dgs == 3 && o.dgs[0].cls == DG_ASKS_RECON && o.dgs[0].src == 1 && o.dgs[0].payload_len == 48);
  take(&o);
  T_CHECK_INT("a second request is a repetition", f.asks_reconstruct(f.self, 0, 1, d0, &o), FUNC_REPEATED);
  T_CHECK_INT("node 1 asks for H(s || a)", f.asks_call_eval(f.self, 0, 1, e1, &o), FUNC_ACCEPTED);
  T_CHECK_INT("asking again is a repetition", f.asks_call_eval(f.self, 0, 1, e1, &o), FUNC_REPEATED);
  T_CHECK("no value yet", o.n_cbs == 0);
  pump(&f, &o);
  struct func_stats st;
  func_get_stats(&f, &st);
  T_CHECK("one effective request is not a reconstruction quorum (w = 2): no reveal", st.effective_reconstructions == 1 && st.reveals == 0 && n_cbs == 0);
  f.asks_reconstruct(f.self, 0, 2, d0, &o);
  take(&o);
  f.asks_call_eval(f.self, 0, 2, e2, &o);
  /* deliver node 2's datagram to nodes 0 and 1 only: not yet effective */
  for (int k = 0; k < 2; k++) {
    struct datagram d = queue[q_head++];
    f.datagram_arrived(f.self, 0, &d, &o);
    take(&o);
  }
  T_CHECK_INT("a request that has not reached every non-faulty node is not effective", n_cbs, 0);
  pump(&f, &o);
  func_get_stats(&f, &st);
  T_CHECK("the second effective request reveals the deal", st.effective_reconstructions == 2 && st.reveals == 1);
  T_CHECK("both pending evaluations are answered, in the order they were first requested", n_cbs == 2 && cbs[0].kind == CB_EVAL && cbs[0].node == 1 && bytes_eq(cbs[0].data, TAG("a")) && cbs[1].node == 2 && bytes_eq(cbs[1].data, TAG("b")));
  uint64_t va = func_asks_value(11, 1000, 0, TAG("t"), TAG("a")), vb = func_asks_value(11, 1000, 0, TAG("t"), TAG("b"));
  T_CHECK("the values are those of func_asks_value, below asks_int_max", cbs[0].value == va && cbs[1].value == vb && va < 1000 && vb < 1000);
  n_cbs = 0;
  T_CHECK_INT("after the reveal, an evaluation is answered inside the call", f.asks_call_eval(f.self, 0, 2, e1, &o), FUNC_ACCEPTED);
  T_CHECK("... with the value the other node got", o.n_cbs == 1 && o.cbs[0].node == 2 && o.cbs[0].value == va);
  take(&o);
  T_CHECK_INT("node 3 has not requested reconstruction: its evaluation is dropped even now", f.asks_call_eval(f.self, 0, 3, e1, &o), FUNC_DROPPED);
  f.asks_reconstruct(f.self, 0, 3, d0, &o);
  take(&o);
  T_CHECK_INT("once it has requested, it is answered at once (its request need not be effective)", f.asks_call_eval(f.self, 0, 3, e1, &o), FUNC_ACCEPTED);
  T_CHECK("same value again", o.n_cbs == 1 && o.cbs[0].value == va);
  func_out_free(&o);
  f.destroy(f.self);

  T_SECTION("ASKS: faulty nodes and effectiveness");
  bool faulty[4] = {false, false, false, true};
  f = shared_deal(4, 3, 2, faulty, 11, &o);
  drop = drop_to_3; /* the faulty node is down */
  f.asks_reconstruct(f.self, 0, 1, d0, &o);
  take(&o);
  f.asks_call_eval(f.self, 0, 1, e1, &o);
  f.asks_reconstruct(f.self, 0, 2, d0, &o);
  take(&o);
  pump(&f, &o);
  T_CHECK("requests are effective without reaching the faulty node", n_cbs == 1 && cbs[0].node == 1);
  func_out_free(&o);
  f.destroy(f.self);

  f = shared_deal(4, 3, 2, faulty, 11, &o);
  f.asks_reconstruct(f.self, 0, 3, d0, &o); /* the faulty node requests, and withholds from node 0 */
  drop = drop_from_3;
  take(&o);
  f.asks_reconstruct(f.self, 0, 1, d0, &o);
  drop = NULL;
  take(&o);
  f.asks_call_eval(f.self, 0, 1, e1, &o);
  pump(&f, &o);
  func_get_stats(&f, &st);
  T_CHECK("a request that never reaches the honest nodes never counts", st.effective_reconstructions == 1 && st.reveals == 0 && n_cbs == 0);
  func_out_free(&o);
  f.destroy(f.self);

  T_SECTION("ASKS: values");
  uint64_t v1 = func_asks_value(1, 1ULL << 32, 0, TAG("t"), TAG("a"));
  T_CHECK("a pure function of (seed, dealer, tag, data)", v1 == func_asks_value(1, 1ULL << 32, 0, TAG("t"), TAG("a")));
  T_CHECK("each input matters", v1 != func_asks_value(2, 1ULL << 32, 0, TAG("t"), TAG("a")) && v1 != func_asks_value(1, 1ULL << 32, 1, TAG("t"), TAG("a")) &&
                                    v1 != func_asks_value(1, 1ULL << 32, 0, TAG("u"), TAG("a")) && v1 != func_asks_value(1, 1ULL << 32, 0, TAG("t"), TAG("b")));
  T_CHECK("tag and data do not run into each other", func_asks_value(1, 1ULL << 32, 0, TAG("ab"), TAG("c")) != func_asks_value(1, 1ULL << 32, 0, TAG("a"), TAG("bc")));
  T_CHECK("asks_int_max = 1 gives 0", func_asks_value(1, 1, 0, TAG("t"), TAG("a")) == 0);
  int hist[7] = {0};
  bool below = true;
  for (int k = 0; k < 14000; k++) {
    uint64_t v = func_asks_value(5, 7, (uint64_t)k, TAG("t"), TAG("a"));
    below = below && v < 7;
    if (v < 7) hist[v]++;
  }
  bool flat = true;
  for (int k = 0; k < 7; k++) flat = flat && hist[k] > 1800 && hist[k] < 2200;
  T_CHECK("values are below asks_int_max and close to uniform", below && flat);
  T_CHECK("a range above 2^63 works", func_asks_value(1, UINT64_MAX, 0, TAG("t"), TAG("a")) < UINT64_MAX);
}

static void test_many_deals(void) {
  T_SECTION("ASKS: many deals at once (n = 7, one deal per ordered pair)");
  reset_net();
  int n = 7, q = 5, w = 3;
  struct func_servers f = func_create(&P, n, q, w, NULL, 3);
  struct func_out o;
  func_out_init(&o);
  char tag[8];
  for (sim_node i = 0; i < n; i++)
    for (sim_node dealer = 0; dealer < n; dealer++)
      for (sim_node target = 0; target < n; target++) {
        int len = snprintf(tag, sizeof tag, "v0-%d", target);
        struct deal_id d = {(uint64_t)dealer, bytes_of(tag, (size_t)len)};
        f.asks_activate(f.self, 0, i, d, &o);
      }
  for (sim_node dealer = 0; dealer < n; dealer++)
    for (sim_node target = 0; target < n; target++) {
      int len = snprintf(tag, sizeof tag, "v0-%d", target);
      f.asks_deal(f.self, 0, dealer, bytes_of(tag, (size_t)len), &o);
      take(&o);
    }
  pump(&f, &o);
  /* per deal: 6 + 2 * 7 * 6 = 90 datagrams; 49 deals */
  T_CHECK_INT("90 share datagrams per deal", dg_count[DG_ASKS_SHARE], 49 * 90);
  T_CHECK_INT("every node learns every deal", count_cb(CB_DEAL, -1), 49 * 7);
  struct func_stats st;
  func_get_stats(&f, &st);
  T_CHECK("statistics", st.activations == 7 * 49 && st.deals == 49 && st.deals_learned == 49 * 7 && st.dropped == 0);
  func_out_free(&o);
  f.destroy(f.self);
}

static void test_crh(void) {
  T_SECTION("CRH");
  reset_net();
  struct func_servers f = func_create(&P, 4, 3, 2, NULL, 11);
  struct func_out o;
  func_out_init(&o);
  T_CHECK_INT("a request is accepted", f.crh_call_eval(f.self, 0, 2, TAG("abc"), &o), FUNC_ACCEPTED);
  char hex[65];
  hash_hex(o.cbs[0].digest, 32, hex);
  T_CHECK("answered inside the call with SHA-256", o.n_cbs == 1 && o.cbs[0].kind == CB_CRH && o.cbs[0].node == 2 && bytes_eq(o.cbs[0].str, TAG("abc")) &&
                                                       !strcmp(hex, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"));
  T_CHECK("no datagram: the hash is local", o.n_dgs == 0);
  take(&o);
  T_CHECK_INT("the same request again is a repetition", f.crh_call_eval(f.self, 0, 2, TAG("abc"), &o), FUNC_REPEATED);
  T_CHECK("... without a second callback", o.n_cbs == 0);
  T_CHECK_INT("another node asking for the same string gets its own answer", f.crh_call_eval(f.self, 0, 3, TAG("abc"), &o), FUNC_ACCEPTED);
  T_CHECK("same digest for everyone", o.n_cbs == 1 && memcmp(o.cbs[0].digest, cbs[0].digest, 32) == 0);
  take(&o);
  T_CHECK_INT("the empty string can be hashed", f.crh_call_eval(f.self, 0, 2, TAG(""), &o), FUNC_ACCEPTED);
  hash_hex(o.cbs[0].digest, 32, hex);
  T_CHECK_STR("digest of the empty string", hex, "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
  take(&o);
  struct func_stats st;
  func_get_stats(&f, &st);
  T_CHECK("statistics", st.crh_calls == 3 && st.repeated == 1);
  func_out_free(&o);
  f.destroy(f.self);
}

int main(void) {
  test_bmap();
  test_preconditions();
  test_sharing();
  test_reconstruction();
  test_many_deals();
  test_crh();
  return T_DONE();
}
