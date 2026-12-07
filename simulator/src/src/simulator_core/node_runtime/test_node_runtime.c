/* Tests of the node runtime with a recording mock protocol: inbox order (callbacks before messages,
 * otherwise FIFO), one step at a time, outputs held until the step finishes, the handler and its
 * arguments for every kind of item, bare polls, crash, release of every byte string. */
#include "common/test_util.h"
#include "common/util.h"
#include "simulator_core/node_runtime/node.h"

/* ---- a mock protocol that writes down what it is asked to do ---- */

static char trace[4096];
static int polls, commit_at_poll = -1, dropped_node = -1;

static void note(const char *fmt, ...) __attribute__((format(printf, 1, 2)));
static void note(const char *fmt, ...) {
  va_list ap;
  va_start(ap, fmt);
  size_t len = strlen(trace);
  vsnprintf(trace + len, sizeof trace - len, fmt, ap);
  va_end(ap);
}

static struct step_result empty(void) {
  struct step_result r;
  step_result_init(&r);
  r.abi_calls = 1;
  return r;
}

static void m_init(void *self, sim_node i) { (void)self, note("init(%d);", i); }
static struct step_result m_propose(void *self, sim_node i, struct bytes v) {
  (void)self;
  note("propose(%d,%.*s);", i, (int)v.len, (const char *)v.ptr);
  return empty();
}
static struct step_result m_vote(void *self, sim_node i, struct bytes v) {
  (void)self;
  note("vote(%d,%.*s);", i, (int)v.len, (const char *)v.ptr);
  return empty();
}
static struct step_result m_deliver(void *self, sim_node i, sim_node from, struct bytes p) {
  (void)self;
  note("msg(%d<-%d,%.*s);", i, from, (int)p.len, (const char *)p.ptr);
  return empty();
}
static struct step_result m_deal(void *self, sim_node i, struct deal_id d) {
  (void)self;
  note("deal(%d,%llu,%.*s);", i, (unsigned long long)d.dealer, (int)d.tag.len, (const char *)d.tag.ptr);
  return empty();
}
static struct step_result m_eval(void *self, sim_node i, struct eval_id e, uint64_t value) {
  (void)self;
  note("eval(%d,%llu,%.*s,%.*s,%llu);", i, (unsigned long long)e.deal.dealer, (int)e.deal.tag.len, (const char *)e.deal.tag.ptr, (int)e.data.len,
       (const char *)e.data.ptr, (unsigned long long)value);
  return empty();
}
static struct step_result m_crh(void *self, sim_node i, struct bytes str, const uint8_t digest[32]) {
  (void)self;
  note("crh(%d,%.*s,%02x%02x);", i, (int)str.len, (const char *)str.ptr, digest[0], digest[31]);
  return empty();
}
static struct step_result m_poll(void *self, sim_node i, uint64_t rand) {
  (void)self;
  note("poll(%d,%llu);", i, (unsigned long long)rand);
  struct step_result r;
  step_result_init(&r);
  r.abi_calls = 8;
  char payload[16];
  int len = snprintf(payload, sizeof payload, "out%d", polls);
  step_result_add_payload(&r, bytes_of(payload, (size_t)len), NULL, 0);
  if (polls == commit_at_poll) step_result_set_committed(&r, bytes_of("V", 1));
  polls++;
  return r;
}
static void m_drop(void *self, sim_node i) { (void)self, dropped_node = i; }

static struct protocol mock = {.node_init = m_init, .propose = m_propose, .add_valid_vote = m_vote, .deliver = m_deliver, .asks_deliv_deal = m_deal,
                               .asks_deliv_eval = m_eval, .crh_deliv_eval = m_crh, .poll = m_poll, .node_drop = m_drop};

static struct inbox_item msg(sim_node from, const char *payload, uint64_t id) {
  struct inbox_item it = {.kind = ITEM_MSG, .from = from, .id = id, .bytes = blob_new(bytes_of(payload, strlen(payload)))};
  return it;
}

static void reset(void) {
  trace[0] = 0;
  polls = 0;
  commit_at_poll = -1;
  dropped_node = -1;
}

int main(void) {
  struct node_step st;
  struct step_result r;

  T_SECTION("node runtime: a step is a handler and one poll cycle");
  reset();
  struct node *nd = node_create(3);
  T_CHECK("a new node is idle with an empty inbox", node_idle(nd) && node_inbox_len(nd) == 0 && !node_crashed(nd) && !node_returned(nd) && node_id(nd) == 3);
  struct inbox_item it = msg(1, "hello", 7);
  node_enqueue(nd, &it);
  T_CHECK_INT("one item waits", node_inbox_len(nd), 1);
  T_CHECK("the step begins", node_begin_step(nd, &mock, 99, &st));
  T_CHECK_STR("the handler ran, then the poll cycle with the random number", trace, "msg(3<-1,hello);poll(3,99);");
  T_CHECK("the step is described", st.kind == STEP_MSG && !st.timer && st.item.from == 1 && st.item.id == 7 && st.result->n_payloads == 1);
  T_CHECK_INT("handler and cycle counters are merged", st.result->abi_calls, 9);
  T_CHECK("the node is busy and the inbox is empty", !node_idle(nd) && node_inbox_len(nd) == 0);
  T_CHECK("a second step cannot begin", !node_begin_step(nd, &mock, 1, &st));
  T_CHECK("finishing hands the outputs over", node_finish_step(nd, &r) && r.n_payloads == 1 && bytes_eq(r.payloads[0].data, bytes_of("out0", 4)));
  step_result_free(&r);
  T_CHECK("the node is idle again", node_idle(nd) && !node_finish_step(nd, &r));

  T_SECTION("node runtime: inbox order");
  reset();
  struct inbox_item a = msg(0, "m1", 1), b = msg(2, "m2", 2);
  struct inbox_item p = {.kind = ITEM_PROPOSE, .from = -1, .bytes = blob_new(bytes_of("val", 3))};
  struct inbox_item v = {.kind = ITEM_VALID_VOTE, .from = 2, .bytes = blob_new(bytes_of("val2", 4))};
  struct inbox_item c1 = {.kind = ITEM_CALLBACK, .cb = CB_DEAL, .dealer = 5, .bytes = blob_new(bytes_of("tag", 3)), .id = 10};
  struct inbox_item c2 = {.kind = ITEM_CALLBACK, .cb = CB_EVAL, .dealer = 6, .bytes = blob_new(bytes_of("t2", 2)), .data = blob_new(bytes_of("dd", 2)), .value = 77, .id = 11};
  struct inbox_item c3 = {.kind = ITEM_CALLBACK, .cb = CB_CRH, .bytes = blob_new(bytes_of("str", 3)), .id = 12};
  c3.digest[0] = 0xab, c3.digest[31] = 0xcd;
  node_enqueue(nd, &a);
  node_enqueue(nd, &p);
  node_enqueue(nd, &c1);
  node_enqueue(nd, &b);
  node_enqueue(nd, &c2);
  node_enqueue(nd, &v);
  node_enqueue(nd, &c3);
  T_CHECK_INT("seven items wait", node_inbox_len(nd), 7);
  enum step_kind kinds[8];
  int k = 0;
  while (node_inbox_len(nd) > 0) {
    node_begin_step(nd, &mock, (uint64_t)k, &st);
    kinds[k++] = st.kind;
    node_finish_step(nd, &r);
    step_result_free(&r);
  }
  T_CHECK_STR("callbacks first, in their order; then messages and inputs in arrival order", trace,
              "deal(3,5,tag);poll(3,0);eval(3,6,t2,dd,77);poll(3,1);crh(3,str,abcd);poll(3,2);"
              "msg(3<-0,m1);poll(3,3);propose(3,val);poll(3,4);msg(3<-2,m2);poll(3,5);vote(3,val2);poll(3,6);");
  T_CHECK("step kinds", kinds[0] == STEP_CALLBACK && kinds[2] == STEP_CALLBACK && kinds[3] == STEP_MSG && kinds[4] == STEP_INPUT && kinds[6] == STEP_INPUT);

  T_SECTION("node runtime: bare poll, commit");
  reset();
  commit_at_poll = 1;
  T_CHECK("with an empty inbox a step is a bare poll", node_begin_step(nd, &mock, 5, &st) && st.kind == STEP_POLL && st.timer);
  T_CHECK_STR("only the poll cycle ran", trace, "poll(3,5);");
  node_finish_step(nd, &r);
  T_CHECK("not returned yet", !r.committed && !node_returned(nd));
  step_result_free(&r);
  node_begin_step(nd, &mock, 6, &st);
  T_CHECK("the commit is visible in the held result but takes effect when the step ends", st.result->committed && !node_returned(nd));
  node_finish_step(nd, &r);
  T_CHECK("after the step the node has returned", r.committed && bytes_eq(r.value, bytes_of("V", 1)) && node_returned(nd));
  step_result_free(&r);
  T_CHECK("a returned node keeps taking steps", node_begin_step(nd, &mock, 7, &st) && node_finish_step(nd, &r));
  step_result_free(&r);

  T_SECTION("node runtime: a long inbox keeps its order");
  reset();
  char name[16];
  for (int i = 0; i < 1000; i++) {
    snprintf(name, sizeof name, "%d", i);
    struct inbox_item m = msg(i % 4, name, (uint64_t)i);
    node_enqueue(nd, &m);
    if (i % 3 == 0) { /* interleave pops so that the ring wraps */
      node_begin_step(nd, &mock, 0, &st);
      node_finish_step(nd, &r);
      step_result_free(&r);
    }
  }
  bool in_order = true;
  uint64_t expect = 334; /* 334 items were taken above: ids 0 .. 333 */
  while (node_inbox_len(nd) > 0) {
    node_begin_step(nd, &mock, 0, &st);
    in_order = in_order && st.item.id == expect++;
    node_finish_step(nd, &r);
    step_result_free(&r);
  }
  T_CHECK("1000 messages come out in arrival order", in_order && expect == 1000);

  T_SECTION("node runtime: crash");
  reset();
  struct blob *watched = blob_new(bytes_of("payload", 7));
  struct inbox_item w1 = {.kind = ITEM_MSG, .from = 0, .bytes = blob_ref(watched)};
  struct inbox_item w2 = {.kind = ITEM_MSG, .from = 1, .bytes = blob_ref(watched)};
  node_enqueue(nd, &w1);
  node_enqueue(nd, &w2);
  node_begin_step(nd, &mock, 0, &st); /* w1 is being processed, w2 waits */
  T_CHECK_INT("three references: ours, the item in progress, the waiting item", watched->refs, 3);
  node_crash(nd, &mock);
  T_CHECK("the crash drops the inbox and the step in progress", watched->refs == 1 && node_inbox_len(nd) == 0 && node_crashed(nd) && !node_idle(nd));
  T_CHECK_INT("the protocol state of the node is released", dropped_node, 3);
  T_CHECK("the outputs of the interrupted step are lost", !node_finish_step(nd, &r));
  struct inbox_item w3 = {.kind = ITEM_MSG, .from = 2, .bytes = blob_ref(watched)};
  node_enqueue(nd, &w3);
  T_CHECK("an item for a crashed node is released at once", watched->refs == 1 && node_inbox_len(nd) == 0);
  T_CHECK("a crashed node takes no step", !node_begin_step(nd, &mock, 0, &st));
  dropped_node = -1;
  node_crash(nd, &mock);
  T_CHECK_INT("crashing twice does nothing", dropped_node, -1);
  node_destroy(nd);

  nd = node_create(0);
  struct inbox_item w4 = {.kind = ITEM_MSG, .from = 0, .bytes = blob_ref(watched)};
  struct inbox_item w5 = {.kind = ITEM_CALLBACK, .cb = CB_EVAL, .bytes = blob_ref(watched), .data = blob_ref(watched)};
  node_enqueue(nd, &w4);
  node_enqueue(nd, &w5);
  node_begin_step(nd, &mock, 0, &st);
  T_CHECK_INT("four references are held", watched->refs, 4);
  node_destroy(nd);
  T_CHECK_INT("destroying a node releases its inbox and the item in progress", watched->refs, 1);
  blob_unref(watched);
  node_destroy(NULL);
  return T_DONE();
}
