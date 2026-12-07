#include "simulator_core/engine/engine.h"

#include <math.h>
#include <stdlib.h>
#include <string.h>

#include "common/rng.h"
#include "common/util.h"
#include "simulator_core/node_runtime/node.h"
#include "simulator_core/scheduler/heap.h"

/* A datagram in flight: a protocol payload (shared by the datagrams of its broadcast) or a datagram
 * of a functionality. */
struct envelope {
  enum datagram_class cls;
  sim_node src, dst;
  sim_bytes wire;       /* bytes on the wire */
  uint64_t id;          /* msg id */
  sim_time sent_at;
  struct blob *payload; /* DG_PROTOCOL */
  struct datagram dg;   /* functionality classes */
};

enum ev_type { E_INPUT, E_ARRIVE, E_DELIVER, E_CPU_DONE, E_TICK, E_CRASH };

struct ev {
  uint8_t type;
  sim_node node;        /* E_CPU_DONE, E_CRASH */
  uint32_t index;       /* E_INPUT: index into the workload's list */
  struct envelope *env; /* E_ARRIVE, E_DELIVER */
};

struct engine {
  const struct engine_deps *d;
  const struct engine_limits *lim;
  int n;
  struct heap *heap;
  struct node **nodes;
  const struct input_event *inputs;
  size_t n_inputs;
  struct blob **input_values; /* one blob per input, shared with the inbox items */
  struct func_out fout;
  struct rng protocol_rng;
  sim_time now;
  uint64_t next_msg, next_step, next_cb, send_seq;
  uint64_t *step_of;   /* id of the step in progress, per node */
  sim_time *cost_of;   /* its cost */
  enum step_kind *kind_of;
  int n_honest, honest_returned;
  sim_node *kick;      /* nodes that got work while another node's outputs were being released */
  size_t n_kick, cap_kick;
  bool *kicked;
  bool failed;
  char detail[200];
};

static inline bool is_faulty(const struct engine *e, sim_node i) { return e->d->faulty && e->d->faulty[i]; }

static inline void emit(struct engine *e, const struct event *ev) { observers_emit(e->d->observers, e->d->n_observers, e->now, ev); }

static void fail(struct engine *e, const char *reason) {
  if (e->failed) return;
  e->failed = true;
  snprintf(e->detail, sizeof e->detail, "%s", reason);
}

static void begin_step(struct engine *e, sim_node i);

/* Remembers that node i has work; its step begins once the current release of outputs is over. */
static void kick_later(struct engine *e, sim_node i) {
  if (e->kicked[i]) return;
  e->kicked[i] = true;
  VEC_RESERVE(e->kick, e->n_kick, e->cap_kick);
  e->kick[e->n_kick++] = i;
}

static void run_kicks(struct engine *e) {
  /* a step that begins here releases nothing, so the list cannot grow while it is walked */
  for (size_t k = 0; k < e->n_kick; k++) {
    sim_node i = e->kick[k];
    e->kicked[i] = false;
    if (node_idle(e->nodes[i]) && node_inbox_len(e->nodes[i]) > 0) begin_step(e, i);
  }
  e->n_kick = 0;
}

/* Puts one datagram on the network: sender resources and propagation from the network model, then
 * whatever the scenario adds. */
static void send_datagram(struct engine *e, struct envelope *env) {
  sim_time eligible = e->d->network->send(e->d->network->self, e->now, env->src, env->dst, env->wire);
  if (e->d->network->charged) env->wire = e->d->network->charged(e->d->network->self);
  sim_time arrive = e->d->scenario->schedule(e->d->scenario->self, e->now, env->src, env->dst, ++e->send_seq, eligible);
  if (arrive < eligible) arrive = eligible; /* a scenario can only delay (P6) */
  env->sent_at = e->now;
  struct ev ev = {.type = E_ARRIVE, .env = env};
  heap_push(e->heap, arrive, &ev);
  struct event o = event_make(EV_SENT, env->src);
  o.peer = env->dst, o.cls = env->cls, o.id = env->id, o.size = env->wire, o.t0 = arrive;
  emit(e, &o);
}

/* Takes what a functionality call produced: callbacks into inboxes, datagrams onto the network. */
static void take_func_out(struct engine *e) {
  struct func_out *o = &e->fout;
  for (size_t k = 0; k < o->n_cbs; k++) {
    const struct callback *cb = &o->cbs[k];
    if (cb->node < 0 || cb->node >= e->n || node_crashed(e->nodes[cb->node])) continue;
    struct inbox_item it = {.kind = ITEM_CALLBACK, .from = -1, .id = ++e->next_cb, .since = e->now, .cb = cb->kind};
    struct event ev = event_make(EV_FUNC_REVEAL, cb->node);
    ev.cls = cb->kind, ev.id = it.id;
    if (cb->kind == CB_CRH) {
      it.bytes = blob_new(cb->str);
      memcpy(it.digest, cb->digest, 32);
      ev.value = cb->str;
    } else {
      it.dealer = cb->deal.dealer;
      it.bytes = blob_new(cb->deal.tag);
      ev.peer = cb->deal.dealer < (uint64_t)e->n ? (sim_node)cb->deal.dealer : -1;
      ev.value = cb->deal.tag;
      if (cb->kind == CB_EVAL) {
        it.data = blob_new(cb->data);
        it.value = cb->value;
        ev.data = cb->data, ev.num = cb->value;
      }
    }
    emit(e, &ev);
    node_enqueue(e->nodes[cb->node], &it);
    kick_later(e, cb->node);
  }
  for (size_t k = 0; k < o->n_dgs; k++) {
    const struct datagram *dg = &o->dgs[k];
    if (dg->src < 0 || dg->src >= e->n || dg->dst < 0 || dg->dst >= e->n || dg->src == dg->dst) continue;
    if (node_crashed(e->nodes[dg->src])) continue; /* a stopped node sends nothing */
    const uint8_t *allow = e->d->protocol->func_allow ? e->d->protocol->func_allow(e->d->protocol->self, dg->src) : NULL;
    if (allow && !allow[dg->dst]) continue;
    struct envelope *env = xcalloc(1, sizeof *env);
    env->cls = dg->cls, env->src = dg->src, env->dst = dg->dst;
    env->wire = e->d->size->bytes(e->d->size->self, dg->cls, dg->payload_len);
    env->id = ++e->next_msg;
    env->dg = *dg;
    send_datagram(e, env);
  }
  func_out_reset(o);
}

static void begin_step(struct engine *e, sim_node i) {
  struct node *nd = e->nodes[i];
  struct node_step st;
  uint64_t rand = rng_u64(&e->protocol_rng);
  if (!node_begin_step(nd, e->d->protocol, rand, &st)) return;
  uint64_t step = ++e->next_step;
  const struct step_result *r = st.result;
  int32_t n_reqs = (int32_t)(r->reqs.n_activate + r->reqs.n_deal + r->reqs.n_reconstruct + r->reqs.n_call_eval + r->reqs.n_crh);

  if (!st.timer) {
    struct bytes b = st.item.bytes ? blob_bytes(st.item.bytes) : bytes_of(NULL, 0);
    if (st.item.kind == ITEM_PROPOSE) {
      struct event ev = event_make(EV_PROPOSED, i);
      ev.id = step, ev.size = (sim_bytes)b.len, ev.value = b;
      emit(e, &ev);
    } else if (st.item.kind == ITEM_VALID_VOTE) {
      struct event ev = event_make(EV_VALID_VOTE, i);
      ev.peer = st.item.from, ev.id = step, ev.size = (sim_bytes)b.len, ev.value = b;
      emit(e, &ev);
    } else if (st.item.kind == ITEM_CALLBACK) {
      struct event ev = event_make(EV_FUNC_DELIVERED, i);
      ev.cls = st.item.cb, ev.id = st.item.id, ev.t0 = st.item.since, ev.value = b;
      if (st.item.cb != CB_CRH) ev.peer = st.item.dealer < (uint64_t)e->n ? (sim_node)st.item.dealer : -1;
      if (st.item.cb == CB_EVAL) {
        ev.data = st.item.data ? blob_bytes(st.item.data) : bytes_of(NULL, 0);
        ev.num = st.item.value;
      }
      emit(e, &ev);
    }
  }
  struct event pe = event_make(EV_POLLED, i);
  pe.cls = st.kind, pe.id = step, pe.num = step_result_fingerprint(r), pe.count = (int32_t)r->n_payloads, pe.count2 = n_reqs, pe.flag = st.timer;
  emit(e, &pe);

  sim_time cost = e->d->compute->cost(e->d->compute->self, st.kind, &r->prims, (int)r->n_payloads, r->measured_ns);
  if (cost < 0) cost = 0;
  double speed = e->d->scenario->speed(e->d->scenario->self, e->now, i);
  if (cost > 0 && speed > 0 && speed != 1.0) cost = (sim_time)llround((double)cost / speed);
  e->step_of[i] = step, e->cost_of[i] = cost, e->kind_of[i] = st.kind;
  struct event ce = event_make(EV_CPU_BEGIN, i);
  ce.peer = st.item.kind == ITEM_MSG && !st.timer ? st.item.from : -1;
  ce.cls = st.kind, ce.id = step, ce.t0 = cost, ce.num = (uint64_t)r->measured_ns, ce.count = (int32_t)r->n_payloads, ce.count2 = n_reqs, ce.prims = &r->prims;
  emit(e, &ce);
  struct ev done = {.type = E_CPU_DONE, .node = i};
  heap_push(e->heap, e->now + cost, &done);
  if (r->failed) fail(e, r->fail_reason);
}

/* The processing time of node i's step elapsed: release its outputs. */
static void finish_step(struct engine *e, sim_node i) {
  struct node *nd = e->nodes[i];
  struct step_result r;
  if (!node_finish_step(nd, &r)) return; /* the node crashed meanwhile */
  uint64_t step = e->step_of[i];
  struct event de = event_make(EV_CPU_DONE, i);
  de.cls = e->kind_of[i], de.id = step, de.t0 = e->cost_of[i], de.count = (int32_t)r.n_payloads;
  emit(e, &de);

  /* payloads: one datagram per destination, then the self-delivery at the back of the own inbox */
  for (size_t k = 0; k < r.n_payloads; k++) {
    const struct out_payload *p = &r.payloads[k];
    if (e->lim->max_payload > 0 && (sim_bytes)p->data.len > e->lim->max_payload && !is_faulty(e, i)) {
      char msg[120];
      snprintf(msg, sizeof msg, "max_payload: node %d released a payload of %zu bytes (limit %lld)", (int)i, p->data.len, (long long)e->lim->max_payload);
      fail(e, msg);
      continue;
    }
    uint64_t id = ++e->next_msg;
    struct event ee = event_make(EV_EMITTED, i);
    ee.id = id, ee.size = (sim_bytes)p->data.len, ee.value = p->data, ee.flag = p->allow != NULL;
    emit(e, &ee);
    struct blob *blob = blob_new(p->data);
    sim_bytes wire = e->d->size->bytes(e->d->size->self, DG_PROTOCOL, (sim_bytes)p->data.len);
    for (sim_node dst = 0; dst < e->n; dst++) {
      if (dst == i || (p->allow && !p->allow[dst])) continue;
      struct envelope *env = xcalloc(1, sizeof *env);
      env->cls = DG_PROTOCOL, env->src = i, env->dst = dst, env->wire = wire, env->id = id;
      env->payload = blob_ref(blob);
      send_datagram(e, env);
    }
    if (!p->allow || p->allow[i]) {
      struct inbox_item it = {.kind = ITEM_MSG, .from = i, .id = id, .since = e->now, .bytes = blob_ref(blob)};
      node_enqueue(nd, &it);
      struct event se = event_make(EV_SELF_DELIVERED, i);
      se.peer = i, se.cls = DG_PROTOCOL, se.id = id, se.size = (sim_bytes)p->data.len, se.count = (int32_t)node_inbox_len(nd);
      emit(e, &se);
    }
    blob_unref(blob);
  }

  /* functionality requests, in the order of the poll cycle */
  const struct func_servers *f = e->d->func;
  struct event fe = event_make(EV_FUNC_REQUEST, i);
  fe.id = step;
#define DEALER_NODE(x) ((x) < (uint64_t)e->n ? (sim_node)(x) : -1)
  for (size_t k = 0; k < r.reqs.n_activate; k++) {
    struct deal_id d = r.reqs.activate[k];
    fe.cls = FOP_ACTIVATE, fe.peer = DEALER_NODE(d.dealer), fe.value = d.tag, fe.data = bytes_of(NULL, 0);
    fe.count = f->asks_activate(f->self, e->now, i, d, &e->fout);
    emit(e, &fe);
    take_func_out(e);
  }
  for (size_t k = 0; k < r.reqs.n_deal; k++) {
    fe.cls = FOP_DEAL, fe.peer = i, fe.value = r.reqs.deal_tags[k], fe.data = bytes_of(NULL, 0);
    fe.count = f->asks_deal(f->self, e->now, i, r.reqs.deal_tags[k], &e->fout);
    emit(e, &fe);
    take_func_out(e);
  }
  for (size_t k = 0; k < r.reqs.n_reconstruct; k++) {
    struct deal_id d = r.reqs.reconstruct[k];
    fe.cls = FOP_RECONSTRUCT, fe.peer = DEALER_NODE(d.dealer), fe.value = d.tag, fe.data = bytes_of(NULL, 0);
    fe.count = f->asks_reconstruct(f->self, e->now, i, d, &e->fout);
    emit(e, &fe);
    take_func_out(e);
  }
  for (size_t k = 0; k < r.reqs.n_call_eval; k++) {
    struct eval_id ev = r.reqs.call_eval[k];
    fe.cls = FOP_CALL_EVAL, fe.peer = DEALER_NODE(ev.deal.dealer), fe.value = ev.deal.tag, fe.data = ev.data;
    fe.count = f->asks_call_eval(f->self, e->now, i, ev, &e->fout);
    emit(e, &fe);
    take_func_out(e);
  }
  for (size_t k = 0; k < r.reqs.n_crh; k++) {
    fe.cls = FOP_CRH_EVAL, fe.peer = -1, fe.value = r.reqs.crh_eval[k], fe.data = bytes_of(NULL, 0);
    fe.count = f->crh_call_eval(f->self, e->now, i, r.reqs.crh_eval[k], &e->fout);
    emit(e, &fe);
    take_func_out(e);
  }
#undef DEALER_NODE

  if (r.committed) {
    struct event ce = event_make(EV_COMMITTED, i);
    ce.id = step, ce.size = (sim_bytes)r.value.len, ce.value = r.value;
    emit(e, &ce);
    struct event re = event_make(EV_RETURNED, i);
    re.id = step;
    emit(e, &re);
    if (!is_faulty(e, i)) e->honest_returned++;
  }
  step_result_free(&r);
  /* the node's own next item first, then the nodes that received callbacks */
  if (node_inbox_len(nd) > 0) begin_step(e, i);
  run_kicks(e);
}

/* A datagram enters the receiver's inbox, or is handed to the functionality servers. */
static void deliver(struct engine *e, struct envelope *env) {
  struct node *nd = e->nodes[env->dst];
  struct event ev = event_make(node_crashed(nd) ? EV_DROPPED : EV_DELIVERED, env->dst);
  ev.peer = env->src, ev.cls = env->cls, ev.id = env->id, ev.size = env->wire, ev.t0 = env->sent_at;
  if (node_crashed(nd)) {
    emit(e, &ev);
  } else if (env->cls == DG_PROTOCOL) {
    struct inbox_item it = {.kind = ITEM_MSG, .from = env->src, .id = env->id, .since = e->now, .bytes = blob_ref(env->payload)};
    node_enqueue(nd, &it);
    ev.count = (int32_t)node_inbox_len(nd);
    emit(e, &ev);
    if (node_idle(nd)) begin_step(e, env->dst);
  } else {
    ev.count = (int32_t)node_inbox_len(nd);
    emit(e, &ev);
    e->d->func->datagram_arrived(e->d->func->self, e->now, &env->dg, &e->fout);
    take_func_out(e);
    run_kicks(e);
  }
  blob_unref(env->payload);
  free(env);
}

static void free_pending(void *payload, void *ctx) {
  (void)ctx;
  struct ev *ev = payload;
  if ((ev->type == E_ARRIVE || ev->type == E_DELIVER) && ev->env) {
    blob_unref(ev->env->payload);
    free(ev->env);
  }
}

struct result_run engine_run(const struct engine_deps *d, int run_id, const uint64_t *seeds, int n, int f,
                             const struct engine_limits *lim) {
  int64_t wall0 = wall_ns();
  struct engine e = {.d = d, .lim = lim, .n = n};
  struct result_run run;
  result_run_init(&run, run_id, seeds, n, f, 0, 0);
  size_t nn = (size_t)(n > 0 ? n : 1);
  e.heap = heap_create(sizeof(struct ev));
  e.nodes = xcalloc(nn, sizeof *e.nodes);
  e.step_of = xcalloc(nn, sizeof *e.step_of);
  e.cost_of = xcalloc(nn, sizeof *e.cost_of);
  e.kind_of = xcalloc(nn, sizeof *e.kind_of);
  e.kicked = xcalloc(nn, sizeof *e.kicked);
  func_out_init(&e.fout);
  rng_seed(&e.protocol_rng, seeds ? seeds[STREAM_PROTOCOL] : 0);
  if (d->clock) *d->clock = 0;
  for (sim_node i = 0; i < n; i++) {
    e.nodes[i] = node_create(i);
    if (!is_faulty(&e, i)) e.n_honest++;
  }

  /* nodes that never start; the others get their initial state */
  for (size_t k = 0; k < d->n_crashes; k++) {
    sim_node i = d->crashes[k].node;
    if (i < 0 || i >= n) continue;
    if (d->crashes[k].at <= 0) {
      if (!node_crashed(e.nodes[i])) {
        node_crash(e.nodes[i], NULL);
        struct event ev = event_make(EV_CRASHED, i);
        emit(&e, &ev);
      }
    } else {
      struct ev ev = {.type = E_CRASH, .node = i};
      heap_push(e.heap, d->crashes[k].at, &ev);
    }
  }
  for (sim_node i = 0; i < n; i++)
    if (!node_crashed(e.nodes[i])) d->protocol->node_init(d->protocol->self, i);

  /* inputs */
  e.n_inputs = d->workload->initial(d->workload->self, &e.inputs);
  e.input_values = xcalloc(e.n_inputs ? e.n_inputs : 1, sizeof *e.input_values);
  for (size_t k = 0; k < e.n_inputs; k++) {
    const struct input_event *in = &e.inputs[k];
    if (in->node < 0 || in->node >= n) continue;
    e.input_values[k] = blob_new(in->value);
    struct event ev = event_make(EV_ASSIGNED, in->node);
    ev.peer = in->source, ev.cls = in->kind, ev.size = (sim_bytes)in->value.len, ev.t0 = in->time, ev.value = in->value;
    emit(&e, &ev);
    struct ev hv = {.type = E_INPUT, .index = (uint32_t)k};
    heap_push(e.heap, in->time < 0 ? 0 : in->time, &hv);
  }
  if (lim->poll_period > 0) {
    struct ev tick = {.type = E_TICK};
    heap_push(e.heap, lim->poll_period, &tick);
  }

  const char *reason = NULL;
  int64_t events = 0;
  if (e.n_honest == 0) reason = "done";
  while (!reason) {
    sim_time t;
    struct ev ev;
    if (!heap_peek(e.heap, &t)) {
      reason = "starved";
      break;
    }
    if (t > lim->t_max) {
      reason = "t_max";
      break;
    }
    heap_pop(e.heap, &t, &ev);
    e.now = t;
    if (d->clock) *d->clock = t;
    events++;
    switch (ev.type) {
      case E_INPUT: {
        const struct input_event *in = &e.inputs[ev.index];
        struct node *nd = e.nodes[in->node];
        if (node_crashed(nd)) break;
        struct inbox_item it = {.kind = in->kind == IN_PROPOSE ? ITEM_PROPOSE : ITEM_VALID_VOTE,
                                .from = in->kind == IN_PROPOSE ? -1 : in->source,
                                .since = t,
                                .bytes = blob_ref(e.input_values[ev.index])};
        node_enqueue(nd, &it);
        if (node_idle(nd)) begin_step(&e, in->node);
        break;
      }
      case E_ARRIVE: {
        sim_time in_at = d->network->receive(d->network->self, t, ev.env->dst, ev.env->wire);
        if (in_at <= t) {
          deliver(&e, ev.env);
        } else {
          struct ev dv = {.type = E_DELIVER, .env = ev.env};
          heap_push(e.heap, in_at, &dv);
        }
        break;
      }
      case E_DELIVER: deliver(&e, ev.env); break;
      case E_CPU_DONE: finish_step(&e, ev.node); break;
      case E_TICK:
        for (sim_node i = 0; i < n; i++)
          if (node_idle(e.nodes[i]) && node_inbox_len(e.nodes[i]) == 0) begin_step(&e, i);
        {
          struct ev tick = {.type = E_TICK};
          heap_push(e.heap, t + lim->poll_period, &tick);
        }
        break;
      case E_CRASH:
        if (!node_crashed(e.nodes[ev.node])) {
          node_crash(e.nodes[ev.node], d->protocol);
          struct event ce = event_make(EV_CRASHED, ev.node);
          emit(&e, &ce);
        }
        break;
    }
    if (e.failed) reason = "protocol_failure";
    else if (e.honest_returned >= e.n_honest) reason = "done";
    else if (events >= lim->e_max) reason = "e_max";
  }

  run.completed = !strcmp(reason, "done");
  snprintf(run.reason, sizeof run.reason, "%s", reason);
  if (e.failed) snprintf(run.detail, sizeof run.detail, "%s", e.detail);
  run.t_end = e.now;
  run.events = events;
  observers_finish(d->observers, d->n_observers, &run);
  run.wall = (double)(wall_ns() - wall0) / 1e9;

  heap_each(e.heap, free_pending, NULL);
  heap_destroy(e.heap);
  for (sim_node i = 0; i < n; i++) node_destroy(e.nodes[i]);
  for (size_t k = 0; k < e.n_inputs; k++) blob_unref(e.input_values[k]);
  free(e.input_values);
  free(e.nodes);
  free(e.step_of);
  free(e.cost_of);
  free(e.kind_of);
  free(e.kicked);
  free(e.kick);
  func_out_free(&e.fout);
  return run;
}
