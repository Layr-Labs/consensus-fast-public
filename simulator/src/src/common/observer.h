/* The OBSERVER signature and the semantic events the engine broadcasts (docs/architecture.md 3.6, P5).
 *
 * The engine advances time and executes actions; it measures nothing. Every measurement is taken by an
 * observer from the events below. Observers are read-only: adding or removing one never changes an
 * execution. At the end each observer writes its results into the execution record.
 *
 * Fields of `struct event` by kind ("-" = unused, left zero; peer is -1 when unused):
 *
 * kind               emitted                      node      peer      cls          id        size        t0
 * EV_ASSIGNED        before the run, per input    receiver  source    input_kind   -         value len   scheduled time
 * EV_PROPOSED        step begin, propose ran      node      -         -            step id   value len   -
 * EV_VALID_VOTE      step begin, vote handler ran node      source    -            step id   value len   -
 * EV_EMITTED         step end, per payload        sender    -         -            msg id    payload len -
 * EV_SENT            per datagram put on the net  src       dst       dg class     msg id    wire bytes  arrival at dst's link
 * EV_SELF_DELIVERED  payload into own inbox       node      node      DG_PROTOCOL  msg id    payload len -
 * EV_DELIVERED       datagram entered the inbox   dst       src       dg class     msg id    wire bytes  time it was sent
 * EV_DROPPED         datagram reached a crashed   dst       src       dg class     msg id    wire bytes  time it was sent
 *                    node
 * EV_CPU_BEGIN       step begin                   node      sender/-1 step_kind    step id   -           cost of the step
 * EV_CPU_DONE        step end                     node      -         step_kind    step id   -           cost of the step
 * EV_POLLED          step begin, poll cycle ran   node      -         step_kind    step id   -           -
 * EV_FUNC_REQUEST    step end, per request        node      dealer/-1 func_op      step id   -           -
 * EV_FUNC_REVEAL     a callback became due        node      dealer/-1 cb_kind      cb id     -           -
 * EV_FUNC_DELIVERED  step begin, callback ran     node      dealer/-1 cb_kind      cb id     -           time it became due
 * EV_COMMITTED       step end, first tryReturn    node      -         -            step id   value len   -
 *                    = some
 * EV_RETURNED        step end, markReturned ran   node      -         -            step id   -           -
 * EV_CRASHED         the node crashed             node      -         -            -         -           -
 *
 * Further fields:
 *   value   EV_ASSIGNED, EV_PROPOSED, EV_VALID_VOTE, EV_COMMITTED: the consensus value.
 *           EV_EMITTED: the payload. EV_FUNC_*: the tag of the deal, or the string of a CRH request.
 *   data    EV_FUNC_* for evaluations: the data of the evaluation.
 *   num     EV_FUNC_REVEAL, EV_FUNC_DELIVERED for evaluations: the value. EV_POLLED: fingerprint of
 *           the outputs of the step. EV_CPU_BEGIN: host time of the handlers in ns.
 *   count   EV_CPU_BEGIN, EV_CPU_DONE, EV_POLLED: payloads of the step. EV_DELIVERED,
 *           EV_SELF_DELIVERED: inbox length after the delivery. EV_FUNC_REQUEST: enum func_verdict.
 *   count2  EV_CPU_BEGIN, EV_POLLED: functionality requests of the step.
 *   prims   EV_CPU_BEGIN: functionality requests by kind.
 *   flag    EV_EMITTED: the adversary restricted the destinations. EV_POLLED: bare timer poll.
 *
 * "msg id" is one number per payload, shared by the datagrams of its broadcast; a functionality
 * datagram has its own. "step id" numbers the steps of the execution, "cb id" the callbacks.
 * The byte strings of an event are valid only during the call of `on`.
 *
 * Order at the start of an execution, all at time 0: first the EV_CRASHED of the nodes that never
 * start (crash time 0), then one EV_ASSIGNED per input of the workload, in the workload's order. The
 * inputs assigned to a node that never starts are announced too: an assignment is a fact about the
 * workload, not an action of the node. EV_ASSIGNED is the only event that can follow the EV_CRASHED
 * of its node. */
#ifndef SIM_COMMON_OBSERVER_H
#define SIM_COMMON_OBSERVER_H

#include "bytes.h"
#include "protocol.h"
#include "sigs.h"
#include "units.h"

struct result_run;

enum event_kind {
  EV_ASSIGNED,
  EV_PROPOSED,
  EV_VALID_VOTE,
  EV_EMITTED,
  EV_SENT,
  EV_SELF_DELIVERED,
  EV_DELIVERED,
  EV_DROPPED,
  EV_CPU_BEGIN,
  EV_CPU_DONE,
  EV_POLLED,
  EV_FUNC_REQUEST,
  EV_FUNC_REVEAL,
  EV_FUNC_DELIVERED,
  EV_COMMITTED,
  EV_RETURNED,
  EV_CRASHED,
  EV_KINDS
};

/* "assigned", "proposed", "valid_vote", "emitted", "sent", "self_delivered", "delivered", "dropped",
 * "cpu_begin", "cpu_done", "polled", "func_request", "func_reveal", "func_delivered", "committed",
 * "returned", "crashed" */
extern const char *const event_kind_names[EV_KINDS];

struct event {
  enum event_kind kind;
  sim_node node;
  sim_node peer;
  int cls;
  uint64_t id;
  sim_bytes size;
  sim_time t0;
  struct bytes value;
  struct bytes data;
  uint64_t num;
  int32_t count;
  int32_t count2;
  const struct prim_calls *prims;
  bool flag;
};

/* An event of the given kind about `node` with every other field unused. */
static inline struct event event_make(enum event_kind kind, sim_node node) {
  struct event e = {0};
  e.kind = kind;
  e.node = node;
  e.peer = -1;
  return e;
}

struct observer {
  void *self;
  /* One event at simulated time `now`. Events come in non-decreasing time order. */
  void (*on)(void *self, sim_time now, const struct event *e);
  /* The execution ended: write this observer's results into the record. May be NULL. */
  void (*finish)(void *self, struct result_run *run);
  void (*destroy)(void *self);
};

static inline void observers_emit(const struct observer *obs, size_t n, sim_time now, const struct event *e) {
  for (size_t i = 0; i < n; i++) obs[i].on(obs[i].self, now, e);
}

static inline void observers_finish(const struct observer *obs, size_t n, struct result_run *run) {
  for (size_t i = 0; i < n; i++)
    if (obs[i].finish) obs[i].finish(obs[i].self, run);
}

static inline void observers_destroy(struct observer *obs, size_t n) {
  for (size_t i = 0; i < n; i++)
    if (obs[i].destroy) obs[i].destroy(obs[i].self);
}

#endif
