/* The PROTOCOL signature: what the engine sees of a protocol (docs/architecture.md 3.2.4).
 *
 * The protocol driver (src/protocol_layer/driver) produces a `struct protocol` for an extracted C
 * package; the adversary (src/adversary) wraps one and returns one. The engine, the node runtime and
 * the tests are written against this header only and never see a Lean object.
 *
 * A node is driven in steps. A step is one handler call (an input, a delivered message or a
 * functionality callback) followed by one poll cycle, or a bare poll cycle. Every call returns a
 * `struct step_result`: what the node wants to send, what it asks of the functionality servers, and
 * whether it committed. The caller owns the result and releases it with step_result_free. */
#ifndef SIM_COMMON_PROTOCOL_H
#define SIM_COMMON_PROTOCOL_H

#include "bytes.h"
#include "units.h"

/* A deal of the secret-sharing functionality: its dealer and an arbitrary tag. The dealer is a node
 * id as the protocol wrote it; values that are not a participant never match a deal. */
struct deal_id {
  uint64_t dealer;
  struct bytes tag;
};

/* A hash evaluation H(secret of `deal` || data). */
struct eval_id {
  struct deal_id deal;
  struct bytes data;
};

/* Functionality calls, counted per step for the compute model (key `c_prim`). */
enum prim { PRIM_HASH, PRIM_ASKS_EVAL, PRIM_ASKS_SHARE, PRIM_ASKS_RECON, PRIM_ASKS_ACTIVATE, PRIM_COUNT };
/* "hash", "asks_eval", "asks_share", "asks_recon", "asks_activate" */
extern const char *const prim_names[PRIM_COUNT];

struct prim_calls {
  int32_t n[PRIM_COUNT];
};

/* What one step asked of the functionality servers, in the order of the poll cycle. */
struct func_requests {
  struct deal_id *activate;
  size_t n_activate;
  struct bytes *deal_tags;
  size_t n_deal;
  struct deal_id *reconstruct;
  size_t n_reconstruct;
  struct eval_id *call_eval;
  size_t n_call_eval;
  struct bytes *crh_eval;
  size_t n_crh;
};

/* One payload to broadcast. `allow` is NULL for an honest node: the payload goes to every node. The
 * adversary sets it for a faulty node: allow[dst] != 0 for the nodes that may receive the payload
 * (an array of n bytes; the sender's own entry decides the self-delivery). */
struct out_payload {
  struct bytes data;
  const uint8_t *allow;
};

/* The kind of a step, for the compute model and the traces. */
enum step_kind { STEP_INPUT, STEP_MSG, STEP_CALLBACK, STEP_POLL, STEP_KINDS };
/* "input", "msg", "callback", "poll" */
extern const char *const step_kind_names[STEP_KINDS];

struct step_result {
  struct out_payload *payloads; /* in the order `send` returned them */
  size_t n_payloads;
  struct func_requests reqs;
  bool committed;      /* tryReturn gave `some value` for the first time in this step */
  struct bytes value;  /* the committed value */
  struct prim_calls prims; /* functionality requests made, by kind */
  int32_t abi_calls;   /* calls into the compiled protocol */
  int64_t measured_ns; /* host time spent in them (diagnostics only) */
  bool failed;         /* protocol failure: the execution must end (contract 7) */
  char fail_reason[200];
  /* private: capacities and the arena that owns every array and byte string above */
  size_t cap_payloads, cap_activate, cap_deal, cap_reconstruct, cap_call_eval, cap_crh;
  struct arena mem;
};

/* An empty result. */
void step_result_init(struct step_result *r);
void step_result_free(struct step_result *r);

/* Builders. Every byte string is copied into the result; `allow`, when not NULL, is an array of
 * `n_nodes` bytes and is copied too. */
void step_result_add_payload(struct step_result *r, struct bytes data, const uint8_t *allow, size_t n_nodes);
void step_result_add_activate(struct step_result *r, struct deal_id d);
void step_result_add_deal(struct step_result *r, struct bytes tag);
void step_result_add_reconstruct(struct step_result *r, struct deal_id d);
void step_result_add_call_eval(struct step_result *r, struct eval_id e);
void step_result_add_crh(struct step_result *r, struct bytes str);
void step_result_set_committed(struct step_result *r, struct bytes value);
/* Marks the result as a protocol failure with a printf-style reason (the first reason is kept). */
void step_result_fail(struct step_result *r, const char *fmt, ...) __attribute__((format(printf, 2, 3)));

/* Appends `from` to `into`: payloads and requests are concatenated in order, the counters are added,
 * the first commit and the first failure are kept. `from` is released. */
void step_result_absorb(struct step_result *into, struct step_result *from);

/* A fingerprint of the outputs (payload bytes and requests, in order), for the trace hash. */
uint64_t step_result_fingerprint(const struct step_result *r);

struct protocol {
  void *self; /* session and per-node states */
  /* Create the state of node i (once per node, before any other call for that node). */
  void (*node_init)(void *self, sim_node i);
  /* Handlers. None of them runs the poll cycle; the node runtime calls `poll` right after. Their
   * results carry only the counters and a possible failure. */
  struct step_result (*propose)(void *self, sim_node i, struct bytes value);
  struct step_result (*add_valid_vote)(void *self, sim_node i, struct bytes value);
  struct step_result (*deliver)(void *self, sim_node i, sim_node sender, struct bytes payload);
  struct step_result (*asks_deliv_deal)(void *self, sim_node i, struct deal_id d);
  struct step_result (*asks_deliv_eval)(void *self, sim_node i, struct eval_id e, uint64_t value);
  struct step_result (*crh_deliv_eval)(void *self, sim_node i, struct bytes str, const uint8_t digest[32]);
  /* One poll cycle: localStep sampled with `rand`, send, the five functionality requests, tryReturn
   * and, on the first `some`, markReturned. */
  struct step_result (*poll)(void *self, sim_node i, uint64_t rand);
  /* The nodes that datagrams sent by the functionality servers on behalf of node `src` may reach:
   * NULL for every node, else an array of n bytes. NULL for an honest node. May be NULL itself. */
  const uint8_t *(*func_allow)(void *self, sim_node src);
  /* Release the state of node i (it crashed). May be NULL. */
  void (*node_drop)(void *self, sim_node i);
  /* Release everything. */
  void (*destroy)(void *self);
};

#endif
