/* Signatures of the models the engine is written against (docs/architecture.md 2.3, P3).
 *
 * A signature is a struct of function pointers plus an opaque `self`: one model already instantiated
 * with its params and its seed for one execution. The engine never sees a model's parameters, its
 * random stream or its implementation. Every signature has a `destroy` that releases `self`.
 *
 *   NETWORK   src/resource_models/network        SIZE      src/resource_models/size
 *   COMPUTE   src/resource_models/compute        FUNC      src/resource_models/functionality
 *   WORKLOAD  src/scenario_layer/workload        SCENARIO  src/scenario_layer/scenario
 *
 * The PROTOCOL signature is in protocol.h and the OBSERVER signature in observer.h. */
#ifndef SIM_COMMON_SIGS_H
#define SIM_COMMON_SIGS_H

#include "bytes.h"
#include "protocol.h"
#include "units.h"

/* ---- NETWORK (3.4.1) ---- */

struct network {
  void *self;
  /* Time at which a datagram of `bytes` bytes sent at `now` from src reaches dst's link: queueing at
   * the sender, transmission, propagation. Calls for one sender come with non-decreasing `now`. */
  sim_time (*send)(void *self, sim_time now, sim_node src, sim_node dst, sim_bytes bytes);
  /* Time at which a datagram that reached dst's link at `arrive` enters dst's inbox: queueing at the
   * receiver, transmission. Calls for one receiver come with non-decreasing `arrive`. */
  sim_time (*receive)(void *self, sim_time arrive, sim_node dst, sim_bytes bytes);
  /* The bytes the last `send` put on the wire: the datagram, and the header of a packet when the
   * datagram started one. The engine hands this number to `receive`. May be NULL: the datagram's bytes. */
  sim_bytes (*charged)(void *self);
  void (*destroy)(void *self);
};

/* ---- SIZE (3.4.2) ---- */

enum datagram_class { DG_PROTOCOL, DG_ASKS_SHARE, DG_ASKS_RECON, DG_CLASSES };
/* "protocol", "asks_share", "asks_recon" */
extern const char *const datagram_class_names[DG_CLASSES];

struct size {
  void *self;
  /* Bytes on the wire of one datagram of the class with `payload_len` payload bytes. */
  sim_bytes (*bytes)(void *self, enum datagram_class cls, sim_bytes payload_len);
  void (*destroy)(void *self);
};

/* ---- COMPUTE (3.4.3) ---- */

struct compute {
  void *self;
  /* Processing time of one step of the given kind that made the functionality calls `prims` (NULL
   * means none) and released `outs` payloads. `measured_ns` is the host time of the handlers, used
   * only by the `measured` diagnostic model. The engine divides the result by the node's speed
   * factor. */
  sim_time (*cost)(void *self, enum step_kind kind, const struct prim_calls *prims, int outs, int64_t measured_ns);
  void (*destroy)(void *self);
};

/* ---- FUNC: the functionality servers, ASKS and CRH (3.4.4) ---- */

enum cb_kind { CB_DEAL, CB_EVAL, CB_CRH, CB_KINDS };
/* "deal", "eval", "crh" */
extern const char *const cb_kind_names[CB_KINDS];

/* A callback the engine must put into a node's inbox: the result of a functionality operation. */
struct callback {
  enum cb_kind kind;
  sim_node node;       /* the node whose handler runs */
  struct deal_id deal; /* CB_DEAL: the deal the node learns; CB_EVAL: the deal of the evaluation */
  struct bytes data;   /* CB_EVAL */
  uint64_t value;      /* CB_EVAL: H(secret || data), below asks_int_max */
  struct bytes str;    /* CB_CRH */
  uint8_t digest[32];  /* CB_CRH */
};

/* A datagram of a functionality's own communication. The engine sends it through the network model
 * like a protocol datagram and hands it back with `datagram_arrived` when it enters dst's inbox. */
struct datagram {
  enum datagram_class cls; /* DG_ASKS_SHARE or DG_ASKS_RECON */
  sim_node src, dst;
  sim_bytes payload_len;
  uint64_t ref; /* the server's own reference; opaque to the engine */
  uint32_t aux; /* idem */
};

/* What a server call hands to the engine. The engine owns it between calls: it resets it before a
 * call and consumes it after. Byte strings of the callbacks live in `mem`. */
struct func_out {
  struct callback *cbs;
  size_t n_cbs, cap_cbs;
  struct datagram *dgs;
  size_t n_dgs, cap_dgs;
  struct arena mem;
};

void func_out_init(struct func_out *o);
/* Empties the lists and releases the bytes, keeping the list capacity. */
void func_out_reset(struct func_out *o);
void func_out_free(struct func_out *o);
/* Appends a copy of cb; its byte strings are copied into o->mem. */
void func_out_add_cb(struct func_out *o, const struct callback *cb);
void func_out_add_dg(struct func_out *o, const struct datagram *dg);

enum func_op { FOP_ACTIVATE, FOP_DEAL, FOP_RECONSTRUCT, FOP_CALL_EVAL, FOP_CRH_EVAL, FOP_COUNT };
/* "activate", "deal", "reconstruct", "call_eval", "crh_eval" */
extern const char *const func_op_names[FOP_COUNT];

/* The verdict of a request, as the specification's batched requests treat it. */
enum func_verdict {
  FUNC_DROPPED = 0,  /* its precondition does not hold; nothing happens (AsksState.dealAll etc.) */
  FUNC_ACCEPTED = 1, /* recorded */
  FUNC_REPEATED = 2  /* the same request was recorded before; nothing new happens */
};

struct func_servers {
  void *self;
  /* Requests issued by the step of node i that ended at `now`. Each returns an enum func_verdict and
   * may add callbacks that are due immediately and datagrams to send. */
  int (*asks_activate)(void *self, sim_time now, sim_node i, struct deal_id d, struct func_out *out);
  int (*asks_deal)(void *self, sim_time now, sim_node i, struct bytes tag, struct func_out *out);
  int (*asks_reconstruct)(void *self, sim_time now, sim_node i, struct deal_id d, struct func_out *out);
  int (*asks_call_eval)(void *self, sim_time now, sim_node i, struct eval_id e, struct func_out *out);
  int (*crh_call_eval)(void *self, sim_time now, sim_node i, struct bytes str, struct func_out *out);
  /* A functionality datagram entered the inbox of d->dst at `now`. May add callbacks (a deal learned,
   * evaluations revealed) and further datagrams (the next round of a sharing). */
  void (*datagram_arrived)(void *self, sim_time now, const struct datagram *d, struct func_out *out);
  void (*destroy)(void *self);
};

/* ---- WORKLOAD (3.5.1) ---- */

enum input_kind { IN_PROPOSE, IN_VALID_VOTE, IN_KINDS };
/* "propose", "valid_vote" */
extern const char *const input_kind_names[IN_KINDS];

struct input_event {
  sim_time time;
  sim_node node;        /* the node that receives the input */
  enum input_kind kind;
  sim_node source;      /* the node whose input `value` is (== node for IN_PROPOSE); of a private vote, its owner */
  struct bytes value;   /* owned by the workload */
};

struct workload {
  void *self;
  /* All inputs of the execution, sorted by time; inputs with equal times are in the order in which
   * they must enter the inboxes. The array is owned by the workload. Returns its length. */
  size_t (*initial)(void *self, const struct input_event **out);
  void (*destroy)(void *self);
};

/* The value the `distinct` input rule gives to node `id`: `len` bytes, the first four holding id in
 * big-endian order and every other byte being id mod 256 (for len < 4, the low bytes of id). The
 * workload uses it for inputs, the adversary for the second input of a split-brain node. */
void sim_distinct_value(uint64_t id, uint8_t *buf, size_t len);

/* ---- SCENARIO (3.5.2) ---- */

struct scenario {
  void *self;
  /* CPU speed factor of a node at `now` (1.0 = nominal; a step's cost is divided by it). */
  double (*speed)(void *self, sim_time now, sim_node node);
  /* Actual arrival time at dst's link of the datagram number `seq` (a global send counter) sent at
   * `now`, given the eligible time the network model computed. Never earlier than `eligible`. */
  sim_time (*schedule)(void *self, sim_time now, sim_node src, sim_node dst, uint64_t seq, sim_time eligible);
  void (*destroy)(void *self);
};

/* ---- what the adversary hands to the engine besides the wrapped protocol (3.3, 3.7) ---- */

/* A node stops at `at`: no more steps, deliveries to it are dropped. at == 0 means it never starts. */
struct crash_event {
  sim_node node;
  sim_time at;
};

#endif
