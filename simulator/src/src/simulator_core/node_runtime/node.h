/* Node runtime (docs/architecture.md 3.7.2): one record per node. It holds the inbox, the single
 * processing queue (one step at a time) and the outputs of the step in progress.
 *
 * The inbox is two FIFOs: functionality callbacks, which are always taken first, and then network
 * messages and inputs in arrival order. A step takes the head of the inbox, runs its handler and one
 * poll cycle through the PROTOCOL signature, and holds the result until the engine says that the
 * processing time has elapsed; only then are the outputs released (a single-threaded node). A step
 * with nothing to take is a bare poll cycle, used by the periodic timer.
 *
 * The runtime knows no model: the engine prices a step and schedules its end. Whether a node is honest
 * or faulty is invisible here too: faulty behaviour is inside the protocol it is given. */
#ifndef SIM_NODE_H
#define SIM_NODE_H

#include "common/bytes.h"
#include "common/protocol.h"
#include "common/sigs.h"

enum item_kind { ITEM_PROPOSE, ITEM_VALID_VOTE, ITEM_MSG, ITEM_CALLBACK };

/* One entry of an inbox. The blobs are owned by the item (one reference each). */
struct inbox_item {
  enum item_kind kind;
  sim_node from;      /* ITEM_MSG: the sender; ITEM_VALID_VOTE: whose input the value is; else -1 */
  uint64_t id;        /* ITEM_MSG: msg id; ITEM_CALLBACK: cb id; else 0 */
  sim_time since;     /* when it entered the inbox */
  struct blob *bytes; /* ITEM_MSG: the payload; ITEM_PROPOSE, ITEM_VALID_VOTE: the value;
                         ITEM_CALLBACK: the tag of the deal (CB_DEAL, CB_EVAL) or the string (CB_CRH) */
  /* ITEM_CALLBACK only */
  enum cb_kind cb;
  uint64_t dealer;
  struct blob *data;  /* CB_EVAL: the data of the evaluation */
  uint64_t value;     /* CB_EVAL */
  uint8_t digest[32]; /* CB_CRH */
};

/* Drops the references an item holds. */
void inbox_item_release(struct inbox_item *it);

struct node;

struct node *node_create(sim_node id);
/* Releases the node, its inbox and a held result. The protocol state is not the runtime's. */
void node_destroy(struct node *nd);

sim_node node_id(const struct node *nd);
/* Appends an item (callbacks to the callback FIFO, everything else to the message FIFO) and takes
 * over its references. Items for a crashed node are released at once. */
void node_enqueue(struct node *nd, const struct inbox_item *it);
/* Items waiting. */
size_t node_inbox_len(const struct node *nd);
/* No step in progress and not crashed. */
bool node_idle(const struct node *nd);
bool node_crashed(const struct node *nd);
/* The node has committed (tryReturn gave a value in a step that ended). */
bool node_returned(const struct node *nd);

/* What a step did when it began; valid until the step is finished. */
struct node_step {
  enum step_kind kind;
  bool timer;             /* a bare poll: no item was taken */
  struct inbox_item item; /* the item taken (its references stay with the runtime); unused for a timer step */
  const struct step_result *result; /* handler and poll cycle merged; held by the runtime */
};

/* Begins a step: takes the inbox head (or nothing, for a bare poll when the inbox is empty), calls
 * its handler and then `poll` with `rand`. Returns false, and does nothing, if the node is busy or
 * crashed. The result is held until node_finish_step. */
bool node_begin_step(struct node *nd, struct protocol *p, uint64_t rand, struct node_step *out);
/* The step's processing time elapsed: hands the result over (the caller releases it) and frees the
 * processing queue. Marks the node as returned if the step committed. Returns false if no step is in
 * progress (for instance because the node crashed meanwhile). */
bool node_finish_step(struct node *nd, struct step_result *out);
/* The node stops for good: its inbox and the held result are dropped, its protocol state is released
 * through p->node_drop (p may be NULL). */
void node_crash(struct node *nd, struct protocol *p);

#endif
