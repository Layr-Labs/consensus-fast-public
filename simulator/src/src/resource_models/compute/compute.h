/* Computation model (docs/architecture.md 3.4.3): the processing time of one step, charged on the
 * node's single processing queue.
 *
 *   zero      free computation
 *   table     base(kind) + sum over primitives of c_prim[p] * calls[p] + c_out * payloads,
 *             where base is c_msg for a delivered message or an input, and c_poll for a functionality
 *             callback or a bare poll
 *   measured  the host time of the handlers (diagnostics only, not deterministic)
 *
 * The model knows nothing about nodes: the engine divides the cost by the node's speed factor. */
#ifndef SIM_COMPUTE_H
#define SIM_COMPUTE_H

#include "common/sigs.h"

enum compute_model { COMPUTE_ZERO, COMPUTE_TABLE, COMPUTE_MEASURED };

struct compute_params {
  enum compute_model model;
  sim_time c_msg;  /* per step that handles a message or an input */
  sim_time c_poll; /* per step that handles a functionality callback, and per bare poll */
  sim_time c_out;  /* per payload released by the step */
  sim_time c_prim[PRIM_COUNT]; /* per functionality request made in the step, by kind */
};

struct compute compute_create(const struct compute_params *p);

#endif
