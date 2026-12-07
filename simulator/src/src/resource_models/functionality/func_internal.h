/* Internals of the functionality servers: a map from byte strings to indices, and the two servers. */
#ifndef SIM_FUNC_INTERNAL_H
#define SIM_FUNC_INTERNAL_H

#include "resource_models/functionality/func.h"

/* ---- bmap: byte string -> index 0, 1, 2, ... in insertion order (open addressing) ---- */

struct bmap {
  struct bmap_slot *slots;
  size_t cap, count;
  struct arena keys; /* owns the key bytes */
};

void bmap_init(struct bmap *m);
void bmap_free(struct bmap *m);
/* The index of `key`, or -1. */
int64_t bmap_find(const struct bmap *m, struct bytes key);
/* The index of `key`, inserting it with the next free index if absent; *added tells which. */
int64_t bmap_put(struct bmap *m, struct bytes key, bool *added);

/* ---- ASKS ---- */

struct asks;
struct asks *asks_create(const struct func_params *p, int n, int q, int w, const bool *faulty, uint64_t seed,
                         struct func_stats *stats);
void asks_destroy(struct asks *a);
int asks_activate(struct asks *a, sim_time now, sim_node i, struct deal_id d, struct func_out *out);
int asks_deal(struct asks *a, sim_time now, sim_node i, struct bytes tag, struct func_out *out);
int asks_reconstruct(struct asks *a, sim_time now, sim_node i, struct deal_id d, struct func_out *out);
int asks_call_eval(struct asks *a, sim_time now, sim_node i, struct eval_id e, struct func_out *out);
void asks_datagram_arrived(struct asks *a, sim_time now, const struct datagram *d, struct func_out *out);

/* ---- CRH ---- */

struct crh;
struct crh *crh_create(int n, struct func_stats *stats);
void crh_destroy(struct crh *c);
int crh_call_eval(struct crh *c, sim_time now, sim_node i, struct bytes str, struct func_out *out);

#endif
