/* Functionality servers (docs/architecture.md 3.4.4): the two ideal functionalities of the
 * specification, secret sharing (ASKS, AsyncLean/Specs/SecretSharing.lean) and the collision-resistant
 * hash (CRH, AsyncLean/Specs/CRH.lean), with timing. They hold the hidden state, decide when a result
 * exists and hand callbacks to the engine. Their communication is datagrams that the engine sends
 * through the network model, so it pays bandwidth like protocol traffic.
 *
 * See README.md of this directory for the rules, one per operation. */
#ifndef SIM_FUNC_H
#define SIM_FUNC_H

#include "common/sigs.h"

struct func_params {
  uint64_t asks_int_max;     /* hash values are uniform in [0, asks_int_max); at least 1 */
  sim_bytes asks_share_bytes; /* payload of one datagram of a sharing round */
  int asks_deal_rounds;       /* broadcast rounds of a sharing: dealer, then echo, ready, ...; at least 1 */
  sim_bytes asks_recon_bytes; /* payload of one reconstruction datagram */
};

/* An instance for one execution: n participants, quorums of q nodes (a sharing round completes at a
 * node when it has that round's datagram from q nodes), reconstruction quorums of w nodes. `faulty`
 * has n flags (NULL = none): a reconstruction request is effective once its datagram reached every
 * non-faulty node. `seed` is the seed of the functionality stream. */
struct func_servers func_create(const struct func_params *p, int n, int q, int w, const bool *faulty, uint64_t seed);

/* Introspection for tests and for the fairness monitor's cross-check. */
struct func_stats {
  int64_t activations, deals, deals_learned, reconstructions, effective_reconstructions, reveals, eval_calls,
      eval_delivered, crh_calls, dropped, repeated;
};
void func_get_stats(const struct func_servers *f, struct func_stats *out);

/* The value of H(secret of (dealer, tag) || data) under the functionality seed `seed`, below
 * `asks_int_max`. A pure function: the server uses it at reveal time, tests use it to predict. */
uint64_t func_asks_value(uint64_t seed, uint64_t asks_int_max, uint64_t dealer, struct bytes tag, struct bytes data);

#endif
