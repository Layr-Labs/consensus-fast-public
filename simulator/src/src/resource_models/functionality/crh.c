/* The hash server: crhCallEval(i, str) is answered at once with the SHA-256 of str.
 *
 * The specification lets the adversary choose fresh digests freely as long as no collision appears; a
 * fixed collision-resistant function is one such choice, and it makes the oracle the same in every
 * execution. A node gets one callback per string: a repeated request changes nothing. */
#include <stdlib.h>
#include <string.h>

#include "common/hash.h"
#include "common/util.h"
#include "resource_models/functionality/func_internal.h"

struct crh {
  int n;
  struct bmap seen; /* (node, digest of the string) of every request answered */
  struct func_stats *stats;
};

struct crh *crh_create(int n, struct func_stats *stats) {
  struct crh *c = xcalloc(1, sizeof *c);
  c->n = n;
  c->stats = stats;
  bmap_init(&c->seen);
  return c;
}

void crh_destroy(struct crh *c) {
  if (!c) return;
  bmap_free(&c->seen);
  free(c);
}

int crh_call_eval(struct crh *c, sim_time now, sim_node i, struct bytes str, struct func_out *out) {
  (void)now;
  struct callback cb = {.kind = CB_CRH, .node = i, .str = str};
  sha256(str.ptr, str.len, cb.digest);
  uint8_t key[36];
  for (int k = 0; k < 4; k++) key[k] = (uint8_t)((uint32_t)i >> (8 * k));
  memcpy(key + 4, cb.digest, 32);
  bool added;
  bmap_put(&c->seen, bytes_of(key, sizeof key), &added);
  if (!added) {
    c->stats->repeated++;
    return FUNC_REPEATED;
  }
  c->stats->crh_calls++;
  func_out_add_cb(out, &cb);
  return FUNC_ACCEPTED;
}
