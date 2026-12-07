/* Hash-chain observer (docs/architecture.md 3.6, P2): an MD5 digest over the delivered, polled,
 * committed, returned and crashed events of an execution, in order. The same (config, seed) must give
 * the same digest: it is the witness of determinism.
 *
 * One text line per event enters the digest (numbers in decimal unless stated):
 *   delivered  D<now>|<node>|<peer>|<cls>|<size>|<id>
 *   polled     P<now>|<node>|<cls>|<count>|<count2>|<num, 16 hex digits>|<flag, 0 or 1>
 *   committed  C<now>|<node>|<size>|<FNV-1a of the value, 16 hex digits>
 *   returned   R<now>|<node>
 *   crashed    X<now>|<node>
 * Each line ends with a newline. The lines are fed to MD5 as they come; nothing is buffered.
 *
 * Field of the record written by finish, and by no other observer: trace_hash. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

#include "common/hash.h"
#include "common/util.h"
#include "observers/observers.h"

struct hashchain {
  struct md5 md5;
};

static void hashchain_on(void *self, sim_time now, const struct event *e) {
  struct hashchain *h = self;
  char line[192];
  int len;
  switch (e->kind) {
    case EV_DELIVERED:
      len = snprintf(line, sizeof line, "D%" PRId64 "|%d|%d|%d|%" PRId64 "|%" PRIu64 "\n", (int64_t)now, (int)e->node,
                     (int)e->peer, e->cls, (int64_t)e->size, e->id);
      break;
    case EV_POLLED:
      len = snprintf(line, sizeof line, "P%" PRId64 "|%d|%d|%d|%d|%016" PRIx64 "|%d\n", (int64_t)now, (int)e->node, e->cls,
                     (int)e->count, (int)e->count2, e->num, e->flag ? 1 : 0);
      break;
    case EV_COMMITTED:
      len = snprintf(line, sizeof line, "C%" PRId64 "|%d|%" PRId64 "|%016" PRIx64 "\n", (int64_t)now, (int)e->node,
                     (int64_t)e->size, bytes_fnv(BYTES_FNV_INIT, e->value.ptr, e->value.len));
      break;
    case EV_RETURNED:
      len = snprintf(line, sizeof line, "R%" PRId64 "|%d\n", (int64_t)now, (int)e->node);
      break;
    case EV_CRASHED:
      len = snprintf(line, sizeof line, "X%" PRId64 "|%d\n", (int64_t)now, (int)e->node);
      break;
    default:
      return;
  }
  if (len > 0) md5_update(&h->md5, line, (size_t)len < sizeof line ? (size_t)len : sizeof line - 1);
}

static void hashchain_finish(void *self, struct result_run *run) {
  const struct hashchain *h = self;
  struct md5 copy = h->md5; /* the chain itself stays open: finish may be called again */
  uint8_t digest[16];
  md5_final(&copy, digest);
  hash_hex(digest, sizeof digest, run->trace_hash);
}

static void hashchain_destroy(void *self) { free(self); }

struct observer obs_hashchain_create(void) {
  struct hashchain *h = xcalloc(1, sizeof *h);
  md5_init(&h->md5);
  struct observer o = {h, hashchain_on, hashchain_finish, hashchain_destroy};
  return o;
}
