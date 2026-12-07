/* Message size model: bytes on the wire = header + payload length (see size.h). */
#include "resource_models/size/size.h"

#include <assert.h>
#include <stdlib.h>

#include "common/util.h"

struct size_model {
  struct size_params p;
};

static sim_bytes size_bytes(void *self, enum datagram_class cls, sim_bytes payload_len) {
  const struct size_model *m = self;
  assert((int)cls >= 0 && cls < DG_CLASSES);
  assert(payload_len >= 0);
  (void)cls; /* every class pays the same header */
  return m->p.header + payload_len;
}

static void size_destroy(void *self) { free(self); }

struct size size_create(const struct size_params *p) {
  assert(p && p->header >= 0);
  struct size_model *m = xcalloc(1, sizeof *m);
  m->p = *p;
  struct size s = {.self = m, .bytes = size_bytes, .destroy = size_destroy};
  return s;
}
