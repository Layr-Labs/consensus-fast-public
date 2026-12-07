#include "protocol.h"

#include <stdarg.h>
#include <stdio.h>
#include <string.h>

const char *const prim_names[PRIM_COUNT] = {"hash", "asks_eval", "asks_share", "asks_recon", "asks_activate"};
const char *const step_kind_names[STEP_KINDS] = {"input", "msg", "callback", "poll"};

void step_result_init(struct step_result *r) {
  memset(r, 0, sizeof *r);
  arena_init(&r->mem);
}

void step_result_free(struct step_result *r) {
  arena_free(&r->mem);
  memset(r, 0, sizeof *r);
}

/* Makes room for one more element in an arena-backed array (the old array is left to the arena). */
static void *grow(struct arena *a, void *v, size_t n, size_t *cap, size_t elem) {
  if (n < *cap) return v;
  size_t ncap = *cap ? 2 * *cap : 8;
  void *nv = arena_alloc(a, ncap * elem);
  if (n) memcpy(nv, v, n * elem);
  *cap = ncap;
  return nv;
}

static struct deal_id copy_deal(struct arena *a, struct deal_id d) {
  struct deal_id c = {d.dealer, arena_bytes(a, d.tag)};
  return c;
}

void step_result_add_payload(struct step_result *r, struct bytes data, const uint8_t *allow, size_t n_nodes) {
  r->payloads = grow(&r->mem, r->payloads, r->n_payloads, &r->cap_payloads, sizeof *r->payloads);
  struct out_payload *p = &r->payloads[r->n_payloads++];
  p->data = arena_bytes(&r->mem, data);
  p->allow = allow ? arena_bytes(&r->mem, bytes_of(allow, n_nodes)).ptr : NULL;
}

void step_result_add_activate(struct step_result *r, struct deal_id d) {
  r->reqs.activate = grow(&r->mem, r->reqs.activate, r->reqs.n_activate, &r->cap_activate, sizeof d);
  r->reqs.activate[r->reqs.n_activate++] = copy_deal(&r->mem, d);
  r->prims.n[PRIM_ASKS_ACTIVATE]++;
}

void step_result_add_deal(struct step_result *r, struct bytes tag) {
  r->reqs.deal_tags = grow(&r->mem, r->reqs.deal_tags, r->reqs.n_deal, &r->cap_deal, sizeof tag);
  r->reqs.deal_tags[r->reqs.n_deal++] = arena_bytes(&r->mem, tag);
  r->prims.n[PRIM_ASKS_SHARE]++;
}

void step_result_add_reconstruct(struct step_result *r, struct deal_id d) {
  r->reqs.reconstruct = grow(&r->mem, r->reqs.reconstruct, r->reqs.n_reconstruct, &r->cap_reconstruct, sizeof d);
  r->reqs.reconstruct[r->reqs.n_reconstruct++] = copy_deal(&r->mem, d);
  r->prims.n[PRIM_ASKS_RECON]++;
}

void step_result_add_call_eval(struct step_result *r, struct eval_id e) {
  r->reqs.call_eval = grow(&r->mem, r->reqs.call_eval, r->reqs.n_call_eval, &r->cap_call_eval, sizeof e);
  struct eval_id c = {copy_deal(&r->mem, e.deal), arena_bytes(&r->mem, e.data)};
  r->reqs.call_eval[r->reqs.n_call_eval++] = c;
  r->prims.n[PRIM_ASKS_EVAL]++;
}

void step_result_add_crh(struct step_result *r, struct bytes str) {
  r->reqs.crh_eval = grow(&r->mem, r->reqs.crh_eval, r->reqs.n_crh, &r->cap_crh, sizeof str);
  r->reqs.crh_eval[r->reqs.n_crh++] = arena_bytes(&r->mem, str);
  r->prims.n[PRIM_HASH]++;
}

void step_result_set_committed(struct step_result *r, struct bytes value) {
  if (r->committed) return;
  r->committed = true;
  r->value = arena_bytes(&r->mem, value);
}

void step_result_fail(struct step_result *r, const char *fmt, ...) {
  if (r->failed) return;
  r->failed = true;
  va_list ap;
  va_start(ap, fmt);
  vsnprintf(r->fail_reason, sizeof r->fail_reason, fmt, ap);
  va_end(ap);
}

void step_result_absorb(struct step_result *into, struct step_result *from) {
  /* the byte strings of `from` stay where they are: its arena is adopted; only the arrays are
   * re-allocated when both sides have elements */
#define APPEND(arr, n, cap)                                                                        \
  do {                                                                                             \
    if (from->n) {                                                                                 \
      if (!into->n) {                                                                              \
        into->arr = from->arr, into->n = from->n, into->cap = from->cap;                           \
      } else {                                                                                     \
        for (size_t i_ = 0; i_ < from->n; i_++) {                                                  \
          into->arr = grow(&into->mem, into->arr, into->n, &into->cap, sizeof *into->arr);         \
          into->arr[into->n++] = from->arr[i_];                                                    \
        }                                                                                          \
      }                                                                                            \
    }                                                                                              \
  } while (0)
  APPEND(payloads, n_payloads, cap_payloads);
  APPEND(reqs.activate, reqs.n_activate, cap_activate);
  APPEND(reqs.deal_tags, reqs.n_deal, cap_deal);
  APPEND(reqs.reconstruct, reqs.n_reconstruct, cap_reconstruct);
  APPEND(reqs.call_eval, reqs.n_call_eval, cap_call_eval);
  APPEND(reqs.crh_eval, reqs.n_crh, cap_crh);
#undef APPEND
  if (from->committed && !into->committed) {
    into->committed = true;
    into->value = from->value;
  }
  for (int k = 0; k < PRIM_COUNT; k++) into->prims.n[k] += from->prims.n[k];
  into->abi_calls += from->abi_calls;
  into->measured_ns += from->measured_ns;
  if (from->failed && !into->failed) {
    into->failed = true;
    memcpy(into->fail_reason, from->fail_reason, sizeof into->fail_reason);
  }
  arena_adopt(&into->mem, &from->mem);
  memset(from, 0, sizeof *from);
}

static uint64_t fp_bytes(uint64_t h, struct bytes b) {
  uint64_t len = b.len;
  h = bytes_fnv(h, &len, sizeof len);
  return bytes_fnv(h, b.ptr, b.len);
}

static uint64_t fp_deal(uint64_t h, struct deal_id d) {
  h = bytes_fnv(h, &d.dealer, sizeof d.dealer);
  return fp_bytes(h, d.tag);
}

uint64_t step_result_fingerprint(const struct step_result *r) {
  uint64_t h = BYTES_FNV_INIT;
  uint64_t counts[6] = {r->n_payloads,         r->reqs.n_activate, r->reqs.n_deal,
                        r->reqs.n_reconstruct, r->reqs.n_call_eval, r->reqs.n_crh};
  h = bytes_fnv(h, counts, sizeof counts);
  for (size_t i = 0; i < r->n_payloads; i++) h = fp_bytes(h, r->payloads[i].data);
  for (size_t i = 0; i < r->reqs.n_activate; i++) h = fp_deal(h, r->reqs.activate[i]);
  for (size_t i = 0; i < r->reqs.n_deal; i++) h = fp_bytes(h, r->reqs.deal_tags[i]);
  for (size_t i = 0; i < r->reqs.n_reconstruct; i++) h = fp_deal(h, r->reqs.reconstruct[i]);
  for (size_t i = 0; i < r->reqs.n_call_eval; i++) {
    h = fp_deal(h, r->reqs.call_eval[i].deal);
    h = fp_bytes(h, r->reqs.call_eval[i].data);
  }
  for (size_t i = 0; i < r->reqs.n_crh; i++) h = fp_bytes(h, r->reqs.crh_eval[i]);
  if (r->committed) h = fp_bytes(h ^ 0x9e3779b97f4a7c15ULL, r->value);
  return h;
}
