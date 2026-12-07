#include "result.h"

#include <stdlib.h>
#include <string.h>

#include "util.h"

void result_run_init(struct result_run *r, int run_id, const uint64_t seeds[SIM_STREAMS], int n, int f, int q, int w) {
  memset(r, 0, sizeof *r);
  r->run_id = run_id;
  if (seeds) memcpy(r->seeds, seeds, sizeof r->seeds);
  r->n = n, r->f = f, r->q = q, r->w = w;
  r->parties = xcalloc((size_t)(n > 0 ? n : 1), sizeof *r->parties);
  for (int i = 0; i < n; i++) {
    struct party_result *p = &r->parties[i];
    p->id = i;
    p->proposed = p->commit = p->returned = SIM_TIME_NEVER;
  }
  r->t1 = 0;
  r->agreement = r->validity = r->validity_honest = r->external_validity = true;
  snprintf(r->adversary.behaviour, sizeof r->adversary.behaviour, "none");
  r->fairness.big_step = r->fairness.poll_gap = r->fairness.callback_wait = SIM_TIME_NEVER;
  r->fairness.small_step = r->fairness.deal_delay = SIM_TIME_NEVER;
  r->fairness.evals_prompt = true;
  r->compliant = -1;
}

void result_run_free(struct result_run *r) {
  if (r->parties) {
    for (int i = 0; i < r->n; i++) {
      bytes_free(&r->parties[i].input);
      bytes_free(&r->parties[i].commit_value);
    }
    free(r->parties);
  }
  bytes_free(&r->decided_value);
  free(r->proposers);
  free(r->adversary.faulty);
  free(r->adversary.targets);
  free(r->adversary.group_a);
  free(r->adversary.group_b);
  bytes_free(&r->adversary.split_input);
  free(r->ledger_violations);
  memset(r, 0, sizeof *r);
}

void result_set_nodes(sim_node **list, int *count, const sim_node *src, int n) {
  free(*list);
  *list = NULL;
  *count = n > 0 ? n : 0;
  if (n > 0) {
    *list = xmalloc((size_t)n * sizeof **list);
    memcpy(*list, src, (size_t)n * sizeof **list);
  }
}

void result_set_bytes(struct bytes *dst, struct bytes src) {
  bytes_free(dst);
  *dst = bytes_dup(src);
}

/* ---- binary transfer ----
 * A record is: the magic word, the fixed part of struct result_run, then every variable-length member
 * with its length. Both ends are the same binary on the same machine, so the fixed parts are written
 * as they lie in memory; pointers in them are overwritten when reading. */

#define RESULT_MAGIC 0x53494d52554e3031ULL /* "SIMRUN01" */

static int put(FILE *f, const void *p, size_t n) { return n == 0 || fwrite(p, 1, n, f) == n ? 0 : -1; }
static int get(FILE *f, void *p, size_t n) { return n == 0 || fread(p, 1, n, f) == n ? 0 : -1; }

static int put_bytes(FILE *f, struct bytes b) {
  uint64_t len = b.len;
  return put(f, &len, sizeof len) || put(f, b.ptr, b.len) ? -1 : 0;
}

static int get_bytes(FILE *f, struct bytes *b) {
  uint64_t len;
  b->ptr = NULL, b->len = 0;
  if (get(f, &len, sizeof len) || len > (1u << 30)) return -1;
  if (len) {
    uint8_t *p = xmalloc(len);
    if (get(f, p, len)) {
      free(p);
      return -1;
    }
    b->ptr = p, b->len = len;
  }
  return 0;
}

static int put_nodes(FILE *f, const sim_node *v, int n) {
  int32_t c = n;
  return put(f, &c, sizeof c) || put(f, v, (size_t)(n > 0 ? n : 0) * sizeof *v) ? -1 : 0;
}

static int get_nodes(FILE *f, sim_node **v, int *n) {
  int32_t c;
  *v = NULL, *n = 0;
  if (get(f, &c, sizeof c) || c < 0 || c > (1 << 24)) return -1;
  if (c) {
    *v = xmalloc((size_t)c * sizeof **v);
    if (get(f, *v, (size_t)c * sizeof **v)) {
      free(*v);
      *v = NULL;
      return -1;
    }
  }
  *n = c;
  return 0;
}

int result_run_write(const struct result_run *r, FILE *f) {
  uint64_t magic = RESULT_MAGIC;
  if (put(f, &magic, sizeof magic) || put(f, r, sizeof *r)) return -1;
  if (put(f, r->parties, (size_t)r->n * sizeof *r->parties)) return -1;
  for (int i = 0; i < r->n; i++)
    if (put_bytes(f, r->parties[i].input) || put_bytes(f, r->parties[i].commit_value)) return -1;
  if (put_bytes(f, r->decided_value) || put_nodes(f, r->proposers, r->n_proposers)) return -1;
  const struct adversary_draw *a = &r->adversary;
  if (put_nodes(f, a->faulty, a->n_faulty) || put_nodes(f, a->targets, a->n_targets) ||
      put_nodes(f, a->group_a, a->n_group_a) || put_nodes(f, a->group_b, a->n_group_b) ||
      put_bytes(f, a->split_input))
    return -1;
  if (put_nodes(f, r->ledger_violations, r->n_ledger_violations)) return -1;
  return fflush(f) == 0 ? 0 : -1;
}

int result_run_read(struct result_run *r, FILE *f) {
  uint64_t magic;
  size_t got = fread(&magic, 1, sizeof magic, f);
  if (got == 0 && feof(f)) return 1;
  if (got != sizeof magic || magic != RESULT_MAGIC) return -1;
  if (get(f, r, sizeof *r)) {
    memset(r, 0, sizeof *r);
    return -1;
  }
  /* forget the writer's pointers before anything can fail */
  int n = r->n;
  r->parties = NULL;
  r->decided_value = (struct bytes){0};
  r->proposers = NULL;
  r->adversary.faulty = r->adversary.targets = r->adversary.group_a = r->adversary.group_b = NULL;
  r->adversary.split_input = (struct bytes){0};
  r->ledger_violations = NULL;
  if (n < 0 || n > (1 << 20)) goto bad;
  r->parties = xcalloc((size_t)(n > 0 ? n : 1), sizeof *r->parties);
  if (get(f, r->parties, (size_t)n * sizeof *r->parties)) {
    memset(r->parties, 0, (size_t)n * sizeof *r->parties);
    goto bad;
  }
  for (int i = 0; i < n; i++) {
    r->parties[i].input = (struct bytes){0};
    r->parties[i].commit_value = (struct bytes){0};
  }
  for (int i = 0; i < n; i++)
    if (get_bytes(f, &r->parties[i].input) || get_bytes(f, &r->parties[i].commit_value)) goto bad;
  if (get_bytes(f, &r->decided_value) || get_nodes(f, &r->proposers, &r->n_proposers)) goto bad;
  struct adversary_draw *a = &r->adversary;
  if (get_nodes(f, &a->faulty, &a->n_faulty) || get_nodes(f, &a->targets, &a->n_targets) ||
      get_nodes(f, &a->group_a, &a->n_group_a) || get_nodes(f, &a->group_b, &a->n_group_b) ||
      get_bytes(f, &a->split_input))
    goto bad;
  if (get_nodes(f, &r->ledger_violations, &r->n_ledger_violations)) goto bad;
  return 0;
bad:
  result_run_free(r);
  return -1;
}
