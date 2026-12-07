/* A toy protocol behind the glue interface, written in C: no Lean toolchain is needed to build or run
 * it. It exists to test everything above the glue (driver, node runtime, engine, runner) and to try
 * the simulator out (`protocol_c = toy`). It is not a fault-tolerant protocol: it terminates only
 * when every node takes part.
 *
 * The protocol, at node i with n participants:
 *   1. On its proposal v: broadcast HELLO(v) (payload 'H' followed by v); activate the deal (j, "c") of
 *      every node j; deal its own secret with tag "c".
 *   2. For every HELLO(v) received from a node j: ask the hash functionality for the digest of v.
 *   3. Once it has learned the deals of all n nodes: request the reconstruction of each, and the
 *      evaluation H(secret_j || "r") of each.
 *   4. Once it holds the HELLO and the digest of all n values and all n evaluations: the leader is
 *      (sum of the evaluations) mod n, and the node returns the leader's value if it holds a valid
 *      vote for it.
 * Every node computes the same leader, so all return the same value. Every handler of the interface
 * is exercised. In a lock-step environment (constant delay D, no cost, unlimited bandwidth, three
 * sharing rounds) every node commits at exactly 4 D: HELLO and round 1 at D, round 2 at 2 D, round 3
 * and the reconstruction requests at 3 D, the reveal at 4 D.
 *
 * Fault injection for the tests of the failure paths, selected by the session's asks_int_max:
 *   666001  node 0 exits with status 1 in its first handle_msg, as a Lean panic does
 *   666002  node 0 never returns from its first handle_msg
 *   666003  every local step of node 0 takes 30 ms of host time
 *   666004  node 0 sends one payload of 3 MiB
 *   666005  every node returns its own input instead of the leader's (a disagreement)
 */
#ifndef _GNU_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "glue.h"

struct toy_session {
  uint64_t n, q, w, m;
};

struct toy_bytes {
  uint8_t *ptr;
  size_t len;
};

struct toy_state {
  uint64_t nid, n;
  struct toy_bytes value; /* own proposal */
  bool proposed, hello_sent, activated, dealt, reconstruct_sent, evals_sent, big_sent, returned;
  struct toy_bytes *votes; /* valid votes */
  size_t n_votes;
  struct toy_bytes *hello; /* n: value of each node's HELLO */
  bool *have_hello, *hash_asked, *have_digest, *learned, *have_eval;
  uint64_t *eval;
};

static int64_t live;

static struct toy_bytes dup_bytes(struct glue_bytes b) {
  struct toy_bytes r = {NULL, b.len};
  r.ptr = malloc(b.len ? b.len : 1);
  if (b.len) memcpy(r.ptr, b.ptr, b.len);
  return r;
}

static bool same(struct toy_bytes a, const uint8_t *p, size_t len) { return a.len == len && (len == 0 || memcmp(a.ptr, p, len) == 0); }

int GLUE(abi)(void) { return SIM_GLUE_ABI; }

int GLUE(init)(void (*before_protocol)(void), char *err, size_t errlen) {
  (void)err, (void)errlen;
  if (before_protocol) before_protocol(); /* the toy protocol has no runtime to start first */
  return 0;
}

const char *GLUE(describe)(void) { return "toy protocol (C, no Lean)"; }

int64_t GLUE(live_states)(void) { return live; }

void *GLUE(session_new)(uint64_t n, uint64_t q, uint64_t w, uint64_t asks_int_max, uint64_t samples, uint64_t seed) {
  (void)samples, (void)seed; /* the toy protocol counts nodes and reads no committee */
  struct toy_session *s = calloc(1, sizeof *s);
  s->n = n, s->q = q, s->w = w, s->m = asks_int_max;
  return s;
}

void GLUE(session_free)(void *session) { free(session); }

void *GLUE(node_init)(void *session, uint64_t nid) {
  struct toy_session *s = session;
  struct toy_state *st = calloc(1, sizeof *st);
  size_t n = (size_t)(s->n ? s->n : 1);
  st->nid = nid, st->n = s->n;
  st->hello = calloc(n, sizeof *st->hello);
  st->have_hello = calloc(n, sizeof(bool));
  st->hash_asked = calloc(n, sizeof(bool));
  st->have_digest = calloc(n, sizeof(bool));
  st->learned = calloc(n, sizeof(bool));
  st->have_eval = calloc(n, sizeof(bool));
  st->eval = calloc(n, sizeof(uint64_t));
  live++;
  return st;
}

void GLUE(state_free)(void *state) {
  struct toy_state *st = state;
  if (!st) return;
  live--;
  free(st->value.ptr);
  for (size_t i = 0; i < st->n_votes; i++) free(st->votes[i].ptr);
  free(st->votes);
  for (uint64_t j = 0; j < st->n; j++) free(st->hello[j].ptr);
  free(st->hello);
  free(st->have_hello);
  free(st->hash_asked);
  free(st->have_digest);
  free(st->learned);
  free(st->have_eval);
  free(st->eval);
  free(st);
}

void *GLUE(add_valid_vote)(void *session, uint64_t nid, struct glue_bytes value, void *state) {
  (void)session, (void)nid;
  struct toy_state *st = state;
  st->votes = realloc(st->votes, (st->n_votes + 1) * sizeof *st->votes);
  st->votes[st->n_votes++] = dup_bytes(value);
  return st;
}

void *GLUE(propose)(void *session, uint64_t nid, struct glue_bytes value, void *state) {
  (void)session, (void)nid;
  struct toy_state *st = state;
  if (!st->proposed) {
    st->value = dup_bytes(value);
    st->proposed = true;
  }
  return st;
}

void *GLUE(handle_msg)(void *session, uint64_t nid, uint64_t sender, struct glue_bytes payload, void *state) {
  struct toy_session *s = session;
  struct toy_state *st = state;
  if (nid == 0 && s->m == 666001) {
    fprintf(stderr, "toy: PANIC injected in handle_msg\n");
    exit(1);
  }
  if (nid == 0 && s->m == 666002) {
    for (volatile unsigned long spin = 0;; spin++) {
    }
  }
  /* anything that is not a HELLO of a participant is ignored */
  if (payload.len >= 1 && payload.ptr[0] == 'H' && sender < st->n && !st->have_hello[sender]) {
    struct glue_bytes v = {payload.ptr + 1, payload.len - 1};
    st->hello[sender] = dup_bytes(v);
    st->have_hello[sender] = true;
  }
  return st;
}

void *GLUE(local_step)(void *session, uint64_t nid, void *state, uint64_t rand) {
  (void)rand;
  struct toy_session *s = session;
  if (nid == 0 && s->m == 666003) {
    /* burn 30 ms of host time; a sleep would be cut short by the watchdog's timer signal */
    struct timespec t0, t;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    do clock_gettime(CLOCK_MONOTONIC, &t);
    while ((t.tv_sec - t0.tv_sec) * 1000000000L + (t.tv_nsec - t0.tv_nsec) < 30 * 1000 * 1000);
  }
  return state;
}

void *GLUE(asks_deliv_deal)(void *session, uint64_t nid, uint64_t dealer, struct glue_bytes tag, void *state) {
  (void)session, (void)nid;
  struct toy_state *st = state;
  if (dealer < st->n && tag.len == 1 && tag.ptr[0] == 'c') st->learned[dealer] = true;
  return st;
}

void *GLUE(asks_deliv_eval)(void *session, uint64_t nid, uint64_t dealer, struct glue_bytes tag, struct glue_bytes data,
                            uint64_t value, void *state) {
  (void)session, (void)nid;
  struct toy_state *st = state;
  if (dealer < st->n && tag.len == 1 && tag.ptr[0] == 'c' && data.len == 1 && data.ptr[0] == 'r') {
    st->eval[dealer] = value;
    st->have_eval[dealer] = true;
  }
  return st;
}

void *GLUE(crh_deliv_eval)(void *session, uint64_t nid, struct glue_bytes str, struct glue_bytes digest, void *state) {
  (void)session, (void)nid;
  struct toy_state *st = state;
  if (digest.len != 32) return st;
  for (uint64_t j = 0; j < st->n; j++)
    if (st->have_hello[j] && same(st->hello[j], str.ptr, str.len)) st->have_digest[j] = true;
  return st;
}

void *GLUE(mark_returned)(void *session, uint64_t nid, void *state) {
  (void)session, (void)nid;
  ((struct toy_state *)state)->returned = true;
  return state;
}

/* ---- request lists ---- */

struct toy_item {
  uint64_t dealer;
  struct toy_bytes a, b; /* payload / tag / string, and the data of an evaluation */
};

struct toy_list {
  size_t n;
  struct toy_item *items;
};

static void list_add(struct toy_list *l, uint64_t dealer, const void *a, size_t alen, const void *b, size_t blen) {
  l->items = realloc(l->items, (l->n + 1) * sizeof *l->items);
  struct toy_item *it = &l->items[l->n++];
  struct glue_bytes ga = {a, alen}, gb = {b, blen};
  it->dealer = dealer;
  it->a = dup_bytes(ga);
  it->b = dup_bytes(gb);
}

static bool all_set(const bool *v, uint64_t n) {
  for (uint64_t j = 0; j < n; j++)
    if (!v[j]) return false;
  return true;
}

void *GLUE(request)(int which, void *session, uint64_t nid, void *state, struct glue_list *out) {
  struct toy_session *s = session;
  struct toy_state *st = state;
  struct toy_list *l = calloc(1, sizeof *l);
  switch (which) {
    case GLUE_SEND:
      if (st->proposed && !st->hello_sent) {
        uint8_t *p = malloc(st->value.len + 1);
        p[0] = 'H';
        if (st->value.len) memcpy(p + 1, st->value.ptr, st->value.len);
        list_add(l, 0, p, st->value.len + 1, NULL, 0);
        free(p);
        st->hello_sent = true;
      }
      if (nid == 0 && s->m == 666004 && st->proposed && !st->big_sent) {
        size_t big = 3u << 20;
        uint8_t *p = calloc(1, big);
        list_add(l, 0, p, big, NULL, 0);
        free(p);
        st->big_sent = true;
      }
      break;
    case GLUE_ASKS_ACTIVATE:
      if (st->proposed && !st->activated) {
        for (uint64_t j = 0; j < st->n; j++) list_add(l, j, "c", 1, NULL, 0);
        st->activated = true;
      }
      break;
    case GLUE_ASKS_DEAL:
      if (st->activated && !st->dealt) {
        list_add(l, 0, "c", 1, NULL, 0);
        st->dealt = true;
      }
      break;
    case GLUE_ASKS_RECONSTRUCT:
      if (!st->reconstruct_sent && all_set(st->learned, st->n)) {
        for (uint64_t j = 0; j < st->n; j++) list_add(l, j, "c", 1, NULL, 0);
        st->reconstruct_sent = true;
      }
      break;
    case GLUE_ASKS_CALL_EVAL:
      if (st->reconstruct_sent && !st->evals_sent) {
        for (uint64_t j = 0; j < st->n; j++) list_add(l, j, "c", 1, "r", 1);
        st->evals_sent = true;
      }
      break;
    case GLUE_CRH_CALL_EVAL:
      for (uint64_t j = 0; j < st->n; j++)
        if (st->have_hello[j] && !st->hash_asked[j]) {
          list_add(l, 0, st->hello[j].ptr, st->hello[j].len, NULL, 0);
          st->hash_asked[j] = true;
        }
      break;
    default: break;
  }
  out->obj = l;
  out->count = l->n;
  return st;
}

struct glue_bytes GLUE(list_bytes)(const struct glue_list *l, size_t i) {
  const struct toy_item *it = &((const struct toy_list *)l->obj)->items[i];
  struct glue_bytes b = {it->a.ptr, it->a.len};
  return b;
}

void GLUE(list_deal)(const struct glue_list *l, size_t i, uint64_t *dealer, struct glue_bytes *tag) {
  const struct toy_item *it = &((const struct toy_list *)l->obj)->items[i];
  *dealer = it->dealer;
  tag->ptr = it->a.ptr, tag->len = it->a.len;
}

void GLUE(list_eval)(const struct glue_list *l, size_t i, uint64_t *dealer, struct glue_bytes *tag, struct glue_bytes *data) {
  const struct toy_item *it = &((const struct toy_list *)l->obj)->items[i];
  *dealer = it->dealer;
  tag->ptr = it->a.ptr, tag->len = it->a.len;
  data->ptr = it->b.ptr, data->len = it->b.len;
}

void GLUE(list_free)(struct glue_list *l) {
  struct toy_list *tl = l->obj;
  if (tl) {
    for (size_t i = 0; i < tl->n; i++) {
      free(tl->items[i].a.ptr);
      free(tl->items[i].b.ptr);
    }
    free(tl->items);
    free(tl);
  }
  l->obj = NULL;
  l->count = 0;
}

int GLUE(try_return)(void *session, uint64_t nid, void *state, struct glue_bytes *value, void **keep) {
  struct toy_session *s = session;
  struct toy_state *st = state;
  (void)nid;
  *keep = NULL;
  if (st->returned || !all_set(st->have_hello, st->n) || !all_set(st->have_digest, st->n) || !all_set(st->have_eval, st->n))
    return 0;
  uint64_t sum = 0;
  for (uint64_t j = 0; j < st->n; j++) sum += st->eval[j];
  uint64_t leader = st->n ? sum % st->n : 0;
  if (s->m == 666005) leader = st->nid;
  struct toy_bytes v = st->hello[leader];
  for (size_t k = 0; k < st->n_votes; k++)
    if (same(st->votes[k], v.ptr, v.len)) {
      value->ptr = v.ptr, value->len = v.len;
      return 1;
    }
  return 0;
}

void GLUE(value_free)(void *keep) { (void)keep; }
