/* Safety checker (docs/architecture.md 3.6): agreement, validity and external validity of the values
 * committed by the non-faulty nodes. Values are compared as byte strings.
 *
 * Fields of the record written by finish, and by no other observer:
 *   per node  commit_vote
 *   per run   agreement, validity, validity_honest, external_validity */
#include <stdlib.h>
#include <string.h>

#include "common/util.h"
#include "observers/observers.h"

struct safety_node {
  bool faulty;
  bool has_input;      /* an input was assigned */
  struct bytes input;  /* owned */
  struct bytes *votes; /* the distinct values that are valid at this node so far (owned copies) */
  size_t n_votes, cap_votes;
  bool committed;
  struct bytes value; /* the value of its first commit (owned) */
  bool commit_vote;   /* at that moment it had handled a valid vote for exactly that value */
};

struct safety {
  int n;
  struct safety_node *nodes;
};

static bool has_vote(const struct safety_node *s, struct bytes value) {
  for (size_t i = 0; i < s->n_votes; i++)
    if (bytes_eq(s->votes[i], value)) return true;
  return false;
}

static void safety_on(void *self, sim_time now, const struct event *e) {
  struct safety *sf = self;
  (void)now;
  if (e->node < 0 || e->node >= sf->n) return;
  struct safety_node *s = &sf->nodes[e->node];
  switch (e->kind) {
    case EV_ASSIGNED:
      if (e->cls == IN_PROPOSE) {
        result_set_bytes(&s->input, e->value);
        s->has_input = true;
      }
      break;
    case EV_VALID_VOTE:
      if (!has_vote(s, e->value)) {
        VEC_RESERVE(s->votes, s->n_votes, s->cap_votes);
        s->votes[s->n_votes++] = bytes_dup(e->value);
      }
      break;
    case EV_COMMITTED:
      if (!s->committed) {
        s->committed = true;
        result_set_bytes(&s->value, e->value);
        s->commit_vote = has_vote(s, e->value);
      }
      break;
    default:
      break;
  }
}

static void safety_finish(void *self, struct result_run *run) {
  struct safety *sf = self;
  int n = sf->n < run->n ? sf->n : run->n;
  for (int i = 0; i < n; i++) run->parties[i].commit_vote = sf->nodes[i].commit_vote;

  /* the judged nodes: non-faulty and committed; `first` is the lowest-numbered one */
  const struct safety_node *first = NULL;
  bool agreement = true, external = true;
  for (int i = 0; i < sf->n; i++) {
    const struct safety_node *s = &sf->nodes[i];
    if (s->faulty || !s->committed) continue;
    if (!first) first = s;
    else if (!bytes_eq(s->value, first->value)) agreement = false;
    if (!s->commit_vote) external = false;
  }
  bool validity = true, validity_honest = true;
  if (first) {
    validity = validity_honest = false;
    for (int i = 0; i < sf->n; i++) {
      const struct safety_node *s = &sf->nodes[i];
      if (!s->has_input || !bytes_eq(s->input, first->value)) continue;
      validity = true;
      if (!s->faulty) validity_honest = true;
    }
  }
  run->agreement = agreement;
  run->validity = validity;
  run->validity_honest = validity_honest;
  run->external_validity = external;
}

static void safety_destroy(void *self) {
  struct safety *sf = self;
  if (!sf) return;
  for (int i = 0; i < sf->n; i++) {
    struct safety_node *s = &sf->nodes[i];
    bytes_free(&s->input);
    bytes_free(&s->value);
    for (size_t k = 0; k < s->n_votes; k++) bytes_free(&s->votes[k]);
    free(s->votes);
  }
  free(sf->nodes);
  free(sf);
}

struct observer obs_safety_create(int n, const bool *faulty) {
  struct safety *sf = xcalloc(1, sizeof *sf);
  sf->n = n > 0 ? n : 0;
  sf->nodes = xcalloc((size_t)sf->n, sizeof *sf->nodes);
  for (int i = 0; i < sf->n; i++) sf->nodes[i].faulty = faulty && faulty[i];
  struct observer o = {sf, safety_on, safety_finish, safety_destroy};
  return o;
}
