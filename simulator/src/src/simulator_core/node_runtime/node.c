#include "simulator_core/node_runtime/node.h"

#include <stdlib.h>
#include <string.h>

#include "common/util.h"

/* A FIFO of inbox items in a ring buffer. */
struct fifo {
  struct inbox_item *v;
  size_t head, len, cap;
};

struct node {
  sim_node id;
  struct fifo callbacks, messages;
  bool busy, crashed, returned;
  struct step_result pending; /* outputs of the step in progress */
  struct inbox_item current;  /* the item of the step in progress */
  bool current_valid;
};

void inbox_item_release(struct inbox_item *it) {
  blob_unref(it->bytes);
  blob_unref(it->data);
  it->bytes = it->data = NULL;
}

static void fifo_push(struct fifo *f, const struct inbox_item *it) {
  if (f->len == f->cap) {
    size_t ncap = f->cap ? 2 * f->cap : 16;
    struct inbox_item *nv = xmalloc(ncap * sizeof *nv);
    for (size_t i = 0; i < f->len; i++) nv[i] = f->v[(f->head + i) % f->cap];
    free(f->v);
    f->v = nv, f->cap = ncap, f->head = 0;
  }
  f->v[(f->head + f->len++) % f->cap] = *it;
}

static bool fifo_pop(struct fifo *f, struct inbox_item *out) {
  if (f->len == 0) return false;
  *out = f->v[f->head];
  f->head = (f->head + 1) % f->cap;
  f->len--;
  return true;
}

static void fifo_clear(struct fifo *f) {
  struct inbox_item it;
  while (fifo_pop(f, &it)) inbox_item_release(&it);
  free(f->v);
  memset(f, 0, sizeof *f);
}

struct node *node_create(sim_node id) {
  struct node *nd = xcalloc(1, sizeof *nd);
  nd->id = id;
  step_result_init(&nd->pending);
  return nd;
}

static void drop_work(struct node *nd) {
  fifo_clear(&nd->callbacks);
  fifo_clear(&nd->messages);
  if (nd->current_valid) inbox_item_release(&nd->current);
  nd->current_valid = false;
  step_result_free(&nd->pending);
  nd->busy = false;
}

void node_destroy(struct node *nd) {
  if (!nd) return;
  drop_work(nd);
  free(nd);
}

sim_node node_id(const struct node *nd) { return nd->id; }

void node_enqueue(struct node *nd, const struct inbox_item *it) {
  if (nd->crashed) {
    struct inbox_item copy = *it;
    inbox_item_release(&copy);
    return;
  }
  fifo_push(it->kind == ITEM_CALLBACK ? &nd->callbacks : &nd->messages, it);
}

size_t node_inbox_len(const struct node *nd) { return nd->callbacks.len + nd->messages.len; }
bool node_idle(const struct node *nd) { return !nd->busy && !nd->crashed; }
bool node_crashed(const struct node *nd) { return nd->crashed; }
bool node_returned(const struct node *nd) { return nd->returned; }

bool node_begin_step(struct node *nd, struct protocol *p, uint64_t rand, struct node_step *out) {
  if (nd->busy || nd->crashed) return false;
  memset(out, 0, sizeof *out);
  struct inbox_item it;
  struct step_result handled;
  bool took = fifo_pop(&nd->callbacks, &it) || fifo_pop(&nd->messages, &it);
  if (!took) {
    out->kind = STEP_POLL;
    out->timer = true;
    out->item.from = -1;
    step_result_init(&handled);
  } else {
    struct bytes b = it.bytes ? blob_bytes(it.bytes) : bytes_of(NULL, 0);
    switch (it.kind) {
      case ITEM_PROPOSE:
        out->kind = STEP_INPUT;
        handled = p->propose(p->self, nd->id, b);
        break;
      case ITEM_VALID_VOTE:
        out->kind = STEP_INPUT;
        handled = p->add_valid_vote(p->self, nd->id, b);
        break;
      case ITEM_MSG:
        out->kind = STEP_MSG;
        handled = p->deliver(p->self, nd->id, it.from, b);
        break;
      default: {
        out->kind = STEP_CALLBACK;
        struct deal_id d = {it.dealer, b};
        if (it.cb == CB_DEAL) {
          handled = p->asks_deliv_deal(p->self, nd->id, d);
        } else if (it.cb == CB_EVAL) {
          struct eval_id e = {d, it.data ? blob_bytes(it.data) : bytes_of(NULL, 0)};
          handled = p->asks_deliv_eval(p->self, nd->id, e, it.value);
        } else {
          handled = p->crh_deliv_eval(p->self, nd->id, b, it.digest);
        }
      }
    }
    out->item = it;
    nd->current = it;
    nd->current_valid = true;
  }
  /* every step ends with one poll cycle: the handler that received the input gets to react before
   * the step's outputs are released */
  struct step_result polled = p->poll(p->self, nd->id, rand);
  step_result_absorb(&handled, &polled);
  step_result_free(&nd->pending);
  nd->pending = handled;
  nd->busy = true;
  out->result = &nd->pending;
  return true;
}

bool node_finish_step(struct node *nd, struct step_result *out) {
  if (!nd->busy || nd->crashed) return false;
  *out = nd->pending;
  step_result_init(&nd->pending);
  if (nd->current_valid) inbox_item_release(&nd->current);
  nd->current_valid = false;
  nd->busy = false;
  if (out->committed) nd->returned = true;
  return true;
}

void node_crash(struct node *nd, struct protocol *p) {
  if (nd->crashed) return;
  drop_work(nd);
  nd->crashed = true;
  step_result_init(&nd->pending);
  if (p && p->node_drop) p->node_drop(p->self, nd->id);
}
