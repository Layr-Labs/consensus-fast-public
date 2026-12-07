#include "sigs.h"

#include <stdlib.h>
#include <string.h>

#include "observer.h"
#include "util.h"

const char *const datagram_class_names[DG_CLASSES] = {"protocol", "asks_share", "asks_recon"};
const char *const cb_kind_names[CB_KINDS] = {"deal", "eval", "crh"};
const char *const func_op_names[FOP_COUNT] = {"activate", "deal", "reconstruct", "call_eval", "crh_eval"};
const char *const input_kind_names[IN_KINDS] = {"propose", "valid_vote"};
const char *const event_kind_names[EV_KINDS] = {
    "assigned", "proposed",  "valid_vote", "emitted", "sent",         "self_delivered",
    "delivered", "dropped",  "cpu_begin",  "cpu_done", "polled",      "func_request",
    "func_reveal", "func_delivered", "committed", "returned", "crashed"};

void func_out_init(struct func_out *o) {
  memset(o, 0, sizeof *o);
  arena_init(&o->mem);
}

void func_out_reset(struct func_out *o) {
  o->n_cbs = 0;
  o->n_dgs = 0;
  arena_free(&o->mem);
}

void func_out_free(struct func_out *o) {
  free(o->cbs);
  free(o->dgs);
  arena_free(&o->mem);
  memset(o, 0, sizeof *o);
}

void func_out_add_cb(struct func_out *o, const struct callback *cb) {
  VEC_RESERVE(o->cbs, o->n_cbs, o->cap_cbs);
  struct callback *c = &o->cbs[o->n_cbs++];
  *c = *cb;
  c->deal.tag = arena_bytes(&o->mem, cb->deal.tag);
  c->data = arena_bytes(&o->mem, cb->data);
  c->str = arena_bytes(&o->mem, cb->str);
}

void func_out_add_dg(struct func_out *o, const struct datagram *dg) {
  VEC_RESERVE(o->dgs, o->n_dgs, o->cap_dgs);
  o->dgs[o->n_dgs++] = *dg;
}

void sim_distinct_value(uint64_t id, uint8_t *buf, size_t len) {
  memset(buf, (int)(id & 0xff), len);
  if (len >= 4) {
    buf[0] = (uint8_t)(id >> 24), buf[1] = (uint8_t)(id >> 16), buf[2] = (uint8_t)(id >> 8), buf[3] = (uint8_t)id;
  } else {
    for (size_t i = 0; i < len; i++) buf[len - 1 - i] = (uint8_t)(id >> (8 * i));
  }
}
