/* Trace observer (docs/architecture.md 3.6): one line per event, every kind, in the order of the
 * execution. JSON lines by default, text lines on request, optionally one more file per node.
 *
 * JSON line:  {"t":<ns>,"ev":"<kind>","node":<i>, <the fields the kind uses> }
 * text line:  t=<seconds, 6 decimals> node=<i> <kind> key=value ...
 *
 * The fields of a kind are those of the table at the top of common/observer.h, always in this order:
 *   peer, class, id, size, t0, value, value_len, data, num, count, count2, flag, prims
 * `kind_fields` below is that table; README.md lists it. scripts/check_trace.py reads the JSON form.
 *
 * The observer writes no field of the record. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "common/util.h"
#include "observers/observers.h"

enum {
  F_PEER = 1 << 0,
  F_CLASS = 1 << 1, /* the name of `cls` */
  F_ID = 1 << 2,
  F_SIZE = 1 << 3,
  F_T0 = 1 << 4,
  F_VALUE = 1 << 5, /* value (hex of its first 8 bytes) and value_len */
  F_DATA = 1 << 6,  /* hex of its first 8 bytes; written only when the event has data */
  F_NUM = 1 << 7,
  F_COUNT = 1 << 8,
  F_COUNT2 = 1 << 9,
  F_FLAG = 1 << 10,
  F_PRIMS = 1 << 11 /* the non-zero primitive counts by name */
};

struct kind_fields {
  unsigned fields;
  const char *const *class_names; /* what `cls` means for this kind */
  int n_classes;
};

static const struct kind_fields kind_fields[EV_KINDS] = {
    [EV_ASSIGNED] = {F_PEER | F_CLASS | F_SIZE | F_T0 | F_VALUE, input_kind_names, IN_KINDS},
    [EV_PROPOSED] = {F_ID | F_SIZE | F_VALUE, NULL, 0},
    [EV_VALID_VOTE] = {F_PEER | F_ID | F_SIZE | F_VALUE, NULL, 0},
    [EV_EMITTED] = {F_ID | F_SIZE | F_VALUE | F_FLAG, NULL, 0},
    [EV_SENT] = {F_PEER | F_CLASS | F_ID | F_SIZE | F_T0, datagram_class_names, DG_CLASSES},
    [EV_SELF_DELIVERED] = {F_PEER | F_CLASS | F_ID | F_SIZE | F_COUNT, datagram_class_names, DG_CLASSES},
    [EV_DELIVERED] = {F_PEER | F_CLASS | F_ID | F_SIZE | F_T0 | F_COUNT, datagram_class_names, DG_CLASSES},
    [EV_DROPPED] = {F_PEER | F_CLASS | F_ID | F_SIZE | F_T0, datagram_class_names, DG_CLASSES},
    [EV_CPU_BEGIN] = {F_PEER | F_CLASS | F_ID | F_T0 | F_NUM | F_COUNT | F_COUNT2 | F_PRIMS, step_kind_names, STEP_KINDS},
    [EV_CPU_DONE] = {F_CLASS | F_ID | F_T0 | F_COUNT, step_kind_names, STEP_KINDS},
    [EV_POLLED] = {F_CLASS | F_ID | F_NUM | F_COUNT | F_COUNT2 | F_FLAG, step_kind_names, STEP_KINDS},
    [EV_FUNC_REQUEST] = {F_PEER | F_CLASS | F_ID | F_VALUE | F_DATA | F_COUNT, func_op_names, FOP_COUNT},
    [EV_FUNC_REVEAL] = {F_PEER | F_CLASS | F_ID | F_VALUE | F_DATA | F_NUM, cb_kind_names, CB_KINDS},
    [EV_FUNC_DELIVERED] = {F_PEER | F_CLASS | F_ID | F_T0 | F_VALUE | F_DATA | F_NUM, cb_kind_names, CB_KINDS},
    [EV_COMMITTED] = {F_ID | F_SIZE | F_VALUE, NULL, 0},
    [EV_RETURNED] = {F_ID, NULL, 0},
    [EV_CRASHED] = {0, NULL, 0},
};

#define TRACE_HEX_BYTES 8
#define TRACE_MAX_NODE_FILES (1 << 16) /* node ids above this get no file of their own */

struct trace {
  FILE *out;
  bool text, split;
  char *stem; /* the path without its extension */
  char *ext;  /* the extension with its dot, or "" */
  FILE **node_out; /* per-node files, opened when the first line of the node is written */
  bool *node_bad;  /* the file of that node could not be created */
  size_t n_node_out;
  struct strbuf line; /* the line being built; reused */
};

/* ---- one field ---- */

static void put_key(struct trace *t, const char *key) {
  if (t->text) strbuf_addf(&t->line, " %s=", key);
  else strbuf_addf(&t->line, ",\"%s\":", key);
}

static void put_int(struct trace *t, const char *key, int64_t v) {
  put_key(t, key);
  strbuf_addf(&t->line, "%" PRId64, v);
}

static void put_u64(struct trace *t, const char *key, uint64_t v) {
  put_key(t, key);
  strbuf_addf(&t->line, "%" PRIu64, v);
}

/* A word: a JSON string, or the bare word in text ("-" when it is empty). */
static void put_word(struct trace *t, const char *key, const char *word) {
  put_key(t, key);
  if (t->text) strbuf_add(&t->line, *word ? word : "-");
  else strbuf_add_json(&t->line, word);
}

static void put_hex(struct trace *t, const char *key, struct bytes b) {
  char hex[2 * TRACE_HEX_BYTES + 1];
  put_word(t, key, bytes_hex(b, TRACE_HEX_BYTES, hex, sizeof hex));
}

static void put_prims(struct trace *t, const struct prim_calls *prims) {
  int written = 0;
  put_key(t, "prims");
  if (!t->text) strbuf_add(&t->line, "{");
  for (int k = 0; prims && k < PRIM_COUNT; k++) {
    if (prims->n[k] == 0) continue;
    if (written++) strbuf_add(&t->line, ",");
    if (t->text) strbuf_addf(&t->line, "%s:%d", prim_names[k], (int)prims->n[k]);
    else strbuf_addf(&t->line, "\"%s\":%d", prim_names[k], (int)prims->n[k]);
  }
  if (!t->text) strbuf_add(&t->line, "}");
  else if (!written) strbuf_add(&t->line, "-");
}

/* ---- files ---- */

static FILE *node_file(struct trace *t, sim_node node) {
  if (!t->split || node < 0 || node >= TRACE_MAX_NODE_FILES) return NULL;
  size_t i = (size_t)node;
  if (i >= t->n_node_out) {
    size_t n = t->n_node_out ? t->n_node_out : 16;
    while (n <= i) n *= 2;
    t->node_out = xrealloc(t->node_out, n * sizeof *t->node_out);
    t->node_bad = xrealloc(t->node_bad, n * sizeof *t->node_bad);
    for (size_t k = t->n_node_out; k < n; k++) t->node_out[k] = NULL, t->node_bad[k] = false;
    t->n_node_out = n;
  }
  if (!t->node_out[i] && !t->node_bad[i]) {
    char *path = xasprintf("%s-node-%d%s", t->stem, (int)node, t->ext);
    t->node_out[i] = fopen(path, "w");
    if (!t->node_out[i]) t->node_bad[i] = true;
    free(path);
  }
  return t->node_out[i];
}

/* ---- observer ---- */

static void trace_on(void *self, sim_time now, const struct event *e) {
  struct trace *t = self;
  if (!t || (unsigned)e->kind >= EV_KINDS) return;
  const struct kind_fields *k = &kind_fields[e->kind];
  struct strbuf *b = &t->line;
  b->len = 0;
  if (t->text) {
    char sec[32];
    strbuf_addf(b, "t=%s node=%d %s", units_fmt_time(now, sec, sizeof sec), (int)e->node, event_kind_names[e->kind]);
  } else {
    strbuf_addf(b, "{\"t\":%" PRId64 ",\"ev\":\"%s\",\"node\":%d", (int64_t)now, event_kind_names[e->kind], (int)e->node);
  }
  if (k->fields & F_PEER) put_int(t, "peer", e->peer);
  if (k->fields & F_CLASS) {
    char number[16];
    const char *name = number;
    if (e->cls >= 0 && e->cls < k->n_classes) name = k->class_names[e->cls];
    else snprintf(number, sizeof number, "%d", e->cls); /* not a class of this kind: its number */
    put_word(t, "class", name);
  }
  if (k->fields & F_ID) put_u64(t, "id", e->id);
  if (k->fields & F_SIZE) put_int(t, "size", e->size);
  if (k->fields & F_T0) put_int(t, "t0", e->t0);
  if (k->fields & F_VALUE) {
    put_hex(t, "value", e->value);
    put_u64(t, "value_len", e->value.len);
  }
  if ((k->fields & F_DATA) && e->data.len > 0) put_hex(t, "data", e->data);
  if (k->fields & F_NUM) put_u64(t, "num", e->num);
  if (k->fields & F_COUNT) put_int(t, "count", e->count);
  if (k->fields & F_COUNT2) put_int(t, "count2", e->count2);
  if (k->fields & F_FLAG) {
    put_key(t, "flag");
    strbuf_add(b, e->flag ? "true" : "false");
  }
  if (k->fields & F_PRIMS) put_prims(t, e->prims);
  strbuf_add(b, t->text ? "\n" : "}\n");

  fwrite(b->s, 1, b->len, t->out);
  FILE *own = node_file(t, e->node);
  if (own) fwrite(b->s, 1, b->len, own);
}

/* The execution ended: everything written so far reaches the files. */
static void trace_finish(void *self, struct result_run *run) {
  struct trace *t = self;
  (void)run;
  if (!t) return;
  fflush(t->out);
  for (size_t i = 0; i < t->n_node_out; i++)
    if (t->node_out[i]) fflush(t->node_out[i]);
}

static void trace_destroy(void *self) {
  struct trace *t = self;
  if (!t) return;
  fclose(t->out);
  for (size_t i = 0; i < t->n_node_out; i++)
    if (t->node_out[i]) fclose(t->node_out[i]);
  free(t->node_out);
  free(t->node_bad);
  free(t->stem);
  free(t->ext);
  strbuf_free(&t->line);
  free(t);
}

struct observer obs_trace_create(const char *path, bool text, bool split) {
  struct observer o = {NULL, trace_on, trace_finish, trace_destroy};
  FILE *out = fopen(path, "w");
  if (!out) return o;
  struct trace *t = xcalloc(1, sizeof *t);
  t->out = out;
  t->text = text;
  t->split = split;
  /* "<dir>/trace-3.jsonl" -> stem "<dir>/trace-3", extension ".jsonl"; a name without a dot (or with
   * only a leading one) has no extension */
  const char *slash = strrchr(path, '/');
  const char *name = slash ? slash + 1 : path;
  const char *dot = strrchr(name, '.');
  if (dot && dot != name) {
    t->stem = xmalloc((size_t)(dot - path) + 1);
    memcpy(t->stem, path, (size_t)(dot - path));
    t->stem[dot - path] = 0;
    t->ext = xstrdup(dot);
  } else {
    t->stem = xstrdup(path);
    t->ext = xstrdup("");
  }
  o.self = t;
  return o;
}
