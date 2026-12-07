/* The probe package: the seventeen `sim_*` entry points of an extracted C package, written by hand
 * against the mock runtime (../mock_lean), for src/protocol_layer/test_protocol_layer.c.
 *
 * It follows the calling convention of code the Lean compiler emits for exported functions: every
 * object argument is consumed (moved into the result or released) and every result is owned by the
 * caller. Its "protocol" is a probe of the interface, not an agreement protocol: every argument a
 * handler receives comes back out through a request handler or `tryReturn`, so that a test can see
 * that each value crossed the interface intact, in both directions:
 *
 *   node_init                  -> next send: "S" n q w, asks_int_max as 8 bytes (little endian)
 *   propose v                  -> next send: "P" v; next asksActivate: (me, "tag-<me>");
 *                                 the asksDeal after that: "tag-<me>"
 *   add_valid_vote v           -> next send: "V" v
 *   handle_msg sender payload  -> next crhCallEval: <sender byte> payload
 *   local_step rand, rand odd  -> next send: "R" rand as 8 bytes
 *   asks_deliv_deal dealer tag -> next asksReconstruct: (dealer, tag);
 *                                 the asksCallEval after that: ((dealer, tag), "data")
 *   asks_deliv_eval d t x v    -> value := <dealer byte> t x, v as 8 bytes
 *   crh_deliv_eval str digest  -> digest := str digest
 *   try_return                 -> some (input value digest) once value and digest are set
 *   mark_returned              -> send returns nothing any more
 */
#include <lean/lean.h>

#include <stdlib.h>
#include <string.h>

enum { F_ME, F_N, F_INPUT, F_OUTBOX, F_ACT, F_RECON, F_EVAL, F_CRH, F_VALUE, F_DIGEST, F_RETURNED, F_COUNT };

/* ---- helpers; "owned" arguments are consumed, "borrowed" ones are not ---- */

static lean_object *bytes_join(const uint8_t *a, size_t alen, const uint8_t *b, size_t blen) {
  lean_object *o = lean_alloc_sarray(1, alen + blen, alen + blen);
  if (alen) memcpy(lean_sarray_cptr(o), a, alen);
  if (blen) memcpy(lean_sarray_cptr(o) + alen, b, blen);
  return o;
}

/* prefix followed by the bytes of the borrowed byte array b */
static lean_object *prefixed(const uint8_t *prefix, size_t plen, lean_object *b) {
  return bytes_join(prefix, plen, lean_sarray_cptr(b), lean_sarray_size(b));
}

static void put_u64(uint8_t out[8], uint64_t v) {
  for (int i = 0; i < 8; i++) out[i] = (uint8_t)(v >> (8 * i));
}

static lean_object *arr_empty(void) { return lean_alloc_array(0, 0); }

/* owned element: an array of that one element */
static lean_object *arr_one(lean_object *v) {
  lean_object *r = lean_alloc_array(1, 1);
  lean_array_set_core(r, 0, v);
  return r;
}

/* borrowed array, owned element: a new array with the element appended */
static lean_object *arr_push(lean_object *arr, lean_object *v) {
  size_t n = lean_array_size(arr);
  lean_object *r = lean_alloc_array(n + 1, n + 1);
  for (size_t i = 0; i < n; i++) {
    lean_object *e = lean_array_get_core(arr, i);
    lean_inc(e);
    lean_array_set_core(r, i, e);
  }
  lean_array_set_core(r, n, v);
  return r;
}

static lean_object *pair(lean_object *a, lean_object *b) {
  lean_object *p = lean_alloc_ctor(0, 2, 0);
  lean_ctor_set(p, 0, a);
  lean_ctor_set(p, 1, b);
  return p;
}

/* owned state, owned value: the state with field idx replaced */
static lean_object *st_with(lean_object *st, unsigned idx, lean_object *v) {
  lean_object *r = lean_alloc_ctor(0, F_COUNT, 0);
  for (unsigned i = 0; i < F_COUNT; i++) {
    if (i == idx) {
      lean_ctor_set(r, i, v);
    } else {
      lean_object *f = lean_ctor_get(st, i);
      lean_inc(f);
      lean_ctor_set(r, i, f);
    }
  }
  lean_dec(st);
  return r;
}

/* owned state, owned payload: the state with the payload appended to its outbox */
static lean_object *st_emit(lean_object *st, lean_object *payload) {
  return st_with(st, F_OUTBOX, arr_push(lean_ctor_get(st, F_OUTBOX), payload));
}

static lean_object *own_tag(lean_object *st) {
  uint8_t digit = (uint8_t)('0' + lean_unbox(lean_ctor_get(st, F_ME)) % 10);
  return bytes_join((const uint8_t *)"tag-", 4, &digit, 1);
}

/* ---- the root initializer ---- */

lean_object *initialize_mock_Probe(uint8_t builtin);
lean_object *initialize_mock_Probe(uint8_t builtin) {
  mock_lean_note(builtin ? "root_initializer(builtin)" : "root_initializer");
  if (getenv("MOCK_PROBE_INIT_FAILS")) return lean_io_result_mk_error(lean_box(0));
  return lean_io_result_mk_ok(lean_box(0));
}

/* ---- the entry points (prototypes as in driver/sim_abi.h) ---- */

lean_object *sim_session_new(uint64_t n, uint64_t q, uint64_t w, uint64_t asks_int_max);
lean_object *sim_node_init(lean_object *S, uint64_t nid);
lean_object *sim_add_valid_vote(lean_object *S, uint64_t nid, lean_object *value, lean_object *st);
lean_object *sim_propose(lean_object *S, uint64_t nid, lean_object *value, lean_object *st);
lean_object *sim_handle_msg(lean_object *S, uint64_t nid, uint64_t sender, lean_object *payload, lean_object *st);
lean_object *sim_local_step(lean_object *S, uint64_t nid, lean_object *st, uint64_t rand);
lean_object *sim_send(lean_object *S, uint64_t nid, lean_object *st);
lean_object *sim_asks_activate(lean_object *S, uint64_t nid, lean_object *st);
lean_object *sim_asks_deal(lean_object *S, uint64_t nid, lean_object *st);
lean_object *sim_asks_reconstruct(lean_object *S, uint64_t nid, lean_object *st);
lean_object *sim_asks_call_eval(lean_object *S, uint64_t nid, lean_object *st);
lean_object *sim_crh_call_eval(lean_object *S, uint64_t nid, lean_object *st);
lean_object *sim_asks_deliv_deal(lean_object *S, uint64_t nid, uint64_t dealer, lean_object *tag, lean_object *st);
lean_object *sim_asks_deliv_eval(lean_object *S, uint64_t nid, uint64_t dealer, lean_object *tag, lean_object *data,
                                 uint64_t value, lean_object *st);
lean_object *sim_crh_deliv_eval(lean_object *S, uint64_t nid, lean_object *str, lean_object *digest32, lean_object *st);
lean_object *sim_try_return(lean_object *S, uint64_t nid, lean_object *st);
lean_object *sim_mark_returned(lean_object *S, uint64_t nid, lean_object *st);

lean_object *sim_session_new(uint64_t n, uint64_t q, uint64_t w, uint64_t asks_int_max) {
  lean_object *s = lean_alloc_ctor(0, 4, 0);
  lean_ctor_set(s, 0, lean_box((size_t)n));
  lean_ctor_set(s, 1, lean_box((size_t)q));
  lean_ctor_set(s, 2, lean_box((size_t)w));
  lean_ctor_set(s, 3, lean_box_uint64(asks_int_max));
  return s;
}

lean_object *sim_node_init(lean_object *S, uint64_t nid) {
  uint8_t hello[12] = {'S', (uint8_t)lean_unbox(lean_ctor_get(S, 0)), (uint8_t)lean_unbox(lean_ctor_get(S, 1)),
                       (uint8_t)lean_unbox(lean_ctor_get(S, 2))};
  put_u64(hello + 4, lean_unbox_uint64(lean_ctor_get(S, 3)));
  lean_object *st = lean_alloc_ctor(0, F_COUNT, 0);
  lean_ctor_set(st, F_ME, lean_box((size_t)nid));
  lean_ctor_set(st, F_N, lean_ctor_get(S, 0));
  lean_ctor_set(st, F_INPUT, lean_box(0));
  lean_ctor_set(st, F_OUTBOX, arr_one(bytes_join(hello, sizeof hello, NULL, 0)));
  lean_ctor_set(st, F_ACT, lean_box(0));
  lean_ctor_set(st, F_RECON, arr_empty());
  lean_ctor_set(st, F_EVAL, arr_empty());
  lean_ctor_set(st, F_CRH, arr_empty());
  lean_ctor_set(st, F_VALUE, lean_box(0));
  lean_ctor_set(st, F_DIGEST, lean_box(0));
  lean_ctor_set(st, F_RETURNED, lean_box(0));
  lean_dec(S);
  return st;
}

lean_object *sim_propose(lean_object *S, uint64_t nid, lean_object *value, lean_object *st) {
  (void)nid;
  lean_dec(S);
  st = st_emit(st, prefixed((const uint8_t *)"P", 1, value));
  st = st_with(st, F_INPUT, value); /* the value moves into the state */
  return st_with(st, F_ACT, lean_box(1));
}

lean_object *sim_add_valid_vote(lean_object *S, uint64_t nid, lean_object *value, lean_object *st) {
  (void)nid;
  lean_dec(S);
  st = st_emit(st, prefixed((const uint8_t *)"V", 1, value));
  lean_dec(value);
  return st;
}

lean_object *sim_handle_msg(lean_object *S, uint64_t nid, uint64_t sender, lean_object *payload, lean_object *st) {
  (void)nid;
  lean_dec(S);
  uint8_t from = (uint8_t)sender;
  lean_object *str = prefixed(&from, 1, payload);
  lean_dec(payload);
  return st_with(st, F_CRH, arr_push(lean_ctor_get(st, F_CRH), str));
}

lean_object *sim_local_step(lean_object *S, uint64_t nid, lean_object *st, uint64_t rand) {
  (void)nid;
  lean_dec(S);
  if (!(rand & 1)) return st;
  uint8_t msg[9] = {'R'};
  put_u64(msg + 1, rand);
  return st_emit(st, bytes_join(msg, sizeof msg, NULL, 0));
}

lean_object *sim_send(lean_object *S, uint64_t nid, lean_object *st) {
  (void)nid;
  lean_dec(S);
  if (lean_unbox(lean_ctor_get(st, F_RETURNED))) return pair(st, arr_empty());
  lean_object *out = lean_ctor_get(st, F_OUTBOX);
  lean_inc(out);
  return pair(st_with(st, F_OUTBOX, arr_empty()), out);
}

lean_object *sim_asks_activate(lean_object *S, uint64_t nid, lean_object *st) {
  lean_dec(S);
  if (lean_unbox(lean_ctor_get(st, F_ACT)) != 1) return pair(st, arr_empty());
  lean_object *deal = pair(lean_box_uint64(nid), own_tag(st));
  return pair(st_with(st, F_ACT, lean_box(2)), arr_one(deal));
}

lean_object *sim_asks_deal(lean_object *S, uint64_t nid, lean_object *st) {
  (void)nid;
  lean_dec(S);
  if (lean_unbox(lean_ctor_get(st, F_ACT)) != 2) return pair(st, arr_empty());
  lean_object *tags = arr_one(own_tag(st));
  return pair(st_with(st, F_ACT, lean_box(3)), tags);
}

lean_object *sim_asks_deliv_deal(lean_object *S, uint64_t nid, uint64_t dealer, lean_object *tag, lean_object *st) {
  (void)nid;
  lean_dec(S);
  lean_object *deal = pair(lean_box_uint64(dealer), tag); /* the tag moves into the deal */
  return st_with(st, F_RECON, arr_push(lean_ctor_get(st, F_RECON), deal));
}

lean_object *sim_asks_reconstruct(lean_object *S, uint64_t nid, lean_object *st) {
  (void)nid;
  lean_dec(S);
  lean_object *deals = lean_ctor_get(st, F_RECON);
  lean_inc(deals);
  /* the deals asked for are evaluated by the next asksCallEval */
  lean_object *evals = lean_ctor_get(st, F_EVAL);
  lean_inc(evals);
  for (size_t i = 0; i < lean_array_size(deals); i++) {
    lean_object *d = lean_array_get_core(deals, i);
    lean_inc(d);
    lean_object *more = arr_push(evals, d);
    lean_dec(evals);
    evals = more;
  }
  st = st_with(st, F_EVAL, evals);
  return pair(st_with(st, F_RECON, arr_empty()), deals);
}

lean_object *sim_asks_call_eval(lean_object *S, uint64_t nid, lean_object *st) {
  (void)nid;
  lean_dec(S);
  lean_object *deals = lean_ctor_get(st, F_EVAL);
  size_t n = lean_array_size(deals);
  lean_object *out = lean_alloc_array(n, n);
  for (size_t i = 0; i < n; i++) {
    lean_object *d = lean_array_get_core(deals, i);
    lean_inc(d);
    lean_array_set_core(out, i, pair(d, bytes_join((const uint8_t *)"data", 4, NULL, 0)));
  }
  return pair(st_with(st, F_EVAL, arr_empty()), out);
}

lean_object *sim_crh_call_eval(lean_object *S, uint64_t nid, lean_object *st) {
  (void)nid;
  lean_dec(S);
  lean_object *strs = lean_ctor_get(st, F_CRH);
  lean_inc(strs);
  return pair(st_with(st, F_CRH, arr_empty()), strs);
}

lean_object *sim_asks_deliv_eval(lean_object *S, uint64_t nid, uint64_t dealer, lean_object *tag, lean_object *data,
                                 uint64_t value, lean_object *st) {
  (void)nid;
  lean_dec(S);
  uint8_t from = (uint8_t)dealer, num[8];
  put_u64(num, value);
  lean_object *a = prefixed(&from, 1, tag);
  lean_object *b = bytes_join(lean_sarray_cptr(a), lean_sarray_size(a), lean_sarray_cptr(data), lean_sarray_size(data));
  lean_object *c = bytes_join(lean_sarray_cptr(b), lean_sarray_size(b), num, 8);
  lean_dec(a);
  lean_dec(b);
  lean_dec(tag);
  lean_dec(data);
  return st_with(st, F_VALUE, c);
}

lean_object *sim_crh_deliv_eval(lean_object *S, uint64_t nid, lean_object *str, lean_object *digest32, lean_object *st) {
  (void)nid;
  lean_dec(S);
  lean_object *d = bytes_join(lean_sarray_cptr(str), lean_sarray_size(str), lean_sarray_cptr(digest32), lean_sarray_size(digest32));
  lean_dec(str);
  lean_dec(digest32);
  return st_with(st, F_DIGEST, d);
}

lean_object *sim_try_return(lean_object *S, uint64_t nid, lean_object *st) {
  (void)nid;
  lean_dec(S);
  lean_object *v = lean_ctor_get(st, F_VALUE), *d = lean_ctor_get(st, F_DIGEST), *in = lean_ctor_get(st, F_INPUT);
  lean_object *res = lean_box(0); /* none */
  if (!lean_is_scalar(v) && !lean_is_scalar(d)) {
    lean_object *head = lean_is_scalar(in) ? bytes_join(NULL, 0, NULL, 0) : prefixed(NULL, 0, in);
    lean_object *mid = bytes_join(lean_sarray_cptr(head), lean_sarray_size(head), lean_sarray_cptr(v), lean_sarray_size(v));
    lean_object *all = bytes_join(lean_sarray_cptr(mid), lean_sarray_size(mid), lean_sarray_cptr(d), lean_sarray_size(d));
    lean_dec(head);
    lean_dec(mid);
    res = lean_alloc_ctor(1, 1, 0); /* some */
    lean_ctor_set(res, 0, all);
  }
  lean_dec(st); /* the state is consumed like every other argument */
  return res;
}

lean_object *sim_mark_returned(lean_object *S, uint64_t nid, lean_object *st) {
  (void)nid;
  lean_dec(S);
  return st_with(st, F_RETURNED, lean_box(1));
}
