/* realnode: one node of a protocol as a real process (src/test/README.md, "Validation on real
 * machines"). It loads a protocol library through the driver the simulator uses and drives it with the
 * simulator's step rule, but on a real network and a real clock:
 *
 *   step        one handler call (an input, a delivered message, a functionality callback) followed
 *               by one poll cycle; with an empty inbox, a bare poll cycle every poll period
 *   outputs     released when the calls return: every payload goes to every other node over TCP and
 *               to the node's own inbox; functionality requests go to the local secret-sharing and
 *               hash rules below
 *   functionality  secret sharing and hashing have no implementation in the framework. Each node
 *               plays them with the rules of src/resource_models/functionality: a sharing is
 *               `rounds` rounds of broadcasts (a round completes with the datagrams of q nodes), a
 *               reconstruction request is one broadcast, a hash is SHA-256. One rule differs: a node
 *               reveals a deal when it has itself the requests of w nodes, because no node knows what
 *               has reached the others.
 *
 * Nothing here depends on a protocol: the process sees opaque states and payloads.
 *
 * usage: realnode --lib PATH|toy --id I --f F --peers HOST:PORT,HOST:PORT,... --start-at UNIX_NS
 *                 [--seed S] [--input-size 512] [--poll-period-us 5000] [--timeout-s 120]
 *                 [--asks-int-max 4294967296] [--share-bytes 64] [--rounds 3] [--recon-bytes 64]
 *                 [--call-budget-s 60] [--out FILE] [--out-port-base B [--out-port-salt K]]
 * The list of peers has n = 3f + 1 entries, entry I being this node's own listening address. The
 * With --out-port-base the connection to node j leaves from port B + (64 K + j) mod 1024. The
 * process prints (or writes to FILE) one JSON line when it ends. Exit status: 0 committed, 2 timeout
 * or protocol failure, 1 usage or network error. */
#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <netdb.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <poll.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <time.h>
#include <unistd.h>

#include "common/hash.h"
#include "common/rng.h"
#include "common/sigs.h"
#include "common/util.h"
#include "protocol_layer/driver/driver.h"
#include "resource_models/functionality/func.h"

enum frame { F_HELLO = 1, F_PAYLOAD, F_SHARE, F_RECON, F_DONE };

/* ---- clock ---- */
static int64_t now_ns(void) {
  struct timespec t;
  clock_gettime(CLOCK_REALTIME, &t);
  return (int64_t)t.tv_sec * 1000000000LL + t.tv_nsec;
}

/* ---- byte buffers ---- */
struct buf {
  uint8_t *p;
  size_t len, cap, off;
};
static void buf_add(struct buf *b, const void *d, size_t n) {
  if (b->off && b->off == b->len) b->off = b->len = 0;
  if (b->len + n > b->cap) {
    if (b->off) {
      memmove(b->p, b->p + b->off, b->len - b->off);
      b->len -= b->off, b->off = 0;
    }
    while (b->len + n > b->cap) b->cap = b->cap ? 2 * b->cap : 65536;
    b->p = xrealloc(b->p, b->cap);
  }
  if (n) memcpy(b->p + b->len, d, n);
  b->len += n;
}

/* ---- inbox ---- */
enum item_kind { IT_PROPOSE, IT_VOTE, IT_MSG, IT_CB_DEAL, IT_CB_EVAL, IT_CB_CRH };
struct item {
  enum item_kind kind;
  int32_t from;
  uint64_t dealer, value;
  uint8_t *a, *b; /* payload or value or tag or string; data or digest */
  size_t alen, blen;
};
struct queue {
  struct item *v;
  size_t head, n, cap;
};
static void q_push(struct queue *q, struct item it) {
  if (q->n == q->cap) {
    size_t cap = q->cap ? 2 * q->cap : 256;
    struct item *v = xmalloc(cap * sizeof *v);
    for (size_t i = 0; i < q->n; i++) v[i] = q->v[(q->head + i) % q->cap];
    free(q->v);
    q->v = v, q->cap = cap, q->head = 0;
  }
  q->v[(q->head + q->n++) % q->cap] = it;
}
static struct item q_pop(struct queue *q) {
  struct item it = q->v[q->head];
  q->head = (q->head + 1) % q->cap, q->n--;
  return it;
}
static uint8_t *dup_bytes(const void *p, size_t n) {
  uint8_t *d = xmalloc(n ? n : 1);
  if (n) memcpy(d, p, n);
  return d;
}

/* ---- the node ---- */
struct eval {
  uint8_t *data;
  size_t len;
  bool called, delivered;
};
struct deal {
  struct deal *next;
  uint64_t dealer;
  uint8_t *tag;
  size_t taglen;
  bool activated, learned, has_share, requested, exists, revealed;
  uint8_t *sent, *done; /* rounds + 2 flags */
  uint32_t *got;        /* rounds + 2 counters */
  uint8_t *recon_from;  /* n flags */
  int n_recon;
  struct eval *evals;
  size_t n_evals, cap_evals;
};
#define DEAL_BUCKETS 4096

struct peer {
  int out_fd;
  bool connected, done;
  struct sockaddr_in addr;
  struct buf out;
};
struct conn {
  int fd, from;
  struct buf in;
};

static struct {
  int id, n, f, q, w, rounds, out_port_base, out_port_salt;
  size_t share_bytes, recon_bytes, input_size;
  uint64_t seed, asks_int_max;
  struct protocol proto;
  struct rng rng;
  struct peer *peers;
  struct conn *conns;
  size_t n_conns;
  int listen_fd;
  struct queue callbacks, inbox;
  struct deal *deals[DEAL_BUCKETS];
  int64_t start, commit;
  bool committed, failed;
  char fail_reason[200];
  uint8_t value_digest[32];
  /* counters */
  int64_t steps[STEP_KINDS], host_ns[STEP_KINDS];
  int64_t payloads, payload_bytes, share_dg, recon_dg, wire_bytes, msgs_in, deals_made, deals_learned, reveals;
} N;

/* ---- sending ---- */
static void send_frame(int dst, uint8_t type, const void *body, size_t len) {
  struct peer *p = &N.peers[dst];
  uint8_t head[5] = {type, (uint8_t)(len >> 24), (uint8_t)(len >> 16), (uint8_t)(len >> 8), (uint8_t)len};
  buf_add(&p->out, head, 5);
  buf_add(&p->out, body, len);
  N.wire_bytes += (int64_t)(5 + len);
}
static void flush_peer(struct peer *p) {
  while (p->connected && p->out.off < p->out.len) {
    ssize_t k = send(p->out_fd, p->out.p + p->out.off, p->out.len - p->out.off, MSG_NOSIGNAL);
    if (k > 0) p->out.off += (size_t)k;
    else if (k < 0 && (errno == EAGAIN || errno == EWOULDBLOCK)) return;
    else if (k < 0 && errno == EINTR) continue;
    else {
      p->connected = false; /* the peer left; what remains is dropped */
      return;
    }
  }
}
static void broadcast(uint8_t type, const void *body, size_t len) {
  for (int j = 0; j < N.n; j++)
    if (j != N.id) send_frame(j, type, body, len);
}

/* ---- secret sharing, played locally ---- */
static struct deal *deal_get(uint64_t dealer, const uint8_t *tag, size_t taglen, bool create) {
  uint64_t h = bytes_fnv(bytes_fnv(BYTES_FNV_INIT, &dealer, sizeof dealer), tag, taglen) % DEAL_BUCKETS;
  for (struct deal *d = N.deals[h]; d; d = d->next)
    if (d->dealer == dealer && d->taglen == taglen && (taglen == 0 || memcmp(d->tag, tag, taglen) == 0)) return d;
  if (!create) return NULL;
  struct deal *d = xcalloc(1, sizeof *d);
  d->dealer = dealer, d->tag = dup_bytes(tag, taglen), d->taglen = taglen;
  d->sent = xcalloc((size_t)N.rounds + 2, 1), d->done = xcalloc((size_t)N.rounds + 2, 1);
  d->got = xcalloc((size_t)N.rounds + 2, sizeof *d->got);
  d->recon_from = xcalloc((size_t)N.n, 1);
  d->next = N.deals[h], N.deals[h] = d;
  return d;
}
/* a functionality datagram: round, dealer, tag, padded to the configured size */
static void send_func(uint8_t type, const struct deal *d, int round, size_t want) {
  size_t len = 7 + d->taglen;
  if (len < want) len = want;
  uint8_t *b = xcalloc(len, 1);
  b[0] = (uint8_t)round;
  b[1] = (uint8_t)(d->dealer >> 24), b[2] = (uint8_t)(d->dealer >> 16), b[3] = (uint8_t)(d->dealer >> 8), b[4] = (uint8_t)d->dealer;
  b[5] = (uint8_t)(d->taglen >> 8), b[6] = (uint8_t)d->taglen;
  if (d->taglen) memcpy(b + 7, d->tag, d->taglen);
  broadcast(type, b, len);
  if (type == F_SHARE) N.share_dg += N.n - 1;
  else N.recon_dg += N.n - 1;
  free(b);
}
static void try_learn(struct deal *d) {
  if (!d->has_share || !d->activated || d->learned) return;
  d->learned = true;
  N.deals_learned++;
  struct item it = {.kind = IT_CB_DEAL, .dealer = d->dealer, .a = dup_bytes(d->tag, d->taglen), .alen = d->taglen};
  q_push(&N.callbacks, it);
}
static void round_done(struct deal *d, int r);
static void round_send(struct deal *d, int r) {
  if (d->sent[r]) return;
  d->sent[r] = 1;
  send_func(F_SHARE, d, r, N.share_bytes);
  if (++d->got[r] >= (uint32_t)N.q) round_done(d, r);
}
static void round_done(struct deal *d, int r) {
  if (d->done[r]) return;
  d->done[r] = 1;
  if (r < N.rounds) round_send(d, r + 1);
  else d->has_share = true, try_learn(d);
}
static void eval_deliver(struct deal *d, struct eval *e) {
  if (e->delivered) return;
  e->delivered = true;
  struct item it = {.kind = IT_CB_EVAL, .dealer = d->dealer, .a = dup_bytes(d->tag, d->taglen), .alen = d->taglen,
                    .b = dup_bytes(e->data, e->len), .blen = e->len};
  it.value = func_asks_value(N.seed, N.asks_int_max, d->dealer, bytes_of(d->tag, d->taglen), bytes_of(e->data, e->len));
  q_push(&N.callbacks, it);
}
static void try_reveal(struct deal *d) {
  if (d->revealed || !d->exists || d->n_recon < N.w) return;
  d->revealed = true;
  N.reveals++;
  for (size_t k = 0; k < d->n_evals; k++)
    if (d->evals[k].called) eval_deliver(d, &d->evals[k]);
}
static void recon_seen(struct deal *d, int from) {
  if (from < 0 || from >= N.n || d->recon_from[from]) return;
  d->recon_from[from] = 1, d->n_recon++;
  try_reveal(d);
}
static void on_share(int from, const uint8_t *b, size_t len) {
  if (len < 7) return;
  int r = b[0];
  uint64_t dealer = ((uint64_t)b[1] << 24) | ((uint64_t)b[2] << 16) | ((uint64_t)b[3] << 8) | b[4];
  size_t taglen = ((size_t)b[5] << 8) | b[6];
  if (7 + taglen > len || r < 1 || r > N.rounds) return;
  (void)from;
  struct deal *d = deal_get(dealer, b + 7, taglen, true);
  d->exists = true;
  d->got[r]++;
  if (r == 1 || d->got[r] >= (uint32_t)N.q) round_done(d, r);
  try_reveal(d);
}
static void on_recon(int from, const uint8_t *b, size_t len) {
  if (len < 7) return;
  uint64_t dealer = ((uint64_t)b[1] << 24) | ((uint64_t)b[2] << 16) | ((uint64_t)b[3] << 8) | b[4];
  size_t taglen = ((size_t)b[5] << 8) | b[6];
  if (7 + taglen > len) return;
  recon_seen(deal_get(dealer, b + 7, taglen, true), from);
}

static void do_requests(const struct func_requests *q) {
  for (size_t k = 0; k < q->n_activate; k++) {
    struct deal *d = deal_get(q->activate[k].dealer, q->activate[k].tag.ptr, q->activate[k].tag.len, true);
    if (!d->activated) d->activated = true, try_learn(d);
  }
  for (size_t k = 0; k < q->n_deal; k++) {
    struct deal *d = deal_get((uint64_t)N.id, q->deal_tags[k].ptr, q->deal_tags[k].len, false);
    if (!d || !d->activated || d->sent[1]) continue;
    d->exists = true;
    N.deals_made++;
    d->sent[1] = 1;
    send_func(F_SHARE, d, 1, N.share_bytes);
    d->got[1]++;
    round_done(d, 1);
    try_reveal(d);
  }
  for (size_t k = 0; k < q->n_reconstruct; k++) {
    struct deal *d = deal_get(q->reconstruct[k].dealer, q->reconstruct[k].tag.ptr, q->reconstruct[k].tag.len, false);
    if (!d || !d->activated || !d->learned || d->requested) continue;
    d->requested = true;
    send_func(F_RECON, d, 0, N.recon_bytes);
    recon_seen(d, N.id);
  }
  for (size_t k = 0; k < q->n_call_eval; k++) {
    const struct eval_id *e = &q->call_eval[k];
    struct deal *d = deal_get(e->deal.dealer, e->deal.tag.ptr, e->deal.tag.len, false);
    if (!d || !d->requested) continue;
    struct eval *ev = NULL;
    for (size_t i = 0; i < d->n_evals && !ev; i++)
      if (d->evals[i].len == e->data.len && (e->data.len == 0 || memcmp(d->evals[i].data, e->data.ptr, e->data.len) == 0)) ev = &d->evals[i];
    if (!ev) {
      VEC_RESERVE(d->evals, d->n_evals, d->cap_evals);
      ev = &d->evals[d->n_evals++];
      memset(ev, 0, sizeof *ev);
      ev->data = dup_bytes(e->data.ptr, e->data.len), ev->len = e->data.len;
    }
    if (ev->called) continue;
    ev->called = true;
    if (d->revealed) eval_deliver(d, ev);
  }
  for (size_t k = 0; k < q->n_crh; k++) {
    struct item it = {.kind = IT_CB_CRH, .a = dup_bytes(q->crh_eval[k].ptr, q->crh_eval[k].len), .alen = q->crh_eval[k].len};
    it.b = xmalloc(32), it.blen = 32;
    sha256(q->crh_eval[k].ptr, q->crh_eval[k].len, it.b);
    q_push(&N.callbacks, it);
  }
}

/* ---- one step ---- */
static void step(const struct item *it) {
  struct protocol *p = &N.proto;
  struct step_result r;
  enum step_kind kind = STEP_POLL;
  if (!it) {
    step_result_init(&r);
  } else {
    switch (it->kind) {
    case IT_PROPOSE: kind = STEP_INPUT, r = p->propose(p->self, N.id, bytes_of(it->a, it->alen)); break;
    case IT_VOTE: kind = STEP_INPUT, r = p->add_valid_vote(p->self, N.id, bytes_of(it->a, it->alen)); break;
    case IT_MSG: kind = STEP_MSG, r = p->deliver(p->self, N.id, it->from, bytes_of(it->a, it->alen)); break;
    case IT_CB_DEAL: {
      struct deal_id d = {it->dealer, bytes_of(it->a, it->alen)};
      kind = STEP_CALLBACK, r = p->asks_deliv_deal(p->self, N.id, d);
      break;
    }
    case IT_CB_EVAL: {
      struct eval_id e = {{it->dealer, bytes_of(it->a, it->alen)}, bytes_of(it->b, it->blen)};
      kind = STEP_CALLBACK, r = p->asks_deliv_eval(p->self, N.id, e, it->value);
      break;
    }
    default: kind = STEP_CALLBACK, r = p->crh_deliv_eval(p->self, N.id, bytes_of(it->a, it->alen), it->b); break;
    }
  }
  struct step_result pr = p->poll(p->self, N.id, rng_u64(&N.rng));
  step_result_absorb(&r, &pr);
  N.steps[kind]++, N.host_ns[kind] += r.measured_ns;
  if (r.failed && !N.failed) {
    N.failed = true;
    snprintf(N.fail_reason, sizeof N.fail_reason, "%s", r.fail_reason);
  }
  for (size_t k = 0; k < r.n_payloads; k++) {
    struct bytes d = r.payloads[k].data;
    broadcast(F_PAYLOAD, d.ptr, d.len);
    N.payloads++, N.payload_bytes += (int64_t)d.len;
    struct item self = {.kind = IT_MSG, .from = N.id, .a = dup_bytes(d.ptr, d.len), .alen = d.len};
    q_push(&N.inbox, self);
  }
  do_requests(&r.reqs);
  if (r.committed && !N.committed) {
    N.committed = true, N.commit = now_ns();
    sha256(r.value.ptr, r.value.len, N.value_digest);
    broadcast(F_DONE, NULL, 0);
  }
  step_result_free(&r);
}

/* ---- receiving ---- */
static void on_frame(struct conn *c, uint8_t type, const uint8_t *body, size_t len) {
  if (type == F_HELLO) {
    if (len == 4) c->from = (int)(((uint32_t)body[0] << 24) | ((uint32_t)body[1] << 16) | ((uint32_t)body[2] << 8) | body[3]);
    return;
  }
  if (c->from < 0 || c->from >= N.n) return;
  switch (type) {
  case F_PAYLOAD: {
    struct item it = {.kind = IT_MSG, .from = c->from, .a = dup_bytes(body, len), .alen = len};
    q_push(&N.inbox, it);
    N.msgs_in++;
    break;
  }
  case F_SHARE: on_share(c->from, body, len); break;
  case F_RECON: on_recon(c->from, body, len); break;
  case F_DONE: N.peers[c->from].done = true; break;
  default: break;
  }
}
static void read_conn(struct conn *c) {
  uint8_t tmp[65536];
  for (;;) {
    ssize_t k = recv(c->fd, tmp, sizeof tmp, 0);
    if (k > 0) buf_add(&c->in, tmp, (size_t)k);
    else if (k < 0 && errno == EINTR) continue;
    else {
      if (k == 0 || !(errno == EAGAIN || errno == EWOULDBLOCK)) close(c->fd), c->fd = -1;
      break;
    }
    if ((size_t)k < sizeof tmp) break;
  }
  while (c->in.len - c->in.off >= 5) {
    const uint8_t *h = c->in.p + c->in.off;
    size_t len = ((size_t)h[1] << 24) | ((size_t)h[2] << 16) | ((size_t)h[3] << 8) | h[4];
    if (c->in.len - c->in.off < 5 + len) break;
    on_frame(c, h[0], h + 5, len);
    c->in.off += 5 + len;
  }
}

static void set_nonblock(int fd) { fcntl(fd, F_SETFL, fcntl(fd, F_GETFL, 0) | O_NONBLOCK); }
static void tune(int fd) {
  int one = 1;
  setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
}

static void try_connect(int j) {
  struct peer *p = &N.peers[j];
  if (p->connected) return;
  int fd = socket(AF_INET, SOCK_STREAM, 0);
  if (fd < 0) return;
  if (N.out_port_base) { /* a known source port, so that the traffic of this node can be shaped apart */
    int one = 1;
    struct sockaddr_in src = {.sin_family = AF_INET, .sin_addr = {htonl(INADDR_ANY)}};
    src.sin_port = htons((uint16_t)(N.out_port_base + (((unsigned)N.out_port_salt % 16u) * 64u + (unsigned)j) % 1024u));
    setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
    if (bind(fd, (struct sockaddr *)&src, sizeof src) != 0) {
      close(fd);
      return;
    }
  }
  if (connect(fd, (struct sockaddr *)&p->addr, sizeof p->addr) != 0) {
    close(fd);
    return;
  }
  tune(fd), set_nonblock(fd);
  p->out_fd = fd, p->connected = true;
  uint8_t hello[9] = {F_HELLO, 0, 0, 0, 4, (uint8_t)(N.id >> 24), (uint8_t)(N.id >> 16), (uint8_t)(N.id >> 8), (uint8_t)N.id};
  struct buf first = {0};
  buf_add(&first, hello, sizeof hello); /* the hello goes in front of anything queued already */
  buf_add(&first, p->out.p + p->out.off, p->out.len - p->out.off);
  free(p->out.p);
  p->out = first;
}

static const char *arg(int argc, char **argv, const char *name, const char *def) {
  for (int i = 1; i + 1 < argc; i++)
    if (strcmp(argv[i], name) == 0) return argv[i + 1];
  return def;
}

int main(int argc, char **argv) {
  const char *lib_path = arg(argc, argv, "--lib", NULL), *peers = arg(argc, argv, "--peers", NULL);
  const char *start_at = arg(argc, argv, "--start-at", NULL), *out_path = arg(argc, argv, "--out", NULL);
  if (!lib_path || !peers || !start_at || !arg(argc, argv, "--id", NULL) || !arg(argc, argv, "--f", NULL))
    sim_die("usage: realnode --lib PATH|toy --id I --f F --peers HOST:PORT,... --start-at UNIX_NS [options]");
  N.id = atoi(arg(argc, argv, "--id", "0")), N.f = atoi(arg(argc, argv, "--f", "1"));
  N.n = 3 * N.f + 1, N.q = 2 * N.f + 1, N.w = N.f + 1;
  N.seed = strtoull(arg(argc, argv, "--seed", "1"), NULL, 10);
  N.input_size = (size_t)atol(arg(argc, argv, "--input-size", "512"));
  N.asks_int_max = strtoull(arg(argc, argv, "--asks-int-max", "4294967296"), NULL, 10);
  N.share_bytes = (size_t)atol(arg(argc, argv, "--share-bytes", "64"));
  N.recon_bytes = (size_t)atol(arg(argc, argv, "--recon-bytes", "64"));
  N.rounds = atoi(arg(argc, argv, "--rounds", "3"));
  N.out_port_base = atoi(arg(argc, argv, "--out-port-base", "0")), N.out_port_salt = atoi(arg(argc, argv, "--out-port-salt", "0"));
  int64_t period = atoll(arg(argc, argv, "--poll-period-us", "5000")) * 1000;
  int64_t timeout = atoll(arg(argc, argv, "--timeout-s", "120")) * 1000000000LL;
  N.start = atoll(start_at);
  if (N.id < 0 || N.id >= N.n || N.rounds < 1 || period <= 0) sim_die("realnode: bad --id, --rounds or --poll-period-us");

  /* peers */
  N.peers = xcalloc((size_t)N.n, sizeof *N.peers);
  char *list = xstrdup(peers), *parts[4096];
  size_t np = str_split(list, ',', parts, 4096);
  if ((int)np != N.n) sim_die("realnode: --peers has %zu entries, n = 3f + 1 = %d are needed", np, N.n);
  int my_port = 0;
  for (int j = 0; j < N.n; j++) {
    char *colon = strrchr(parts[j], ':');
    if (!colon) sim_die("realnode: peer \"%s\" is not HOST:PORT", parts[j]);
    *colon = 0;
    N.peers[j].addr.sin_family = AF_INET, N.peers[j].addr.sin_port = htons((uint16_t)atoi(colon + 1));
    if (inet_pton(AF_INET, parts[j], &N.peers[j].addr.sin_addr) != 1) sim_die("realnode: \"%s\" is not an IPv4 address", parts[j]);
    if (j == N.id) my_port = atoi(colon + 1);
  }

  /* protocol */
  char err[512];
  struct protocol_lib *lib = protocol_lib_open(lib_path, err, sizeof err);
  if (!lib) sim_die("realnode: %s", err);
  struct driver_opts opts = {.call_budget_ns = atoll(arg(argc, argv, "--call-budget-s", "60")) * 1000000000LL, .max_payload = 1 << 20};
  struct protocol_session *session = protocol_session_new(lib, N.n, N.q, N.w, N.asks_int_max);
  if (!session) sim_die("realnode: the library gave no session");
  N.proto = driver_create(session, &opts);
  N.proto.node_init(N.proto.self, N.id);
  rng_seed(&N.rng, rng_derive(N.seed, (uint64_t)N.id, STREAM_PROTOCOL));

  /* network: listen, then connect to every other node until the start time */
  N.listen_fd = socket(AF_INET, SOCK_STREAM, 0);
  int one = 1;
  setsockopt(N.listen_fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
  struct sockaddr_in me = {.sin_family = AF_INET, .sin_port = htons((uint16_t)my_port), .sin_addr = {htonl(INADDR_ANY)}};
  if (bind(N.listen_fd, (struct sockaddr *)&me, sizeof me) != 0 || listen(N.listen_fd, 256) != 0) sim_die("realnode: cannot listen on port %d: %s", my_port, strerror(errno));
  set_nonblock(N.listen_fd);
  N.conns = xcalloc((size_t)N.n * 2 + 8, sizeof *N.conns);

  bool inputs_given = false;
  int64_t next_tick = N.start + period, last_connect = 0;
  struct pollfd *fds = xcalloc((size_t)N.n * 3 + 16, sizeof *fds);
  int status = 2;
  for (;;) {
    int64_t now = now_ns();
    if (now - last_connect > 20000000LL) { /* retry missing connections every 20 ms */
      last_connect = now;
      for (int j = 0; j < N.n; j++)
        if (j != N.id) try_connect(j);
    }
    if (!inputs_given && now >= N.start) {
      inputs_given = true;
      uint8_t *v = xmalloc(N.input_size ? N.input_size : 1);
      sim_distinct_value((uint64_t)N.id, v, N.input_size);
      struct item prop = {.kind = IT_PROPOSE, .a = dup_bytes(v, N.input_size), .alen = N.input_size};
      q_push(&N.inbox, prop);
      for (int j = 0; j < N.n; j++) {
        sim_distinct_value((uint64_t)j, v, N.input_size);
        struct item vote = {.kind = IT_VOTE, .a = dup_bytes(v, N.input_size), .alen = N.input_size};
        q_push(&N.inbox, vote);
      }
      free(v);
    }
    /* steps: callbacks first, then messages and inputs, one item per step */
    int budget = 64; /* look at the sockets again after some steps */
    while (inputs_given && budget-- > 0 && (N.callbacks.n || N.inbox.n) && !N.failed) {
      struct item it = N.callbacks.n ? q_pop(&N.callbacks) : q_pop(&N.inbox);
      step(&it);
      free(it.a), free(it.b);
    }
    now = now_ns();
    if (inputs_given && !N.callbacks.n && !N.inbox.n && now >= next_tick && !N.failed) {
      step(NULL);
      while (next_tick <= now) next_tick += period;
    }
    for (int j = 0; j < N.n; j++)
      if (j != N.id) flush_peer(&N.peers[j]);

    /* end: committed and every other node said so, with nothing left to send; or failure; or timeout */
    bool all_done = N.committed, drained = true;
    for (int j = 0; j < N.n; j++)
      if (j != N.id) {
        if (!N.peers[j].done) all_done = false;
        if (N.peers[j].connected && N.peers[j].out.off < N.peers[j].out.len) drained = false;
      }
    if (all_done && drained) {
      status = 0;
      break;
    }
    if (N.failed || now - N.start > timeout) break;

    /* wait for the network or the next tick */
    size_t nf = 0;
    fds[nf].fd = N.listen_fd, fds[nf++].events = POLLIN;
    size_t first_conn = nf;
    for (size_t k = 0; k < N.n_conns; k++) fds[nf].fd = N.conns[k].fd, fds[nf++].events = POLLIN;
    size_t first_peer = nf;
    for (int j = 0; j < N.n; j++) {
      struct peer *p = &N.peers[j];
      fds[nf].fd = (j != N.id && p->connected && p->out.off < p->out.len) ? p->out_fd : -1;
      fds[nf++].events = POLLOUT;
    }
    int wait_ms = 0;
    if (!(inputs_given && (N.callbacks.n || N.inbox.n))) {
      int64_t until = inputs_given ? next_tick : (N.start < next_tick ? N.start : next_tick);
      int64_t d = until - now_ns();
      wait_ms = d <= 0 ? 0 : (int)((d + 999999) / 1000000);
      if (wait_ms > 20) wait_ms = 20;
    }
    if (poll(fds, (nfds_t)nf, wait_ms) < 0 && errno != EINTR) sim_die("realnode: poll: %s", strerror(errno));
    if (fds[0].revents & POLLIN) {
      for (;;) {
        int fd = accept(N.listen_fd, NULL, NULL);
        if (fd < 0) break;
        if (N.n_conns >= (size_t)N.n * 2 + 8) {
          close(fd);
          continue;
        }
        tune(fd), set_nonblock(fd);
        N.conns[N.n_conns].fd = fd, N.conns[N.n_conns].from = -1, N.n_conns++;
      }
    }
    for (size_t k = 0; k < first_peer - first_conn; k++)
      if (N.conns[k].fd >= 0 && (fds[first_conn + k].revents & (POLLIN | POLLHUP | POLLERR))) read_conn(&N.conns[k]);
  }

  /* the record */
  struct strbuf sb = {0};
  char hex[65];
  bytes_hex(bytes_of(N.value_digest, 32), 32, hex, sizeof hex);
  strbuf_addf(&sb, "{\"id\": %d, \"n\": %d, \"f\": %d, \"committed\": %s, \"latency_ns\": %lld, \"value_sha256\": \"%s\", ", N.id, N.n, N.f,
              N.committed ? "true" : "false", (long long)(N.committed ? N.commit - N.start : -1), N.committed ? hex : "");
  strbuf_addf(&sb, "\"failed\": %s, \"reason\": ", N.failed ? "true" : "false");
  strbuf_add_json(&sb, N.failed ? N.fail_reason : (N.committed ? "done" : "timeout"));
  strbuf_addf(&sb, ", \"steps\": {\"input\": %lld, \"msg\": %lld, \"callback\": %lld, \"poll\": %lld}", (long long)N.steps[STEP_INPUT],
              (long long)N.steps[STEP_MSG], (long long)N.steps[STEP_CALLBACK], (long long)N.steps[STEP_POLL]);
  strbuf_addf(&sb, ", \"host_ns\": {\"input\": %lld, \"msg\": %lld, \"callback\": %lld, \"poll\": %lld}", (long long)N.host_ns[STEP_INPUT],
              (long long)N.host_ns[STEP_MSG], (long long)N.host_ns[STEP_CALLBACK], (long long)N.host_ns[STEP_POLL]);
  strbuf_addf(&sb, ", \"payloads\": %lld, \"payload_bytes\": %lld, \"share_dg\": %lld, \"recon_dg\": %lld, \"wire_bytes\": %lld",
              (long long)N.payloads, (long long)N.payload_bytes, (long long)N.share_dg, (long long)N.recon_dg, (long long)N.wire_bytes);
  strbuf_addf(&sb, ", \"msgs_in\": %lld, \"deals\": %lld, \"deals_learned\": %lld, \"reveals\": %lld}\n", (long long)N.msgs_in,
              (long long)N.deals_made, (long long)N.deals_learned, (long long)N.reveals);
  if (out_path) file_write(out_path, sb.s);
  else fputs(sb.s, stdout);
  fflush(stdout);
  _exit(N.committed && !N.failed ? status : 2);
}
