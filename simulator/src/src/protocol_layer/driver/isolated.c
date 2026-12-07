#include "protocol_layer/driver/isolated.h"

#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <poll.h>
#include <signal.h>
#include <stdarg.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>
#ifdef __linux__
#include <sys/prctl.h>
#include <sys/syscall.h>
#endif

#include "common/util.h"
#include "protocol_layer/driver/confine.h"

/* ---- the exchange between the stub and a host ----
 *
 * One stream socket per host. Both directions carry frames: a header and `len` bytes. The engine
 * sends one request and waits for one answer, so a host never holds more than one frame.
 *
 *   engine                         host
 *                                  HELLO version           the host program runs
 *   START session, node, limits
 *                                  PROTOCOL | SETUP_ERROR  the library is loaded and its runtime is up:
 *                                                          from here on, code of the protocol runs
 *                                  READY | SETUP_ERROR     session open, state created
 *   a handler, or POLL rand
 *                                  RESULT                  what the in-process driver returned
 *   STOP
 *                                  STOPPED live states     the host exits
 *
 * Integers are 64 bits in host byte order (both ends are the same program on the same machine); a
 * byte string is its length and its bytes. */

#define FRAME_MAGIC 0x314d4953u /* "SIM1" */
#define HOST_VERSION 1
#define HOST_FD 3 /* where a host finds its socket */

/* The longest answer a host may give to one request. Nothing in the simulator bounds the outputs of a
 * step; this only keeps a host from making the engine allocate without end. */
#define MAX_RESULT ((uint64_t)256 << 20)

enum { OP_START = 1, OP_PROPOSE, OP_VALID_VOTE, OP_DELIVER, OP_DELIV_DEAL, OP_DELIV_EVAL, OP_DELIV_CRH, OP_POLL, OP_STOP };
enum { RE_HELLO = 101, RE_READY, RE_SETUP_ERROR, RE_RESULT, RE_STOPPED, RE_PROTOCOL };

struct frame {
  uint32_t magic;
  uint32_t op;
  uint64_t len; /* bytes that follow */
};

struct buf {
  uint8_t *p;
  size_t len, cap;
};

static void buf_room(struct buf *b, size_t more) {
  if (b->len + more <= b->cap) return;
  size_t cap = b->cap ? b->cap : 4096;
  while (cap < b->len + more) cap *= 2;
  b->p = xrealloc(b->p, cap);
  b->cap = cap;
}

static void buf_put(struct buf *b, const void *p, size_t n) {
  buf_room(b, n);
  if (n) memcpy(b->p + b->len, p, n);
  b->len += n;
}

static void buf_u64(struct buf *b, uint64_t v) { buf_put(b, &v, sizeof v); }

static void buf_bytes(struct buf *b, struct bytes x) {
  buf_u64(b, x.len);
  buf_put(b, x.ptr, x.len);
}

/* Starts a frame; buf_close completes its header. */
static void buf_open(struct buf *b, uint32_t op) {
  struct frame f = {FRAME_MAGIC, op, 0};
  b->len = 0;
  buf_put(b, &f, sizeof f);
}

static void buf_close(struct buf *b) {
  uint64_t len = b->len - sizeof(struct frame);
  memcpy(b->p + offsetof(struct frame, len), &len, sizeof len);
}

static void buf_free(struct buf *b) {
  free(b->p);
  memset(b, 0, sizeof *b);
}

/* A reader over the body of a frame. Reading past the end sets `bad` and yields zeros. */
struct rd {
  const uint8_t *p, *end;
  bool bad;
};

static uint64_t rd_u64(struct rd *r) {
  uint64_t v = 0;
  if (r->bad || (size_t)(r->end - r->p) < sizeof v) {
    r->bad = true;
    return 0;
  }
  memcpy(&v, r->p, sizeof v);
  r->p += sizeof v;
  return v;
}

static struct bytes rd_take(struct rd *r, uint64_t len) {
  if (r->bad || len > (uint64_t)(r->end - r->p)) {
    r->bad = true;
    return bytes_of(NULL, 0);
  }
  struct bytes b = bytes_of(r->p, (size_t)len);
  r->p += len;
  return b;
}

static struct bytes rd_bytes(struct rd *r) { return rd_take(r, rd_u64(r)); }

static struct bytes rd_rest(struct rd *r) { return rd_take(r, r->bad ? 0 : (uint64_t)(r->end - r->p)); }

/* The body of the frame held by `in`. */
static struct rd rd_of(const struct buf *in) {
  struct rd r = {in->p + sizeof(struct frame), in->p + in->len, false};
  return r;
}

/* ============================== the stub: the engine's side ============================== */

enum { IO_OK = 0, IO_CLOSED = -1, IO_TIMEOUT = -2, IO_BAD = -3 };
#define NO_DEADLINE INT64_MAX

enum host_state {
  H_NONE,     /* node_init was not called */
  H_STARTING, /* started; its READY was not read yet */
  H_READY,
  H_FAILED,   /* every call of the node repeats `why` */
  H_GONE      /* dropped: the node does nothing */
};

struct host {
  enum host_state state;
  pid_t pid;
  int fd;          /* the socket */
  int outfd;       /* what the host writes to its standard output and error */
  struct buf said; /* the last SAID_MAX bytes of it */
  bool committed;  /* its tryReturn gave a value; it is not asked again */
  char why[200];
};

/* How much of a host's output is kept. */
#define SAID_MAX 16384

struct isolated {
  struct isolated_opts o;
  char *host_program, *library;
  int n;
  struct host *hosts;
  struct buf out, in;
  int64_t start_ns, request_ns, stop_ns; /* how long a host may take; 0 = as long as it needs */
};

static char setup_error[400];
static int64_t leaks;

const char *driver_isolated_take_setup_error(void) {
  static char taken[sizeof setup_error];
  if (!setup_error[0]) return NULL;
  memcpy(taken, setup_error, sizeof taken);
  setup_error[0] = 0;
  return taken;
}

int64_t driver_isolated_take_leaks(void) {
  int64_t l = leaks;
  leaks = 0;
  return l;
}

static void set_setup_error(const char *fmt, ...) __attribute__((format(printf, 1, 2)));
static void set_setup_error(const char *fmt, ...) {
  if (setup_error[0]) return;
  va_list ap;
  va_start(ap, fmt);
  vsnprintf(setup_error, sizeof setup_error, fmt, ap);
  va_end(ap);
}

static int64_t deadline_in(int64_t ns) { return ns > 0 ? wall_ns() + ns : NO_DEADLINE; }

/* Waits until the socket can be read or written. */
static int io_wait(int fd, short events, int64_t deadline) {
  for (;;) {
    int ms = -1;
    if (deadline != NO_DEADLINE) {
      int64_t left = deadline - wall_ns();
      if (left <= 0) return IO_TIMEOUT;
      ms = left / 1000000 >= INT_MAX ? INT_MAX : (int)(left / 1000000) + 1;
    }
    struct pollfd p = {fd, events, 0};
    int rc = poll(&p, 1, ms);
    if (rc > 0) return IO_OK;
    if (rc < 0 && errno != EINTR) return IO_CLOSED;
  }
}

static int io_send(int fd, const struct buf *out, int64_t deadline) {
  const uint8_t *p = out->p;
  size_t n = out->len;
  while (n) {
    ssize_t k = send(fd, p, n, MSG_NOSIGNAL | MSG_DONTWAIT);
    if (k > 0) {
      p += k, n -= (size_t)k;
    } else if (k < 0 && errno == EINTR) {
    } else if (k < 0 && (errno == EAGAIN || errno == EWOULDBLOCK)) {
      int w = io_wait(fd, POLLOUT, deadline);
      if (w != IO_OK) return w;
    } else {
      return IO_CLOSED;
    }
  }
  return IO_OK;
}

/* Appends exactly n received bytes to `in`. Memory is taken as the bytes arrive, not as a header
 * announces them. */
static int io_fill(int fd, struct buf *in, size_t n, int64_t deadline) {
  while (n) {
    size_t room = n > in->len + 65536 ? in->len + 65536 : n;
    buf_room(in, room);
    ssize_t k = recv(fd, in->p + in->len, room, MSG_DONTWAIT);
    if (k > 0) {
      in->len += (size_t)k, n -= (size_t)k;
    } else if (k == 0) {
      return IO_CLOSED;
    } else if (errno == EINTR) {
    } else if (errno == EAGAIN || errno == EWOULDBLOCK) {
      int w = io_wait(fd, POLLIN, deadline);
      if (w != IO_OK) return w;
    } else {
      return IO_CLOSED;
    }
  }
  return IO_OK;
}

/* Receives one frame into `in`, and not a byte more: a host may have sent the next one already. */
static int io_recv(int fd, struct buf *in, int64_t deadline, uint32_t *op) {
  struct frame f;
  in->len = 0;
  int rc = io_wait(fd, POLLIN, deadline); /* the answer is never there yet */
  if (rc == IO_OK) rc = io_fill(fd, in, sizeof f, deadline);
  if (rc != IO_OK) return rc;
  memcpy(&f, in->p, sizeof f);
  if (f.magic != FRAME_MAGIC || f.len > MAX_RESULT) return IO_BAD;
  *op = f.op;
  return io_fill(fd, in, (size_t)f.len, deadline);
}

/* Closes every descriptor from `low` up. */
static void close_from(int low) {
#if defined(__linux__) && defined(SYS_close_range)
  if (syscall(SYS_close_range, (unsigned)low, ~0U, 0U) == 0) return;
#endif
  long max = sysconf(_SC_OPEN_MAX);
  if (max < 0 || max > 65536) max = 65536;
  for (int fd = low; fd < max; fd++) close(fd);
}

/* Waits for a process that is expected to end. If it has not ended after `patience_ns` it is killed;
 * returns whether it ended by itself. */
static bool reap(pid_t pid, int64_t patience_ns, int *status) {
  int64_t until = wall_ns() + patience_ns;
  long nap = 50000;
  *status = 0;
  for (;;) {
    pid_t rc = waitpid(pid, status, WNOHANG);
    if (rc == pid) return true;
    if (rc < 0 && errno != EINTR) return true; /* reaped elsewhere: nothing is known about it */
    if (wall_ns() >= until) break;
    struct timespec ts = {0, nap};
    nanosleep(&ts, NULL);
    if (nap < 20000000) nap *= 2;
  }
  kill(pid, SIGKILL);
  while (waitpid(pid, status, 0) < 0 && errno == EINTR) {
  }
  return false;
}

/* Takes what the host has written to its output streams. Each host writes into a pipe of its own,
 * which only the engine reads: nothing a node writes can be read by another node. The pipe does not
 * block: a host that writes faster than it is asked loses output, not time. */
static void host_drain(struct host *h) {
  char chunk[4096];
  while (h->outfd >= 0) {
    ssize_t k = read(h->outfd, chunk, sizeof chunk);
    if (k > 0) {
      if (h->said.len + (size_t)k > SAID_MAX) { /* keep the end */
        size_t drop = h->said.len + (size_t)k - SAID_MAX;
        if (drop > h->said.len) drop = h->said.len;
        memmove(h->said.p, h->said.p + drop, h->said.len - drop);
        h->said.len -= drop;
      }
      buf_put(&h->said, chunk, (size_t)k);
    } else if (k == 0) { /* the host and its output are gone */
      close(h->outfd);
      h->outfd = -1;
    } else if (errno != EINTR) {
      return; /* nothing more for now */
    }
  }
}

static void host_kill(struct host *h) {
  int status;
  if (h->pid > 0) reap(h->pid, 0, &status);
  if (h->fd >= 0) close(h->fd);
  h->pid = 0, h->fd = -1;
  host_drain(h);
}

static void printable(char *s) {
  for (; *s; s++)
    if ((unsigned char)*s < 0x20 || (unsigned char)*s > 0x7e) *s = '?';
}

/* The last non-empty line the host wrote (at most 150 characters), or NULL. */
static char *last_words(const struct host *h) {
  const char *text = (const char *)h->said.p, *end = text + h->said.len;
  while (end > text && (end[-1] == '\n' || end[-1] == '\r' || end[-1] == ' ' || end[-1] == 0)) end--;
  const char *begin = end;
  while (begin > text && begin[-1] != '\n' && begin[-1] != 0) begin--;
  if (begin == end) return NULL;
  size_t len = (size_t)(end - begin) > 150 ? 150 : (size_t)(end - begin);
  char *line = xmalloc(len + 1);
  memcpy(line, begin, len);
  line[len] = 0;
  printable(line);
  return line;
}

/* The host of node i can no longer be used: `rc` says what went wrong in the exchange. */
static void host_failed(struct isolated *d, sim_node i, int rc, bool starting) {
  struct host *h = &d->hosts[i];
  int status = 0;
  bool ended = true;
  if (h->pid > 0) ended = reap(h->pid, rc == IO_CLOSED ? 2000000000 : 0, &status);
  if (h->fd >= 0) close(h->fd);
  h->pid = 0, h->fd = -1, h->state = H_FAILED;
  host_drain(h);
  if (rc == IO_TIMEOUT) {
    snprintf(h->why, sizeof h->why, "call_budget: node %d did not %s within %.1f s", (int)i, starting ? "start" : "answer",
             (double)(starting ? d->start_ns : d->request_ns) / 1e9);
    return;
  }
  if (rc == IO_BAD) {
    snprintf(h->why, sizeof h->why, "the process of node %d sent a malformed result", (int)i);
    return;
  }
  char what[100];
  if (!ended) snprintf(what, sizeof what, "the process of node %d closed its connection", (int)i);
  else if (WIFEXITED(status) && WEXITSTATUS(status) == DRIVER_EXIT_BUDGET) snprintf(what, sizeof what, "call_budget: a handler call of node %d did not return", (int)i);
  else if (WIFEXITED(status) && WEXITSTATUS(status) == CONFINE_EXIT) snprintf(what, sizeof what, "the protocol code of node %d reached outside its process", (int)i);
  else if (WIFEXITED(status) && WEXITSTATUS(status) == 1) snprintf(what, sizeof what, "the protocol code of node %d aborted (a Lean panic exits the process)", (int)i);
  else if (WIFEXITED(status)) snprintf(what, sizeof what, "the process of node %d exited with status %d", (int)i, WEXITSTATUS(status));
  else if (WIFSIGNALED(status)) snprintf(what, sizeof what, "the process of node %d was killed by signal %d", (int)i, WTERMSIG(status));
  else snprintf(what, sizeof what, "the process of node %d ended", (int)i);
  char *line = last_words(h);
  snprintf(h->why, sizeof h->why, "%s%s%s", what, line ? ": " : "", line ? line : "");
  free(line);
}

/* The simulator, not the protocol, could not start the host of node i. */
static void host_broken(struct isolated *d, sim_node i, const char *why) {
  struct host *h = &d->hosts[i];
  host_kill(h);
  h->state = H_FAILED;
  set_setup_error("%s", why);
  snprintf(h->why, sizeof h->why, "the simulator could not start the process of node %d: %s", (int)i, why);
}

static void i_node_init(void *self, sim_node i) {
  struct isolated *d = self;
  if (i < 0 || i >= d->n || d->hosts[i].state != H_NONE) return;
  struct host *h = &d->hosts[i];
  char why[300];
  if (setup_error[0]) { /* it failed once: it would fail again */
    host_broken(d, i, setup_error);
    return;
  }
  int sv[2], out[2];
  if (socketpair(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0, sv) != 0) {
    snprintf(why, sizeof why, "socketpair: %s", strerror(errno));
    host_broken(d, i, why);
    return;
  }
  if (pipe2(out, O_CLOEXEC | O_NONBLOCK) != 0) {
    snprintf(why, sizeof why, "pipe: %s", strerror(errno));
    close(sv[0]), close(sv[1]);
    host_broken(d, i, why);
    return;
  }
  char fdarg[16];
  snprintf(fdarg, sizeof fdarg, "%d", HOST_FD);
  char *argv[] = {d->host_program, (char *)"protocol-host", fdarg, NULL};
  pid_t parent = getpid();
  pid_t pid = fork();
  if (pid < 0) {
    snprintf(why, sizeof why, "fork: %s", strerror(errno));
    close(sv[0]), close(sv[1]), close(out[0]), close(out[1]);
    host_broken(d, i, why);
    return;
  }
  if (pid == 0) {
    /* The host keeps four descriptors: a standard input that is empty, a pipe of its own for its
     * two output streams, and its socket. Every descriptor of the engine is closed, its standard
     * error included: no two hosts hold the same file. */
    int sock = fcntl(sv[1], F_DUPFD, HOST_FD + 1), pipe_w = fcntl(out[1], F_DUPFD, HOST_FD + 1);
    int nul = open("/dev/null", O_RDONLY);
    if (sock < 0 || pipe_w < 0 || nul < 0 || dup2(nul, 0) < 0 || dup2(pipe_w, 1) < 0 || dup2(pipe_w, 2) < 0 || dup2(sock, HOST_FD) < 0) _exit(127);
    close_from(HOST_FD + 1);
#ifdef __linux__
    prctl(PR_SET_PDEATHSIG, SIGKILL); /* a host does not outlive its engine */
#endif
    if (getppid() != parent) _exit(0);
    sigset_t none;
    sigemptyset(&none);
    sigprocmask(SIG_SETMASK, &none, NULL);
    execv(d->host_program, argv);
    static const char msg[] = "cannot run the node host\n";
    ssize_t ignored = write(2, msg, sizeof msg - 1);
    (void)ignored;
    _exit(127);
  }
  close(sv[1]);
  close(out[1]);
  h->pid = pid, h->fd = sv[0], h->outfd = out[0], h->committed = false, h->state = H_STARTING;
  /* The host is told its session now and loads the library while the engine goes on: READY is read
   * when the node is first used. */
  buf_open(&d->out, OP_START);
  buf_u64(&d->out, HOST_VERSION);
  buf_u64(&d->out, (uint64_t)i);
  buf_u64(&d->out, (uint64_t)d->o.n);
  buf_u64(&d->out, (uint64_t)d->o.q);
  buf_u64(&d->out, (uint64_t)d->o.w);
  buf_u64(&d->out, d->o.asks_int_max);
  buf_u64(&d->out, (uint64_t)d->o.samples);
  buf_u64(&d->out, d->o.committee_seed);
  buf_u64(&d->out, (uint64_t)d->o.driver.call_budget_ns);
  buf_u64(&d->out, (uint64_t)d->o.driver.max_payload);
  buf_u64(&d->out, d->o.confine ? 1 : 0);
  buf_put(&d->out, d->library, strlen(d->library));
  buf_close(&d->out);
  /* A host that is gone already does not take it: that is found, with its cause, when its HELLO is
   * read. */
  (void)io_send(h->fd, &d->out, deadline_in(d->start_ns));
}

/* Reads HELLO and READY of a host that was started. False if the node cannot be used. */
static bool host_await(struct isolated *d, sim_node i) {
  struct host *h = &d->hosts[i];
  int64_t deadline = deadline_in(d->start_ns);
  char why[300];
  uint32_t op = 0;
  int rc = io_recv(h->fd, &d->in, deadline, &op);
  bool hello = rc == IO_OK && op == RE_HELLO;
  if (hello) {
    struct rd rd = rd_of(&d->in);
    hello = rd_u64(&rd) == HOST_VERSION && !rd.bad;
  }
  if (!hello) {
    /* no protocol code has run yet: this is the host program itself, or the machine */
    if (rc == IO_TIMEOUT) snprintf(why, sizeof why, "the node host %s did not come up within %.0f s", d->host_program, (double)d->start_ns / 1e9);
    else snprintf(why, sizeof why, "%s is not the node host of this simulator (protocol-host, version %d)", d->host_program, HOST_VERSION);
    host_broken(d, i, why);
    return false;
  }
  /* What the host itself reports before code of the protocol runs is not the protocol's doing: the
   * library cannot be loaded, or the host cannot be confined. */
  rc = io_recv(h->fd, &d->in, deadline, &op);
  if (rc == IO_OK && op == RE_SETUP_ERROR) {
    struct rd rd = rd_of(&d->in);
    struct bytes text = rd_rest(&rd);
    snprintf(why, sizeof why, "%.*s", (int)(text.len < 280 ? text.len : 280), (const char *)text.ptr);
    printable(why);
    host_broken(d, i, why);
    return false;
  }
  if (rc == IO_OK && op == RE_PROTOCOL) {
    rc = io_recv(h->fd, &d->in, deadline, &op);
    if (rc == IO_OK && op == RE_READY) {
      h->state = H_READY;
      return true;
    }
    if (rc == IO_OK && op == RE_SETUP_ERROR) {
      /* the start-up code of the library reported a failure, or the protocol claims one */
      struct rd rd = rd_of(&d->in);
      struct bytes text = rd_rest(&rd);
      char said[150];
      snprintf(said, sizeof said, "%.*s", (int)(text.len < sizeof said - 1 ? text.len : sizeof said - 1), (const char *)text.ptr);
      printable(said);
      host_kill(h);
      h->state = H_FAILED;
      snprintf(h->why, sizeof h->why, "the protocol library did not start for node %d: %s", (int)i, said);
      return false;
    }
  }
  /* the host died or hung while the library was loaded or started, in the session or in nodeInit */
  host_failed(d, i, rc == IO_OK ? IO_BAD : rc, true);
  return false;
}

/* Whether node i takes calls; otherwise `r` is what the call returns. */
static bool host_usable(struct isolated *d, sim_node i, struct step_result *r) {
  step_result_init(r);
  if (i < 0 || i >= d->n) return false;
  struct host *h = &d->hosts[i];
  if (h->state == H_STARTING) host_await(d, i);
  if (h->state == H_FAILED) step_result_fail(r, "%s", h->why);
  return h->state == H_READY;
}

/* Reads the result a host reported into r. A handler may only fail; a poll cycle may also produce
 * outputs and commit. False if the host did not keep to that or to the format. */
static bool decode_result(struct isolated *d, sim_node i, bool cycle, struct step_result *r) {
  struct host *h = &d->hosts[i];
  struct rd rd = rd_of(&d->in);
  uint64_t flags = rd_u64(&rd);
  bool committed = flags & 1, failed = flags & 2;
  if (flags > 3) return false;
  if (failed) {
    struct bytes why = rd_bytes(&rd);
    char text[sizeof r->fail_reason];
    snprintf(text, sizeof text, "%.*s", (int)(why.len < sizeof text - 1 ? why.len : sizeof text - 1), (const char *)why.ptr);
    printable(text);
    step_result_fail(r, "%s", text[0] ? text : "the protocol failed");
  }
  uint64_t count = rd_u64(&rd);
  for (uint64_t k = 0; k < count && !rd.bad; k++) {
    struct bytes b = rd_bytes(&rd);
    if (d->o.driver.max_payload > 0 && (sim_bytes)b.len > d->o.driver.max_payload)
      step_result_fail(r, "max_payload: node %d sent a payload of %zu bytes (limit %lld)", (int)i, b.len, (long long)d->o.driver.max_payload);
    else if (!rd.bad)
      step_result_add_payload(r, b, NULL, 0);
  }
  count = rd_u64(&rd);
  for (uint64_t k = 0; k < count && !rd.bad; k++) {
    struct deal_id dl;
    dl.dealer = rd_u64(&rd);
    dl.tag = rd_bytes(&rd);
    if (!rd.bad) step_result_add_activate(r, dl);
  }
  count = rd_u64(&rd);
  for (uint64_t k = 0; k < count && !rd.bad; k++) {
    struct bytes tag = rd_bytes(&rd);
    if (!rd.bad) step_result_add_deal(r, tag);
  }
  count = rd_u64(&rd);
  for (uint64_t k = 0; k < count && !rd.bad; k++) {
    struct deal_id dl;
    dl.dealer = rd_u64(&rd);
    dl.tag = rd_bytes(&rd);
    if (!rd.bad) step_result_add_reconstruct(r, dl);
  }
  count = rd_u64(&rd);
  for (uint64_t k = 0; k < count && !rd.bad; k++) {
    struct eval_id e;
    e.deal.dealer = rd_u64(&rd);
    e.deal.tag = rd_bytes(&rd);
    e.data = rd_bytes(&rd);
    if (!rd.bad) step_result_add_call_eval(r, e);
  }
  count = rd_u64(&rd);
  for (uint64_t k = 0; k < count && !rd.bad; k++) {
    struct bytes str = rd_bytes(&rd);
    if (!rd.bad) step_result_add_crh(r, str);
  }
  if (committed) {
    struct bytes value = rd_bytes(&rd);
    if (!rd.bad) step_result_set_committed(r, value);
  }
  if (rd.bad || rd.p != rd.end) return false;
  bool outputs = r->n_payloads || r->reqs.n_activate || r->reqs.n_deal || r->reqs.n_reconstruct || r->reqs.n_call_eval || r->reqs.n_crh;
  if (!cycle && (outputs || committed)) return false;
  if (committed && h->committed) return false; /* a node returns once */
  return true;
}

/* Sends the request assembled in d->out to the host of node i and returns its result. */
static struct step_result call(struct isolated *d, sim_node i, bool cycle) {
  struct host *h = &d->hosts[i];
  struct step_result r;
  step_result_init(&r);
  int64_t t0 = wall_ns();
  int64_t deadline = d->request_ns > 0 ? t0 + d->request_ns : NO_DEADLINE;
  uint32_t op = 0;
  buf_close(&d->out);
  int rc = io_send(h->fd, &d->out, deadline);
  if (rc == IO_OK) rc = io_recv(h->fd, &d->in, deadline, &op);
  if (rc == IO_OK && (op != RE_RESULT || !decode_result(d, i, cycle, &r))) rc = IO_BAD;
  if (rc != IO_OK) {
    host_failed(d, i, rc, false);
    step_result_free(&r);
    step_result_init(&r);
    step_result_fail(&r, "%s", h->why);
    return r;
  }
  /* the calls a request stands for and the time it took are the engine's own account */
  r.abi_calls = cycle ? 7 + (h->committed ? 0 : 1 + (r.committed ? 1 : 0)) : 1;
  r.measured_ns = wall_ns() - t0;
  if (r.committed) h->committed = true;
  host_drain(h);
  if (d->in.cap > (1u << 20)) buf_free(&d->in); /* a large result is not kept around */
  return r;
}

static struct step_result i_propose(void *self, sim_node i, struct bytes value) {
  struct isolated *d = self;
  struct step_result r;
  if (!host_usable(d, i, &r)) return r;
  buf_open(&d->out, OP_PROPOSE);
  buf_put(&d->out, value.ptr, value.len);
  return call(d, i, false);
}

static struct step_result i_add_valid_vote(void *self, sim_node i, struct bytes value) {
  struct isolated *d = self;
  struct step_result r;
  if (!host_usable(d, i, &r)) return r;
  buf_open(&d->out, OP_VALID_VOTE);
  buf_put(&d->out, value.ptr, value.len);
  return call(d, i, false);
}

static struct step_result i_deliver(void *self, sim_node i, sim_node sender, struct bytes payload) {
  struct isolated *d = self;
  struct step_result r;
  if (!host_usable(d, i, &r)) return r;
  buf_open(&d->out, OP_DELIVER);
  buf_u64(&d->out, (uint64_t)sender);
  buf_put(&d->out, payload.ptr, payload.len);
  return call(d, i, false);
}

static struct step_result i_asks_deliv_deal(void *self, sim_node i, struct deal_id dl) {
  struct isolated *d = self;
  struct step_result r;
  if (!host_usable(d, i, &r)) return r;
  buf_open(&d->out, OP_DELIV_DEAL);
  buf_u64(&d->out, dl.dealer);
  buf_put(&d->out, dl.tag.ptr, dl.tag.len);
  return call(d, i, false);
}

static struct step_result i_asks_deliv_eval(void *self, sim_node i, struct eval_id e, uint64_t value) {
  struct isolated *d = self;
  struct step_result r;
  if (!host_usable(d, i, &r)) return r;
  buf_open(&d->out, OP_DELIV_EVAL);
  buf_u64(&d->out, e.deal.dealer);
  buf_u64(&d->out, value);
  buf_bytes(&d->out, e.deal.tag);
  buf_put(&d->out, e.data.ptr, e.data.len);
  return call(d, i, false);
}

static struct step_result i_crh_deliv_eval(void *self, sim_node i, struct bytes str, const uint8_t digest[32]) {
  struct isolated *d = self;
  struct step_result r;
  if (!host_usable(d, i, &r)) return r;
  buf_open(&d->out, OP_DELIV_CRH);
  buf_put(&d->out, digest, 32);
  buf_put(&d->out, str.ptr, str.len);
  return call(d, i, false);
}

static struct step_result i_poll(void *self, sim_node i, uint64_t rand) {
  struct isolated *d = self;
  struct step_result r;
  if (!host_usable(d, i, &r)) return r;
  buf_open(&d->out, OP_POLL);
  buf_u64(&d->out, rand);
  return call(d, i, true);
}

/* Asks the host of node i to stop. */
static void host_stop_begin(struct isolated *d, sim_node i) {
  struct host *h = &d->hosts[i];
  if (h->state != H_READY) return;
  buf_open(&d->out, OP_STOP);
  buf_close(&d->out);
  if (io_send(h->fd, &d->out, deadline_in(d->stop_ns)) != IO_OK) {
    host_kill(h);
    h->state = H_GONE;
  }
}

/* Collects what the host of node i answered to the stop, and the host. */
static void host_stop_end(struct isolated *d, sim_node i) {
  struct host *h = &d->hosts[i];
  if (h->state == H_READY) {
    uint32_t op = 0;
    int status;
    if (io_recv(h->fd, &d->in, deadline_in(d->stop_ns), &op) == IO_OK && op == RE_STOPPED) {
      struct rd rd = rd_of(&d->in);
      uint64_t live = rd_u64(&rd);
      if (!rd.bad && live <= INT32_MAX) leaks += (int64_t)live;
      reap(h->pid, 2000000000, &status);
      h->pid = 0;
    }
  }
  host_kill(h); /* whatever is left of it */
  h->state = h->state == H_NONE ? H_NONE : H_GONE;
}

static void i_node_drop(void *self, sim_node i) {
  struct isolated *d = self;
  if (i < 0 || i >= d->n) return;
  host_stop_begin(d, i);
  host_stop_end(d, i);
}

static void i_destroy(void *self) {
  struct isolated *d = self;
  for (sim_node i = 0; i < d->n; i++) host_stop_begin(d, i); /* they end side by side */
  for (sim_node i = 0; i < d->n; i++) host_stop_end(d, i);
  /* what the hosts wrote goes to the engine's standard error now that none of them runs */
  for (sim_node i = 0; i < d->n; i++) {
    struct host *h = &d->hosts[i];
    if (h->outfd >= 0) close(h->outfd);
    for (size_t off = 0; off < h->said.len;) {
      ssize_t k = write(2, h->said.p + off, h->said.len - off);
      if (k <= 0 && errno != EINTR) break;
      if (k > 0) off += (size_t)k;
    }
    buf_free(&h->said);
  }
  buf_free(&d->out);
  buf_free(&d->in);
  free(d->hosts);
  free(d->host_program);
  free(d->library);
  free(d);
}

struct protocol driver_isolated_create(const struct isolated_opts *o) {
  struct isolated *d = xcalloc(1, sizeof *d);
  d->o = *o;
  d->host_program = xstrdup(o->host_program ? o->host_program : "/proc/self/exe");
  d->library = xstrdup(o->library);
  d->o.host_program = d->o.library = NULL;
  d->n = o->n > 0 ? o->n : 0;
  d->hosts = xcalloc((size_t)(d->n ? d->n : 1), sizeof *d->hosts);
  for (int i = 0; i < d->n; i++) d->hosts[i].fd = d->hosts[i].outfd = -1;
  /* A host stops a call by itself after four budgets (driver_watchdog_install), and a request is at
   * most nine calls. The limits here are for a host that does not: they are never the first to act
   * on a host that keeps to the rules. */
  int64_t budget = o->driver.call_budget_ns;
  if (budget > 0) {
    int64_t period = budget / 2 < 5000000 ? 5000000 : budget / 2;
    d->request_ns = 10 * (4 * budget + period) + 2000000000;
    d->start_ns = d->request_ns < 120000000000 ? 120000000000 : d->request_ns;
    d->stop_ns = d->request_ns < 10000000000 ? 10000000000 : d->request_ns;
  }
  struct protocol p = {.self = d,
                       .node_init = i_node_init,
                       .propose = i_propose,
                       .add_valid_vote = i_add_valid_vote,
                       .deliver = i_deliver,
                       .asks_deliv_deal = i_asks_deliv_deal,
                       .asks_deliv_eval = i_asks_deliv_eval,
                       .crh_deliv_eval = i_crh_deliv_eval,
                       .poll = i_poll,
                       .func_allow = NULL,
                       .node_drop = i_node_drop,
                       .destroy = i_destroy};
  return p;
}

/* ============================== the host: the protocol's side ============================== */

static void host_exit(int status) __attribute__((noreturn));
static void host_exit(int status) {
  fflush(stderr);
  _exit(status); /* the runtime of the library is not taken down: the process ends */
}

/* Sends the frame in `out`. The engine going away ends the host. */
static void host_send(int fd, const struct buf *out) {
  const uint8_t *p = out->p;
  size_t n = out->len;
  while (n) {
    ssize_t k = write(fd, p, n);
    if (k > 0) p += k, n -= (size_t)k;
    else if (k < 0 && errno == EINTR) continue;
    else host_exit(0);
  }
}

/* Receives one frame. False when the engine closed the connection. */
static bool host_recv(int fd, struct buf *in, uint32_t *op) {
  size_t want = sizeof(struct frame);
  bool header = false;
  in->len = 0;
  for (;;) {
    if (in->len >= sizeof(struct frame) && !header) {
      struct frame f;
      memcpy(&f, in->p, sizeof f);
      if (f.magic != FRAME_MAGIC) return false;
      want = sizeof f + (size_t)f.len;
      *op = f.op;
      header = true;
    }
    if (header && in->len >= want) return in->len == want;
    size_t room = header ? want - in->len : 65536;
    buf_room(in, room);
    ssize_t k = read(fd, in->p + in->len, room);
    if (k > 0) in->len += (size_t)k;
    else if (k < 0 && errno == EINTR) continue;
    else return false;
  }
}

static void encode_deal(struct buf *out, struct deal_id d) {
  buf_u64(out, d.dealer);
  buf_bytes(out, d.tag);
}

static void encode_result(struct buf *out, const struct step_result *r) {
  buf_open(out, RE_RESULT);
  buf_u64(out, (r->committed ? 1u : 0u) | (r->failed ? 2u : 0u));
  if (r->failed) buf_bytes(out, bytes_of(r->fail_reason, strlen(r->fail_reason)));
  buf_u64(out, r->n_payloads);
  for (size_t k = 0; k < r->n_payloads; k++) buf_bytes(out, r->payloads[k].data);
  buf_u64(out, r->reqs.n_activate);
  for (size_t k = 0; k < r->reqs.n_activate; k++) encode_deal(out, r->reqs.activate[k]);
  buf_u64(out, r->reqs.n_deal);
  for (size_t k = 0; k < r->reqs.n_deal; k++) buf_bytes(out, r->reqs.deal_tags[k]);
  buf_u64(out, r->reqs.n_reconstruct);
  for (size_t k = 0; k < r->reqs.n_reconstruct; k++) encode_deal(out, r->reqs.reconstruct[k]);
  buf_u64(out, r->reqs.n_call_eval);
  for (size_t k = 0; k < r->reqs.n_call_eval; k++) {
    encode_deal(out, r->reqs.call_eval[k].deal);
    buf_bytes(out, r->reqs.call_eval[k].data);
  }
  buf_u64(out, r->reqs.n_crh);
  for (size_t k = 0; k < r->reqs.n_crh; k++) buf_bytes(out, r->reqs.crh_eval[k]);
  if (r->committed) buf_bytes(out, r->value);
  buf_close(out);
}

static void host_refuse(int fd, struct buf *out, const char *why) __attribute__((noreturn));
static void host_refuse(int fd, struct buf *out, const char *why) {
  buf_open(out, RE_SETUP_ERROR);
  buf_put(out, why, strlen(why));
  buf_close(out);
  host_send(fd, out);
  host_exit(3);
}

static int host_fd = -1;
static struct buf host_out;
static bool host_confine;

/* Runs when the runtime of the library is up and before any code of the protocol. */
static void host_before_protocol(void) {
  char err[200];
  if (host_confine && confine_enter(err, sizeof err) != 0) host_refuse(host_fd, &host_out, err);
  buf_open(&host_out, RE_PROTOCOL);
  buf_close(&host_out);
  host_send(host_fd, &host_out);
}

int driver_host_main(int argc, char **argv) {
  char *end = NULL;
  long fdl = argc == 1 ? strtol(argv[0], &end, 10) : -1;
  if (argc != 1 || !end || *end || fdl < 0 || fdl > INT_MAX) {
    fprintf(stderr, "protocol-host serves one node of an execution; the simulator starts it\n");
    return 2;
  }
  int fd = (int)fdl;
#ifdef __linux__
  /* no other process of the user may read the memory of a node, or attach to it */
  prctl(PR_SET_DUMPABLE, 0, 0, 0, 0);
#endif
  struct buf in = {0}, *out = &host_out;
  uint32_t op = 0;
  buf_open(out, RE_HELLO);
  buf_u64(out, HOST_VERSION);
  buf_close(out);
  host_send(fd, out);

  if (!host_recv(fd, &in, &op) || op != OP_START) return 2;
  struct rd rd = rd_of(&in);
  uint64_t version = rd_u64(&rd);
  sim_node node = (sim_node)rd_u64(&rd);
  int n = (int)rd_u64(&rd), q = (int)rd_u64(&rd), w = (int)rd_u64(&rd);
  uint64_t asks_int_max = rd_u64(&rd);
  int samples = (int)rd_u64(&rd);
  uint64_t seed = rd_u64(&rd);
  struct driver_opts opts;
  opts.call_budget_ns = (int64_t)rd_u64(&rd);
  opts.max_payload = (sim_bytes)rd_u64(&rd);
  host_confine = rd_u64(&rd) != 0;
  struct bytes path = rd_rest(&rd);
  if (rd.bad || version != HOST_VERSION) return 2;
  char *library = xmalloc(path.len + 1);
  memcpy(library, path.ptr, path.len);
  library[path.len] = 0;

  /* The runtime of a Lean library sets up io_uring for its event loop when it can. Nothing here needs
   * it, and it must not exist in a confined process. */
  host_fd = fd;
  char err[400];
  setenv("UV_USE_IO_URING", "0", 1);
  if (host_confine && confine_prepare(err, sizeof err) != 0) host_refuse(fd, out, err);
  /* from the hook on, the process runs code of the protocol */
  struct protocol_lib *lib = protocol_lib_open_hooked(library, host_before_protocol, err, sizeof err);
  if (!lib) host_refuse(fd, out, err);
  struct protocol_session *session = protocol_session_new_sampled(lib, n, q, w, asks_int_max, samples, seed);
  driver_watchdog_install(opts.call_budget_ns);
  struct protocol p = driver_create(session, &opts);
  p.node_init(p.self, node);
  buf_open(out, RE_READY);
  buf_close(out);
  host_send(fd, out);

  for (;;) {
    if (!host_recv(fd, &in, &op)) host_exit(0); /* the engine is gone */
    rd = rd_of(&in);
    struct step_result r;
    switch (op) {
      case OP_PROPOSE: r = p.propose(p.self, node, rd_rest(&rd)); break;
      case OP_VALID_VOTE: r = p.add_valid_vote(p.self, node, rd_rest(&rd)); break;
      case OP_DELIVER: {
        sim_node sender = (sim_node)rd_u64(&rd);
        r = p.deliver(p.self, node, sender, rd_rest(&rd));
        break;
      }
      case OP_DELIV_DEAL: {
        struct deal_id dl;
        dl.dealer = rd_u64(&rd);
        dl.tag = rd_rest(&rd);
        r = p.asks_deliv_deal(p.self, node, dl);
        break;
      }
      case OP_DELIV_EVAL: {
        struct eval_id e;
        e.deal.dealer = rd_u64(&rd);
        uint64_t value = rd_u64(&rd);
        e.deal.tag = rd_bytes(&rd);
        e.data = rd_rest(&rd);
        r = p.asks_deliv_eval(p.self, node, e, value);
        break;
      }
      case OP_DELIV_CRH: {
        struct bytes digest = rd_take(&rd, 32);
        struct bytes str = rd_rest(&rd);
        if (rd.bad) host_exit(2);
        r = p.crh_deliv_eval(p.self, node, str, digest.ptr);
        break;
      }
      case OP_POLL: r = p.poll(p.self, node, rd_u64(&rd)); break;
      case OP_STOP:
        p.destroy(p.self);
        buf_open(out, RE_STOPPED);
        buf_u64(out, (uint64_t)protocol_lib_live_states(lib));
        buf_close(out);
        host_send(fd, out);
        host_exit(0);
      default: host_exit(2);
    }
    if (rd.bad) host_exit(2); /* the engine does not send such a request */
    encode_result(out, &r);
    step_result_free(&r);
    host_send(fd, out);
  }
}
