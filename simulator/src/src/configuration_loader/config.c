/* Configuration loader (docs/architecture.md 3.1). The contract is in config.h; README.md describes
 * the formats.
 *
 *   registry   cfg_registry: every key with its default, its component and a description
 *   table      struct cfg: one string per registered key
 *   text       files of `key = value` lines, sweep lists, the command line, sweep expansion
 *   params     one builder per component: text -> typed and validated struct
 *
 * Nothing here keeps state between calls: every function works on its arguments only. */
#include "configuration_loader/config.h"

#include <ctype.h>
#include <errno.h>
#include <limits.h>
#include <stdarg.h>
#include <stdlib.h>
#include <string.h>

#include "common/protocol.h"
#include "common/units.h"
#include "common/util.h"

/* ---- registry ---- */

const struct cfg_key cfg_registry[] = {
    /* runner */
    {"protocol_c", "extraction/extraced_submissions/Das", "runner",
     "directory of the protocol's extracted C package (`toy` = the built-in toy protocol)"},
    {"lean_prefix", "", "runner",
     "Lean toolchain directory with include/ and lib/lean/ (empty = $LEAN_PREFIX, else `lean --print-prefix`)"},
    {"cc", "cc", "runner", "C compiler that builds the package"},
    {"cache", "build/cache", "runner", "directory of the object and library cache"},
    {"memoize", "", "runner",
     "C symbols of one-argument functions of the package whose results the library keeps, separated by commas"},
    {"seed_derivation", "legacy", "runner",
     "how seeds and random values come from the master seed: legacy | one_way (SHA-256; what a node is given tells nothing else)"},
    {"runs", "30", "runner", "executions in the first batch of a scenario"},
    {"max_runs", "1000", "runner", "upper bound on executions per scenario"},
    {"seed", "1", "runner", "master seed; execution k derives its streams from (seed, k)"},
    {"seeds", "", "runner", "explicit execution indices to run, e.g. 17 or 3,8 (replays); empty = 0..runs-1"},
    {"until_ci", "0.05", "runner",
     "keep adding executions until CI95 half-width / mean of ci_metric is below this (0 = off)"},
    {"jobs", "1", "runner", "parallel worker processes"},
    {"t_max", "120s", "runner", "simulated-time limit per execution"},
    {"e_max", "200000000", "runner", "event limit per execution"},
    {"poll_period", "5ms", "runner", "period of the timer poll of every live node"},
    {"call_budget", "1s", "runner", "host time allowed for one handler call"},
    {"max_payload", "1MiB", "runner", "longest payload a protocol may send"},
    {"isolation", "none", "runner",
     "where the protocol code runs: none (in the engine's process) | process (every node in a process of its own) | "
     "confined (the same, and a node's process can reach nothing but the engine)"},
    {"out", "results/run", "runner", "output directory"},
    {"label", "", "runner", "scenario label used in summary rows"},
    /* profile */
    {"headline", "commit_last", "profile", "main metric of the reports"},
    {"ci_metric", "commit_last", "profile", "metric driving the CI stopping rule"},
    /* workload */
    {"workload", "one_shot", "workload", "one_shot"},
    {"f", "1", "workload",
     "fault bound: the committee has 3f+1 nodes, quorums of 2f+1 nodes and weak quorums of f+1 nodes"},
    {"committee", "enumerated", "workload",
     "quorums given to the protocol: enumerated (every set of 2f+1 and of f+1 nodes) | sampled (random sets; needs byzantine = none)"},
    {"quorum_samples", "200", "workload", "sampled committee: number of quorums, and of weak quorums"},
    {"inputs", "distinct", "workload", "one-shot inputs: distinct | same | random"},
    {"input_size", "512", "workload", "bytes of one input value"},
    {"private_votes", "0", "workload",
     "valid values that only one node holds at time 0, besides the valid votes for the inputs (0 = none; needs input_size >= 8)"},
    {"private_spread", "10s", "workload", "with private_votes: the time at which they become valid votes at every node"},
    {"input_spread", "0", "workload",
     "the time at which a node receives the valid votes for the other nodes' inputs and, with private_votes, its own private "
     "votes (0 = at time 0, with its own input)"},
    {"faulty_inputs", "invalid", "workload",
     "the input of a faulty node: invalid (a valid vote nowhere) | valid (a valid vote at every node, like any other input)"},
    /* network */
    {"delta", "50ms", "network", "one-way propagation delay"},
    {"bw_up", "100Mbit", "network", "per-node uplink bandwidth (0 = unlimited)"},
    {"bw_down", "same", "network", "per-node downlink bandwidth (0 = unlimited; same = equal to bw_up)"},
    /* compute */
    {"packet_header", "66", "network", "bytes of the header of a packet (0 = no packets); datagrams that wait for the uplink share a packet"},
    {"header", "5", "size", "bytes that every datagram has on the wire besides its payload"},
    {"cost", "table", "compute", "computation model: zero | table | measured (diagnostic, non-deterministic)"},
    {"c_msg", "40us", "compute", "cost of a step that handles a message or an input"},
    {"c_poll", "20us", "compute", "cost of a step that handles a functionality callback, and of a bare poll"},
    {"c_out", "0", "compute", "cost per payload released"},
    {"c_prim", "hash=0.5us;asks_eval=0.5us;asks_share=50us;asks_recon=50us", "compute",
     "cost per functionality request, by name (hash, asks_eval, asks_share, asks_recon, asks_activate)"},
    /* functionality */
    {"asks_int_max", "4294967296", "functionality", "hash values of secret sharing are in [0, asks_int_max)"},
    {"asks_share_bytes", "64", "functionality", "payload of one datagram of a sharing round"},
    {"asks_deal_rounds", "3", "functionality", "broadcast rounds of a sharing (dealer, echo, ready)"},
    {"asks_recon_bytes", "64", "functionality", "payload of one reconstruction datagram"},
    /* scenario */
    {"fifo_links", "false", "scenario", "in-order delivery on each link"},
    {"spike", "", "scenario",
     "delay spikes: t0=..,t1=..,delta=..,links=all|party:I|pairs:A-B|C-D (several separated by ';')"},
    {"partition", "", "scenario", "partitions: t0=..,t1=..,groups=0-1|2-3 (several separated by ';')"},
    {"slow", "", "scenario", "slow nodes: party=I,factor=F,t0=..,t1=.. (several separated by ';')"},
    {"cpu_speed", "", "scenario", "static per-node CPU speed factors, e.g. 3=0.5;5=2"},
    {"hold", "", "scenario",
     "selective holding of honest messages: senders=25%,parity=odd|even|any,delay=5s"},
    /* adversary */
    {"byzantine", "none", "adversary",
     "allowed behaviours, one is drawn per execution: none|crash|withhold|split_brain"},
    {"faulty_count", "f", "adversary", "number of faulty nodes: an expression over f and n, or random"},
    {"faulty_set", "random", "adversary",
     "placement of the faulty nodes: random | parties=A|B | runs=A|B;C|D (one set per execution)"},
    {"crash_at", "0", "adversary", "crash behaviour: time (0 = never start) | random"},
    {"withhold_set", "random", "adversary",
     "withhold behaviour: honest nodes never sent to: random | K | parties=A|B"},
    {"split", "random", "adversary", "split_brain behaviour: honest group A: random | K | parties=A|B"},
    {"split_input", "random", "adversary",
     "split_brain behaviour: input of the second instance: random | ID (the distinct value of node ID)"},
    {"garbage_bytes", "0", "adversary", "garbage behaviour: length of the random payloads (0 = off)"},
    {"garbage_period", "0", "adversary", "garbage behaviour: period of the random payloads (0 = off)"},
    /* observers */
    {"trace", "false", "observers", "write a full event trace per execution"},
    {"trace_format", "jsonl", "observers", "jsonl | text"},
    {"trace_split", "false", "observers", "also write one trace file per node"},
    {"memory_cap", "0", "observers",
     "resource ledger: retained bytes per node above which a violation is reported (0 = off)"},
};
const size_t cfg_registry_len = sizeof cfg_registry / sizeof cfg_registry[0];

/* Index of a key in the registry, or -1. */
static int key_index(const char *key) {
  if (key)
    for (size_t i = 0; i < cfg_registry_len; i++)
      if (strcmp(cfg_registry[i].key, key) == 0) return (int)i;
  return -1;
}

const struct cfg_key *cfg_lookup(const char *key) {
  int i = key_index(key);
  return i < 0 ? NULL : &cfg_registry[i];
}

void cfg_print_registry(FILE *f) {
  const char *component = NULL;
  for (size_t i = 0; i < cfg_registry_len; i++) {
    const struct cfg_key *k = &cfg_registry[i];
    if (!component || strcmp(component, k->component) != 0) {
      component = k->component;
      fprintf(f, "%s\n", component);
    }
    /* the default in brackets, at most 24 characters, in a column of 26 */
    int len = (int)strlen(k->def);
    if (len > 24) fprintf(f, "  --%-16s  [%.21s...]  %s\n", k->key, k->def, k->doc);
    else fprintf(f, "  --%-16s  [%s]%*s  %s\n", k->key, k->def, 24 - len, "", k->doc);
  }
}

/* ---- errors and small helpers ---- */

/* Writes the message into err (a buffer of CFG_ERR bytes, or NULL) and returns -1. `err` itself must
 * not be among the arguments. */
static int fail(char *err, const char *fmt, ...) __attribute__((format(printf, 2, 3)));
static int fail(char *err, const char *fmt, ...) {
  if (err) {
    va_list ap;
    va_start(ap, fmt);
    vsnprintf(err, CFG_ERR, fmt, ap);
    va_end(ap);
  }
  return -1;
}

/* A malloc'ed copy of s[0 .. len-1]. */
static char *dup_range(const char *s, size_t len) {
  char *p = xmalloc(len + 1);
  memcpy(p, s, len);
  p[len] = 0;
  return p;
}

/* s without the blanks at both ends: its start, and its length in *len. */
static const char *trimmed(const char *s, size_t *len) {
  while (isspace((unsigned char)*s)) s++;
  size_t n = strlen(s);
  while (n > 0 && isspace((unsigned char)s[n - 1])) n--;
  *len = n;
  return s;
}

/* Whether a trimmed value of `len` characters has the form of a sweep list. */
static bool is_list(const char *v, size_t len) { return len >= 2 && v[0] == '{' && v[len - 1] == '}'; }

/* A tokenizer that cuts a string in place at a separator. Every piece comes back trimmed and may be
 * empty; an empty string is one empty piece. */
struct split {
  char *next; /* start of the next piece, NULL when there is none */
  char sep;
};

static char *split_next(struct split *s) {
  char *piece = s->next;
  if (!piece) return NULL;
  char *end = strchr(piece, s->sep);
  if (end) *end++ = 0;
  s->next = end;
  return str_trim(piece);
}

/* ---- table ---- */

struct cfg {
  size_t n;  /* cfg_registry_len */
  char *v[]; /* the value of every key, in registry order */
};

struct cfg *cfg_new(void) {
  struct cfg *c = xmalloc(sizeof *c + cfg_registry_len * sizeof c->v[0]);
  c->n = cfg_registry_len;
  for (size_t i = 0; i < c->n; i++) c->v[i] = xstrdup(cfg_registry[i].def);
  return c;
}

struct cfg *cfg_copy(const struct cfg *c) {
  if (!c) return NULL;
  struct cfg *d = xmalloc(sizeof *d + c->n * sizeof d->v[0]);
  d->n = c->n;
  for (size_t i = 0; i < c->n; i++) d->v[i] = xstrdup(c->v[i]);
  return d;
}

void cfg_free(struct cfg *c) {
  if (!c) return;
  for (size_t i = 0; i < c->n; i++) free(c->v[i]);
  free(c);
}

/* Why a trimmed value cannot be stored, or NULL when it can. The table holds only what one
 * `key = value` line expresses, which is what makes cfg_save exact for every table: a '#' would be read
 * back as a comment, a line break as a second line, and a "{...}" as a sweep list. The reasons are
 * short: the message ends with the value, which must still fit the buffer after a file name. */
static const char *value_defect(const char *v) {
  if (strpbrk(v, "\n\r")) return "a value cannot contain a line break";
  if (strchr(v, '#')) return "a value cannot contain '#'";
  if (is_list(v, strlen(v))) return "a sweep list is not allowed here";
  return NULL;
}

int cfg_set(struct cfg *c, const char *key, const char *value, char *err) {
  int i = key_index(key);
  if (i < 0) return fail(err, "unknown key \"%s\"", key ? key : "");
  size_t len;
  const char *start = trimmed(value ? value : "", &len);
  char *v = dup_range(start, len); /* copied before the old value is released: `value` may be that one */
  const char *defect = value_defect(v);
  if (defect) {
    fail(err, "%s: %s: \"%s\"", key, defect, v);
    free(v);
    return -1;
  }
  free(c->v[i]);
  c->v[i] = v;
  return 0;
}

const char *cfg_get(const struct cfg *c, const char *key) {
  int i = key_index(key);
  if (i < 0) {
    fprintf(stderr, "cfg_get: \"%s\" is not a registered key\n", key ? key : "(null)");
    abort();
  }
  return c->v[i];
}

int cfg_save(const struct cfg *c, const char *path) {
  struct strbuf b = {0};
  const char *component = NULL;
  for (size_t i = 0; i < c->n; i++) {
    const struct cfg_key *k = &cfg_registry[i];
    if (!component || strcmp(component, k->component) != 0) {
      component = k->component;
      strbuf_addf(&b, "# ---- %s ----\n", component);
    }
    strbuf_addf(&b, "%-16s =%s%s\n", k->key, *c->v[i] ? " " : "", c->v[i]);
  }
  int rc = file_write(path, b.s);
  strbuf_free(&b);
  return rc;
}

/* ---- text: files ---- */

struct text_line {
  char *key, *value;
  size_t no; /* line number in the file, from 1 */
};

static void text_lines_free(struct text_line *lines, size_t n) {
  for (size_t i = 0; i < n; i++) {
    free(lines[i].key);
    free(lines[i].value);
  }
  free(lines);
}

/* The `key = value` lines of a file, in order, with their line numbers. */
static int text_lines(const char *path, struct text_line **out, size_t *n, char *err) {
  *out = NULL;
  *n = 0;
  size_t len = 0;
  errno = 0;
  char *text = file_read(path, &len);
  if (!text) return errno ? fail(err, "cannot read %s: %s", path, strerror(errno)) : fail(err, "cannot read %s", path);
  if (strlen(text) != len) {
    free(text);
    return fail(err, "%s: not a text file (it contains a NUL byte)", path);
  }
  struct text_line *lines = NULL;
  size_t count = 0, cap = 0, no = 0;
  for (char *line = text, *next; line; line = next) {
    next = strchr(line, '\n');
    if (next) *next++ = 0;
    no++;
    char *comment = strchr(line, '#');
    if (comment) *comment = 0;
    char *s = str_trim(line);
    if (!*s) continue;
    char *eq = strchr(s, '=');
    if (!eq || eq == s) { /* no '=', or nothing before it */
      fail(err, "%s:%zu: expected key = value, got \"%s\"", path, no, s);
      text_lines_free(lines, count);
      free(text);
      return -1;
    }
    *eq = 0;
    VEC_RESERVE(lines, count, cap);
    lines[count].key = xstrdup(str_trim(s));
    lines[count].value = xstrdup(str_trim(eq + 1));
    lines[count].no = no;
    count++;
  }
  free(text);
  *out = lines;
  *n = count;
  return 0;
}

int cfg_parse_file(const char *path, struct cfg_pair **pairs, size_t *n, char *err) {
  *pairs = NULL;
  *n = 0;
  struct text_line *lines;
  size_t count;
  if (text_lines(path, &lines, &count, err) < 0) return -1;
  struct cfg_pair *v = xcalloc(count, sizeof *v);
  for (size_t i = 0; i < count; i++) {
    v[i].key = lines[i].key;
    v[i].value = lines[i].value;
  }
  free(lines); /* the strings moved into v */
  *pairs = v;
  *n = count;
  return 0;
}

void cfg_pairs_free(struct cfg_pair *pairs, size_t n) {
  if (!pairs) return;
  for (size_t i = 0; i < n; i++) {
    free(pairs[i].key);
    free(pairs[i].value);
  }
  free(pairs);
}

size_t cfg_sweep_values(const char *value, char ***values) {
  *values = NULL;
  if (!value) return 0;
  size_t len;
  const char *v = trimmed(value, &len);
  if (!is_list(v, len)) return 0;
  char **list = NULL;
  size_t n = 0, cap = 0;
  struct strbuf cur = {0};
  bool quoted = false;
  /* v[1 .. len-2] is the inside of the braces; the closing brace ends the last element */
  for (size_t i = 1; i < len; i++) {
    if (i < len - 1 && v[i] == '"') {
      quoted = !quoted;
    } else if (i < len - 1 && (v[i] != ',' || quoted)) {
      strbuf_addn(&cur, &v[i], 1);
    } else {
      size_t elen;
      const char *e = trimmed(cur.s ? cur.s : "", &elen);
      VEC_RESERVE(list, n, cap);
      list[n++] = dup_range(e, elen);
      cur.len = 0;
      if (cur.s) cur.s[0] = 0;
    }
  }
  strbuf_free(&cur);
  *values = list;
  return n;
}

void cfg_strings_free(char **values, size_t n) {
  if (!values) return;
  for (size_t i = 0; i < n; i++) free(values[i]);
  free(values);
}

/* Sets a key from the value of a file line: a sweep list contributes its first element. */
static int set_first(struct cfg *c, const char *key, const char *value, char *err) {
  char **values;
  size_t n = cfg_sweep_values(value, &values);
  int rc = cfg_set(c, key, n ? values[0] : value, err);
  cfg_strings_free(values, n);
  return rc;
}

int cfg_load_file(struct cfg *c, const char *path, char *err) {
  struct text_line *lines;
  size_t n;
  if (text_lines(path, &lines, &n, err) < 0) return -1;
  /* the lines go into a copy first, so that a file with an error leaves the table as it was */
  struct cfg *tmp = cfg_copy(c);
  int rc = 0;
  for (size_t i = 0; i < n && rc == 0; i++) {
    char msg[CFG_ERR];
    if (set_first(tmp, lines[i].key, lines[i].value, msg) < 0) rc = fail(err, "%s:%zu: %s", path, lines[i].no, msg);
  }
  if (rc == 0) {
    for (size_t i = 0; i < c->n; i++) {
      free(c->v[i]);
      c->v[i] = tmp->v[i];
    }
    free(tmp); /* its strings moved into c */
  } else {
    cfg_free(tmp);
  }
  text_lines_free(lines, n);
  return rc;
}

/* ---- text: command line ---- */

void cfg_cli_free(struct cfg_cli *cli) {
  if (!cli) return;
  cfg_strings_free(cli->files, cli->n_files);
  cfg_pairs_free(cli->overrides, cli->n_overrides);
  cfg_strings_free(cli->positional, cli->n_positional);
  memset(cli, 0, sizeof *cli);
}

int cfg_parse_cli(int argc, char **argv, struct cfg_cli *out, char *err) {
  struct cfg_cli cli;
  memset(&cli, 0, sizeof cli);
  memset(out, 0, sizeof *out);
  size_t cap_files = 0, cap_overrides = 0, cap_positional = 0;
  for (int i = 0; i < argc; i++) {
    const char *arg = argv[i];
    if (!str_starts(arg, "--")) {
      VEC_RESERVE(cli.positional, cli.n_positional, cap_positional);
      cli.positional[cli.n_positional++] = xstrdup(arg);
      continue;
    }
    /* --key=value, or --key followed by its value unless the next argument is another option */
    const char *body = arg + 2, *eq = strchr(body, '=');
    char *key = eq ? dup_range(body, (size_t)(eq - body)) : xstrdup(body);
    const char *value = eq ? eq + 1 : NULL;
    if (!eq && i + 1 < argc && !str_starts(argv[i + 1], "--")) value = argv[++i];
    int rc = 0;
    if (!*key) {
      rc = fail(err, "bad option \"%s\": expected --key", arg);
    } else if (str_eq(key, "config")) {
      if (!value || !*value) {
        rc = fail(err, "--config needs a file");
      } else {
        VEC_RESERVE(cli.files, cli.n_files, cap_files);
        cli.files[cli.n_files++] = xstrdup(value);
      }
    } else if (!value && !cfg_lookup(key)) {
      rc = fail(err, "missing value for --%s", key);
    } else {
      VEC_RESERVE(cli.overrides, cli.n_overrides, cap_overrides);
      cli.overrides[cli.n_overrides].key = key;
      cli.overrides[cli.n_overrides].value = xstrdup(value ? value : "true");
      cli.n_overrides++;
      key = NULL; /* owned by the override now */
    }
    free(key);
    if (rc < 0) {
      cfg_cli_free(&cli);
      return -1;
    }
  }
  *out = cli;
  return 0;
}

int cfg_from_cli(const struct cfg_cli *cli, struct cfg **out, char *err) {
  *out = NULL;
  struct cfg *c = cfg_new();
  for (size_t i = 0; i < cli->n_files; i++) {
    if (cfg_load_file(c, cli->files[i], err) < 0) {
      cfg_free(c);
      return -1;
    }
  }
  for (size_t i = 0; i < cli->n_overrides; i++) {
    if (cfg_set(c, cli->overrides[i].key, cli->overrides[i].value, err) < 0) {
      cfg_free(c);
      return -1;
    }
  }
  *out = c;
  return 0;
}

/* ---- text: sweep expansion ---- */

/* More combinations than this is an error: every combination is a whole table in memory. */
#define CFG_MAX_COMBOS 100000

struct sweep {
  const char *key;
  size_t no; /* line of the file that gives the list */
  char **values;
  size_t n;
};

void cfg_combos_free(struct cfg_combo *combos, size_t n) {
  if (!combos) return;
  for (size_t i = 0; i < n; i++) {
    cfg_free(combos[i].cfg);
    free(combos[i].label);
    cfg_pairs_free(combos[i].swept, combos[i].n_swept);
  }
  free(combos);
}

int cfg_expand_sweep(const char *path, const struct cfg_pair *overrides, size_t n_overrides, struct cfg_combo **combos,
                     size_t *n, char *err) {
  *combos = NULL;
  *n = 0;
  struct text_line *lines;
  size_t n_lines;
  if (text_lines(path, &lines, &n_lines, err) < 0) return -1;

  int rc = -1;
  char msg[CFG_ERR];
  struct cfg *base = cfg_new();
  struct sweep *sweeps = NULL;
  size_t n_sweeps = 0, cap_sweeps = 0;
  struct cfg_combo *list = NULL;
  size_t n_list = 0, total = 1;
  size_t *last = xcalloc(cfg_registry_len, sizeof *last); /* per key: 1 + index of its last line, 0 = not in the file */
  bool *overridden = xcalloc(cfg_registry_len, sizeof *overridden);

  /* The last line of a key is the one that counts, and an overridden key is never swept. */
  for (size_t i = 0; i < n_lines; i++) {
    int k = key_index(lines[i].key);
    if (k < 0) {
      fail(err, "%s:%zu: unknown key \"%s\"", path, lines[i].no, lines[i].key);
      goto done;
    }
    last[k] = i + 1;
  }
  for (size_t i = 0; i < n_overrides; i++) {
    int k = key_index(overrides[i].key);
    if (k >= 0) overridden[k] = true; /* an unknown key is refused below, where the overrides are applied */
  }

  /* The base table: defaults, then the file, then the overrides. A swept list is kept aside, in file
   * order; every other line is taken as outside a sweep. */
  for (size_t i = 0; i < n_lines; i++) {
    int k = key_index(lines[i].key);
    char **values;
    size_t count = cfg_sweep_values(lines[i].value, &values);
    if (count > 0 && last[k] == i + 1 && !overridden[k]) {
      VEC_RESERVE(sweeps, n_sweeps, cap_sweeps);
      sweeps[n_sweeps].key = cfg_registry[k].key;
      sweeps[n_sweeps].no = lines[i].no;
      sweeps[n_sweeps].values = values;
      sweeps[n_sweeps].n = count;
      n_sweeps++;
      continue;
    }
    cfg_strings_free(values, count);
    if (set_first(base, lines[i].key, lines[i].value, msg) < 0) { /* the line as cfg_load_file takes it */
      fail(err, "%s:%zu: %s", path, lines[i].no, msg);
      goto done;
    }
  }
  for (size_t i = 0; i < n_overrides; i++)
    if (cfg_set(base, overrides[i].key, overrides[i].value, err) < 0) goto done;

  for (size_t s = 0; s < n_sweeps; s++) {
    if (total > CFG_MAX_COMBOS / sweeps[s].n) {
      fail(err, "%s: the sweep has more than %d combinations", path, CFG_MAX_COMBOS);
      goto done;
    }
    total *= sweeps[s].n;
  }

  /* Combination k: its digits in the mixed radix of the list lengths, the first list being the most
   * significant one, select one element of every list. */
  list = xcalloc(total, sizeof *list);
  for (size_t k = 0; k < total; k++) {
    struct cfg_combo *co = &list[n_list++];
    co->cfg = cfg_copy(base);
    co->swept = xcalloc(n_sweeps, sizeof *co->swept);
    struct strbuf label = {0};
    size_t rest = k, stride = total;
    for (size_t s = 0; s < n_sweeps; s++) {
      stride /= sweeps[s].n;
      const char *value = sweeps[s].values[rest / stride];
      rest %= stride;
      co->swept[s].key = xstrdup(sweeps[s].key);
      co->swept[s].value = xstrdup(value);
      co->n_swept = s + 1;
      strbuf_addf(&label, "%s%s=%s", s ? ";" : "", sweeps[s].key, *value ? value : "none");
      if (cfg_set(co->cfg, sweeps[s].key, value, msg) < 0) { /* an element that no table can hold */
        strbuf_free(&label);
        fail(err, "%s:%zu: %s", path, sweeps[s].no, msg);
        goto done;
      }
    }
    co->label = label.s ? label.s : xstrdup("scenario"); /* takes the buffer of the strbuf */
    /* Its own output directory under `out`, named after the label, and the label itself unless an
     * override names the scenario. */
    char *dir = xstrdup(co->label);
    for (char *p = dir; *p; p++)
      if (*p == '/' || *p == ' ') *p = '_';
    char *out_dir = path_join(cfg_get(co->cfg, "out"), dir);
    int ok = cfg_set(co->cfg, "out", out_dir, msg);
    if (ok == 0 && !overridden[key_index("label")]) ok = cfg_set(co->cfg, "label", co->label, msg);
    free(dir);
    free(out_dir);
    if (ok < 0) {
      fail(err, "%s: %s", path, msg);
      goto done;
    }
  }
  rc = 0;

done:
  for (size_t s = 0; s < n_sweeps; s++) cfg_strings_free(sweeps[s].values, sweeps[s].n);
  free(sweeps);
  free(last);
  free(overridden);
  cfg_free(base);
  text_lines_free(lines, n_lines);
  if (rc < 0) {
    cfg_combos_free(list, n_list);
    return -1;
  }
  *combos = list;
  *n = n_list;
  return 0;
}

/* ---- params: the committee and integer expressions ---- */

static bool add_i64(int64_t a, int64_t b, int64_t *r) {
  if (b > 0 ? a > INT64_MAX - b : a < INT64_MIN - b) return false;
  *r = a + b;
  return true;
}

static bool sub_i64(int64_t a, int64_t b, int64_t *r) {
  if (b > 0 ? a < INT64_MIN + b : a > INT64_MAX + b) return false;
  *r = a - b;
  return true;
}

/* a * b for a >= 0. */
static bool mul_i64(int64_t a, int64_t b, int64_t *r) {
  if (a != 0 && b != 0 && (b > 0 ? a > INT64_MAX / b : b != -1 && a > INT64_MIN / b)) return false;
  *r = a * b;
  return true;
}

enum expr_status { EXPR_OK, EXPR_SYNTAX, EXPR_RANGE };

/* expr := term (('+' | '-') term)*     term := INT | VAR | INT VAR | INT '*' VAR     VAR := 'f' | 'n'
 * Blanks may separate the tokens. EXPR_RANGE: a number or the result does not fit 64 bits. *out is
 * written only on EXPR_OK. */
static enum expr_status expr_eval(const char *s, int64_t f, int64_t n, int64_t *out) {
  const unsigned char *p = (const unsigned char *)s;
  int64_t acc = 0;
  bool minus = false;
  for (;;) {
    while (isspace(*p)) p++;
    int64_t term = 1;
    bool has_int = isdigit(*p) != 0;
    if (has_int) {
      for (term = 0; isdigit(*p); p++) {
        int digit = *p - '0';
        if (term > (INT64_MAX - digit) / 10) return EXPR_RANGE;
        term = term * 10 + digit;
      }
      while (isspace(*p)) p++;
      if (*p == '*') {
        do p++;
        while (isspace(*p));
        if (*p != 'f' && *p != 'n') return EXPR_SYNTAX;
      }
    }
    if (*p == 'f' || *p == 'n') {
      if (!mul_i64(term, *p == 'f' ? f : n, &term)) return EXPR_RANGE;
      p++;
    } else if (!has_int) {
      return EXPR_SYNTAX;
    }
    if (!(minus ? sub_i64(acc, term, &acc) : add_i64(acc, term, &acc))) return EXPR_RANGE;
    while (isspace(*p)) p++;
    if (*p != '+' && *p != '-') break;
    minus = *p++ == '-';
  }
  if (*p) return EXPR_SYNTAX;
  *out = acc;
  return EXPR_OK;
}

int cfg_eval_expr(const char *expr, int64_t f, int64_t n, int64_t *out) {
  if (!expr) return -1;
  return expr_eval(expr, f, n, out) == EXPR_OK ? 0 : -1;
}

/* The value of a key that holds an expression. */
static int get_expr(const struct cfg *c, const char *key, int64_t f, int64_t n, int64_t *out, char *err) {
  const char *v = cfg_get(c, key);
  switch (expr_eval(v, f, n, out)) {
    case EXPR_OK: return 0;
    case EXPR_RANGE: return fail(err, "%s: the value of \"%s\" is out of range", key, v);
    case EXPR_SYNTAX: break;
  }
  return fail(err, "%s: bad expression \"%s\"", key, v);
}

/* The largest fault bound whose committee size 3f+1 still fits an int. */
#define CFG_F_MAX ((INT_MAX - 1) / 3)

static int get_int(const struct cfg *c, const char *key, int64_t min, int64_t max, int64_t *out, char *err);
static int get_choice(const struct cfg *c, const char *key, const char *const *names, size_t n, int *out, char *err);

int cfg_committee(const struct cfg *c, struct cfg_committee *out, char *err) {
  memset(out, 0, sizeof *out);
  const char *fs = cfg_get(c, "f");
  int64_t f;
  if (units_parse_int(fs, &f) < 0) return fail(err, "f: bad integer \"%s\"", fs);
  if (f < 1 || f > CFG_F_MAX) return fail(err, "f: must be between 1 and %d, got \"%s\"", CFG_F_MAX, fs);
  out->f = (int)f;
  out->n = 3 * out->f + 1;
  out->q = 2 * out->f + 1;
  out->w = out->f + 1;
  static const char *const kinds[] = {"enumerated", "sampled"};
  int kind;
  int64_t samples;
  if (get_choice(c, "committee", kinds, 2, &kind, err) < 0 || get_int(c, "quorum_samples", 1, 1000000, &samples, err) < 0) {
    memset(out, 0, sizeof *out);
    return -1;
  }
  if (kind == 1) {
    /* with f silent nodes the 2f+1 others are a quorum only if that very set was sampled */
    if (!str_eq(cfg_get(c, "byzantine"), "none"))
      return memset(out, 0, sizeof *out), fail(err, "committee: a sampled committee needs byzantine = none, got byzantine = \"%s\"", cfg_get(c, "byzantine"));
    out->samples = (int)samples;
  }
  return 0;
}

/* ---- params: keys that hold one value ---- */

/* A time that is not negative: every time of the configuration is a duration or an instant >= 0. */
static int get_time(const struct cfg *c, const char *key, sim_time *out, char *err) {
  const char *v = cfg_get(c, key);
  sim_time t;
  if (units_parse_time(v, &t) < 0) return fail(err, "%s: bad time \"%s\"", key, v);
  if (t < 0) return fail(err, "%s: negative time \"%s\"", key, v);
  *out = t;
  return 0;
}

static int get_time_positive(const struct cfg *c, const char *key, sim_time *out, char *err) {
  if (get_time(c, key, out, err) < 0) return -1;
  if (*out == 0) return fail(err, "%s: must be > 0, got \"%s\"", key, cfg_get(c, key));
  return 0;
}

static int get_bw(const struct cfg *c, const char *key, int64_t *out, char *err) {
  const char *v = cfg_get(c, key);
  if (units_parse_bw(v, out) < 0) return fail(err, "%s: bad bandwidth \"%s\"", key, v);
  return 0;
}

static int get_bytes(const struct cfg *c, const char *key, sim_bytes *out, char *err) {
  const char *v = cfg_get(c, key);
  if (units_parse_bytes(v, out) < 0) return fail(err, "%s: bad size \"%s\"", key, v);
  return 0;
}

static int get_bool(const struct cfg *c, const char *key, bool *out, char *err) {
  const char *v = cfg_get(c, key);
  if (units_parse_bool(v, out) < 0) return fail(err, "%s: bad boolean \"%s\"", key, v);
  return 0;
}

/* An integer in [min, max]. */
static int get_int(const struct cfg *c, const char *key, int64_t min, int64_t max, int64_t *out, char *err) {
  const char *v = cfg_get(c, key);
  int64_t i;
  if (units_parse_int(v, &i) < 0) return fail(err, "%s: bad integer \"%s\"", key, v);
  if (i < min) return fail(err, "%s: must be >= %lld, got \"%s\"", key, (long long)min, v);
  if (i > max) return fail(err, "%s: must be <= %lld, got \"%s\"", key, (long long)max, v);
  *out = i;
  return 0;
}

/* A key whose value is one of n names: the index of the name. */
static int get_choice(const struct cfg *c, const char *key, const char *const *names, size_t n, int *out, char *err) {
  const char *v = cfg_get(c, key);
  for (size_t i = 0; i < n; i++) {
    if (str_eq(v, names[i])) {
      *out = (int)i;
      return 0;
    }
  }
  struct strbuf list = {0};
  for (size_t i = 0; i < n; i++) strbuf_addf(&list, "%s%s", i ? " | " : "", names[i]);
  fail(err, "%s: expected %s, got \"%s\"", key, list.s, v);
  strbuf_free(&list);
  return -1;
}

/* ---- params: keys that hold a structure ---- */

/* What an error message is about. */
struct where {
  const char *key;   /* the configuration key */
  const char *value; /* its whole value */
  char *err;
};

/* Splits one item "name=value,name=value" in place. values[i] receives the value of names[i], or NULL
 * when the item does not give it. A field without '=', an unknown name and a repeated name are
 * errors; blank fields are skipped. */
static int fields_parse(const struct where *w, char *item, const char *const *names, size_t n_names, char **values) {
  for (size_t i = 0; i < n_names; i++) values[i] = NULL;
  struct split it = {item, ','};
  for (char *field; (field = split_next(&it));) {
    if (!*field) continue;
    char *eq = strchr(field, '=');
    if (!eq) return fail(w->err, "%s: expected name=value, got \"%s\" in \"%s\"", w->key, field, w->value);
    *eq = 0;
    const char *name = str_trim(field);
    size_t i = 0;
    while (i < n_names && !str_eq(names[i], name)) i++;
    if (i == n_names) return fail(w->err, "%s: unknown field \"%s\" in \"%s\"", w->key, name, w->value);
    if (values[i]) return fail(w->err, "%s: field \"%s\" given twice in \"%s\"", w->key, name, w->value);
    values[i] = str_trim(eq + 1);
  }
  return 0;
}

/* The time of a field, `def` when the field is absent. */
static int field_time(const struct where *w, const char *name, const char *text, sim_time def, sim_time *out) {
  if (!text) {
    *out = def;
    return 0;
  }
  sim_time t;
  if (units_parse_time(text, &t) < 0)
    return fail(w->err, "%s: bad time \"%s\" for %s in \"%s\"", w->key, text, name, w->value);
  if (t < 0) return fail(w->err, "%s: negative time \"%s\" for %s in \"%s\"", w->key, text, name, w->value);
  *out = t;
  return 0;
}

/* A node id in [0, n). */
static int node_parse(const struct where *w, const char *text, int n, sim_node *out) {
  int64_t id;
  if (units_parse_int(text, &id) < 0) return fail(w->err, "%s: bad node id \"%s\" in \"%s\"", w->key, text, w->value);
  if (id < 0 || id >= n)
    return fail(w->err, "%s: node %lld is not in 0..%d in \"%s\"", w->key, (long long)id, n - 1, w->value);
  *out = (sim_node)id;
  return 0;
}

struct ids {
  sim_node *v;
  size_t n, cap;
};

static void ids_add(struct ids *ids, sim_node id) {
  VEC_RESERVE(ids->v, ids->n, ids->cap);
  ids->v[ids->n++] = id;
}

/* Appends the nodes of one group, cut in place: elements separated by '/', each one node id "a" or a
 * range "a-b". `seen` has n flags, one per node already listed: listing a node again is an error. */
static int ids_group(const struct where *w, char *group, int n, bool *seen, struct ids *ids) {
  struct split it = {group, '/'};
  for (char *e; (e = split_next(&it));) {
    if (!*e) return fail(w->err, "%s: empty node id in \"%s\"", w->key, w->value);
    sim_node a, b;
    char *dash = strchr(e + 1, '-'); /* a '-' in first position is a sign, not a range */
    if (dash) {
      *dash = 0;
      if (node_parse(w, e, n, &a) < 0 || node_parse(w, dash + 1, n, &b) < 0) return -1;
      if (b < a) return fail(w->err, "%s: empty range %d-%d in \"%s\"", w->key, a, b, w->value);
    } else {
      if (node_parse(w, e, n, &a) < 0) return -1;
      b = a;
    }
    for (sim_node i = a; i <= b; i++) {
      if (seen[i]) return fail(w->err, "%s: node %d is listed twice in \"%s\"", w->key, i, w->value);
      seen[i] = true;
      ids_add(ids, i);
    }
  }
  return 0;
}

/* The list after "parties=", or NULL when the text has another form. */
static char *parties_text(char *text) {
  char *eq = strchr(text, '=');
  if (!eq) return NULL;
  size_t len = (size_t)(eq - text);
  while (len > 0 && isspace((unsigned char)text[len - 1])) len--;
  return len == 7 && strncmp(text, "parties", 7) == 0 ? eq + 1 : NULL;
}

/* "A|B|C", cut in place: the nodes of every part (a group as above), each node at most once and at
 * least one node in all. */
static int parties_parse(const struct where *w, char *list, int n, sim_node **out, int *count) {
  struct ids ids = {0};
  bool *seen = xcalloc((size_t)n, sizeof *seen);
  int rc = -1;
  struct split it = {list, '|'};
  for (char *part; (part = split_next(&it));) {
    if (!*part) {
      fail(w->err, "%s: empty node id in \"%s\"", w->key, w->value);
      goto done;
    }
    if (ids_group(w, part, n, seen, &ids) < 0) goto done;
  }
  rc = 0;
done:
  free(seen);
  if (rc < 0) {
    free(ids.v);
    return -1;
  }
  *out = ids.v;
  *count = (int)ids.n; /* at most n: every node at most once */
  return 0;
}

/* ---- params: resource models, workload, observers, profile ---- */

int cfg_network(const struct cfg *c, struct network_params *out, char *err) {
  struct network_params p;
  memset(&p, 0, sizeof p);
  memset(out, 0, sizeof *out);
  if (get_time(c, "delta", &p.delta, err) < 0 || get_bw(c, "bw_up", &p.bw_up, err) < 0) return -1;
  if (str_eq(cfg_get(c, "bw_down"), "same")) p.bw_down = p.bw_up;
  else if (get_bw(c, "bw_down", &p.bw_down, err) < 0) return -1;
  if (get_bytes(c, "packet_header", &p.packet_header, err) < 0) return -1;
  *out = p;
  return 0;
}

/* "name=time;name=time" over the names of prim_names; a name that is not mentioned costs 0. */
static int c_prim_parse(const struct cfg *c, sim_time cost[PRIM_COUNT], char *err) {
  const char *value = cfg_get(c, "c_prim");
  struct where w = {"c_prim", value, err};
  char *copy = xstrdup(value);
  bool seen[PRIM_COUNT] = {false};
  int rc = -1;
  struct split it = {copy, ';'};
  for (char *item; (item = split_next(&it));) {
    if (!*item) continue;
    char *eq = strchr(item, '=');
    if (!eq) {
      fail(err, "c_prim: expected name=time, got \"%s\" in \"%s\"", item, value);
      goto done;
    }
    *eq = 0;
    const char *name = str_trim(item), *text = str_trim(eq + 1);
    int k = 0;
    while (k < PRIM_COUNT && !str_eq(prim_names[k], name)) k++;
    if (k == PRIM_COUNT) {
      struct strbuf known = {0};
      for (int j = 0; j < PRIM_COUNT; j++) strbuf_addf(&known, "%s%s", j ? ", " : "", prim_names[j]);
      fail(err, "c_prim: unknown name \"%s\" (the names are %s) in \"%s\"", name, known.s, value);
      strbuf_free(&known);
      goto done;
    }
    if (seen[k]) {
      fail(err, "c_prim: \"%s\" given twice in \"%s\"", name, value);
      goto done;
    }
    seen[k] = true;
    if (field_time(&w, name, text, 0, &cost[k]) < 0) goto done;
  }
  rc = 0;
done:
  free(copy);
  return rc;
}

int cfg_size(const struct cfg *c, struct size_params *out, char *err) {
  struct size_params p;
  memset(&p, 0, sizeof p);
  memset(out, 0, sizeof *out);
  if (get_bytes(c, "header", &p.header, err) < 0) return -1;
  *out = p;
  return 0;
}

int cfg_compute(const struct cfg *c, struct compute_params *out, char *err) {
  static const char *const names[] = {"zero", "table", "measured"};
  static const enum compute_model models[] = {COMPUTE_ZERO, COMPUTE_TABLE, COMPUTE_MEASURED};
  struct compute_params p;
  memset(&p, 0, sizeof p);
  memset(out, 0, sizeof *out);
  int model;
  if (get_choice(c, "cost", names, 3, &model, err) < 0 || get_time(c, "c_msg", &p.c_msg, err) < 0 ||
      get_time(c, "c_poll", &p.c_poll, err) < 0 || get_time(c, "c_out", &p.c_out, err) < 0 ||
      c_prim_parse(c, p.c_prim, err) < 0)
    return -1;
  p.model = models[model];
  *out = p;
  return 0;
}

int cfg_func(const struct cfg *c, struct func_params *out, char *err) {
  struct func_params p;
  memset(&p, 0, sizeof p);
  memset(out, 0, sizeof *out);
  const char *max = cfg_get(c, "asks_int_max");
  int64_t rounds;
  if (units_parse_u64(max, &p.asks_int_max) < 0) return fail(err, "asks_int_max: bad unsigned integer \"%s\"", max);
  if (p.asks_int_max < 1) return fail(err, "asks_int_max: must be >= 1, got \"%s\"", max);
  if (get_bytes(c, "asks_share_bytes", &p.asks_share_bytes, err) < 0 ||
      get_int(c, "asks_deal_rounds", 1, INT_MAX, &rounds, err) < 0 ||
      get_bytes(c, "asks_recon_bytes", &p.asks_recon_bytes, err) < 0)
    return -1;
  p.asks_deal_rounds = (int)rounds;
  *out = p;
  return 0;
}

int cfg_workload(const struct cfg *c, struct workload_params *out, char *err) {
  static const char *const modes[] = {"one_shot", "one-shot"};
  static const char *const inputs[] = {"distinct", "same", "random"};
  static const enum workload_inputs inputs_of[] = {INPUTS_DISTINCT, INPUTS_SAME, INPUTS_RANDOM};
  struct workload_params p;
  memset(&p, 0, sizeof p);
  memset(out, 0, sizeof *out);
  static const char *const faulty_inputs[] = {"invalid", "valid"};
  int mode, in, fin;
  int64_t private_votes;
  if (get_choice(c, "workload", modes, 2, &mode, err) < 0 || get_choice(c, "inputs", inputs, 3, &in, err) < 0 ||
      get_bytes(c, "input_size", &p.input_size, err) < 0 || get_int(c, "private_votes", 0, 1000, &private_votes, err) < 0 ||
      get_time(c, "private_spread", &p.private_spread, err) < 0 || get_time(c, "input_spread", &p.input_spread, err) < 0 ||
      get_choice(c, "faulty_inputs", faulty_inputs, 2, &fin, err) < 0)
    return -1;
  p.faulty_inputs_valid = fin == 1;
  /* private votes are random values that must differ from every input and from one another */
  if (private_votes > 0 && p.input_size < WORKLOAD_PRIVATE_MIN_SIZE)
    return fail(err, "private_votes: private votes need input_size of at least %d bytes, got input_size = %lld", WORKLOAD_PRIVATE_MIN_SIZE,
                (long long)p.input_size);
  /* a node holds its own private votes no later than the other nodes do */
  if (private_votes > 0 && p.input_spread > p.private_spread)
    return fail(err, "input_spread: must not be later than private_spread, got input_spread = \"%s\" and private_spread = \"%s\"",
                cfg_get(c, "input_spread"), cfg_get(c, "private_spread"));
  p.inputs = inputs_of[in];
  p.private_votes = (int)private_votes;
  *out = p;
  return 0;
}

int cfg_observers(const struct cfg *c, struct observer_params *out, char *err) {
  static const char *const formats[] = {"jsonl", "text"};
  struct observer_params p;
  memset(&p, 0, sizeof p);
  memset(out, 0, sizeof *out);
  int format;
  if (get_bool(c, "trace", &p.trace, err) < 0 || get_choice(c, "trace_format", formats, 2, &format, err) < 0 ||
      get_bool(c, "trace_split", &p.trace_split, err) < 0 || get_bytes(c, "memory_cap", &p.memory_cap, err) < 0)
    return -1;
  p.trace_text = format == 1;
  *out = p;
  return 0;
}

int cfg_profile(const struct cfg *c, struct stats_profile *out, char *err) {
  /* the metric names of src/statistics, repeated here: the loader calls into no other component */
  static const char *const metrics[] = {"commit_first", "commit_median", "commit_mean", "commit_last"};
  struct stats_profile p;
  memset(&p, 0, sizeof p);
  memset(out, 0, sizeof *out);
  int headline, ci_metric;
  if (get_choice(c, "headline", metrics, 4, &headline, err) < 0 ||
      get_choice(c, "ci_metric", metrics, 4, &ci_metric, err) < 0)
    return -1;
  snprintf(p.headline, sizeof p.headline, "%s", metrics[headline]);
  snprintf(p.ci_metric, sizeof p.ci_metric, "%s", metrics[ci_metric]);
  *out = p;
  return 0;
}

/* ---- params: scenario ---- */

void cfg_scenario_free(struct scenario_params *p) {
  if (!p) return;
  for (size_t i = 0; i < p->n_windows; i++) {
    free(p->windows[i].pairs);
    free(p->windows[i].group);
  }
  free(p->windows);
  free(p->cpu_speed);
  memset(p, 0, sizeof *p);
}

/* links = all | party:I | pairs:A-B|C-D */
static int links_parse(const struct where *w, char *text, int n, struct scenario_window *win) {
  if (str_eq(text, "all")) {
    win->links = LINKS_ALL;
    return 0;
  }
  if (str_starts(text, "party:")) {
    win->links = LINKS_PARTY;
    return node_parse(w, text + 6, n, &win->party);
  }
  if (!str_starts(text, "pairs:"))
    return fail(w->err, "%s: bad links \"%s\" (all | party:I | pairs:A-B|C-D) in \"%s\"", w->key, text, w->value);
  struct ids ids = {0};
  struct split it = {text + 6, '|'};
  for (char *pair; (pair = split_next(&it));) {
    char *dash = *pair ? strchr(pair + 1, '-') : NULL;
    sim_node a, b;
    if (!dash) {
      fail(w->err, "%s: expected a pair A-B, got \"%s\" in \"%s\"", w->key, pair, w->value);
      free(ids.v);
      return -1;
    }
    *dash = 0;
    if (node_parse(w, pair, n, &a) < 0 || node_parse(w, dash + 1, n, &b) < 0) {
      free(ids.v);
      return -1;
    }
    ids_add(&ids, a);
    ids_add(&ids, b);
  }
  win->links = LINKS_PAIRS;
  win->pairs = ids.v;
  win->n_pairs = ids.n / 2;
  return 0;
}

/* groups = G|G|...: the group number of every node; a node that no group lists is in group 0. */
static int groups_parse(const struct where *w, char *text, int n, int **out) {
  int *group = xcalloc((size_t)n, sizeof *group);
  *out = group; /* owned by the window from here on */
  bool *seen = xcalloc((size_t)n, sizeof *seen);
  struct ids ids = {0};
  int rc = -1, g = 0;
  struct split it = {text, '|'};
  for (char *part; (part = split_next(&it)); g++) {
    if (!*part) {
      fail(w->err, "%s: empty group in \"%s\"", w->key, w->value);
      goto done;
    }
    ids.n = 0;
    if (ids_group(w, part, n, seen, &ids) < 0) goto done;
    for (size_t k = 0; k < ids.n; k++) group[ids.v[k]] = g;
  }
  rc = 0;
done:
  free(seen);
  free(ids.v);
  return rc;
}

/* The windows of one key (spike, partition or slow), appended to p->windows in text order. */
static int windows_parse(const struct cfg *c, const char *key, enum scenario_window_kind kind, int n,
                         struct scenario_params *p, size_t *cap, char *err) {
  static const char *const spike_fields[] = {"t0", "t1", "delta", "links"};
  static const char *const partition_fields[] = {"t0", "t1", "groups"};
  static const char *const slow_fields[] = {"t0", "t1", "party", "factor"};
  const char *const *names = kind == WIN_SPIKE ? spike_fields : kind == WIN_PARTITION ? partition_fields : slow_fields;
  size_t n_names = kind == WIN_PARTITION ? 3 : 4;
  const char *value = cfg_get(c, key);
  struct where w = {key, value, err};
  char *copy = xstrdup(value);
  int rc = -1;
  struct split it = {copy, ';'};
  for (char *item; (item = split_next(&it));) {
    if (!*item) continue;
    VEC_RESERVE(p->windows, p->n_windows, *cap);
    struct scenario_window *win = &p->windows[p->n_windows++]; /* released by cfg_scenario_free on failure */
    memset(win, 0, sizeof *win);
    win->kind = kind;
    win->links = LINKS_ALL;
    win->factor = 1.0;
    char *f[4] = {NULL, NULL, NULL, NULL};
    if (fields_parse(&w, item, names, n_names, f) < 0) goto done;
    if (field_time(&w, "t0", f[0], 0, &win->from) < 0 || field_time(&w, "t1", f[1], 3600 * SIM_NS_PER_S, &win->to) < 0)
      goto done;
    if (win->to < win->from) {
      fail(err, "%s: t1 is before t0 in \"%s\"", key, value);
      goto done;
    }
    switch (kind) {
      case WIN_SPIKE:
        if (field_time(&w, "delta", f[2], 0, &win->delta) < 0) goto done;
        if (f[3] && links_parse(&w, f[3], n, win) < 0) goto done;
        break;
      case WIN_PARTITION:
        if (!f[2]) {
          fail(err, "%s: no groups in \"%s\"", key, value);
          goto done;
        }
        if (groups_parse(&w, f[2], n, &win->group) < 0) goto done;
        break;
      case WIN_SLOW:
        if (f[2] && node_parse(&w, f[2], n, &win->node) < 0) goto done;
        if (f[3] && (units_parse_double(f[3], &win->factor) < 0 || win->factor <= 0)) {
          fail(err, "%s: bad factor \"%s\" (a number > 0) in \"%s\"", key, f[3], value);
          goto done;
        }
        break;
    }
  }
  rc = 0;
done:
  free(copy);
  return rc;
}

/* cpu_speed = node=factor;node=factor: n factors, 1.0 where not given; NULL when no node is given. */
static int cpu_speed_parse(const struct cfg *c, int n, double **out, char *err) {
  const char *value = cfg_get(c, "cpu_speed");
  struct where w = {"cpu_speed", value, err};
  char *copy = xstrdup(value);
  double *speed = NULL;
  bool *seen = NULL;
  int rc = -1;
  struct split it = {copy, ';'};
  for (char *item; (item = split_next(&it));) {
    if (!*item) continue;
    char *eq = strchr(item, '=');
    if (!eq) {
      fail(err, "cpu_speed: expected node=factor, got \"%s\" in \"%s\"", item, value);
      goto done;
    }
    *eq = 0;
    const char *text = str_trim(eq + 1);
    sim_node node;
    double factor;
    if (node_parse(&w, item, n, &node) < 0) goto done;
    if (units_parse_double(text, &factor) < 0 || factor <= 0) {
      fail(err, "cpu_speed: bad factor \"%s\" for node %d (a number > 0) in \"%s\"", text, node, value);
      goto done;
    }
    if (!speed) {
      speed = xmalloc((size_t)n * sizeof *speed);
      for (int i = 0; i < n; i++) speed[i] = 1.0;
      seen = xcalloc((size_t)n, sizeof *seen);
    }
    if (seen[node]) {
      fail(err, "cpu_speed: node %d given twice in \"%s\"", node, value);
      goto done;
    }
    seen[node] = true;
    speed[node] = factor;
  }
  rc = 0;
done:
  free(copy);
  free(seen);
  if (rc < 0) free(speed);
  else *out = speed;
  return rc;
}

/* hold = senders=25%,parity=odd|even|any,delay=5s; the empty value disables the policy. */
static int hold_parse(const struct cfg *c, struct scenario_hold *hold, char *err) {
  static const char *const names[] = {"senders", "parity", "delay"};
  const char *value = cfg_get(c, "hold");
  if (!*value) return 0;
  struct where w = {"hold", value, err};
  char *copy = xstrdup(value), *f[3];
  int rc = -1;
  double percent = 25;
  if (fields_parse(&w, copy, names, 3, f) < 0) goto done;
  if (f[0]) {
    /* the number is parsed without its percent sign, which is put back for the message */
    size_t len = strlen(f[0]);
    bool sign = len > 0 && f[0][len - 1] == '%';
    if (sign) f[0][len - 1] = 0;
    bool ok = units_parse_double(f[0], &percent) == 0 && percent >= 0 && percent <= 100;
    if (sign) f[0][len - 1] = '%';
    if (!ok) {
      fail(err, "hold: bad senders \"%s\" (a percentage from 0 to 100) in \"%s\"", f[0], value);
      goto done;
    }
  }
  hold->parity = HOLD_ANY;
  if (f[1]) {
    if (str_eq(f[1], "odd")) hold->parity = HOLD_ODD;
    else if (str_eq(f[1], "even")) hold->parity = HOLD_EVEN;
    else if (!str_eq(f[1], "any")) {
      fail(err, "hold: bad parity \"%s\" (odd | even | any) in \"%s\"", f[1], value);
      goto done;
    }
  }
  if (field_time(&w, "delay", f[2], 0, &hold->delay) < 0) goto done;
  hold->enabled = true;
  hold->frac = percent / 100;
  rc = 0;
done:
  free(copy);
  return rc;
}

int cfg_scenario(const struct cfg *c, int n, struct scenario_params *out, char *err) {
  struct scenario_params p;
  memset(&p, 0, sizeof p);
  memset(out, 0, sizeof *out);
  if (n < 1) return fail(err, "scenario: n must be >= 1, got %d", n);
  size_t cap = 0;
  /* the windows in their fixed order: spikes, partitions, slow nodes */
  if (get_bool(c, "fifo_links", &p.fifo, err) < 0 || windows_parse(c, "spike", WIN_SPIKE, n, &p, &cap, err) < 0 ||
      windows_parse(c, "partition", WIN_PARTITION, n, &p, &cap, err) < 0 ||
      windows_parse(c, "slow", WIN_SLOW, n, &p, &cap, err) < 0 || cpu_speed_parse(c, n, &p.cpu_speed, err) < 0 ||
      hold_parse(c, &p.hold, err) < 0) {
    cfg_scenario_free(&p);
    return -1;
  }
  *out = p;
  return 0;
}

/* ---- params: adversary ---- */

void cfg_adversary_free(struct adversary_params *p) {
  if (!p) return;
  free(p->faulty_set);
  for (int i = 0; i < p->n_runs_given; i++) free(p->run_sets[i]);
  free(p->run_sets);
  free(p->n_run_sets);
  free(p->withhold_set.parties);
  free(p->split.parties);
  memset(p, 0, sizeof *p);
}

/* byzantine = name|name|...: the behaviours in the order given; a name may be repeated. */
static int behaviours_parse(const struct cfg *c, struct adversary_params *p, char *err) {
  /* the names of src/adversary, repeated here: the loader calls into no other component */
  static const char *const names[] = {"none", "crash", "withhold", "split_brain", "split-brain"};
  static const enum adv_behaviour behaviours[] = {ADV_NONE, ADV_CRASH, ADV_WITHHOLD, ADV_SPLIT_BRAIN, ADV_SPLIT_BRAIN};
  const char *value = cfg_get(c, "byzantine");
  if (!*value) return 0; /* no behaviour allowed: n_allowed = 0 means none */
  char *copy = xstrdup(value);
  int rc = -1;
  struct split it = {copy, '|'};
  for (char *name; (name = split_next(&it));) {
    size_t k = 0;
    while (k < 5 && !str_eq(names[k], name)) k++;
    if (k == 5) {
      fail(err, "byzantine: unknown behaviour \"%s\" (none | crash | withhold | split_brain) in \"%s\"", name, value);
      goto done;
    }
    if (p->n_allowed == ADV_BEHAVIOURS) {
      fail(err, "byzantine: more than %d behaviours in \"%s\"", (int)ADV_BEHAVIOURS, value);
      goto done;
    }
    p->allowed[p->n_allowed++] = behaviours[k];
  }
  rc = 0;
done:
  free(copy);
  return rc;
}

/* withhold_set, split = random | K | parties=A|B */
static int subset_parse(const struct cfg *c, const char *key, int n, struct adv_subset *out, char *err) {
  const char *value = cfg_get(c, key);
  struct where w = {key, value, err};
  if (str_eq(value, "random")) {
    out->kind = ADV_SUBSET_RANDOM;
    return 0;
  }
  char *copy = xstrdup(value), *list = parties_text(copy);
  int rc;
  int64_t size;
  if (list) {
    out->kind = ADV_SUBSET_PARTIES;
    rc = parties_parse(&w, list, n, &out->parties, &out->n_parties);
  } else if (units_parse_int(value, &size) == 0 && size >= 0 && size <= INT_MAX) {
    out->kind = ADV_SUBSET_SIZE;
    out->size = (int)size;
    rc = 0;
  } else {
    rc = fail(err, "%s: expected random, a number of nodes or parties=A|B, got \"%s\"", key, value);
  }
  free(copy);
  return rc;
}

/* faulty_count = random | f | an expression over f and n */
static int count_parse(const struct cfg *c, int n, int f, struct adversary_params *p, char *err) {
  const char *value = cfg_get(c, "faulty_count");
  if (str_eq(value, "random")) {
    p->count = ADV_COUNT_RANDOM;
    return 0;
  }
  if (str_eq(value, "f")) {
    p->count = ADV_COUNT_F;
    return 0;
  }
  int64_t k;
  if (get_expr(c, "faulty_count", f, n, &k, err) < 0) return -1;
  if (k < 0) return fail(err, "faulty_count: must be >= 0, got %lld from \"%s\"", (long long)k, value);
  if (k > INT_MAX) return fail(err, "faulty_count: the value of \"%s\" is out of range", value);
  p->count = ADV_COUNT_K;
  p->count_k = (int)k;
  return 0;
}

/* faulty_set = random | parties=A|B | runs=A|B;C|D;... (one set per execution, in the order of the
 * execution numbers) */
static int placement_parse(const struct cfg *c, int n, struct adversary_params *p, char *err) {
  const char *value = cfg_get(c, "faulty_set");
  if (str_eq(value, "random")) return 0;
  struct where w = {"faulty_set", value, err};
  if (strncmp(value, "runs=", 5) == 0) {
    char *copy = xstrdup(value + 5);
    int rc = 0;
    struct split it = {copy, ';'};
    for (char *part; rc == 0 && (part = split_next(&it));) {
      sim_node *set = NULL;
      int count = 0;
      char *one = xstrdup(part);
      rc = *one ? parties_parse(&w, one, n, &set, &count) : fail(err, "faulty_set: empty set in \"%s\"", value);
      free(one);
      if (rc == 0) {
        p->run_sets = xrealloc(p->run_sets, (size_t)(p->n_runs_given + 1) * sizeof *p->run_sets);
        p->n_run_sets = xrealloc(p->n_run_sets, (size_t)(p->n_runs_given + 1) * sizeof *p->n_run_sets);
        p->run_sets[p->n_runs_given] = set;
        p->n_run_sets[p->n_runs_given++] = count;
      }
    }
    free(copy);
    if (rc == 0 && p->n_runs_given == 0) rc = fail(err, "faulty_set: no set in \"%s\"", value);
    return rc;
  }
  char *copy = xstrdup(value), *list = parties_text(copy);
  int rc = list ? parties_parse(&w, list, n, &p->faulty_set, &p->n_faulty_set)
                : fail(err, "faulty_set: expected random or parties=A|B, got \"%s\" (one set per execution: runs=A|B;C|D)", value);
  free(copy);
  p->set_given = rc == 0;
  return rc;
}

int cfg_adversary(const struct cfg *c, int n, int f, struct adversary_params *out, char *err) {
  struct adversary_params p;
  memset(&p, 0, sizeof p);
  memset(out, 0, sizeof *out);
  if (n < 1) return fail(err, "adversary: n must be >= 1, got %d", n);
  if (f < 0) return fail(err, "adversary: f must be >= 0, got %d", f);
  const char *input = cfg_get(c, "split_input");
  p.crash_random = str_eq(cfg_get(c, "crash_at"), "random");
  p.split_input_random = str_eq(input, "random");
  int rc = 0;
  if (behaviours_parse(c, &p, err) < 0 || count_parse(c, n, f, &p, err) < 0 || placement_parse(c, n, &p, err) < 0 ||
      (!p.crash_random && get_time(c, "crash_at", &p.crash_at, err) < 0) ||
      subset_parse(c, "withhold_set", n, &p.withhold_set, err) < 0 || subset_parse(c, "split", n, &p.split, err) < 0)
    rc = -1;
  else if (!p.split_input_random && units_parse_u64(input, &p.split_input_id) < 0)
    rc = fail(err, "split_input: expected random or a node id, got \"%s\"", input);
  /* input_size is the workload's key: the second input of a split-brain node has that length */
  else if (get_bytes(c, "input_size", &p.input_size, err) < 0 ||
           get_bytes(c, "garbage_bytes", &p.garbage_bytes, err) < 0 ||
           get_time(c, "garbage_period", &p.garbage_period, err) < 0)
    rc = -1;
  if (rc < 0) {
    cfg_adversary_free(&p);
    return -1;
  }
  *out = p;
  return 0;
}

/* ---- params: runner ---- */

void cfg_run_free(struct run_opts *o) {
  if (!o) return;
  free(o->protocol_c);
  free(o->lean_prefix);
  free(o->memoize);
  free(o->cc);
  free(o->cache);
  free(o->seeds);
  free(o->out);
  free(o->label);
  memset(o, 0, sizeof *o);
}

/* seeds = K,K,...: execution indices; blank items are skipped. */
static int seeds_parse(const struct cfg *c, int **out, size_t *count, char *err) {
  const char *value = cfg_get(c, "seeds");
  char *copy = xstrdup(value);
  int *seeds = NULL;
  size_t n = 0, cap = 0;
  int rc = 0;
  struct split it = {copy, ','};
  for (char *item; rc == 0 && (item = split_next(&it));) {
    if (!*item) continue;
    int64_t k;
    if (units_parse_int(item, &k) < 0 || k < 0 || k > INT_MAX) {
      rc = fail(err, "seeds: bad execution index \"%s\" in \"%s\"", item, value);
    } else {
      VEC_RESERVE(seeds, n, cap);
      seeds[n++] = (int)k;
    }
  }
  free(copy);
  if (rc < 0) {
    free(seeds);
    return -1;
  }
  *out = seeds;
  *count = n;
  return 0;
}

int cfg_run(const struct cfg *c, struct run_opts *out, char *err) {
  struct run_opts o;
  memset(&o, 0, sizeof o);
  memset(out, 0, sizeof *out);
  int64_t runs, max_runs, jobs;
  const char *seed = cfg_get(c, "seed"), *until_ci = cfg_get(c, "until_ci");
  if (get_int(c, "runs", 1, INT_MAX, &runs, err) < 0 || get_int(c, "max_runs", 1, INT_MAX, &max_runs, err) < 0)
    return -1;
  if (units_parse_u64(seed, &o.seed) < 0) return fail(err, "seed: bad unsigned integer \"%s\"", seed);
  if (units_parse_double(until_ci, &o.until_ci) < 0) return fail(err, "until_ci: bad number \"%s\"", until_ci);
  if (o.until_ci < 0) return fail(err, "until_ci: must be >= 0, got \"%s\"", until_ci);
  if (get_int(c, "jobs", 1, INT_MAX, &jobs, err) < 0 || get_time_positive(c, "t_max", &o.t_max, err) < 0 ||
      get_int(c, "e_max", 1, INT64_MAX, &o.e_max, err) < 0 ||
      get_time_positive(c, "poll_period", &o.poll_period, err) < 0 ||
      get_time_positive(c, "call_budget", &o.call_budget, err) < 0 ||
      get_bytes(c, "max_payload", &o.max_payload, err) < 0)
    return -1;
  if (o.max_payload < 1) return fail(err, "max_payload: must be > 0, got \"%s\"", cfg_get(c, "max_payload"));
  static const char *const isolations[] = {"none", "process", "confined"};
  static const enum run_isolation isolation_of[] = {ISOLATION_NONE, ISOLATION_PROCESS, ISOLATION_CONFINED};
  int isolation;
  if (get_choice(c, "isolation", isolations, 3, &isolation, err) < 0) return -1;
  o.isolation = isolation_of[isolation];
  if (seeds_parse(c, &o.seeds, &o.n_seeds, err) < 0) return -1;
  o.runs = (int)runs;
  o.max_runs = (int)max_runs;
  o.jobs = (int)jobs;
  o.protocol_c = xstrdup(cfg_get(c, "protocol_c"));
  o.lean_prefix = xstrdup(cfg_get(c, "lean_prefix"));
  o.cc = xstrdup(cfg_get(c, "cc"));
  o.cache = xstrdup(cfg_get(c, "cache"));
  o.memoize = xstrdup(cfg_get(c, "memoize"));
  const char *derivation = cfg_get(c, "seed_derivation");
  if (!str_eq(derivation, "legacy") && !str_eq(derivation, "one_way")) {
    cfg_run_free(&o);
    return fail(err, "seed_derivation: expected legacy or one_way, got \"%s\"", derivation);
  }
  o.one_way = str_eq(derivation, "one_way");
  o.out = xstrdup(cfg_get(c, "out"));
  o.label = xstrdup(cfg_get(c, "label"));
  *out = o;
  return 0;
}
