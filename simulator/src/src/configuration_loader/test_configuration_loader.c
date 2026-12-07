/* Tests of the configuration loader: the registry, the table, the text layer (files, sweep lists,
 * sweep expansion, command line, save and load) and the typed params of every component. */
#include <dirent.h>
#include <signal.h>
#include <stdarg.h>
#include <sys/wait.h>

#include "common/test_util.h"
#include "common/util.h"
#include "configuration_loader/config.h"

/* ---- helpers ---- */

static char tmp_dir[512];

/* The path of a file in the test directory (malloc'ed). */
static char *tmp_path(const char *name) { return path_join(tmp_dir, name); }

/* Writes a file into the test directory and returns its path (malloc'ed). */
static char *tmp_file(const char *name, const char *text) {
  char *path = tmp_path(name);
  if (file_write(path, text) != 0) {
    perror(path);
    exit(2);
  }
  return path;
}

/* Removes the test directory and the files in it. */
static void tmp_cleanup(void) {
  DIR *d = opendir(tmp_dir);
  if (!d) return;
  for (struct dirent *e; (e = readdir(d));) {
    if (!strcmp(e->d_name, ".") || !strcmp(e->d_name, "..")) continue;
    char *path = tmp_path(e->d_name);
    unlink(path);
    free(path);
  }
  closedir(d);
  rmdir(tmp_dir);
}

/* The next line of a text: its start, and its length without the newline in *len; NULL at the end. */
static const char *next_line(const char **cursor, size_t *len) {
  const char *line = *cursor;
  if (!line || !*line) return NULL;
  const char *end = strchr(line, '\n');
  *len = end ? (size_t)(end - line) : strlen(line);
  *cursor = end ? end + 1 : line + *len;
  return line;
}

/* Whether a message is the expected one, as far as it fits the error buffer. */
static bool message_is(const char *err, const char *want) { return strncmp(err, want, CFG_ERR - 1) == 0; }

/* The messages about a test file start with its name, and the test directory may have a name so long
 * that the buffer ends before the rest. Whether a message starts with the name, as far as it fits: */
static bool names_file(const char *err, const char *path) {
  size_t len = strlen(path);
  return strncmp(err, path, len < CFG_ERR - 1 ? len : CFG_ERR - 1) == 0;
}

/* Whether such a message contains `text`, or is cut by the end of the buffer. */
static bool mentions(const char *err, const char *text) { return strstr(err, text) != NULL || strlen(err) == CFG_ERR - 1; }

/* A table of defaults with the given key, value pairs set; the list ends with NULL. */
static struct cfg *table(const char *key, ...) {
  struct cfg *c = cfg_new();
  char err[CFG_ERR];
  va_list ap;
  va_start(ap, key);
  while (key) {
    const char *value = va_arg(ap, const char *);
    if (cfg_set(c, key, value, err) < 0) {
      printf("table(): %s\n", err); /* a mistake of the test itself */
      exit(2);
    }
    key = va_arg(ap, const char *);
  }
  va_end(ap);
  return c;
}

/* Whether two tables hold the same value for every key; prints the keys that differ. */
static bool same_table(const struct cfg *a, const struct cfg *b) {
  bool same = true;
  for (size_t i = 0; i < cfg_registry_len; i++) {
    const char *key = cfg_registry[i].key;
    if (strcmp(cfg_get(a, key), cfg_get(b, key)) != 0) {
      printf("       %s: \"%s\" and \"%s\"\n", key, cfg_get(a, key), cfg_get(b, key));
      same = false;
    }
  }
  return same;
}

enum builder { B_COMMITTEE, B_NETWORK, B_COMPUTE, B_FUNC, B_WORKLOAD, B_SCENARIO, B_ADVERSARY, B_OBSERVERS, B_PROFILE, B_RUN };

/* Runs one builder on a table, with n = 4 and f = 1 where the builder takes them, and releases what
 * it built. The release also runs after a failure: a failed builder must leave nothing to release. */
static int build(enum builder b, const struct cfg *c, char *err) {
  int rc = -2;
  switch (b) {
    case B_COMMITTEE: {
      struct cfg_committee p;
      rc = cfg_committee(c, &p, err);
      break;
    }
    case B_NETWORK: {
      struct network_params p;
      rc = cfg_network(c, &p, err);
      break;
    }
    case B_COMPUTE: {
      struct compute_params p;
      rc = cfg_compute(c, &p, err);
      break;
    }
    case B_FUNC: {
      struct func_params p;
      rc = cfg_func(c, &p, err);
      break;
    }
    case B_WORKLOAD: {
      struct workload_params p;
      rc = cfg_workload(c, &p, err);
      break;
    }
    case B_SCENARIO: {
      struct scenario_params p;
      rc = cfg_scenario(c, 4, &p, err);
      cfg_scenario_free(&p);
      break;
    }
    case B_ADVERSARY: {
      struct adversary_params p;
      rc = cfg_adversary(c, 4, 1, &p, err);
      cfg_adversary_free(&p);
      break;
    }
    case B_OBSERVERS: {
      struct observer_params p;
      rc = cfg_observers(c, &p, err);
      break;
    }
    case B_PROFILE: {
      struct stats_profile p;
      rc = cfg_profile(c, &p, err);
      break;
    }
    case B_RUN: {
      struct run_opts p;
      rc = cfg_run(c, &p, err);
      cfg_run_free(&p);
      break;
    }
  }
  return rc;
}

/* Whether the builder rejects `key = value`, every other key at its default, with a message that
 * starts with "<key>: " and contains `needle`. */
static bool rejects(enum builder b, const char *key, const char *value, const char *needle) {
  char err[CFG_ERR] = "", prefix[64];
  struct cfg *c = table(key, value, NULL);
  int rc = build(b, c, err);
  cfg_free(c);
  snprintf(prefix, sizeof prefix, "%s: ", key);
  bool ok = rc == -1 && str_starts(err, prefix) && strstr(err + strlen(prefix), needle) != NULL;
  if (!ok) printf("       %s = %s: result %d, message \"%s\", expected to find \"%s\"\n", key, value, rc, err, needle);
  return ok;
}

struct bad_value {
  enum builder builder;
  const char *key, *value;
  const char *needle; /* must be part of the message, after "<key>: " */
};

/* One check per malformed value. */
static void check_rejected(const struct bad_value *list, size_t n) {
  for (size_t i = 0; i < n; i++) {
    char name[200];
    snprintf(name, sizeof name, "rejected: %s = %s", list[i].key, list[i].value);
    T_CHECK(name, rejects(list[i].builder, list[i].key, list[i].value, list[i].needle));
  }
}

/* ---- registry ---- */

static const struct {
  const char *key, *def, *component;
} expected_keys[] = {
    {"protocol_c", "extraction/extraced_submissions/Das", "runner"},
    {"lean_prefix", "", "runner"},
    {"cc", "cc", "runner"},
    {"cache", "build/cache", "runner"},
    {"memoize", "", "runner"},
    {"seed_derivation", "legacy", "runner"},
    {"runs", "30", "runner"},
    {"max_runs", "1000", "runner"},
    {"seed", "1", "runner"},
    {"seeds", "", "runner"},
    {"until_ci", "0.05", "runner"},
    {"jobs", "1", "runner"},
    {"t_max", "120s", "runner"},
    {"e_max", "200000000", "runner"},
    {"poll_period", "5ms", "runner"},
    {"call_budget", "1s", "runner"},
    {"max_payload", "1MiB", "runner"},
    {"isolation", "none", "runner"},
    {"out", "results/run", "runner"},
    {"label", "", "runner"},
    {"headline", "commit_last", "profile"},
    {"ci_metric", "commit_last", "profile"},
    {"workload", "one_shot", "workload"},
    {"f", "1", "workload"},
    {"committee", "enumerated", "workload"},
    {"quorum_samples", "200", "workload"},
    {"inputs", "distinct", "workload"},
    {"input_size", "512", "workload"},
    {"private_votes", "0", "workload"},
    {"private_spread", "10s", "workload"},
    {"input_spread", "0", "workload"},
    {"faulty_inputs", "invalid", "workload"},
    {"delta", "50ms", "network"},
    {"bw_up", "100Mbit", "network"},
    {"bw_down", "same", "network"},
    {"packet_header", "66", "network"},
    {"header", "5", "size"},
    {"cost", "table", "compute"},
    {"c_msg", "40us", "compute"},
    {"c_poll", "20us", "compute"},
    {"c_out", "0", "compute"},
    {"c_prim", "hash=0.5us;asks_eval=0.5us;asks_share=50us;asks_recon=50us", "compute"},
    {"asks_int_max", "4294967296", "functionality"},
    {"asks_share_bytes", "64", "functionality"},
    {"asks_deal_rounds", "3", "functionality"},
    {"asks_recon_bytes", "64", "functionality"},
    {"fifo_links", "false", "scenario"},
    {"spike", "", "scenario"},
    {"partition", "", "scenario"},
    {"slow", "", "scenario"},
    {"cpu_speed", "", "scenario"},
    {"hold", "", "scenario"},
    {"byzantine", "none", "adversary"},
    {"faulty_count", "f", "adversary"},
    {"faulty_set", "random", "adversary"},
    {"crash_at", "0", "adversary"},
    {"withhold_set", "random", "adversary"},
    {"split", "random", "adversary"},
    {"split_input", "random", "adversary"},
    {"garbage_bytes", "0", "adversary"},
    {"garbage_period", "0", "adversary"},
    {"trace", "false", "observers"},
    {"trace_format", "jsonl", "observers"},
    {"trace_split", "false", "observers"},
    {"memory_cap", "0", "observers"},
};

static void test_registry(void) {
  T_SECTION("registry");
  size_t expected = sizeof expected_keys / sizeof expected_keys[0];
  T_CHECK_INT("65 keys", cfg_registry_len, 65);
  int wrong = 0, undocumented = 0, twice = 0, regrouped = 0;
  for (size_t i = 0; i < cfg_registry_len && i < expected; i++) {
    const struct cfg_key *k = &cfg_registry[i];
    if (strcmp(k->key, expected_keys[i].key) || strcmp(k->def, expected_keys[i].def) || strcmp(k->component, expected_keys[i].component)) {
      printf("       entry %zu is %s = \"%s\" (%s)\n", i, k->key, k->def, k->component);
      wrong++;
    }
    if (!k->doc || !*k->doc) undocumented++;
    /* a component whose keys are not in one block would get two headers in a saved file */
    bool starts_block = i > 0 && strcmp(cfg_registry[i - 1].component, k->component) != 0;
    for (size_t j = 0; j < i; j++) {
      if (!strcmp(cfg_registry[j].key, k->key)) twice++;
      if (starts_block && !strcmp(cfg_registry[j].component, k->component)) regrouped++;
    }
  }
  T_CHECK_INT("keys, defaults and components are the specified ones, in order", wrong + (cfg_registry_len != expected), 0);
  T_CHECK_INT("every key has a description", undocumented, 0);
  T_CHECK_INT("no key is registered twice", twice, 0);
  T_CHECK_INT("the keys of a component form one block", regrouped, 0);

  const struct cfg_key *k = cfg_lookup("delta");
  T_CHECK("lookup of a key", k && !strcmp(k->key, "delta") && !strcmp(k->def, "50ms") && !strcmp(k->component, "network") &&
                                 !strcmp(k->doc, "one-way propagation delay"));
  T_CHECK("lookup of the first and the last key", cfg_lookup("protocol_c") == &cfg_registry[0] && cfg_lookup("memory_cap") == &cfg_registry[cfg_registry_len - 1]);
  T_CHECK("lookup of an unknown key gives NULL", cfg_lookup("no_such_key") == NULL && cfg_lookup("") == NULL && cfg_lookup("Delta") == NULL && cfg_lookup(NULL) == NULL);
  /* what the simulator fixes is no key: the committee follows from f, and every node starts at time 0
   * with the valid votes */
  static const char *const fixed[] = {"n", "quorum", "weak_quorum", "start_skew", "valid_votes", "vote_delay"};
  int registered = 0;
  for (size_t i = 0; i < sizeof fixed / sizeof fixed[0]; i++) registered += cfg_lookup(fixed[i]) != NULL;
  T_CHECK_INT("the number of nodes, the quorum sizes, a start skew and vote options are not keys", registered, 0);
  int size_keys = 0;
  for (size_t i = 0; i < cfg_registry_len; i++) size_keys += !strcmp(cfg_registry[i].component, "size");
  T_CHECK_INT("the size model has one key, the header of a datagram", size_keys, 1);
  k = cfg_lookup("f");
  T_CHECK("the fault bound is the one key of the committee, with the default 1", k && !strcmp(k->def, "1") && !strcmp(k->component, "workload"));

  T_SECTION("registry: listing");
  char *path = tmp_path("params.txt");
  FILE *f = fopen(path, "w");
  T_CHECK("the listing file opens", f != NULL);
  if (f) {
    cfg_print_registry(f);
    fclose(f);
  }
  char *text = file_read(path, NULL);
  int lines = 0, headers = 0;
  const char *cursor = text;
  size_t len;
  for (const char *line; (line = next_line(&cursor, &len));) {
    lines++;
    if (!str_starts(line, "  --")) headers++;
  }
  T_CHECK_INT("one line per key and one per component", lines, 65 + 10);
  T_CHECK_INT("ten component lines", headers, 10);
  T_CHECK("the component name comes before its keys", text && str_starts(text, "runner\n  --protocol_c "));
  T_CHECK("a line: padded key, default in brackets, description",
          text && strstr(text, "\nnetwork\n  --delta             [50ms]                      one-way propagation delay\n"));
  T_CHECK("an empty default", text && strstr(text, "\n  --label             []                          scenario label used in summary rows\n"));
  T_CHECK("a key of 16 characters", text && strstr(text, "\n  --asks_share_bytes  [64]                        payload of one datagram of a sharing round\n"));
  T_CHECK("a long default is cut to 24 characters ending in ...",
          text && strstr(text, "\n  --c_prim            [hash=0.5us;asks_eval=...]  cost per functionality request, by name ") &&
              strstr(text, "\n  --protocol_c        [extraction/extraced_s...]  directory of the protocol's extracted C package "));
  T_CHECK("the last line", text && str_ends(text, "\n  --memory_cap        [0]                         resource ledger: retained bytes per node above "
                                                  "which a violation is reported (0 = off)\n"));
  free(text);
  free(path);
}

/* ---- table ---- */

static void on_abort(int sig) {
  (void)sig;
  _exit(77);
}

/* Whether cfg_get of an unregistered key aborts the process. A child process makes the call. It
 * catches the abort and exits with a status of its own, so that no core dump is produced. */
static bool get_aborts(const struct cfg *c) {
  fflush(stdout);
  pid_t pid = fork();
  if (pid < 0) return false;
  if (pid == 0) {
    signal(SIGABRT, on_abort);
    if (!freopen("/dev/null", "w", stderr)) _exit(3);
    (void)cfg_get(c, "no_such_key");
    _exit(0);
  }
  int status = 0;
  return waitpid(pid, &status, 0) == pid && WIFEXITED(status) && WEXITSTATUS(status) == 77;
}

static void test_table(void) {
  char err[CFG_ERR] = "";
  T_SECTION("table");
  struct cfg *c = cfg_new();
  int differ = 0, refused = 0;
  for (size_t i = 0; i < cfg_registry_len; i++) differ += strcmp(cfg_get(c, cfg_registry[i].key), cfg_registry[i].def) != 0;
  T_CHECK_INT("a new table holds the default of every key", differ, 0);
  for (size_t i = 0; i < cfg_registry_len; i++)
    refused += cfg_set(c, cfg_registry[i].key, cfg_registry[i].def, err) != 0 || strcmp(cfg_get(c, cfg_registry[i].key), cfg_registry[i].def) != 0;
  T_CHECK_INT("every default can be set and is stored unchanged", refused, 0);

  T_CHECK("set and get", cfg_set(c, "delta", "10ms", err) == 0 && !strcmp(cfg_get(c, "delta"), "10ms"));
  T_CHECK("the value is trimmed", cfg_set(c, "delta", " \t 20 ms \r\n", err) == 0 && !strcmp(cfg_get(c, "delta"), "20 ms"));
  T_CHECK("the value may be empty", cfg_set(c, "label", "", err) == 0 && !strcmp(cfg_get(c, "label"), "") && cfg_set(c, "out", "   ", err) == 0 &&
                                        !strcmp(cfg_get(c, "out"), ""));
  char buf[16] = "abc";
  cfg_set(c, "label", buf, err);
  buf[0] = 'X';
  T_CHECK_STR("the value is copied", cfg_get(c, "label"), "abc");
  T_CHECK("a key can be set to its own value", cfg_set(c, "label", cfg_get(c, "label"), err) == 0 && !strcmp(cfg_get(c, "label"), "abc"));
  T_CHECK("a key can be set to a part of its own value", cfg_set(c, "label", cfg_get(c, "label") + 1, err) == 0 && !strcmp(cfg_get(c, "label"), "bc"));

  err[0] = 0;
  T_CHECK("an unregistered key is refused", cfg_set(c, "no_such_key", "1", err) == -1);
  T_CHECK_STR("the message names the key", err, "unknown key \"no_such_key\"");
  T_CHECK("keys are case-sensitive and not trimmed", cfg_set(c, "Delta", "1", err) == -1 && cfg_set(c, " delta", "1", err) == -1 && cfg_set(c, "", "1", err) == -1);
  T_CHECK("the error buffer is optional", cfg_set(c, "no_such_key", "1", NULL) == -1 && cfg_set(c, "label", "a#b", NULL) == -1);
  T_CHECK("a NULL key is no key, a NULL value is the empty value",
          cfg_set(c, NULL, "1", err) == -1 && !strcmp(err, "unknown key \"\"") && cfg_set(c, "label", NULL, err) == 0 && !strcmp(cfg_get(c, "label"), ""));

  /* the table holds only what one `key = value` line of a file expresses */
  cfg_set(c, "label", "kept", err);
  T_CHECK("a value with '#' is refused", cfg_set(c, "label", "run #3", err) == -1 && !strcmp(err, "label: a value cannot contain '#': \"run #3\""));
  T_CHECK("a value with a line break is refused",
          cfg_set(c, "label", "a\nb", err) == -1 && !strcmp(err, "label: a value cannot contain a line break: \"a\nb\"") && cfg_set(c, "label", "a\rb", err) == -1);
  T_CHECK("a sweep list is refused",
          cfg_set(c, "f", "{1, 2}", err) == -1 && !strcmp(err, "f: a sweep list is not allowed here: \"{1, 2}\"") && cfg_set(c, "label", " {} ", err) == -1);
  T_CHECK_STR("a refused value leaves the key as it was", cfg_get(c, "label"), "kept");
  T_CHECK("braces that do not enclose the whole value are no list",
          cfg_set(c, "label", "a{b}c", err) == 0 && cfg_set(c, "label", "{a} b", err) == 0 && cfg_set(c, "label", "a {b}", err) == 0 && cfg_set(c, "label", "{", err) == 0 &&
              cfg_set(c, "label", "}", err) == 0 && cfg_set(c, "label", "}{", err) == 0 && !strcmp(cfg_get(c, "label"), "}{"));

  T_SECTION("table: copy");
  cfg_set(c, "delta", "1ms", err);
  cfg_set(c, "label", "original", err);
  struct cfg *d = cfg_copy(c);
  T_CHECK("a copy holds the same values", same_table(c, d));
  T_CHECK("the copy has its own strings", cfg_get(c, "delta") != cfg_get(d, "delta") && cfg_get(c, "protocol_c") != cfg_get(d, "protocol_c"));
  cfg_set(d, "delta", "2ms", err);
  T_CHECK_STR("changing the copy leaves the original", cfg_get(c, "delta"), "1ms");
  cfg_set(c, "label", "changed", err);
  T_CHECK_STR("changing the original leaves the copy", cfg_get(d, "label"), "original");
  T_CHECK("get of an unregistered key aborts", get_aborts(c));
  cfg_free(c);
  T_CHECK("the copy outlives the original", !strcmp(cfg_get(d, "delta"), "2ms") && !strcmp(cfg_get(d, "label"), "original") && !strcmp(cfg_get(d, "bw_down"), "same"));
  cfg_free(d);
  cfg_free(NULL);
  T_CHECK("a NULL table is copied to NULL and freed without effect", cfg_copy(NULL) == NULL);
}

/* ---- text: files ---- */

static void test_files(void) {
  char err[CFG_ERR] = "";
  struct cfg_pair *pairs = NULL;
  size_t n = 0;

  T_SECTION("text: file parsing");
  char *path = tmp_file("basic.cfg", "# a comment line\n"
                                     "f = 7   # trailing comment\n"
                                     "\n"
                                     "   \t  \n"
                                     "  bw_up=  10Mbit\n"
                                     "label =\n"
                                     "c_prim = hash=1us;asks_eval=2us\n"
                                     "out\t=\tresults/x y\t\n"
                                     "# delta = 1ms\n"
                                     "   # indented = comment\n"
                                     "byzantine = none|crash");
  T_CHECK("a file is parsed", cfg_parse_file(path, &pairs, &n, err) == 0);
  T_CHECK_INT("comments and blank lines give no pair", n, 6);
  if (n == 6) {
    T_CHECK("the pairs come in file order", !strcmp(pairs[0].key, "f") && !strcmp(pairs[1].key, "bw_up") && !strcmp(pairs[2].key, "label") &&
                                                !strcmp(pairs[3].key, "c_prim") && !strcmp(pairs[4].key, "out") && !strcmp(pairs[5].key, "byzantine"));
    T_CHECK_STR("a trailing comment is cut and the value trimmed", pairs[0].value, "7");
    T_CHECK_STR("blanks around the key and the value are optional", pairs[1].value, "10Mbit");
    T_CHECK_STR("the value may be empty", pairs[2].value, "");
    T_CHECK_STR("the line is split at the first '='", pairs[3].value, "hash=1us;asks_eval=2us");
    T_CHECK_STR("tabs are blanks, blanks inside a value stay", pairs[4].value, "results/x y");
    T_CHECK_STR("the last line needs no newline", pairs[5].value, "none|crash");
  }
  cfg_pairs_free(pairs, n);
  free(path);

  path = tmp_file("crlf.cfg", "delta = 5ms\r\n\r\nf = 10\r\nlabel =\r\n");
  T_CHECK("a file with CRLF line ends", cfg_parse_file(path, &pairs, &n, err) == 0 && n == 3 && !strcmp(pairs[0].value, "5ms") && !strcmp(pairs[1].value, "10") &&
                                            !strcmp(pairs[2].key, "label") && !strcmp(pairs[2].value, ""));
  cfg_pairs_free(pairs, n);
  free(path);

  path = tmp_file("empty.cfg", "");
  T_CHECK("an empty file has no pair", cfg_parse_file(path, &pairs, &n, err) == 0 && n == 0);
  cfg_pairs_free(pairs, n);
  free(path);
  path = tmp_file("comments.cfg", "# only\n\n   # comments = here\n");
  T_CHECK("a file of comments has no pair", cfg_parse_file(path, &pairs, &n, err) == 0 && n == 0);
  cfg_pairs_free(pairs, n);
  free(path);
  cfg_pairs_free(NULL, 0);

  T_SECTION("text: file errors");
  path = tmp_file("noeq.cfg", "f = 4\n\n# comment\nthis line has no equal sign   # really\ndelta = 1ms\n");
  char want[CFG_ERR + 600];
  snprintf(want, sizeof want, "%s:4: expected key = value, got \"this line has no equal sign\"", path);
  struct cfg_pair dummy = {NULL, NULL};
  pairs = &dummy;
  n = 99;
  err[0] = 0;
  T_CHECK("a line without '=' is an error", cfg_parse_file(path, &pairs, &n, err) == -1);
  T_CHECK("the message names the file, the line and the text", message_is(err, want));
  T_CHECK("nothing is returned on error", pairs == NULL && n == 0);
  free(path);
  path = tmp_file("nokey.cfg", "f = 4\n  = 5\n");
  snprintf(want, sizeof want, "%s:2: expected key = value, got \"= 5\"", path);
  T_CHECK("a line without a key is an error", cfg_parse_file(path, &pairs, &n, err) == -1 && message_is(err, want));
  free(path);
  path = tmp_path("missing.cfg");
  T_CHECK("a missing file is an error that names it", cfg_parse_file(path, &pairs, &n, err) == -1 && str_starts(err, "cannot read ") && mentions(err, path) && pairs == NULL);
  free(path);
  T_CHECK("a directory is not a file", cfg_parse_file(tmp_dir, &pairs, &n, err) == -1 && str_starts(err, "cannot read "));
  path = tmp_path("binary.cfg");
  FILE *f = fopen(path, "wb");
  if (f) {
    fwrite("f = 4\n\0delta = 1ms\n", 1, 19, f);
    fclose(f);
  }
  T_CHECK("a file with a NUL byte is refused, not cut short", cfg_parse_file(path, &pairs, &n, err) == -1 && names_file(err, path) && mentions(err, "NUL"));
  free(path);

  T_SECTION("text: loading a file into a table");
  struct cfg *c = cfg_new();
  path = tmp_file("load.cfg", "f = 7   # seven\n"
                              "bw_up = {10Mbit, 50Mbit}\n"
                              "byzantine = none|crash\n"
                              "label =\n"
                              "delta = 1ms\n"
                              "spike = {\"\", \"t0=300ms,t1=800ms,delta=200ms,links=all\"}\n"
                              "delta = 2ms\n");
  cfg_set(c, "label", "before", err);
  T_CHECK("a file is loaded", cfg_load_file(c, path, err) == 0);
  T_CHECK_STR("a value of the file", cfg_get(c, "f"), "7");
  T_CHECK_STR("a set a|b|c is an ordinary value", cfg_get(c, "byzantine"), "none|crash");
  T_CHECK_STR("a list contributes its first element", cfg_get(c, "bw_up"), "10Mbit");
  T_CHECK_STR("also when that element is empty", cfg_get(c, "spike"), "");
  T_CHECK_STR("an empty value replaces the earlier one", cfg_get(c, "label"), "");
  T_CHECK_STR("the later of two lines of a key wins", cfg_get(c, "delta"), "2ms");
  T_CHECK_STR("a key the file does not mention keeps its value", cfg_get(c, "runs"), "30");
  free(path);

  path = tmp_file("unknown.cfg", "runs = 5\n\nno_such_key = 1\nruns = 6\n");
  snprintf(want, sizeof want, "%s:3: unknown key \"no_such_key\"", path);
  err[0] = 0;
  T_CHECK("an unknown key in a file is an error", cfg_load_file(c, path, err) == -1);
  T_CHECK("the message names the file, the line and the key", message_is(err, want));
  T_CHECK("a file with an error changes nothing", !strcmp(cfg_get(c, "runs"), "30") && !strcmp(cfg_get(c, "f"), "7"));
  free(path);
  path = tmp_file("nested.cfg", "label = {{a}, b}\n");
  T_CHECK("a list inside a list is refused", cfg_load_file(c, path, err) == -1 && names_file(err, path) && mentions(err, ":1: label: ") && mentions(err, "\"{a}\""));
  free(path);
  path = tmp_path("missing.cfg");
  T_CHECK("loading a missing file is an error", cfg_load_file(c, path, err) == -1 && mentions(err, path));
  free(path);
  cfg_free(c);
}

/* ---- text: sweep lists ---- */

/* Whether `value` is a sweep list with exactly the given elements; the list of elements ends with NULL. */
static bool sweep_is(const char *value, ...) {
  char *dummy = NULL, **got = &dummy;
  size_t n = cfg_sweep_values(value, &got), k = 0;
  bool ok = n > 0 && got != NULL;
  va_list ap;
  va_start(ap, value);
  for (const char *want; (want = va_arg(ap, const char *)); k++) ok = ok && k < n && !strcmp(got[k], want);
  va_end(ap);
  ok = ok && k == n;
  if (!ok) {
    printf("       \"%s\" gives %zu elements:", value, n);
    for (size_t i = 0; i < n; i++) printf(" \"%s\"", got[i]);
    printf("\n");
  }
  cfg_strings_free(got, n);
  return ok;
}

static bool not_a_sweep(const char *value) {
  char *dummy = NULL, **got = &dummy;
  return cfg_sweep_values(value, &got) == 0 && got == NULL;
}

static void test_sweep_values(void) {
  T_SECTION("text: sweep lists");
  T_CHECK("{a, b, c}", sweep_is("{a, b, c}", "a", "b", "c", NULL));
  T_CHECK("blanks around the braces and the elements are dropped", sweep_is("  { 10Mbit ,50Mbit\t}  ", "10Mbit", "50Mbit", NULL));
  T_CHECK("blanks inside an element stay", sweep_is("{gcc -O2, cc}", "gcc -O2", "cc", NULL));
  T_CHECK("a comma inside double quotes does not split", sweep_is("{\"a,b\", c}", "a,b", "c", NULL));
  T_CHECK("the quotes are removed", sweep_is("{\"a\", \"b\"}", "a", "b", NULL));
  T_CHECK("a quoted empty element", sweep_is("{\"\", \"t0=300ms,t1=800ms,delta=200ms,links=all\"}", "", "t0=300ms,t1=800ms,delta=200ms,links=all", NULL));
  T_CHECK("quotes may enclose a part of an element", sweep_is("{t0=1s\",\"t1=2s, x}", "t0=1s,t1=2s", "x", NULL));
  T_CHECK("{} is one empty element", sweep_is("{}", "", NULL) && sweep_is("{   }", "", NULL));
  T_CHECK("{a} is a list of one element", sweep_is("{a}", "a", NULL));
  T_CHECK("empty elements between commas are kept", sweep_is("{a,,b,}", "a", "", "b", "", NULL));
  T_CHECK("an element with other separators", sweep_is("{none|crash, hash=1us;asks_eval=2us}", "none|crash", "hash=1us;asks_eval=2us", NULL));
  T_CHECK("braces inside an element", sweep_is("{{a}, b}", "{a}", "b", NULL));
  T_CHECK("a quote that is not closed runs to the end", sweep_is("{\"a, b}", "a, b", NULL));
  T_CHECK("a plain value is no list", not_a_sweep("a, b") && not_a_sweep("none|crash") && not_a_sweep("") && not_a_sweep("  ") && not_a_sweep(NULL));
  T_CHECK("braces must enclose the whole value", not_a_sweep("{a, b") && not_a_sweep("a, b}") && not_a_sweep("{a} b") && not_a_sweep("a {b}") && not_a_sweep("{") && not_a_sweep("}"));
  cfg_strings_free(NULL, 0);
}

/* ---- text: sweep expansion ---- */

static void test_expand(void) {
  char err[CFG_ERR] = "";
  struct cfg_combo *co = NULL;
  size_t n = 0;

  T_SECTION("sweep: two lists");
  char *path = tmp_file("sweep.cfg", "runs = 3\n"
                                     "f = {1, 2}\n"
                                     "cost = zero\n"
                                     "delta = {10ms, 50ms, 100ms}\n"
                                     "out = res/base\n");
  T_CHECK("a file with two lists expands", cfg_expand_sweep(path, NULL, 0, &co, &n, err) == 0);
  T_CHECK_INT("2 x 3 combinations", n, 6);
  if (n == 6) {
    static const char *const labels[6] = {"f=1;delta=10ms", "f=1;delta=50ms", "f=1;delta=100ms", "f=2;delta=10ms", "f=2;delta=50ms", "f=2;delta=100ms"};
    static const char *const fs[6] = {"1", "1", "1", "2", "2", "2"}, *const deltas[6] = {"10ms", "50ms", "100ms", "10ms", "50ms", "100ms"};
    static const char *const outs[6] = {"res/base/f=1;delta=10ms",  "res/base/f=1;delta=50ms",  "res/base/f=1;delta=100ms",
                                        "res/base/f=2;delta=10ms",  "res/base/f=2;delta=50ms",  "res/base/f=2;delta=100ms"};
    int bad_label = 0, bad_value = 0, bad_swept = 0, bad_rest = 0, bad_key = 0, bad_out = 0;
    for (size_t k = 0; k < 6; k++) {
      bad_label += strcmp(co[k].label, labels[k]) != 0;
      bad_value += strcmp(cfg_get(co[k].cfg, "f"), fs[k]) != 0 || strcmp(cfg_get(co[k].cfg, "delta"), deltas[k]) != 0;
      bad_swept += !(co[k].n_swept == 2 && !strcmp(co[k].swept[0].key, "f") && !strcmp(co[k].swept[0].value, fs[k]) && !strcmp(co[k].swept[1].key, "delta") &&
                     !strcmp(co[k].swept[1].value, deltas[k]));
      bad_rest += strcmp(cfg_get(co[k].cfg, "runs"), "3") != 0 || strcmp(cfg_get(co[k].cfg, "cost"), "zero") != 0 || strcmp(cfg_get(co[k].cfg, "bw_up"), "100Mbit") != 0;
      bad_key += strcmp(cfg_get(co[k].cfg, "label"), labels[k]) != 0;
      bad_out += strcmp(cfg_get(co[k].cfg, "out"), outs[k]) != 0;
    }
    T_CHECK_INT("labels in order, the first list varying slowest", bad_label, 0);
    T_CHECK_INT("every table holds the values of its combination", bad_value, 0);
    T_CHECK_INT("the swept keys and values of every combination, in file order", bad_swept, 0);
    T_CHECK_INT("the other lines of the file and the defaults are in every table", bad_rest, 0);
    T_CHECK_INT("the key label is the combination label", bad_key, 0);
    T_CHECK_INT("the key out is a directory per combination under the file's out", bad_out, 0);
    cfg_set(co[0].cfg, "runs", "99", err);
    T_CHECK_STR("the tables are independent", cfg_get(co[1].cfg, "runs"), "3");
  }
  cfg_combos_free(co, n);

  T_SECTION("sweep: overrides");
  struct cfg_pair over[4] = {{"f", "3"}, {"runs", "5"}, {"bw_up", "1Mbit"}, {"runs", "8"}};
  T_CHECK("an override of a swept key removes its list", cfg_expand_sweep(path, over, 4, &co, &n, err) == 0 && n == 3);
  if (n == 3) {
    T_CHECK("the labels name the remaining list only", !strcmp(co[0].label, "delta=10ms") && !strcmp(co[1].label, "delta=50ms") && !strcmp(co[2].label, "delta=100ms"));
    T_CHECK("the overridden key has the override's value in every table",
            !strcmp(cfg_get(co[0].cfg, "f"), "3") && !strcmp(cfg_get(co[1].cfg, "f"), "3") && !strcmp(cfg_get(co[2].cfg, "f"), "3") && co[2].n_swept == 1 &&
                !strcmp(co[2].swept[0].key, "delta") && !strcmp(co[2].swept[0].value, "100ms"));
    T_CHECK("overrides win over plain lines and over defaults, the later override over the earlier",
            !strcmp(cfg_get(co[1].cfg, "runs"), "8") && !strcmp(cfg_get(co[1].cfg, "bw_up"), "1Mbit"));
    T_CHECK_STR("the directory follows the remaining list", cfg_get(co[1].cfg, "out"), "res/base/delta=50ms");
  }
  cfg_combos_free(co, n);

  struct cfg_pair named[2] = {{"label", "mine"}, {"out", "/data/exp"}};
  T_CHECK("overrides of label and out", cfg_expand_sweep(path, named, 2, &co, &n, err) == 0 && n == 6);
  if (n == 6) {
    T_CHECK("an override of label is kept as the key label", !strcmp(cfg_get(co[0].cfg, "label"), "mine") && !strcmp(cfg_get(co[5].cfg, "label"), "mine"));
    T_CHECK("the combination label is still reported", !strcmp(co[0].label, "f=1;delta=10ms") && !strcmp(co[5].label, "f=2;delta=100ms"));
    T_CHECK("an override of out is the base of the directories, named after the combination labels",
            !strcmp(cfg_get(co[0].cfg, "out"), "/data/exp/f=1;delta=10ms") && !strcmp(cfg_get(co[5].cfg, "out"), "/data/exp/f=2;delta=100ms"));
  }
  cfg_combos_free(co, n);
  struct cfg_pair unknown[2] = {{"runs", "5"}, {"no_such_key", "1"}};
  struct cfg_combo dummy = {NULL, NULL, NULL, 0};
  err[0] = 0;
  co = &dummy;
  n = 99;
  T_CHECK("an unknown key among the overrides is an error", cfg_expand_sweep(path, unknown, 2, &co, &n, err) == -1 && !strcmp(err, "unknown key \"no_such_key\""));
  T_CHECK("nothing is returned on error", co == NULL && n == 0);
  struct cfg_pair listed[1] = {{"f", "{1, 2}"}};
  T_CHECK("a list among the overrides is an error", cfg_expand_sweep(path, listed, 1, &co, &n, err) == -1 && str_starts(err, "f: ") && strstr(err, "\"{1, 2}\""));
  /* a key that does not exist cannot be swept or overridden: the number of nodes follows from f */
  struct cfg_pair nodes[1] = {{"n", "7"}};
  T_CHECK("the number of nodes is not a key that an override can set",
          cfg_expand_sweep(path, nodes, 1, &co, &n, err) == -1 && !strcmp(err, "unknown key \"n\"") && co == NULL && n == 0);
  free(path);

  T_SECTION("sweep: labels and directories");
  path = tmp_file("plain.cfg", "runs = 3\nlabel = from the file\n");
  T_CHECK("a file without a list is one combination", cfg_expand_sweep(path, NULL, 0, &co, &n, err) == 0 && n == 1);
  if (n == 1) {
    T_CHECK("its label is \"scenario\"", !strcmp(co[0].label, "scenario") && co[0].n_swept == 0);
    T_CHECK("its table is defaults plus the file", !strcmp(cfg_get(co[0].cfg, "runs"), "3") && !strcmp(cfg_get(co[0].cfg, "f"), "1"));
    T_CHECK_STR("its directory is under the default out", cfg_get(co[0].cfg, "out"), "results/run/scenario");
    T_CHECK_STR("only an override keeps a label of its own", cfg_get(co[0].cfg, "label"), "scenario");
  }
  cfg_combos_free(co, n);
  free(path);

  path = tmp_file("values.cfg", "spike = {\"\", \"t0=1s,t1=2s,delta=10ms,links=party:1\"}\n"
                                "cc = {gcc -O2 -g, tools/my cc}\n"
                                "out =\n");
  T_CHECK("lists with an empty value, blanks and slashes", cfg_expand_sweep(path, NULL, 0, &co, &n, err) == 0 && n == 4);
  if (n == 4) {
    T_CHECK_STR("an empty value is written none in the label", co[0].label, "spike=none;cc=gcc -O2 -g");
    T_CHECK("but stays empty in the table and in the swept values", !strcmp(cfg_get(co[0].cfg, "spike"), "") && !strcmp(co[0].swept[0].value, ""));
    T_CHECK_STR("a quoted element keeps its commas", cfg_get(co[3].cfg, "spike"), "t0=1s,t1=2s,delta=10ms,links=party:1");
    T_CHECK_STR("the label holds the values as they are", co[3].label, "spike=t0=1s,t1=2s,delta=10ms,links=party:1;cc=tools/my cc");
    T_CHECK_STR("'/' and ' ' become '_' in the directory; an empty out gives a relative directory", cfg_get(co[3].cfg, "out"),
                "spike=t0=1s,t1=2s,delta=10ms,links=party:1;cc=tools_my_cc");
    T_CHECK_STR("the key label is not changed that way", cfg_get(co[3].cfg, "label"), "spike=t0=1s,t1=2s,delta=10ms,links=party:1;cc=tools/my cc");
  }
  cfg_combos_free(co, n);
  free(path);

  T_SECTION("sweep: a key on several lines, short lists");
  path = tmp_file("twice.cfg", "runs = {4, 7}\n"
                               "delta = 5ms\n"
                               "runs = 10\n"
                               "delta = {1ms, 2ms}\n"
                               "f = {2}\n"
                               "bw_up = {}\n");
  T_CHECK("the later line of a key decides whether it is swept", cfg_expand_sweep(path, NULL, 0, &co, &n, err) == 0 && n == 2);
  if (n == 2) {
    T_CHECK("a list followed by a plain line is not swept", !strcmp(cfg_get(co[0].cfg, "runs"), "10") && !strcmp(cfg_get(co[1].cfg, "runs"), "10"));
    T_CHECK("a plain line followed by a list is swept", !strcmp(cfg_get(co[0].cfg, "delta"), "1ms") && !strcmp(cfg_get(co[1].cfg, "delta"), "2ms"));
    T_CHECK("a list of one element is swept too", co[1].n_swept == 3 && !strcmp(co[1].swept[1].key, "f") && !strcmp(cfg_get(co[1].cfg, "f"), "2"));
    T_CHECK_STR("{} sweeps the one empty value", co[1].label, "delta=2ms;f=2;bw_up=none");
  }
  cfg_combos_free(co, n);
  free(path);

  T_SECTION("sweep: errors");
  path = tmp_file("badsweep.cfg", "f = {1, 2}\n\nno_such_key = {1, 2}\n");
  char want[CFG_ERR + 600];
  snprintf(want, sizeof want, "%s:3: unknown key \"no_such_key\"", path);
  T_CHECK("an unknown key in the file is an error naming file and line", cfg_expand_sweep(path, NULL, 0, &co, &n, err) == -1 && message_is(err, want) && co == NULL && n == 0);
  free(path);
  path = tmp_file("noeq2.cfg", "f = {1, 2}\nnonsense\n");
  T_CHECK("a malformed line is an error", cfg_expand_sweep(path, NULL, 0, &co, &n, err) == -1 && names_file(err, path) && mentions(err, ":2: expected key = value"));
  free(path);
  path = tmp_file("nested2.cfg", "runs = 2\nlabel = {a, {b}}\n");
  T_CHECK("an element that is itself a list is an error",
          cfg_expand_sweep(path, NULL, 0, &co, &n, err) == -1 && names_file(err, path) && mentions(err, ":2: label: ") && mentions(err, "\"{b}\""));
  free(path);
  path = tmp_path("missing.cfg");
  T_CHECK("a missing file is an error", cfg_expand_sweep(path, NULL, 0, &co, &n, err) == -1 && mentions(err, path));
  free(path);
  path = tmp_file("nested3.cfg", "runs = 2\n\nlabel = {{a}, b}\nlabel = x\n");
  T_CHECK("so is a list that is not swept, when its first element is a list",
          cfg_expand_sweep(path, NULL, 0, &co, &n, err) == -1 && names_file(err, path) && mentions(err, ":3: label: ") && mentions(err, "\"{a}\""));
  free(path);
  path = tmp_file("baddir.cfg", "out = {x\ncc = {\"a}\", \"b}\"}\n");
  T_CHECK("a directory name that no table can hold is an error", cfg_expand_sweep(path, NULL, 0, &co, &n, err) == -1 && names_file(err, path) && mentions(err, ": out: ") && co == NULL);
  free(path);
  /* 10 lists of 10 elements: more combinations than can be held */
  struct strbuf big = {0};
  static const char *const keys[10] = {"runs", "max_runs", "seed", "jobs", "delta", "e_max", "c_msg", "c_poll", "c_out", "input_size"};
  for (int k = 0; k < 10; k++) strbuf_addf(&big, "%s = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10}\n", keys[k]);
  path = tmp_file("big.cfg", big.s);
  strbuf_free(&big);
  T_CHECK("a sweep with too many combinations is an error, not an allocation",
          cfg_expand_sweep(path, NULL, 0, &co, &n, err) == -1 && names_file(err, path) && mentions(err, "combinations") && co == NULL);
  free(path);
  cfg_combos_free(NULL, 0);
}

/* ---- text: command line ---- */

static void test_cli(void) {
  char err[CFG_ERR] = "";
  struct cfg_cli cli;
  struct cfg *c = NULL;

  T_SECTION("command line: forms");
  char *a = tmp_file("a.cfg", "f = 7\nbw_up = {10Mbit, 50Mbit}\ndelta = 1ms\nruns = 4\n");
  char *b = tmp_file("b.cfg", "delta = 2ms\njobs = 3\nruns = 5\n");
  char config_b[600];
  snprintf(config_b, sizeof config_b, "--config=%s", b);
  char *argv[] = {"run", "--config", a, "--f", "13", "--input_size=40", "--trace", config_b, "extra", "--label", "",
                  "-x", "--c_prim=hash=1us;asks_eval=2us", "--runs", "6", "--crash_at", "-5", "--trace_split"};
  int argc = (int)(sizeof argv / sizeof argv[0]);
  T_CHECK("a command line is parsed", cfg_parse_cli(argc, argv, &cli, err) == 0);
  T_CHECK("--config FILE and --config=FILE, in order", cli.n_files == 2 && !strcmp(cli.files[0], a) && !strcmp(cli.files[1], b));
  T_CHECK_INT("eight overrides", cli.n_overrides, 8);
  if (cli.n_overrides == 8) {
    T_CHECK("--key value", !strcmp(cli.overrides[0].key, "f") && !strcmp(cli.overrides[0].value, "13"));
    T_CHECK("--key=value", !strcmp(cli.overrides[1].key, "input_size") && !strcmp(cli.overrides[1].value, "40"));
    T_CHECK("a bare --key before another option means true", !strcmp(cli.overrides[2].key, "trace") && !strcmp(cli.overrides[2].value, "true"));
    T_CHECK("an empty argument is a value", !strcmp(cli.overrides[3].key, "label") && !strcmp(cli.overrides[3].value, ""));
    T_CHECK("--key=value is split at the first '='", !strcmp(cli.overrides[4].key, "c_prim") && !strcmp(cli.overrides[4].value, "hash=1us;asks_eval=2us"));
    T_CHECK("a value may start with one '-'", !strcmp(cli.overrides[6].key, "crash_at") && !strcmp(cli.overrides[6].value, "-5"));
    T_CHECK("a bare --key at the end means true", !strcmp(cli.overrides[7].key, "trace_split") && !strcmp(cli.overrides[7].value, "true"));
  }
  T_CHECK("everything else is positional, in order",
          cli.n_positional == 3 && !strcmp(cli.positional[0], "run") && !strcmp(cli.positional[1], "extra") && !strcmp(cli.positional[2], "-x"));
  T_CHECK("the strings are copies", cli.files[0] != a && cli.positional[0] != argv[0]);

  T_SECTION("command line: stacking");
  T_CHECK("a table from the command line", cfg_from_cli(&cli, &c, err) == 0 && c != NULL);
  if (c) {
    T_CHECK_STR("an override wins over the files", cfg_get(c, "f"), "13");
    T_CHECK_STR("the later file wins over the earlier", cfg_get(c, "delta"), "2ms");
    T_CHECK_STR("a key of the first file only", cfg_get(c, "bw_up"), "10Mbit");
    T_CHECK_STR("a key of the second file only", cfg_get(c, "jobs"), "3");
    T_CHECK_STR("an override wins over both files", cfg_get(c, "runs"), "6");
    T_CHECK_STR("an override of a default", cfg_get(c, "input_size"), "40");
    T_CHECK_STR("the bare key", cfg_get(c, "trace"), "true");
    T_CHECK_STR("an untouched default", cfg_get(c, "t_max"), "120s");
  }
  cfg_free(c);
  cfg_cli_free(&cli);
  T_CHECK("a freed command line is empty", cli.files == NULL && cli.n_files == 0 && cli.overrides == NULL && cli.n_overrides == 0 && cli.positional == NULL);
  cfg_cli_free(&cli);
  cfg_cli_free(NULL);

  T_CHECK("no argument at all", cfg_parse_cli(0, NULL, &cli, err) == 0 && cli.n_files == 0 && cli.n_overrides == 0 && cli.n_positional == 0);
  T_CHECK("which gives the defaults", cfg_from_cli(&cli, &c, err) == 0 && c && !strcmp(cfg_get(c, "f"), "1"));
  cfg_free(c);
  cfg_cli_free(&cli);

  char *twice[] = {"--runs", "1", "--runs=2"};
  T_CHECK("the later of two overrides of a key wins", cfg_parse_cli(3, twice, &cli, err) == 0 && cfg_from_cli(&cli, &c, err) == 0 && !strcmp(cfg_get(c, "runs"), "2"));
  cfg_free(c);
  cfg_cli_free(&cli);

  T_SECTION("command line: errors");
  char *bare_unknown[] = {"run", "--no_such_key"};
  err[0] = 0;
  T_CHECK("a bare --key that is not registered has no value", cfg_parse_cli(2, bare_unknown, &cli, err) == -1 && !strcmp(err, "missing value for --no_such_key"));
  T_CHECK("nothing is returned on error", cli.files == NULL && cli.overrides == NULL && cli.positional == NULL && cli.n_positional == 0);
  char *bare_unknown2[] = {"--no_such_key", "--runs", "3"};
  T_CHECK("also before another option", cfg_parse_cli(3, bare_unknown2, &cli, err) == -1 && !strcmp(err, "missing value for --no_such_key"));
  char *no_file[] = {"--runs", "3", "--config"};
  T_CHECK("--config without a file", cfg_parse_cli(3, no_file, &cli, err) == -1 && !strcmp(err, "--config needs a file"));
  char *no_file2[] = {"--config", "--runs", "3"};
  T_CHECK("--config before another option", cfg_parse_cli(3, no_file2, &cli, err) == -1 && !strcmp(err, "--config needs a file"));
  char *no_file3[] = {"--config="};
  T_CHECK("--config= with nothing", cfg_parse_cli(1, no_file3, &cli, err) == -1 && !strcmp(err, "--config needs a file"));
  char *no_key[] = {"run", "--", "x"};
  T_CHECK("-- without a key", cfg_parse_cli(3, no_key, &cli, err) == -1 && strstr(err, "\"--\""));
  char *no_key2[] = {"--=5"};
  T_CHECK("--=value without a key", cfg_parse_cli(1, no_key2, &cli, err) == -1 && strstr(err, "\"--=5\""));

  char *unknown[] = {"--runs", "3", "--no_such_key", "5"};
  T_CHECK("an unregistered key with a value is kept as an override", cfg_parse_cli(4, unknown, &cli, err) == 0 && cli.n_overrides == 2 && !strcmp(cli.overrides[1].key, "no_such_key"));
  err[0] = 0;
  struct cfg *other = cfg_new();
  c = other;
  T_CHECK("and refused when the table is made", cfg_from_cli(&cli, &c, err) == -1 && c == NULL);
  T_CHECK_STR("the message names the key", err, "unknown key \"no_such_key\"");
  cfg_free(other);
  cfg_cli_free(&cli);

  char *bad_file[] = {"--config", a, "--config", "/nonexistent/dir/x.cfg"};
  T_CHECK("a file that cannot be read", cfg_parse_cli(4, bad_file, &cli, err) == 0 && cfg_from_cli(&cli, &c, err) == -1 && c == NULL && strstr(err, "/nonexistent/dir/x.cfg"));
  cfg_cli_free(&cli);
  char *bad_value[] = {"--label", "run #3"};
  T_CHECK("a value that a file could not hold",
          cfg_parse_cli(2, bad_value, &cli, err) == 0 && cfg_from_cli(&cli, &c, err) == -1 && !strcmp(err, "label: a value cannot contain '#': \"run #3\""));
  cfg_cli_free(&cli);
  char *list_value[] = {"--f={1,2}"};
  T_CHECK("a sweep list on the command line", cfg_parse_cli(1, list_value, &cli, err) == 0 && cfg_from_cli(&cli, &c, err) == -1 && str_starts(err, "f: "));
  cfg_cli_free(&cli);
  free(a);
  free(b);
}

/* ---- text: save and load ---- */

static void test_save_load(void) {
  char err[CFG_ERR] = "";
  T_SECTION("save and load");
  struct cfg *c = table("f", "2", "label", "a{b}c = \"d\" | e;f", "out", "results/{x}/y z", "cc", "gcc -O2 -DX={1,2}", "lean_prefix", "",
                        "byzantine", "none|crash|split_brain", "c_prim", "hash=1us;asks_eval=2us;", "spike", "t0=1s,t1=2s,delta=10ms,links=pairs:0-1|2-3;delta=5ms",
                        "partition", "t0=0,t1=1s,groups=0/2|1/3", "hold", "senders=50%,parity=odd,delay=5s", "faulty_set", "parties=5|6", "faulty_count", "n - f",
                        "cache", "{not a list} really", "protocol_c", "a = b = c", NULL);
  char *path = tmp_path("scenario.cfg");
  T_CHECK("a table is saved", cfg_save(c, path) == 0);
  char *text = file_read(path, NULL);
  int lines = 0, headers = 0, unpadded = 0;
  const char *cursor = text;
  size_t len;
  for (const char *line; (line = next_line(&cursor, &len));) {
    lines++;
    if (str_starts(line, "# ---- ")) headers++;
    else if (len < 18 || line[16] != ' ' || line[17] != '=') unpadded++;
  }
  T_CHECK_INT("one line per key and one per component", lines, 65 + 10);
  T_CHECK_INT("ten component headers", headers, 10);
  T_CHECK_INT("every key is padded to 16 columns", unpadded, 0);
  T_CHECK("the header comes before the first key of the component", text && str_starts(text, "# ---- runner ----\nprotocol_c       = a = b = c\n"));
  T_CHECK("the components follow in registry order", text && strstr(text, "\nlabel            = a{b}c = \"d\" | e;f\n# ---- profile ----\nheadline         = commit_last\n"));
  T_CHECK("an empty value leaves no blank at the end of the line", text && strstr(text, "\nlean_prefix      =\n"));
  T_CHECK("a key of 16 characters", text && strstr(text, "\nasks_share_bytes = 64\n"));
  T_CHECK("the file ends with the last key", text && str_ends(text, "\n# ---- observers ----\ntrace            = false\ntrace_format     = jsonl\n"
                                                                  "trace_split      = false\nmemory_cap       = 0\n"));

  struct cfg *d = cfg_new();
  T_CHECK("the saved file is loaded", cfg_load_file(d, path, err) == 0);
  T_CHECK("every key has the same value again", same_table(c, d));
  T_CHECK_STR("a value with ';', '|', '=', '{' and quotes", cfg_get(d, "label"), "a{b}c = \"d\" | e;f");
  T_CHECK_STR("a value with braces and a comma", cfg_get(d, "cc"), "gcc -O2 -DX={1,2}");
  T_CHECK_STR("a value that starts with a brace", cfg_get(d, "cache"), "{not a list} really");
  char *path2 = tmp_path("scenario2.cfg");
  T_CHECK("the loaded table is saved again", cfg_save(d, path2) == 0);
  char *text2 = file_read(path2, NULL);
  T_CHECK("to the same file", text && text2 && !strcmp(text, text2));
  free(text2);
  free(path2);

  /* the same through the sweep expansion: a saved table has no list, so it is one combination */
  struct cfg_combo *co = NULL;
  size_t n = 0;
  char *label = xstrdup(cfg_get(c, "label"));
  struct cfg_pair keep[2] = {{"label", label}, {"out", ""}};
  T_CHECK("the saved file expands to one combination", cfg_expand_sweep(path, keep, 2, &co, &n, err) == 0 && n == 1);
  if (n == 1) {
    cfg_set(co[0].cfg, "out", cfg_get(c, "out"), err); /* the expansion gave it a directory of its own */
    T_CHECK("with the same table", same_table(c, co[0].cfg));
  }
  cfg_combos_free(co, n);
  free(label);
  free(text);
  cfg_free(d);
  cfg_free(c);

  char *nowhere = tmp_path("no/such/dir/scenario.cfg");
  c = cfg_new();
  T_CHECK("saving where no directory exists fails", cfg_save(c, nowhere) == -1);
  free(nowhere);

  /* every value the table accepts comes back, whatever characters it is made of */
  static const char alphabet[] = " \t;|={}\",:/%-_#\nab1";
  uint32_t state = 12345;
  int stored = 0, refused = 0, lost = 0, unreadable = 0, wrongly_refused = 0;
  for (int round = 0; round < 300; round++) {
    char value[16];
    state = state * 1664525u + 1013904223u;
    size_t length = (state >> 24) % (sizeof value - 3);
    bool braces = round % 7 == 0; /* some values get the form of a list */
    for (size_t i = 0; i < length; i++) {
      state = state * 1664525u + 1013904223u;
      value[i] = alphabet[(state >> 16) % (sizeof alphabet - 1)];
    }
    if (braces) {
      memmove(value + 1, value, length);
      value[0] = '{';
      value[++length] = '}';
      length++;
    }
    value[length] = 0;
    char **elements = NULL;
    size_t n_elements = cfg_sweep_values(value, &elements);
    cfg_strings_free(elements, n_elements);
    bool storable = !strchr(value, '#') && !strchr(value, '\n') && n_elements == 0;
    if (cfg_set(c, "label", value, err) < 0) {
      refused++;
      wrongly_refused += storable;
      continue;
    }
    stored++;
    d = cfg_new();
    if (cfg_save(c, path) != 0 || cfg_load_file(d, path, err) != 0) unreadable++;
    else if (strcmp(cfg_get(c, "label"), cfg_get(d, "label")) != 0 || !same_table(c, d)) lost++;
    cfg_free(d);
  }
  T_CHECK("random values: many are stored and many refused", stored >= 100 && refused >= 100);
  T_CHECK_INT("only values with '#', a line break or the form of a list are refused", wrongly_refused, 0);
  T_CHECK_INT("every stored value gives a file that loads", unreadable, 0);
  T_CHECK_INT("and comes back unchanged", lost, 0);
  cfg_free(c);
  free(path);
}

/* ---- params: committee and expressions ---- */

/* Whether the committee of a table with the given settings is (n, f, q, w). */
static bool committee_is(struct cfg *c, int n, int f, int q, int w) {
  char err[CFG_ERR] = "";
  struct cfg_committee m = {-1, -1, -1, -1};
  int rc = cfg_committee(c, &m, err);
  cfg_free(c);
  bool ok = rc == 0 && m.n == n && m.f == f && m.q == q && m.w == w;
  if (!ok) printf("       result %d: n=%d f=%d q=%d w=%d, message \"%s\"\n", rc, m.n, m.f, m.q, m.w, err);
  return ok;
}

/* Whether the expression evaluates to `want` with f = 2 and n = 7. */
static bool expr_is(const char *expr, int64_t want) {
  int64_t got = -12345;
  return cfg_eval_expr(expr, 2, 7, &got) == 0 && got == want;
}

static bool expr_bad(const char *expr) {
  int64_t got = -12345;
  return cfg_eval_expr(expr, 2, 7, &got) == -1 && got == -12345;
}

static void test_committee(void) {
  T_SECTION("expressions (f = 2, n = 7)");
  T_CHECK("3f+1", expr_is("3f+1", 7));
  T_CHECK("2*f+1", expr_is("2*f+1", 5));
  T_CHECK("n-f", expr_is("n-f", 5));
  T_CHECK("7", expr_is("7", 7));
  T_CHECK("f", expr_is("f", 2));
  T_CHECK("n", expr_is("n", 7));
  T_CHECK("blanks anywhere", expr_is("  3 f + 1 ", 7) && expr_is("2 * f+1", 5) && expr_is("n\t-\tf", 5) && expr_is("3 *n", 21));
  T_CHECK("several terms", expr_is("n-f-1", 4) && expr_is("2n-3f+10-1", 17) && expr_is("f+f+f", 6) && expr_is("1+2+3", 6));
  T_CHECK("a result may be negative or zero", expr_is("f-n", -5) && expr_is("f-2", 0) && expr_is("0", 0) && expr_is("0n", 0));
  T_CHECK("leading zeros", expr_is("007", 7) && expr_is("02f", 4));
  T_CHECK("an unknown variable", expr_bad("3x+1") && expr_bad("k") && expr_bad("F") && expr_bad("N"));
  T_CHECK("a missing term", expr_bad("") && expr_bad("   ") && expr_bad("f+") && expr_bad("+f") && expr_bad("-1") && expr_bad("f++1") && expr_bad("f-"));
  T_CHECK("a misplaced '*'", expr_bad("*f") && expr_bad("3*") && expr_bad("3**f") && expr_bad("f*3") && expr_bad("f*n") && expr_bad("3*4"));
  T_CHECK("two tokens without an operator", expr_bad("1 0") && expr_bad("fn") && expr_bad("f3") && expr_bad("n n") && expr_bad("2f3") && expr_bad("3 4f"));
  T_CHECK("other characters", expr_bad("n/3") && expr_bad("(n-1)") && expr_bad("3.5f") && expr_bad("1_000") && expr_bad("3f+1;") && expr_bad("{4}"));
  T_CHECK("a number or a result beyond 64 bits",
          expr_bad("99999999999999999999") && expr_bad("9223372036854775807f") && expr_bad("9223372036854775807+1") && expr_bad("0-9223372036854775807-2"));
  T_CHECK("the limits of 64 bits", expr_is("9223372036854775807", INT64_MAX) && expr_is("0-9223372036854775807-1", INT64_MIN));
  int64_t v = 0;
  T_CHECK("the variables take the given values", cfg_eval_expr("3f+n", -1, 10, &v) == 0 && v == 7 && cfg_eval_expr("2n", 0, -4, &v) == 0 && v == -8);
  T_CHECK("also negative ones, up to the limits of 64 bits",
          cfg_eval_expr("n-f", -1, 10, &v) == 0 && v == 11 && cfg_eval_expr("2f", INT64_MIN / 2, 0, &v) == 0 && v == INT64_MIN &&
              cfg_eval_expr("3f", INT64_MIN / 2, 0, &v) == -1 && cfg_eval_expr("0-f", INT64_MIN, 0, &v) == -1 && cfg_eval_expr("n-f", -1, INT64_MAX, &v) == -1 &&
              cfg_eval_expr("1f", INT64_MIN, 0, &v) == 0 && v == INT64_MIN);
  T_CHECK("a NULL expression", cfg_eval_expr(NULL, 1, 4, &v) == -1);

  T_SECTION("committee");
  T_CHECK("defaults: f = 1, so n = 4, quorum 3, weak quorum 2", committee_is(cfg_new(), 4, 1, 3, 2));
  T_CHECK("f = 2: n = 7, quorum 5, weak quorum 3", committee_is(table("f", "2", NULL), 7, 2, 5, 3));
  T_CHECK("f = 3: n = 10, quorum 7, weak quorum 4", committee_is(table("f", "3", NULL), 10, 3, 7, 4));
  T_CHECK("the key f is a number as elsewhere", committee_is(table("f", "+2", NULL), 7, 2, 5, 3) && committee_is(table("f", " 2 ", NULL), 7, 2, 5, 3));
  char err[CFG_ERR] = "";
  bool standard = true, tolerant = true;
  for (int f = 1; f <= 1000; f++) {
    char text[16];
    snprintf(text, sizeof text, "%d", f);
    struct cfg *t = table("f", text, NULL);
    struct cfg_committee m = {-1, -1, -1, -1};
    standard = standard && cfg_committee(t, &m, err) == 0 && m.f == f && m.n == 3 * f + 1 && m.q == 2 * f + 1 && m.w == f + 1;
    /* what makes it a Byzantine committee for f faulty nodes: the other nodes form a quorum; a quorum
     * without the faulty nodes still contains a weak quorum; a quorum meets every weak quorum; a weak
     * quorum has a node that is not faulty; two quorums share a weak quorum */
    tolerant = tolerant && m.q <= m.n - f && m.w <= m.q - f && m.q + m.w > m.n && m.w > f && 2 * m.q - m.n >= m.w;
    cfg_free(t);
  }
  T_CHECK("for every f from 1 to 1000: n = 3f + 1, quorum 2f + 1, weak quorum f + 1", standard);
  T_CHECK("... which is a committee that tolerates f Byzantine nodes", tolerant);
  T_CHECK("the largest fault bound whose committee fits an int: 3f + 1 = 2^31 - 1",
          committee_is(table("f", "715827882", NULL), 2147483647, 715827882, 1431655765, 715827883));

  static const struct bad_value bad[] = {
      {B_COMMITTEE, "f", "x", "bad integer \"x\""},
      {B_COMMITTEE, "f", "", "bad integer \"\""},
      {B_COMMITTEE, "f", "0", "must be between 1 and 715827882, got \"0\""},
      {B_COMMITTEE, "f", "-1", "\"-1\""},
      {B_COMMITTEE, "f", "2f", "bad integer \"2f\""},
      {B_COMMITTEE, "f", "3f+1", "bad integer \"3f+1\""},
      {B_COMMITTEE, "f", "1.5", "bad integer \"1.5\""},
      {B_COMMITTEE, "f", "715827883", "must be between 1 and 715827882, got \"715827883\""},
      {B_COMMITTEE, "f", "3000000000", "\"3000000000\""},
  };
  check_rejected(bad, sizeof bad / sizeof bad[0]);
  struct cfg *c = table("f", "0", NULL);
  struct cfg_committee m = {-1, -1, -1, -1};
  T_CHECK("a fault bound of 0 is refused: there is no committee without a fault to tolerate", cfg_committee(c, &m, err) == -1);
  cfg_set(c, "f", "10", err);
  T_CHECK("by default the committee is enumerated: no samples", cfg_committee(c, &m, err) == 0 && m.n == 31 && m.samples == 0);
  cfg_set(c, "committee", "sampled", err);
  T_CHECK("a sampled committee: 200 quorums and weak quorums by default, the sizes unchanged", cfg_committee(c, &m, err) == 0 && m.samples == 200 && m.q == 21 && m.w == 11);
  cfg_set(c, "quorum_samples", "50", err);
  T_CHECK("... 50 on request", cfg_committee(c, &m, err) == 0 && m.samples == 50);
  cfg_set(c, "quorum_samples", "0", err);
  T_CHECK("... at least one", cfg_committee(c, &m, err) == -1);
  cfg_set(c, "quorum_samples", "200", err);
  cfg_set(c, "byzantine", "none|crash", err);
  T_CHECK("a sampled committee is refused when a behaviour other than none may be drawn", cfg_committee(c, &m, err) == -1 && strstr(err, "needs byzantine = none") != NULL);
  cfg_set(c, "committee", "enumerated", err);
  T_CHECK("... the enumerated committee is not", cfg_committee(c, &m, err) == 0 && m.samples == 0);
  cfg_set(c, "committee", "all", err);
  T_CHECK("an unknown kind of committee is refused, and the committee is zeroed", cfg_committee(c, &m, err) == -1 && m.n == 0 && m.q == 0);
  cfg_set(c, "committee", "enumerated", err);
  cfg_set(c, "byzantine", "none", err);
  cfg_set(c, "f", "0", err);
  cfg_committee(c, &m, err);
  T_CHECK_STR("the message names the key, the bounds and the value", err, "f: must be between 1 and 715827882, got \"0\"");
  T_CHECK("the committee is zeroed on failure", m.n == 0 && m.f == 0 && m.q == 0 && m.w == 0);
  cfg_free(c);
}

/* ---- params: defaults ---- */

static void test_defaults(void) {
  char err[CFG_ERR] = "";
  struct cfg *c = cfg_new();
  T_SECTION("defaults of every component");

  struct network_params net;
  T_CHECK("network", cfg_network(c, &net, err) == 0);
  T_CHECK("network: delta 50 ms, 100 Mbit/s up, the same down", net.delta == 50 * SIM_NS_PER_MS && net.bw_up == 100000000 && net.bw_down == 100000000);

  struct compute_params comp;
  T_CHECK("compute", cfg_compute(c, &comp, err) == 0);
  T_CHECK("compute: table, 40 us per message, 20 us per poll, nothing per payload",
          comp.model == COMPUTE_TABLE && comp.c_msg == 40 * SIM_NS_PER_US && comp.c_poll == 20 * SIM_NS_PER_US && comp.c_out == 0);
  T_CHECK("compute: hash and asks_eval 0.5 us, asks_share and asks_recon 50 us, asks_activate free",
          comp.c_prim[PRIM_HASH] == 500 && comp.c_prim[PRIM_ASKS_EVAL] == 500 && comp.c_prim[PRIM_ASKS_SHARE] == 50 * SIM_NS_PER_US &&
              comp.c_prim[PRIM_ASKS_RECON] == 50 * SIM_NS_PER_US && comp.c_prim[PRIM_ASKS_ACTIVATE] == 0);

  struct func_params func;
  T_CHECK("functionality", cfg_func(c, &func, err) == 0);
  T_CHECK("functionality: 2^32 hash values, 64 B shares, 3 rounds, 64 B reconstruction",
          func.asks_int_max == 4294967296ULL && func.asks_share_bytes == 64 && func.asks_deal_rounds == 3 && func.asks_recon_bytes == 64);

  struct workload_params work;
  T_CHECK("workload", cfg_workload(c, &work, err) == 0);
  T_CHECK("workload: distinct inputs of 512 B", work.inputs == INPUTS_DISTINCT && work.input_size == 512);

  struct scenario_params scen;
  T_CHECK("scenario", cfg_scenario(c, 4, &scen, err) == 0);
  T_CHECK("scenario: no window, no FIFO, no hold, no speed table",
          scen.windows == NULL && scen.n_windows == 0 && !scen.fifo && !scen.hold.enabled && scen.hold.frac == 0 && scen.hold.parity == HOLD_ANY &&
              scen.hold.delay == 0 && scen.cpu_speed == NULL);
  cfg_scenario_free(&scen);

  struct adversary_params adv;
  T_CHECK("adversary", cfg_adversary(c, 4, 1, &adv, err) == 0);
  T_CHECK("adversary: behaviour none, f faulty nodes placed at random",
          adv.n_allowed == 1 && adv.allowed[0] == ADV_NONE && adv.count == ADV_COUNT_F && adv.count_k == 0 && !adv.set_given && adv.faulty_set == NULL &&
              adv.n_faulty_set == 0);
  T_CHECK("adversary: crash at 0, random targets, random bisection, random second input",
          !adv.crash_random && adv.crash_at == 0 && adv.withhold_set.kind == ADV_SUBSET_RANDOM && adv.withhold_set.parties == NULL &&
              adv.withhold_set.n_parties == 0 && adv.split.kind == ADV_SUBSET_RANDOM && adv.split.parties == NULL && adv.split_input_random && adv.split_input_id == 0);
  T_CHECK("adversary: the input size of the workload, no garbage", adv.input_size == 512 && adv.garbage_bytes == 0 && adv.garbage_period == 0);
  cfg_adversary_free(&adv);

  struct observer_params obs;
  T_CHECK("observers", cfg_observers(c, &obs, err) == 0);
  T_CHECK("observers: no trace, JSON lines, no split, no memory cap", !obs.trace && !obs.trace_text && !obs.trace_split && obs.memory_cap == 0);

  struct stats_profile prof;
  T_CHECK("profile", cfg_profile(c, &prof, err) == 0);
  T_CHECK("profile: commit_last twice", !strcmp(prof.headline, "commit_last") && !strcmp(prof.ci_metric, "commit_last"));

  struct run_opts run;
  T_CHECK("runner", cfg_run(c, &run, err) == 0);
  T_CHECK("runner: package, toolchain, compiler, cache",
          !strcmp(run.protocol_c, "extraction/extraced_submissions/Das") && !strcmp(run.lean_prefix, "") && !strcmp(run.cc, "cc") && !strcmp(run.cache, "build/cache"));
  T_CHECK("runner: 30 executions, at most 1000, seed 1, no explicit index, CI 5 %, one job",
          run.runs == 30 && run.max_runs == 1000 && run.seed == 1 && run.seeds == NULL && run.n_seeds == 0 && run.until_ci > 0.0499 && run.until_ci < 0.0501 && run.jobs == 1);
  T_CHECK("runner: 120 s, 2e8 events, poll every 5 ms, 1 s per call, 1 MiB payloads",
          run.t_max == 120 * SIM_NS_PER_S && run.e_max == 200000000 && run.poll_period == 5 * SIM_NS_PER_MS && run.call_budget == SIM_NS_PER_S && run.max_payload == 1048576);
  T_CHECK("runner: the protocol code runs in the engine's process", run.isolation == ISOLATION_NONE);
  T_CHECK("runner: output directory and empty label", !strcmp(run.out, "results/run") && !strcmp(run.label, ""));
  cfg_run_free(&run);
  cfg_free(c);
}

/* ---- params: resource models, workload, observers, profile ---- */

static void test_models(void) {
  char err[CFG_ERR] = "";
  struct cfg *c;

  T_SECTION("network");
  struct network_params net;
  c = table("delta", "1.5s", "bw_up", "8Mbit", NULL);
  T_CHECK("bw_down = same copies bw_up", cfg_network(c, &net, err) == 0 && net.delta == 1500 * SIM_NS_PER_MS && net.bw_up == 8000000 && net.bw_down == 8000000);
  cfg_free(c);
  c = table("delta", "0", "bw_up", "0", "bw_down", "10MB/s", NULL);
  T_CHECK("no delay, unlimited uplink, a downlink of its own", cfg_network(c, &net, err) == 0 && net.delta == 0 && net.bw_up == 0 && net.bw_down == 80000000);
  cfg_free(c);
  c = table("bw_up", "1Gbit", "bw_down", "unlimited", NULL);
  T_CHECK("an unlimited downlink", cfg_network(c, &net, err) == 0 && net.bw_up == 1000000000 && net.bw_down == 0);
  cfg_free(c);
  c = table("delta", "50 parsecs", NULL);
  net.delta = 77;
  err[0] = 0;
  T_CHECK("a malformed value is refused", cfg_network(c, &net, err) == -1);
  T_CHECK_STR("the message names the key and the value", err, "delta: bad time \"50 parsecs\"");
  T_CHECK_INT("the params are zeroed on failure", net.delta, 0);
  cfg_free(c);
  static const struct bad_value bad_network[] = {
      {B_NETWORK, "delta", "", "bad time \"\""},        {B_NETWORK, "delta", "-5ms", "negative time \"-5ms\""}, {B_NETWORK, "delta", "fast", "bad time \"fast\""},
      {B_NETWORK, "bw_up", "fast", "bad bandwidth \"fast\""}, {B_NETWORK, "bw_up", "-5Mbit", "bad bandwidth \"-5Mbit\""}, {B_NETWORK, "bw_up", "same", "bad bandwidth \"same\""},
      {B_NETWORK, "bw_down", "10Mfurlongs", "bad bandwidth \"10Mfurlongs\""},
  };
  check_rejected(bad_network, sizeof bad_network / sizeof bad_network[0]);

  T_SECTION("size");
  c = cfg_new();
  struct size_params sz;
  T_CHECK("size: by default a datagram has 5 bytes besides its payload", cfg_size(c, &sz, err) == 0 && sz.header == 5);
  T_CHECK("a header of 28 bytes", cfg_set(c, "header", "28", err) == 0 && cfg_size(c, &sz, err) == 0 && sz.header == 28);
  T_CHECK("no header", cfg_set(c, "header", "0", err) == 0 && cfg_size(c, &sz, err) == 0 && sz.header == 0);
  T_CHECK("a header is a size: text is refused, and the params are left at zero", cfg_set(c, "header", "big", err) == 0 && (sz.header = 9, cfg_size(c, &sz, err)) == -1 && sz.header == 0);
  cfg_free(c);
  c = cfg_new();
  struct network_params pk;
  T_CHECK("network: by default a packet has a header of 66 bytes", cfg_network(c, &pk, err) == 0 && pk.packet_header == 66);
  T_CHECK("no packets", cfg_set(c, "packet_header", "0", err) == 0 && cfg_network(c, &pk, err) == 0 && pk.packet_header == 0);
  cfg_free(c);

  T_SECTION("compute");
  struct compute_params comp;
  c = table("cost", "zero", "c_msg", "1us", "c_poll", "2us", "c_out", "3ns", "c_prim", " asks_activate = 2us ;; hash=1us ; ", NULL);
  T_CHECK("the zero model, the three step costs", cfg_compute(c, &comp, err) == 0 && comp.model == COMPUTE_ZERO && comp.c_msg == 1000 && comp.c_poll == 2000 && comp.c_out == 3);
  T_CHECK("c_prim: named costs, blank items ignored, the other names cost 0",
          comp.c_prim[PRIM_HASH] == 1000 && comp.c_prim[PRIM_ASKS_ACTIVATE] == 2000 && comp.c_prim[PRIM_ASKS_EVAL] == 0 && comp.c_prim[PRIM_ASKS_SHARE] == 0 &&
              comp.c_prim[PRIM_ASKS_RECON] == 0);
  cfg_free(c);
  c = table("cost", "measured", "c_prim", "", NULL);
  T_CHECK("the measured model, an empty c_prim", cfg_compute(c, &comp, err) == 0 && comp.model == COMPUTE_MEASURED && comp.c_prim[PRIM_HASH] == 0 && comp.c_prim[PRIM_ASKS_SHARE] == 0);
  cfg_free(c);
  c = table("c_prim", "hash=1us;asks_eval=2us;asks_share=3us;asks_recon=4us;asks_activate=5us", NULL);
  T_CHECK("c_prim: all five names", cfg_compute(c, &comp, err) == 0 && comp.c_prim[PRIM_HASH] == 1000 && comp.c_prim[PRIM_ASKS_EVAL] == 2000 &&
                                        comp.c_prim[PRIM_ASKS_SHARE] == 3000 && comp.c_prim[PRIM_ASKS_RECON] == 4000 && comp.c_prim[PRIM_ASKS_ACTIVATE] == 5000);
  cfg_free(c);
  static const struct bad_value bad_compute[] = {
      {B_COMPUTE, "cost", "free", "got \"free\""},
      {B_COMPUTE, "cost", "Table", "got \"Table\""},
      {B_COMPUTE, "cost", "", "expected zero | table | measured"},
      {B_COMPUTE, "c_msg", "ten", "bad time \"ten\""},
      {B_COMPUTE, "c_poll", "-1us", "negative time \"-1us\""},
      {B_COMPUTE, "c_out", "1 fortnight", "bad time \"1 fortnight\""},
      {B_COMPUTE, "c_prim", "sha=1us", "unknown name \"sha\""},
      {B_COMPUTE, "c_prim", "hash", "expected name=time, got \"hash\""},
      {B_COMPUTE, "c_prim", "hash=1us;asks_eval", "expected name=time, got \"asks_eval\""},
      {B_COMPUTE, "c_prim", "hash=fast", "bad time \"fast\" for hash"},
      {B_COMPUTE, "c_prim", "hash=-1us", "negative time \"-1us\" for hash"},
      {B_COMPUTE, "c_prim", "hash=", "bad time \"\" for hash"},
      {B_COMPUTE, "c_prim", "hash=1us;hash=2us", "\"hash\" given twice"},
      {B_COMPUTE, "c_prim", "hash=1us,asks_eval=2us", "bad time \"1us,asks_eval=2us\""},
      {B_COMPUTE, "c_prim", "=1us", "unknown name \"\""},
  };
  check_rejected(bad_compute, sizeof bad_compute / sizeof bad_compute[0]);

  T_SECTION("functionality");
  struct func_params func;
  c = table("asks_int_max", "18446744073709551615", "asks_share_bytes", "1KB", "asks_deal_rounds", "1", "asks_recon_bytes", "0", NULL);
  T_CHECK("the largest hash range, sizes with units, one round",
          cfg_func(c, &func, err) == 0 && func.asks_int_max == UINT64_MAX && func.asks_share_bytes == 1000 && func.asks_deal_rounds == 1 && func.asks_recon_bytes == 0);
  cfg_free(c);
  c = table("asks_int_max", "1", "asks_deal_rounds", "7", NULL);
  T_CHECK("the smallest hash range", cfg_func(c, &func, err) == 0 && func.asks_int_max == 1 && func.asks_deal_rounds == 7);
  cfg_free(c);
  static const struct bad_value bad_func[] = {
      {B_FUNC, "asks_int_max", "0", "must be >= 1, got \"0\""},
      {B_FUNC, "asks_int_max", "-1", "bad unsigned integer \"-1\""},
      {B_FUNC, "asks_int_max", "2^32", "bad unsigned integer \"2^32\""},
      {B_FUNC, "asks_int_max", "18446744073709551616", "bad unsigned integer"},
      {B_FUNC, "asks_share_bytes", "-64", "bad size \"-64\""},
      {B_FUNC, "asks_share_bytes", "big", "bad size \"big\""},
      {B_FUNC, "asks_deal_rounds", "0", "must be >= 1, got \"0\""},
      {B_FUNC, "asks_deal_rounds", "three", "bad integer \"three\""},
      {B_FUNC, "asks_deal_rounds", "2.5", "bad integer \"2.5\""},
      {B_FUNC, "asks_deal_rounds", "3000000000", "must be <= 2147483647"},
      {B_FUNC, "asks_recon_bytes", "64 bits", "bad size \"64 bits\""},
  };
  check_rejected(bad_func, sizeof bad_func / sizeof bad_func[0]);

  T_SECTION("workload");
  struct workload_params work;
  c = table("workload", "one-shot", "inputs", "same", "input_size", "1KiB", NULL);
  T_CHECK("one-shot, same inputs of 1 KiB", cfg_workload(c, &work, err) == 0 && work.inputs == INPUTS_SAME && work.input_size == 1024);
  cfg_free(c);
  c = table("inputs", "random", "input_size", "0", NULL);
  T_CHECK("random inputs, empty values", cfg_workload(c, &work, err) == 0 && work.inputs == INPUTS_RANDOM && work.input_size == 0);
  cfg_free(c);
  c = table(NULL);
  T_CHECK("by default there are no private votes", cfg_workload(c, &work, err) == 0 && work.private_votes == 0 && work.private_spread == 10 * (sim_time)1000000000);
  cfg_free(c);
  c = table("private_votes", "25", "private_spread", "2.5s", NULL);
  T_CHECK("25 private votes that spread at 2.5 s",
          cfg_workload(c, &work, err) == 0 && work.private_votes == 25 && work.private_spread == 2500 * (sim_time)1000000 && work.input_size == 512);
  cfg_free(c);
  c = table("private_votes", "1000", "private_spread", "0", "input_size", "8", NULL);
  T_CHECK("the largest number of private votes, the smallest input size, a spread at time 0",
          cfg_workload(c, &work, err) == 0 && work.private_votes == 1000 && work.private_spread == 0 && work.input_size == 8);
  cfg_free(c);
  c = table("private_votes", "3", "input_size", "7", NULL);
  T_CHECK("private votes need inputs of at least 8 bytes: they must be distinct random values",
          cfg_workload(c, &work, err) == -1 && str_starts(err, "private_votes: ") && mentions(err, "input_size of at least 8 bytes") && mentions(err, "input_size = 7"));
  cfg_free(c);
  c = table("private_votes", "0", "input_size", "0", NULL);
  T_CHECK("without private votes the input size is free", cfg_workload(c, &work, err) == 0 && work.private_votes == 0);
  cfg_free(c);
  c = table(NULL);
  T_CHECK("by default the inputs are valid everywhere at time 0, and the input of a faulty node nowhere",
          cfg_workload(c, &work, err) == 0 && work.input_spread == 0 && !work.faulty_inputs_valid);
  cfg_free(c);
  c = table("input_spread", "50021600ns", "faulty_inputs", "valid", NULL);
  T_CHECK("a spread of the inputs after one hop, valid inputs of faulty nodes",
          cfg_workload(c, &work, err) == 0 && work.input_spread == 50021600 && work.faulty_inputs_valid && work.private_votes == 0);
  cfg_free(c);
  c = table("input_spread", "50ms", "private_votes", "25", NULL);
  T_CHECK("with private votes, a spread of the inputs before the spread of the private votes",
          cfg_workload(c, &work, err) == 0 && work.input_spread == 50 * (sim_time)1000000 && work.private_spread == 10 * (sim_time)1000000000);
  cfg_free(c);
  c = table("input_spread", "2s", "private_votes", "25", "private_spread", "2s", NULL);
  T_CHECK("the two spreads may be at the same time", cfg_workload(c, &work, err) == 0 && work.input_spread == work.private_spread);
  cfg_free(c);
  c = table("input_spread", "11s", "private_votes", "25", NULL);
  T_CHECK("with private votes the inputs must not spread later than the private votes: a node would tell them apart by the time",
          cfg_workload(c, &work, err) == -1 && str_starts(err, "input_spread: ") && mentions(err, "must not be later than private_spread") &&
              mentions(err, "\"11s\"") && mentions(err, "\"10s\""));
  cfg_free(c);
  c = table("input_spread", "11s", NULL);
  T_CHECK("without private votes private_spread is not read", cfg_workload(c, &work, err) == 0 && work.input_spread == 11 * (sim_time)1000000000);
  cfg_free(c);
  /* every node proposes at time 0: when a node starts is not configurable, and which votes are valid
   * is the workload's rule; input_spread says when the valid votes for the other inputs arrive */
  c = cfg_new();
  T_CHECK("a start skew, a choice of valid votes and a vote delay are not keys",
          cfg_set(c, "start_skew", "20ms", err) == -1 && !strcmp(err, "unknown key \"start_skew\"") && cfg_set(c, "valid_votes", "own", err) == -1 &&
              !strcmp(err, "unknown key \"valid_votes\"") && cfg_set(c, "vote_delay", "5ms", err) == -1 && !strcmp(err, "unknown key \"vote_delay\""));
  cfg_free(c);
  static const struct bad_value bad_workload[] = {
      {B_WORKLOAD, "workload", "stream", "got \"stream\""},
      {B_WORKLOAD, "workload", "", "expected one_shot"},
      {B_WORKLOAD, "inputs", "zipf", "expected distinct | same | random, got \"zipf\""},
      {B_WORKLOAD, "inputs", "same:3", "got \"same:3\""},
      {B_WORKLOAD, "input_size", "-1", "bad size \"-1\""},
      {B_WORKLOAD, "input_size", "512 bytes", "bad size \"512 bytes\""},
      {B_WORKLOAD, "private_votes", "-1", "must be >= 0"},
      {B_WORKLOAD, "private_votes", "1001", "must be <= 1000"},
      {B_WORKLOAD, "private_votes", "many", "bad integer \"many\""},
      {B_WORKLOAD, "private_spread", "-1s", "\"-1s\""},
      {B_WORKLOAD, "private_spread", "soon", "\"soon\""},
      {B_WORKLOAD, "input_spread", "-1ms", "\"-1ms\""},
      {B_WORKLOAD, "input_spread", "one hop", "\"one hop\""},
      {B_WORKLOAD, "faulty_inputs", "true", "expected invalid | valid, got \"true\""},
      {B_WORKLOAD, "faulty_inputs", "", "expected invalid | valid"},
  };
  check_rejected(bad_workload, sizeof bad_workload / sizeof bad_workload[0]);

  T_SECTION("observers");
  struct observer_params obs;
  c = table("trace", "yes", "trace_format", "text", "trace_split", "ON", "memory_cap", "2MB", NULL);
  T_CHECK("a text trace per node with a memory cap", cfg_observers(c, &obs, err) == 0 && obs.trace && obs.trace_text && obs.trace_split && obs.memory_cap == 2000000);
  cfg_free(c);
  c = table("trace", "1", "trace_split", "", "memory_cap", "1GiB", NULL);
  T_CHECK("a JSON trace, an empty boolean is false", cfg_observers(c, &obs, err) == 0 && obs.trace && !obs.trace_text && !obs.trace_split && obs.memory_cap == 1073741824);
  cfg_free(c);
  static const struct bad_value bad_observers[] = {
      {B_OBSERVERS, "trace", "maybe", "bad boolean \"maybe\""},
      {B_OBSERVERS, "trace_format", "xml", "expected jsonl | text, got \"xml\""},
      {B_OBSERVERS, "trace_format", "", "expected jsonl | text"},
      {B_OBSERVERS, "trace_split", "2", "bad boolean \"2\""},
      {B_OBSERVERS, "memory_cap", "-1", "bad size \"-1\""},
      {B_OBSERVERS, "memory_cap", "lots", "bad size \"lots\""},
  };
  check_rejected(bad_observers, sizeof bad_observers / sizeof bad_observers[0]);

  T_SECTION("profile");
  struct stats_profile prof;
  c = table("headline", "commit_mean", "ci_metric", "commit_median", NULL);
  T_CHECK("two metrics", cfg_profile(c, &prof, err) == 0 && !strcmp(prof.headline, "commit_mean") && !strcmp(prof.ci_metric, "commit_median"));
  cfg_free(c);
  c = table("headline", "commit_first", "ci_metric", "commit_first", NULL);
  T_CHECK("commit_first", cfg_profile(c, &prof, err) == 0 && !strcmp(prof.headline, "commit_first") && !strcmp(prof.ci_metric, "commit_first"));
  cfg_free(c);
  static const struct bad_value bad_profile[] = {
      {B_PROFILE, "headline", "output_mean", "got \"output_mean\""},
      {B_PROFILE, "headline", "", "expected commit_first | commit_median | commit_mean | commit_last"},
      {B_PROFILE, "ci_metric", "commit", "got \"commit\""},
      {B_PROFILE, "ci_metric", "commit_last ms", "got \"commit_last ms\""},
  };
  check_rejected(bad_profile, sizeof bad_profile / sizeof bad_profile[0]);
}

/* ---- params: scenario ---- */

static void test_scenario(void) {
  char err[CFG_ERR] = "";
  struct scenario_params p;
  const sim_time hour = 3600 * SIM_NS_PER_S;

  T_SECTION("scenario: windows");
  struct cfg *c = table("spike", "t0=1s,t1=2s,delta=10ms,links=party:1; delta=5ms ;; t0=3s , links = pairs:0-1|2-3 ;",
                        "partition", "t0=0,t1=1s,groups=0-1|2-3; groups=0/2|1/3,t1=500ms",
                        "slow", "party=2,factor=0.5; t0=1s,t1=2s,party=3,factor=4;factor=2",
                        "cpu_speed", "3=0.5; 1 = 2 ;", "hold", "senders=50%,parity=odd,delay=5s", "fifo_links", "true", NULL);
  T_CHECK("a scenario with every kind of condition", cfg_scenario(c, 4, &p, err) == 0);
  T_CHECK_INT("3 spikes, 2 partitions and 3 slow nodes", p.n_windows, 8);
  if (p.n_windows == 8) {
    const struct scenario_window *w = p.windows;
    T_CHECK("the windows are ordered: spikes, partitions, slow nodes, each kind in text order",
            w[0].kind == WIN_SPIKE && w[1].kind == WIN_SPIKE && w[2].kind == WIN_SPIKE && w[3].kind == WIN_PARTITION && w[4].kind == WIN_PARTITION &&
                w[5].kind == WIN_SLOW && w[6].kind == WIN_SLOW && w[7].kind == WIN_SLOW);
    T_CHECK("spike on the links of one node", w[0].from == SIM_NS_PER_S && w[0].to == 2 * SIM_NS_PER_S && w[0].delta == 10 * SIM_NS_PER_MS &&
                                                  w[0].links == LINKS_PARTY && w[0].party == 1 && w[0].pairs == NULL && w[0].group == NULL);
    T_CHECK("spike defaults: t0 = 0, t1 = 1 h, all links", w[1].from == 0 && w[1].to == hour && w[1].delta == 5 * SIM_NS_PER_MS && w[1].links == LINKS_ALL);
    T_CHECK("spike on pairs: delta defaults to 0, both ends of every pair",
            w[2].from == 3 * SIM_NS_PER_S && w[2].to == hour && w[2].delta == 0 && w[2].links == LINKS_PAIRS && w[2].n_pairs == 2 && w[2].pairs &&
                w[2].pairs[0] == 0 && w[2].pairs[1] == 1 && w[2].pairs[2] == 2 && w[2].pairs[3] == 3);
    T_CHECK("partition by ranges: one group number per node",
            w[3].from == 0 && w[3].to == SIM_NS_PER_S && w[3].group && w[3].group[0] == 0 && w[3].group[1] == 0 && w[3].group[2] == 1 && w[3].group[3] == 1);
    T_CHECK("partition by single ids, fields in any order",
            w[4].from == 0 && w[4].to == 500 * SIM_NS_PER_MS && w[4].group && w[4].group[0] == 0 && w[4].group[1] == 1 && w[4].group[2] == 0 && w[4].group[3] == 1);
    T_CHECK("slow node", w[5].from == 0 && w[5].to == hour && w[5].node == 2 && w[5].factor == 0.5);
    T_CHECK("slow node with a window", w[6].from == SIM_NS_PER_S && w[6].to == 2 * SIM_NS_PER_S && w[6].node == 3 && w[6].factor == 4.0);
    T_CHECK("slow defaults: node 0", w[7].node == 0 && w[7].factor == 2.0 && w[7].from == 0 && w[7].to == hour);
  }
  T_CHECK("cpu_speed: one factor per node, 1 where not given",
          p.cpu_speed && p.cpu_speed[0] == 1.0 && p.cpu_speed[1] == 2.0 && p.cpu_speed[2] == 1.0 && p.cpu_speed[3] == 0.5);
  T_CHECK("hold: half of the senders, odd messages, 5 s", p.hold.enabled && p.hold.frac == 0.5 && p.hold.parity == HOLD_ODD && p.hold.delay == 5 * SIM_NS_PER_S);
  T_CHECK("fifo_links", p.fifo);
  cfg_scenario_free(&p);
  T_CHECK("free empties the params", p.windows == NULL && p.n_windows == 0 && p.cpu_speed == NULL && !p.hold.enabled);
  cfg_scenario_free(&p);
  cfg_scenario_free(NULL);
  cfg_free(c);

  c = table("partition", "groups=4-5|1/3", "slow", "party=5,factor=1e-3", "spike", "links=pairs: 5 - 0", NULL);
  T_CHECK("six nodes", cfg_scenario(c, 6, &p, err) == 0 && p.n_windows == 3);
  if (p.n_windows == 3) {
    const int *g = p.windows[1].group;
    T_CHECK("the first group listed is group 0, the second group 1, a node not listed is in group 0",
            g && g[0] == 0 && g[1] == 1 && g[2] == 0 && g[3] == 1 && g[4] == 0 && g[5] == 0);
    T_CHECK("a pair with blanks, a small factor", p.windows[0].n_pairs == 1 && p.windows[0].pairs[0] == 5 && p.windows[0].pairs[1] == 0 && p.windows[2].node == 5 &&
                                                      p.windows[2].factor > 0.00099 && p.windows[2].factor < 0.00101);
  }
  cfg_scenario_free(&p);
  cfg_free(c);
  c = table("slow", "party=1", "spike", "t0=1s", NULL);
  T_CHECK("a slow node without a factor keeps its speed, a spike without a delta adds nothing",
          cfg_scenario(c, 6, &p, err) == 0 && p.n_windows == 2 && p.windows[1].kind == WIN_SLOW && p.windows[1].node == 1 && p.windows[1].factor == 1.0 &&
              p.windows[0].delta == 0 && p.windows[0].links == LINKS_ALL);
  cfg_scenario_free(&p);
  cfg_free(c);
  c = table("spike", "t0=1s,,delta=5ms, links=all ,", "hold", ",delay=1s,", NULL);
  T_CHECK("links=all written out, blank fields ignored",
          cfg_scenario(c, 6, &p, err) == 0 && p.n_windows == 1 && p.windows[0].from == SIM_NS_PER_S && p.windows[0].delta == 5 * SIM_NS_PER_MS &&
              p.windows[0].links == LINKS_ALL && p.hold.enabled && p.hold.delay == SIM_NS_PER_S);
  cfg_scenario_free(&p);
  cfg_free(c);
  c = table("partition", "groups=0-1/5|2|4/3", NULL);
  T_CHECK("a group that mixes a range and single ids, three groups",
          cfg_scenario(c, 6, &p, err) == 0 && p.n_windows == 1 && p.windows[0].group[0] == 0 && p.windows[0].group[1] == 0 && p.windows[0].group[5] == 0 &&
              p.windows[0].group[2] == 1 && p.windows[0].group[4] == 2 && p.windows[0].group[3] == 2);
  cfg_scenario_free(&p);
  cfg_free(c);

  T_SECTION("scenario: hold and cpu_speed");
  c = table("hold", "delay=250ms", NULL);
  T_CHECK("hold defaults: 25 % of the senders, any message", cfg_scenario(c, 4, &p, err) == 0 && p.hold.enabled && p.hold.frac == 0.25 && p.hold.parity == HOLD_ANY &&
                                                                 p.hold.delay == 250 * SIM_NS_PER_MS);
  cfg_scenario_free(&p);
  cfg_free(c);
  c = table("hold", "senders=100,parity=even", NULL);
  T_CHECK("hold: a percentage without the sign, no delay", cfg_scenario(c, 4, &p, err) == 0 && p.hold.enabled && p.hold.frac == 1.0 && p.hold.parity == HOLD_EVEN && p.hold.delay == 0);
  cfg_scenario_free(&p);
  cfg_free(c);
  c = table("hold", "senders=12.5%,parity=any,delay=1s", NULL);
  T_CHECK("hold: a fractional percentage", cfg_scenario(c, 4, &p, err) == 0 && p.hold.frac == 0.125 && p.hold.parity == HOLD_ANY && p.hold.delay == SIM_NS_PER_S);
  cfg_scenario_free(&p);
  cfg_free(c);
  c = table("cpu_speed", " ; ", "fifo_links", "off", NULL);
  T_CHECK("cpu_speed without a node gives no table", cfg_scenario(c, 4, &p, err) == 0 && p.cpu_speed == NULL && !p.fifo && p.n_windows == 0);
  cfg_scenario_free(&p);
  cfg_free(c);
  c = cfg_new();
  p.n_windows = 77;
  T_CHECK("a number of nodes below 1 is refused", cfg_scenario(c, 0, &p, err) == -1 && strstr(err, "n must be >= 1") && p.n_windows == 0 && p.windows == NULL);
  cfg_free(c);

  T_SECTION("scenario: malformed values (4 nodes)");
  static const struct bad_value bad[] = {
      {B_SCENARIO, "fifo_links", "perhaps", "bad boolean \"perhaps\""},
      {B_SCENARIO, "spike", "t0=xx,t1=2s", "bad time \"xx\" for t0"},
      {B_SCENARIO, "spike", "t1=", "bad time \"\" for t1"},
      {B_SCENARIO, "spike", "t0=-1s", "negative time \"-1s\" for t0"},
      {B_SCENARIO, "spike", "delta=10 parsecs", "bad time \"10 parsecs\" for delta"},
      {B_SCENARIO, "spike", "t0=2s,t1=1s", "t1 is before t0"},
      {B_SCENARIO, "spike", "t0=1s,dleta=5ms", "unknown field \"dleta\""},
      {B_SCENARIO, "spike", "t0=1s,groups=0-1|2-3", "unknown field \"groups\""},
      {B_SCENARIO, "spike", "t0=1s,t0=2s", "field \"t0\" given twice"},
      {B_SCENARIO, "spike", "t0=1s,5ms", "expected name=value, got \"5ms\""},
      {B_SCENARIO, "spike", "now", "expected name=value, got \"now\""},
      {B_SCENARIO, "spike", "links=some", "bad links \"some\""},
      {B_SCENARIO, "spike", "links=", "bad links \"\""},
      {B_SCENARIO, "spike", "links=party:4", "node 4 is not in 0..3"},
      {B_SCENARIO, "spike", "links=party:-1", "node -1 is not in 0..3"},
      {B_SCENARIO, "spike", "links=party:x", "bad node id \"x\""},
      {B_SCENARIO, "spike", "links=party:", "bad node id \"\""},
      {B_SCENARIO, "spike", "links=pairs:0", "expected a pair A-B, got \"0\""},
      {B_SCENARIO, "spike", "links=pairs:", "expected a pair A-B, got \"\""},
      {B_SCENARIO, "spike", "links=pairs:0-1|", "expected a pair A-B, got \"\""},
      {B_SCENARIO, "spike", "links=pairs:0-9", "node 9 is not in 0..3"},
      {B_SCENARIO, "spike", "links=pairs:0-1|2-x", "bad node id \"x\""},
      {B_SCENARIO, "spike", "links=pairs:x-1", "bad node id \"x\""},
      {B_SCENARIO, "spike", "links=pairs:-1-2", "node -1 is not in 0..3"},
      {B_SCENARIO, "spike", "delta=1ms;links=party:7", "node 7 is not in 0..3"},
      {B_SCENARIO, "partition", "t0=0,t1=1s", "no groups"},
      {B_SCENARIO, "partition", "groups=", "empty group"},
      {B_SCENARIO, "partition", "groups=0-1||2-3", "empty group"},
      {B_SCENARIO, "partition", "groups=0-1|", "empty group"},
      {B_SCENARIO, "partition", "groups=0-1|2-4", "node 4 is not in 0..3"},
      {B_SCENARIO, "partition", "groups=0-1|1-3", "node 1 is listed twice"},
      {B_SCENARIO, "partition", "groups=0/0|1", "node 0 is listed twice"},
      {B_SCENARIO, "partition", "groups=3-1|0", "empty range 3-1"},
      {B_SCENARIO, "partition", "groups=0|-2", "node -2 is not in 0..3"},
      {B_SCENARIO, "partition", "groups=x-3|0", "bad node id \"x\""},
      {B_SCENARIO, "partition", "groups=0-9|1", "node 9 is not in 0..3"},
      {B_SCENARIO, "partition", "groups=a|b", "bad node id \"a\""},
      {B_SCENARIO, "partition", "groups=0//1|2", "empty node id"},
      {B_SCENARIO, "partition", "groups=0-|2", "bad node id \"\""},
      {B_SCENARIO, "partition", "groups=0-1|2-3,delta=5ms", "unknown field \"delta\""},
      {B_SCENARIO, "partition", "groups=0-1|2-3;t0=1s", "no groups"},
      {B_SCENARIO, "slow", "party=4,factor=2", "node 4 is not in 0..3"},
      {B_SCENARIO, "slow", "party=1,factor=0", "bad factor \"0\""},
      {B_SCENARIO, "slow", "party=1,factor=-2", "bad factor \"-2\""},
      {B_SCENARIO, "slow", "party=1,factor=quick", "bad factor \"quick\""},
      {B_SCENARIO, "slow", "party=one", "bad node id \"one\""},
      {B_SCENARIO, "slow", "node=1,factor=2", "unknown field \"node\""},
      {B_SCENARIO, "slow", "party=1,factor=2,t1=never", "bad time \"never\" for t1"},
      {B_SCENARIO, "cpu_speed", "3", "expected node=factor, got \"3\""},
      {B_SCENARIO, "cpu_speed", "9=2", "node 9 is not in 0..3"},
      {B_SCENARIO, "cpu_speed", "x=2", "bad node id \"x\""},
      {B_SCENARIO, "cpu_speed", "1=0", "bad factor \"0\" for node 1"},
      {B_SCENARIO, "cpu_speed", "1=fast", "bad factor \"fast\" for node 1"},
      {B_SCENARIO, "cpu_speed", "1=", "bad factor \"\" for node 1"},
      {B_SCENARIO, "cpu_speed", "1=2;1=3", "node 1 given twice"},
      {B_SCENARIO, "cpu_speed", "1=2,2=3", "bad factor \"2,2=3\""},
      {B_SCENARIO, "hold", "senders=150%", "bad senders \"150%\""},
      {B_SCENARIO, "hold", "senders=-5", "bad senders \"-5\""},
      {B_SCENARIO, "hold", "senders=many", "bad senders \"many\""},
      {B_SCENARIO, "hold", "senders=%", "bad senders \"%\""},
      {B_SCENARIO, "hold", "senders=", "bad senders \"\""},
      {B_SCENARIO, "hold", "senders=0000000000000000000000000000000000000000000000000000000000000000000025%", "bad senders \"0000000000"},
      {B_SCENARIO, "hold", "parity=prime", "bad parity \"prime\""},
      {B_SCENARIO, "hold", "delay=later", "bad time \"later\" for delay"},
      {B_SCENARIO, "hold", "delay=-1s", "negative time \"-1s\" for delay"},
      {B_SCENARIO, "hold", "sender=25%", "unknown field \"sender\""},
      {B_SCENARIO, "hold", "on", "expected name=value, got \"on\""},
      {B_SCENARIO, "hold", "senders=25%;delay=5s", "bad senders \"25%;delay=5s\""},
  };
  check_rejected(bad, sizeof bad / sizeof bad[0]);
  c = table("spike", "t0=1s,t1=2s,delta=10ms,links=pairs:0-1|2-3", "partition", "groups=0-1|2-3", "cpu_speed", "1=2", "slow", "party=9", NULL);
  err[0] = 0;
  T_CHECK("an error after windows were built releases them", cfg_scenario(c, 4, &p, err) == -1 && p.windows == NULL && p.n_windows == 0 && p.cpu_speed == NULL);
  T_CHECK_STR("the message names the key, the node and the whole value", err, "slow: node 9 is not in 0..3 in \"party=9\"");
  cfg_free(c);
}

/* ---- params: adversary ---- */

static void test_adversary(void) {
  char err[CFG_ERR] = "";
  struct adversary_params p;

  T_SECTION("adversary");
  struct cfg *c = table("byzantine", "none | withhold|split-brain|crash", "faulty_count", "n-2f-1", "faulty_set", "parties=5|6", "crash_at", "500ms",
                        "withhold_set", "2", "split", "parties = 0-1|3", "split_input", "42", "input_size", "100", "garbage_bytes", "1KB",
                        "garbage_period", "250ms", NULL);
  T_CHECK("an adversary with every key set", cfg_adversary(c, 7, 2, &p, err) == 0);
  T_CHECK("byzantine: the behaviours in the order given, split-brain accepted",
          p.n_allowed == 4 && p.allowed[0] == ADV_NONE && p.allowed[1] == ADV_WITHHOLD && p.allowed[2] == ADV_SPLIT_BRAIN && p.allowed[3] == ADV_CRASH);
  T_CHECK("faulty_count: an expression over f and n", p.count == ADV_COUNT_K && p.count_k == 2);
  T_CHECK("faulty_set: the nodes given", p.set_given && p.n_faulty_set == 2 && p.faulty_set && p.faulty_set[0] == 5 && p.faulty_set[1] == 6);
  T_CHECK("crash_at: a time", !p.crash_random && p.crash_at == 500 * SIM_NS_PER_MS);
  T_CHECK("withhold_set: a number of nodes", p.withhold_set.kind == ADV_SUBSET_SIZE && p.withhold_set.size == 2 && p.withhold_set.parties == NULL);
  T_CHECK("split: the nodes given, a range among them",
          p.split.kind == ADV_SUBSET_PARTIES && p.split.n_parties == 3 && p.split.parties && p.split.parties[0] == 0 && p.split.parties[1] == 1 && p.split.parties[2] == 3);
  T_CHECK("split_input: the distinct value of a node", !p.split_input_random && p.split_input_id == 42);
  T_CHECK("input_size is the workload's", p.input_size == 100);
  T_CHECK("garbage: 1 kB every 250 ms", p.garbage_bytes == 1000 && p.garbage_period == 250 * SIM_NS_PER_MS);
  cfg_adversary_free(&p);
  T_CHECK("free empties the params", p.faulty_set == NULL && p.n_faulty_set == 0 && p.split.parties == NULL && p.n_allowed == 0);
  cfg_adversary_free(&p);
  cfg_adversary_free(NULL);

  /* one faulty set per execution */
  struct cfg *cr = table("byzantine", "crash", "faulty_set", "runs=0|1;2|3; 5/6", NULL);
  T_CHECK("faulty_set: runs=", cfg_adversary(cr, 7, 2, &p, err) == 0);
  T_CHECK("faulty_set: three sets, none for all executions",
          p.n_runs_given == 3 && !p.set_given && p.n_run_sets[0] == 2 && p.run_sets[1][0] == 2 && p.run_sets[1][1] == 3 && p.run_sets[2][0] == 5 &&
              p.run_sets[2][1] == 6);
  struct adversary_params q = adversary_params_of_run(&p, 2);
  T_CHECK("faulty_set: the set of execution 2", q.set_given && q.n_faulty_set == 2 && q.faulty_set == p.run_sets[2]);
  cfg_adversary_free(&p);
  cfg_free(cr);
  cr = table("byzantine", "crash", "faulty_set", "runs=0|1;;2", NULL);
  T_CHECK("faulty_set: an empty set is refused", cfg_adversary(cr, 7, 2, &p, err) < 0 && strstr(err, "empty set"));
  cfg_adversary_free(&p);
  cfg_free(cr);
  cr = table("byzantine", "crash", "faulty_set", "runs=0|9", NULL);
  T_CHECK("faulty_set: a node that does not exist is refused", cfg_adversary(cr, 7, 2, &p, err) < 0);
  cfg_adversary_free(&p);
  cfg_free(cr);
  cfg_free(c);

  c = table("byzantine", "crash|crash|none", "faulty_count", "random", "crash_at", "random", "withhold_set", "parties=0/2|4-6", "split", "3", "split_input",
            "18446744073709551615", NULL);
  T_CHECK("random count and crash time", cfg_adversary(c, 7, 2, &p, err) == 0 && p.count == ADV_COUNT_RANDOM && p.crash_random && p.crash_at == 0);
  T_CHECK("byzantine: a behaviour may be repeated", p.n_allowed == 3 && p.allowed[0] == ADV_CRASH && p.allowed[1] == ADV_CRASH && p.allowed[2] == ADV_NONE);
  T_CHECK("withhold_set: nodes in the order given, single ids and a range",
          p.withhold_set.kind == ADV_SUBSET_PARTIES && p.withhold_set.n_parties == 5 && p.withhold_set.parties[0] == 0 && p.withhold_set.parties[1] == 2 &&
              p.withhold_set.parties[2] == 4 && p.withhold_set.parties[3] == 5 && p.withhold_set.parties[4] == 6);
  T_CHECK("split: a number of nodes; split_input: any 64-bit id", p.split.kind == ADV_SUBSET_SIZE && p.split.size == 3 && p.split_input_id == UINT64_MAX);
  cfg_adversary_free(&p);
  cfg_free(c);

  c = table("faulty_count", "f", NULL);
  T_CHECK("faulty_count = f is the fault bound itself", cfg_adversary(c, 7, 2, &p, err) == 0 && p.count == ADV_COUNT_F && p.count_k == 0);
  cfg_adversary_free(&p);
  cfg_free(c);
  c = table("faulty_count", "2f", "byzantine", "split_brain", NULL);
  T_CHECK("faulty_count = 2f is a number, beyond the fault bound", cfg_adversary(c, 7, 2, &p, err) == 0 && p.count == ADV_COUNT_K && p.count_k == 4 && p.n_allowed == 1 &&
                                                                       p.allowed[0] == ADV_SPLIT_BRAIN);
  cfg_adversary_free(&p);
  cfg_free(c);
  c = table("faulty_count", "0", "byzantine", "", NULL);
  T_CHECK("no faulty node, no behaviour", cfg_adversary(c, 4, 1, &p, err) == 0 && p.count == ADV_COUNT_K && p.count_k == 0 && p.n_allowed == 0);
  cfg_adversary_free(&p);
  cfg_free(c);
  c = table("faulty_count", "n", "faulty_set", "parties=0-3", "withhold_set", "0", NULL);
  T_CHECK("every node faulty", cfg_adversary(c, 4, 1, &p, err) == 0 && p.count_k == 4 && p.n_faulty_set == 4 && p.faulty_set[3] == 3 && p.withhold_set.size == 0);
  cfg_adversary_free(&p);
  cfg_free(c);
  c = cfg_new();
  T_CHECK("a number of nodes below 1 or a negative fault bound is refused",
          cfg_adversary(c, 0, 0, &p, err) == -1 && strstr(err, "n must be >= 1") && cfg_adversary(c, 4, -1, &p, err) == -1 && strstr(err, "f must be >= 0"));
  cfg_free(c);

  T_SECTION("adversary: malformed values (4 nodes, f = 1)");
  static const struct bad_value bad[] = {
      {B_ADVERSARY, "byzantine", "none|sleepy", "unknown behaviour \"sleepy\""},
      {B_ADVERSARY, "byzantine", "none,crash", "unknown behaviour \"none,crash\""},
      {B_ADVERSARY, "byzantine", "none||crash", "unknown behaviour \"\""},
      {B_ADVERSARY, "byzantine", "garbage", "unknown behaviour \"garbage\""},
      {B_ADVERSARY, "byzantine", "none|crash|crash|withhold|split_brain", "more than 4 behaviours"},
      {B_ADVERSARY, "faulty_count", "many", "bad expression \"many\""},
      {B_ADVERSARY, "faulty_count", "", "bad expression \"\""},
      {B_ADVERSARY, "faulty_count", "f-2", "must be >= 0, got -1 from \"f-2\""},
      {B_ADVERSARY, "faulty_count", "-1", "bad expression \"-1\""},
      {B_ADVERSARY, "faulty_count", "3000000000", "out of range"},
      {B_ADVERSARY, "faulty_count", "1.5", "bad expression \"1.5\""},
      {B_ADVERSARY, "faulty_set", "3", "expected random or parties=A|B, got \"3\""},
      {B_ADVERSARY, "faulty_set", "nodes=1|2", "expected random or parties=A|B"},
      {B_ADVERSARY, "faulty_set", "partied=1|2", "expected random or parties=A|B"},
      {B_ADVERSARY, "faulty_set", "=1|2", "expected random or parties=A|B"},
      {B_ADVERSARY, "faulty_set", "", "expected random or parties=A|B"},
      {B_ADVERSARY, "faulty_set", "parties=", "empty node id"},
      {B_ADVERSARY, "faulty_set", "parties=1|4", "node 4 is not in 0..3"},
      {B_ADVERSARY, "faulty_set", "parties=0-1|1", "node 1 is listed twice"},
      {B_ADVERSARY, "faulty_set", "parties=2|2", "node 2 is listed twice"},
      {B_ADVERSARY, "faulty_set", "parties=1||2", "empty node id"},
      {B_ADVERSARY, "faulty_set", "parties=1,2", "bad node id \"1,2\""},
      {B_ADVERSARY, "faulty_set", "parties=3-2", "empty range 3-2"},
      {B_ADVERSARY, "faulty_set", "parties=-1", "node -1 is not in 0..3"},
      {B_ADVERSARY, "crash_at", "noon", "bad time \"noon\""},
      {B_ADVERSARY, "crash_at", "-1s", "negative time \"-1s\""},
      {B_ADVERSARY, "crash_at", "", "bad time \"\""},
      {B_ADVERSARY, "withhold_set", "half", "got \"half\""},
      {B_ADVERSARY, "withhold_set", "-1", "got \"-1\""},
      {B_ADVERSARY, "withhold_set", "f", "got \"f\""},
      {B_ADVERSARY, "withhold_set", "3000000000", "got \"3000000000\""},
      {B_ADVERSARY, "withhold_set", "parties=0|7", "node 7 is not in 0..3"},
      {B_ADVERSARY, "withhold_set", "parties=", "empty node id"},
      {B_ADVERSARY, "split", "parties=0|x", "bad node id \"x\""},
      {B_ADVERSARY, "split", "1.5", "got \"1.5\""},
      {B_ADVERSARY, "split", "", "expected random, a number of nodes or parties=A|B"},
      {B_ADVERSARY, "split", "parties=0|0", "node 0 is listed twice"},
      {B_ADVERSARY, "split_input", "-1", "got \"-1\""},
      {B_ADVERSARY, "split_input", "zero", "expected random or a node id, got \"zero\""},
      {B_ADVERSARY, "split_input", "", "expected random or a node id"},
      {B_ADVERSARY, "input_size", "big", "bad size \"big\""},
      {B_ADVERSARY, "garbage_bytes", "-1", "bad size \"-1\""},
      {B_ADVERSARY, "garbage_bytes", "1 page", "bad size \"1 page\""},
      {B_ADVERSARY, "garbage_period", "often", "bad time \"often\""},
      {B_ADVERSARY, "garbage_period", "-1ms", "negative time \"-1ms\""},
  };
  check_rejected(bad, sizeof bad / sizeof bad[0]);
  c = table("faulty_set", "parties=1|2", "withhold_set", "parties=0|3", "split", "parties=0|9", NULL);
  p.n_faulty_set = 77;
  T_CHECK("an error after lists were built releases them", cfg_adversary(c, 4, 1, &p, err) == -1 && p.faulty_set == NULL && p.n_faulty_set == 0 && p.withhold_set.parties == NULL);
  cfg_free(c);
}

/* ---- params: runner ---- */

static void test_run(void) {
  char err[CFG_ERR] = "";
  struct run_opts o;

  T_SECTION("runner");
  struct cfg *c = table("protocol_c", "toy", "lean_prefix", "/opt/lean 4", "cc", "gcc -O2", "cache", "/var/cache/sim", "runs", "5", "max_runs", "2", "seed",
                        "18446744073709551615", "seeds", " 3, 8,,17 ,", "until_ci", "0", "jobs", "8", "t_max", "10min", "e_max", "1000", "poll_period", "1ms",
                        "call_budget", "250ms", "max_payload", "64KiB", "isolation", "confined", "out", "results/x y", "label", "wan n=7", NULL);
  T_CHECK("every key of the runner", cfg_run(c, &o, err) == 0);
  T_CHECK("the strings", !strcmp(o.protocol_c, "toy") && !strcmp(o.lean_prefix, "/opt/lean 4") && !strcmp(o.cc, "gcc -O2") && !strcmp(o.cache, "/var/cache/sim") &&
                             !strcmp(o.out, "results/x y") && !strcmp(o.label, "wan n=7"));
  T_CHECK("max_runs may be below runs", o.runs == 5 && o.max_runs == 2);
  T_CHECK("a 64-bit seed, the stopping rule off, eight jobs", o.seed == UINT64_MAX && o.until_ci == 0 && o.jobs == 8);
  T_CHECK("seeds: the indices in order, blank items skipped", o.n_seeds == 3 && o.seeds && o.seeds[0] == 3 && o.seeds[1] == 8 && o.seeds[2] == 17);
  T_CHECK("the limits", o.t_max == 600 * SIM_NS_PER_S && o.e_max == 1000 && o.poll_period == SIM_NS_PER_MS && o.call_budget == 250 * SIM_NS_PER_MS && o.max_payload == 65536);
  T_CHECK("isolation: confined", o.isolation == ISOLATION_CONFINED);
  T_CHECK("the strings are copies", o.protocol_c != cfg_get(c, "protocol_c") && o.out != cfg_get(c, "out") && o.label != cfg_get(c, "label"));
  cfg_free(c);
  T_CHECK("and outlive the table", !strcmp(o.protocol_c, "toy") && !strcmp(o.cc, "gcc -O2") && !strcmp(o.label, "wan n=7"));
  cfg_run_free(&o);
  T_CHECK("free empties the options", o.protocol_c == NULL && o.out == NULL && o.seeds == NULL && o.n_seeds == 0 && o.runs == 0);
  cfg_run_free(&o);
  cfg_run_free(NULL);

  c = table("seeds", "17", "e_max", "9223372036854775807", "until_ci", "0.5", "runs", "1", "max_runs", "1", "jobs", "1", NULL);
  T_CHECK("one index, the largest event limit, the smallest counts", cfg_run(c, &o, err) == 0 && o.n_seeds == 1 && o.seeds[0] == 17 && o.e_max == INT64_MAX && o.until_ci == 0.5 &&
                                                                         o.runs == 1 && o.max_runs == 1 && o.jobs == 1);
  cfg_run_free(&o);
  cfg_free(c);

  static const struct bad_value bad[] = {
      {B_RUN, "runs", "0", "must be >= 1, got \"0\""},
      {B_RUN, "runs", "-3", "must be >= 1, got \"-3\""},
      {B_RUN, "runs", "many", "bad integer \"many\""},
      {B_RUN, "runs", "", "bad integer \"\""},
      {B_RUN, "runs", "3000000000", "must be <= 2147483647"},
      {B_RUN, "max_runs", "0", "must be >= 1, got \"0\""},
      {B_RUN, "max_runs", "1e3", "bad integer \"1e3\""},
      {B_RUN, "seed", "-1", "bad unsigned integer \"-1\""},
      {B_RUN, "seed", "one", "bad unsigned integer \"one\""},
      {B_RUN, "seeds", "3,x", "bad execution index \"x\""},
      {B_RUN, "seeds", "-1", "bad execution index \"-1\""},
      {B_RUN, "seeds", "3 8", "bad execution index \"3 8\""},
      {B_RUN, "seeds", "3000000000", "bad execution index \"3000000000\""},
      {B_RUN, "until_ci", "-0.1", "must be >= 0, got \"-0.1\""},
      {B_RUN, "until_ci", "5%", "bad number \"5%\""},
      {B_RUN, "until_ci", "", "bad number \"\""},
      {B_RUN, "jobs", "0", "must be >= 1, got \"0\""},
      {B_RUN, "jobs", "all", "bad integer \"all\""},
      {B_RUN, "t_max", "0", "must be > 0, got \"0\""},
      {B_RUN, "t_max", "-1s", "negative time \"-1s\""},
      {B_RUN, "t_max", "forever", "bad time \"forever\""},
      {B_RUN, "e_max", "0", "must be >= 1, got \"0\""},
      {B_RUN, "e_max", "2e8", "bad integer \"2e8\""},
      {B_RUN, "poll_period", "0", "must be > 0, got \"0\""},
      {B_RUN, "poll_period", "5 ticks", "bad time \"5 ticks\""},
      {B_RUN, "call_budget", "0s", "must be > 0, got \"0s\""},
      {B_RUN, "call_budget", "", "bad time \"\""},
      {B_RUN, "max_payload", "0", "must be > 0, got \"0\""},
      {B_RUN, "max_payload", "-1", "bad size \"-1\""},
      {B_RUN, "max_payload", "1 MiBs", "bad size \"1 MiBs\""},
      {B_RUN, "isolation", "", "expected none | process | confined, got \"\""},
      {B_RUN, "isolation", "Process", "expected none | process | confined, got \"Process\""},
      {B_RUN, "isolation", "sandbox", "expected none | process | confined, got \"sandbox\""},
  };
  check_rejected(bad, sizeof bad / sizeof bad[0]);
  c = table("seeds", "1,2,3", "max_payload", "0", NULL);
  o.runs = 77;
  T_CHECK("the options are zeroed on failure", cfg_run(c, &o, err) == -1 && o.runs == 0 && o.seeds == NULL && o.protocol_c == NULL);
  cfg_free(c);
}

/* ---- lists longer than their first allocation ---- */

static void test_many(void) {
  char err[CFG_ERR] = "";
  T_SECTION("long lists");
  enum { N = 40 };

  /* a sweep list of N elements */
  struct strbuf text = {0};
  strbuf_add(&text, "{");
  for (int k = 0; k < N; k++) strbuf_addf(&text, "%sv%d", k ? ", " : "", k);
  strbuf_add(&text, "}");
  char **values = NULL;
  size_t count = cfg_sweep_values(text.s, &values);
  T_CHECK("a sweep list of 40 elements", count == N && !strcmp(values[0], "v0") && !strcmp(values[17], "v17") && !strcmp(values[N - 1], "v39"));
  cfg_strings_free(values, count);

  /* a file that sweeps 20 keys, the first with 40 values */
  static const char *const keys[20] = {"runs",  "max_runs", "seed",  "jobs",        "delta",       "poll_period",  "c_msg",         "c_poll", "c_out", "input_size",
                                       "t_max", "e_max",    "bw_up", "call_budget", "max_payload", "asks_int_max", "garbage_bytes", "cc",     "cache", "label"};
  struct strbuf file = {0};
  strbuf_addf(&file, "%s = %s\n", keys[0], text.s);
  for (int k = 1; k < 20; k++) strbuf_addf(&file, "%s = {%d}\n", keys[k], k);
  char *path = tmp_file("many.cfg", file.s);
  struct cfg_combo *co = NULL;
  size_t n = 0;
  T_CHECK("a file with 20 swept keys", cfg_expand_sweep(path, NULL, 0, &co, &n, err) == 0 && n == N);
  if (n == N)
    T_CHECK("every combination has its 20 swept values",
            co[0].n_swept == 20 && co[N - 1].n_swept == 20 && !strcmp(co[N - 1].swept[0].value, "v39") && !strcmp(co[N - 1].swept[19].key, "label") &&
                !strcmp(co[N - 1].swept[19].value, "19") && !strcmp(cfg_get(co[N - 1].cfg, "cache"), "18") && str_starts(co[N - 1].label, "runs=v39;max_runs=1;seed=2;"));
  cfg_combos_free(co, n);
  free(path);
  strbuf_free(&file);
  strbuf_free(&text);

  /* a command line with N files, N overrides and N positional arguments */
  char *argv[4 * N];
  int argc = 0;
  for (int k = 0; k < N; k++) {
    argv[argc++] = "--config";
    argv[argc++] = "some.cfg";
    argv[argc++] = k % 2 ? "--runs=7" : "--jobs=3";
    argv[argc++] = "word";
  }
  struct cfg_cli cli;
  T_CHECK("a command line with 40 files, overrides and positional arguments",
          cfg_parse_cli(argc, argv, &cli, err) == 0 && cli.n_files == N && cli.n_overrides == N && cli.n_positional == N && !strcmp(cli.files[N - 1], "some.cfg") &&
              !strcmp(cli.overrides[N - 1].key, "runs") && !strcmp(cli.overrides[N - 1].value, "7") && !strcmp(cli.positional[N - 1], "word"));
  cfg_cli_free(&cli);

  /* N windows of every kind, N seeds, N nodes in every list */
  struct strbuf spike = {0}, partition = {0}, slow = {0}, speed = {0}, seeds = {0};
  for (int k = 0; k < N; k++) {
    strbuf_addf(&spike, "t0=%dms,delta=%dus,links=pairs:0-%d;", k, k + 1, k);
    strbuf_addf(&partition, "t1=%ds,groups=0-%d|%d-%d;", k + 1, k / 2, k / 2 + 1, N - 1);
    strbuf_addf(&slow, "party=%d,factor=%d;", k, k + 1);
    strbuf_addf(&speed, "%d=%d;", k, k + 2);
    strbuf_addf(&seeds, "%d,", 100 + k);
  }
  struct cfg *c = table("spike", spike.s, "partition", partition.s, "slow", slow.s, "cpu_speed", speed.s, "seeds", seeds.s, "faulty_set", "parties=0-39",
                        "withhold_set", "parties=39|0-19/20-38", NULL);
  struct scenario_params sp;
  T_CHECK("120 windows over 40 nodes", cfg_scenario(c, N, &sp, err) == 0 && sp.n_windows == 3 * N);
  if (sp.n_windows == 3 * N) {
    const struct scenario_window *w = sp.windows;
    T_CHECK("the last spike, partition and slow node",
            w[N - 1].kind == WIN_SPIKE && w[N - 1].from == 39 * SIM_NS_PER_MS && w[N - 1].delta == 40 * SIM_NS_PER_US && w[N - 1].n_pairs == 1 && w[N - 1].pairs[1] == 39 &&
                w[2 * N - 1].kind == WIN_PARTITION && w[2 * N - 1].to == 40 * SIM_NS_PER_S && w[2 * N - 1].group[19] == 0 && w[2 * N - 1].group[20] == 1 &&
                w[2 * N - 1].group[39] == 1 && w[3 * N - 1].kind == WIN_SLOW && w[3 * N - 1].node == 39 && w[3 * N - 1].factor == 40.0 && w[N].kind == WIN_PARTITION &&
                w[N].group[0] == 0 && w[N].group[1] == 1);
    T_CHECK("a speed factor for each of the 40 nodes", sp.cpu_speed && sp.cpu_speed[0] == 2.0 && sp.cpu_speed[39] == 41.0);
  }
  cfg_scenario_free(&sp);
  struct adversary_params ap;
  T_CHECK("node lists of 40 nodes", cfg_adversary(c, N, 13, &ap, err) == 0 && ap.n_faulty_set == N && ap.faulty_set[39] == 39 && ap.withhold_set.n_parties == N &&
                                        ap.withhold_set.parties[0] == 39 && ap.withhold_set.parties[1] == 0 && ap.withhold_set.parties[39] == 38);
  cfg_adversary_free(&ap);
  struct run_opts ro;
  T_CHECK("40 execution indices", cfg_run(c, &ro, err) == 0 && ro.n_seeds == N && ro.seeds[0] == 100 && ro.seeds[39] == 139);
  cfg_run_free(&ro);
  cfg_free(c);
  strbuf_free(&spike);
  strbuf_free(&partition);
  strbuf_free(&slow);
  strbuf_free(&speed);
  strbuf_free(&seeds);
}

/* ---- the master file of docs/architecture.md 3.1 ---- */

static const char master_file[] =
    "# ---- Runner (3.8) ----\n"
    "protocol_c  = extracted/das             # the protocol's extracted C package (3.2.3)\n"
    "lean_prefix = /opt/lean-4.35.0          # Lean runtime to link against: include/ and lib/\n"
    "runs        = 30\n"
    "seed        = 1\n"
    "until_ci    = 0.05\n"
    "max_runs    = 1000\n"
    "jobs        = 4\n"
    "t_max       = 120s\n"
    "e_max       = 200000000\n"
    "poll_period = 5ms                       # periodic poll of every live node (3.2.4, 3.7.2)\n"
    "out         = results/profile\n"
    "\n"
    "# ---- Profile (3.9) ----\n"
    "headline    = commit_last\n"
    "ci_metric   = commit_last\n"
    "\n"
    "# ---- Workload (3.5.1) ----\n"
    "workload    = one_shot\n"
    "f           = {1, 2, 3}                 # fault bound: 3f + 1 participants, quorums of 2f + 1, weak quorums of f + 1\n"
    "                                        # (3f + 1 <= 10 while quorums are enumerated, App. C)\n"
    "inputs      = distinct                  # one 512 B value per node\n"
    "input_size  = 512\n"
    "\n"
    "# ---- Network (3.4.1) ----\n"
    "delta       = 50ms                      # constant one-way propagation delay\n"
    "bw_up       = 100Mbit                   # one shared uplink and one shared downlink queue per node\n"
    "bw_down     = same\n"
    "packet_header = 66                      # Ethernet, IP and TCP header of a packet; waiting datagrams share a packet\n"
    "\n"
    "# ---- Size (3.4.2) ----\n"
    "header      = 5                         # type and length of a datagram\n"
    "\n"
    "# ---- Compute / Functionality servers (3.4.3, 3.4.4) ----\n"
    "cost            = table\n"
    "c_msg           = 40us                  # per handleMsg\n"
    "c_poll          = 20us                  # per poll cycle\n"
    "c_prim          = hash=0.5us;asks_eval=0.5us;asks_share=50us;asks_recon=50us\n"
    "asks_int_max    = 4294967296            # passed to the session (sim_session_new)\n"
    "asks_share_bytes = 64\n"
    "asks_deal_rounds = 3                    # sharing = 3 broadcast rounds (dealer, echo, ready)\n"
    "asks_recon_bytes = 64\n"
    "memory_cap      = 0\n"
    "\n"
    "# ---- Scenario (3.5.2) ----\n"
    "fifo_links  = false\n"
    "spike       =\n"
    "partition   =\n"
    "slow        =\n"
    "hold        =\n"
    "\n"
    "# ---- Adversary (3.3) ----\n"
    "byzantine    = none|crash|withhold|split_brain\n"
    "faulty_count = f\n"
    "crash_at     = 0\n"
    "withhold_set = random\n"
    "split        = random\n"
    "\n"
    "# ---- Observers (3.6) ----\n"
    "trace        = false\n"
    "trace_format = jsonl\n"
    "trace_split  = false\n";

/* Whether every builder accepts the table; the committee goes to *m. */
static bool builds_all(const struct cfg *c, struct cfg_committee *m) {
  char err[CFG_ERR] = "";
  bool ok = cfg_committee(c, m, err) == 0;
  for (int b = B_NETWORK; ok && b <= B_RUN; b++) {
    if (b == B_SCENARIO || b == B_ADVERSARY) continue;
    ok = build((enum builder)b, c, err) == 0;
  }
  if (ok) {
    struct scenario_params sp;
    struct adversary_params ap;
    ok = cfg_scenario(c, m->n, &sp, err) == 0 && sp.n_windows == 0;
    cfg_scenario_free(&sp);
    ok = ok && cfg_adversary(c, m->n, m->f, &ap, err) == 0 && ap.n_allowed == 4 && ap.count == ADV_COUNT_F;
    cfg_adversary_free(&ap);
  }
  if (!ok) printf("       %s\n", err);
  return ok;
}

static void test_master_file(void) {
  char err[CFG_ERR] = "";
  T_SECTION("the master file of the architecture document");
  char *path = tmp_file("profile.cfg", master_file);
  struct cfg *c = cfg_new();
  struct cfg_committee m = {0, 0, 0, 0};
  T_CHECK("it loads", cfg_load_file(c, path, err) == 0);
  T_CHECK("outside a sweep f is the first element of its list", !strcmp(cfg_get(c, "f"), "1") && !strcmp(cfg_get(c, "protocol_c"), "extracted/das") &&
                                                                    !strcmp(cfg_get(c, "lean_prefix"), "/opt/lean-4.35.0") && !strcmp(cfg_get(c, "jobs"), "4"));
  T_CHECK("every builder accepts it", builds_all(c, &m) && m.n == 4 && m.f == 1 && m.q == 3 && m.w == 2);
  cfg_free(c);

  struct cfg_combo *co = NULL;
  size_t n = 0;
  T_CHECK("as a sweep it is three scenarios", cfg_expand_sweep(path, NULL, 0, &co, &n, err) == 0 && n == 3);
  if (n == 3) {
    T_CHECK("labelled by f", !strcmp(co[0].label, "f=1") && !strcmp(co[1].label, "f=2") && !strcmp(co[2].label, "f=3"));
    T_CHECK("each in its own directory", !strcmp(cfg_get(co[0].cfg, "out"), "results/profile/f=1") && !strcmp(cfg_get(co[2].cfg, "out"), "results/profile/f=3"));
    struct cfg_committee m1 = {0, 0, 0, 0}, m2 = m1, m3 = m1;
    T_CHECK("every builder accepts every scenario", builds_all(co[0].cfg, &m1) && builds_all(co[1].cfg, &m2) && builds_all(co[2].cfg, &m3));
    T_CHECK("n = 4, 7, 10 with quorums 3, 5, 7 and weak quorums 2, 3, 4",
            m1.n == 4 && m1.f == 1 && m1.q == 3 && m1.w == 2 && m2.n == 7 && m2.f == 2 && m2.q == 5 && m2.w == 3 && m3.n == 10 && m3.f == 3 && m3.q == 7 && m3.w == 4);
  }
  cfg_combos_free(co, n);
  free(path);
}

int main(void) {
  snprintf(tmp_dir, sizeof tmp_dir, "%s", t_temp_dir("simc-config"));
  test_registry();
  test_table();
  test_files();
  test_sweep_values();
  test_expand();
  test_cli();
  test_save_load();
  test_committee();
  test_defaults();
  test_models();
  test_scenario();
  test_adversary();
  test_run();
  test_many();
  test_master_file();
  tmp_cleanup();
  return T_DONE();
}
