/* The protocol layer as a whole, without a Lean toolchain: a C package goes through the package
 * builder, the glue and the driver, and comes out as the PROTOCOL signature.
 *
 * The toolchain is a mock (testdata/mock_lean): the header declares the part of lean.h the glue
 * uses, and its runtime counts every object and checks every access. The package is a probe
 * (testdata/mock_package/Probe.c): seventeen `sim_*` functions written by hand with the calling
 * convention of compiled Lean code, which send every argument they receive back out. This gives
 * what the tests on real Lean code cannot give:
 *
 *   - the build paths of the package builder (objects, cache, link, compiler and linker errors);
 *   - the start-up sequence, call by call;
 *   - every value crossing the interface, compared byte by byte in both directions;
 *   - an exact audit of the reference counting of lean_glue.c: after the test no object is alive and
 *     no released object was ever touched.
 *
 * Run from the repository root (`make test-protocol_layer`); needs only a C compiler. The same
 * path on a real extracted package is tested by export_module/test_export_module.c. */
#include <dlfcn.h>
#include <sys/wait.h>

#include "common/hash.h"
#include "common/test_util.h"
#include "common/util.h"
#include "protocol_layer/driver/driver.h"
#include "protocol_layer/package/package.h"

static const char *base;     /* temporary directory */
static const char *testdata; /* src/protocol_layer/testdata */

/* The files under a directory with their sizes and modification times, one per line (malloc'ed). */
static char *tree_listing(const char *dir) {
  char *cmd = xasprintf("cd '%s' && find . -type f -printf '%%p %%s %%T@\\n' | sort", dir);
  FILE *f = popen(cmd, "r");
  free(cmd);
  if (!f) return NULL;
  struct strbuf b = {0};
  strbuf_addn(&b, "", 0);
  char line[2048];
  while (fgets(line, sizeof line, f)) strbuf_add(&b, line);
  pclose(f);
  return b.s;
}

static int sh(const char *fmt, ...) __attribute__((format(printf, 1, 2)));
static int sh(const char *fmt, ...) {
  char cmd[4096], full[4400];
  va_list ap;
  va_start(ap, fmt);
  vsnprintf(cmd, sizeof cmd, fmt, ap);
  va_end(ap);
  snprintf(full, sizeof full, "{ %s ; } > '%s/sh.out' 2>&1", cmd, base);
  int status = system(full);
  int rc = WIFEXITED(status) ? WEXITSTATUS(status) : 1000;
  if (rc != 0) {
    char *out = xasprintf("%s/sh.out", base), *text = file_read(out, NULL);
    printf("    command failed (%d): %s\n%s\n", rc, cmd, text ? text : "");
    free(out);
    free(text);
  }
  return rc;
}

/* ---- the mock toolchain directory: include/lean/{lean.h,version.h}, lib/lean/lib*.so ---- */

static char *install_toolchain(void) {
  char *prefix = path_join(base, "mock-lean");
  char *inc = path_join(prefix, "include/lean"), *lib = path_join(prefix, "lib/lean");
  mkdir_p(inc);
  mkdir_p(lib);
  int rc = sh("cp '%s/mock_lean/include/lean/lean.h' '%s/mock_lean/include/lean/version.h' '%s/'", testdata, testdata, inc);
  rc |= sh("cc -shared -fPIC -O1 -Wall -Wextra -I '%s/include' -o '%s/libleanshared.so' '%s/mock_lean/runtime.c'", prefix, lib, testdata);
  rc |= sh("cc -shared -fPIC -x c /dev/null -o '%s/libLake_shared.so'", lib);
  free(inc);
  free(lib);
  if (rc != 0) {
    free(prefix);
    return NULL;
  }
  return prefix;
}

/* ---- probe packages ---- */

static char *replace_all(const char *text, const char *from, const char *to) {
  struct strbuf b = {0};
  size_t flen = strlen(from);
  for (const char *p = text;;) {
    const char *hit = strstr(p, from);
    if (!hit) {
      strbuf_add(&b, p);
      break;
    }
    strbuf_addn(&b, p, (size_t)(hit - p));
    strbuf_add(&b, to);
    p = hit + flen;
  }
  return b.s ? b.s : xstrdup("");
}

/* A package of two modules: the root module mock/Probe.c with the given text, and a module of
 * another Lake package, dep/Dep.c. */
static char *make_package(const char *name, const char *probe_text) {
  char *dir = path_join(base, name);
  char *d1 = path_join(dir, "c/mock"), *d2 = path_join(dir, "c/dep");
  mkdir_p(d1);
  mkdir_p(d2);
  char *f1 = path_join(dir, "c/mock/Probe.c"), *f2 = path_join(dir, "c/dep/Dep.c");
  const char *dep_text = "/* a module of a dependency package */\nint mock_dep_module_initialized;\n";
  file_write(f1, probe_text);
  file_write(f2, dep_text);
  char h1[65], h2[65];
  sha256_file_hex(f1, h1);
  sha256_file_hex(f2, h2);
  struct strbuf m = {0};
  strbuf_add(&m, "{\n \"format\": 1,\n \"closed\": true,\n \"missing_modules\": [],\n");
  strbuf_add(&m, " \"root_module\": \"Probe\",\n \"root_package\": \"mock\",\n \"root_initializer\": \"initialize_mock_Probe\",\n");
  strbuf_add(&m, " \"toolchain\": {\"lean_version\": \"Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit mock, Release)\"},\n");
  strbuf_add(&m, " \"submission\": {\"name\": \"Probe\"},\n \"entry_points\": [");
  for (int k = 0; k < PACKAGE_ENTRY_POINTS; k++)
    strbuf_addf(&m, "%s{\"module\": \"Probe\", \"symbol\": \"%s\"}", k ? ", " : "", package_entry_points[k]);
  strbuf_add(&m, "],\n \"files\": [");
  strbuf_addf(&m, "{\"module\": \"Probe\", \"package\": \"mock\", \"file\": \"c/mock/Probe.c\", \"bytes\": %zu, \"sha256\": \"%s\"},",
              strlen(probe_text), h1);
  strbuf_addf(&m, "{\"module\": \"Dep\", \"package\": \"dep\", \"file\": \"c/dep/Dep.c\", \"bytes\": %zu, \"sha256\": \"%s\"}",
              strlen(dep_text), h2);
  strbuf_add(&m, "]\n}\n");
  char *mp = path_join(dir, "MANIFEST.json");
  file_write(mp, m.s);
  strbuf_free(&m);
  free(mp);
  free(f1);
  free(f2);
  free(d1);
  free(d2);
  return dir;
}

/* ---- the audit interface of the mock runtime ---- */

static int64_t (*mock_live)(void);
static int64_t (*mock_allocs)(void);
static int64_t (*mock_errors)(void);
static const char *(*mock_log)(void);

/* What the mock runtime had been asked to do when the library called the hook of its start-up. */
static char at_hook[200];
static void note_start(void) { snprintf(at_hook, sizeof at_hook, "%s", mock_log()); }

static bool open_audit(const char *prefix) {
  char *path = xasprintf("%s/lib/lean/libleanshared.so", prefix);
  void *h = dlopen(path, RTLD_NOW | RTLD_GLOBAL); /* the instance the protocol library is linked against */
  free(path);
  if (!h) return false;
  void *p;
#define AUDIT(var, sym)           \
  p = dlsym(h, sym);              \
  if (!p) return false;           \
  memcpy(&var, &p, sizeof p)
  AUDIT(mock_live, "mock_lean_live");
  AUDIT(mock_allocs, "mock_lean_allocs");
  AUDIT(mock_errors, "mock_lean_errors");
  AUDIT(mock_log, "mock_lean_log");
#undef AUDIT
  return true;
}

/* ---- helpers on step results ---- */

static bool is(struct bytes b, const void *want, size_t len) { return b.len == len && (len == 0 || memcmp(b.ptr, want, len) == 0); }
static bool is_str(struct bytes b, const char *want) { return is(b, want, strlen(want)); }
#define B(s) bytes_of((s), strlen(s))

/* Handler `call` followed by one poll cycle, as the node runtime runs a step. */
#define STEP(p, i, rand, call)                    \
  do {                                            \
    struct step_result h_ = (call);               \
    handler_calls = h_.abi_calls;                 \
    step_result_free(&h_);                        \
    step_result_free(&r);                         \
    r = (p).poll((p).self, (i), (rand));          \
  } while (0)

int main(void) {
  base = t_temp_dir("simc-protocol-layer");
  testdata = getenv("SIM_TESTDATA");
  if (!testdata || !*testdata) testdata = "src/protocol_layer/testdata";
  char err[600];
  struct package_info info, info2;

  T_SECTION("protocol layer: a mock toolchain directory");
  char *prefix = install_toolchain();
  T_CHECK("the mock runtime compiles into lib/lean/libleanshared.so", prefix != NULL);
  if (!prefix) return T_DONE();
  char *probe_path = path_join(testdata, "mock_package/Probe.c");
  char *probe = file_read(probe_path, NULL);
  T_CHECK("the probe package's source is found", probe != NULL);
  if (!probe) return T_DONE();
  char *cache = path_join(base, "cache");

  T_SECTION("protocol layer: package -> protocol library");
  char *pkg = make_package("probe", probe);
  struct package_opts o = {.dir = pkg, .lean_prefix = prefix, .cache = cache, .jobs = 2, .quiet = true};
  int rc = package_build(&o, &info, err, sizeof err);
  if (rc != 0) printf("    %s\n", err);
  T_CHECK_INT("the package builds", rc, 0);
  if (rc != 0) return T_DONE();
  T_CHECK("two modules and the glue are compiled, nothing comes from the cache", info.n_files == 2 && info.compiled == 3 && info.cached == 0 && info.linked);
  T_CHECK("the library exists under the cache directory", file_exists(info.library) && str_starts(info.library, cache) && str_ends(info.library, "/libprotocol.so"));
  T_CHECK_STR("the root initializer is the manifest's", info.root_initializer, "initialize_mock_Probe");
  T_CHECK_STR("the toolchain used is reported", info.lean_prefix, prefix);
  rc = package_build(&o, &info2, err, sizeof err);
  T_CHECK("a second build compiles and links nothing", rc == 0 && info2.compiled == 0 && info2.cached == 2 && !info2.linked && !strcmp(info2.library, info.library));
  package_info_free(&info2);
  /* ... and writes nothing: the cache of a finished build can be made read-only */
  char *before = tree_listing(cache);
  T_CHECK_INT("the cache is made read-only", sh("chmod -R a-w '%s'", cache), 0);
  rc = package_build(&o, &info2, err, sizeof err);
  if (rc != 0) printf("    %s\n", err);
  T_CHECK("the library is found in a cache that cannot be written", rc == 0 && info2.compiled == 0 && !info2.linked && !strcmp(info2.library, info.library));
  if (rc == 0) package_info_free(&info2);
  sh("chmod -R u+w '%s'", cache);
  char *after = tree_listing(cache);
  T_CHECK("no file of the cache was added or changed by it", before && after && !strcmp(before, after));
  free(before);
  free(after);

  /* another package with the same dependency module: only its own module is compiled */
  char *variant_text = xasprintf("%s\n/* another protocol */\n", probe);
  char *pkg_b = make_package("probe-b", variant_text);
  struct package_opts ob = o;
  ob.dir = pkg_b;
  rc = package_build(&ob, &info2, err, sizeof err);
  T_CHECK("a second protocol shares the dependency's object and the glue's", rc == 0 && info2.compiled == 1 && info2.cached == 1 && info2.linked);
  T_CHECK("and gets a library of its own", rc == 0 && strcmp(info2.library, info.library) != 0 && file_exists(info2.library));
  if (rc == 0) package_info_free(&info2);
  free(variant_text);
  free(pkg_b);

  /* a module that does not compile */
  char *broken_text = xasprintf("%s\nthis is not C;\n", probe);
  char *pkg_c = make_package("probe-broken", broken_text);
  struct package_opts oc = o;
  oc.dir = pkg_c;
  err[0] = 0;
  rc = package_build(&oc, &info2, err, sizeof err);
  T_CHECK("a compiler error is reported with the place of the compiler's output", rc == -1 && strstr(err, "failed for") != NULL && strstr(err, "build.log") != NULL);
  char *log_path = path_join(cache, "build.log"), *log = file_read(log_path, NULL);
  T_CHECK("the compiler's output is in build.log", log != NULL && strstr(log, "Probe.c") != NULL && strstr(log, "error") != NULL);
  free(log);
  free(log_path);
  free(broken_text);
  free(pkg_c);

  /* a package whose code lacks a function the manifest promises: the link refuses undefined symbols */
  char *undefined_text = replace_all(probe, "sim_mark_returned", "sim_mark_returned_renamed");
  char *pkg_d = make_package("probe-undefined", undefined_text);
  struct package_opts od = o;
  od.dir = pkg_d;
  err[0] = 0;
  rc = package_build(&od, &info2, err, sizeof err);
  T_CHECK("a missing entry point is a link error, not a library that fails later", rc == -1 && strstr(err, "libprotocol.so") != NULL);
  free(undefined_text);
  free(pkg_d);

  T_SECTION("protocol layer: start-up of a protocol library");
  T_CHECK("the mock runtime's audit interface is reachable", open_audit(prefix));
  if (!mock_live) return T_DONE();
  /* a root initializer that fails, in a child process: a library is started once per process */
  fflush(stdout);
  pid_t pid = fork();
  if (pid == 0) {
    setenv("MOCK_PROBE_INIT_FAILS", "1", 1);
    char cerr[300] = "";
    FILE *quiet = freopen("/dev/null", "w", stderr);
    (void)quiet;
    struct protocol_lib *l = protocol_lib_open(info.library, cerr, sizeof cerr);
    _exit(l == NULL && strstr(cerr, "start-up") && strstr(cerr, "the root initializer initialize_mock_Probe failed") ? 0 : 1);
  }
  int status = 0;
  waitpid(pid, &status, 0);
  T_CHECK("a failing root initializer is an error with a message", WIFEXITED(status) && WEXITSTATUS(status) == 0);

  T_CHECK_STR("nothing of the runtime ran before the library is opened", mock_log(), "");
  struct protocol_lib *lib = protocol_lib_open_hooked(info.library, note_start, err, sizeof err);
  if (!lib) printf("    %s\n", err);
  T_CHECK("the library loads", lib != NULL);
  if (!lib) return T_DONE();
  T_CHECK_STR("start-up sequence of a Lean executable, in order, the runtime first", mock_log(),
              "setup_args,initialize,exit_on_panic,root_initializer(builtin),end_initialization,task_manager");
  T_CHECK_STR("the hook of the caller runs when the runtime is up and nothing of the package has run", at_hook, "setup_args,initialize");
  T_CHECK("the library describes itself", strstr(protocol_lib_describe(lib), "initialize_mock_Probe") != NULL && strstr(protocol_lib_describe(lib), "4.35.0") != NULL);
  int64_t after_init = mock_live();
  T_CHECK_INT("the result of the initializer is released", after_init, 0);
  struct protocol_lib *again = protocol_lib_open(info.library, err, sizeof err);
  T_CHECK("opening the library again does not start the runtime twice",
          again != NULL && !strcmp(mock_log(), "setup_args,initialize,exit_on_panic,root_initializer(builtin),end_initialization,task_manager"));
  protocol_lib_close(again);

  T_SECTION("protocol layer: every handler through package, glue and driver");
  struct protocol_session *s = protocol_session_new(lib, 4, 3, 2, 0x0123456789abcdefULL);
  struct driver_opts dopts = {0, 0};
  struct protocol p = driver_create(s, &dopts);
  for (sim_node i = 0; i < 4; i++) p.node_init(p.self, i);
  T_CHECK_INT("four node states are alive", protocol_lib_live_states(lib), 4);
  struct step_result r;
  step_result_init(&r);
  int handler_calls = 0;

  /* nodeInit and the session: n, q, w and asks_int_max as the session holds them */
  step_result_free(&r);
  r = p.poll(p.self, 0, 2);
  static const uint8_t hello[12] = {'S', 4, 3, 2, 0xef, 0xcd, 0xab, 0x89, 0x67, 0x45, 0x23, 0x01};
  T_CHECK("sim_session_new and sim_node_init: the session's four numbers", r.n_payloads == 1 && is(r.payloads[0].data, hello, 12));
  T_CHECK("a poll cycle is eight calls; nothing is requested, nothing committed",
          r.abi_calls == 8 && !r.committed && r.reqs.n_activate + r.reqs.n_deal + r.reqs.n_reconstruct + r.reqs.n_call_eval + r.reqs.n_crh == 0 && !r.failed);

  /* propose: the value, and the two deal requests */
  STEP(p, 0, 4, p.propose(p.self, 0, B("abc")));
  T_CHECK("sim_propose and sim_send: the value comes back as a payload", handler_calls == 1 && r.n_payloads == 1 && is_str(r.payloads[0].data, "Pabc"));
  T_CHECK("sim_asks_activate: a deal (UInt64 dealer, tag)", r.reqs.n_activate == 1 && r.reqs.activate[0].dealer == 0 && is_str(r.reqs.activate[0].tag, "tag-0"));
  T_CHECK("sim_asks_deal: a tag", r.reqs.n_deal == 1 && is_str(r.reqs.deal_tags[0], "tag-0"));
  T_CHECK("the requests are counted for the compute model", r.prims.n[PRIM_ASKS_ACTIVATE] == 1 && r.prims.n[PRIM_ASKS_SHARE] == 1 && r.prims.n[PRIM_HASH] == 0);
  step_result_free(&r);
  r = p.poll(p.self, 0, 4);
  T_CHECK("the requests are made once", r.n_payloads == 0 && r.reqs.n_activate == 0 && r.reqs.n_deal == 0);

  /* addValidVote and localStep: order of the payloads of one step */
  STEP(p, 1, 7, p.add_valid_vote(p.self, 1, B("vote")));
  static const uint8_t rand7[9] = {'R', 7, 0, 0, 0, 0, 0, 0, 0};
  T_CHECK("sim_add_valid_vote, and sim_local_step with its random number, in the order they ran",
          r.n_payloads == 3 && r.payloads[0].data.len == 12 && r.payloads[0].data.ptr[0] == 'S' && is_str(r.payloads[1].data, "Vvote") &&
              is(r.payloads[2].data, rand7, 9));
  STEP(p, 1, 0xfedcba9876543211ULL, p.add_valid_vote(p.self, 1, B("")));
  static const uint8_t rand64[9] = {'R', 0x11, 0x32, 0x54, 0x76, 0x98, 0xba, 0xdc, 0xfe};
  T_CHECK("an empty value, and all 64 bits of the random number", r.n_payloads == 2 && is_str(r.payloads[0].data, "V") && is(r.payloads[1].data, rand64, 9));

  /* handleMsg: sender and payload */
  STEP(p, 2, 0, p.deliver(p.self, 2, 3, B("hello!")));
  T_CHECK("sim_handle_msg and sim_crh_call_eval: sender and payload", r.reqs.n_crh == 1 && is(r.reqs.crh_eval[0], "\x03hello!", 7) && r.prims.n[PRIM_HASH] == 1);
  uint8_t binary[256];
  for (int i = 0; i < 256; i++) binary[i] = (uint8_t)i;
  STEP(p, 2, 0, p.deliver(p.self, 2, 1, bytes_of(binary, 256)));
  T_CHECK("a payload of all byte values", r.reqs.n_crh == 1 && r.reqs.crh_eval[0].len == 257 && r.reqs.crh_eval[0].ptr[0] == 1 &&
                                             memcmp(r.reqs.crh_eval[0].ptr + 1, binary, 256) == 0);

  /* deal callbacks: lists of deals and of evaluations, in order */
  struct deal_id d1 = {1, B("T")}, d0 = {0, B("")};
  struct step_result h = p.asks_deliv_deal(p.self, 2, d1);
  step_result_free(&h);
  STEP(p, 2, 0, p.asks_deliv_deal(p.self, 2, d0));
  T_CHECK("sim_asks_deliv_deal and sim_asks_reconstruct: two deals in order",
          r.reqs.n_reconstruct == 2 && r.reqs.reconstruct[0].dealer == 1 && is_str(r.reqs.reconstruct[0].tag, "T") &&
              r.reqs.reconstruct[1].dealer == 0 && r.reqs.reconstruct[1].tag.len == 0);
  T_CHECK("sim_asks_call_eval: ((dealer, tag), data)", r.reqs.n_call_eval == 2 && r.reqs.call_eval[0].deal.dealer == 1 && is_str(r.reqs.call_eval[0].deal.tag, "T") &&
                                                           is_str(r.reqs.call_eval[0].data, "data") && r.reqs.call_eval[1].deal.dealer == 0 &&
                                                           r.reqs.call_eval[1].deal.tag.len == 0 && is_str(r.reqs.call_eval[1].data, "data"));
  T_CHECK("counted as two reconstructions and two evaluations", r.prims.n[PRIM_ASKS_RECON] == 2 && r.prims.n[PRIM_ASKS_EVAL] == 2);
  struct deal_id big = {0xffffffffffffffffULL, B("max")};
  STEP(p, 2, 0, p.asks_deliv_deal(p.self, 2, big));
  T_CHECK("a dealer id of 64 bits", r.reqs.n_reconstruct == 1 && r.reqs.reconstruct[0].dealer == 0xffffffffffffffffULL);

  /* evaluation and digest callbacks, tryReturn, markReturned */
  struct eval_id e = {{1, B("T")}, B("xy")};
  STEP(p, 2, 0, p.asks_deliv_eval(p.self, 2, e, 0x1122334455667788ULL));
  T_CHECK("sim_try_return: none while the digest is missing", !r.committed && r.abi_calls == 8);
  uint8_t digest[32];
  for (int i = 0; i < 32; i++) digest[i] = (uint8_t)(0xa0 + i);
  STEP(p, 2, 0, p.crh_deliv_eval(p.self, 2, B("str"), digest));
  uint8_t want[4 + 8 + 3 + 32] = {1, 'T', 'x', 'y', 0x88, 0x77, 0x66, 0x55, 0x44, 0x33, 0x22, 0x11, 's', 't', 'r'};
  memcpy(want + 15, digest, 32);
  T_CHECK("sim_asks_deliv_eval, sim_crh_deliv_eval, sim_try_return: some value", r.committed && is(r.value, want, sizeof want));
  T_CHECK("the commit adds sim_mark_returned to the cycle", r.abi_calls == 9);
  step_result_free(&r);
  r = p.poll(p.self, 2, 1);
  T_CHECK("after the return: no payload, and tryReturn is not asked again", r.n_payloads == 0 && !r.committed && r.abi_calls == 7);

  /* the same path for a node with an input */
  struct eval_id e0 = {{0, B("tag-0")}, B("data")};
  h = p.asks_deliv_eval(p.self, 0, e0, 5);
  step_result_free(&h);
  STEP(p, 0, 0, p.crh_deliv_eval(p.self, 0, B(""), digest));
  T_CHECK("a node with an input returns it in front", r.committed && r.value.len == 3 + 1 + 5 + 4 + 8 + 0 + 32 && memcmp(r.value.ptr, "abc\0tag-0data\5", 14) == 0 &&
                                                         memcmp(r.value.ptr + r.value.len - 32, digest, 32) == 0);

  /* large values */
  size_t big_len = 300000;
  uint8_t *blob = xmalloc(big_len);
  for (size_t i = 0; i < big_len; i++) blob[i] = (uint8_t)(i * 7 + 3);
  STEP(p, 3, 0, p.propose(p.self, 3, bytes_of(blob, big_len)));
  T_CHECK("a value of 300000 bytes", r.n_payloads == 2 && r.payloads[1].data.len == big_len + 1 && r.payloads[1].data.ptr[0] == 'P' &&
                                         memcmp(r.payloads[1].data.ptr + 1, blob, big_len) == 0);

  /* the driver's limit on real glue results */
  struct driver_opts limited = {0, 16};
  struct protocol p2 = driver_create(s, &limited);
  p2.node_init(p2.self, 0);
  T_CHECK_INT("a second driver on the same session has its own states", protocol_lib_live_states(lib), 5);
  STEP(p2, 0, 0, p2.propose(p2.self, 0, bytes_of(blob, 16)));
  T_CHECK("max_payload: a payload one byte too long fails the step", r.failed && strstr(r.fail_reason, "max_payload") != NULL && r.n_payloads == 1);
  free(blob);

  T_SECTION("protocol layer: reference-count audit");
  int64_t live_before = mock_live();
  T_CHECK("objects are alive while nodes exist", live_before > 5);
  /* many cycles on the same states do not accumulate objects */
  for (int k = 0; k < 2000; k++) {
    sim_node i = (sim_node)(k % 4);
    struct step_result a = p.deliver(p.self, i, (sim_node)((k + 1) % 4), B("again"));
    struct step_result b = p.poll(p.self, i, (uint64_t)k);
    step_result_free(&a);
    step_result_free(&b);
  }
  T_CHECK_INT("2000 more steps leave the number of live objects unchanged", mock_live(), live_before);
  p.node_drop(p.self, 1);
  T_CHECK("dropping a node releases its state", protocol_lib_live_states(lib) == 4 && mock_live() < live_before);
  step_result_free(&r);
  r = p.poll(p.self, 1, 1);
  T_CHECK("a dropped node does nothing", r.abi_calls == 0 && r.n_payloads == 0);
  step_result_free(&r);
  p2.destroy(p2.self);
  p.destroy(p.self);
  T_CHECK_INT("destroying the drivers releases every state", protocol_lib_live_states(lib), 0);
  T_CHECK_INT("only the session is left", mock_live(), 2);
  protocol_session_free(s);
  T_CHECK_INT("after the session is freed no object is alive", mock_live(), 0);
  T_CHECK_INT("no released object was used or released again, no shape was wrong", mock_errors(), 0);
  T_CHECK("the audit counted the objects of the test", mock_allocs() > 10000);
  protocol_lib_close(lib);

  package_info_free(&info);
  free(pkg);
  free(probe);
  free(probe_path);
  free(cache);
  free(prefix);
  return T_DONE();
}
