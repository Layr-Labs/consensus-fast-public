#include "protocol_layer/package/package.h"

#include <ctype.h>
#include <errno.h>
#include <fcntl.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>

#include "common/hash.h"
#include "common/util.h"
#include "protocol_layer/package/json.h"

const char *const package_entry_points[PACKAGE_ENTRY_POINTS] = {
    "sim_session_new",   "sim_node_init",       "sim_add_valid_vote",   "sim_propose",        "sim_handle_msg",    "sim_local_step",
    "sim_send",          "sim_asks_activate",   "sim_asks_deal",        "sim_asks_reconstruct", "sim_asks_call_eval", "sim_crh_call_eval",
    "sim_asks_deliv_deal", "sim_asks_deliv_eval", "sim_crh_deliv_eval", "sim_try_return",     "sim_mark_returned"};

/* The sources of the glue, embedded at build time (see the Makefile rule for glue_embed.c): the
 * simulator binary carries them, so a package can be built wherever the binary is. */
extern const unsigned char glue_embed_lean_glue_c[], glue_embed_glue_h[], glue_embed_sim_abi_h[];
extern const unsigned long glue_embed_lean_glue_c_len, glue_embed_glue_h_len, glue_embed_sim_abi_h_len;

/* Compiler flags. The modules of the root package (the protocol and the export module) are what a
 * simulation executes; the dependency modules are mostly initialisers. */
#define FLAGS_COMMON "-std=gnu11 -fPIC -DNDEBUG -ffp-contract=off -fvisibility=hidden"
#define FLAGS_ROOT FLAGS_COMMON " -O2"
#define FLAGS_DEP FLAGS_COMMON " -O1"
#define FLAGS_GLUE "-std=gnu11 -fPIC -DNDEBUG -O2"
#define FLAGS_LINK "-shared -Wl,-z,defs -lleanshared -lLake_shared -lm"

/* Memoized functions (option `memoize`). A Lean definition with one argument and no state is a pure
 * function, and the compiler may leave a call to it wherever its value is used: a committee that a
 * protocol takes as a type-class instance is rebuilt at every quorum test. For every listed symbol the
 * library gets a wrapper (linked with --wrap) that calls the function once per argument and keeps the
 * result. Only a small natural number is cached, which is what the committee constructors take; any
 * other argument goes to the function itself. The result is marked persistent, so the reference
 * counts of its users leave it alone. The values a protocol computes are the same with and without
 * this option; only the host time differs. The list comes from the operator, never from the package. */
static const char MEMO_HEAD[] =
    "#include <lean/lean.h>\n#include <stdatomic.h>\n"
    "#define MEMO(S) \\\n"
    "  lean_object *__real_##S(lean_object *); \\\n"
    "  lean_object *__wrap_##S(lean_object *a) { \\\n"
    "    static _Atomic(lean_object *) cache[64]; \\\n"
    "    if (lean_is_scalar(a) && lean_unbox(a) < 64) { \\\n"
    "      size_t k = lean_unbox(a); \\\n"
    "      lean_object *v = atomic_load(&cache[k]); \\\n"
    "      if (!v) { v = __real_##S(a); lean_mark_persistent(v); atomic_store(&cache[k], v); } \\\n"
    "      return v; \\\n"
    "    } \\\n"
    "    return __real_##S(a); \\\n"
    "  }\n";

/* Writes a message into the caller's error buffer and returns -1. */
static int errf(char *err, size_t errlen, const char *fmt, ...) __attribute__((format(printf, 3, 4)));
static int errf(char *err, size_t errlen, const char *fmt, ...) {
  va_list ap;
  va_start(ap, fmt);
  if (err && errlen) vsnprintf(err, errlen, fmt, ap);
  va_end(ap);
  return -1;
}
#define ERR(...) errf(err, errlen, __VA_ARGS__)

struct pfile {
  const char *rel;     /* path inside the package, from the manifest */
  const char *sha;     /* manifest hash */
  bool root;           /* module of the root package */
  char key[65];        /* cache key of its object */
  char *src, *obj;     /* absolute-ish paths */
};

void package_info_free(struct package_info *info) {
  free(info->root_module);
  free(info->root_initializer);
  free(info->lean_version);
  free(info->submission);
  free(info->lean_prefix);
  free(info->library);
  memset(info, 0, sizeof *info);
}

/* First line of the output of a command, trimmed (malloc'ed), or NULL. */
static char *first_line(const char *cmd) {
  FILE *p = popen(cmd, "r");
  if (!p) return NULL;
  char buf[1024];
  char *line = fgets(buf, sizeof buf, p) ? xstrdup(str_trim(buf)) : NULL;
  while (fgets(buf, sizeof buf, p)) {
  }
  int rc = pclose(p);
  if (rc != 0 || (line && !*line)) {
    free(line);
    return NULL;
  }
  return line;
}

char *package_find_lean_prefix(const char *given) {
  if (given && *given) return xstrdup(given);
  const char *env = getenv("LEAN_PREFIX");
  if (env && *env) return xstrdup(env);
  return first_line("lean --print-prefix 2>/dev/null");
}

/* The version of the toolchain's runtime, from its headers ("4.35.0"); malloc'ed or NULL. */
static char *toolchain_version(const char *prefix) {
  char *path = xasprintf("%s/include/lean/version.h", prefix);
  char *text = file_read(path, NULL);
  free(path);
  if (!text) return NULL;
  char *v = NULL;
  const char *at = strstr(text, "LEAN_VERSION_STRING");
  if (at) {
    const char *q1 = strchr(at, '"');
    const char *q2 = q1 ? strchr(q1 + 1, '"') : NULL;
    if (q2) {
      v = xmalloc((size_t)(q2 - q1));
      memcpy(v, q1 + 1, (size_t)(q2 - q1 - 1));
      v[q2 - q1 - 1] = 0;
    }
  }
  free(text);
  return v;
}

/* Steps 1 and 2. On success *manifest is the parsed manifest (to free) and *files the file table. */
static int verify(const char *dir, const char *lean_prefix, struct package_info *info, struct json **manifest,
                  struct pfile **files, char *err, size_t errlen) {
  memset(info, 0, sizeof *info);
  *manifest = NULL;
  *files = NULL;
  char *mpath = path_join(dir, "MANIFEST.json");
  char *text = file_read(mpath, NULL);
  if (!text) {
    ERR("%s: cannot read the manifest (is this an extracted C package? see extraction/README.md)", mpath);
    free(mpath);
    return -1;
  }
  char jerr[160];
  struct json *m = json_parse(text, jerr, sizeof jerr);
  free(text);
  if (!m) {
    ERR("%s: %s", mpath, jerr);
    free(mpath);
    return -1;
  }
  free(mpath);
  int rc = -1;
  if (json_num(json_get(m, "format"), 0) != 1) {
    ERR("%s: unknown manifest format", dir);
    goto out;
  }
  if (!json_bool(json_get(m, "closed"), false)) {
    ERR("%s: the package is not closed (%zu modules have no C file); extract it again without --allow-missing", dir,
        json_len(json_get(m, "missing_modules")));
    goto out;
  }
  const char *root_init = json_str(json_get(m, "root_initializer"));
  const char *root_pkg = json_str(json_get(m, "root_package"));
  const char *version = json_str(json_get(json_get(m, "toolchain"), "lean_version"));
  if (!root_init || !*root_init || !root_pkg || !version) {
    ERR("%s: the manifest lacks root_initializer, root_package or toolchain.lean_version", dir);
    goto out;
  }
  /* the root initializer becomes part of a compiler command line: it must be a C identifier */
  for (const char *c = root_init; *c; c++)
    if (!((*c >= 'a' && *c <= 'z') || (*c >= 'A' && *c <= 'Z') || (*c >= '0' && *c <= '9') || *c == '_')) {
      ERR("%s: root_initializer \"%s\" is not a C identifier", dir, root_init);
      goto out;
    }
  const struct json *eps = json_get(m, "entry_points");
  for (int k = 0; k < PACKAGE_ENTRY_POINTS; k++) {
    bool found = false;
    for (size_t i = 0; i < json_len(eps) && !found; i++) {
      const char *sym = json_str(json_get(json_at(eps, i), "symbol"));
      found = sym && !strcmp(sym, package_entry_points[k]);
    }
    if (!found) {
      ERR("%s: the package has no entry point %s; extract it with the export module as root "
          "(extract_c.py --root Contest.Adapter)",
          dir, package_entry_points[k]);
      goto out;
    }
  }
  if (lean_prefix) {
    char *tv = toolchain_version(lean_prefix);
    if (!tv) {
      ERR("%s is not a Lean toolchain directory (no include/lean/version.h)", lean_prefix);
      goto out;
    }
    char *needle = xasprintf("version %s,", tv);
    bool same = strstr(version, needle) != NULL;
    free(needle);
    if (!same) {
      ERR("%s was extracted with \"%s\" but the runtime in %s is Lean %s", dir, version, lean_prefix, tv);
      free(tv);
      goto out;
    }
    free(tv);
  }
  const struct json *fl = json_get(m, "files");
  size_t n = json_len(fl);
  if (n == 0) {
    ERR("%s: the manifest lists no file", dir);
    goto out;
  }
  struct pfile *pf = xcalloc(n, sizeof *pf);
  *files = pf;
  int64_t total = 0;
  for (size_t i = 0; i < n; i++) {
    const struct json *e = json_at(fl, i);
    const char *rel = json_str(json_get(e, "file")), *sha = json_str(json_get(e, "sha256")), *pkg = json_str(json_get(e, "package"));
    if (!rel || !sha || strlen(sha) != 64 || rel[0] == '/' || strstr(rel, "..")) {
      ERR("%s: malformed file entry %zu in the manifest", dir, i);
      goto out;
    }
    pf[i].rel = rel;
    pf[i].sha = sha;
    pf[i].root = pkg && !strcmp(pkg, root_pkg);
    pf[i].src = path_join(dir, rel);
    char got[65];
    if (sha256_file_hex(pf[i].src, got) != 0) {
      ERR("%s: cannot read %s, which the manifest lists", dir, rel);
      goto out;
    }
    if (strcmp(got, sha) != 0) {
      ERR("%s: %s does not match its hash in the manifest: a package is the compiler's output and is never edited; "
          "extract it again",
          dir, rel);
      goto out;
    }
    total += (int64_t)json_num(json_get(e, "bytes"), 0);
  }
  info->root_module = xstrdup(json_str(json_get(m, "root_module")) ? json_str(json_get(m, "root_module")) : "");
  info->root_initializer = xstrdup(root_init);
  info->lean_version = xstrdup(version);
  const char *sub = json_str(json_get(json_get(m, "submission"), "name"));
  info->submission = xstrdup(sub ? sub : "");
  info->n_files = n;
  info->total_bytes = total;
  rc = 0;
out:
  if (rc != 0) {
    if (*files) {
      for (size_t i = 0; i < json_len(json_get(m, "files")); i++) free((*files)[i].src);
      free(*files);
      *files = NULL;
    }
    json_free(m);
  } else {
    *manifest = m;
  }
  return rc;
}

static void files_free(struct pfile *pf, size_t n) {
  if (!pf) return;
  for (size_t i = 0; i < n; i++) {
    free(pf[i].src);
    free(pf[i].obj);
  }
  free(pf);
}

int package_verify(const char *dir, const char *lean_prefix, struct package_info *info, char *err, size_t errlen) {
  struct json *m;
  struct pfile *pf;
  if (verify(dir, lean_prefix, info, &m, &pf, err, errlen) != 0) return -1;
  files_free(pf, info->n_files);
  json_free(m);
  return 0;
}

/* SHA-256 of the concatenation of the given strings, each followed by a newline, as hex. */
static void key_of(char out[65], const char *const *parts, size_t n) {
  struct sha256 c;
  uint8_t d[32];
  sha256_init(&c);
  for (size_t i = 0; i < n; i++) {
    sha256_update(&c, parts[i], strlen(parts[i]));
    sha256_update(&c, "\n", 1);
  }
  sha256_final(&c, d);
  hash_hex(d, 32, out);
}

/* ---- running the compiler ---- */

struct job {
  char **argv;       /* NULL-terminated */
  char *tmp, *final; /* the output is written to tmp and renamed to final on success */
  pid_t pid;
};

static void job_free(struct job *j) {
  for (char **a = j->argv; a && *a; a++) free(*a);
  free(j->argv);
  free(j->tmp);
  free(j->final);
}

/* argv from a command template: words separated by blanks, plus extra arguments. */
static char **make_argv(const char *cc, const char *flags, const char *const *extra, size_t n_extra) {
  size_t cap = 64 + n_extra, n = 0;
  char **argv = xcalloc(cap, sizeof *argv);
  argv[n++] = xstrdup(cc);
  char *copy = xstrdup(flags), *save = NULL;
  for (char *w = strtok_r(copy, " ", &save); w; w = strtok_r(NULL, " ", &save)) argv[n++] = xstrdup(w);
  free(copy);
  for (size_t i = 0; i < n_extra; i++) argv[n++] = xstrdup(extra[i]);
  argv[n] = NULL;
  return argv;
}

static pid_t spawn(char **argv, const char *log) {
  pid_t pid = fork();
  if (pid != 0) return pid;
  int fd = open(log, O_WRONLY | O_CREAT | O_APPEND, 0644);
  if (fd >= 0) {
    dup2(fd, 1);
    dup2(fd, 2);
    close(fd);
  }
  execvp(argv[0], argv);
  fprintf(stderr, "cannot run %s: %s\n", argv[0], strerror(errno));
  _exit(127);
}

/* Runs the jobs, at most `parallel` at a time. Returns 0, or -1 with a message about the first one
 * that failed. */
static int run_jobs(struct job *jobs, size_t n, int parallel, const char *log, bool quiet, const char *what, char *err,
                    size_t errlen) {
  size_t next = 0, done = 0, running = 0;
  int rc = 0;
  if (parallel < 1) parallel = 1;
  while (done < n) {
    while (rc == 0 && next < n && running < (size_t)parallel) {
      jobs[next].pid = spawn(jobs[next].argv, log);
      if (jobs[next].pid < 0) {
        rc = ERR("cannot start %s: %s", jobs[next].argv[0], strerror(errno));
        break;
      }
      next++, running++;
    }
    if (running == 0) break;
    int status;
    pid_t pid = waitpid(-1, &status, 0);
    if (pid < 0) {
      if (errno == EINTR) continue;
      break;
    }
    size_t k = n;
    for (size_t i = 0; i < next; i++)
      if (jobs[i].pid == pid) k = i;
    if (k == n) continue; /* not one of ours */
    running--, done++;
    jobs[k].pid = 0;
    if (WIFEXITED(status) && WEXITSTATUS(status) == 0 && rename(jobs[k].tmp, jobs[k].final) == 0) {
      if (!quiet && (done % 100 == 0 || done == n)) fprintf(stderr, "  %s %zu/%zu\n", what, done, n);
    } else {
      unlink(jobs[k].tmp);
      if (rc == 0)
        rc = ERR("%s failed for %s (exit status %d); the compiler's output is in %s", jobs[k].argv[0], jobs[k].final,
                 WIFEXITED(status) ? WEXITSTATUS(status) : -1, log);
    }
    if (rc != 0 && running == 0) break;
  }
  return rc;
}

static int write_embedded(const char *dir, const char *name, const unsigned char *data, unsigned long len) {
  char *path = path_join(dir, name);
  char *tmp = xasprintf("%s.%d.tmp", path, (int)getpid());
  FILE *f = fopen(tmp, "wb");
  int ok = f && fwrite(data, 1, len, f) == len;
  if (f && fclose(f) != 0) ok = 0;
  if (ok) ok = rename(tmp, path) == 0;
  free(tmp);
  free(path);
  return ok ? 0 : -1;
}

int package_build(const struct package_opts *o, struct package_info *info, char *err, size_t errlen) {
  double t0 = wall_seconds();
  const char *cc = o->cc && *o->cc ? o->cc : "cc";
  const char *cache = o->cache && *o->cache ? o->cache : "build/cache";
  int jobs = o->jobs > 0 ? o->jobs : (int)sysconf(_SC_NPROCESSORS_ONLN);
  memset(info, 0, sizeof *info);

  char *prefix = package_find_lean_prefix(o->lean_prefix);
  if (!prefix)
    return ERR("no Lean toolchain: set lean_prefix (or $LEAN_PREFIX) to a toolchain directory with include/ and lib/lean/");
  char *lean_h = xasprintf("%s/include/lean/lean.h", prefix), *runtime = xasprintf("%s/lib/lean/libleanshared.so", prefix);
  char lean_h_sha[65];
  int rc = -1;
  struct json *m = NULL;
  struct pfile *pf = NULL;
  struct job *jl = NULL;
  size_t n_jobs = 0;
  char *log = NULL, *cc_id = NULL, *glue_dir = NULL, *glue_obj = NULL, *lib_dir = NULL, *lib = NULL, *rsp = NULL;
  char *memo_src = NULL, *memo_obj = NULL, *link_wrap = NULL, memo_key[65] = "";
  if (sha256_file_hex(lean_h, lean_h_sha) != 0 || !file_exists(runtime)) {
    ERR("%s is not a Lean toolchain directory (it needs include/lean/lean.h and lib/lean/libleanshared.so)", prefix);
    goto out;
  }
  if (verify(o->dir, prefix, info, &m, &pf, err, errlen) != 0) goto out;
  size_t n = info->n_files;
  info->lean_prefix = xstrdup(prefix);

  char *cmd = xasprintf("%s --version 2>&1", cc);
  cc_id = first_line(cmd);
  free(cmd);
  if (!cc_id) {
    ERR("cannot run the C compiler `%s`", cc);
    goto out;
  }
  char *obj_root = path_join(cache, "obj");
  log = path_join(cache, "build.log");
  if (!dir_exists(obj_root) && mkdir_p(obj_root) != 0) {
    ERR("cannot create the cache directory %s", obj_root);
    free(obj_root);
    goto out;
  }

  /* objects of the package */
  jl = xcalloc(n + 2, sizeof *jl);
  char *include = xasprintf("%s/include", prefix);
  for (size_t i = 0; i < n; i++) {
    const char *flags = pf[i].root ? FLAGS_ROOT : FLAGS_DEP;
    const char *parts[] = {pf[i].sha, cc_id, flags, lean_h_sha};
    key_of(pf[i].key, parts, 4);
    char sub[3] = {pf[i].key[0], pf[i].key[1], 0};
    char *d = path_join(obj_root, sub);
    pf[i].obj = xasprintf("%s/%s.o", d, pf[i].key);
    if (file_exists(pf[i].obj)) {
      free(d);
      info->cached++;
      continue;
    }
    mkdir_p(d);
    free(d);
    struct job *j = &jl[n_jobs++];
    j->tmp = xasprintf("%s.%d.tmp", pf[i].obj, (int)getpid());
    j->final = xstrdup(pf[i].obj);
    const char *extra[] = {"-I", include, "-c", pf[i].src, "-o", j->tmp};
    j->argv = make_argv(cc, flags, extra, 6);
  }

  /* the glue: its three sources are written next to each other, under a key of their content, when
   * its object has to be compiled. A build that finds everything in the cache writes nothing: the
   * cache of a finished build can be mounted read-only. */
  struct sha256 gc;
  uint8_t gd[32];
  char glue_sha[65], glue_key[65];
  sha256_init(&gc);
  sha256_update(&gc, glue_embed_lean_glue_c, glue_embed_lean_glue_c_len);
  sha256_update(&gc, glue_embed_glue_h, glue_embed_glue_h_len);
  sha256_update(&gc, glue_embed_sim_abi_h, glue_embed_sim_abi_h_len);
  sha256_final(&gc, gd);
  hash_hex(gd, 32, glue_sha);
  {
    const char *parts[] = {glue_sha, info->root_initializer, cc_id, FLAGS_GLUE, lean_h_sha};
    key_of(glue_key, parts, 5);
  }
  char *glue_root = path_join(cache, "glue");
  glue_dir = path_join(glue_root, glue_sha);
  free(glue_root);
  glue_obj = xasprintf("%s/%s.o", glue_dir, glue_key);
  if (!file_exists(glue_obj)) {
    if (mkdir_p(glue_dir) != 0 || write_embedded(glue_dir, "lean_glue.c", glue_embed_lean_glue_c, glue_embed_lean_glue_c_len) != 0 ||
        write_embedded(glue_dir, "glue.h", glue_embed_glue_h, glue_embed_glue_h_len) != 0 ||
        write_embedded(glue_dir, "sim_abi.h", glue_embed_sim_abi_h, glue_embed_sim_abi_h_len) != 0) {
      ERR("cannot write the glue sources into %s", glue_dir);
      free(include);
      free(obj_root);
      goto out;
    }
    struct job *j = &jl[n_jobs++];
    j->tmp = xasprintf("%s.%d.tmp", glue_obj, (int)getpid());
    j->final = xstrdup(glue_obj);
    char *def = xasprintf("-DSIM_ROOT_INIT=%s", info->root_initializer), *src = path_join(glue_dir, "lean_glue.c");
    const char *extra[] = {def, "-I", include, "-c", src, "-o", j->tmp};
    j->argv = make_argv(cc, FLAGS_GLUE, extra, 7);
    free(def);
    free(src);
  }
  /* the wrappers of the memoized functions, under a key of their source */
  if (o->memoize && *o->memoize) {
    size_t cap = sizeof MEMO_HEAD + strlen(o->memoize) * 2 + 64, len = 0;
    memo_src = xmalloc(cap);
    len += (size_t)snprintf(memo_src + len, cap - len, "%s", MEMO_HEAD);
    link_wrap = xstrdup("");
    char *list = xstrdup(o->memoize), *save = NULL;
    bool bad = false;
    for (char *sym = strtok_r(list, ",", &save); sym; sym = strtok_r(NULL, ",", &save)) {
      while (*sym == ' ') sym++;
      size_t sl = strlen(sym);
      while (sl && sym[sl - 1] == ' ') sym[--sl] = 0;
      bool ok = sl > 0 && sl < 200 && !isdigit((unsigned char)sym[0]);
      for (size_t i = 0; ok && i < sl; i++) ok = isalnum((unsigned char)sym[i]) || sym[i] == '_';
      if (!ok) {
        bad = true;
        break;
      }
      cap += sl + 16;
      memo_src = xrealloc(memo_src, cap);
      len += (size_t)snprintf(memo_src + len, cap - len, "MEMO(%s)\n", sym);
      char *w = xasprintf("%s -Wl,--wrap=%s", link_wrap, sym);
      free(link_wrap);
      link_wrap = w;
    }
    free(list);
    if (bad) {
      ERR("memoize: \"%s\" is not a list of C identifiers separated by commas", o->memoize);
      free(include);
      free(obj_root);
      goto out;
    }
    struct sha256 mc;
    uint8_t md[32];
    char memo_sha[65];
    sha256_init(&mc);
    sha256_update(&mc, memo_src, len);
    sha256_final(&mc, md);
    hash_hex(md, 32, memo_sha);
    const char *parts[] = {memo_sha, cc_id, FLAGS_GLUE, lean_h_sha};
    key_of(memo_key, parts, 4);
    char *memo_root = path_join(cache, "memo");
    memo_obj = xasprintf("%s/%s.o", memo_root, memo_key);
    if (!file_exists(memo_obj)) {
      char *src = xasprintf("%s/%s.c", memo_root, memo_key);
      FILE *mf = mkdir_p(memo_root) == 0 ? fopen(src, "w") : NULL;
      if (!mf || fwrite(memo_src, 1, len, mf) != len || fclose(mf) != 0) {
        ERR("cannot write the memoization wrappers into %s", memo_root);
        free(src);
        free(memo_root);
        free(include);
        free(obj_root);
        goto out;
      }
      struct job *j = &jl[n_jobs++];
      j->tmp = xasprintf("%s.%d.tmp", memo_obj, (int)getpid());
      j->final = xstrdup(memo_obj);
      const char *extra[] = {"-I", include, "-c", src, "-o", j->tmp};
      j->argv = make_argv(cc, FLAGS_GLUE, extra, 6);
      free(src);
    }
    free(memo_root);
  }
  free(include);
  free(obj_root);

  info->compiled = n_jobs;
  if (n_jobs) {
    if (!o->quiet)
      fprintf(stderr, "building the protocol library of %s: %zu of %zu objects to compile with %d processes (%s)\n", o->dir,
              n_jobs, n + 1, jobs, cc_id);
    if (run_jobs(jl, n_jobs, jobs, log, o->quiet, "compiled", err, errlen) != 0) goto out;
  }

  /* the library, under a key of everything that goes into it */
  struct sha256 lc;
  uint8_t ld[32];
  char lib_key[65];
  sha256_init(&lc);
  for (size_t i = 0; i < n; i++) sha256_update(&lc, pf[i].key, 64);
  sha256_update(&lc, glue_key, 64);
  if (memo_obj) {
    sha256_update(&lc, memo_key, 64);
    sha256_update(&lc, link_wrap, strlen(link_wrap));
  }
  sha256_update(&lc, FLAGS_LINK, strlen(FLAGS_LINK));
  sha256_update(&lc, prefix, strlen(prefix));
  sha256_final(&lc, ld);
  hash_hex(ld, 32, lib_key);
  char *lib_root = path_join(cache, "lib");
  lib_dir = path_join(lib_root, lib_key);
  free(lib_root);
  lib = path_join(lib_dir, "libprotocol.so");
  if (!file_exists(lib)) {
    if (mkdir_p(lib_dir) != 0) {
      ERR("cannot create %s", lib_dir);
      goto out;
    }
    /* the object list goes through a response file: there are about a thousand of them */
    rsp = xasprintf("%s/objects.%d.rsp", lib_dir, (int)getpid());
    FILE *f = fopen(rsp, "w");
    if (!f) {
      ERR("cannot write %s", rsp);
      goto out;
    }
    for (size_t i = 0; i < n; i++) fprintf(f, "%s\n", pf[i].obj);
    fprintf(f, "%s\n", glue_obj);
    if (memo_obj) fprintf(f, "%s\n", memo_obj);
    fclose(f);
    struct job lj = {0};
    lj.tmp = xasprintf("%s.%d.tmp", lib, (int)getpid());
    lj.final = xstrdup(lib);
    char *at = xasprintf("@%s", rsp), *ldir = xasprintf("%s/lib/lean", prefix), *rpath = xasprintf("-Wl,-rpath,%s/lib/lean", prefix);
    const char *extra[] = {"-o", lj.tmp, at, "-L", ldir, rpath, "-lleanshared", "-lLake_shared", "-lm"};
    char *link_flags = xasprintf("-shared -Wl,-z,defs%s", link_wrap ? link_wrap : "");
    lj.argv = make_argv(cc, link_flags, extra, 9);
    free(link_flags);
    free(at);
    free(ldir);
    free(rpath);
    if (!o->quiet) fprintf(stderr, "  linking %s\n", lib);
    int lrc = run_jobs(&lj, 1, 1, log, true, "linked", err, errlen);
    job_free(&lj);
    unlink(rsp);
    if (lrc != 0) goto out;
    info->linked = true;
  }
  info->library = xstrdup(lib);
  rc = 0;
out:
  for (size_t i = 0; i < n_jobs; i++) job_free(&jl[i]);
  free(jl);
  files_free(pf, info->n_files);
  json_free(m);
  free(prefix);
  free(lean_h);
  free(runtime);
  free(log);
  free(cc_id);
  free(glue_dir);
  free(glue_obj);
  free(lib_dir);
  free(lib);
  free(rsp);
  free(memo_src);
  free(memo_obj);
  free(link_wrap);
  info->seconds = wall_seconds() - t0;
  if (rc != 0) {
    double s = info->seconds;
    package_info_free(info);
    info->seconds = s;
  }
  return rc;
}
