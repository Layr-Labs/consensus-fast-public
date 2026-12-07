#include "runner/runner.h"

#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>
#ifdef __linux__
#include <sys/prctl.h>
#endif

#include "adversary/adversary.h"
#include "common/util.h"
#include "observers/observers.h"
#include "protocol_layer/driver/driver.h"
#include "protocol_layer/driver/isolated.h"
#include "protocol_layer/package/package.h"
#include "reporting/report.h"
#include "resource_models/size/size.h"
#include "simulator_core/engine/engine.h"

/* Exit status of a worker that could not set itself up (library, session, result file): an error of
 * the run, not a protocol failure. */
#define WORKER_EXIT_SETUP 3

static int errf(char *err, size_t errlen, const char *fmt, ...) __attribute__((format(printf, 3, 4)));
static int errf(char *err, size_t errlen, const char *fmt, ...) {
  va_list ap;
  va_start(ap, fmt);
  if (err && errlen) vsnprintf(err, errlen, fmt, ap);
  va_end(ap);
  return -1;
}

/* ---- parameters ---- */

int sim_params_load(const struct cfg *c, struct sim_params *p, char *err) {
  memset(p, 0, sizeof *p);
  if (cfg_committee(c, &p->committee, err) || cfg_network(c, &p->network, err) || cfg_size(c, &p->size, err) || cfg_compute(c, &p->compute, err) ||
      cfg_func(c, &p->func, err) || cfg_workload(c, &p->workload, err) ||
      cfg_scenario(c, p->committee.n, &p->scenario, err) || cfg_adversary(c, p->committee.n, p->committee.f, &p->adversary, err) ||
      cfg_observers(c, &p->observers, err) || cfg_profile(c, &p->profile, err) || cfg_run(c, &p->run, err)) {
    sim_params_free(p);
    return -1;
  }
  rng_set_one_way(p->run.one_way); /* for every execution of this process and of its workers */
  return 0;
}

void sim_params_free(struct sim_params *p) {
  cfg_scenario_free(&p->scenario);
  cfg_adversary_free(&p->adversary);
  cfg_run_free(&p->run);
  memset(p, 0, sizeof *p);
}

void runner_seeds(uint64_t master, int k, uint64_t seeds[SIM_STREAMS]) {
  for (int s = 0; s < SIM_STREAMS; s++) seeds[s] = rng_derive(master, (uint64_t)k, (uint64_t)s);
}

/* ---- one execution ---- */

/* The seed of a sampled committee. Its lists depend on the master seed only: they are the same for
 * every execution. A committee that lists every subset is given no seed at all. */
static uint64_t committee_seed(const struct sim_params *p) {
  return p->committee.samples ? rng_derive(p->run.seed, 0, STREAM_COMMITTEE) : 0;
}

/* Where an execution takes its protocol from: a session open in this process, or the options of the
 * node hosts. */
struct protocol_source {
  struct protocol_lib *lib;
  struct protocol_session *session;
  const struct isolated_opts *isolated;
};

static struct protocol source_driver(const struct protocol_source *src, const struct driver_opts *o) {
  return src->isolated ? driver_isolated_create(src->isolated) : driver_create(src->session, o);
}

static void execute(const struct protocol_source *src, const struct sim_params *p, int k, const char *out_dir, struct result_run *out) {
  uint64_t seeds[SIM_STREAMS];
  runner_seeds(p->run.seed, k, seeds);
  int n = p->committee.n, f = p->committee.f;
  sim_time clock = 0;

  /* the adversary draws first: everything else is told who is faulty */
  struct adversary_params ap = adversary_params_of_run(&p->adversary, k);
  struct adversary *adv = adversary_create(&ap, n, f, p->run.t_max, seeds[STREAM_ADVERSARY]);
  const bool *faulty = adversary_faulty(adv);
  struct driver_opts dopts = {.call_budget_ns = p->run.call_budget, .max_payload = p->run.max_payload};
  struct protocol inner = source_driver(src, &dopts), shadow;
  bool have_shadow = adversary_needs_shadow(adv);
  if (have_shadow) shadow = source_driver(src, &dopts);
  struct protocol proto = adversary_wrap(adv, inner, have_shadow ? &shadow : NULL, &clock);

  struct network net = network_create(&p->network, n, seeds[STREAM_NETWORK]);
  struct size size = size_create(&p->size);
  struct compute comp = compute_create(&p->compute);
  struct func_servers func = func_create(&p->func, n, p->committee.q, p->committee.w, faulty, seeds[STREAM_FUNCTIONALITY]);
  struct workload work = workload_create(&p->workload, n, faulty, seeds[STREAM_WORKLOAD]);
  struct scenario scen = scenario_create(&p->scenario, n, faulty, seeds[STREAM_SCENARIO]);

  struct observer obs[6];
  size_t n_obs = 0;
  obs[n_obs++] = obs_metrics_create(n, faulty);
  obs[n_obs++] = obs_safety_create(n, faulty);
  obs[n_obs++] = obs_hashchain_create();
  obs[n_obs++] = obs_fairness_create(n, faulty);
  if (p->observers.memory_cap > 0) obs[n_obs++] = obs_ledger_create(n, p->observers.memory_cap);
  if (p->observers.trace && out_dir) {
    char *path = xasprintf("%s/trace-%d.%s", out_dir, k, p->observers.trace_text ? "txt" : "jsonl");
    struct observer t = obs_trace_create(path, p->observers.trace_text, p->observers.trace_split);
    if (t.self) obs[n_obs++] = t;
    else fprintf(stderr, "warning: cannot write the trace %s\n", path);
    free(path);
  }

  const struct crash_event *crashes = NULL;
  size_t n_crashes = adversary_crashes(adv, &crashes);
  struct engine_deps deps = {.protocol = &proto,
                             .network = &net,
                             .size = &size,
                             .compute = &comp,
                             .func = &func,
                             .workload = &work,
                             .scenario = &scen,
                             .observers = obs,
                             .n_observers = n_obs,
                             .crashes = crashes,
                             .n_crashes = n_crashes,
                             .faulty = faulty,
                             .clock = &clock};
  struct engine_limits lim = {.t_max = p->run.t_max,
                              .e_max = p->run.e_max,
                              .poll_period = p->run.poll_period,
                              .call_budget_ns = p->run.call_budget,
                              .max_payload = p->run.max_payload};
  *out = engine_run(&deps, k, seeds, n, f, &lim);
  out->q = p->committee.q, out->w = p->committee.w;
  adversary_record(adv, &out->adversary);
  out->faulty_origin_allowed = p->workload.faulty_inputs_valid;
  stats_compliance(out);

  observers_destroy(obs, n_obs);
  proto.destroy(proto.self); /* destroys the drivers it wraps */
  net.destroy(net.self);
  size.destroy(size.self);
  comp.destroy(comp.self);
  func.destroy(func.self);
  work.destroy(work.self);
  scen.destroy(scen.self);
  adversary_destroy(adv);
  /* the reference-count audit of the driver: every node state was released exactly once */
  int64_t live = src->isolated ? driver_isolated_take_leaks() : src->lib ? protocol_lib_live_states(src->lib) : 0;
  if (live != 0) fprintf(stderr, "warning: %lld node states are still alive after execution %d\n", (long long)live, k);
}

void runner_execute(struct protocol_lib *lib, struct protocol_session *session, const struct sim_params *p, int k,
                    const char *out_dir, struct result_run *out) {
  struct protocol_source src = {.lib = lib, .session = session};
  execute(&src, p, k, out_dir, out);
}

void runner_execute_isolated(const char *library, const struct sim_params *p, int k, const char *out_dir, struct result_run *out) {
  const struct cfg_committee *cm = &p->committee;
  struct isolated_opts io = {.library = library,
                             .n = cm->n,
                             .q = cm->q,
                             .w = cm->w,
                             .asks_int_max = p->func.asks_int_max,
                             .samples = cm->samples,
                             .committee_seed = committee_seed(p),
                             .driver = {.call_budget_ns = p->run.call_budget, .max_payload = p->run.max_payload},
                             .confine = p->run.isolation == ISOLATION_CONFINED};
  struct protocol_source src = {.isolated = &io};
  execute(&src, p, k, out_dir, out);
}

/* ---- protocol library ---- */

/* The package directory a protocol name stands for: the name itself if it is a package, else the
 * package of that name among the extracted submissions. malloc'ed, or NULL. */
static char *resolve_protocol(const char *name) {
  if (str_eq(name, "toy")) return xstrdup("toy");
  char *m = path_join(name, "MANIFEST.json");
  bool direct = file_exists(m);
  free(m);
  if (direct) return xstrdup(name);
  char *alt = xasprintf("extraction/extraced_submissions/%s", name);
  m = path_join(alt, "MANIFEST.json");
  bool found = file_exists(m);
  free(m);
  if (found) return alt;
  free(alt);
  return NULL;
}

char *runner_protocol_library(const struct run_opts *o, bool quiet, char *err, size_t errlen) {
  char *dir = resolve_protocol(o->protocol_c);
  if (!dir) {
    errf(err, errlen, "protocol_c: %s is neither `toy` nor an extracted C package (a directory with MANIFEST.json); "
                      "extract a submission with extraction/extract_submission.sh", o->protocol_c);
    return NULL;
  }
  if (str_eq(dir, "toy")) return dir;
  struct package_opts po = {.dir = dir, .lean_prefix = o->lean_prefix, .cc = o->cc, .cache = o->cache, .jobs = 0, .quiet = quiet, .memoize = o->memoize};
  struct package_info info;
  if (package_build(&po, &info, err, errlen) != 0) {
    free(dir);
    return NULL;
  }
  if (!quiet)
    printf("protocol %s: %zu modules, %zu objects compiled, %zu from the cache, library %s (%.1f s)\n", dir, info.n_files, info.compiled, info.cached,
           info.linked ? "linked" : "from the cache", info.seconds);
  char *lib = xstrdup(info.library);
  package_info_free(&info);
  free(dir);
  return lib;
}

/* ---- worker processes ---- */

struct batch {
  const struct sim_params *p;
  const char *library, *out;
};

struct results {
  struct result_run *v;
  size_t n, cap;
};

static void results_push(struct results *rs, const struct result_run *r) {
  VEC_RESERVE(rs->v, rs->n, rs->cap);
  rs->v[rs->n++] = *r;
}

static void worker_main(const struct batch *b, const int *ks, size_t n_ks, const char *part, const char *errpath) {
  int fd = open(errpath, O_WRONLY | O_CREAT | O_TRUNC, 0644);
  if (fd >= 0) {
    dup2(fd, 2);
    close(fd);
  }
  char err[400];
  FILE *f = fopen(part, "wb");
  if (!f) {
    fprintf(stderr, "cannot write %s: %s\n", part, strerror(errno));
    _exit(WORKER_EXIT_SETUP);
  }
  /* With isolation this process never loads the library: it runs the engine and writes the records,
   * and the code of the protocol runs in the node hosts it starts. */
  bool isolated = b->p->run.isolation != ISOLATION_NONE;
  struct protocol_lib *lib = NULL;
  struct protocol_session *session = NULL;
#ifdef __linux__
  /* the memory of the engine holds what is in flight between the nodes: no other process of the
   * user may read it */
  if (isolated) prctl(PR_SET_DUMPABLE, 0, 0, 0, 0);
#endif
  if (!isolated) {
    lib = protocol_lib_open(b->library, err, sizeof err);
    if (!lib) {
      fprintf(stderr, "%s\n", err);
      _exit(WORKER_EXIT_SETUP);
    }
    const struct cfg_committee *cm = &b->p->committee;
    session = protocol_session_new_sampled(lib, cm->n, cm->q, cm->w, b->p->func.asks_int_max, cm->samples, committee_seed(b->p));
    driver_watchdog_install(b->p->run.call_budget);
  }
  for (size_t i = 0; i < n_ks; i++) {
    struct result_run r;
    if (isolated) {
      runner_execute_isolated(b->library, b->p, ks[i], b->out, &r);
      /* a host that the simulator could not start says nothing about the protocol */
      const char *broken = driver_isolated_take_setup_error();
      if (broken) {
        fprintf(stderr, "%s\n", broken);
        _exit(WORKER_EXIT_SETUP);
      }
    } else {
      runner_execute(lib, session, b->p, ks[i], b->out, &r);
    }
    if (result_run_write(&r, f) != 0) {
      fprintf(stderr, "cannot write %s: %s\n", part, strerror(errno));
      _exit(WORKER_EXIT_SETUP);
    }
    result_run_free(&r);
  }
  fclose(f);
  _exit(0);
}

/* Last non-empty line of a file (malloc'ed, at most 150 characters), or NULL. */
static char *last_line(const char *path) {
  char *text = file_read(path, NULL);
  if (!text) return NULL;
  char *end = text + strlen(text);
  while (end > text && (end[-1] == '\n' || end[-1] == '\r' || end[-1] == ' ')) *--end = 0;
  char *start = strrchr(text, '\n');
  start = start ? start + 1 : text;
  char *line = *start ? xstrdup(start) : NULL;
  if (line && strlen(line) > 150) line[150] = 0;
  free(text);
  return line;
}

/* The record of an execution whose worker died: a protocol failure with what is known about it. */
static void failed_record(const struct batch *b, int k, int status, const char *errpath, struct result_run *r) {
  uint64_t seeds[SIM_STREAMS];
  runner_seeds(b->p->run.seed, k, seeds);
  const struct cfg_committee *cm = &b->p->committee;
  result_run_init(r, k, seeds, cm->n, cm->f, cm->q, cm->w);
  snprintf(r->reason, sizeof r->reason, "protocol_failure");
  char *line = last_line(errpath);
  const char *what;
  char buf[64];
  if (WIFEXITED(status) && WEXITSTATUS(status) == DRIVER_EXIT_BUDGET) what = "call_budget: a handler call did not return";
  else if (WIFEXITED(status) && WEXITSTATUS(status) == 1) what = "the protocol code aborted (a Lean panic exits the process)";
  else if (WIFEXITED(status)) what = (snprintf(buf, sizeof buf, "the worker exited with status %d", WEXITSTATUS(status)), buf);
  else what = (snprintf(buf, sizeof buf, "the worker was killed by signal %d", WTERMSIG(status)), buf);
  snprintf(r->detail, sizeof r->detail, "%s%s%s", what, line ? ": " : "", line ? line : "");
  free(line);
  /* the draw is a function of the seed: the record still says what the adversary was */
  struct adversary_params ap = adversary_params_of_run(&b->p->adversary, k);
  struct adversary *adv = adversary_create(&ap, cm->n, cm->f, b->p->run.t_max, seeds[STREAM_ADVERSARY]);
  const bool *faulty = adversary_faulty(adv);
  for (int i = 0; i < cm->n; i++) r->parties[i].faulty = faulty[i];
  adversary_record(adv, &r->adversary);
  adversary_destroy(adv);
  stats_compliance(r);
}

struct slot {
  pid_t pid;
  int *ks;
  size_t n_ks;
  char *part, *errpath;
};

static void slot_start(const struct batch *b, struct slot *s, int serial) {
  free(s->part);
  free(s->errpath);
  s->part = xasprintf("%s/.part-%d-%d.bin", b->out, (int)getpid(), serial);
  s->errpath = xasprintf("%s/.worker-%d-%d.err", b->out, (int)getpid(), serial);
  fflush(stdout);
  fflush(stderr);
  s->pid = fork();
  if (s->pid == 0) worker_main(b, s->ks, s->n_ks, s->part, s->errpath);
}

/* Runs the executions ks in worker processes and appends their records to rs. Returns 0, or -1 if a
 * worker could not set itself up. */
static int run_batch(const struct batch *b, const int *ks, size_t n_ks, int jobs, struct results *rs, char *err, size_t errlen) {
  if (n_ks == 0) return 0;
  size_t nw = (size_t)(jobs < 1 ? 1 : jobs);
  if (nw > n_ks) nw = n_ks;
  struct slot *slots = xcalloc(nw, sizeof *slots);
  int serial = 0, rc = 0;
  size_t active = 0;
  for (size_t w = 0; w < nw; w++) {
    /* stripe the executions over the workers */
    slots[w].ks = xmalloc(n_ks * sizeof(int));
    for (size_t i = w; i < n_ks; i += nw) slots[w].ks[slots[w].n_ks++] = ks[i];
    slot_start(b, &slots[w], serial++);
    if (slots[w].pid < 0) {
      rc = errf(err, errlen, "cannot start a worker process: %s", strerror(errno));
      slots[w].pid = 0;
      continue;
    }
    active++;
  }
  while (active > 0) {
    int status;
    pid_t pid = waitpid(-1, &status, 0);
    if (pid < 0) {
      if (errno == EINTR) continue;
      break;
    }
    struct slot *s = NULL;
    for (size_t w = 0; w < nw; w++)
      if (slots[w].pid == pid) s = &slots[w];
    if (!s) continue;
    s->pid = 0;
    active--;
    /* what the worker finished is in its file */
    size_t got = 0;
    FILE *f = fopen(s->part, "rb");
    if (f) {
      struct result_run r;
      while (got < s->n_ks && result_run_read(&r, f) == 0) {
        results_push(rs, &r);
        got++;
      }
      fclose(f);
    }
    bool setup_failure = WIFEXITED(status) && WEXITSTATUS(status) == WORKER_EXIT_SETUP;
    if (setup_failure && rc == 0) {
      char *line = last_line(s->errpath);
      rc = errf(err, errlen, "a worker process could not start: %s", line ? line : "no message");
      free(line);
    }
    if (got < s->n_ks && !setup_failure) {
      /* it died in execution ks[got]: report that one, and continue with the rest in a new worker */
      struct result_run r;
      failed_record(b, s->ks[got], status, s->errpath, &r);
      results_push(rs, &r);
      got++;
      if (got < s->n_ks && rc == 0) {
        memmove(s->ks, s->ks + got, (s->n_ks - got) * sizeof(int));
        s->n_ks -= got;
        unlink(s->part);
        unlink(s->errpath);
        slot_start(b, s, serial++);
        if (s->pid > 0) {
          active++;
          continue;
        }
        s->pid = 0;
        rc = errf(err, errlen, "cannot start a worker process: %s", strerror(errno));
      }
    }
    unlink(s->part);
    unlink(s->errpath);
  }
  for (size_t w = 0; w < nw; w++) {
    free(slots[w].ks);
    free(slots[w].part);
    free(slots[w].errpath);
  }
  free(slots);
  return rc;
}

/* ---- one scenario ---- */

static int by_run_id(const void *a, const void *b) {
  const struct result_run *x = a, *y = b;
  return x->run_id < y->run_id ? -1 : x->run_id > y->run_id;
}

void scenario_result_free(struct scenario_result *r) {
  if (!r) return;
  for (size_t i = 0; i < r->n; i++) result_run_free(&r->runs[i]);
  free(r->runs);
  free(r->metrics);
  free(r->label);
  memset(r, 0, sizeof *r);
}

/* The values of the CI metric over the compliant executions. Returns their number. */
static size_t ci_values(const struct results *rs, int metric, double **out) {
  double *v = xmalloc((rs->n ? rs->n : 1) * sizeof *v);
  size_t n = 0;
  for (size_t i = 0; i < rs->n; i++) {
    if (rs->v[i].compliant != 1) continue;
    struct run_metrics m;
    stats_run_metrics(&rs->v[i], &m);
    if (m.has[metric]) v[n++] = m.v[metric];
  }
  *out = v;
  return n;
}

int runner_run_scenario(const struct cfg *c, bool quiet, struct scenario_result *out, char *err, size_t errlen) {
  char cerr[CFG_ERR] = "";
  struct sim_params p;
  if (out) memset(out, 0, sizeof *out);
  if (sim_params_load(c, &p, cerr) != 0) return errf(err, errlen, "%s", cerr);
  int rc = -1;
  char *library = runner_protocol_library(&p.run, quiet, err, errlen);
  struct results rs = {0};
  int *ks = NULL;
  char *label = NULL;
  if (!library) goto out;
  if (mkdir_p(p.run.out) != 0) {
    errf(err, errlen, "cannot create the output directory %s", p.run.out);
    goto out;
  }
  char *cfg_path = path_join(p.run.out, "scenario.cfg");
  int saved = cfg_save(c, cfg_path);
  free(cfg_path);
  if (saved != 0) {
    errf(err, errlen, "cannot write scenario.cfg into %s", p.run.out);
    goto out;
  }
  label = p.run.label && *p.run.label ? xstrdup(p.run.label) : xasprintf("n=%d", p.committee.n);

  struct batch b = {.p = &p, .library = library, .out = p.run.out};
  size_t n_ks = p.run.n_seeds ? p.run.n_seeds : (size_t)p.run.runs;
  ks = xmalloc(n_ks * sizeof *ks);
  int next_k = 0;
  for (size_t i = 0; i < n_ks; i++) {
    ks[i] = p.run.n_seeds ? p.run.seeds[i] : (int)i;
    if (ks[i] >= next_k) next_k = ks[i] + 1;
  }
  if (p.adversary.n_runs_given > 0 && (next_k > p.adversary.n_runs_given || p.run.until_ci > 0)) {
    /* one faulty set per execution: no execution without a set, and no executions added on the way */
    errf(err, errlen, "faulty_set: %d sets are given; they cover the executions 0 to %d and need until_ci = 0",
         p.adversary.n_runs_given, p.adversary.n_runs_given - 1);
    goto out;
  }
  double t0 = wall_seconds();
  if (run_batch(&b, ks, n_ks, p.run.jobs, &rs, err, errlen) != 0) goto out;
  if (!quiet) printf("[%s] %zu executions done (%.1f s)\n", label, rs.n, wall_seconds() - t0);

  /* stopping rule: add executions until the CI of the profile's metric is narrow enough */
  int metric = stats_metric_index(p.profile.ci_metric);
  if (p.run.n_seeds == 0 && p.run.until_ci > 0 && metric >= 0) {
    for (;;) {
      double *v;
      size_t nv = ci_values(&rs, metric, &v);
      struct stats_agg a;
      bool have = stats_aggregate(v, nv, &a);
      free(v);
      double mean = have ? (a.mean < 0 ? -a.mean : a.mean) : 0;
      if (!have || a.count < 2 || a.ci95 <= p.run.until_ci * mean || rs.n >= (size_t)p.run.max_runs) break;
      size_t more = (size_t)(p.run.jobs > 10 ? p.run.jobs : 10);
      if (rs.n + more > (size_t)p.run.max_runs) more = (size_t)p.run.max_runs - rs.n;
      int *mk = xmalloc(more * sizeof *mk);
      for (size_t i = 0; i < more; i++) mk[i] = next_k++;
      int brc = run_batch(&b, mk, more, p.run.jobs, &rs, err, errlen);
      free(mk);
      if (brc != 0) goto out;
      if (!quiet)
        printf("[%s] %zu executions, %s = %.4f +- %.4f (target %.0f%%)\n", label, rs.n, p.profile.ci_metric, a.mean, a.ci95, p.run.until_ci * 100);
    }
  }

  qsort(rs.v, rs.n, sizeof *rs.v, by_run_id);
  struct run_metrics *metrics = xcalloc(rs.n ? rs.n : 1, sizeof *metrics);
  for (size_t i = 0; i < rs.n; i++) stats_run_metrics(&rs.v[i], &metrics[i]);
  char *summary = NULL;
  if (report_write_scenario(p.run.out, label, &p.profile, rs.v, metrics, rs.n, &summary) != 0) {
    errf(err, errlen, "cannot write the result files into %s", p.run.out);
    free(metrics);
    free(summary);
    goto out;
  }
  if (!quiet && summary) fputs(summary, stdout);
  free(summary);
  if (out) {
    out->label = label, out->runs = rs.v, out->metrics = metrics, out->n = rs.n;
    label = NULL;
    rs.v = NULL, rs.n = 0;
  } else {
    free(metrics);
  }
  rc = 0;
out:
  for (size_t i = 0; i < rs.n; i++) result_run_free(&rs.v[i]);
  free(rs.v);
  free(ks);
  free(label);
  free(library);
  sim_params_free(&p);
  return rc;
}

/* ---- sweeps ---- */

/* Called with the results of each combination of a sweep. */
typedef void (*combo_fn)(void *ctx, const struct cfg_combo *combo, const struct scenario_result *res);

static int sweep(const char *file, const struct cfg_pair *overrides, size_t n_overrides, bool quiet, combo_fn fn, void *ctx, char *err,
                 size_t errlen) {
  char cerr[CFG_ERR] = "";
  struct cfg_combo *combos = NULL;
  size_t n = 0;
  if (cfg_expand_sweep(file, overrides, n_overrides, &combos, &n, cerr) != 0) return errf(err, errlen, "%s", cerr);
  int rc = 0;
  struct strbuf rows = {0}, header = {0};
  char *root = NULL;
  for (size_t i = 0; i < n && rc == 0; i++) {
    struct scenario_result res;
    rc = runner_run_scenario(combos[i].cfg, quiet, &res, err, errlen);
    if (rc != 0) break;
    /* the swept values are the leading columns; a value may contain commas (a spike, a hold policy) */
    struct strbuf prefix = {0};
    strbuf_addn(&prefix, "", 0);
    for (size_t k = 0; k < combos[i].n_swept; k++) {
      report_csv_cell(&prefix, combos[i].swept[k].value);
      strbuf_add(&prefix, ",");
    }
    report_summary_rows(&rows, prefix.s, res.label, res.runs, res.metrics, res.n);
    strbuf_free(&prefix);
    if (i == 0) {
      for (size_t k = 0; k < combos[i].n_swept; k++) {
        report_csv_cell(&header, combos[i].swept[k].key);
        strbuf_add(&header, ",");
      }
      /* every combination writes into its own directory under the sweep's root */
      root = xstrdup(cfg_get(combos[i].cfg, "out"));
      char *slash = strrchr(root, '/');
      if (slash) *slash = 0;
      else strcpy(root, ".");
    }
    if (fn) fn(ctx, &combos[i], &res);
    scenario_result_free(&res);
  }
  if (rc == 0 && root) {
    struct strbuf text = {0};
    strbuf_addf(&text, "%s%s\n%s", header.s ? header.s : "", report_summary_header, rows.s ? rows.s : "");
    char *path = path_join(root, "summary.csv");
    if (file_write(path, text.s) != 0) rc = errf(err, errlen, "cannot write %s", path);
    else if (!quiet) printf("sweep summary written to %s (%zu scenarios)\n", path, n);
    free(path);
    strbuf_free(&text);
  }
  free(root);
  strbuf_free(&rows);
  strbuf_free(&header);
  cfg_combos_free(combos, n);
  return rc;
}

int runner_run_sweep(const char *file, const struct cfg_pair *overrides, size_t n_overrides, bool quiet, char *err, size_t errlen) {
  return sweep(file, overrides, n_overrides, quiet, NULL, NULL, err, errlen);
}

/* ---- replay ---- */

int runner_replay(const char *dir, const char *seeds, const struct cfg_pair *overrides, size_t n_overrides, bool quiet, char *err,
                  size_t errlen) {
  char cerr[CFG_ERR] = "";
  struct cfg *c = cfg_new();
  char *path = path_join(dir, "scenario.cfg");
  int rc = cfg_load_file(c, path, cerr);
  free(path);
  if (rc != 0) {
    cfg_free(c);
    return errf(err, errlen, "%s", cerr);
  }
  bool trace_given = false;
  for (size_t i = 0; i < n_overrides && rc == 0; i++) {
    if (str_eq(overrides[i].key, "out") || str_eq(overrides[i].key, "seeds")) continue;
    if (str_eq(overrides[i].key, "trace")) trace_given = true;
    rc = cfg_set(c, overrides[i].key, overrides[i].value, cerr);
  }
  char *name = xstrdup(seeds);
  for (char *q = name; *q; q++)
    if (*q == ',' || *q == ' ') *q = '_';
  char *out = xasprintf("%s/replay-%s", dir, name);
  if (rc == 0) rc = cfg_set(c, "seeds", seeds, cerr);
  if (rc == 0 && !trace_given) rc = cfg_set(c, "trace", "true", cerr);
  if (rc == 0) rc = cfg_set(c, "out", out, cerr);
  if (rc != 0) errf(err, errlen, "%s", cerr);
  else rc = runner_run_scenario(c, quiet, NULL, err, errlen);
  free(name);
  free(out);
  cfg_free(c);
  return rc;
}

/* ---- experiments ---- */

struct exp_ctx {
  const char *protocol, *scenario;
  struct strbuf *rows, *lines;
};

static void exp_combo(void *vctx, const struct cfg_combo *combo, const struct scenario_result *res) {
  struct exp_ctx *x = vctx;
  struct strbuf prefix = {0};
  report_csv_cell(&prefix, x->protocol);
  strbuf_add(&prefix, ",");
  report_csv_cell(&prefix, x->scenario);
  strbuf_add(&prefix, ",");
  report_summary_rows(x->rows, prefix.s, res->label, res->runs, res->metrics, res->n);
  strbuf_free(&prefix);
  /* one line for people: completion and the headline metric over the compliant executions */
  int metric = stats_metric_index(cfg_get(combo->cfg, "headline"));
  if (metric < 0) metric = M_COMMIT_LAST;
  double *v = xmalloc((res->n ? res->n : 1) * sizeof *v);
  size_t nv = 0, completed = 0, compliant = 0;
  for (size_t i = 0; i < res->n; i++) {
    completed += res->runs[i].completed;
    if (res->runs[i].compliant != 1) continue;
    compliant++;
    if (res->metrics[i].has[metric]) v[nv++] = res->metrics[i].v[metric];
  }
  struct stats_agg a;
  if (stats_aggregate(v, nv, &a))
    strbuf_addf(x->lines, "  %-12s %-16s %-28s %4zu/%-4zu %4zu  %-13s %9.4f %9.4f %9.4f %9.4f\n", x->protocol, x->scenario, res->label, completed, res->n,
                compliant, stats_metric_names[metric], a.mean, a.ci95, a.p50, a.max);
  else
    strbuf_addf(x->lines, "  %-12s %-16s %-28s %4zu/%-4zu %4zu  %-13s %9s %9s %9s %9s\n", x->protocol, x->scenario, res->label, completed, res->n, compliant,
                stats_metric_names[metric], "-", "-", "-", "-");
  free(v);
}

static int cmp_str(const void *a, const void *b) { return strcmp(*(char *const *)a, *(char *const *)b); }

/* The *.cfg files of a directory except protocols.cfg, sorted (malloc'ed names). */
static size_t cfg_files(const char *dir, char ***out) {
  char **v = NULL;
  size_t n = 0, cap = 0;
  DIR *d = opendir(dir);
  if (d) {
    struct dirent *e;
    while ((e = readdir(d))) {
      if (!str_ends(e->d_name, ".cfg") || str_eq(e->d_name, "protocols.cfg") || e->d_name[0] == '.') continue;
      VEC_RESERVE(v, n, cap);
      v[n++] = xstrdup(e->d_name);
    }
    closedir(d);
  }
  if (n) qsort(v, n, sizeof *v, cmp_str);
  *out = v;
  return n;
}

int runner_experiment(const char *dir_in, const char *results_root, const struct cfg_pair *overrides, size_t n_overrides, bool quiet,
                      char *err, size_t errlen) {
  char *dir = xstrdup(dir_in);
  size_t dl = strlen(dir);
  while (dl > 1 && dir[dl - 1] == '/') dir[--dl] = 0;
  const char *name = strrchr(dir, '/');
  name = name ? name + 1 : dir;
  int rc = -1;
  char **protocols = NULL, **scenarios = NULL;
  size_t n_protocols = 0, cap_protocols = 0, n_scenarios = 0;
  char *config_dir = NULL, *root = NULL;
  struct strbuf rows = {0}, lines = {0};

  /* protocols.cfg: one name per line; commas, blanks and `protocols = a, b` are accepted too */
  char *ppath = path_join(dir, "protocols.cfg");
  char *ptext = file_read(ppath, NULL);
  if (!ptext) {
    errf(err, errlen, "%s: no protocols.cfg (one protocol per line: a package directory or the name of an extracted submission)", dir);
    free(ppath);
    goto out;
  }
  free(ppath);
  char *save = NULL;
  for (char *line = strtok_r(ptext, "\n", &save); line; line = strtok_r(NULL, "\n", &save)) {
    char *hash = strchr(line, '#');
    if (hash) *hash = 0;
    char *eq = strchr(line, '=');
    if (eq) line = eq + 1;
    char *save2 = NULL;
    for (char *w = strtok_r(line, ", \t\r", &save2); w; w = strtok_r(NULL, ", \t\r", &save2)) {
      VEC_RESERVE(protocols, n_protocols, cap_protocols);
      protocols[n_protocols++] = xstrdup(w);
    }
  }
  free(ptext);
  if (n_protocols == 0) {
    errf(err, errlen, "%s/protocols.cfg lists no protocol", dir);
    goto out;
  }
  for (size_t i = 0; i < n_protocols; i++) {
    char *pkg = resolve_protocol(protocols[i]);
    if (!pkg) {
      errf(err, errlen, "%s/protocols.cfg: %s is neither `toy` nor an extracted C package", dir, protocols[i]);
      goto out;
    }
    free(pkg);
  }
  /* scenario files: DIR/configuration, else DIR, else the repository's configuration/ */
  config_dir = path_join(dir, "configuration");
  n_scenarios = cfg_files(config_dir, &scenarios);
  if (n_scenarios == 0) {
    free(config_dir);
    config_dir = xstrdup(dir);
    n_scenarios = cfg_files(config_dir, &scenarios);
  }
  if (n_scenarios == 0) {
    free(config_dir);
    config_dir = xstrdup("configuration");
    n_scenarios = cfg_files(config_dir, &scenarios);
  }
  if (n_scenarios == 0) {
    errf(err, errlen, "%s: no scenario file (*.cfg)", dir);
    goto out;
  }
  root = path_join(results_root && *results_root ? results_root : "results", name);
  if (mkdir_p(root) != 0) {
    errf(err, errlen, "cannot create %s", root);
    goto out;
  }
  rc = 0;
  for (size_t pi = 0; pi < n_protocols && rc == 0; pi++) {
    for (size_t si = 0; si < n_scenarios && rc == 0; si++) {
      char *sname = xstrdup(scenarios[si]);
      sname[strlen(sname) - 4] = 0; /* drop ".cfg" */
      /* the protocol's directory name stands for it in paths and tables */
      const char *pshort = strrchr(protocols[pi], '/');
      pshort = pshort ? pshort + 1 : protocols[pi];
      char *out = xasprintf("%s/%s/%s", root, pshort, sname), *file = path_join(config_dir, scenarios[si]);
      if (!quiet) printf("== experiment %s: protocol %s, scenario %s ==\n", name, pshort, sname);
      struct cfg_pair *ov = xcalloc(n_overrides + 2, sizeof *ov);
      for (size_t k = 0; k < n_overrides; k++) ov[k] = overrides[k];
      ov[n_overrides] = (struct cfg_pair){(char *)"protocol_c", protocols[pi]};
      ov[n_overrides + 1] = (struct cfg_pair){(char *)"out", out};
      struct exp_ctx x = {.protocol = pshort, .scenario = sname, .rows = &rows, .lines = &lines};
      rc = sweep(file, ov, n_overrides + 2, quiet, exp_combo, &x, err, errlen);
      free(ov);
      free(out);
      free(file);
      free(sname);
    }
  }
  if (rc == 0) {
    struct strbuf csv = {0}, txt = {0};
    strbuf_addf(&csv, "protocol,scenario,%s\n%s", report_summary_header, rows.s ? rows.s : "");
    strbuf_addf(&txt, "experiment %s: %zu protocols, %zu scenario files (from %s/)\n", name, n_protocols, n_scenarios, config_dir);
    strbuf_addf(&txt, "  %-12s %-16s %-28s %9s %4s  %-13s %9s %9s %9s %9s\n", "protocol", "scenario", "label", "completed", "ok", "metric (s)", "mean", "ci95",
                "p50", "max");
    strbuf_add(&txt, lines.s ? lines.s : "");
    char *p1 = path_join(root, "summary.csv"), *p2 = path_join(root, "summary.txt");
    if (file_write(p1, csv.s) != 0 || file_write(p2, txt.s) != 0) rc = errf(err, errlen, "cannot write the experiment summary into %s", root);
    else if (!quiet) printf("%sexperiment summary written to %s and %s\n", txt.s, p2, p1);
    free(p1);
    free(p2);
    strbuf_free(&csv);
    strbuf_free(&txt);
  }
out:
  for (size_t i = 0; i < n_protocols; i++) free(protocols[i]);
  free(protocols);
  for (size_t i = 0; i < n_scenarios; i++) free(scenarios[i]);
  free(scenarios);
  free(config_dir);
  free(root);
  strbuf_free(&rows);
  strbuf_free(&lines);
  free(dir);
  return rc;
}
