/* Runner (docs/architecture.md 3.8): the only controller. It decides what to run, derives the seeds of
 * every execution, builds and loads the protocol library, opens one session per scenario, instantiates
 * the adversary, the models and the observers, injects them into the engine, hands the records to
 * statistics, applies the stopping rule and gives the results to reporting. It interprets no parameter
 * of another component and computes nothing itself.
 *
 * Executions run in worker processes, `jobs` at a time. The parent never loads protocol code. Where
 * that code runs is the key `isolation`:
 *
 *   none       A worker loads the library, starts its runtime and runs the executions it was given.
 *              If it dies in an execution (a Lean panic exits the process, the watchdog stops a
 *              handler that does not return), that execution is reported with reason
 *              protocol_failure and a new worker continues with the rest.
 *   process    A worker runs the engine and loads nothing. For every execution it starts one node
 *   confined   host per node; a host that dies ends that execution as a protocol failure, and the
 *              worker goes on. `confined` hosts can reach nothing but the engine.
 *
 * No execution is dropped silently (contract 7). */
#ifndef SIM_RUNNER_H
#define SIM_RUNNER_H

#include "common/result.h"
#include "configuration_loader/config.h"
#include "statistics/stats.h"

/* Every typed parameter of one scenario. */
struct sim_params {
  struct cfg_committee committee;
  struct network_params network;
  struct size_params size;
  struct compute_params compute;
  struct func_params func;
  struct workload_params workload;
  struct scenario_params scenario;
  struct adversary_params adversary;
  struct observer_params observers;
  struct stats_profile profile;
  struct run_opts run;
};

/* Parses and validates every component's parameters once. 0, or -1 with a message. */
int sim_params_load(const struct cfg *c, struct sim_params *p, char *err);
void sim_params_free(struct sim_params *p);

/* The seeds of the SIM_STREAMS streams of execution k. */
void runner_seeds(uint64_t master, int k, uint64_t seeds[SIM_STREAMS]);

/* One execution in the calling process, with a protocol library that is already loaded and a session
 * that is already open. Used by the worker processes and by tests. `out_dir` is where a trace goes
 * (may be NULL when tracing is off). The record has its compliance verdict. */
struct protocol_lib;
struct protocol_session;
void runner_execute(struct protocol_lib *lib, struct protocol_session *session, const struct sim_params *p, int k,
                    const char *out_dir, struct result_run *out);

/* The same with the code of the protocol outside the calling process (key `isolation`): the process
 * loads no library, and every node of the execution is served by a node host started from `library`
 * (src/protocol_layer/driver/isolated.h). Check driver_isolated_take_setup_error() afterwards. */
void runner_execute_isolated(const char *library, const struct sim_params *p, int k, const char *out_dir, struct result_run *out);

/* The path of the protocol library for `protocol_c`: "toy" for the built-in toy protocol, otherwise
 * the library built (or found in the cache) for the package directory. malloc'ed; NULL with a message
 * on failure. */
char *runner_protocol_library(const struct run_opts *o, bool quiet, char *err, size_t errlen);

/* The results of one scenario, sorted by execution number. */
struct scenario_result {
  char *label;
  struct result_run *runs;
  struct run_metrics *metrics;
  size_t n;
};
void scenario_result_free(struct scenario_result *r);

/* Runs one scenario: first batch, stopping rule, files (scenario.cfg and the files of
 * src/reporting) in the scenario's output directory. Prints progress and the summary on stdout unless
 * `quiet`. Returns 0, or -1 with a message (an unusable configuration or protocol library; a failing
 * execution is a result, not an error). `out` may be NULL. */
int runner_run_scenario(const struct cfg *c, bool quiet, struct scenario_result *out, char *err, size_t errlen);

/* Runs every combination of the sweep lists of a configuration file (one scenario per combination,
 * each in its own directory under `out`) and writes the sweep's summary.csv there. */
int runner_run_sweep(const char *file, const struct cfg_pair *overrides, size_t n_overrides, bool quiet, char *err, size_t errlen);

/* Re-runs the executions `seeds` ("17" or "3,8") of a finished scenario from its scenario.cfg, with a
 * trace unless the overrides say otherwise, into <dir>/replay-<seeds>. */
int runner_replay(const char *dir, const char *seeds, const struct cfg_pair *overrides, size_t n_overrides, bool quiet, char *err,
                  size_t errlen);

/* Runs an experiment directory: every protocol of DIR/protocols.cfg on every scenario file (*.cfg of
 * DIR/configuration, or of DIR). Results go to <results_root>/<experiment>/<protocol>/<scenario>/, with
 * a summary.csv and a summary.txt comparing the protocols in <results_root>/<experiment>/. */
int runner_experiment(const char *dir, const char *results_root, const struct cfg_pair *overrides, size_t n_overrides, bool quiet,
                      char *err, size_t errlen);

#endif
