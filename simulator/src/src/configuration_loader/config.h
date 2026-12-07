/* Configuration loader (docs/architecture.md 3.1). One master configuration file, plus command-line
 * overrides, selects every option of every component. Three layers:
 *
 *   text    `key = value` lines, `#` comments; a value `{a, b, c}` is a sweep list
 *   table   string -> string (struct cfg), with a registry that gives every key its component, its
 *           default and a description; written back as scenario.cfg for replay
 *   params  one typed struct per component, parsed and validated once at start-up (the cfg_* builders)
 *
 * Components never see the table: the runner calls the builders and hands every component its own
 * struct. A builder reads only the keys of its component.
 *
 * Every function that can fail returns 0 on success and -1 on failure, with a message that names the
 * key and the offending value in `err` (a buffer of CFG_ERR bytes). */
#ifndef SIM_CONFIG_H
#define SIM_CONFIG_H

#include <stdio.h>

#include "adversary/adversary.h"
#include "observers/observers.h"
#include "resource_models/compute/compute.h"
#include "resource_models/functionality/func.h"
#include "resource_models/network/network.h"
#include "resource_models/size/size.h"
#include "runner/run_opts.h"
#include "scenario_layer/scenario/scenario.h"
#include "scenario_layer/workload/workload.h"
#include "statistics/stats.h"

#define CFG_ERR 256

/* ---- registry ---- */

struct cfg_key {
  const char *key;
  const char *def;       /* default value */
  const char *component; /* runner, profile, workload, network, compute, functionality, scenario, adversary,
                            observers */
  const char *doc;
};
extern const struct cfg_key cfg_registry[];
extern const size_t cfg_registry_len;
/* The registry entry of a key, or NULL. */
const struct cfg_key *cfg_lookup(const char *key);
/* Every parameter with its default and description, grouped by component (`sim params`). */
void cfg_print_registry(FILE *f);

/* ---- table ---- */

struct cfg;
/* A table holding the default of every key. */
struct cfg *cfg_new(void);
struct cfg *cfg_copy(const struct cfg *c);
void cfg_free(struct cfg *c);
/* Sets a key (the value is trimmed and copied). Fails for a key that is not in the registry, and for
 * a value that a `key = value` line cannot hold, so that cfg_save always writes a file that reads
 * back the same: a value containing '#' or a line break, or shaped like a sweep list "{...}". */
int cfg_set(struct cfg *c, const char *key, const char *value, char *err);
/* The value of a registered key; aborts for an unregistered one (a programming error). */
const char *cfg_get(const struct cfg *c, const char *key);
/* Writes every key as `key = value`, grouped by component, in registry order: a file that
 * cfg_load_file reads back to the same table. */
int cfg_save(const struct cfg *c, const char *path);

/* ---- text ---- */

struct cfg_pair {
  char *key, *value;
};
/* The `key = value` lines of a file, in order. */
int cfg_parse_file(const char *path, struct cfg_pair **pairs, size_t *n, char *err);
void cfg_pairs_free(struct cfg_pair *pairs, size_t n);
/* If `value` is a sweep list "{a, b, c}", returns its elements (commas inside double quotes do not
 * split; the quotes are removed) as a malloc'ed array of malloc'ed strings and their number;
 * otherwise returns 0 and leaves *values NULL. "{}" is a list with the one element "". */
size_t cfg_sweep_values(const char *value, char ***values);
void cfg_strings_free(char **values, size_t n);
/* Loads a file into the table. Outside a sweep a list contributes its first element. */
int cfg_load_file(struct cfg *c, const char *path, char *err);

/* Command line: `--config FILE` (repeatable), `--key value`, `--key=value`, a bare `--key` for a
 * registered key means `true`; everything else is positional. Every element of argv is an argument:
 * the caller skips the program name and the command (argv[0] is not skipped here). Keys given with a
 * value are not checked against the registry here; cfg_from_cli and cfg_expand_sweep refuse unknown
 * ones. */
struct cfg_cli {
  char **files;
  size_t n_files;
  struct cfg_pair *overrides;
  size_t n_overrides;
  char **positional;
  size_t n_positional;
};
int cfg_parse_cli(int argc, char **argv, struct cfg_cli *out, char *err);
void cfg_cli_free(struct cfg_cli *cli);
/* Defaults, then the files in order, then the overrides. */
int cfg_from_cli(const struct cfg_cli *cli, struct cfg **out, char *err);

/* A sweep: the cartesian product of the lists of a file, in file order (the first list varies
 * slowest). Each combination is a table (defaults, the file with that combination, then the overrides)
 * and a label "key=value;key=value" over the swept keys ("scenario" when the file has no list; an
 * empty value is written "none"). The overrides win over the file, also over its lists. */
struct cfg_combo {
  struct cfg *cfg;
  char *label;
  struct cfg_pair *swept; /* the swept keys with this combination's values */
  size_t n_swept;
};
int cfg_expand_sweep(const char *path, const struct cfg_pair *overrides, size_t n_overrides, struct cfg_combo **combos,
                     size_t *n, char *err);
void cfg_combos_free(struct cfg_combo *combos, size_t n);

/* ---- params ---- */

/* The committee of a scenario: the standard Byzantine committee of the fault bound f (key f, an
 * integer >= 1). It has n = 3f + 1 participants; every set of q = 2f + 1 of them is a quorum and every
 * set of w = f + 1 of them a weak quorum. */
struct cfg_committee {
  int n, f, q, w;
  int samples; /* 0: the enumerated committee; otherwise the number of sampled quorums and weak quorums */
};
int cfg_committee(const struct cfg *c, struct cfg_committee *out, char *err);
/* Evaluates an integer expression over the variables f and n (the key faulty_count; exposed for
 * tests): sums and differences of terms, a term being an integer, a variable, or an integer directly
 * followed by (or multiplied with `*`) a variable: "f", "2*f+1", "n-2f-1", "2". */
int cfg_eval_expr(const char *expr, int64_t f, int64_t n, int64_t *out);

int cfg_network(const struct cfg *c, struct network_params *out, char *err);
int cfg_size(const struct cfg *c, struct size_params *out, char *err);
int cfg_compute(const struct cfg *c, struct compute_params *out, char *err);
int cfg_func(const struct cfg *c, struct func_params *out, char *err);
int cfg_workload(const struct cfg *c, struct workload_params *out, char *err);
/* n is needed to size the per-node tables. Release with cfg_scenario_free. */
int cfg_scenario(const struct cfg *c, int n, struct scenario_params *out, char *err);
void cfg_scenario_free(struct scenario_params *p);
/* n and f resolve "f" and check node ids. Release with cfg_adversary_free. */
int cfg_adversary(const struct cfg *c, int n, int f, struct adversary_params *out, char *err);
void cfg_adversary_free(struct adversary_params *p);
int cfg_observers(const struct cfg *c, struct observer_params *out, char *err);
int cfg_profile(const struct cfg *c, struct stats_profile *out, char *err);
/* Release with cfg_run_free. */
int cfg_run(const struct cfg *c, struct run_opts *out, char *err);
void cfg_run_free(struct run_opts *o);

#endif
