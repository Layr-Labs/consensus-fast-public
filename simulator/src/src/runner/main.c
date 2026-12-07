/* Command-line entry point of the simulator. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "common/util.h"
#include "configuration_loader/config.h"
#include "protocol_layer/driver/isolated.h"
#include "protocol_layer/package/package.h"
#include "runner/runner.h"

static const char usage[] =
    "sim - discrete-event latency simulator for Lean-specified consensus protocols\n"
    "\n"
    "usage:\n"
    "  sim run [--config FILE]... [--key value]...   run one scenario\n"
    "  sim sweep FILE [--key value]...               run every combination of the {a, b, c} lists of FILE\n"
    "  sim experiment DIR [--key value]...           run every protocol of DIR/protocols.cfg on every scenario file of DIR\n"
    "  sim replay --out DIR --seeds K [--key value]  re-run execution K of a finished scenario, with a trace\n"
    "  sim build [--protocol_c DIR] [--key value]... build (or find in the cache) the protocol library of a C package\n"
    "  sim params                                    list every parameter with its default, by component\n"
    "\n"
    "A scenario is described by `key = value` lines in a configuration file (see configuration/) and by\n"
    "--key value options, which win over the files. The protocol is the key protocol_c: the directory of\n"
    "an extracted C package (extraction/extract_submission.sh), or `toy` for the built-in toy protocol.\n"
    "Results are written to the directory named by the key out.\n";

static const char *override_of(const struct cfg_cli *cli, const char *key) {
  const char *v = NULL;
  for (size_t i = 0; i < cli->n_overrides; i++)
    if (!strcmp(cli->overrides[i].key, key)) v = cli->overrides[i].value;
  return v;
}

int main(int argc, char **argv) {
  if (argc < 2 || !strcmp(argv[1], "help") || !strcmp(argv[1], "--help") || !strcmp(argv[1], "-h")) {
    fputs(usage, stdout);
    return argc < 2 ? 2 : 0;
  }
  const char *cmd = argv[1];
  /* not a command of the user: the simulator starts itself this way to serve one node of an
   * execution (key isolation) */
  if (!strcmp(cmd, "protocol-host")) return driver_host_main(argc - 2, argv + 2);
  char err[1024] = "", cerr[CFG_ERR] = "";
  if (!strcmp(cmd, "params")) {
    cfg_print_registry(stdout);
    return 0;
  }
  struct cfg_cli cli;
  if (cfg_parse_cli(argc - 2, argv + 2, &cli, cerr) != 0) sim_die("%s", cerr);
  int rc = 0;
  if (!strcmp(cmd, "run")) {
    struct cfg *c = NULL;
    if (cli.n_positional) sim_die("run takes no positional argument (got `%s`); use --config FILE", cli.positional[0]);
    if (cfg_from_cli(&cli, &c, cerr) != 0) sim_die("%s", cerr);
    rc = runner_run_scenario(c, false, NULL, err, sizeof err);
    cfg_free(c);
  } else if (!strcmp(cmd, "sweep")) {
    if (cli.n_positional != 1 || cli.n_files) sim_die("sweep needs exactly one configuration file");
    rc = runner_run_sweep(cli.positional[0], cli.overrides, cli.n_overrides, false, err, sizeof err);
  } else if (!strcmp(cmd, "experiment")) {
    if (cli.n_positional != 1 || cli.n_files) sim_die("experiment needs exactly one experiment directory");
    rc = runner_experiment(cli.positional[0], "results", cli.overrides, cli.n_overrides, false, err, sizeof err);
  } else if (!strcmp(cmd, "replay")) {
    const char *dir = override_of(&cli, "out"), *seeds = override_of(&cli, "seeds");
    if (!dir || !seeds) sim_die("replay needs --out DIR (a finished scenario) and --seeds K");
    rc = runner_replay(dir, seeds, cli.overrides, cli.n_overrides, false, err, sizeof err);
  } else if (!strcmp(cmd, "build")) {
    struct cfg *c = NULL;
    struct run_opts o;
    if (cfg_from_cli(&cli, &c, cerr) != 0 || cfg_run(c, &o, cerr) != 0) sim_die("%s", cerr);
    char *lib = runner_protocol_library(&o, false, err, sizeof err);
    if (lib) printf("%s\n", lib);
    else rc = -1;
    free(lib);
    cfg_run_free(&o);
    cfg_free(c);
  } else {
    fprintf(stderr, "unknown command: %s\n\n", cmd);
    fputs(usage, stderr);
    cfg_cli_free(&cli);
    return 2;
  }
  cfg_cli_free(&cli);
  if (rc != 0) sim_die("%s", err);
  return 0;
}
