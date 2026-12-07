/* C packages (docs/architecture.md 3.2.3): the simulator's input.
 *
 * A package is a directory written by extraction/extract_c.py: MANIFEST.json and one C file per Lean
 * module of the import closure of the export module. package_build checks it and turns it into a
 * protocol library (the shared object the driver loads):
 *
 *   1. read the manifest; it must say `closed: true`, name a root initializer, list all seventeen
 *      `sim_*` entry points, and come from the Lean version of the toolchain whose runtime is linked;
 *   2. hash every file and compare with the manifest: a package is never edited;
 *   3. compile every C file (objects are cached by content, compiler and flags, so the modules shared
 *      by all protocols are compiled once) and the glue (driver/lean_glue.c);
 *   4. link the objects with the toolchain's runtime libraries, refusing undefined symbols.
 *
 * The library itself is cached under a key derived from every object, so a second run of the same
 * package only does steps 1 and 2. Nothing in a package is read or transformed in any other way. */
#ifndef SIM_PACKAGE_H
#define SIM_PACKAGE_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#define PACKAGE_ENTRY_POINTS 17
/* "sim_session_new", "sim_node_init", ... : the exported functions of the export module. */
extern const char *const package_entry_points[PACKAGE_ENTRY_POINTS];

struct package_opts {
  const char *dir;         /* the package directory */
  const char *lean_prefix; /* Lean toolchain directory; NULL or "" = $LEAN_PREFIX, else `lean --print-prefix` */
  const char *cc;          /* C compiler; NULL or "" = cc */
  const char *cache;       /* cache directory; NULL or "" = build/cache */
  int jobs;                /* parallel compiler processes; <= 0 = number of processors */
  bool quiet;              /* no progress lines on stderr */
  const char *memoize;     /* C symbols of the package to cache, separated by commas; NULL or "" = none (see package.c) */
};

struct package_info {
  char *root_module;      /* e.g. Contest.Adapter */
  char *root_initializer; /* e.g. initialize_contest_Contest_Adapter */
  char *lean_version;     /* the manifest's toolchain line */
  char *submission;       /* name of the staged submission, "" if the manifest has none */
  char *lean_prefix;      /* the toolchain directory that was used */
  size_t n_files;
  int64_t total_bytes;
  size_t compiled; /* objects compiled by this call */
  size_t cached;   /* objects found in the cache */
  bool linked;     /* the library was linked by this call (false: found in the cache) */
  char *library;   /* path of the protocol library */
  double seconds;  /* host time of the call */
};

/* Steps 1 and 2 only. Returns 0, or -1 with a message in err. `lean_prefix` may be NULL to skip the
 * toolchain version check. On success *info has the manifest fields (library is NULL). */
int package_verify(const char *dir, const char *lean_prefix, struct package_info *info, char *err, size_t errlen);

/* All four steps. Returns 0 and fills *info, or -1 with a message in err. Compiler output goes to
 * <cache>/build.log. */
int package_build(const struct package_opts *o, struct package_info *info, char *err, size_t errlen);

void package_info_free(struct package_info *info);

/* The toolchain directory to use: `given` if not empty, else $LEAN_PREFIX, else the output of
 * `lean --print-prefix`. A malloc'ed string, or NULL if none is found. */
char *package_find_lean_prefix(const char *given);

#endif
