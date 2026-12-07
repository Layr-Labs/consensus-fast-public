/* Tests of the package component that need no Lean toolchain: the JSON reader, and the checks a
 * package must pass before it is built (manifest, closedness, entry points, root initializer,
 * toolchain version, file hashes). The build itself is tested on a real package by
 * src/protocol_layer/export_module/simulator/tests/test_adapter.c. */
#include "common/hash.h"
#include "common/test_util.h"
#include "common/util.h"
#include "protocol_layer/package/json.h"
#include "protocol_layer/package/package.h"

static void test_json(void) {
  T_SECTION("json");
  char err[128];
  struct json *j = json_parse("{\"a\": 1, \"b\": [true, false, null, -2.5e1, \"x\\n\\u00e9\\\"\"], \"c\": {\"d\": \"e\"}, \"\": {}} ", err, sizeof err);
  T_CHECK("a document parses", j != NULL);
  T_CHECK("numbers", json_num(json_get(j, "a"), 0) == 1 && json_num(json_at(json_get(j, "b"), 3), 0) == -25);
  T_CHECK("booleans and null", json_bool(json_at(json_get(j, "b"), 0), false) && !json_bool(json_at(json_get(j, "b"), 1), true) &&
                                   json_at(json_get(j, "b"), 2)->type == JSON_NULL);
  T_CHECK_STR("string escapes, including \\u", json_str(json_at(json_get(j, "b"), 4)), "x\n\xc3\xa9\"");
  T_CHECK_STR("nested objects", json_str(json_get(json_get(j, "c"), "d")), "e");
  T_CHECK("the empty key and the empty object", json_get(j, "") && json_get(j, "")->type == JSON_OBJECT && json_get(j, "")->n == 0);
  T_CHECK("array length and bounds", json_len(json_get(j, "b")) == 5 && json_at(json_get(j, "b"), 5) == NULL && json_len(json_get(j, "a")) == 0);
  T_CHECK("accessors tolerate missing and mistyped values", json_get(j, "zz") == NULL && json_str(json_get(j, "a")) == NULL && json_str(NULL) == NULL &&
                                                                json_num(json_get(j, "c"), 7) == 7 && json_bool(NULL, true) && json_get(json_get(j, "a"), "x") == NULL);
  json_free(j);
  j = json_parse("\"\\ud83d\\ude00\"", err, sizeof err);
  T_CHECK_STR("a surrogate pair becomes one UTF-8 character", json_str(j), "\xf0\x9f\x98\x80");
  json_free(j);
  j = json_parse(" [ ] ", err, sizeof err);
  T_CHECK("an empty array", j && j->type == JSON_ARRAY && j->n == 0);
  json_free(j);
  const char *bad[] = {"", "{", "[1,", "{\"a\" 1}", "{\"a\":}", "[1 2]", "\"abc", "\"a\\q\"", "tru", "{} x", "[\"a\":1]", "{1:2}", "-", "\"\\u12g4\""};
  bool all_bad = true;
  for (size_t i = 0; i < sizeof bad / sizeof *bad; i++) {
    err[0] = 0;
    struct json *b = json_parse(bad[i], err, sizeof err);
    if (b || !strstr(err, "JSON")) {
      all_bad = false;
      printf("    accepted: %s\n", bad[i]);
    }
    json_free(b);
  }
  T_CHECK("14 malformed documents are rejected with a message", all_bad);
  struct strbuf deep = {0};
  for (int i = 0; i < 1000; i++) strbuf_add(&deep, "[");
  T_CHECK("absurd nesting is rejected, not a stack overflow", json_parse(deep.s, err, sizeof err) == NULL);
  strbuf_free(&deep);
}

/* Writes a package with two C files into dir. `edit` selects what is wrong with it. */
enum flaw { OK, NOT_CLOSED, NO_ENTRY, EDITED, MISSING_FILE, BAD_INIT, NO_FILES, BAD_FORMAT, ESCAPING_PATH, OTHER_VERSION };

static void make_package(const char *dir, enum flaw flaw) {
  char *cdir = path_join(dir, "c/contest/Contest"), *ddir = path_join(dir, "c/mathlib/Mathlib");
  mkdir_p(cdir);
  mkdir_p(ddir);
  char *f1 = path_join(dir, "c/contest/Contest/Adapter.c"), *f2 = path_join(dir, "c/mathlib/Mathlib/Init.c");
  file_write(f1, "int adapter;\n");
  file_write(f2, "int init;\n");
  char h1[65], h2[65];
  sha256_file_hex(f1, h1);
  sha256_file_hex(f2, h2);
  if (flaw == EDITED) file_write(f2, "int init = 1; /* edited after extraction */\n");
  if (flaw == MISSING_FILE) unlink(f2);
  struct strbuf m = {0};
  strbuf_addf(&m, "{\n \"format\": %d,\n \"closed\": %s,\n \"missing_modules\": [%s],\n", flaw == BAD_FORMAT ? 2 : 1,
              flaw == NOT_CLOSED ? "false" : "true", flaw == NOT_CLOSED ? "\"Mathlib.Logic.Basic\"" : "");
  strbuf_addf(&m, " \"root_module\": \"Contest.Adapter\",\n \"root_package\": \"contest\",\n \"root_initializer\": \"%s\",\n",
              flaw == BAD_INIT ? "initialize_x; rm -rf /" : "initialize_contest_Contest_Adapter");
  strbuf_addf(&m, " \"toolchain\": {\"lean_version\": \"Lean (version %s, x86_64-unknown-linux-gnu, commit abc, Release)\"},\n",
              flaw == OTHER_VERSION ? "4.99.0" : "4.35.0");
  strbuf_add(&m, " \"submission\": {\"name\": \"Demo\"},\n \"entry_points\": [");
  for (int k = 0; k < PACKAGE_ENTRY_POINTS; k++) {
    if (flaw == NO_ENTRY && k == 9) continue;
    strbuf_addf(&m, "%s{\"module\": \"Contest.Adapter\", \"symbol\": \"%s\"}", m.s[m.len - 1] == '[' ? "" : ", ", package_entry_points[k]);
  }
  strbuf_add(&m, "],\n \"files\": [");
  if (flaw != NO_FILES) {
    strbuf_addf(&m, "{\"module\": \"Contest.Adapter\", \"package\": \"contest\", \"file\": \"c/contest/Contest/Adapter.c\", \"bytes\": 13, \"sha256\": \"%s\"},", h1);
    strbuf_addf(&m, "{\"module\": \"Mathlib.Init\", \"package\": \"mathlib\", \"file\": \"%s\", \"bytes\": 10, \"sha256\": \"%s\"}",
                flaw == ESCAPING_PATH ? "c/../../etc/passwd" : "c/mathlib/Mathlib/Init.c", h2);
  }
  strbuf_add(&m, "]\n}\n");
  char *mp = path_join(dir, "MANIFEST.json");
  file_write(mp, m.s);
  strbuf_free(&m);
  free(mp);
  free(f1);
  free(f2);
  free(cdir);
  free(ddir);
}

static bool rejected(const char *base, const char *name, enum flaw flaw, const char *lean_prefix, const char *needle) {
  char *dir = path_join(base, name);
  make_package(dir, flaw);
  struct package_info info;
  char err[400] = "";
  int rc = package_verify(dir, lean_prefix, &info, err, sizeof err);
  bool ok = rc == -1 && strstr(err, needle) != NULL;
  if (!ok) printf("    %s: rc=%d err=\"%s\"\n", name, rc, err);
  if (rc == 0) package_info_free(&info);
  free(dir);
  return ok;
}

static void test_verify(void) {
  T_SECTION("package: the checks before a build");
  const char *base = t_temp_dir("simc-package");
  char err[400];
  struct package_info info;
  /* a stand-in for a toolchain directory: only the version header is read by the version check */
  char *prefix = path_join(base, "lean"), *vdir = path_join(base, "lean/include/lean"), *vh = path_join(base, "lean/include/lean/version.h");
  mkdir_p(vdir);
  file_write(vh, "#pragma once\n#define LEAN_VERSION_MAJOR 4\n#define LEAN_VERSION_STRING \"4.35.0\"\n");

  char *good = path_join(base, "good");
  make_package(good, OK);
  T_CHECK("a well-formed package passes", package_verify(good, prefix, &info, err, sizeof err) == 0);
  T_CHECK("the manifest fields are reported", !strcmp(info.root_module, "Contest.Adapter") && !strcmp(info.root_initializer, "initialize_contest_Contest_Adapter") &&
                                                  !strcmp(info.submission, "Demo") && info.n_files == 2 && info.total_bytes == 23 && info.library == NULL &&
                                                  strstr(info.lean_version, "4.35.0") != NULL);
  package_info_free(&info);
  T_CHECK("without a toolchain directory the version check is skipped", package_verify(good, NULL, &info, err, sizeof err) == 0);
  package_info_free(&info);
  free(good);

  T_CHECK("a directory without a manifest", package_verify(base, NULL, &info, err, sizeof err) == -1 && strstr(err, "manifest") != NULL);
  T_CHECK("a package that is not closed", rejected(base, "open", NOT_CLOSED, prefix, "not closed"));
  T_CHECK("a package without one of the entry points", rejected(base, "noentry", NO_ENTRY, prefix, "no entry point sim_asks_reconstruct"));
  T_CHECK("a file edited after extraction", rejected(base, "edited", EDITED, prefix, "does not match its hash"));
  T_CHECK("a missing file", rejected(base, "missing", MISSING_FILE, prefix, "cannot read"));
  T_CHECK("a root initializer that is not an identifier", rejected(base, "badinit", BAD_INIT, prefix, "not a C identifier"));
  T_CHECK("a manifest without files", rejected(base, "nofiles", NO_FILES, prefix, "lists no file"));
  T_CHECK("an unknown manifest format", rejected(base, "format", BAD_FORMAT, prefix, "format"));
  T_CHECK("a file path that leaves the package", rejected(base, "escape", ESCAPING_PATH, prefix, "malformed file entry"));
  T_CHECK("a package of another Lean version", rejected(base, "version", OTHER_VERSION, prefix, "4.99.0"));
  T_CHECK("a toolchain directory without headers", rejected(base, "noheaders", OK, base, "not a Lean toolchain"));

  T_SECTION("package: build errors are reported, not fatal");
  char *pkg = path_join(base, "good");
  struct package_opts o = {.dir = pkg, .lean_prefix = prefix, .cache = xasprintf("%s/cache", base), .quiet = true};
  T_CHECK("a toolchain directory without a runtime", package_build(&o, &info, err, sizeof err) == -1 && strstr(err, "not a Lean toolchain") != NULL);
  free((char *)o.cache);
  free(pkg);
  free(prefix);
  free(vdir);
  free(vh);

  T_SECTION("package: finding the toolchain");
  char *p = package_find_lean_prefix("/opt/lean");
  T_CHECK_STR("a given directory wins", p, "/opt/lean");
  free(p);
  setenv("LEAN_PREFIX", "/from/env", 1);
  p = package_find_lean_prefix("");
  T_CHECK_STR("then $LEAN_PREFIX", p, "/from/env");
  free(p);
  p = package_find_lean_prefix(NULL);
  T_CHECK_STR("NULL is like empty", p, "/from/env");
  free(p);
  T_CHECK_STR("first and last entry point", package_entry_points[0], "sim_session_new");
  T_CHECK_STR("seventeen of them", package_entry_points[16], "sim_mark_returned");
}

int main(void) {
  test_json();
  test_verify();
  return T_DONE();
}
