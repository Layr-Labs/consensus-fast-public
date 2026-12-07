/* A small JSON reader, enough for the manifest of a C package (docs/architecture.md 3.2.3): the whole
 * document is parsed into a tree. Numbers are kept as doubles; strings are decoded to UTF-8. */
#ifndef SIM_JSON_H
#define SIM_JSON_H

#include <stdbool.h>
#include <stddef.h>

enum json_type { JSON_NULL, JSON_BOOL, JSON_NUMBER, JSON_STRING, JSON_ARRAY, JSON_OBJECT };

struct json {
  enum json_type type;
  bool boolean;
  double number;
  char *string;        /* JSON_STRING */
  struct json **items; /* JSON_ARRAY: the elements; JSON_OBJECT: the values */
  char **keys;         /* JSON_OBJECT: the keys, in document order */
  size_t n;
};

/* Parses a complete document. Returns NULL with a message (with the byte offset) in err on failure. */
struct json *json_parse(const char *text, char *err, size_t errlen);
void json_free(struct json *j);

/* The value of `key` in an object; NULL if j is not an object or has no such key. */
const struct json *json_get(const struct json *j, const char *key);
/* The string of a string value; NULL for anything else (including a NULL argument). */
const char *json_str(const struct json *j);
/* Typed accessors with a default for a missing or mistyped value. */
bool json_bool(const struct json *j, bool dflt);
double json_num(const struct json *j, double dflt);
/* Number of elements of an array (0 for anything else) and element i (NULL out of range). */
size_t json_len(const struct json *j);
const struct json *json_at(const struct json *j, size_t i);

#endif
