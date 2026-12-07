#include "protocol_layer/package/json.h"

#include <ctype.h>
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "common/util.h"

struct parser {
  const char *text, *p;
  char *err;
  size_t errlen;
  int depth;
};

static struct json *fail(struct parser *ps, const char *msg) {
  if (ps->err && ps->errlen && !ps->err[0]) snprintf(ps->err, ps->errlen, "JSON: %s at byte %zu", msg, (size_t)(ps->p - ps->text));
  return NULL;
}

static void skip_ws(struct parser *ps) {
  while (*ps->p == ' ' || *ps->p == '\t' || *ps->p == '\n' || *ps->p == '\r') ps->p++;
}

static struct json *node(enum json_type t) {
  struct json *j = xcalloc(1, sizeof *j);
  j->type = t;
  return j;
}

static int hex4(const char *p, unsigned *out) {
  unsigned v = 0;
  for (int i = 0; i < 4; i++) {
    char c = p[i];
    v <<= 4;
    if (c >= '0' && c <= '9') v |= (unsigned)(c - '0');
    else if (c >= 'a' && c <= 'f') v |= (unsigned)(c - 'a' + 10);
    else if (c >= 'A' && c <= 'F') v |= (unsigned)(c - 'A' + 10);
    else return -1;
  }
  *out = v;
  return 0;
}

static void put_utf8(struct strbuf *b, unsigned cp) {
  char u[4];
  size_t n;
  if (cp < 0x80) u[0] = (char)cp, n = 1;
  else if (cp < 0x800) u[0] = (char)(0xc0 | cp >> 6), u[1] = (char)(0x80 | (cp & 0x3f)), n = 2;
  else if (cp < 0x10000) u[0] = (char)(0xe0 | cp >> 12), u[1] = (char)(0x80 | ((cp >> 6) & 0x3f)), u[2] = (char)(0x80 | (cp & 0x3f)), n = 3;
  else
    u[0] = (char)(0xf0 | cp >> 18), u[1] = (char)(0x80 | ((cp >> 12) & 0x3f)), u[2] = (char)(0x80 | ((cp >> 6) & 0x3f)),
    u[3] = (char)(0x80 | (cp & 0x3f)), n = 4;
  strbuf_addn(b, u, n);
}

/* Parses a string literal at ps->p (which points at the opening quote); returns a malloc'ed string. */
static char *parse_string(struct parser *ps) {
  struct strbuf b = {0};
  strbuf_addn(&b, "", 0);
  ps->p++;
  for (;;) {
    unsigned char c = (unsigned char)*ps->p;
    if (c == 0 || c < 0x20) {
      strbuf_free(&b);
      fail(ps, "unterminated string");
      return NULL;
    }
    if (c == '"') {
      ps->p++;
      return b.s;
    }
    if (c != '\\') {
      const char *start = ps->p;
      while ((unsigned char)*ps->p >= 0x20 && *ps->p != '"' && *ps->p != '\\') ps->p++;
      strbuf_addn(&b, start, (size_t)(ps->p - start));
      continue;
    }
    ps->p++;
    char e = *ps->p++;
    switch (e) {
      case '"': strbuf_addn(&b, "\"", 1); break;
      case '\\': strbuf_addn(&b, "\\", 1); break;
      case '/': strbuf_addn(&b, "/", 1); break;
      case 'b': strbuf_addn(&b, "\b", 1); break;
      case 'f': strbuf_addn(&b, "\f", 1); break;
      case 'n': strbuf_addn(&b, "\n", 1); break;
      case 'r': strbuf_addn(&b, "\r", 1); break;
      case 't': strbuf_addn(&b, "\t", 1); break;
      case 'u': {
        unsigned cp;
        if (hex4(ps->p, &cp) < 0) goto bad;
        ps->p += 4;
        if (cp >= 0xd800 && cp < 0xdc00 && ps->p[0] == '\\' && ps->p[1] == 'u') {
          unsigned lo;
          if (hex4(ps->p + 2, &lo) == 0 && lo >= 0xdc00 && lo < 0xe000) {
            cp = 0x10000 + ((cp - 0xd800) << 10) + (lo - 0xdc00);
            ps->p += 6;
          }
        }
        put_utf8(&b, cp);
        break;
      }
      default: goto bad;
    }
  }
bad:
  strbuf_free(&b);
  fail(ps, "bad escape in string");
  return NULL;
}

static struct json *parse_value(struct parser *ps);

static void add_item(struct json *j, size_t *cap, struct json *v) {
  if (j->n == *cap) {
    *cap = *cap ? 2 * *cap : 8;
    j->items = xrealloc(j->items, *cap * sizeof *j->items);
    if (j->type == JSON_OBJECT) j->keys = xrealloc(j->keys, *cap * sizeof *j->keys);
  }
  j->items[j->n++] = v;
}

static struct json *parse_value(struct parser *ps) {
  skip_ws(ps);
  char c = *ps->p;
  if (++ps->depth > 200) return fail(ps, "nesting too deep");
  struct json *j = NULL;
  if (c == '{' || c == '[') {
    bool obj = c == '{';
    char close = obj ? '}' : ']';
    j = node(obj ? JSON_OBJECT : JSON_ARRAY);
    size_t cap = 0;
    ps->p++;
    skip_ws(ps);
    if (*ps->p == close) {
      ps->p++;
    } else {
      for (;;) {
        char *key = NULL;
        if (obj) {
          skip_ws(ps);
          if (*ps->p != '"') {
            fail(ps, "expected a key");
            goto err;
          }
          key = parse_string(ps);
          if (!key) goto err;
          skip_ws(ps);
          if (*ps->p != ':') {
            free(key);
            fail(ps, "expected ':'");
            goto err;
          }
          ps->p++;
        }
        struct json *v = parse_value(ps);
        if (!v) {
          free(key);
          goto err;
        }
        add_item(j, &cap, v);
        if (obj) j->keys[j->n - 1] = key;
        skip_ws(ps);
        if (*ps->p == ',') {
          ps->p++;
          continue;
        }
        if (*ps->p == close) {
          ps->p++;
          break;
        }
        fail(ps, obj ? "expected ',' or '}'" : "expected ',' or ']'");
        goto err;
      }
    }
  } else if (c == '"') {
    char *s = parse_string(ps);
    if (!s) goto err;
    j = node(JSON_STRING);
    j->string = s;
  } else if (!strncmp(ps->p, "true", 4)) {
    j = node(JSON_BOOL), j->boolean = true, ps->p += 4;
  } else if (!strncmp(ps->p, "false", 5)) {
    j = node(JSON_BOOL), ps->p += 5;
  } else if (!strncmp(ps->p, "null", 4)) {
    j = node(JSON_NULL), ps->p += 4;
  } else if (c == '-' || (c >= '0' && c <= '9')) {
    char *end;
    errno = 0;
    double v = strtod(ps->p, &end);
    if (end == ps->p) return fail(ps, "bad number");
    j = node(JSON_NUMBER), j->number = v, ps->p = end;
  } else {
    return fail(ps, c ? "unexpected character" : "unexpected end of document");
  }
  ps->depth--;
  return j;
err:
  json_free(j);
  return NULL;
}

struct json *json_parse(const char *text, char *err, size_t errlen) {
  struct parser ps = {text, text, err, errlen, 0};
  if (err && errlen) err[0] = 0;
  struct json *j = parse_value(&ps);
  if (!j) return NULL;
  skip_ws(&ps);
  if (*ps.p) {
    json_free(j);
    return fail(&ps, "text after the document");
  }
  return j;
}

void json_free(struct json *j) {
  if (!j) return;
  for (size_t i = 0; i < j->n; i++) {
    json_free(j->items[i]);
    if (j->keys) free(j->keys[i]);
  }
  free(j->items);
  free(j->keys);
  free(j->string);
  free(j);
}

const struct json *json_get(const struct json *j, const char *key) {
  if (!j || j->type != JSON_OBJECT) return NULL;
  for (size_t i = 0; i < j->n; i++)
    if (!strcmp(j->keys[i], key)) return j->items[i];
  return NULL;
}

const char *json_str(const struct json *j) { return j && j->type == JSON_STRING ? j->string : NULL; }
bool json_bool(const struct json *j, bool dflt) { return j && j->type == JSON_BOOL ? j->boolean : dflt; }
double json_num(const struct json *j, double dflt) { return j && j->type == JSON_NUMBER ? j->number : dflt; }
size_t json_len(const struct json *j) { return j && j->type == JSON_ARRAY ? j->n : 0; }
const struct json *json_at(const struct json *j, size_t i) { return j && j->type == JSON_ARRAY && i < j->n ? j->items[i] : NULL; }
