/* Small helpers shared by the components: fatal errors, checked allocation, strings, files, time. */
#ifndef SIM_COMMON_UTIL_H
#define SIM_COMMON_UTIL_H

#include <stdarg.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

/* Prints "error: <message>" on stderr and exits with status 1. For errors of the user's input
 * (configuration, files); programming errors use assert. */
void sim_die(const char *fmt, ...) __attribute__((noreturn, format(printf, 1, 2)));

/* Allocation that aborts when memory is exhausted. */
void *xmalloc(size_t size);
void *xcalloc(size_t count, size_t size);
void *xrealloc(void *ptr, size_t size);
char *xstrdup(const char *s);
/* printf into a freshly allocated string. */
char *xasprintf(const char *fmt, ...) __attribute__((format(printf, 1, 2)));

/* Grows a dynamic array `v` of element type T with length variable `n` and capacity variable `cap` so
 * that one more element fits. */
#define VEC_RESERVE(v, n, cap)                                           \
  do {                                                                   \
    if ((n) >= (cap)) {                                                  \
      (cap) = (cap) ? 2 * (cap) : 16;                                    \
      (v) = xrealloc((v), (cap) * sizeof *(v));                          \
    }                                                                    \
  } while (0)

/* A growable string. */
struct strbuf {
  char *s; /* always NUL-terminated once something was added; NULL when empty */
  size_t len, cap;
};
void strbuf_add(struct strbuf *b, const char *s);
void strbuf_addn(struct strbuf *b, const char *s, size_t n);
void strbuf_addf(struct strbuf *b, const char *fmt, ...) __attribute__((format(printf, 2, 3)));
/* Appends s as a JSON string literal, with the quotes. */
void strbuf_add_json(struct strbuf *b, const char *s);
void strbuf_free(struct strbuf *b);

/* Strips leading and trailing blanks in place; returns the first non-blank character. */
char *str_trim(char *s);
bool str_starts(const char *s, const char *prefix);
bool str_ends(const char *s, const char *suffix);
bool str_eq(const char *a, const char *b);
/* Case-insensitive equality (ASCII). */
bool str_ieq(const char *a, const char *b);
/* Splits s in place at `sep` into at most `max` fields and returns their number; when there are more
 * separators than that, the rest of the string stays in the last field. An empty string has one empty
 * field. */
size_t str_split(char *s, char sep, char **parts, size_t max);

/* Creates the directory and its parents; 0 on success or if it exists, -1 otherwise. */
int mkdir_p(const char *path);
bool file_exists(const char *path);
bool dir_exists(const char *path);
/* The whole file as a NUL-terminated malloc'ed string (length in *len if not NULL); NULL on error. */
char *file_read(const char *path, size_t *len);
/* Writes the string to the file, replacing it; 0 or -1. */
int file_write(const char *path, const char *text);
/* "a/b" from "a" and "b" (malloc'ed); a alone when b is absolute is not handled: b must be relative. */
char *path_join(const char *a, const char *b);

/* Host clock, never mixed with simulated time (contract 1). */
int64_t wall_ns(void);
double wall_seconds(void);

#endif
