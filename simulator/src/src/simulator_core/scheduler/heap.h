/* Scheduler (docs/architecture.md 3.7.1): a binary min-heap of (time, sequence number, payload).
 * Events at the same time come out in insertion order, which is what makes simultaneous events
 * deterministic. The heap is generic in the payload and knows nothing about nodes or models. */
#ifndef SIM_HEAP_H
#define SIM_HEAP_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#include "common/units.h"

struct heap;

/* A heap whose payloads are `payload_size` bytes each, copied in and out. */
struct heap *heap_create(size_t payload_size);
void heap_destroy(struct heap *h);
/* Inserts a copy of *payload at time t; returns its sequence number (0, 1, 2, ...). */
uint64_t heap_push(struct heap *h, sim_time t, const void *payload);
/* Removes the earliest entry; false when the heap is empty. Either output pointer may be NULL. */
bool heap_pop(struct heap *h, sim_time *t, void *payload);
/* Time of the earliest entry; false when the heap is empty. */
bool heap_peek(const struct heap *h, sim_time *t);
size_t heap_size(const struct heap *h);
/* Calls fn on every payload still in the heap, in no particular order (to release what they own). */
void heap_each(struct heap *h, void (*fn)(void *payload, void *ctx), void *ctx);

#endif
