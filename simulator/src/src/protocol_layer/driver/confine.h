/* Confinement of a node host (isolated.h): the process gives up the system calls that the code of a
 * protocol has no use for, with a seccomp filter (Linux; x86-64 and arm64).
 *
 * A handler computes on the bytes it is given. For that a process needs memory, its own threads, the
 * clock, and the descriptors it already holds. Everything through which it could reach something else
 * is refused: it cannot open or look up a file, create a socket, a pipe or a process, or signal
 * another process. The filter covers every thread and cannot be lifted.
 *
 * The confinement is entered in two steps, because the runtime of the library (a Lean runtime: its
 * allocator, its threads, its event loop) starts with system calls that are not allowed afterwards:
 *
 *   confine_prepare   before the library is loaded: the runtime may start, but may not set up
 *                     io_uring, through which a process can have files and sockets opened without
 *                     making a system call of its own
 *   confine_enter     when the runtime is up, before the first line of the protocol's own code
 *
 * After confine_enter a system call outside the list either fails (looking up or opening a file, and
 * a few queries that libraries make on their own: the protocol code sees an error, as a library on a
 * system without that file would) or ends the process with status CONFINE_EXIT and one line on the
 * standard error (everything else). */
#ifndef SIM_CONFINE_H
#define SIM_CONFINE_H

#include <stdbool.h>
#include <stddef.h>

/* Exit status of a process that made a system call it had given up. */
#define CONFINE_EXIT 87

/* Both return 0, or -1 with a message: the system has no such filter, or refuses it. */
int confine_prepare(char *err, size_t errlen);
int confine_enter(char *err, size_t errlen);

/* Whether a process can confine itself here (tried in a child process). */
bool confine_available(void);

#endif
