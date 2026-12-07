#include "protocol_layer/driver/confine.h"

#include <stdio.h>

#if defined(__linux__) && (defined(__x86_64__) || defined(__aarch64__))

#include <errno.h>
#include <fcntl.h>
#include <linux/audit.h>
#include <linux/filter.h>
#include <linux/seccomp.h>
#include <signal.h>
#include <stdint.h>
#include <string.h>
#include <sys/prctl.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>

#if defined(__x86_64__)
#define CONFINE_ARCH AUDIT_ARCH_X86_64
#else
#define CONFINE_ARCH AUDIT_ARCH_AARCH64
#endif

/* What pthread_create passes to clone: a thread of this process, and nothing else. */
#define THREAD_FLAGS 0x003d0f00u /* VM FS FILES SIGHAND THREAD SYSVSEM SETTLS PARENT_SETTID CHILD_CLEARTID */
#define FLAG_THREAD 0x00010000u
/* The flags with which opening a file can change it. */
#define OPEN_CHANGES ((uint32_t)(O_WRONLY | O_RDWR | O_CREAT | O_TRUNC | O_APPEND) | 020000000u /* the bit of O_TMPFILE */)

struct prog {
  struct sock_filter f[512];
  size_t n;
};

static void op(struct prog *p, uint16_t code, uint8_t jt, uint8_t jf, uint32_t k) {
  if (p->n < sizeof p->f / sizeof p->f[0]) {
    struct sock_filter s = {code, jt, jf, k};
    p->f[p->n] = s;
  }
  p->n++;
}

static void ret(struct prog *p, uint32_t action) { op(p, BPF_RET | BPF_K, 0, 0, action); }

/* The low half of argument i (both architectures are little-endian). */
static void load_arg(struct prog *p, int i) { op(p, BPF_LD | BPF_W | BPF_ABS, 0, 0, (uint32_t)(offsetof(struct seccomp_data, args) + 8 * (size_t)i)); }

/* A call that is allowed or refused whatever its arguments. */
static void rule(struct prog *p, long nr, uint32_t action) {
  op(p, BPF_JMP | BPF_JEQ | BPF_K, 0, 1, (uint32_t)nr);
  ret(p, action);
}

/* A call that is allowed unless argument `arg` has one of the bits `mask`. */
static void rule_without(struct prog *p, long nr, int arg, uint32_t mask, uint32_t otherwise) {
  op(p, BPF_JMP | BPF_JEQ | BPF_K, 0, 4, (uint32_t)nr);
  load_arg(p, arg);
  op(p, BPF_JMP | BPF_JSET | BPF_K, 1, 0, mask);
  ret(p, SECCOMP_RET_ALLOW);
  ret(p, otherwise);
}

/* A call that is allowed only if argument `arg` is `value`. */
static void rule_with(struct prog *p, long nr, int arg, uint32_t value, uint32_t otherwise) {
  op(p, BPF_JMP | BPF_JEQ | BPF_K, 0, 4, (uint32_t)nr);
  load_arg(p, arg);
  op(p, BPF_JMP | BPF_JEQ | BPF_K, 0, 1, value);
  ret(p, SECCOMP_RET_ALLOW);
  ret(p, otherwise);
}

/* The filter of a stage. `loading`: the library is being loaded and its runtime started; otherwise
 * the code of the protocol runs. The second filter is added to the first, and the kernel takes the
 * stricter answer of the two: what the second refuses with an error, the first must not answer by
 * ending the process. */
static void build(struct prog *p, bool loading) {
  const uint32_t allow = SECCOMP_RET_ALLOW, refuse = SECCOMP_RET_TRAP;
  p->n = 0;
  /* the calling convention is the native one */
  op(p, BPF_LD | BPF_W | BPF_ABS, 0, 0, offsetof(struct seccomp_data, arch));
  op(p, BPF_JMP | BPF_JEQ | BPF_K, 1, 0, CONFINE_ARCH);
  ret(p, SECCOMP_RET_KILL_PROCESS);
  op(p, BPF_LD | BPF_W | BPF_ABS, 0, 0, offsetof(struct seccomp_data, nr));
#if defined(__x86_64__)
  op(p, BPF_JMP | BPF_JGE | BPF_K, 0, 1, 0x40000000u); /* the x32 numbering of the same calls */
  ret(p, SECCOMP_RET_KILL_PROCESS);
#endif

  /* ---- allowed in both stages ---- */
  static const long always[] = {
      /* the descriptors the process has: its socket to the engine, its standard error, and what
       * the runtime keeps for its own event loop */
      SYS_read, SYS_write, SYS_readv, SYS_writev, SYS_close,
#ifdef SYS_epoll_wait
      SYS_epoll_wait,
#endif
      SYS_epoll_pwait, SYS_epoll_ctl,
#ifdef SYS_epoll_pwait2
      SYS_epoll_pwait2,
#endif
#ifdef SYS_poll
      SYS_poll,
#endif
      SYS_ppoll,
      /* memory */
      SYS_brk, SYS_mmap, SYS_munmap, SYS_mremap, SYS_mprotect, SYS_madvise,
      /* its own threads */
      SYS_futex, SYS_set_robust_list, SYS_get_robust_list, SYS_sched_yield, SYS_sched_getaffinity, SYS_getcpu, SYS_gettid, SYS_getpid,
      SYS_set_tid_address, SYS_exit, SYS_exit_group,
#ifdef SYS_rseq
      SYS_rseq,
#endif
#ifdef SYS_futex_waitv
      SYS_futex_waitv,
#endif
#ifdef SYS_membarrier
      SYS_membarrier,
#endif
      /* signals of its own (the watchdog, the stack guard of the runtime) */
      SYS_rt_sigprocmask, SYS_rt_sigreturn, SYS_sigaltstack, SYS_restart_syscall, SYS_setitimer, SYS_getitimer,
      /* the clock and the kernel's random numbers */
      SYS_clock_gettime, SYS_clock_getres, SYS_gettimeofday, SYS_nanosleep, SYS_clock_nanosleep, SYS_getrandom,
#ifdef SYS_time
      SYS_time,
#endif
  };
  for (size_t i = 0; i < sizeof always / sizeof always[0]; i++) rule(p, always[i], allow);

  /* clone: a thread */
  op(p, BPF_JMP | BPF_JEQ | BPF_K, 0, 5, SYS_clone);
  load_arg(p, 0);
  op(p, BPF_JMP | BPF_JSET | BPF_K, 2, 0, ~THREAD_FLAGS);
  op(p, BPF_JMP | BPF_JSET | BPF_K, 0, 1, FLAG_THREAD);
  ret(p, allow);
  ret(p, refuse);
#ifdef SYS_clone3
  rule(p, SYS_clone3, SECCOMP_RET_ERRNO | ENOSYS); /* the C library falls back to clone, which can be checked */
#endif
  /* tgkill: a signal to a thread of this process (abort, raise) */
  rule_with(p, SYS_tgkill, 0, (uint32_t)getpid(), refuse);
  /* rt_sigaction: any signal but the one that reports a refused call */
  op(p, BPF_JMP | BPF_JEQ | BPF_K, 0, 4, SYS_rt_sigaction);
  load_arg(p, 0);
  op(p, BPF_JMP | BPF_JEQ | BPF_K, 0, 1, SIGSYS);
  ret(p, SECCOMP_RET_ERRNO | EPERM);
  ret(p, allow);
  /* io_uring runs file and network operations for a process without a system call of its own; the
   * event loop of the runtime does without it */
  rule(p, 425 /* io_uring_setup: the three have the same numbers on every architecture */, SECCOMP_RET_ERRNO | ENOSYS);
  rule(p, 426 /* io_uring_enter */, SECCOMP_RET_ERRNO | ENOSYS);
  rule(p, 427 /* io_uring_register */, SECCOMP_RET_ERRNO | ENOSYS);

  static const long lookups[] = {
#ifdef SYS_stat
      SYS_stat, SYS_lstat,
#endif
#ifdef SYS_access
      SYS_access,
#endif
#ifdef SYS_readlink
      SYS_readlink,
#endif
      SYS_fstat, SYS_newfstatat, SYS_faccessat, SYS_readlinkat, SYS_getcwd,
#ifdef SYS_statx
      SYS_statx,
#endif
#ifdef SYS_faccessat2
      SYS_faccessat2,
#endif
  };
  static const long queries[] = {SYS_prlimit64, SYS_sysinfo, SYS_getrusage, SYS_uname};

  if (loading) {
    /* ---- while the library is loaded: files can be read, and the runtime sets itself up ----
     * The dynamic loader maps the library and what it needs; the runtime reads a few files of
     * /proc and /sys and creates the descriptors of its event loop. Nothing can be written,
     * created, connected or started. */
#ifdef SYS_open
    rule_without(p, SYS_open, 1, OPEN_CHANGES, SECCOMP_RET_ERRNO | EACCES);
#endif
    rule_without(p, SYS_openat, 2, OPEN_CHANGES, SECCOMP_RET_ERRNO | EACCES);
    static const long loader[] = {SYS_pread64, SYS_lseek, SYS_getdents64, SYS_epoll_create1, SYS_eventfd2, SYS_pipe2, SYS_fcntl, SYS_seccomp};
    for (size_t i = 0; i < sizeof lookups / sizeof lookups[0]; i++) rule(p, lookups[i], allow);
    for (size_t i = 0; i < sizeof queries / sizeof queries[0]; i++) rule(p, queries[i], allow);
    for (size_t i = 0; i < sizeof loader / sizeof loader[0]; i++) rule(p, loader[i], allow);
  } else {
    /* ---- while the protocol runs: no file at all ----
     * What a C library or a runtime may try by itself and can do without fails: the caller is told
     * that the file is not there. */
#ifdef SYS_open
    rule(p, SYS_open, SECCOMP_RET_ERRNO | EACCES);
#endif
    rule(p, SYS_openat, SECCOMP_RET_ERRNO | EACCES);
    for (size_t i = 0; i < sizeof lookups / sizeof lookups[0]; i++) rule(p, lookups[i], SECCOMP_RET_ERRNO | EACCES);
    for (size_t i = 0; i < sizeof queries / sizeof queries[0]; i++) rule(p, queries[i], SECCOMP_RET_ERRNO | EPERM);
    rule(p, SYS_fcntl, SECCOMP_RET_ERRNO | EPERM);
  }
#ifdef SYS_openat2
  rule(p, SYS_openat2, SECCOMP_RET_ERRNO | ENOSYS);
#endif
  rule(p, SYS_prctl, SECCOMP_RET_ERRNO | EPERM);
  rule(p, SYS_sched_setaffinity, SECCOMP_RET_ERRNO | EPERM);
  rule(p, SYS_ioctl, SECCOMP_RET_ERRNO | ENOTTY);

  /* ---- everything else ends the process ---- */
  ret(p, refuse);
}

static int install(struct prog *p, unsigned flags, char *err, size_t errlen) {
  if (p->n > sizeof p->f / sizeof p->f[0]) {
    snprintf(err, errlen, "cannot confine the node host: the system-call filter is too long");
    return -1;
  }
  struct sock_fprog fp = {.len = (unsigned short)p->n, .filter = p->f};
  long rc = syscall(SYS_seccomp, SECCOMP_SET_MODE_FILTER, flags, &fp);
  if (rc != 0) {
    if (rc > 0) snprintf(err, errlen, "cannot confine the node host: thread %ld does not take the system-call filter", rc);
    else snprintf(err, errlen, "cannot confine the node host: seccomp: %s", strerror(errno));
    return -1;
  }
  return 0;
}

static void on_refused_call(int sig, siginfo_t *info, void *context) {
  (void)sig, (void)context;
  char msg[96] = "a node may not make system call ";
  size_t n = strlen(msg);
  unsigned nr = (unsigned)info->si_syscall;
  char digits[12];
  int k = 0;
  do digits[k++] = (char)('0' + nr % 10);
  while ((nr /= 10) && k < (int)sizeof digits);
  while (k > 0) msg[n++] = digits[--k];
  msg[n++] = '\n';
  ssize_t ignored = write(2, msg, n);
  (void)ignored;
  _exit(CONFINE_EXIT);
}

int confine_prepare(char *err, size_t errlen) {
  struct sigaction sa;
  memset(&sa, 0, sizeof sa);
  sa.sa_sigaction = on_refused_call;
  sa.sa_flags = SA_SIGINFO;
  sigemptyset(&sa.sa_mask);
  if (sigaction(SIGSYS, &sa, NULL) != 0) {
    snprintf(err, errlen, "cannot confine the node host: sigaction: %s", strerror(errno));
    return -1;
  }
  if (prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) != 0) {
    snprintf(err, errlen, "cannot confine the node host: prctl(PR_SET_NO_NEW_PRIVS): %s", strerror(errno));
    return -1;
  }
  struct prog p;
  build(&p, true);
  return install(&p, 0, err, errlen);
}

int confine_enter(char *err, size_t errlen) {
  struct prog p;
  build(&p, false);
  return install(&p, SECCOMP_FILTER_FLAG_TSYNC, err, errlen);
}

bool confine_available(void) {
  pid_t pid = fork();
  if (pid < 0) return false;
  if (pid == 0) {
    char err[200];
    _exit(confine_prepare(err, sizeof err) == 0 && confine_enter(err, sizeof err) == 0 ? 0 : 1);
  }
  int status = 0;
  while (waitpid(pid, &status, 0) < 0 && errno == EINTR) {
  }
  return WIFEXITED(status) && WEXITSTATUS(status) == 0;
}

#else /* no seccomp filter on this system */

int confine_prepare(char *err, size_t errlen) {
  snprintf(err, errlen, "confined node hosts need Linux on x86-64 or arm64");
  return -1;
}

int confine_enter(char *err, size_t errlen) { return confine_prepare(err, errlen); }

bool confine_available(void) { return false; }

#endif
