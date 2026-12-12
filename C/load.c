/*
 * recon_load.c — a small pipelined TCP load generator for the recon server.
 *
 * The Lean async client measured ~4-6k q/s even when the server was saturated
 * (the same server answers ~100k q/s to this C client), so the benchmark's
 * client has to live outside the Lean runtime to measure the server honestly.
 *
 * Protocol: N worker threads, each with one keep-alive connection, sending
 * `depth` HTTP/1.1 POST /verify requests back-to-back and then reading until
 * all `depth` JSON responses have arrived. Each such round is one latency
 * sample (send->last byte of the round), which is what a pipelined client
 * actually sees; per-request service time is ~1/depth of it.
 *
 * The swap thread opens its own connection every `swapMs` and posts to
 * /admin, so root-version swaps overlap the verify traffic exactly as they
 * would in production. The latency samples during swap windows are reported
 * separately.
 *
 * We build with `leanc` (no system libc headers in the Lean sysroot), so the
 * handful of libc/socket symbols used are declared by hand below. All socket
 * numbers are Linux x86_64.
 */
#include <stdint.h>
#include <stddef.h>
#include <lean/lean.h>

/* ---- libc declarations (Linux x86_64 ABI; no system headers available) ---- */
extern int socket(int domain, int type, int protocol);
extern int connect(int fd, const void *addr, unsigned len);
extern int setsockopt(int fd, int level, int opt, const void *val, unsigned len);
extern long send(int fd, const void *buf, unsigned long n, int flags);
extern long recv(int fd, void *buf, unsigned long n, int flags);
extern int close(int fd);
extern int bind(int fd, const void *addr, unsigned len);
extern int listen(int fd, int backlog);
extern int accept(int fd, void *addr, unsigned *len);
extern int pipe(int fds[2]);
extern int shutdown(int fd, int how);
extern int fcntl(int fd, int cmd, int arg);
extern uint64_t clock_gettime(uint32_t clk, void *ts); /* int return, unused */
extern void *malloc(size_t n);
extern void free(void *p);
extern long read(int fd, void *buf, unsigned long n);
extern long write(int fd, const void *buf, unsigned long n);
extern void *memset(void *p, int c, size_t n);
extern void *memcpy(void *d, const void *s, size_t n);
extern unsigned long strlen(const char *s);
extern int strcmp(const char *a, const char *b);
extern int memcmp(const void *a, const void *b, size_t n);

#define AF_INET 2
#define SOCK_STREAM 1
#define SOL_SOCKET 1
#define SO_REUSEADDR 2
#define TCP_NODELAY 1
#define MSG_NOSIGNAL 0x4000
#define SHUT_RDWR 2
#define F_GETFL 3
#define F_SETFL 4
#define O_NONBLOCK 0x800

struct ts { int64_t sec; int64_t nsec; };
struct sockaddr_in { uint16_t family; uint16_t port; uint32_t addr; char pad[8]; };

static int64_t now_ns(void) {
  struct ts t;
  unsigned long rax;
  __asm__ volatile("syscall" : "=a"(rax) : "a"(228), "D"(0), "S"(&t) : "rcx", "r11", "memory");
  (void)rax;
  return t.sec * 1000000000LL + t.nsec;
}

/* ---- payload ring shared by all threads ---- */
typedef struct {
  unsigned n;
  char **data;
  unsigned *len;
} payloads;

/* Windows during which an admin root publish was in flight. Workers whose
 * round overlaps one of these are reported separately: this is the
 * "latency during a version swap" figure. The swapper publishes windows in
 * order; readers only look at committed entries. */
#define MAX_WINDOWS 8192
typedef struct {
  volatile unsigned count;
  int64_t start[MAX_WINDOWS];
  int64_t end[MAX_WINDOWS];
} swap_windows;

static swap_windows g_windows;

/* ---- thread plumbing ---- */
extern int pthread_create(unsigned long *t, const void *attr, void *(*fn)(void *), void *arg);
extern int pthread_join(unsigned long t, void **ret);

typedef struct {
  int port;
  const payloads *pl;
  unsigned depth;
  int stop_fd;          /* read end of a pipe: any readable byte means stop */
  int64_t end_ns;
  int64_t rate_per_conn;  /* queries/s this worker may issue; 0 = unthrottled */
  /* outputs */
  unsigned idx;
  int64_t sent;
  int64_t ok;
  int64_t rejected;
  int64_t swap_sent;
  int64_t swap_ok;
  int64_t *swap_samples;
  unsigned nswap_samples;
  int64_t conns_done;
  int64_t *samples;     /* round latencies, ns */
  unsigned nsamples;
  unsigned sample_cap;
} worker_arg;

static int connect_local(int port) {
  struct sockaddr_in a;
  memset(&a, 0, sizeof a);
  a.family = AF_INET;
  a.port = (uint16_t)((port << 8) | (port >> 8)); /* htons */
  a.addr = 0x0100007f;                            /* 127.0.0.1 */
  int fd = socket(AF_INET, SOCK_STREAM, 0);
  if (fd < 0) return -1;
  int one = 1;
  setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
  setsockopt(fd, 6 /* IPPROTO_TCP */, TCP_NODELAY, &one, sizeof one);
  if (connect(fd, &a, sizeof a) != 0) { close(fd); return -1; }
  return fd;
}

static int stop_poll(int fd) {
  /* stop_fd is the pipe read end, made non-blocking; the coordinator writes
   * one byte per worker at the deadline. A readable byte = stop; -1 with
   * EAGAIN (empty pipe, libc returns -1 not -EAGAIN) = keep running. */
  char b;
  long n = read(fd, &b, 1);
  return n > 0;
}

static unsigned find_header_end(const char *b, unsigned from, unsigned n) {
  for (unsigned i = from; i + 3 < n; i++)
    if (b[i] == 13 && b[i + 1] == 10 && b[i + 2] == 13 && b[i + 3] == 10) return i;
  return (unsigned)-1;
}

static unsigned content_length(const char *head, unsigned n) {
  for (unsigned i = 0; i + 15 < n; i++) {
    if (head[i] == 'C' || head[i] == 'c') {
      if (memcmp(head + i, "Content-Length:", 15) == 0 ||
          memcmp(head + i, "content-length:", 15) == 0) {
        unsigned v = 0, j = i + 15;
        while (j < n && (head[j] == ' ')) j++;
        while (j < n && head[j] >= '0' && head[j] <= '9') { v = v * 10 + (unsigned)(head[j] - '0'); j++; }
        return v;
      }
    }
  }
  return 0;
}

static void count_status(const char *buf, unsigned lo, unsigned hi, int64_t *ok, int64_t *rej) {
  for (unsigned i = lo; i + 13 <= hi; i++) {
    if (memcmp(buf + i, "\"status\":\"ok\"", 13) == 0) (*ok)++;
    else if (memcmp(buf + i, "\"status\":\"reject\"", 17) == 0) (*rej)++;
  }
}

static void *worker_main(void *arg) {
  worker_arg *w = (worker_arg *)arg;
  int fd = connect_local(w->port);
  if (fd < 0) return NULL;
  /* The server may answer a partially-sent round before we finish sending;
   * responses must be buffered without ever handing recv a zero-size buffer. */
  const unsigned rcap = 8 << 20;
  char *rbuf = (char *)malloc(rcap);
  unsigned idx = w->idx * 7919u;
  int64_t next_due = 0;   /* paced schedule for a rate-limited run */
  while (now_ns() < w->end_ns && !stop_poll(w->stop_fd)) {
    if (w->rate_per_conn > 0) {
      if (next_due == 0) next_due = now_ns();
      int64_t wait = next_due - now_ns();
      if (wait > 0) {
        /* nanosleep clamps: EINVAL if nsec >= 1e9 or a negative tv_sec. */
        struct ts tr;
        if (wait >= 1000000000LL) { tr.sec = 1; tr.nsec = 0; }
        else { tr.sec = 0; tr.nsec = wait; }
        __asm__ volatile("syscall" : : "a"(35), "D"(&tr), "S"(0) : "rcx", "r11", "memory");
      }
      next_due += (int64_t)w->depth * 1000000000LL / w->rate_per_conn;
      {
        int64_t now2 = now_ns();
        int64_t slack = (int64_t)w->depth * 1000000000LL / w->rate_per_conn;
        if (now2 - next_due > slack) next_due = now2;  /* skip, don't burst */
      }
    }
    /* Send a round of `depth` requests. */
    int64_t t0 = now_ns();
    for (unsigned k = 0; k < w->depth; k++) {
      unsigned p = idx % w->pl->n;
      idx++;
      const char *d = w->pl->data[p];
      unsigned len = w->pl->len[p];
      unsigned off = 0;
      while (off < len) {
        long s = send(fd, d + off, len - off, MSG_NOSIGNAL);
        if (s <= 0) return NULL;
        off += (unsigned)s;
      }
    }
    /* Read until all `depth` responses have been observed. We frame by
     * Content-Length so a short read cannot split a status token. */
    int64_t got = 0, ok = 0, rej = 0;
    unsigned have = 0, consumed = 0;
    while (got < (int64_t)w->depth) {
      if (have >= rcap - 1024) {
        /* Compact: everything before `consumed` is already accounted. */
        memcpy(rbuf, rbuf + consumed, have - consumed);
        have -= consumed; consumed = 0;
      }
      long n = recv(fd, rbuf + have, rcap - have, 0);
      if (n <= 0) { close(fd); free(rbuf); return NULL; }
      have += (unsigned)n;
      unsigned scanning = 1;
      while (scanning) {
        unsigned he = find_header_end(rbuf, consumed, have);
        if (he == (unsigned)-1) { scanning = 0; break; }
        unsigned bl = content_length(rbuf + consumed, he - consumed);
        unsigned bs = he + 4;
        if (bs + bl > have) { scanning = 0; break; }
        count_status(rbuf + bs, 0, bl, &ok, &rej);
        got++;
        consumed = bs + bl;
      }
      if (consumed > 0 && consumed < have) {
        memcpy(rbuf, rbuf + consumed, have - consumed);
        have -= consumed;
        consumed = 0;
      } else if (consumed == have) {
        have = 0; consumed = 0;
      }
    }
    int64_t dt = now_ns() - t0;
    w->sent += (int64_t)w->depth;
    w->ok += ok;
    w->rejected += rej;
    unsigned wc = __atomic_load_n(&g_windows.count, __ATOMIC_ACQUIRE);
    int overlap = 0;
    int64_t t1w = now_ns();
    for (unsigned k = (wc > 8 ? wc - 8 : 0); k < wc; k++) {
      if (t0 < g_windows.end[k] && t1w > g_windows.start[k]) { overlap = 1; break; }
    }
    if (overlap) {
      w->swap_sent += (int64_t)w->depth;
      w->swap_ok += ok;
      if (w->nswap_samples < w->sample_cap) w->swap_samples[w->nswap_samples++] = dt;
    } else {
      if (w->nsamples < w->sample_cap) w->samples[w->nsamples++] = dt;
    }
  }
  shutdown(fd, SHUT_RDWR);
  close(fd);
  free(rbuf);
  return NULL;
}

/* ---- admin swapper thread ---- */
typedef struct {
  int port;
  int64_t end_ns;
  unsigned swap_ms;
  int stop_fd;
  int64_t swaps;
  int64_t swap_lat_ns[4096];
  unsigned nswap_lat;
  int64_t *verify_samples;  /* shared with workers via the coordinator */
  unsigned *verify_count;
  int64_t *swap_window_lat;
  unsigned *swap_window_count;
} swapper_arg;

static void *swapper_main(void *arg) {
  swapper_arg *s = (swapper_arg *)arg;
  char body[512];
  while (now_ns() < s->end_ns && !stop_poll(s->stop_fd)) {
    /* Sleep swap_ms using nanosleep(2). */
    struct ts req;
    req.sec = s->swap_ms / 1000;
    req.nsec = (int64_t)(s->swap_ms % 1000) * 1000000LL;
    __asm__ volatile("syscall" : : "a"(35), "D"(&req), "S"(0) : "rcx", "r11", "memory");
    unsigned lc = (unsigned)(s->swaps % 7) + 1;
    char root[81];
    for (unsigned i = 0; i < 64; i++) {
      unsigned v = (unsigned)((s->swaps * 6364136223846793005ULL + i * 2654435761ULL) >> 13);
      static const char hx[] = "0123456789abcdef";
      root[i * 2] = hx[v & 15];
      root[i * 2 + 1] = hx[(v >> 4) & 15];
    }
    root[64] = 0;
    char pre[160];
    unsigned lcp = 0;
    const char *p1 = "{\"op\":\"publish\",\"batch\":\"BENCH-SWAP\",\"leafCount\":";
    const char *p2 = ",\"root\":\"";
    while (p1[lcp]) { pre[lcp] = p1[lcp]; lcp++; }
    { char num[8]; unsigned nn = 0; unsigned t = lc;
      if (t == 0) num[nn++] = '0';
      while (t) { num[nn++] = (char)('0' + t % 10); t /= 10; }
      for (unsigned i = 0; i < nn; i++) pre[lcp++] = num[nn - 1 - i]; }
    unsigned q = 0;
    while (p2[q]) { pre[lcp++] = p2[q]; q++; }
    for (unsigned i = 0; i < 64; i++) pre[lcp++] = root[i];
    pre[lcp++] = '"'; pre[lcp++] = '}'; pre[lcp] = 0;
    char head[256];
    unsigned hl = 0;
    const char *h1 = "POST /admin HTTP/1.1\r\nHost: l\r\nContent-Length: ";
    unsigned hl1 = (unsigned)strlen(h1);
    memcpy(head, h1, hl1); hl = hl1;
    { char num[16]; unsigned nn = 0; unsigned t = lcp;
      if (t == 0) num[nn++] = '0';
      while (t) { num[nn++] = (char)('0' + t % 10); t /= 10; }
      for (unsigned i = 0; i < nn; i++) head[hl++] = num[nn - 1 - i]; }
    head[hl++] = '\r'; head[hl++] = '\n'; head[hl++] = '\r'; head[hl++] = '\n';
    int64_t win_start = now_ns();
    int fd = connect_local(s->port);
    if (fd < 0) continue;
    unsigned total = hl + lcp;
    char *msg = (char *)malloc(total);
    memcpy(msg, head, hl); memcpy(msg + hl, pre, lcp);
    unsigned off = 0;
    while (off < total) {
      long w2 = send(fd, msg + off, total - off, MSG_NOSIGNAL);
      if (w2 <= 0) break;
      off += (unsigned)w2;
    }
    char rb[512];
    recv(fd, rb, sizeof rb, 0);
    shutdown(fd, SHUT_RDWR); close(fd); free(msg);
    unsigned wi = __atomic_load_n(&g_windows.count, __ATOMIC_RELAXED);
    if (wi < MAX_WINDOWS) {
      g_windows.start[wi] = win_start;
      g_windows.end[wi] = now_ns();
      __atomic_store_n(&g_windows.count, wi + 1, __ATOMIC_RELEASE);
    }
    s->swaps++;
  }
  return NULL;
}

/* ---- Lean entry points ---- */

/* recon_load(port, depth, conns, duration_ms, swap_ms, payloads : ByteArray[])
 *   -> #[swaps, sent, ok, rejected, sample_0, sample_1, ...]
 *
 * Latency samples are the per-round wall times in nanoseconds; Lean formats
 * the statistics. `swaps` is the number of admin publishes completed.
 */
LEAN_EXPORT lean_obj_res recon_load(uint32_t port, uint32_t depth, uint32_t conns,
                                    uint32_t duration_ms, uint32_t swap_ms, uint32_t rate,
                                    lean_obj_arg payloads_arr) {
  unsigned np = lean_array_size(payloads_arr);
  payloads pl;
  pl.n = np;
  pl.data = (char **)malloc(sizeof(char *) * (np ? np : 1));
  pl.len = (unsigned *)malloc(sizeof(unsigned) * (np ? np : 1));
  for (unsigned i = 0; i < np; i++) {
    lean_object *o = lean_array_get_core(payloads_arr, i);
    pl.data[i] = (char *)lean_sarray_cptr(o);
    pl.len[i] = (unsigned)lean_sarray_size(o);
  }

  int stopfds[2], swfds[2] = {-1, -1};
  pipe(stopfds);
  fcntl(stopfds[0], F_SETFL, fcntl(stopfds[0], F_GETFL, 0) | O_NONBLOCK);
  int64_t end = now_ns() + (int64_t)duration_ms * 1000000LL;

  unsigned cap = 4096;
  worker_arg *ws = (worker_arg *)malloc(sizeof(worker_arg) * (conns ? conns : 1));
  for (unsigned i = 0; i < conns; i++) {
    memset(&ws[i], 0, sizeof(worker_arg));
    ws[i].port = (int)port; ws[i].pl = &pl; ws[i].depth = depth;
    ws[i].stop_fd = stopfds[0]; ws[i].end_ns = end; ws[i].idx = i;
    ws[i].rate_per_conn = conns > 0 && rate > 0 ? (int64_t)(rate / conns) : 0;
    ws[i].samples = (int64_t *)malloc(sizeof(int64_t) * cap);
    ws[i].swap_samples = (int64_t *)malloc(sizeof(int64_t) * cap);
    ws[i].sample_cap = cap; ws[i].nsamples = 0; ws[i].nswap_samples = 0;
  }
  unsigned long *tids = (unsigned long *)malloc(sizeof(unsigned long) * (conns ? conns : 1));
  for (unsigned i = 0; i < conns; i++)
    pthread_create(&tids[i], NULL, worker_main, &ws[i]);

  swapper_arg sw;
  memset(&sw, 0, sizeof sw);
  unsigned long stid = 0;
  int have_sw = 0;
  if (swap_ms > 0) {
    pipe(swfds);
    fcntl(swfds[0], F_SETFL, fcntl(swfds[0], F_GETFL, 0) | O_NONBLOCK);
    sw.port = (int)port; sw.end_ns = end; sw.swap_ms = swap_ms; sw.stop_fd = swfds[0];
    have_sw = 1;
    pthread_create(&stid, NULL, swapper_main, &sw);
  }

  /* Coordinator sleeps out the measurement window; nanosleep can return
   * early on a signal, so re-check the clock. */
  while (now_ns() < end) {
    int64_t left = end - now_ns();
    struct ts tr;
    tr.sec = left / 1000000000LL;
    tr.nsec = left % 1000000000LL;
    __asm__ volatile("syscall" : : "a"(35), "D"(&tr), "S"(0) : "rcx", "r11", "memory");
  }
  /* Wake every worker: one byte each, then EOF once we close. */
  char one = 1;
  for (unsigned i = 0; i < conns; i++) { if (write(stopfds[1], &one, 1) <= 0) break; }
  close(stopfds[1]); close(stopfds[0]);
  if (have_sw) { write(swfds[1], &one, 1); close(swfds[1]); close(swfds[0]); }

  int64_t sent = 0, ok = 0, rej = 0, swap_sent = 0;
  unsigned total_samples = 0, total_swap = 0;
  for (unsigned i = 0; i < conns; i++) {
    pthread_join(tids[i], NULL);
    sent += ws[i].sent; ok += ws[i].ok; rej += ws[i].rejected;
    swap_sent += ws[i].swap_sent;
    total_samples += ws[i].nsamples;
    total_swap += ws[i].nswap_samples;
  }
  if (have_sw) pthread_join(stid, NULL);

  /* Pack: [swaps, sent, ok, rej, swap_sent, n_normal, normal..., n_swap, swap...] */
  unsigned total = 7 + total_samples + total_swap;
  lean_object *out = lean_alloc_array(total, total);
  lean_array_set_core(out, 0, lean_box((size_t)sw.swaps));
  lean_array_set_core(out, 1, lean_box((size_t)sent));
  lean_array_set_core(out, 2, lean_box((size_t)ok));
  lean_array_set_core(out, 3, lean_box((size_t)rej));
  lean_array_set_core(out, 4, lean_box((size_t)swap_sent));
  lean_array_set_core(out, 5, lean_box((size_t)total_samples));
  unsigned k = 6;
  for (unsigned i = 0; i < conns; i++) {
    for (unsigned j = 0; j < ws[i].nsamples && k < 6 + total_samples; j++)
      lean_array_set_core(out, k++, lean_box((size_t)ws[i].samples[j]));
    free(ws[i].samples);
  }
  lean_array_set_core(out, k++, lean_box((size_t)total_swap));
  for (unsigned i = 0; i < conns; i++) {
    for (unsigned j = 0; j < ws[i].nswap_samples; j++)
      lean_array_set_core(out, k++, lean_box((size_t)ws[i].swap_samples[j]));
    free(ws[i].swap_samples);
  }
  free(ws); free(tids); free(pl.data); free(pl.len);
  lean_dec(payloads_arr);
  return out;
}
