// MIT License, see LICENSE
// Copyright (c) 2026 Rysana, Inc.

typedef struct __ftl_omp_team {
  void (*fn)(long long, long long, int, void*);
  void* ctx;
  long long total;
  long long chunk;
  long long next_idx;
  int nthreads;
  int mode;
  int bar_count;
  int bar_sense;
  int single_done;
  int pad;
} __ftl_omp_team;

typedef struct __ftl_omp_targ {
  __ftl_omp_team* team;
  int tid;
  int pad;
} __ftl_omp_targ;

static int __ftl_omp_user_threads;
static int __ftl_omp_dynamic_flag;
static int __ftl_omp_nested_flag;
static int __ftl_omp_fence_var;
static int __ftl_omp_env_inited;
static __thread int __ftl_omp_tid;
static __thread int __ftl_omp_nth = 1;
static __thread int __ftl_omp_in_par;
static __thread __ftl_omp_team* __ftl_omp_cur_team;
static __thread int __ftl_omp_bar_local_sense;

int __ftl_omp_num_procs(void) {
  long n = __ftl_hw_threads();
  return n > 0 ? (int)n : 1;
}

static void __ftl_omp_init_env(void) {
  if (__FTL_LOAD4(&__ftl_omp_env_inited)) return;
  const char* e = getenv("OMP_NUM_THREADS");
  if (e && *e) {
    long v = atol(e);
    if (v > 0) __FTL_CAS4(&__ftl_omp_user_threads, 0, (int)(v > 256 ? 256 : v));
  }
  __FTL_STORE4(&__ftl_omp_env_inited, 1);
}

int __ftl_omp_max_threads(void) {
  __ftl_omp_init_env();
  int u = __FTL_LOAD4(&__ftl_omp_user_threads);
  if (u > 0) return u;
  int p = __ftl_omp_num_procs();
  return p > 256 ? 256 : p;
}

void __ftl_omp_set_num_threads(int n) {
  if (n > 0) __FTL_STORE4(&__ftl_omp_user_threads, n > 256 ? 256 : n);
}

int __ftl_omp_num_threads(void) { return __ftl_omp_nth > 0 ? __ftl_omp_nth : 1; }
int __ftl_omp_thread_num(void) { return __ftl_omp_tid; }
int __ftl_omp_in_parallel(void) { return __ftl_omp_in_par; }
void __ftl_omp_set_dynamic(int v) { __FTL_STORE4(&__ftl_omp_dynamic_flag, v != 0); }
int __ftl_omp_get_dynamic(void) { return __FTL_LOAD4(&__ftl_omp_dynamic_flag); }
void __ftl_omp_set_nested(int v) { __FTL_STORE4(&__ftl_omp_nested_flag, v != 0); }
int __ftl_omp_get_nested(void) { return __FTL_LOAD4(&__ftl_omp_nested_flag); }

double __ftl_omp_wtime(void) { return (double)__ftl_now_ns() * 1e-9; }
double __ftl_omp_wtick(void) { return 1e-9; }

void __ftl_omp_flush(void) { __FTL_XADD4(&__ftl_omp_fence_var, 0); }
void __ftl_omp_critical_enter(int* lock) { __ftl_mutex_lock(lock); }
void __ftl_omp_critical_exit(int* lock) { __ftl_mutex_unlock(lock); }
static int __ftl_omp_crit_locks[256];
void __ftl_omp_critical_enter_key(unsigned long key) {
  unsigned long idx = key ? 1UL + (key % 255UL) : 0UL;
  __ftl_mutex_lock(&__ftl_omp_crit_locks[idx]);
}
void __ftl_omp_critical_exit_key(unsigned long key) {
  unsigned long idx = key ? 1UL + (key % 255UL) : 0UL;
  __ftl_mutex_unlock(&__ftl_omp_crit_locks[idx]);
}

void __ftl_omp_barrier(void) {
  __ftl_omp_team* t = __ftl_omp_cur_team;
  if (!t || t->nthreads <= 1) return;
  int sense = __ftl_omp_bar_local_sense ^ 1;
  __ftl_omp_bar_local_sense = sense;
  if (__FTL_XADD4(&t->bar_count, 1) + 1 == t->nthreads) {
    __FTL_STORE4(&t->bar_count, 0);
    __FTL_STORE4(&t->bar_sense, sense);
    __ftl_futex_wake(&t->bar_sense, 0x7fffffff);
  } else {
    int s;
    while ((s = __FTL_LOAD4(&t->bar_sense)) != sense) __ftl_futex_wait(&t->bar_sense, s);
  }
}

int __ftl_omp_single_enter(void) {
  __ftl_omp_team* t = __ftl_omp_cur_team;
  if (!t || t->nthreads <= 1) return 1;
  return __FTL_CAS4(&t->single_done, 0, 1) == 0;
}

static void __ftl_omp_exec(__ftl_omp_team* t, int tid) {
  int prev_tid = __ftl_omp_tid, prev_nth = __ftl_omp_nth, prev_in = __ftl_omp_in_par, prev_sense = __ftl_omp_bar_local_sense;
  __ftl_omp_team* prev_team = __ftl_omp_cur_team;
  __ftl_omp_tid = tid;
  __ftl_omp_nth = t->nthreads;
  __ftl_omp_in_par = 1;
  __ftl_omp_cur_team = t;
  __ftl_omp_bar_local_sense = 0;
  if (t->mode == 0) {
    t->fn(0, 1, tid, t->ctx);
  } else if (t->mode == 1) {
    long long n = t->total, nth = (long long)t->nthreads;
    long long base = n / nth, rem = n % nth;
    long long b = (long long)tid * base + (tid < rem ? tid : rem);
    long long e = b + base + (tid < rem ? 1 : 0);
    if (b < e) t->fn(b, e, tid, t->ctx);
  } else {
    long long ch = t->chunk > 0 ? t->chunk : 1;
    long long n = t->total;
    for (;;) {
      long long b = __FTL_XADD8(&t->next_idx, ch);
      if (b >= n) break;
      long long e = b + ch;
      if (e > n) e = n;
      t->fn(b, e, tid, t->ctx);
    }
  }
  __ftl_omp_tid = prev_tid;
  __ftl_omp_nth = prev_nth;
  __ftl_omp_in_par = prev_in;
  __ftl_omp_cur_team = prev_team;
  __ftl_omp_bar_local_sense = prev_sense;
}

static void* __ftl_omp_worker(void* p) {
  __ftl_omp_targ* a = (__ftl_omp_targ*)p;
  __ftl_omp_exec(a->team, a->tid);
  return 0;
}

static void __ftl_omp_dispatch(int mode, long long total, long long chunk, int req_threads,
                               void (*fn)(long long, long long, int, void*), void* ctx) {
  if (mode != 0 && total <= 0) return;
  int nth = req_threads > 0 ? req_threads : __ftl_omp_max_threads();
  if (__ftl_omp_in_par && !__FTL_LOAD4(&__ftl_omp_nested_flag)) nth = 1;
  if (nth > 256) nth = 256;
  if (mode != 0 && total < (long long)nth) nth = (int)total;
  if (nth < 1) nth = 1;
  __ftl_omp_team team = {fn, ctx, total, chunk > 0 ? chunk : 1, 0, nth, mode, 0, 0, 0, 0};
#if defined(__wasi__)
  team.nthreads = 1;
  __ftl_omp_exec(&team, 0);
#else
  if (nth == 1) {
    __ftl_omp_exec(&team, 0);
    return;
  }
  pthread_t tids[256];
  __ftl_omp_targ args[256];
  int spawned = 0;
  for (int i = 1; i < nth; i++) {
    args[i].team = &team;
    args[i].tid = i;
    if (pthread_create(&tids[i], 0, __ftl_omp_worker, &args[i]) == 0) {
      spawned++;
    } else {
      tids[i] = 0;
    }
  }
  if (spawned < nth - 1 && mode == 0) {
    // Fallback: run unspawned threads sequentially if OS hit thread limit
    for (int i = 1; i < nth; i++)
      if (!tids[i]) __ftl_omp_exec(&team, i);
  }
  __ftl_omp_exec(&team, 0);
  for (int i = 1; i < nth; i++)
    if (tids[i]) pthread_join(tids[i], 0);
#endif
}

void __ftl_omp_parallel(int num_threads, void (*fn)(long long, long long, int, void*), void* ctx) {
  __ftl_omp_dispatch(0, 1, 1, num_threads, fn, ctx);
}

void __ftl_omp_for_static(long long n, long long chunk, int num_threads,
                          void (*fn)(long long, long long, int, void*), void* ctx) {
  __ftl_omp_dispatch(1, n, chunk, num_threads, fn, ctx);
}

void __ftl_omp_for_dynamic(long long n, long long chunk, int num_threads,
                           void (*fn)(long long, long long, int, void*), void* ctx) {
  __ftl_omp_dispatch(2, n, chunk, num_threads, fn, ctx);
}

void __ftl_omp_lock_init(int* l) { __FTL_STORE4(l, 0); }
void __ftl_omp_lock_destroy(int* l) { __FTL_STORE4(l, 0); }
void __ftl_omp_lock_set(int* l) { __ftl_mutex_lock(l); }
void __ftl_omp_lock_unset(int* l) { __ftl_mutex_unlock(l); }
int __ftl_omp_lock_test(int* l) { return __ftl_mutex_trylock(l); }

void __ftl_omp_nest_lock_init(long* l) { l[0] = 0; l[1] = 0; l[2] = 0; }
void __ftl_omp_nest_lock_destroy(long* l) { l[0] = 0; l[1] = 0; l[2] = 0; }
void __ftl_omp_nest_lock_set(long* l) {
  long me = (long)__ftl_self_tp();
  if (__FTL_LOAD8(l + 1) == me) { l[2]++; return; }
  __ftl_mutex_lock((int*)l);
  __FTL_STORE8(l + 1, me);
  l[2] = 1;
}
void __ftl_omp_nest_lock_unset(long* l) {
  if (--l[2] == 0) {
    __FTL_STORE8(l + 1, 0);
    __ftl_mutex_unlock((int*)l);
  }
}
int __ftl_omp_nest_lock_test(long* l) {
  long me = (long)__ftl_self_tp();
  if (__FTL_LOAD8(l + 1) == me) { return (int)(++l[2]); }
  if (!__ftl_mutex_trylock((int*)l)) return 0;
  __FTL_STORE8(l + 1, me);
  l[2] = 1;
  return 1;
}
