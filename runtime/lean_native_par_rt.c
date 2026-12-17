/* Standalone G10 driver. No Lean object or runtime ABI dependencies. */
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

enum { CAP = 16 };
typedef struct { uint64_t lo, hi; } Range;
typedef struct {
    uint64_t n, seed, offset;
    unsigned sub, workers;
    Range ranges[CAP];
} Job;
static const Job jobs[] = {
#include "jobs.inc"
};

typedef struct { const Job *job; Range range; uint64_t result; } Slot;
static atomic_uint active;

static uint64_t fold(const Job *job, Range r, uint64_t acc) {
    for (uint64_t i = r.lo; i < r.hi; ++i) {
        uint64_t v = i * i + job->offset;
        acc = job->sub ? acc - v : acc + v;
    }
    return acc;
}

static void *worker(void *arg) {
    Slot *s = arg;
    s->result = fold(s->job, s->range, 0);
    return NULL;
}

/* One fork/join team per invocation. Lease the whole team (caller included)
   or run inline; nested calls never wait for the outer team to release. */
static uint64_t run(const Job *job, unsigned *used) {
    unsigned w = job->workers, idle = 0;
    *used = 1;
    if (w < 2 || w > CAP || job->sub || !atomic_compare_exchange_strong(&active, &idle, w))
        return fold(job, (Range){0, job->n}, job->seed);
    pthread_t threads[CAP];
    Slot slots[CAP];
    unsigned count = 1;
    for (; count < w; ++count) {
        slots[count] = (Slot){job, job->ranges[count], 0};
        if (pthread_create(&threads[count], NULL, worker, &slots[count])) break;
    }
    slots[0] = (Slot){job, job->ranges[0], 0};
    worker(&slots[0]);
    for (unsigned i = 1; i < count; ++i)
        if (pthread_join(threads[i], NULL)) abort();
    atomic_store(&active, 0);
    if (count != w) return fold(job, (Range){0, job->n}, job->seed);
    *used = w;
    uint64_t sum = 0;
    for (unsigned i = 0; i < w; ++i) sum += slots[i].result;
    return job->seed + sum;
}

static uint64_t now(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) abort();
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    unsigned long k = strtoul(argv[1], NULL, 10);
    if (k >= sizeof jobs / sizeof *jobs) return 2;
    const Job *j = &jobs[k];
    unsigned used;
    uint64_t start = now();
    uint64_t result = run(j, &used);
    uint64_t ns = now() - start;
    printf("%" PRIu64 " %u %" PRIu64 " %" PRIu64 "\n", j->n, used, result, ns);
    return used != j->workers;
}
