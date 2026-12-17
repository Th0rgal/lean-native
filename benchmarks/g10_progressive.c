#include <omp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t U;
typedef struct { U a, b; } Affine;
enum { N = 8388608, M = 383, J = 397, K = 389, T = 32 };
static U scan[N+1], A[M][K], B[K][J], C[M][J], ref[M][J];
static int workers;
static volatile U sink;

static int bound(int t) {
    return t*(N/workers) + (t < N%workers ? t : N%workers);
}

static Affine compose(Affine x, Affine y) {
    return (Affine){x.a*y.a, x.a*y.b+x.b};
}

static Affine fold(int lo, int hi) {
    Affine x = {1,0};
    for (int i=lo; i<hi; ++i) x = compose(x, (Affine){2*i+1,1});
    return x;
}

static Affine reduce(void) {
    Affine partial[16], acc = {1,0};
    #pragma omp parallel for schedule(static)
    for (int t=0; t<workers; ++t) partial[t] = fold(bound(t),bound(t+1));
    for (int t=0; t<workers; ++t) acc = compose(acc,partial[t]);
    return acc;
}

static void prefix(void) {
    U carry[17] = {17};
    #pragma omp parallel for schedule(static)
    for (int t=0; t<workers; ++t) {
        U sum=0;
        for (int i=bound(t); i<bound(t+1); ++i) sum += i;
        carry[t+1]=sum;
    }
    scan[0]=carry[0];
    for (int t=0; t<workers; ++t) carry[t+1]+=carry[t];
    #pragma omp parallel for schedule(static)
    for (int t=0; t<workers; ++t) {
        U sum=carry[t];
        for (int i=bound(t); i<bound(t+1); ++i) scan[i+1]=(sum+=i);
    }
}

static void plain(U out[M][J]) {
    #pragma omp parallel for schedule(static)
    for (int i=0; i<M; ++i) for (int j=0; j<J; ++j) {
        U s=0;
        for (int k=0; k<K; ++k) s+=A[i][k]*B[k][j];
        out[i][j]=s;
    }
}

static void tiled(void) {
    memset(C,0,sizeof C);
    #pragma omp parallel for collapse(2) schedule(static)
    for (int r=0; r<M; r+=T) for (int c=0; c<J; c+=T)
        for (int d=0; d<K; d+=T)
            for (int i=r; i<r+T && i<M; ++i)
                for (int k=d; k<d+T && k<K; ++k) {
                    int end = c+T < J ? c+T : J;
                    #pragma omp simd
                    for (int j=c; j<end; ++j) C[i][j]+=A[i][k]*B[k][j];
                }
}

static __attribute__((noipa)) U small(U n) {
    U s=0;
    for (U i=0; i<n; ++i) s+=i*i;
    return s;
}

int main(int argc, char **argv) {
    if (argc!=4) return 1;
    workers=atoi(argv[1]);
    if (workers<1 || workers>16) return 2;
    Affine x=fold(0,256), oracle=fold(0,N);
    if (x.a!=strtoull(argv[2],0,10) || x.b!=strtoull(argv[3],0,10)) return 3;
    for (int i=0; i<M; ++i) for (int k=0; k<K; ++k) A[i][k]=i+k*7;
    for (int k=0; k<K; ++k) for (int j=0; j<J; ++j) B[k][j]=k+j*11;
    omp_set_num_threads(1);
    plain(ref);
    omp_set_num_threads(workers);
    #pragma omp parallel
    if (omp_get_num_threads()!=workers) abort();
    for (int rep=-1; rep<5; ++rep) {
        double t=omp_get_wtime();
        x=reduce();
        double a=omp_get_wtime();
        prefix();
        double b=omp_get_wtime();
        plain(C);
        double c=omp_get_wtime();
        if (memcmp(C,ref,sizeof C)) return 4;
        double d=omp_get_wtime();
        tiled();
        double e=omp_get_wtime();
        for (int r=0; r<10000; ++r) sink=small(256);
        double f=omp_get_wtime();
        if (memcmp(C,ref,sizeof C) || x.a!=oracle.a || x.b!=oracle.b || sink!=5559680) return 5;
        U s=17;
        for (int i=0; i<=N; ++i) {
            if (scan[i]!=s) return 6;
            s+=i;
        }
        if (rep>=0) printf("%.6f %.6f %.6f %.6f %.3f\n",(a-t)*1e3,(b-a)*1e3,
                           (c-b)*1e3,(e-d)*1e3,(f-e)*1e5);
    }
}
