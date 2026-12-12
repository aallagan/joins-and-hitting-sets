/*
 * join_enum.c -- exhaustive lower-bound certificates for the join thresholds
 * theta_ell(H) = least n such that H v I_n is not ell-choosable.
 *
 * Usage:
 *   gcc -O2 -o join_enum join_enum.c
 *   ./join_enum GRAPH ELL THETA
 *     GRAPH : K12 K13 K22 K14 K23 K113   (fixed graph H, vertices 0..r-1)
 *     ELL   : list size
 *     THETA : claimed threshold (the value attained by the construction)
 *   ./join_enum all        runs every case reported in the paper
 *
 * Method (Appendix of the paper).  Every ell-assignment of H is, up to colour
 * relabelling, a vector of nonnegative multiplicities n_S on the nonempty
 * vertex sets S (the colour supports) with all row sums equal to ell.  For each
 * vector the program lists the images of all proper choice functions, rejects
 * the vector if some image has fewer than ell colours (not admissible), keeps
 * the inclusion-minimal images, splits them into forced ones (size ell, set M0)
 * and the others (M'), and evaluates
 *     bound = |M0| + ceil(|M'| / cap),
 * cap being the largest number of members of M' containing one ell-set.
 * Every vector with bound < THETA is then decided exactly: the covering number
 * is |M0| plus the least number of ell-sets covering M', and the recursion
 *     Dec(T, j) = OR_{C subset T_0, |C| = ell} Dec(T minus members containing C, j-1)
 * shows that M' cannot be covered by THETA-1-|M0| ell-sets.  The program also
 * counts the admissible vectors whose covering number equals THETA.
 * All arithmetic is on integers; the exit status is nonzero if a vector with
 * covering number below THETA is found.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define MAXV 6
#define MAXC 32
#define HSIZE 8192

static int V, ELL, THETA;
static uint32_t adj[MAXV];
static int nsup, nnon;            /* supports: nonsingletons first, then singletons */
static uint32_t sup[64];
static int mult[64];

static long long n_vectors, n_admissible, n_decided, n_extremal;
static long long min_bound;
static int violation;

/* per-vector data */
static int ncol;
static uint32_t colsup[MAXC];
static int lst[MAXV][MAXC], lsz[MAXV];

/* image hash set with generation stamps */
static uint32_t hkey[HSIZE];
static unsigned hgen[HSIZE];
static unsigned gen = 1;
static uint32_t imgs[HSIZE];
static int nimg, too_small;

static unsigned hfun(uint32_t x) { x ^= x >> 16; x *= 0x7feb352dU; x ^= x >> 15; x *= 0x846ca68bU; x ^= x >> 16; return x & (HSIZE - 1); }

static int hinsert(uint32_t k) {           /* returns 1 if newly inserted */
    unsigned h = hfun(k);
    while (hgen[h] == gen) { if (hkey[h] == k) return 0; h = (h + 1) & (HSIZE - 1); }
    hgen[h] = gen; hkey[h] = k; return 1;
}
static int hfind(uint32_t k) {
    unsigned h = hfun(k);
    while (hgen[h] == gen) { if (hkey[h] == k) return 1; h = (h + 1) & (HSIZE - 1); }
    return 0;
}

/* counting map for ell-subsets (cap) */
static uint32_t ckey[HSIZE]; static unsigned cgen[HSIZE]; static int cval[HSIZE];
static int cinc(uint32_t k) {
    unsigned h = hfun(k);
    while (cgen[h] == gen) { if (ckey[h] == k) return ++cval[h]; h = (h + 1) & (HSIZE - 1); }
    cgen[h] = gen; ckey[h] = k; cval[h] = 1; return 1;
}

static int col_at[MAXV];
static void dfs(int v, uint32_t img) {
    if (too_small) return;
    if (v == V) {
        if (__builtin_popcount(img) < ELL) { too_small = 1; return; }
        if (hinsert(img)) imgs[nimg++] = img;
        return;
    }
    for (int t = 0; t < lsz[v]; t++) {
        int c = lst[v][t], ok = 1;
        for (int u = 0; u < v; u++) if ((adj[v] >> u & 1) && col_at[u] == c) { ok = 0; break; }
        if (!ok) continue;
        col_at[v] = c;
        dfs(v + 1, img | (1U << c));
    }
}

/* exact decision: can the sets T[0..n-1] be covered by at most j ell-sets? */
static int cmpu(const void *a, const void *b) {
    uint32_t x = *(const uint32_t *)a, y = *(const uint32_t *)b;
    return (x > y) - (x < y);
}
/* largest number of members of T containing one ell-set */
static int capof(const uint32_t *T, int n) {
    int tot = 0;
    for (int i = 0; i < n; i++) {
        int k = __builtin_popcount(T[i]), c = 1;
        for (int t = 0; t < ELL; t++) c = c * (k - t) / (t + 1);
        tot += c;
    }
    uint32_t *A = malloc(sizeof(uint32_t) * (size_t)tot);
    int m = 0;
    for (int i = 0; i < n; i++)
        for (uint32_t s = T[i]; s; s = (s - 1) & T[i])
            if (__builtin_popcount(s) == ELL) A[m++] = s;
    qsort(A, (size_t)m, sizeof(uint32_t), cmpu);
    int best = 0;
    for (int i = 0; i < m;) { int k = i; while (k < m && A[k] == A[i]) k++; if (k - i > best) best = k - i; i = k; }
    free(A);
    return best;
}

static int dec(const uint32_t *T, int n, int j) {
    if (n == 0) return 1;
    if (j == 0) return 0;
    if ((long long)j * capof(T, n) < n) return 0;     /* counting bound */
    uint32_t t0 = T[0];
    uint32_t *R = malloc(sizeof(uint32_t) * (size_t)n);
    int found = 0;
    for (uint32_t s = t0; s && !found; s = (s - 1) & t0) {
        if (__builtin_popcount(s) != ELL) continue;
        int m = 0;
        for (int i = 0; i < n; i++) if ((T[i] & s) != s) R[m++] = T[i];
        if (dec(R, m, j - 1)) found = 1;
    }
    free(R);
    return found;
}

static void process(void) {
    n_vectors++;
    ncol = 0;
    for (int v = 0; v < V; v++) lsz[v] = 0;
    for (int i = 0; i < nsup; i++)
        for (int m = 0; m < mult[i]; m++) {
            colsup[ncol] = sup[i];
            for (int v = 0; v < V; v++) if (sup[i] >> v & 1) lst[v][lsz[v]++] = ncol;
            ncol++;
        }
    gen++; nimg = 0; too_small = 0;
    dfs(0, 0);
    if (too_small) return;
    n_admissible++;

    static uint32_t M1[HSIZE];
    int n0 = 0, n1 = 0;
    for (int i = 0; i < nimg; i++) {
        uint32_t T = imgs[i];
        int minimal = 1;
        for (uint32_t s = (T - 1) & T; s; s = (s - 1) & T)
            if (__builtin_popcount(s) >= ELL && hfind(s)) { minimal = 0; break; }
        if (!minimal) continue;
        if (__builtin_popcount(T) == ELL) n0++; else M1[n1++] = T;
    }
    long long bound = n0;
    if (n1 > 0) {
        int cap = 0;
        for (int i = 0; i < n1; i++)
            for (uint32_t s = M1[i]; s; s = (s - 1) & M1[i])
                if (__builtin_popcount(s) == ELL) { int c = cinc(s); if (c > cap) cap = c; }
        bound += (n1 + cap - 1) / cap;
    }
    if (bound < min_bound) min_bound = bound;
    if (bound < THETA) {
        n_decided++;
        int j = THETA - 1 - n0;
        if (j < 0 || dec(M1, n1, j)) {
            violation = 1;
            printf("  VIOLATION: covering number below %d for vector", THETA);
            for (int i = 0; i < nsup; i++) if (mult[i]) printf(" S%x:%d", sup[i], mult[i]);
            printf("\n");
        }
    }
    if (bound <= THETA && THETA - n0 >= 0 && dec(M1, n1, THETA - n0)) n_extremal++;
}

static int rem[MAXV];
static void enumerate(int idx) {
    if (idx == nnon) {
        for (int v = 0; v < V; v++) mult[nnon + v] = rem[v];
        process();
        return;
    }
    uint32_t S = sup[idx];
    int mx = ELL;
    for (int v = 0; v < V; v++) if ((S >> v & 1) && rem[v] < mx) mx = rem[v];
    for (int n = 0; n <= mx; n++) {
        mult[idx] = n;
        for (int v = 0; v < V; v++) if (S >> v & 1) rem[v] -= n;
        enumerate(idx + 1);
        for (int v = 0; v < V; v++) if (S >> v & 1) rem[v] += n;
    }
    mult[idx] = 0;
}

/* complete multipartite graph from part sizes */
static void multipartite(const int *parts, int np) {
    int part[MAXV], v = 0;
    for (int p = 0; p < np; p++) for (int i = 0; i < parts[p]; i++) part[v++] = p;
    V = v;
    for (int a = 0; a < V; a++) { adj[a] = 0; for (int b = 0; b < V; b++) if (part[a] != part[b]) adj[a] |= 1U << b; }
}

static int run(const char *g, int ell, int theta) {
    int p12[] = {1, 2}, p13[] = {1, 3}, p22[] = {2, 2}, p14[] = {1, 4}, p23[] = {2, 3}, p113[] = {1, 1, 3};
    if (!strcmp(g, "K12")) multipartite(p12, 2);
    else if (!strcmp(g, "K13")) multipartite(p13, 2);
    else if (!strcmp(g, "K22")) multipartite(p22, 2);
    else if (!strcmp(g, "K14")) multipartite(p14, 2);
    else if (!strcmp(g, "K23")) multipartite(p23, 2);
    else if (!strcmp(g, "K113")) multipartite(p113, 3);
    else { fprintf(stderr, "unknown graph %s\n", g); exit(2); }
    ELL = ell; THETA = theta;
    nsup = nnon = 0;
    for (uint32_t S = 1; S < (1U << V); S++) if (__builtin_popcount(S) > 1) sup[nsup++] = S;
    nnon = nsup;
    for (int v = 0; v < V; v++) sup[nsup++] = 1U << v;
    for (int v = 0; v < V; v++) rem[v] = ELL;
    n_vectors = n_admissible = n_decided = n_extremal = 0;
    min_bound = 1LL << 60; violation = 0;
    enumerate(0);
    printf("%-5s ell=%d  vectors=%lld  admissible=%lld  min_bound=%lld  decided_exactly=%lld  "
           "extremal(c=%d)=%lld  %s\n",
           g, ell, n_vectors, n_admissible, min_bound, n_decided, theta, n_extremal,
           violation ? "FAIL" : "theta confirmed");
    fflush(stdout);
    return violation;
}

int main(int argc, char **argv) {
    if (argc == 2 && !strcmp(argv[1], "all")) {
        int bad = 0;
        bad |= run("K12", 3, 9);
        bad |= run("K13", 3, 7);
        bad |= run("K22", 3, 5);
        bad |= run("K13", 4, 96);
        bad |= run("K22", 4, 36);
        bad |= run("K14", 3, 4);
        bad |= run("K23", 3, 5);
        bad |= run("K14", 4, 64);
        bad |= run("K23", 4, 35);
        bad |= run("K113", 4, 9);
        return bad;
    }
    if (argc != 4) { fprintf(stderr, "usage: %s GRAPH ELL THETA | all\n", argv[0]); return 2; }
    return run(argv[1], atoi(argv[2]), atoi(argv[3]));
}
