/* Numeric check of the F_n polynomial-growth regime of Section 3.7 (Theorem free-polynomial), n = 2.
   Usage: free_poly_check c p R seed [dumpfile]    prints "r W depth longest" for every macro of length 2..R.
   Macros: min(c * l^p, 2^l) distinct random words of each length l >= 2 (all words if c * l^p >= 2^l).
   For a macro m of length r, a dynamic program over positions of m gives
     W       = |m|_{G' \ {m}}, the fewest generators whose concatenation is m;
     depth   = 1 + min over those shortest segmentations of the largest macro depth (primitives 0);
     longest = the longest macro other than m that occurs anywhere inside m.
   Substrings are matched by a 64-bit rolling hash and then compared byte by byte. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define TBITS 22
#define TSIZE (1u << TBITS)
static uint64_t tkey[TSIZE]; static int tval[TSIZE];   /* open addressing: key = hash mixed with length, value = macro index + 1 */
static unsigned char **word; static int *wlen, *wdep, nm = 0, cap = 0;
static const uint64_t B = 0x9E3779B97F4A7C15ull;

static uint64_t rng = 88172645463325252ull;
static uint64_t xr(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }
static uint64_t key(uint64_t h, int len) { uint64_t k = h ^ ((uint64_t)len * 0xD6E8FEB86659FD93ull); return k ? k : 1; }
static uint64_t hash(const unsigned char *s, int len) { uint64_t h = 0; for (int i = 0; i < len; i++) h = h * B + s[i] + 1; return h; }

static int find(const unsigned char *s, int len, uint64_t h) {   /* macro index of s, or -1 */
    uint64_t k = key(h, len); uint32_t i = (uint32_t)(k >> (64 - TBITS));
    while (tkey[i]) {
        if (tkey[i] == k) { int m = tval[i] - 1; if (wlen[m] == len && !memcmp(word[m], s, len)) return m; }
        i = (i + 1) & (TSIZE - 1);
    }
    return -1;
}
static void insert(unsigned char *s, int len) {
    if (nm == cap) { cap = cap ? 2 * cap : 1024; word = realloc(word, cap * sizeof *word); wlen = realloc(wlen, cap * sizeof *wlen); wdep = realloc(wdep, cap * sizeof *wdep); }
    word[nm] = s; wlen[nm] = len; wdep[nm] = -1;
    uint64_t k = key(hash(s, len), len); uint32_t i = (uint32_t)(k >> (64 - TBITS));
    while (tkey[i]) i = (i + 1) & (TSIZE - 1);
    tkey[i] = k; tval[i] = nm + 1; nm++;
}

int main(int argc, char **argv) {
    double c = atof(argv[1]); int p = atoi(argv[2]), R = atoi(argv[3]); rng += atoll(argv[4]);
    int *start = calloc(R + 2, sizeof *start);            /* macros of length l are indices start[l] .. start[l+1]-1 */
    for (int l = 2; l <= R; l++) {
        start[l] = nm;
        double want = c; for (int i = 0; i < p; i++) want *= l;
        if (l < 30 && want >= (double)(1u << l)) {         /* every word of length l is a macro */
            for (uint32_t x = 0; x < (1u << l); x++) { unsigned char *s = malloc(l); for (int i = 0; i < l; i++) s[i] = (x >> i) & 1; insert(s, l); }
        } else {
            for (long t = 0; t < (long)want; ) { unsigned char *s = malloc(l); for (int i = 0; i < l; i++) s[i] = xr() & 1;
                if (find(s, l, hash(s, l)) >= 0) { free(s); continue; } insert(s, l); t++; }
        }
    }
    start[R + 1] = nm;
    if (argc > 5) { FILE *f = fopen(argv[5], "w");             /* optional: dump the macros for an independent check */
        for (int m = 0; m < nm; m++) { for (int i = 0; i < wlen[m]; i++) fputc('0' + word[m][i], f); fputc('\n', f); } fclose(f); }
    uint64_t *H = malloc((R + 1) * sizeof *H), *P = malloc((R + 1) * sizeof *P);
    int *L = malloc((R + 1) * sizeof *L), *D = malloc((R + 1) * sizeof *D);
    P[0] = 1; for (int i = 1; i <= R; i++) P[i] = P[i - 1] * B;
    for (int l = 2; l <= R; l++) for (int m = start[l]; m < start[l + 1]; m++) {
        const unsigned char *s = word[m]; int r = l, longest = 0;
        H[0] = 0; for (int i = 0; i < r; i++) H[i + 1] = H[i] * B + s[i] + 1;
        L[0] = 0; D[0] = 0;
        for (int i = 1; i <= r; i++) {
            int best = L[i - 1] + 1, dbest = D[i - 1];   /* the primitive s[i-1], depth 0 */
            for (int j = i - 2; j >= 0; j--) {
                int len = i - j; if (len == r) continue;   /* m may not use itself */
                int q = find(s + j, len, H[i] - H[j] * P[len]); if (q < 0) continue;
                if (len > longest) longest = len;
                int Lc = L[j] + 1, Dc = wdep[q] > D[j] ? wdep[q] : D[j];
                if (Lc < best || (Lc == best && Dc < dbest)) { best = Lc; dbest = Dc; }
            }
            L[i] = best; D[i] = dbest;
        }
        wdep[m] = 1 + D[r];
        printf("%d %d %d %d\n", r, L[r], wdep[m], longest);
    }
    return 0;
}
