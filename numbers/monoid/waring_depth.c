/* Depth and wrapped length of the Waring macros m^k in A_1 (Section 3.7), same method as regime_check.py.
   Usage: waring_depth k N    prints "m W depth" for every macro m^k <= N (m >= 2).
   L[v] = fewest generators summing to v; D[v] = min over shortest representations of the largest macro depth (0 if only 1s).
   For a macro v the representation may not use v itself; its depth is 1 + that minimum. */
#include <stdio.h>
#include <stdlib.h>

int main(int argc, char **argv) {
    int k = atoi(argv[1]); long N = atol(argv[2]);
    long coins[100000]; int depc[100000]; int nc = 0;
    coins[nc] = 1; depc[nc] = 0; nc++;                      /* the primitive */
    for (long m = 2;; m++) { long p = 1; for (int i = 0; i < k; i++) p *= m; if (p > N) break; coins[nc] = p; depc[nc] = -1; nc++; }
    unsigned char *L = malloc(N + 1), *D = malloc(N + 1);
    L[0] = 0; D[0] = 0;
    int next = 1;                                           /* index of the next macro to reach */
    for (long v = 1; v <= N; v++) {
        int is_macro = (next < nc && coins[next] == v);
        int best = 255;
        for (int i = 0; i < nc && coins[i] <= v; i++) {
            if (is_macro && coins[i] == v) continue;   /* a macro may not use itself; the primitive 1 may */
            int t = L[v - coins[i]]; if (t < best) best = t;
        }
        int dmin = 255;
        for (int i = 0; i < nc && coins[i] <= v; i++) {
            if ((is_macro && coins[i] == v) || L[v - coins[i]] != best) continue;
            int x = depc[i] > D[v - coins[i]] ? depc[i] : D[v - coins[i]];
            if (x < dmin) dmin = x;
        }
        if (is_macro) {
            depc[next] = 1 + dmin; L[v] = 1; D[v] = depc[next];
            printf("%d %d %d\n", next + 1, best + 1, depc[next]);   /* m = next + 1 since coins[next] = (next+1)^k */
            next++;
        } else { L[v] = best + 1; D[v] = dmin; }
    }
    return 0;
}
