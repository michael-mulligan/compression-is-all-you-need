#!/usr/bin/env python3
"""Paper §5.2: in the two rewrites, 99% (readable) and 94% (compact) of the unwrapped length of the Riemann
Hypothesis lies in copies of one numerical constant c (New.Parameters.constantBound, Parameters.c), which unwraps to
2^404 / 2^415 and occurs about 2^73 / 2^87 times in RH's full expansion.

The number of copies of v in the expansion of ROOT is the number of weighted paths ROOT -> v (product of edge weights);
the share of |ROOT| in copies of v is paths * |v| / |ROOT|. Graph as in run_corpus.sh (fields rule).
Usage: constant_share.py DATA_DIR ROOT CONSTANT        e.g. constant_share.py data riemannHypothesis Parameters.c
"""
import math
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "pipeline"))
from graph import build


def main():
    data, root, const = sys.argv[1:4]
    G = build(data, fields=True)
    idx = {nm: i for i, nm in enumerate(G.names)}
    r, c = G.comp[idx[root]], G.comp[idx[const]]
    paths = [0] * len(G.order); paths[r] = 1
    for x in reversed(G.order):                      # dependents before their dependencies
        if paths[x] and not G.prim[x]:
            for k in range(G.ptr[x], G.ptr[x + 1]):
                paths[G.md[k]] += paths[x] * G.mw[k]
    share = paths[c] * G.U[c] / G.U[r]
    print(f"§5.2 {const}: unwraps to 2^{G.log2U[c]:.2f}; occurs 2^{math.log2(paths[c]):.2f} times in the expansion of "
          f"{root} (2^{G.log2U[r]:.2f}); share of its unwrapped length {100 * share:.1f}%")


if __name__ == "__main__":
    main()
