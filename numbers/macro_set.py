#!/usr/bin/env python3
"""Paper §3.7: the definition-like elements (type ending in `Sort u`, from extract/SortResult.lean) as the macro set.
"They are 3% of written elements; as the macro set they shorten the median element by about 2^11, [while] all
elements [as macros] shorten it by about 2^67" (Mathlib, October 2026, fields rule).

The length of u under a macro set M: every reference to an element of M (or a primitive) costs 1, every other element
is expanded. With every element in M this is the reference count R; with none, the unwrapped length U.
Printed: share of written elements in M; median over written elements of log2 U - log2 L_M and of log2 U - log2 R.

Usage: macro_set.py DATA_DIR SORT_RESULT_TSV ELEMENTS_TSV      (DATA_DIR with nodes.tsv, edges.tsv, ctors.tsv)
"""
import math
import os
import sys

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "pipeline"))
from common import rows
from graph import build


def main():
    data, sort_result, elements = sys.argv[1:4]
    G = build(data, fields=True)
    flagged = {r["name"] for r in rows(sort_result) if r["sort_result"] == "1"}
    in_set = np.ones(len(G.order), dtype=bool)        # a component is a macro if all its members are flagged
    np.logical_and.at(in_set, G.comp, np.array([nm in flagged for nm in G.names]))
    L, R = [0] * len(G.order), [0] * len(G.order)
    for c in G.order:
        if G.prim[c]:
            L[c] = R[c] = 1; continue
        for k in range(G.ptr[c], G.ptr[c + 1]):
            v, w = G.md[k], G.mw[k]
            R[c] += w; L[c] += w * (1 if (G.prim[v] or in_set[v]) else L[v])
    written = {r["name"] for r in rows(elements)}
    idx = [i for i, nm in enumerate(G.names) if nm in written and G.origin[i] == "mathlib" and not G.prim[G.comp[i]]]
    comps = [G.comp[i] for i in idx]
    share = np.mean([G.names[i] in flagged for i in idx])
    saved_m = np.median([G.log2U[c] - math.log2(L[c]) for c in comps])
    saved_all = np.median([G.log2U[c] - math.log2(max(1, R[c])) for c in comps])
    print(f"§3.7 written Mathlib elements {len(idx):,}; definition-like (type ends in Sort) {100 * share:.1f}%; "
          f"median bits saved: by them {saved_m:.1f}, by all elements {saved_all:.1f}")


if __name__ == "__main__":
    main()
