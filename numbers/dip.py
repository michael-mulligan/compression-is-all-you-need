#!/usr/bin/env python3
"""Paper §3.6: where a change of unwrapped length between two Mathlib versions enters (the dip of the October 2025
curve; the record traced it to `CauSeq.Completion.instDivInvMonoid._proof_4` and `ENNReal.instDivInvMonoid._proof_4`,
generated proofs that grew several-fold while their source did not change; measured on graphs without --fields,
October 2025 -> April 2026).

From each NAME, follow the dominant child in the new version (largest log2 w + log2 |child|) down to a primitive and
print log2 |u| in both versions; the change enters where it drops between an element and its dominant child.
Usage: dip.py OLD_DATA OLD_GRAPH NEW_DATA NEW_GRAPH NAME [NAME ...]     (DATA: extraction dir; GRAPH: graph.py table)
"""
import math
import os
import sys
from collections import defaultdict

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "pipeline"))
from common import read_edges, rows


def load(data, graph):
    info, name_of = {}, {}
    for r in rows(graph):
        name_of[int(r["id"])] = r["name"]
        info[r["name"]] = (int(r["id"]), float(r["log2_unwrapped"]), r["primitive"] == "1")
    edges = {u: s + b for u, s, b in read_edges(f"{data}/edges.tsv")}
    return info, name_of, edges


def children(v, nm):
    """(log2 w + log2 |child|, child) of element nm in version v, largest first."""
    info, name_of, edges = v
    w = defaultdict(int)
    for t, k in edges.get(info[nm][0], []):
        w[name_of[t]] += k
    return sorted(((math.log2(k) + info[c][1], c) for c, k in w.items()), reverse=True)


def main():
    old, new = load(*sys.argv[1:3]), load(*sys.argv[3:5])
    for nm in sys.argv[5:]:
        path, u = [], nm
        while u is not None and len(path) < 500:
            o = old[0].get(u)
            path.append((u, new[0][u][1], o[1] if o else float("nan")))
            if new[0][u][2]:
                break
            cs = children(new, u)
            u = cs[0][1] if cs else None
        drops = [(abs((a[1] - a[2]) - (b[1] - b[2])), a, b) for a, b in zip(path, path[1:])
                 if not math.isnan(a[2]) and not math.isnan(b[2])]
        print(f"{nm}: change {path[0][1] - path[0][2]:+.1f} bits; it enters at:")
        for size, a, b in sorted(drops, reverse=True)[:3]:
            print(f"  {a[0]} ({a[1] - a[2]:+.1f} bits here, {b[1] - b[2]:+.1f} at its dominant child {b[0]})")


if __name__ == "__main__":
    main()
