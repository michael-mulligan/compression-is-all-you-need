#!/usr/bin/env python3
"""T0 and I0 of every written theorem (paper §5).

For each written theorem u of ORIGIN with a signature and a body (ELEMENTS_TSV):
  log2_S_G   = log2 |S|_G, the unwrapped length of the statement: sum over u's signature references of weight * |v|;
  log2_B_G   = log2 |B|_G, the same over the proof's references (an FLT card: its solution's proof);
  log2_I_unw = log2 I0 = log2_B_G - log2_S_G;
  T0_log2_n  = log2 T0 = log2 |u| (NODES_TSV) - log2 wrapped length.
depth, S_w, B_w (written signature, body), T0_log2 and I0 (written) are copied from ELEMENTS_TSV.
Unsafe or partial elements are left out.

Usage: ratio.py EDGES_TSV NODES_TSV ELEMENTS_TSV ORIGIN OUT_TSV
"""
import argparse
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import flt_pairs, is_unsafe, l2sum, read_edges, rows


def main():
    ap = argparse.ArgumentParser()
    for x in ("edges", "nodes", "elements", "origin", "out"):
        ap.add_argument(x)
    a = ap.parse_args()
    el = {r["name"]: r for r in rows(a.elements) if r["kind"] == "thm" and int(r["sig"]) > 0 and int(r["body"]) > 0}
    name, kind, mod, flags, l2u, own = {}, {}, {}, {}, {}, {}
    for r in rows(a.nodes):
        i = int(r["id"]); name[i] = r["name"]; kind[i] = r["kind"]; mod[i] = r["module"]; flags[i] = r["flags"]
        l2u[i] = float(r["log2_unwrapped"])
        if r["origin"] == a.origin:
            own[r["name"]] = i
    solution = flt_pairs(name, kind, mod, flags)
    wanted = set(own.values())
    sig, body = {}, {}
    for u, s, b in read_edges(a.edges, wanted):
        sig[u] = [(w, v) for v, w in s]
        body[u] = [(w, v) for v, w in b]
    n = skipped = 0
    with open(a.out, "w") as fh:
        fh.write("name\tdepth\tS_w\tB_w\tT0_log2\tI0\tlog2_S_G\tlog2_B_G\tlog2_I_unw\tT0_log2_n\n")
        for nm, r in el.items():
            u = own.get(nm)
            if u is None or is_unsafe(flags[u]):
                skipped += 1; continue
            lS = l2sum([(w, l2u[v]) for w, v in sig.get(u, [])])
            lB = l2sum([(w, l2u[v]) for w, v in body.get(solution.get(u, u), [])])
            if lS == float("-inf") or lB == float("-inf"):
                skipped += 1; continue
            fh.write(f"{nm}\t{r['depth']}\t{r['sig']}\t{r['body']}\t{r['T0_log2']}\t{r['I0']}\t{lS:.3f}\t{lB:.3f}\t"
                     f"{lB - lS:.3f}\t{l2u[u] - math.log2(int(r['wrapped'])):.3f}\n")
            n += 1
    print(f"{a.origin}: wrote {n} theorems, skipped {skipped}")


if __name__ == "__main__":
    main()
