#!/usr/bin/env python3
"""The distributions and median curves of paper §3 (Figs. 2-5) for one corpus, and its row of Table 5.

Population: the written elements of ORIGIN (ELEMENTS_TSV), leaving out elements Lean marks unsafe or partial.
With --include-generated, Figs. 2(a), 2(c) and 5 use every non-primitive element of ORIGIN instead (§3.2: this
adds a peak at small values and leaves Fig. 5 unchanged).
Writes to OUTDIR:
  hist_log2u.tsv, hist_wrapped.tsv, hist_depth.tsv          Fig. 2 (unit bins; wrapped length up to 380)
  med_*.tsv                                                  medians per unit bin
  adaptive_*.tsv                                             medians over bins of >= 200 elements (Figs. 3-5)
  summary.txt   Table 5: written elements, max depth, median wrapped length; slopes fit by least squares to the
                unit-bin medians with >= 20 elements: bits/level (depths 1-300), tokens/level (depths 1-300),
                bits/token (wrapped 20-250); and the §3 numbers (longest and deepest element, cycles, examples).

Usage: tables.py NODES_TSV ELEMENTS_TSV OUTDIR [--origin mathlib] [--include-generated]
"""
import argparse
import math
import os
import sys
from collections import Counter, defaultdict

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "pipeline"))
from common import adaptive, fit, is_unsafe, medians, rows, sci, write_tsv

EXAMPLES = ["VectorBundleCore.isOpenMap_proj", "ContDiffBump.integrable", "differentiable_completedZeta₀",
            "Hyperreal.infinitesimal_zero"]                                    # §3.4
WMAX = 380


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("nodes"); ap.add_argument("elements"); ap.add_argument("outdir")
    ap.add_argument("--origin", default="mathlib"); ap.add_argument("--include-generated", action="store_true")
    a = ap.parse_args()
    os.makedirs(a.outdir, exist_ok=True)
    out = []

    def say(s=""):
        print(s); out.append(s)

    written = None if a.include_generated else {r["name"] for r in rows(a.elements)}
    names, depth, l2u, comp, comp_size, flags, dropped = [], [], [], [], [], [], set()
    for r in rows(a.nodes):
        if r["origin"] != a.origin or r["primitive"] == "1":
            continue
        if is_unsafe(r["flags"]):
            dropped.add(r["name"]); continue
        if written is not None and r["name"] not in written:
            continue
        names.append(r["name"]); depth.append(int(r["depth"])); l2u.append(float(r["log2_unwrapped"]))
        comp.append(r["comp"]); comp_size.append(int(r["compSize"])); flags.append(r["flags"])
    depth, l2u = np.array(depth), np.array(l2u)
    say(f"Dropped elements marked unsafe or partial: {len(dropped)}")
    say(f"Figs. 2(a), 2(c), 5: {'all non-primitive' if a.include_generated else 'written'} elements")
    say(f"Median depth {np.median(depth):.0f}, median log2 unwrapped {np.median(l2u):.1f}")
    cyc = defaultdict(list)
    for nm, c, s in zip(names, comp, comp_size):
        if s > 1:
            cyc[c].append(nm)
    say(f"Components with 2+ members containing these elements: {len(cyc)}; sizes (members here): "
        f"{sorted(Counter(len(v) for v in cyc.values()).items())}")
    i = int(np.argmax(l2u))
    say(f"Longest element: {names[i]} depth {depth[i]}, log2 {l2u[i]:.1f}, {sci(l2u[i])}")
    dmax = depth.max()
    deepest = [j for j in np.where(depth == dmax)[0]]
    say(f"Max depth: {dmax}: " + ", ".join(f"{names[j]} ({sci(l2u[j])})" for j in deepest[:5]))

    en, ed, el, ew = [], [], [], []
    for r in rows(a.elements):
        if r["name"] in dropped:
            continue
        en.append(r["name"]); ed.append(int(r["depth"])); el.append(float(r["log2_unwrapped"])); ew.append(int(r["wrapped"]))
    ed, el, ew = np.array(ed), np.array(el), np.array(ew)
    say(f"Source-backed elements: {len(en)}; max depth {ed.max()}; median wrapped {np.median(ew):.0f}")
    say("Section 3.4 examples:")
    idx = {nm: k for k, nm in enumerate(en)}
    for nm in EXAMPLES:
        k = idx.get(nm)
        say(f"  {nm}: not among source-backed elements" if k is None else
            f"  {nm}: wrapped {ew[k]}, depth {ed[k]}, unwrapped {sci(el[k])}")

    med_d_u, med_d_w = medians(depth, l2u), medians(ed, ew)
    keep = ew <= WMAX
    med_w_u = medians(ew[keep], el[keep])
    write_tsv(f"{a.outdir}/med_depth_log2u.tsv", ["depth", "n", "median_log2u"], med_d_u)
    write_tsv(f"{a.outdir}/med_depth_wrapped.tsv", ["depth", "n", "median_wrapped"], med_d_w)
    write_tsv(f"{a.outdir}/med_wrapped_log2u.tsv", ["wrapped", "n", "median_log2u"], med_w_u)
    write_tsv(f"{a.outdir}/adaptive_depth_log2u.tsv", ["depth", "n", "median_log2u"], adaptive(depth, l2u))
    write_tsv(f"{a.outdir}/adaptive_depth_wrapped.tsv", ["depth", "n", "median_wrapped"], adaptive(ed, ew))
    write_tsv(f"{a.outdir}/adaptive_wrapped_log2u.tsv", ["wrapped", "n", "median_log2u"], adaptive(ew[keep], el[keep]))
    hists = {"hist_log2u": Counter(int(math.floor(v)) for v in l2u), "hist_wrapped": Counter(int(v) for v in ew[keep]),
             "hist_depth": Counter(int(v) for v in depth)}
    for nm, h in hists.items():
        write_tsv(f"{a.outdir}/{nm}.tsv", ["bin", "n"], sorted(h.items()))
        pk = max(h, key=h.get)
        say(f"{nm}: peak at {pk} ({h[pk]} elements), range {min(h)}-{max(h)}")

    s_du, k_du = fit(med_d_u, 1, 300, 20)
    s_wu, k_wu = fit(med_w_u, 20, 250, 20)
    s_dw, k_dw = fit(med_d_w, 1, 300, 20)
    say(f"Fig. 5 slope: {s_du:.3f} bits/level (depths 1-300, bins >= 20, {k_du} bins)")
    say(f"Fig. 3 slope: {s_wu:.3f} bits/token (wrapped 20-250, bins >= 20, {k_wu} bins)")
    say(f"Fig. 4 slope: {s_dw:.3f} tokens/level (depths 1-300, bins >= 20, {k_dw} bins)")
    with open(f"{a.outdir}/summary.txt", "w") as f:
        f.write("\n".join(out) + "\n")


if __name__ == "__main__":
    main()
