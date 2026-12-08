#!/usr/bin/env python3
"""Paper §3.3-3.6: the numbers that compare the three Mathlib versions (October 2024, 2025, 2026), read from the
run_corpus.sh outputs of each version (elements.tsv and tables/).

Usage: versions.py OUT_2024 OUT_2025 OUT_2026      (each a run_corpus.sh out/ directory)
"""
import os
import sys

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "pipeline"))
from common import rows, sci


def main():
    outs = sys.argv[1:4]
    el = [list(rows(f"{d}/elements.tsv")) for d in outs]
    hist = [{k: {int(r["bin"]): int(r["n"]) for r in rows(f"{d}/tables/{k}.tsv")} for k in ("hist_log2u", "hist_depth")} for d in outs]
    n = [sum(h["hist_depth"].values()) for h in hist]  # written elements, unsafe/partial left out (as Figs. 2-5)
    print(f"§3.3 'written elements grew by 47%': {n[0]:,} -> {n[2]:,} (+{100 * (n[2] / n[0] - 1):.1f}%)")
    below = [sum(v for b, v in h["hist_log2u"].items() if b < 21) for h in hist]
    deep = [sum(v for b, v in h["hist_depth"].items() if b >= 200) for h in hist]
    print(f"§3.3 elements below 2^21: {below[0]:,} -> {below[2]:,}; depth >= 200: {deep[0]:,} -> {deep[2]:,} "
          f"(x{deep[2] / deep[0]:.1f}); max depth {max(hist[0]['hist_depth'])} -> {max(hist[2]['hist_depth'])}")
    rise = []
    for h in hist:                                   # Fig. 2(a) in bins of width 2: the bin [2, 4) and the peak
        c = {b: h["hist_log2u"].get(b, 0) + h["hist_log2u"].get(b + 1, 0) for b in range(0, max(h["hist_log2u"]) + 1, 2)}
        rise.append(f"{c[2]:,} at 2-3 bits, peak {max(c.values()):,}")
    print(f"§3.3 Fig. 2(a) rise: " + " | ".join(rise))
    w100 = [np.median([float(r["log2_unwrapped"]) for r in e if 90 <= int(r["wrapped"]) <= 110]) for e in el]
    print(f"§3.4 median unwrapped at about 100 tokens (wrapped 90-110): " + " / ".join(f"2^{x:.1f}" for x in w100))
    lo, hi = [], []
    for d in outs:                                   # adaptive bins of at least 200 elements (the last may hold fewer)
        a = [(float(r["depth"]), float(r["median_wrapped"])) for r in rows(f"{d}/tables/adaptive_depth_wrapped.tsv") if int(r["n"]) >= 200]
        lo += [m for x, m in a if x <= 200]; hi += [m for x, m in a if x > 200]
    print(f"§3.5 median wrapped length {min(lo):.0f}-{max(lo):.0f} tokens up to depth 200, {min(hi):.0f}-{max(hi):.0f} beyond")
    e26 = el[2]
    deepest = max(e26, key=lambda r: (int(r["depth"]), float(r["log2_unwrapped"])))
    longest = max(e26, key=lambda r: float(r["log2_unwrapped"]))
    print(f"§3.6 max depth {deepest['depth']}: {deepest['name']}, unwrapped {sci(float(deepest['log2_unwrapped']))}")
    t = [(float(r["depth"]), float(r["median_log2u"])) for r in rows(f"{outs[2]}/tables/adaptive_depth_log2u.tsv")]
    x, m = min(t, key=lambda p: abs(p[0] - int(longest["depth"])))
    print(f"§3.6 longest element {longest['name']}: depth {longest['depth']}, {sci(float(longest['log2_unwrapped']))}; "
          f"median at that depth {sci(m)} (bin at depth {x:g})")
    a150 = []
    for d in outs:
        t = [(float(r["depth"]), float(r["median_log2u"])) for r in rows(f"{d}/tables/adaptive_depth_log2u.tsv")]
        x, m = min(t, key=lambda p: abs(p[0] - 150))
        a150.append(f"2^{m:.0f} (bin at depth {x:g})")
    print("§3.6 medians at depth 150: " + " / ".join(a150))


if __name__ == "__main__":
    main()
