#!/usr/bin/env python3
"""Paper §5.2 numbers about the chains of steps (pipeline/chains.py outputs; k = 0 is the main theorem).

Usage: chains.py FLT HODGE RH_ALPOGE RH_READABLE RH_COMPACT FLT_SIZE HODGE_SIZE RH_SIZE RH_CITED_BY
  the first five are chain.tsv files, the next three size_chain.tsv (heaviest path), the last Alpöge's cited_by.tsv.
"""
import math
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "pipeline"))
from common import rows

WORKS = ("FLT", "Hodge", "RH Alpöge", "RH readable", "RH compact")


def bottom_up(chain, col):
    return [float(r[col]) for r in reversed(chain)]


def main():
    chains = {w: list(rows(p)) for w, p in zip(WORKS, sys.argv[1:6])}
    sizes = {w: list(rows(p)) for w, p in zip(WORKS[:3], sys.argv[6:9])}
    for w, c in chains.items():
        t0, i0 = bottom_up(c, "T0_log2_n"), bottom_up(c, "log2_I_unw")
        u = bottom_up(c, "log2_U") if "log2_U" in c[0] else [0]   # older chain tables have no log2_U column
        up = [b - a for a, b in zip(t0, t0[1:])]
        jumps = sum(sorted(up, reverse=True)[:5]) / (t0[-1] - t0[0])
        fifth = t0[:math.ceil(len(t0) / 5)]
        print(f"§5.2 {w}: {len(c)} steps; T0 2^{t0[0]:.2f} at the first step, 2^{t0[-1]:.2f} at the top; "
              f"unwrapped length falls {sum(y < x for x, y in zip(u, u[1:]))} times; five largest jumps {100 * jumps:.0f}% of the rise; max T0 in the first "
              f"fifth 2^{max(fifth):.1f}; I0 below the top three steps at most 2^{max(i0[:-3]):.2f}, at the top 2^{i0[-1]:.2f}; "
              f"smallest statement 2^{min(bottom_up(c, 'log2_S_G')):.2f}")
    f = bottom_up(chains["FLT"], "log2_I_unw")
    print("§5.2 FLT: I0 at steps 91-100 from the bottom (x = 91 is the 92nd step): " + ", ".join(f"{x:.0f}" for x in f[91:101]))
    for w, s in sizes.items():
        c = chains[w]
        shared = next((k for k, (a, b) in enumerate(zip(c, s)) if a["name"] != b["name"]), len(s))
        low = "; ".join(f"{r['name']} ({r['step_depth']}, 2^{float(r['log2_S_G']):.2f})" for r in s if int(r["step_depth"]) <= 6)
        proof = float(s[0]["log2_S_G"]) + float(s[0]["log2_I_unw"])
        print(f"§5.2 {w}: heaviest path {len(s)} steps; follows the chain for its top {shared} steps (main theorem "
              f"included); its theorems with <= 6 steps beneath (steps, statement): {low}; it ends at {s[-1]['name']} "
              f"(unwrapped 2^{float(s[-1]['log2_U']):.1f}; the main theorem's proof 2^{proof:.1f})")
    cited = list(rows(sys.argv[9]))
    print("§5.2 Alpöge: steps cited by UpperTheory.FinalTheorems.everyCharacter: "
          + ", ".join(f"{r['name']} ({r['step_depth']} steps, 2^{float(r['log2_U']):.1f})" for r in cited[:3]))
    t0 = [float(r["T0_log2_n"]) for r in chains["RH Alpöge"]]
    print(f"§5.2 Alpöge: T0 from k = 3 to k = 2: 2^{t0[3]:.2f} -> 2^{t0[2]:.2f} (x 2^{t0[2] - t0[3]:.0f})")


if __name__ == "__main__":
    main()
