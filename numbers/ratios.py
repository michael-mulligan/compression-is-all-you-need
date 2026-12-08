#!/usr/bin/env python3
"""Paper §5 numbers about T0 and I0 of written theorems, from the ratio tables (ratio.py; the AI works copy-merged,
as in Fig. 6). log2 I0 = log2 |B|_G - log2 |S|_G; log2 T0 = log2 unwrapped - log2 wrapped.

Usage: ratios.py MATHLIB TP OAI FLT GRH RH_READABLE RH_COMPACT MATHLIB_ELEMENTS FLT_ELEMENTS
  the first seven are ratio tables (run_corpus.sh: ratio_mathlib.tsv of the FLT run, ratio_merged.tsv of the works);
  MATHLIB_ELEMENTS: elements.tsv of Mathlib Aug 2026 (db584cd); FLT_ELEMENTS: elements.tsv of the FLT run.
"""
import os
import sys
from collections import Counter

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "pipeline"))
from common import rows

HODGE = "OAI.AlgebraicGeometry.HodgeConjecture.MainSolution.hodge_conjecture_for_cm_abelian_varieties"


def table(path):
    r = list(rows(path))
    return {"name": [x["name"] for x in r], "T0": np.array([float(x["T0_log2_n"]) for x in r]),
            "I0": np.array([float(x["log2_I_unw"]) for x in r]), "S": np.array([float(x["log2_S_G"]) for x in r]),
            "body": np.array([int(x["B_w"]) for x in r]), "depth": [x["depth"] for x in r]}


def row(t, name):
    i = t["name"].index(name)
    return t["T0"][i], t["I0"][i], t["S"][i], t["depth"][i]


def main():
    g = dict(zip(("Mathlib", "ten proofs", "October", "FLT", "Alpöge", "RH readable", "RH compact"), map(table, sys.argv[1:8])))
    g["OpenAI (ten proofs + October)"] = {k: (np.concatenate([g["ten proofs"][k], g["October"][k]]) if isinstance(v, np.ndarray)
                                             else g["ten proofs"][k] + g["October"][k]) for k, v in g["October"].items()}
    for k, t in g.items():
        neg = t["I0"] < 0
        print(f"{k}: {len(t['I0']):,} theorems; log2 I0 <= 20: {100 * np.mean(t['I0'] <= 20):.1f}%; I0 < 1: {100 * neg.mean():.1f}%, "
              f"of which proofs of at most 3 tokens {100 * np.mean(t['body'][neg] <= 3):.0f}%")
    j, k = max(((int(np.argmax(t["I0"])), k) for k, t in g.items()), key=lambda p: g[p[1]]["I0"][p[0]])
    print(f"§5.2 largest I0 of any theorem: {g[k]['name'][j]} ({k}), 2^{g[k]['I0'][j]:.2f}")
    t0, i0, s, d = row(g["FLT"], "fermat_last_theorem")
    flt_el = next(r for r in rows(sys.argv[9]) if r["name"] == "fermat_last_theorem")
    print(f"§5 FLT: written body/statement {flt_el['body']}/{flt_el['sig']} = {int(flt_el['body']) / int(flt_el['sig']):.2f}; "
          f"T0 2^{t0:.3f}, I0 2^{i0:.3f}, statement 2^{s:.2f}, depth {d}")
    ml = max(rows(sys.argv[8]), key=lambda r: float(r["T0_log2"]))
    print(f"§5.2 largest T0 over written Mathlib elements (Aug 2026): 2^{float(ml['T0_log2']):.1f} ({ml['name']})")
    m = g["Mathlib"]
    print("§5.2 largest I0 among Mathlib theorems: " + ", ".join(f"{m['name'][i]} 2^{m['I0'][i]:.1f}" for i in np.argsort(-m["I0"])[:3]))
    for k in ("October", "Alpöge"):
        t = g[k]; above = t["T0"] > t0
        top = Counter(".".join(n.split(".")[:3]) for n, a in zip(t["name"], above) if a).most_common(5)
        print(f"§5.2 {k} theorems with larger T0 than FLT's top theorem: {above.sum():,} (within 0.5 bit of it: "
              f"{(abs(t['T0'] - t0) < 0.5).sum()}); most common name prefixes {top}")
    print("§5.2 main theorems: T0, I0, statement, depth")
    for k, nm in (("October", HODGE), ("Alpöge", "riemannHypothesis"), ("RH readable", "riemannHypothesis"),
                  ("RH compact", "riemannHypothesis")):
        t0_, i0_, s_, d_ = row(g[k], nm)
        print(f"  {k} {nm.rsplit('.', 1)[-1]}: T0 2^{t0_:.3f}, I0 2^{i0_:.3f}, statement 2^{s_:.2f}, depth {d_}")
    a, r = row(g["Alpöge"], "riemannHypothesis")[0], row(g["RH readable"], "riemannHypothesis")[0]
    print(f"§5.2 three proofs of RH differ in T0 by 2^{a - r:.1f} (Alpöge vs readable)")


if __name__ == "__main__":
    main()
