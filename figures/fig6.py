#!/usr/bin/env python3
"""Paper Fig. 6: log2 T0 against log2 I0 for written theorems, Mathlib (gray) and the AI-written works (blue), with
the five main theorems as filled stars, two Mathlib theorems as open stars, and the diagonal T0 = I0.

Draw: from each group, Mathlib (Aug 2026, in FLT's environment), OpenAI (ten proofs and October release, one group),
FLT and Alpöge's release, the 20,000 theorems whose names have the smallest hash (first 8 bytes of SHA-256 of the
name); then the AI works' 60,000 points are thinned the same way to as many as Mathlib's. A theorem is drawn or not
by its name alone, so the sample does not depend on row order and moves only where theorems are added or removed.
Inputs are ratio.py tables (columns name, T0_log2_n, log2_I_unw); the AI works' tables are the copy-merged ones.

Usage: fig6.py OUT_PREFIX MATHLIB TP OAI FLT GRH RH_READABLE RH_COMPACT
Writes OUT_PREFIX.pdf, OUT_PREFIX.png and OUT_PREFIX_sample.tsv (the drawn points and the stars).
"""
import csv
import hashlib
import sys

import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

csv.field_size_limit(1 << 30)
HODGE = "OAI.AlgebraicGeometry.HodgeConjecture.MainSolution.hodge_conjecture_for_cm_abelian_varieties"
GREY, BLUE, STAR, INK, MUTED = "#8C8C8C", "#1F4FD8", "#E8452C", "#1A1A1A", "#555555"
LABELS = [("FLT", "Fermat's Last Theorem", (9, -3), "left"), ("OpenAI", "Hodge, CM case", (0, -16), "center"),
          ("GRH", "RH, Alpöge", (-10, 6), "right"), ("RH compact", "RH, compact", (-10, 5), "right"),
          ("RH readable", "RH, readable", (-10, -12), "right"),
          ("FLT3", "FLT, exponent 3", (-9, 2), "right"), ("Dirichlet", "Dirichlet", (8, -10), "left")]
OPEN = ("FLT3", "Dirichlet")  # Mathlib theorems, drawn as open stars


def load(path):
    with open(path) as f:
        r = list(csv.DictReader(f, delimiter="\t"))
    return {"name": np.array([x["name"] for x in r], dtype=object),
            "T0": np.array([x["T0_log2_n"] for x in r], dtype=float), "I0": np.array([x["log2_I_unw"] for x in r], dtype=float)}


def key(name):
    return int.from_bytes(hashlib.sha256(name.encode()).digest()[:8], "big")


def sample(groups, marks, out):
    """The drawn points (rounded to 3 decimals, as in the tables) and the stars, also written to out."""
    pts, stars = [], {}
    for k, d in groups.items():
        for i in sorted(range(len(d["name"])), key=lambda i: (key(d["name"][i]), d["name"][i]))[:20000]:
            pts.append((k, d["name"][i], round(d["T0"][i], 3), round(d["I0"][i], 3)))
    for label, d, nm in marks:
        j = np.where(d["name"] == nm)[0]
        if len(j) != 1:
            sys.exit(f"landmark {nm} in {label}: {len(j)} rows")
        stars[label] = (round(d["T0"][j[0]], 3), round(d["I0"][j[0]], 3))
    with open(out, "w") as f:
        f.write("group\tname\tlog2_T0\tlog2_I0\n")
        for k, nm, x, y in pts:
            f.write(f"{k}\t{nm}\t{x:.3f}\t{y:.3f}\n")
        for (label, _, nm) in marks:
            f.write(f"{label}\t{nm}\t{stars[label][0]:.3f}\t{stars[label][1]:.3f}\n")
    return pts, stars


def main():
    out, ml, tp, oai, flt, grh, readable, compact = sys.argv[1:9]
    groups = {"Mathlib": load(ml), "OpenAI": {k: np.concatenate([v, w]) for (k, v), w in zip(load(tp).items(), load(oai).values())},
              "FLT": load(flt), "GRH": load(grh)}
    for k, d in groups.items():
        print(f"{k}: {len(d['name']):,} theorems")
    marks = [("FLT", groups["FLT"], "fermat_last_theorem"), ("OpenAI", groups["OpenAI"], HODGE),
             ("GRH", groups["GRH"], "riemannHypothesis"), ("RH readable", load(readable), "riemannHypothesis"),
             ("RH compact", load(compact), "riemannHypothesis"),
             ("FLT3", groups["Mathlib"], "fermatLastTheoremThree"),
             ("Dirichlet", groups["Mathlib"], "Nat.infinite_setOfPred_prime_and_modEq")]
    draw(*sample(groups, marks, out + "_sample.tsv"), out)


def draw(pts, stars, out):
    mt = np.array([[x, y] for k, nm, x, y in pts if k == "Mathlib"])
    ai = sorted((key(nm), nm, x, y) for k, nm, x, y in pts if k != "Mathlib")[:len(mt)]
    ai = np.array([[x, y] for _, _, x, y in ai])
    plt.rcParams.update({"font.size": 10})
    fig, ax = plt.subplots(figsize=(6.2, 4.4))
    ax.plot([-20, 640], [-20, 640], ls="--", lw=0.7, color=MUTED, alpha=0.5, zorder=1)
    ax.scatter(ai[:, 0], ai[:, 1], s=2, color=BLUE, alpha=0.2, lw=0, rasterized=True, label="AI-written works (FLT, OpenAI, Alpöge)")
    ax.scatter(mt[:, 0], mt[:, 1], s=2, color=GREY, alpha=0.35, lw=0, rasterized=True, label="Mathlib (human-written)")
    for g, lab, off, ha in LABELS:
        x, y = stars[g]
        ax.plot(x, y, "*", ms=13, mfc="white" if g in OPEN else STAR, mec=INK, mew=0.7, zorder=5)
        ax.annotate(lab, (x, y), xytext=off, textcoords="offset points", ha=ha, fontsize=9, color=INK)
    ax.set_xlabel(r"$\log_2 T_0$"); ax.set_ylabel(r"$\log_2 I_0$")
    lo = min(mt[:, 1].min(), ai[:, 1].min()); ax.set_xlim(-20, 640); ax.set_ylim(lo - 12, 530)
    for s in ("top", "right"):
        ax.spines[s].set_visible(False)
    for s in ("left", "bottom"):
        ax.spines[s].set_color(MUTED)
    ax.tick_params(colors=MUTED); ax.grid(color="#EBEBEB", lw=0.6); ax.set_axisbelow(True)
    leg = ax.legend(loc="upper left", frameon=False, markerscale=5, fontsize=9)
    for h in leg.legend_handles:
        h.set_alpha(0.8)
    fig.tight_layout()
    for ext in ("pdf", "png"):
        fig.savefig(f"{out}.{ext}", dpi=200)


if __name__ == "__main__":
    main()
