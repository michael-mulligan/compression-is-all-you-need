#!/usr/bin/env python3
"""Paper Figs. 7 and 8: log2 T0 and log2 I0 along the longest chain of steps (chains.py), one panel per work, the
main theorem at the right, steps grouped into bands by subject (ranges of k read off the step names; k = 0 is the
main theorem).

Usage: fig7_8.py OUT_PREFIX CHAIN_TSV:KEY [CHAIN_TSV:KEY ...]   KEY: flt, hodge, rh_alpoge, rh_readable, rh_compact
  Fig. 7: fig7_8.py step_chains_flt_hodge flt_chain.tsv:flt hodge_chain.tsv:hodge
  Fig. 8: fig7_8.py step_chains_rh3 rh_chain.tsv:rh_alpoge readable.tsv:rh_readable compact.tsv:rh_compact
"""
import csv
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

SURFACE, INK, INK2, GRID, BAND = "#fcfcfb", "#0b0b0b", "#52514e", "#e4e3df", "#f1f0ec"
C_T0, C_I0 = "#6250d6", "#eb6834"
PANELS = {  # title, short name, bands (first k, last k, label)
    "flt": ("Fermat's Last Theorem (FLT)", "FLT", [(0, 17, "modular forms,\nFrey curve"), (18, 104, "abelian\nvarieties"), (105, 125, "algebraic\ncurves")]),
    "hodge": ("Hodge, CM case", "Hodge", [(0, 15, "moduli"), (16, 58, "abelian\nvarieties"), (59, 101, "cohomology,\nline bundles")]),
    "rh_alpoge": ("RH, Alpöge's release", "RH", [(0, 15, "$L$-functions"), (16, 90, "abelian\nvarieties"), (91, 127, "cohomology")]),
    "rh_readable": ("RH, readable rewrite", "RH", [(0, 17, "main\nargument"), (18, 37, "theta\nfunctions"), (38, 53, "adeles")]),
    "rh_compact": ("RH, compact rewrite", "RH", [(0, 17, "main\nargument"), (18, 38, "theta\nfunctions"), (39, 54, "adeles")]),
}
FS = {"band": 9.5, "end": 10, "name": 10.5, "title": 11, "lw": 1.6, "ms": 5, "dy": -34, "top": 650, "ylim": 670, "stagger": 75}


def panel(ax, rows, key):
    title, short, bands = PANELS[key]
    n = len(rows) - 1
    assert bands[-1][1] == n, (key, bands[-1][1], n)
    x = [n - int(r["k"]) for r in rows]
    t0 = [float(r["T0_log2_n"]) for r in rows]; i0 = [float(r["log2_I_unw"]) for r in rows]
    ax.set_facecolor(SURFACE); ax.grid(axis="y", color=GRID, lw=0.8); ax.set_axisbelow(True)
    for sp in ("top", "right"):
        ax.spines[sp].set_visible(False)
    for j, (k0, k1, lab) in enumerate(bands):
        if j % 2 == 1:
            ax.axvspan(n - k1 - 0.5, n - k0 + 0.5, color=BAND, lw=0, zorder=0)
        x_lab, ha = n - (k0 + k1) / 2, "center"
        if k1 == n:
            x_lab, ha = 0, "left"                    # leftmost band: start at the axis
        elif k0 == 0:
            x_lab, ha = n + 0.5, "right"             # rightmost band: end at the main theorem
        ax.text(x_lab, FS["top"] - (FS["stagger"] if ha == "center" else 0), lab, ha=ha, va="top",
                fontsize=FS["band"], color=INK2, linespacing=1.1)
    ax.plot(x, t0, color=C_T0, lw=FS["lw"]); ax.plot(x, i0, color=C_I0, lw=FS["lw"])
    for y, c in ((t0, C_T0), (i0, C_I0)):
        ax.plot([n], [y[0]], "o", ms=FS["ms"], mfc=c, mec=INK, mew=0.8, zorder=5)
    ax.text(n + 2, t0[0], rf"$T_0=2^{{{round(t0[0])}}}$", ha="left", va="center", fontsize=FS["end"], color=C_T0)
    dy = FS["dy"] if t0[0] - i0[0] < 40 else 0       # keep the two values apart when they are close (FLT)
    ax.text(n + 2, i0[0] + dy, rf"$I_0=2^{{{round(i0[0])}}}$", ha="left", va="center", fontsize=FS["end"], color=C_I0)
    xm = int(0.42 * n)
    ax.text(xm, t0[n - xm] - 16, r"$T_0$", ha="center", va="top", fontsize=FS["name"], color=C_T0)
    ax.text(xm, i0[n - xm] + 14, r"$I_0$", ha="center", va="bottom", fontsize=FS["name"], color=C_I0)
    ax.set_ylim(-10, FS["ylim"]); ax.set_xlim(-1, n + 1)
    ax.set_ylabel(r"$\log_2$"); ax.set_xlabel(f"proof step ({short} at the right)")
    ax.set_title(title, fontsize=FS["title"], color=INK, pad=10)


def main():
    out, specs = sys.argv[1], sys.argv[2:]
    plt.rcParams.update({"font.size": 10, "axes.edgecolor": INK2, "axes.labelcolor": INK, "xtick.color": INK2, "ytick.color": INK2})
    fig, axs = plt.subplots(1, len(specs), figsize=(3.3 * len(specs), 3.2), facecolor="white", gridspec_kw={"wspace": 0.62})
    for ax, spec in zip(axs, specs):
        path, key = spec.rsplit(":", 1)
        with open(path) as f:
            panel(ax, list(csv.DictReader(f, delimiter="\t")), key)
        ax.set_facecolor("white")
    for ext in ("png", "pdf"):
        fig.savefig(f"{out}.{ext}", dpi=150, bbox_inches="tight", facecolor="white")


if __name__ == "__main__":
    main()
