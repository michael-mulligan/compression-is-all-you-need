#!/usr/bin/env python3
"""Paper Figs. 2(a)-(c), 3, 4, 5: three Mathlib versions overlaid (written elements, unsafe/partial left out).

Usage: fig2_5.py OUTDIR "LABEL=TABLES_DIR" ... (oldest first)
  TABLES_DIR is a tables.py output directory. Histograms are outlines with bins of 2 (wrapped length up to 380);
  the median curves use the adaptive bins of at least 200 elements.
  Paper: fig2_5.py OUT "October 2024=t/dc52856" "October 2025=t/d167cc6" "October 2026=t/11b5200"
Writes the paper's file names, all_multi_*.pdf.
"""
import csv
import sys

import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

RAMPS = {2: ["#5598e7", "#0d366b"], 3: ["#86b6ef", "#2a78d6", "#0d366b"]}   # ordinal blue, old -> new
BIN, WMAX = 2, 380
HISTS = [("all_multi_hist_primitive", "hist_log2u", r"$\log_2$(unwrapped length)"),
         ("all_multi_hist_token", "hist_wrapped", "Wrapped length"),
         ("all_multi_hist_depth", "hist_depth", "Depth")]
CURVES = [("all_multi_token_to_primitive", "adaptive_wrapped_log2u", "wrapped", "median_log2u", "Wrapped length",
           r"Median $\log_2$(unwrapped length)"),
          ("all_multi_depth_to_token", "adaptive_depth_wrapped", "depth", "median_wrapped", "Depth", "Median wrapped length"),
          ("all_multi_depth_to_primitive", "adaptive_depth_log2u", "depth", "median_log2u", "Depth",
           r"Median $\log_2$(unwrapped length)")]


def table(path):
    with open(path) as f:
        return list(csv.DictReader(f, delimiter="\t"))


def main():
    out = sys.argv[1]
    versions = [a.split("=", 1) for a in sys.argv[2:]]
    colors = RAMPS[len(versions)]
    for fn, stem, xlabel in HISTS:
        hs = [{int(r["bin"]): int(r["n"]) for r in table(f"{d}/{stem}.tsv")} for _, d in versions]
        top = WMAX if stem == "hist_wrapped" else max(max(h) for h in hs) + 1
        fig, ax = plt.subplots(figsize=(3.3, 2.7))
        for h, (label, _), c in zip(hs, versions, colors):
            edges = np.arange(0, top + BIN, BIN)
            ax.stairs([sum(h.get(b, 0) for b in range(e, e + BIN)) for e in edges[:-1]], edges, color=c,
                      linewidth=1.3, label=label)
        ax.set_xlabel(xlabel); ax.set_ylabel("Number of elements")
        if stem == "hist_log2u":
            ax.legend(frameon=False, fontsize=8)
        fig.tight_layout(); fig.savefig(f"{out}/{fn}.pdf")
    for fn, stem, xk, yk, xlabel, ylabel in CURVES:
        fig, ax = plt.subplots(figsize=(4.8, 3.6))
        for (label, d), c in zip(versions, colors):
            pts = [(float(r[xk]), float(r[yk])) for r in table(f"{d}/{stem}.tsv")]
            if stem == "adaptive_wrapped_log2u":
                pts = [p for p in pts if p[0] <= WMAX]
            ax.plot([p[0] for p in pts], [p[1] for p in pts], color=c, linewidth=1.3, label=label)
        ax.set_xlabel(xlabel); ax.set_ylabel(ylabel); ax.legend(frameon=False, fontsize=9)
        fig.tight_layout(); fig.savefig(f"{out}/{fn}.pdf")


if __name__ == "__main__":
    main()
