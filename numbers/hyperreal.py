#!/usr/bin/env python3
"""Paper §3.7: the hyperreal refactor. "The module [of hyperreals] shrank from 6,361 to 1,923 tokens"; the general
modules that subsume it grew by about as much (+4,320 against -4,438). Written elements and their wrapped lengths
per module, October 2025 (d167cc6) and October 2026 (11b5200).

Usage: hyperreal.py OUT_2025 OUT_2026       (run_corpus.sh out/ directories: graph_fields.tsv, elements.tsv)
"""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "pipeline"))
from common import rows

MODULES = ["Mathlib.Analysis.Real.Hyperreal", "Mathlib.Algebra.Order.Archimedean.Class", "Mathlib.Algebra.Order.Ring.StandardPart"]


def sizes(out):
    module = {r["name"]: r["module"] for r in rows(f"{out}/graph_fields.tsv") if r["module"] in MODULES}
    tok = {m: [0, 0] for m in MODULES}
    for r in rows(f"{out}/elements.tsv"):
        if r["name"] in module:
            tok[module[r["name"]]][0] += 1; tok[module[r["name"]]][1] += int(r["wrapped"])
    return tok


def main():
    old, new = sizes(sys.argv[1]), sizes(sys.argv[2])
    for m in MODULES:
        print(f"{m}: {old[m][0]} elements, {old[m][1]:,} tokens -> {new[m][0]} elements, {new[m][1]:,} tokens")
    general = sum(new[m][1] - old[m][1] for m in MODULES[1:])
    print(f"§3.7 hyperreals {old[MODULES[0]][1]:,} -> {new[MODULES[0]][1]:,} tokens ({new[MODULES[0]][1] - old[MODULES[0]][1]:+,}); "
          f"general modules {general:+,}")


if __name__ == "__main__":
    main()
