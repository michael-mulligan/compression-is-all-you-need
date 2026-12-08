#!/usr/bin/env python3
"""Paper Table 5 caption: the range of the compact rewrite's bits per token as the bin minimum (20 in Table 5)
runs over every value from 1 to 30. Same fit as Table 5 (unit bins of wrapped length 20-250).

Usage: bin_minimum.py TABLES_DIR      (tables.py output, e.g. run_corpus.sh's out/tables_merged)
"""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "pipeline"))
from common import fit, rows


def main():
    med = [(int(r["wrapped"]), int(r["n"]), float(r["median_log2u"])) for r in rows(f"{sys.argv[1]}/med_wrapped_log2u.tsv")]
    b = {m: fit(med, 20, 250, m)[0] for m in range(1, 31)}
    print("Table 5 bits per token by bin minimum: " + ", ".join(f"{m}: {v:.3f}" for m, v in b.items()))
    print(f"range over minimum 1-30: {min(b.values()):.2f}-{max(b.values()):.2f} (Table 5, minimum 20: {b[20]:.2f})")


if __name__ == "__main__":
    main()
