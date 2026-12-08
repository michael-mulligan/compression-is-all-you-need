#!/usr/bin/env python3
"""Compare two tab-separated tables row by row, matched on a key column (for checking a rerun against earlier output).

Shared columns are compared as text, and numerically (|difference| < 1e-6) where both values are numbers.
--partition COL compares a column only as a partition of the rows (e.g. graph.py's arbitrary component labels).
Usage: compare_tables.py OLD NEW [--key name] [--ignore COL ...] [--partition COL ...]
Prints rows only in one table, the number of differing values per column, and a few examples; exit status 1 if any.
"""
import argparse
import csv
import sys
from collections import Counter

csv.field_size_limit(1 << 30)


def load(path, key):
    with open(path) as f:
        rd = csv.DictReader(f, delimiter="\t")
        return rd.fieldnames, {r[key]: r for r in rd}


def same(a, b):
    if a == b:
        return True
    try:
        return abs(float(a) - float(b)) < 1e-6
    except ValueError:
        return False


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("old"); ap.add_argument("new"); ap.add_argument("--key", default="name")
    ap.add_argument("--ignore", nargs="*", default=[]); ap.add_argument("--partition", nargs="*", default=[])
    a = ap.parse_args()
    fo, old = load(a.old, a.key); fn, new = load(a.new, a.key)
    cols = [c for c in fo if c in fn and c != a.key and c not in a.ignore]
    only_old, only_new = old.keys() - new.keys(), new.keys() - old.keys()
    common = old.keys() & new.keys()
    bad, ex = Counter(), []
    for c in cols:
        if c in a.partition:
            pairs = {(old[k][c], new[k][c]) for k in common}
            if not len(pairs) == len({p[0] for p in pairs}) == len({p[1] for p in pairs}):
                bad[c] += 1
            continue
        for k in common:
            if not same(old[k][c], new[k][c]):
                bad[c] += 1
                if len(ex) < 5:
                    ex.append((k, c, old[k][c], new[k][c]))
    print(f"{a.new}: rows old {len(old):,}, new {len(new):,}, common {len(common):,}, only old {len(only_old)}, "
          f"only new {len(only_new)}; columns compared {len(cols)} (missing in new: {[c for c in fo if c not in fn]}); "
          + ("IDENTICAL" if not bad and not only_old and not only_new else f"DIFFERENCES {dict(bad)}"))
    for e in ex:
        print("   ", e)
    for k in list(only_old)[:3] + list(only_new)[:3]:
        print("    only in one:", k)
    sys.exit(1 if bad or only_old or only_new else 0)


if __name__ == "__main__":
    main()
