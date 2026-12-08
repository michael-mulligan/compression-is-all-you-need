#!/usr/bin/env python3
"""Paper §3.2 footnote on reference counts (Mathlib, October 2026): "about 90% of the written theorems with more than
16,000 references are proved by tactics, whereas about half of all written theorems are"; "a typical written element
with more than 16,000 references refers to about 100 distinct elements, a few hundred times each"; "beyond 16,000
references, each doubling of the reference count adds only about 2 bits to the median unwrapped length, compared
with about 9 bits below it".

R(u) = total weight of u's edges (signature and body). A theorem is a tactic proof if the text after its own `:=`
starts with `by` (source read from MATHLIB_SRC; match-style bodies are not classified).
Below: average bits per doubling from R = 2^6 to 2^14; beyond: least-squares slope of the medians for 2^14 to 2^23.

Usage: reference_counts.py DATA_DIR ELEMENTS_TSV MATHLIB_SRC
"""
import glob
import os
import re
import sys

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "pipeline"))
from common import is_unsafe, read_edges, rows

CUT = 16384


def proof_kind(chunk):
    """'tactic' if the body after the theorem's own := starts with `by`, 'term' otherwise, None if not found."""
    s = re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", chunk, flags=re.S))
    m = re.search(r"\b(theorem|lemma)\b", s)
    if not m:
        return None
    depth = 0
    for i in range(m.end(), len(s) - 1):
        c = s[i]
        if c in "([{⟨":
            depth += 1
        elif c in ")]}⟩":
            depth -= 1
        elif c == "\n" and s[i + 1:].lstrip(" ").startswith("|") and depth == 0:
            return None
        elif c == ":" and s[i + 1] == "=" and depth == 0:
            return "tactic" if re.match(r"by\b", s[i + 2:].lstrip()) else "term"
    return None


def main():
    data, elements, src = sys.argv[1:4]
    id_of, bad = {}, set()
    for r in rows(f"{data}/nodes.tsv"):
        id_of[r["name"]] = int(r["id"])
        if is_unsafe(r["flags"]):
            bad.add(r["name"])
    el = {r["name"]: float(r["log2_unwrapped"]) for r in rows(elements) if r["name"] not in bad}
    want = {id_of[n]: n for n in el}
    R, distinct = {}, {}
    for u, s, b in read_edges(f"{data}/edges.tsv", set(want)):
        R[want[u]] = sum(w for _, w in s + b); distinct[want[u]] = len({v for v, _ in s + b})
    names = [n for n in el if n in R]
    ref = np.array([R[n] for n in names]); l2u = np.array([el[n] for n in names])
    med = {k: float(np.median(l2u[(ref >= 2 ** k) & (ref < 2 ** (k + 1))])) for k in range(6, 24)
           if ((ref >= 2 ** k) & (ref < 2 ** (k + 1))).any()}
    above = [k for k in range(14, 24) if k in med]
    print(f"bits per doubling of R: {(med[14] - med[6]) / 8:.1f} from 2^6 to 2^14; "
          f"{np.polyfit(above, [med[k] for k in above], 1)[0]:.1f} from 2^14 to 2^23 (least squares)")
    big = ref >= CUT
    print(f"R >= {CUT}: {big.sum():,} written elements; median distinct elements "
          f"{np.median([distinct[n] for n, x in zip(names, big) if x]):.0f}, references per distinct element "
          f"{np.median([R[n] / distinct[n] for n, x in zip(names, big) if x]):.0f}")
    where = {}
    for p in sorted(p for p in glob.glob(f"{data}/tokens_*of*/tokens.tsv") if re.fullmatch(r"tokens_\d+of\d+", os.path.basename(os.path.dirname(p)))):
        for r in rows(p):
            if r["isMain"] == "1" and r["keyword"] in ("theorem", "lemma") and r["name"] in R:
                where[r["name"]] = (r["module"], int(r["line"]))
    files, kind = {}, {}
    for n, (mod, line) in where.items():
        if mod not in files:
            path = f"{src}/{mod.replace('.', '/')}.lean"
            files[mod] = open(path).read().split("\n") if os.path.exists(path) else None
        if files[mod] is not None:
            k = proof_kind("\n".join(files[mod][line - 1: line + 59]))
            if k:
                kind[n] = k
    tac_big = [kind[n] == "tactic" for n in kind if R[n] >= CUT]
    print(f"tactic proofs: {100 * np.mean(tac_big):.1f}% of the {len(tac_big):,} classified written theorems with "
          f"R >= {CUT}, vs {100 * np.mean([v == 'tactic' for v in kind.values()]):.1f}% of all {len(kind):,}")


if __name__ == "__main__":
    main()
