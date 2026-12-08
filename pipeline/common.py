"""Shared readers and rules for every stage: table reading, the corpus tag of a module, the pairing of FLT's
theorem cards with their proofs, the unsafe/partial rule, and the binned medians and slope fits of paper §3 and
Table 5.
"""
import csv
import math
import time
from collections import defaultdict

import numpy as np

csv.field_size_limit(1 << 30)

# Corpus tag ("origin") of a constant, from the first component of its module name.
ROOTS = [
    ("core", {"Init", "Std", "Lean", "Lake"}),
    ("mathlib", {"Mathlib"}),
    ("flt", {"Theorems", "P2M", "Definitions", "FinalCheck"}),                         # anthropics/fermats-last-theorem
    ("tp", {"SpherePacking", "MetricCodes", "NonSoficGroup", "ConnesRigidity", "Permanent",  # openai/ten-proofs
            "QuantumParallelRepetition", "GapCVP", "EhrhartVolumeInequality", "MulticolorTriangleRamsey",
            "CompactnessAndDegeneracy", "All", "ComparatorChallenges"}),
    ("oai", {"OAI", "OAISubset", "HodgeConjecture"}),                                  # openai/math, October 2026
    ("grh", {"Development", "Formalism", "GroundTheory", "ReciprocityTheory", "CompanionTheory",  # Alpöge's release
             "PositivityTheory", "Lemmata", "Supplements", "BuildAid", "Statements", "Main",
             "Lib", "New"}),                                                           # and the two rewrites
    ("dep", {"Batteries", "Aesop", "Qq", "ProofWidgets", "ImportGraph", "LeanSearchClient", "Plausible", "Cli",
             "Comparator", "Lean4Export", "Lean4Checker"}),
]


def origin_of(module, comparator_oai=False):
    """Corpus tag of a module. In openai/math (comparator_oai) the ComparatorChallenges modules are October results."""
    if module == "-":
        return "synthetic"
    root = module.split(".")[0]
    if comparator_oai and root == "ComparatorChallenges":
        return "oai"
    for tag, roots in ROOTS:
        if root in roots:
            return tag
    return "other"


def is_unsafe(flags):
    """Elements Lean marks unsafe or partial (paper §3.1: excluded)."""
    return "unsafe" in flags or "partial" in flags


def is_flt_card(module, kind, flags):
    """An FLT theorem card `X` in module Theorems.Thm_<x> (its proof is P2MW.S_<x>.solution)."""
    return module.startswith("Theorems.Thm_") and kind == "thm" and "internal" not in flags


def flt_solution_name(module):
    return "P2MW.S_" + module[len("Theorems.Thm_"):] + ".solution"


def flt_pairs(names, kinds, mods, flags):
    """{card id: solution id} for FLT: each card is one element with its solution.
    The arguments are dicts or lists indexed by node id."""
    ids = range(len(names)) if isinstance(names, list) else names.keys()
    id_of = {names[i]: i for i in ids if names[i].startswith("P2MW.S_") and names[i].endswith(".solution")}
    pairs = {}
    for i in ids:
        if is_flt_card(mods[i], kinds[i], flags[i]):
            j = id_of.get(flt_solution_name(mods[i]))
            if j is not None and j != i:
                pairs[i] = j
    return pairs


def rows(path):
    """The rows of a tab-separated table with a header, as dicts."""
    with open(path) as f:
        yield from csv.DictReader(f, delimiter="\t")


def parse_edges(field):
    """'v:w v:w ...' -> [(v, w), ...]"""
    return [(int(v), int(w)) for v, w in (e.split(":") for e in field.split())] if field else []


def read_edges(path, wanted=None):
    """Yield (u, signature edges, body edges) from the extractor's edges.tsv; only u in `wanted` if given."""
    with open(path) as f:
        next(f)
        for line in f:
            p = line.rstrip("\n").split("\t")
            u = int(p[0])
            if wanted is not None and u not in wanted:
                continue
            yield u, parse_edges(p[1] if len(p) > 1 else ""), parse_edges(p[2] if len(p) > 2 else "")


def read_names(path):
    return [l.split("\t")[0].strip() for l in open(path) if l.strip()]


def l2sum(terms):
    """log2 of the sum of w * 2^x over (w, x)."""
    if not terms:
        return float("-inf")
    m = max(x for _, x in terms)
    return m + math.log2(sum(w * 2.0 ** (x - m) for w, x in terms))


def sci(log2u):
    """2^log2u as 'm.me<e> (log10 x)'."""
    l10 = log2u * math.log10(2)
    e = math.floor(l10)
    return f"{10 ** (l10 - e):.1f}e{e} (log10 {l10:.1f})"


def medians(keys, vals):
    """(key, n, median value) for every distinct integer key (unit bins)."""
    by = defaultdict(list)
    for k, v in zip(keys, vals):
        by[k].append(v)
    return [(k, len(by[k]), float(np.median(by[k]))) for k in sorted(by)]


def adaptive(keys, vals, min_n=200):
    """Merge consecutive key values until each bin holds at least min_n elements (the last bin may hold fewer);
    (median key, n, median value) per bin. The median curves of Figs. 3-5."""
    by = defaultdict(list)
    for k, v in zip(keys, vals):
        by[k].append((k, v))
    out, cur = [], []
    for k in sorted(by):
        cur += by[k]
        if len(cur) >= min_n:
            out.append((float(np.median([c[0] for c in cur])), len(cur), float(np.median([c[1] for c in cur]))))
            cur = []
    if cur:
        out.append((float(np.median([c[0] for c in cur])), len(cur), float(np.median([c[1] for c in cur]))))
    return out


def fit(med, lo, hi, min_n):
    """Least-squares slope of the unit-bin medians with lo <= key <= hi and at least min_n elements (Table 5 rule)."""
    pts = [(k, m) for k, n, m in med if lo <= k <= hi and n >= min_n]
    x, y = np.array([p[0] for p in pts]), np.array([p[1] for p in pts])
    return np.polyfit(x, y, 1)[0], len(pts)


def write_tsv(path, header, table):
    with open(path, "w") as f:
        f.write("\t".join(header) + "\n")
        for r in table:
            f.write("\t".join(str(x) for x in r) + "\n")


def log(*a):
    print(f"[{time.strftime('%H:%M:%S')}]", *a, flush=True)
