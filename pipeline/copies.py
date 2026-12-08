#!/usr/bin/env python3
"""Exact twins among a corpus's written elements, counted once (paper §5.2, Table 5).

Two written elements are copies if their text agrees up to namespaces: same kind, same last name component, same
references (last name components, with multiplicity) in the signature and in the body, and the same wrapped length.
They are exact twins if, in addition, they have the same depth and log2 unwrapped length (4 decimals) in NODES_TSV.
Each set of exact twins is merged into one kept twin: the one a group of copies keeps (a main theorem if there is
one, else the member cited by the most elements of the corpus, ties by name) if it is in the set, else a main
theorem, else the last name. Twins have the same references, depth and unwrapped length, so Table 5 and Fig. 6
keep one of each (elements.py --keep OUTDIR/kept_elements.txt) and nothing else changes.

Usage: copies.py NODES_TSV EDGES_TSV ELEMENTS_TSV ORIGIN OUTDIR [--main NAMES] [--flt-pairs]
Writes OUTDIR/groups.tsv (copies), merge_map.tsv (dropped, kept), kept_elements.txt, mains_mapped.txt.
"""
import argparse
import hashlib
import os
import sys
from collections import Counter, defaultdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import flt_pairs, read_edges, read_names, rows


def short(n):
    return n.rsplit(".", 1)[-1]


def fingerprint(edges, name):
    items = sorted((short(name[v]), w) for v, w in edges)
    return hashlib.blake2b(repr(items).encode(), digest_size=12).hexdigest()


def main():
    ap = argparse.ArgumentParser()
    for x in ("nodes", "edges", "elements", "origin", "outdir"):
        ap.add_argument(x)
    ap.add_argument("--main"); ap.add_argument("--flt-pairs", action="store_true")
    a = ap.parse_args()
    os.makedirs(a.outdir, exist_ok=True)
    el = {r["name"]: r for r in rows(a.elements)}
    name, kind, mod, flags, value, id_of, corpus = {}, {}, {}, {}, {}, {}, set()
    for r in rows(a.nodes):
        i = int(r["id"]); name[i] = r["name"]
        if r["origin"] == a.origin:
            corpus.add(i); kind[i] = r["kind"]; mod[i] = r["module"]; flags[i] = r["flags"]
            if r["name"] in el:
                id_of[r["name"]] = i
                value[r["name"]] = (int(r["depth"]), round(float(r["log2_unwrapped"]), 4))
    solution = flt_pairs({i: name[i] for i in corpus}, kind, mod, flags) if a.flt_pairs else {}
    card_of = {j: i for i, j in solution.items()}
    need = set(id_of.values()) | set(solution.values())
    sig_fp, body_fp, users = {}, {}, Counter()
    for u, s, b in read_edges(a.edges, corpus):
        if u in solution:
            continue                                  # a card's own edges stand for its solution's
        for v in {v for v, _ in s + b}:
            users[card_of.get(v, v)] += 1
        if u in need:
            sig_fp[u], body_fp[u] = fingerprint(s, name), fingerprint(b, name)
    for i, j in solution.items():
        if j in sig_fp:
            sig_fp[i], body_fp[i] = sig_fp[j], body_fp[j]
    mains = set(read_names(a.main)) if a.main else set()
    groups = defaultdict(list)
    for nm, r in el.items():
        i = id_of.get(nm)
        if i is not None:
            groups[(r["kind"], short(nm), sig_fp.get(i, "none"), body_fp.get(i, "none"), r["wrapped"])].append(i)
    groups = {k: v for k, v in groups.items() if len(v) >= 2}
    kept_of_group = {k: max(v, key=lambda i: (name[i] in mains, users[i], name[i])) for k, v in groups.items()}
    with open(f"{a.outdir}/groups.tsv", "w") as f:
        f.write("size\tkind\tshort\twrapped\tkept\tmembers\n")
        for k, v in sorted(groups.items(), key=lambda kv: -len(kv[1])):
            f.write(f"{len(v)}\t{k[0]}\t{k[1]}\t{el[name[kept_of_group[k]]]['wrapped']}\t{name[kept_of_group[k]]}\t"
                    + ";".join(name[i] for i in v) + "\n")
    drop_of = {}
    for k, v in sorted(groups.items(), key=lambda kv: -len(kv[1])):
        parts = defaultdict(list)
        for i in v:
            parts[value[name[i]]].append(name[i])
        for ms in parts.values():
            if len(ms) < 2:
                continue
            kept = name[kept_of_group[k]] if name[kept_of_group[k]] in ms else max(ms, key=lambda m: (m in mains, m))
            for m in ms:
                if m != kept:
                    drop_of[m] = kept
    with open(f"{a.outdir}/merge_map.tsv", "w") as f:
        f.write("dropped\tkept\n")
        for d, k in sorted(drop_of.items()):
            f.write(f"{d}\t{k}\n")
    kept = [nm for nm in el if nm not in drop_of]
    with open(f"{a.outdir}/kept_elements.txt", "w") as f:
        f.write("\n".join(kept) + "\n")
    with open(f"{a.outdir}/mains_mapped.txt", "w") as f:
        f.write("\n".join(drop_of.get(m, m) for m in (read_names(a.main) if a.main else [])) + "\n")
    print(f"{a.origin}: {len(el):,} written elements; {len(groups):,} groups of copies; {len(drop_of):,} exact twins "
          f"dropped; {len(kept):,} kept")


if __name__ == "__main__":
    main()
