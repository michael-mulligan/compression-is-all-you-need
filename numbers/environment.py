#!/usr/bin/env python3
"""The environment counts of paper §3.1-3.2 for one Mathlib version (the paper uses October 2026, 11b5200).

Usage: environment.py DATA_DIR GRAPH_TSV ELEMENTS_TSV
  DATA_DIR: the extraction (nodes.tsv, edges.tsv); GRAPH_TSV, ELEMENTS_TSV: run_corpus.sh's graph_fields.tsv and
  elements.tsv for that version.
"""
import os
import sys
from collections import Counter, defaultdict

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "pipeline"))
from common import is_unsafe, read_edges, rows

CORE = ("Init", "Std", "Lean", "Lake")


def main():
    data, graph, elements = sys.argv[1:4]
    name, mod, flags = {}, {}, {}
    for r in rows(f"{data}/nodes.tsv"):
        i = int(r["id"]); name[i] = r["name"]; mod[i] = r["module"]; flags[i] = r["flags"]
    lib = Counter("core" if mod[i].split(".")[0] in CORE else mod[i].split(".")[0] for i in name if mod[i] != "-")
    others = {k: v for k, v in lib.items() if k not in ("core", "Mathlib")}
    mathlib = [i for i in name if mod[i].startswith("Mathlib")]
    bad = {i for i in mathlib if is_unsafe(flags[i])}
    print(f"§3 'about 580,000 elements': Mathlib {lib['Mathlib']:,}")
    print(f"§3 footnote: Lean core (Init, Std, Lean, Lake) {lib['core']:,}; {len(others)} other libraries "
          f"{sum(others.values()):,} ({', '.join(f'{k} {v:,}' for k, v in sorted(others.items(), key=lambda kv: -kv[1]))})")
    print(f"§3.1 'We exclude ... the 1,329 Mathlib elements that Lean marks unsafe or partial': {len(bad):,}; of them "
          f"runnable copies of recursive functions (_unsafe_rec) {sum(name[i].endswith('._unsafe_rec') for i in bad):,}")
    mset, into_bad, selfref = set(mathlib), 0, set()
    for u, s, b in read_edges(f"{data}/edges.tsv"):
        for v, _ in s + b:
            into_bad += v in bad and u not in bad
            if u == v and u in mset:
                selfref.add(u)
    print(f"§3.1 'excluding them changes no other element': references from other elements into them {into_bad}; "
          f"'removes the self-references': Mathlib elements referring to themselves {len(selfref):,}, of them left "
          f"after excluding {len(selfref - bad)}")
    for nm in ("EuclideanDomain.gcd", "EuclideanDomain.gcd._unsafe_rec", "FP.nextUpPos"):
        i = next((k for k in mathlib if name[k] == nm), None)
        print(f"  {nm}: {'absent' if i is None else (flags[i] or 'safe')}")
    written = {r["name"] for r in rows(elements)}
    kept = [i for i in mathlib if i not in bad]
    print(f"§3.2 'This leaves 260,114 of the 583,217 Mathlib elements': {len(written & {name[i] for i in kept}):,} of {len(kept):,}")
    members = defaultdict(list)
    for r in rows(graph):
        if int(r["compSize"]) > 1:
            members[r["comp"]].append(r)
    loops = [v for v in members.values() if any(r["origin"] == "mathlib" for r in v) and not any(is_unsafe(r["flags"]) for r in v)]
    print(f"§3.1 footnote 'four in Mathlib, of four to six elements': {len(loops)} loops with Mathlib elements, sizes "
          f"{sorted(len(v) for v in loops)}; e.g. {[r['name'] for r in loops[0][:3]] if loops else '-'}")
    pre = "SemidirectProduct.instGroup._proof_"
    proofs = {i for i in name if name[i].startswith(pre)}
    inst = next(i for i in name if name[i] == "SemidirectProduct.instGroup")
    refs = {u: {v for v, _ in s + b} for u, s, b in read_edges(f"{data}/edges.tsv", proofs | {inst})}
    seen, todo = set(), [inst]
    while todo:
        for v in refs.get(todo.pop(), ()):
            if v in proofs and v not in seen:
                seen.add(v); todo.append(v)
    print(f"§3.2 footnote 'the group structure on a semidirect product refers to 16 such theorems': {len(proofs)} named "
          f"{pre}n; {len(refs[inst] & proofs)} cited directly, {len(seen)} reached")

if __name__ == "__main__":
    main()
