#!/usr/bin/env python3
"""Paper §3.2: the primitives Mathlib uses ("3,877 primitives: Sort, 1,367 inductive types, 1,968 constructors,
534 recursors, 4 quotient primitives and 3 axioms", October 2026). Primitives are `Sort` and the Lean core constants
without a body; one is used if a Mathlib element (unsafe and partial ones left out) reaches it through the extracted
references, expansion stopping at primitives.

Usage: primitives.py DATA_DIR
"""
import os
import sys
from collections import Counter, deque

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "pipeline"))
from common import is_unsafe, origin_of, read_edges, rows


def main():
    data = sys.argv[1]
    name, kind, prim, start = {}, {}, set(), []
    for r in rows(f"{data}/nodes.tsv"):
        i = int(r["id"]); name[i] = r["name"]; kind[i] = r["kind"]; origin = origin_of(r["module"])
        if r["kind"] == "sort" or (origin == "core" and r["hasValue"] == "0"):
            prim.add(i)
        if origin == "mathlib" and not is_unsafe(r["flags"]):
            start.append(i)
    adj = {u: [v for v, _ in s + b] for u, s, b in read_edges(f"{data}/edges.tsv")}
    seen = set(start); todo = deque(start)
    while todo:
        u = todo.popleft()
        if u in prim:
            continue
        for v in adj.get(u, ()):
            if v not in seen:
                seen.add(v); todo.append(v)
    used = [i for i in seen if i in prim]
    print(f"§3.2 primitives used by Mathlib: {len(used):,}; by kind {dict(Counter(kind[i] for i in used).most_common())}; "
          f"axioms {sorted(name[i] for i in used if kind[i] == 'axiom')}")


if __name__ == "__main__":
    main()
