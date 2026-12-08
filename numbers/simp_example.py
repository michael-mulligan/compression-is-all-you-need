#!/usr/bin/env python3
"""Paper §3.2: `inv_mul_eq_div` is proved by the two tokens `by simp`, which elaboration turns into a proof with 164
references; two of the referenced elements are the lemmas simp used (`mul_comm`, `div_eq_mul_inv`).

Usage: simp_example.py DATA_DIR ELEMENTS_TSV [NAME]
"""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "pipeline"))
from common import read_edges, rows


def main():
    data, elements = sys.argv[1:3]
    target = sys.argv[3] if len(sys.argv) > 3 else "inv_mul_eq_div"
    name, kind = {}, {}
    for r in rows(f"{data}/nodes.tsv"):
        name[int(r["id"])] = r["name"]; kind[int(r["id"])] = r["kind"]
    el = next(r for r in rows(elements) if r["name"] == target)
    u = next(i for i, n in name.items() if n == target)
    body = next(b for _, s, b in read_edges(f"{data}/edges.tsv", {u}))
    print(f"§3.2 {target}: written body {el['body']} tokens; references in the elaborated proof {sum(w for _, w in body)} "
          f"to {len(body)} distinct elements; theorems among them: {sorted(name[v] for v, _ in body if kind[v] == 'thm')}")


if __name__ == "__main__":
    main()
