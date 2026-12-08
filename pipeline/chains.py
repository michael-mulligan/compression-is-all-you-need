#!/usr/bin/env python3
"""The longest chain of steps below a main theorem (paper §5.2, Figs. 7-8).

A step is a written theorem of the work (not an instance) that a theorem in another file of the work cites, plus
the main theorem ROOT; only citations from inside ROOT's dependencies count. A step's proof is itself plus the
elements of its own file that are not steps and that it reaches. Step X cites step Y if anything in X's proof
refers to Y. Step depth: the most steps beneath a step. The chain starts at ROOT and repeatedly moves to the cited
step with the most steps beneath it (ties: larger unwrapped length).
--flt: FLT's card Theorems.Thm_x and its proof file P2M.Sol.S_x count as one file, and the solution is not a step.
--size-chain OUT2: also the chain that moves to the cited step of largest unwrapped length (the heaviest path).
--cited-by NAME OUT3: the steps that NAME cites, with their step depth and unwrapped length.

Usage: chains.py NODES_TSV EDGES_TSV ELEMENTS_TSV RATIO_TSV ORIGIN ROOT OUT_TSV [--flt] [--size-chain OUT2]
                 [--cited-by NAME OUT3]
  NODES_TSV: graph.py --fields output; ELEMENTS_TSV: elements.py output (keyword column); RATIO_TSV: ratio.py output.
"""
import argparse
import os
import sys
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import rows


def step_graph(a):
    name, kind, mod, orig, l2u, dep = {}, {}, {}, {}, {}, {}
    for r in rows(a.nodes):
        i = int(r["id"]); name[i] = r["name"]; kind[i] = r["kind"]; mod[i] = r["module"]; orig[i] = r["origin"]
        l2u[i] = float(r["log2_unwrapped"]); dep[i] = int(r["depth"])

    def file_of(i):
        m = mod[i]
        return "Theorems.Thm_" + m[len("P2M.Sol.S_"):] if a.flt and m.startswith("P2M.Sol.S_") else m
    kw = {r["name"]: r["keyword"] for r in rows(a.elements)}
    byname = {v: k for k, v in name.items()}
    refs = {}
    with open(a.edges) as f:
        next(f)
        for line in f:
            p = line.rstrip("\n").split("\t"); u = int(p[0])
            if orig.get(u) == a.origin:
                refs[u] = [int(e.split(":")[0]) for col in p[1:3] for e in col.split()]
    r0 = byname[a.root]
    closure, st = {r0}, [r0]
    while st:
        u = st.pop()
        for v in refs.get(u, ()):
            if orig.get(v) == a.origin and v not in closure:
                closure.add(v); st.append(v)
    cand = {i for i in closure if kind[i] == "thm" and name[i] in kw and kw[name[i]] != "instance"
            and not (a.flt and name[i].endswith(".solution"))}
    steps = {r0}
    for u in closure:
        for v in refs.get(u, ()):
            if v in cand and file_of(u) != file_of(v):
                steps.add(v)
    cites = {}
    for s in steps:
        fs, seen, st = file_of(s), {s}, [s]
        while st:
            u = st.pop()
            for v in refs.get(u, ()):
                if v in steps:
                    if v != s:
                        cites.setdefault(s, set()).add(v)
                elif v not in seen and orig.get(v) == a.origin and file_of(v) == fs:
                    seen.add(v); st.append(v)
        cites.setdefault(s, set())
    sdepth = {}
    for s0 in steps:                                 # longest path in the step graph, iterative DFS
        if s0 in sdepth:
            continue
        stack, onst = [(s0, iter(cites[s0]))], {s0}
        while stack:
            X, it = stack[-1]
            for Y in it:
                if Y in onst:
                    continue
                if Y not in sdepth:
                    onst.add(Y); stack.append((Y, iter(cites[Y]))); break
            else:
                sdepth[X] = 1 + max((sdepth[Y] for Y in cites[X] if Y in sdepth), default=-1)
                onst.discard(X); stack.pop()
    print(f"closure {len(closure):,}; steps {len(steps):,}; step depth of {a.root}: {sdepth[r0]}")
    return name, mod, l2u, dep, r0, cites, sdepth


def follow(r0, cites, key):
    path, X = [r0], r0
    while cites[X]:
        X = max(cites[X], key=key); path.append(X)
    return path


def main():
    ap = argparse.ArgumentParser()
    for x in ("nodes", "edges", "elements", "ratio", "origin", "root", "out"):
        ap.add_argument(x)
    ap.add_argument("--flt", action="store_true"); ap.add_argument("--size-chain")
    ap.add_argument("--cited-by", nargs=2, metavar=("NAME", "OUT"))
    a = ap.parse_args()
    name, mod, l2u, dep, r0, cites, sdepth = step_graph(a)
    rat = {r["name"]: r for r in rows(a.ratio)}
    cols = ("log2_S_G", "log2_I_unw", "T0_log2_n")
    path = follow(r0, cites, lambda Y: (sdepth[Y], l2u[Y]))
    with open(a.out, "w") as f:
        f.write("k\tname\tmodule\tstep_depth\tdepth\tcites\tlog2_U\t" + "\t".join(cols) + "\n")
        for k, X in enumerate(path):
            r = rat.get(name[X], {})
            f.write(f"{k}\t{name[X]}\t{mod[X]}\t{sdepth[X]}\t{dep[X]}\t{len(cites[X])}\t{l2u[X]:.3f}\t"
                    + "\t".join(r.get(c, "") for c in cols) + "\n")
    print(f"chain: {len(path)} steps, by top module {Counter(mod[X].split('.')[0] for X in path).most_common()}")
    if a.size_chain:
        sp = follow(r0, cites, lambda Y: (l2u[Y], sdepth[Y]))
        with open(a.size_chain, "w") as f:
            f.write("k\tname\tmodule\tstep_depth\tdepth\tlog2_U\t" + "\t".join(cols) + "\n")
            for k, X in enumerate(sp):
                r = rat.get(name[X], {})
                f.write(f"{k}\t{name[X]}\t{mod[X]}\t{sdepth[X]}\t{dep[X]}\t{l2u[X]:.3f}\t"
                        + "\t".join(r.get(c, "") for c in cols) + "\n")
        print(f"size chain: {len(sp)} steps")
    if a.cited_by:
        X = {v: k for k, v in name.items()}[a.cited_by[0]]
        with open(a.cited_by[1], "w") as f:
            f.write("name\tstep_depth\tdepth\tlog2_U\n")
            for Y in sorted(cites.get(X, ()), key=lambda Y: (-sdepth[Y], -l2u[Y])):
                f.write(f"{name[Y]}\t{sdepth[Y]}\t{dep[Y]}\t{l2u[Y]:.3f}\n")


if __name__ == "__main__":
    main()
