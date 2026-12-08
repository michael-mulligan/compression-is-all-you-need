#!/usr/bin/env python3
"""Unwrapped length and depth of every element (paper §3.1-3.2).

Reads the extractor's nodes.tsv and edges.tsv (and ctors.tsv). Builds the weighted dependency graph (edge u -> v with
weight = references to v in u's signature and body), merges each strongly connected component into one vertex,
takes as primitives `Sort` and the Lean core constants without a body (inductive types, constructors, recursors,
axioms, quotient primitives), and computes in one pass over the components, dependencies first:
  unwrapped length |u| = sum over u's edges of weight * |v| (exact integers), primitives 1;
  depth = longest path to a primitive, primitives 0.

Options (each is a convention of the paper):
  --fields          structures, classes and inductive types point to their constructors (weight 1), so their fields
                    count; a constructor's references to its own type are dropped (§3.1; needs DIR/ctors.tsv)
  --flt-pairs       FLT: each theorem card X is one element with its proof P2MW.S_x.solution (card keeps its name
                    and in-edges, takes the solution's edges; the solution is left as an isolated vertex, kind merged)
  --comparator-oai  openai/math: ComparatorChallenges modules belong to the October results
  --compiler-aux    drop the old code generator's auxiliary constants (Mathlib on toolchains <= v4.19)

Usage: graph.py DIR OUT_TSV [options] [--check NAME ...]
Output columns: id name kind module origin hasValue flags comp compSize primitive depth log2_unwrapped
unwrapped_digits sig_w body_w (comp = smallest id in the element's component).
"""
import argparse
import math
import os
import re
import sys
from types import SimpleNamespace

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import flt_pairs, log, origin_of


def read_graph(d, comparator_oai):
    """Nodes (indexed by id) and edges (sig + body weights summed per target) of an extraction."""
    names, kinds, mods, hasval, flags = [], [], [], [], []
    with open(f"{d}/nodes.tsv") as f:
        next(f)
        table = sorted((int(p[0]), p) for p in (l.rstrip("\n").split("\t") for l in f))
    assert [i for i, _ in table] == list(range(len(table))), "node ids must be 0..n-1"
    for _, p in table:
        names.append(p[1]); kinds.append(p[2]); mods.append(p[3]); hasval.append(p[4] == "1")
        flags.append(p[7] if len(p) > 7 else "")
    n = len(names)
    src, dst, w, sig_w, body_w = [], [], [], [0] * n, [0] * n
    with open(f"{d}/edges.tsv") as f:
        next(f)
        for line in f:
            p = line.rstrip("\n").split("\t")
            u = int(p[0]); acc = {}
            for col, tot in ((1, sig_w), (2, body_w)):
                if len(p) > col and p[col]:
                    for tok in p[col].split(" "):
                        v, x = tok.split(":"); v = int(v); x = int(x)
                        acc[v] = acc.get(v, 0) + x; tot[u] += x
            for v, x in acc.items():
                src.append(u); dst.append(v); w.append(x)
    return SimpleNamespace(n=n, names=names, kinds=kinds, mods=mods, hasval=np.array(hasval), flags=flags,
                           origin=[origin_of(m, comparator_oai) for m in mods], sig_w=sig_w, body_w=body_w,
                           orig_id=np.arange(n, dtype=np.int64),
                           src=np.array(src, dtype=np.int64), dst=np.array(dst, dtype=np.int64),
                           w=np.array(w, dtype=object))            # weights can exceed 64 bits


def keep_edges(G, mask):
    G.src, G.dst, G.w = G.src[mask], G.dst[mask], G.w[mask]


def drop_compiler_aux(G):
    """Old toolchains stored the compiler's auxiliary constants in the environment; drop them (and renumber)."""
    pat = re.compile(r"\._(cstage|spec_|rarg|lambda_|closed_|elambda_|boxed)|\._at\.")
    keep = np.array([k != "external" and not pat.search(nm) for k, nm in zip(G.kinds, G.names)])
    newid = -np.ones(G.n, dtype=np.int64); newid[keep] = np.arange(int(keep.sum()))
    ek = keep[G.src] & keep[G.dst]
    keep_edges(G, ek); G.src, G.dst = newid[G.src], newid[G.dst]
    idx = np.where(keep)[0]
    for k in ("names", "kinds", "mods", "flags", "origin", "sig_w", "body_w"):
        setattr(G, k, [getattr(G, k)[i] for i in idx])
    G.hasval, G.orig_id, G.n = G.hasval[keep], G.orig_id[keep], int(keep.sum())
    log(f"dropped {int((~keep).sum())} compiler auxiliaries; {G.n} nodes remain")


def merge_flt_pairs(G):
    card_of = {}                                     # one card per solution: if a card's module holds another
    for card, sol in flt_pairs(G.names, G.kinds, G.mods, G.flags).items():   # theorem, the larger id (1 case)
        card_of[sol] = card
    pairs = {card: sol for sol, card in card_of.items()}
    remap = np.arange(G.n, dtype=np.int64); is_card = np.zeros(G.n, dtype=bool)
    for card, sol in pairs.items():
        remap[sol] = card; is_card[card] = True
    keep_edges(G, ~is_card[G.src])                  # the card's own edges (an eta-expansion of its solution) go
    G.src, G.dst = remap[G.src], remap[G.dst]       # the solution's edges leave the card; edges into it hit the card
    keep_edges(G, G.src != G.dst)
    for card, sol in pairs.items():
        G.sig_w[card], G.body_w[card] = G.sig_w[sol], G.body_w[sol]
        G.kinds[sol] = "merged"; G.sig_w[sol] = G.body_w[sol] = 0
    log(f"merged {len(pairs)} FLT card/solution pairs")


def add_constructor_edges(G, ctors_path):
    """Type -> constructor edges (weight 1); constructor -> own-type edges dropped. Parents from Lean (Ctors.lean)."""
    ind = {nm: i for i, (nm, k) in enumerate(zip(G.names, G.kinds)) if k == "induct"}
    with open(ctors_path) as f:
        next(f)
        parent_name = dict(reversed(l.rstrip("\n").split("\t")) for l in f if l.strip())
    parent = -np.ones(G.n, dtype=np.int64); add_s, add_d = [], []
    for j, (nm, k) in enumerate(zip(G.names, G.kinds)):
        if k != "ctor":
            continue
        i = ind.get(parent_name.get(nm, ""))
        if i is not None:
            parent[j] = i; add_s.append(i); add_d.append(j)
    keep_edges(G, parent[G.src] != G.dst)
    G.src = np.concatenate([G.src, np.array(add_s, dtype=np.int64)])
    G.dst = np.concatenate([G.dst, np.array(add_d, dtype=np.int64)])
    G.w = np.concatenate([G.w, np.ones(len(add_s), dtype=object)])
    log(f"fields: {len(add_s)} type -> constructor edges")




def strong_components(n, src, dst):
    """Tarjan's algorithm, iterative. Returns (component of each node, components in completion order); a component
    is completed only after every component it has an edge to, so the order puts dependencies first."""
    order = np.argsort(src, kind="stable")
    ptr = np.zeros(n + 1, dtype=np.int64); np.add.at(ptr, src + 1, 1); ptr = np.cumsum(ptr).tolist()
    adj = dst[order].tolist()
    index, low, onstack, comp = [-1] * n, [0] * n, [False] * n, [-1] * n
    stack, done, counter = [], [], 0
    for root in range(n):
        if index[root] != -1:
            continue
        index[root] = low[root] = counter; counter += 1; stack.append(root); onstack[root] = True
        work = [[root, ptr[root]]]
        while work:
            top = work[-1]; v = top[0]; pos = top[1]; end = ptr[v + 1]; descended = False
            while pos < end:
                x = adj[pos]; pos += 1
                if index[x] == -1:
                    top[1] = pos
                    index[x] = low[x] = counter; counter += 1; stack.append(x); onstack[x] = True
                    work.append([x, ptr[x]]); descended = True
                    break
                if onstack[x] and index[x] < low[v]:
                    low[v] = index[x]
            if descended:
                continue
            work.pop()
            if low[v] == index[v]:
                c = len(done)
                while True:
                    x = stack.pop(); onstack[x] = False; comp[x] = c
                    if x == v:
                        break
                done.append(c)
            if work and low[v] < low[work[-1][0]]:
                low[work[-1][0]] = low[v]
    return np.array(comp, dtype=np.int64), done


def lengths(G):
    """Collapse components, pick primitives, compute unwrapped length and depth per component."""
    comp, order = strong_components(G.n, G.src, G.dst)
    ncomp = len(order)
    sizes = np.bincount(comp, minlength=ncomp)
    label = np.full(ncomp, np.iinfo(np.int64).max); np.minimum.at(label, comp, G.orig_id)
    is_sort = np.array([k == "sort" for k in G.kinds])
    prim_node = (np.array([o == "core" for o in G.origin]) & ~G.hasval) | is_sort
    keep = ~prim_node[G.src]                         # primitives are never expanded
    cs, cd, cw = comp[G.src[keep]], comp[G.dst[keep]], G.w[keep]
    inter = cs != cd
    cs, cd, cw = cs[inter], cd[inter], cw[inter]
    o = np.lexsort((cd, cs)); cs, cd, cw = cs[o], cd[o], cw[o]
    first = np.ones(len(cs), dtype=bool); first[1:] = (cs[1:] != cs[:-1]) | (cd[1:] != cd[:-1])
    starts = np.where(first)[0]                      # parallel edges between components add
    ms, md, mw = cs[starts], cd[starts], np.add.reduceat(cw, starts) if len(cw) else cw
    ptr = np.zeros(ncomp + 1, dtype=np.int64); np.add.at(ptr, ms + 1, 1); ptr = np.cumsum(ptr)
    prim = np.zeros(ncomp, dtype=bool); prim[comp[prim_node]] = True
    orphan = (np.diff(ptr) == 0) & ~prim
    log(f"{G.n} nodes -> {ncomp} components ({int((sizes > 1).sum())} with 2+ members); primitive components "
        f"{int(prim.sum())}; sinks that are not primitives (treated as primitives) {int(orphan.sum())}")
    prim |= orphan
    ptr, md, mw = ptr.tolist(), md.tolist(), mw.tolist()
    U, D = [0] * ncomp, [0] * ncomp
    for c in order:
        if prim[c]:
            U[c] = 1; continue
        s, dmax = 0, -1
        for k in range(ptr[c], ptr[c + 1]):
            v = md[k]; s += mw[k] * U[v]
            if D[v] > dmax:
                dmax = D[v]
        U[c], D[c] = s, dmax + 1
    G.comp, G.order, G.sizes, G.label, G.prim = comp, order, sizes, label, prim
    G.ptr, G.md, G.mw = ptr, md, mw
    G.U, G.D = U, np.array(D, dtype=np.int64)
    G.log2U = np.array([math.log2(u) if u > 0 else float("nan") for u in U])
    return G


def build(d, fields=False, flt=False, comparator_oai=False, compiler_aux=False):
    """The graph of extraction directory d under the paper's conventions, with unwrapped length and depth."""
    log(f"reading {d}")
    G = read_graph(d, comparator_oai)
    if compiler_aux:
        drop_compiler_aux(G)
    if flt:
        merge_flt_pairs(G)
    if fields:
        add_constructor_edges(G, f"{d}/ctors.tsv")
    return lengths(G)


def write_nodes(G, path):
    with open(path, "w") as f:
        f.write("id\tname\tkind\tmodule\torigin\thasValue\tflags\tcomp\tcompSize\tprimitive\tdepth\tlog2_unwrapped"
                "\tunwrapped_digits\tsig_w\tbody_w\n")
        for i in range(G.n):
            c = G.comp[i]
            f.write(f"{G.orig_id[i]}\t{G.names[i]}\t{G.kinds[i]}\t{G.mods[i]}\t{G.origin[i]}\t{int(G.hasval[i])}\t"
                    f"{G.flags[i]}\t{G.label[c]}\t{G.sizes[c]}\t{int(G.prim[c])}\t{G.D[c]}\t{G.log2U[c]:.4f}\t"
                    f"{len(str(G.U[c]))}\t{G.sig_w[i]}\t{G.body_w[i]}\n")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("dir"); ap.add_argument("out")
    ap.add_argument("--fields", action="store_true"); ap.add_argument("--flt-pairs", action="store_true")
    ap.add_argument("--comparator-oai", action="store_true")
    ap.add_argument("--compiler-aux", action="store_true"); ap.add_argument("--check", nargs="*", default=[])
    a = ap.parse_args()
    G = build(a.dir, a.fields, a.flt_pairs, a.comparator_oai, a.compiler_aux)
    write_nodes(G, a.out)
    log(f"wrote {a.out}; max depth {G.D.max()}")
    for q in a.check:
        for i in [i for i, nm in enumerate(G.names) if nm == q or nm.endswith("." + q)][:5]:
            c = G.comp[i]
            u = G.U[c] if G.U[c] < 10 ** 12 else f"2^{G.log2U[c]:.4f}"
            print(f"  {G.names[i]}: depth {G.D[c]}, unwrapped {u}, primitive {bool(G.prim[c])}")


if __name__ == "__main__":
    main()
