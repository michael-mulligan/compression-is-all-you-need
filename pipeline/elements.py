#!/usr/bin/env python3
"""The written elements of a corpus, with wrapped length (paper §3.2) next to depth and unwrapped length.

An element is written if the tokenizer (extract/FltExtract/Tokens.lean) matched it to its own declaration in the
source (isMain = 1); elements Lean or Mathlib generate have no source range and are left out.
Constructors are left out: a structure command is counted once, under the structure.
Opaque constants are left out: a `partial def` (a program whose termination is not proved, e.g. a tactic) or an
`opaque` declaration gives proofs only a name, a type and a placeholder value, so its unwrapped length does not
measure the code that was written.
Wrapped length = keyword + signature tokens + `:=` (when the body is written with one) + body tokens, so
`simple_lemma` has 1 + 13 + 1 + 9; a body written `where …` or `| … => …` has no `:=`.
T0 = unwrapped / wrapped (§5); I0 here is the written body / written signature (the ratio table has the paper's I0).

Usage: elements.py NODES_TSV TOKENS_TSV[,TOKENS_TSV...] ORIGIN OUT_TSV [--flt-pairs] [--keep NAMES]
  NODES_TSV  graph.py output; depth and unwrapped length are taken from it
  --flt-pairs  an FLT card takes the tokens of its solution (the two are one element)
  --keep       only these elements (copy-merged corpora: the kept twins from copies.py)
"""
import argparse
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import flt_solution_name, is_flt_card, read_names, rows


def read_tokens(paths):
    """name -> (wrapped, sig, body, keyword) for the tokenizer's main rows."""
    tok = {}
    for path in paths:
        for r in rows(path):
            if r["isMain"] != "1":
                continue
            sig, body, has_body = int(r["tokSig"]), int(r["tokBody"]), r["hasBody"] == "1"
            assign = r["hasAssign"] == "1"
            tok[r["name"]] = (1 + sig + (1 if assign else 0) + (body if has_body else 0), sig, body, r["keyword"])
    return tok


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("nodes"); ap.add_argument("tokens"); ap.add_argument("origin"); ap.add_argument("out")
    ap.add_argument("--flt-pairs", action="store_true"); ap.add_argument("--keep")
    a = ap.parse_args()
    tok = read_tokens(a.tokens.split(","))
    keep = set(read_names(a.keep)) if a.keep else None
    n_sel = n = 0
    with open(a.out, "w") as f:
        f.write("name\tkind\tkeyword\tdepth\tlog2_unwrapped\twrapped\tsig\tbody\tT0_log2\tI0\n")
        for r in rows(a.nodes):
            if r["origin"] != a.origin or r["primitive"] == "1":
                continue
            n_sel += 1
            t = tok.get(r["name"])
            if a.flt_pairs and is_flt_card(r["module"], r["kind"], r["flags"]):
                t = tok.get(flt_solution_name(r["module"]), t)
            if t is None or r["kind"] in ("ctor", "opaque") or (keep is not None and r["name"] not in keep):
                continue
            wrapped, sig, body, keyword = t
            lu = float(r["log2_unwrapped"])
            f.write(f"{r['name']}\t{r['kind']}\t{keyword}\t{r['depth']}\t{lu:.3f}\t{wrapped}\t{sig}\t{body}\t"
                    f"{lu - math.log2(max(wrapped, 1)):.3f}\t{(body / sig if sig else 0):.3f}\n")
            n += 1
    print(f"{a.origin}: {n_sel} non-primitive elements, {n} written, wrote {a.out}")


if __name__ == "__main__":
    main()
