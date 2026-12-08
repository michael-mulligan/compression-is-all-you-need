#!/usr/bin/env python3
"""The October release corpus (openai/math, paper §5.2): its main results, from lean/formalization.yaml.

Writes OUTDIR/roots.txt (the modules of the main results, sorted; the extraction imports them all) and
OUTDIR/mains.txt (their declarations). The CM Hodge result's comparator statement
HodgeCM.hodge_conjecture_for_cm_abelian_varieties is a one-line citation of the OAI theorem below, which stands in
for it as the main theorem (only OAI modules are tokenized).

Usage: oai_roots.py LEAN_DIR OUTDIR
"""
import os
import sys

HODGE_STANDIN = {"HodgeCM.hodge_conjecture_for_cm_abelian_varieties":
                 "OAI.AlgebraicGeometry.HodgeConjecture.MainSolution.hodge_conjecture_for_cm_abelian_varieties"}


def main_results(path):
    """(declaration, module) for each entry of formalization.yaml."""
    out, cur = [], None
    for t in open(path):
        t = t.strip()
        if t.startswith("- comparator_config:"):
            cur = {}
        elif t.startswith("declaration:") and cur is not None:
            cur["decl"] = t.split(":", 1)[1].strip()
        elif t.startswith("file:") and cur is not None and "decl" in cur:
            out.append((cur["decl"], t.split(":", 1)[1].strip()[:-len(".lean")].replace("/", ".")))
            cur = None
    return out


def main():
    lean_dir, outdir = sys.argv[1], sys.argv[2]
    res = main_results(os.path.join(lean_dir, "formalization.yaml"))
    os.makedirs(outdir, exist_ok=True)
    with open(f"{outdir}/roots.txt", "w") as f:
        f.write("\n".join(sorted({m for _, m in res})) + "\n")
    with open(f"{outdir}/mains.txt", "w") as f:
        f.write("\n".join(HODGE_STANDIN.get(d, d) for d, _ in res) + "\n")
    print(f"{len(res)} main results in {len({m for _, m in res})} modules")


if __name__ == "__main__":
    main()
