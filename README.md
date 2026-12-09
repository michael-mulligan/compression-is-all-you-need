# Compression is all you need: Modeling Mathematics — code

Code for the measurements of V. Aksenov, E. Bodnia, M. H. Freedman and M. Mulligan, *Compression is all you need:
Modeling Mathematics* (arXiv:2603.20396): the dependency graph of a Lean 4 library, the unwrapped and wrapped
length and depth of every element (§3, on three versions of Mathlib), and the compression measures T0 and I0 on
Mathlib and on four AI-written works (§5: Fermat's Last Theorem, OpenAI's ten proofs and October release, and three
formalizations of the Riemann Hypothesis).

Requirements: Linux (the driver uses GNU tools); Lean through `elan`; Python 3 with numpy and matplotlib; a C
compiler for `numbers/monoid/*.c`.

## What each stage computes

**Extraction** (`extract/`, Lean 4). `flt_extract` imports a built environment and writes one *element* per constant
(theorems, definitions, structures, inductive types, constructors, recursors, axioms), plus a synthetic `Sort`
(`nodes.tsv`), and for each element the number of times its signature and its body refer to every other element,
counted with multiplicity over the tree of the expression exactly as the paper's `collectElems` (§3.1) does
(`edges.tsv`; computed on the shared DAG, with `--validate N` checking the tree walk on N constants). `Ctors.lean`
lists each inductive type's constructors (`ctors.tsv`); `SortResult.lean` flags the elements whose type ends in
`Sort` (§3.7). `flt_tokens` runs Lean's parser over the source files and counts, for each declaration, the tokens
of its signature and of its body, and whether the body is written with `:=` (`tokens_*/tokens.tsv`); elements that
Lean or Mathlib generate have no source of their own and do not appear. The `elabErrors` that `tokens_modules.tsv`
reports are expected: each file is re-elaborated only far enough to know its notation.

**Graph** (`pipeline/graph.py`). Builds the weighted graph (edge u → v, weight = references to v in u), merges each
strongly connected component into one vertex, and takes as primitives `Sort` and the Lean core constants without
a body. The *unwrapped length* |u| is the number of primitives in the full expansion of u: |u| = Σ w(u,v) |v| over u's
edges, primitives 1, computed exactly. The *depth* is the length of the longest path from u to a primitive. Each
structure, class or inductive type also points to its constructors, so its fields count (§3.1, `--fields`). For FLT,
each theorem card is one element with its proof (`--flt-pairs`).

**Elements** (`pipeline/elements.py`). The *written elements* of a corpus: those with source code of their own. The
*wrapped length* of an element is its token count as written: the keyword, the signature, the `:=` if there is one,
and the body (`simple_lemma` has 1 + 13 + 1 + 9 = 24; a body written `where …` or `| … => …` has no `:=`). Every distribution and figure uses the written elements, leaving out the
elements Lean marks unsafe or partial, and the `opaque` elements: a `partial def` (a program whose termination is not
proved, mostly tactics) or an `opaque` declaration gives proofs only a name, a type and a placeholder value, so its
unwrapped length does not measure what was written (202 in Mathlib, October 2026; no theorem uses them).

**Tables** (`figures/tables.py`). For one corpus: the histograms of Fig. 2, the median curves of Figs. 3–5 (unit bins,
and adaptive bins of at least 200 elements as drawn), and `summary.txt` with the row of Table 5: written elements,
maximum depth, median wrapped length, and the least-squares slopes of the unit-bin medians with at least 20
elements (bits per level and tokens per level over depths 1–300, bits per token over wrapped lengths 20–250).

**Ratio** (`pipeline/ratio.py`). For every written theorem: log2 T0 = log2 unwrapped − log2 wrapped, the unwrapped
length of the statement |S|_G and of the proof |B|_G, and log2 I0 = log2 |B|_G − log2 |S|_G (§5).

**Copies** (`pipeline/copies.py`). Exact twins among a work's written elements: the same kind, last name component,
references (by last name component, with multiplicity) and wrapped length, and the same depth and unwrapped length.
Twins have the same references, depth and unwrapped length, so Table 5 and Fig. 6 count each set once, as its kept
twin (`elements.py --keep`), and no other number changes.

**Chains** (`pipeline/chains.py`). A *step* is a written theorem of a work, not an instance, that another file of the
work cites (any element of that file); the lemmas, definitions and other elements of its own file that it uses are
part of its proof. For FLT, a theorem's card and proof files count as one file. From a main theorem, the chain
repeatedly moves to the cited step with the most steps beneath it, ties to the larger unwrapped length (Figs. 7–8);
the heaviest path moves to the cited step of largest unwrapped length. Chain lengths count the main theorem.

## Running a corpus

`scripts/corpora.tsv` pins every corpus (source, commit, toolchain, Mathlib commit, root modules, token prefixes,
corpus tag, flags, main theorems). One command runs a corpus from source to tables:

    PYTHON=python3 scripts/run_corpus.sh CORPUS WORK [FIRST_STAGE]

with stages checkout → build → extract → tokens → graph; outputs go to `WORK/data` (extraction) and `WORK/out`
(tables). `DATA=DIR scripts/run_corpus.sh CORPUS WORK graph` reruns the Python stages from an existing extraction.
The extraction and the output tables of all twelve corpora are on Zenodo (https://doi.org/10.5281/zenodo.24963578); with them no corpus needs to be
built: unpack `CORPUS_data.tar.gz` and run `scripts/run_corpus.sh CORPUS CORPUS graph`.
The three Mathlib pins inside the AI works (`mathlib_db584cd`, `mathlib_81a5d25`, `mathlib_d13f23b`) are extracted in
the workspace of FLT, the ten proofs and the October release: link `WORK/src` to that corpus's checkout and start at
`extract`. For FLT, `MATHLIB_ELEMENTS=<mathlib_db584cd WORK>/out/elements.tsv` also writes the Mathlib table of Fig. 6.

Hardware and time (measured on 16 cores and 196 GB of RAM): Mathlib from the cache, the ten proofs and the RH rewrites
build in under 70 min each; FLT builds from source in about 22 h (62 GB of `.lake`, peak 65 GB RAM), Alpöge's release
in about 32 h, the October release's 208 results in about 7 h. `lean_no_c.sh` turns off C code generation, which the
analysis does not use and which FLT would need about 220 GB of disk for. Extraction and tokens take minutes to about
an hour; the Python stages take 2–20 minutes per corpus (about 20 min for FLT and 13 min for the October release).
Toolchains before v4.29 (Mathlib October 2024 and 2025) are handled by `extract/patch_toolchain.py`.

`extract/test_simple_lemma.sh` checks the paper's running example: references `Sort` 4, `And` 2, `And.right` 1;
unwrapped length 12 and depth 2 (`And.right`: 6 and 1); wrapped length 24.

## Figures and tables of the paper

| Paper | Command (after the corpus runs) |
|---|---|
| Figs. 2–5, §3 | `figures/fig2_5.py OUT "October 2024=W24/out/tables" "October 2025=W25/out/tables" "October 2026=W26/out/tables"` (mathlib_dc52856, mathlib_d167cc6, mathlib_11b5200) |
| Table 5, AI works | `WORK/out/tables_merged/summary.txt` of flt, ten_proofs, october, rh_alpoge, rh_readable, rh_compact |
| Table 5, Mathlib | `WORK/out/tables/summary.txt` of mathlib_db584cd, mathlib_81a5d25, mathlib_d13f23b |
| Fig. 6 | `figures/fig6.py OUT FLT/out/ratio_mathlib.tsv TP/out/ratio_merged.tsv OCT/out/ratio_merged.tsv FLT/out/ratio_merged.tsv RHA/out/ratio_merged.tsv RHR/out/ratio_merged.tsv RHC/out/ratio_merged.tsv` |
| Fig. 7 | `figures/fig7_8.py step_chains_flt_hodge FLT/out/chain.tsv:flt OCT/out/chain.tsv:hodge` |
| Fig. 8 | `figures/fig7_8.py step_chains_rh3 RHA/out/chain.tsv:rh_alpoge RHR/out/chain.tsv:rh_readable RHC/out/chain.tsv:rh_compact` |

## Numbers quoted in the text

Each script in `numbers/` prints the numbers of a group of sentences, labeled with the section.

| Script | Paper |
|---|---|
| `environment.py DATA GRAPH ELEMENTS` | §3: elements per library, unsafe and partial elements, written elements, the mutual loops, the `_proof_n` elements |
| `primitives.py DATA` | §3.2: the primitives Mathlib uses, by kind |
| `simp_example.py DATA ELEMENTS` | §3.2: `inv_mul_eq_div`, its tokens and references |
| `reference_counts.py DATA ELEMENTS MATHLIB_SRC` | §3.2 footnote: tactic share, distinct elements per proof, bits per doubling of tokens and of references |
| `versions.py OUT24 OUT25 OUT26` | §3.3–3.6: growth of the library, ranges of unwrapped length, depth and median wrapped length, max depth and longest element |
| `dip.py OLD_DATA OLD_GRAPH NEW_DATA NEW_GRAPH NAME` | §3.6: where the October 2025 dip enters |
| `hyperreal.py OUT25 OUT26` | §3.7: the hyperreal files' tokens, October 2025 → October 2026 |
| `macro_set.py DATA SORT_RESULT ELEMENTS` | §3.7: share of type formers and predicates, unwrapped length with them as macros |
| `monoid/` | §3.7: regime checks (place notation, Fibonacci, Waring, double-log, F_n) |
| `ratios.py …` | §5: FLT's card and proof, T0 and I0 of the main theorems, theorems above FLT's T0, the share with I0 < 1 |
| `chains.py …` | §5.2: chain lengths, jumps, the FLT dip, heaviest paths and their overlaps with the chains |
| `constant_share.py DATA ROOT CONSTANT` | §5.2: the share of RH's unwrapped length in copies of one constant |
| `bin_minimum.py TABLES` | Table 5 caption: the compact rewrite's bits/token as the bin minimum runs over 1–30 |
| `code_reuse.py GRH_SRC OAI_SRC SUBTREE` | §5.2: the Hodge and RH works share almost no code |

`scripts/compare_tables.py OLD NEW` compares two output tables row by row (used to check reruns).

## Lean proofs (§2 and Appendix A)

`lean/` holds the Lean 4 proofs of the theorems on macro sets in free abelian and free monoids, imported with
their history from V. Aksenov's `lean-fun` (branch `toy-math-model`, commit `e44a0e0`), by his permission, plus
the proof of Theorem 6. Lean and Mathlib are pinned to `v4.27.0-rc1`.

| Paper | File | Lean theorem |
|---|---|---|
| Theorem 1 (place notation gives exponential expansion) | `LeanFun/Theorem1.lean` | `Theorem1.theorem_1_place_notation_exponential_expansion` |
| Theorem 2 (polylogarithmic growth rate gives at most quasi-exponential expansion) | `LeanFun/Theorem2.lean` | `Theorem2.theorem_2_quasi_exponential_expansion` |
| Theorem 3 (polynomial growth rate gives infinite expansion) | `LeanFun/Theorem3.lean` | `Theorem3.theorem_3_polynomial_density` |
| Theorem 4 (polynomial growth rate gives linear expansion) | `LeanFun/Theorem4.lean` | `Theorem4.theorem_4_linear_expansion` |
| Theorem 5 (probabilistic sparse macros give superlinear expansion in F_n) | `LeanFun/Theorem5.lean` | `Theorem5.theorem_5_sparse_macros_superlinear_expansion` |
| Theorem 6 (Fibonacci macros give exponential expansion) | `LeanFun/Theorem6.lean` | `Theorem6.theorem_6_fibonacci_exponential_expansion` |
| Theorem 7 (double-logarithmic growth gives polynomial expansion) | `LeanFun/Theorem7.lean` | `Theorem7.theorem_7_double_log_polynomial_expansion` |
| Theorem 8 (finite macro gives linear expansion) | `LeanFun/Theorem8.lean` | `Theorem8.theorem_8_finite_macro_linear_expansion` |

The Lean proofs cover the statements about the expansion function f. Theorem 3 takes the Waring bound as a
hypothesis, as the paper cites the Hilbert–Waring theorem. Some facts stated alongside are not formalized, e.g. in
Theorem 6 the growth rate of the Fibonacci macros and their wrapped lengths and depths; its f = Θ(φ^{2s}) is not
stated in Lean either, but follows at once from the exact formula f(s) = F_{2s+2} − 1, which is. For Theorem 4,
`theorem_4_polynomial_density` proves f(s) < ds for every d meeting the paper's condition, and
`theorem_4_linear_expansion` adds that such a d exists and depends only on n, c and p, as in
the paper.

The definitions shared by all eight (free abelian and free monoids, balls, the generating set) are in
`LeanFun/Definitions.lean`. To check the proofs:

```
cd lean
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

The last command prints the axioms each theorem uses: `[propext, Classical.choice, Quot.sound]` for each theorem it lists.

The paper's links point to the original files, where the proofs of Theorems 7 and 8 are `theorem6.lean` and
`theorem7.lean`. Here the files were renamed to the paper's numbering, each was put in its own namespace so that
all eight can be built together, the main theorems of 5–8 were renamed, `CheckAxioms.lean` was added, and the
template README and CI workflows of the original were removed. Theorem 4 gained the proof that a suitable d exists
(`lemma4_exists_good_d`), which the original lacked. The proof of Theorem 6 uses the shared definitions
instead of its own copies; its copy of `A` was written differently but is provably the same set. The other proofs
are unchanged; the original files are in the history.

License: MIT (see `LICENSE`).
