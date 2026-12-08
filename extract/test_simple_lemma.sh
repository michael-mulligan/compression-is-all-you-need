#!/usr/bin/env bash
# The paper's running example (§3.1-3.2): builds the package, then prints
#   reference counts of simple_lemma (paper: Sort 4, And 2, And.right 1, i.e. signature Sort 2 And 1, body Sort 2
#   And 1 And.right 1), its unwrapped length and depth (12, 2), And.right's (6, 1), and its wrapped length (24).
# Usage: ./test_simple_lemma.sh [OUTDIR]   (elan installed in ~/.elan or on PATH; PYTHON = a Python 3 with numpy)
set -eu; export PATH="$HOME/.elan/bin:$PATH"     # as in scripts/run_corpus.sh: a non-login shell may lack it
HERE=$(cd "$(dirname "$0")" && pwd); OUT=${1:-$HERE/.test}
cd "$HERE"; lake build flt_extract flt_tokens FltExtract.Tests.SimpleLemma > /dev/null
lake env .lake/build/bin/flt_extract --decl simple_lemma FltExtract.Tests.SimpleLemma | grep -E "sig|body|total"
lake env .lake/build/bin/flt_extract --out "$OUT" FltExtract.Tests.SimpleLemma > /dev/null
${PYTHON:-python3} "$HERE/../pipeline/graph.py" "$OUT" "$OUT/graph.tsv" --check simple_lemma And.right | grep -E "^  (simple_lemma|And.right):"
lake env .lake/build/bin/flt_tokens --out "$OUT/tokens" --src "$HERE" --prefix FltExtract.Tests FltExtract.Tests.SimpleLemma > /dev/null
awk -F'\t' '$1 == "simple_lemma" { print "  simple_lemma wrapped length: 1 + " $7 " + 1 + " $8 " = " 1 + $7 + 1 + $8 " tokens (signature " $7 ", body " $8 ")" }' "$OUT/tokens/tokens.tsv"
