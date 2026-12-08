#!/usr/bin/env bash
# One corpus of the paper, from source to tables. Usage:
#   scripts/run_corpus.sh CORPUS WORK [FIRST_STAGE]
# CORPUS is a row of scripts/corpora.tsv. WORK holds the checkout (WORK/src), the extraction (WORK/data: nodes.tsv,
# edges.tsv, ctors.tsv, tokens_*of*/) and the derived tables (WORK/out). Stages, in order:
#   checkout  clone and pin the source (Alpöge's release: download the 14 parts and check the sha256)
#   build     toolchain, Mathlib cache, `lake build ROOTS` with C emission turned off (extract/lean_no_c.sh)
#   extract   build the Lean tools for the corpus's toolchain; flt_extract (graph), Ctors.lean (constructor parents)
#   tokens    flt_tokens in NSHARDS (default 3) parallel shards (wrapped lengths)
#   graph     everything in Python: graph, elements, Table 5 tables, ratio (T0, I0), copies, step chains
# FIRST_STAGE skips the earlier stages; with `graph`, DATA=DIR reads an existing extraction from DIR (read-only).
# The October release without a checkout: `graph` reads WORK/roots.txt and WORK/mains.txt (in the data deposit).
# FLT only: MATHLIB_ELEMENTS=<the mathlib_db584cd run's out/elements.tsv> also writes the Mathlib table of Fig. 6.
# Set PYTHON to a Python 3 with numpy and matplotlib.
set -euo pipefail
R=$(cd "$(dirname "$0")/.." && pwd); PY=${PYTHON:-python3}
CORPUS=$1; FIRST=${3:-checkout}
ROW=$(awk -F'\t' -v c="$CORPUS" '$1 == c' "$R/scripts/corpora.tsv")
[ -n "$ROW" ] || { echo "unknown corpus $CORPUS"; exit 1; }
IFS=$'\t' read -r NAME URL COMMIT DIR TC MATHLIB ROOTS SRC PREFIXES ORIGIN FLAGS MAINS CHAIN <<< "$ROW"
WORK=$(mkdir -p "$2" && cd "$2" && pwd)
P=$WORK/src/$DIR; DATA=${DATA:-$WORK/data}; OUT=$WORK/out; mkdir -p "$OUT"
TCDIR=$HOME/.elan/toolchains/leanprover--lean4---$TC
GFLAGS=$(echo " $FLAGS " | sed 's/ --lake-update / /; s/^ *- *$//'); PAIRS=""; [[ $FLAGS == *--flt-pairs* ]] && PAIRS=--flt-pairs
STAGES=" checkout build extract tokens graph "
[[ $STAGES == *" $FIRST "* ]] || { echo "unknown stage $FIRST"; exit 1; }
stage() { [[ ${STAGES%%" $FIRST "*} != *" $1"* ]]; }      # true unless stage $1 comes before FIRST
log() { echo "=== $* $(date -u +%FT%TZ)"; }
lean_path() { local lp="" d; for d in "$P/.lake/build" "$P"/.lake/packages/*/.lake/build; do
                [ -d "$d/lib/lean" ] && lp="$lp:$d/lib/lean" || { [ -d "$d/lib" ] && lp="$lp:$d/lib"; }; done; echo "${lp#:}"; }
roots() { if [ "$ROOTS" = oai_roots ]; then cat "$WORK/roots.txt"; else echo $ROOTS; fi; }

if stage checkout; then
  log checkout
  if [[ $URL == *.part01 ]]; then
    mkdir -p "$WORK/archive" && cd "$WORK/archive"
    for i in $(seq -w 1 14); do curl -sS --fail -L -o part$i "${URL%01}$i"; done
    cat part{01..14} > lean.tar.gz; echo "${COMMIT#sha256:}  lean.tar.gz" | sha256sum -c
    mkdir -p "$WORK/src" && tar -xzf lean.tar.gz -C "$WORK/src"                  # the project is the folder lean/
  else
    [ -d "$WORK/src/.git" ] || git clone -q "$URL" "$WORK/src"
    git -C "$WORK/src" checkout -q "$COMMIT"
  fi
fi
export PATH="$TCDIR/bin:$HOME/.elan/bin:$PATH"
mkdir -p "$DATA"
if [ "$ROOTS" = oai_roots ]; then                       # openai/math: the results and their root modules
  if [ -d "$P" ]; then $PY "$R/pipeline/oai_roots.py" "$P" "$WORK"    # WORK/roots.txt, mains.txt
  else [ -s "$WORK/roots.txt" ] && [ -s "$WORK/mains.txt" ] || { echo "no checkout and no WORK/roots.txt, mains.txt"; exit 1; }; fi
fi

if stage build; then
  log build
  elan toolchain install "leanprover/lean4:$TC"
  cd "$P"; [[ $FLAGS == *--lake-update* ]] && lake update      # openai/math: applies its patches to dependencies
  lake exe cache get || true
  SHADOW=$WORK/shadow-sysroot; mkdir -p "$SHADOW/bin"
  for f in "$TCDIR"/*; do [ "$(basename "$f")" = bin ] || ln -sfn "$f" "$SHADOW/"; done
  for f in "$TCDIR"/bin/*; do ln -sfn "$f" "$SHADOW/bin/"; done
  rm -f "$SHADOW/bin/lean"; cp "$R/extract/lean_no_c.sh" "$SHADOW/bin/lean"
  REAL_LEAN=$TCDIR/bin/lean LEAN_SYSROOT=$SHADOW LAKE_OVERRIDE_LEAN=1 lake build $(roots | sed 's/^/+/; s/ / +/g')
fi

if stage extract; then
  log extract
  X=$WORK/extract; rm -rf "$X"; cp -a "$R/extract" "$X"; echo "leanprover/lean4:$TC" > "$X/lean-toolchain"
  [ "$(echo "$TC" | cut -d. -f2)" -lt 29 ] && $PY "$X/patch_toolchain.py" "$TC" "$X"
  (cd "$X" && lake build flt_extract flt_tokens)
  ulimit -s unlimited
  LEAN_PATH=$(lean_path) "$X/.lake/build/bin/flt_extract" --out "$DATA" --validate 2000 $(roots)
  LEAN_PATH=$(lean_path) lean --run "$X/Ctors.lean" "$DATA/ctors.tsv" $(roots)
fi

if stage tokens; then
  log tokens
  X=$WORK/extract; N=${NSHARDS:-3}; A=()
  case $SRC in
    ALL)  A+=(--src "$P"); for d in "$P"/.lake/packages/*; do A+=(--src "$d"); done; A+=(--src "$TCDIR/src/lean");;
    PKGS) for d in "$P"/.lake/packages/*; do A+=(--src "$d"); done; A+=(--src "$TCDIR/src/lean");;
    *)    A+=(--src "$P/$SRC");;
  esac
  [ "$PREFIXES" = - ] || for p in $PREFIXES; do A+=(--prefix "$p"); done
  ulimit -s unlimited
  for d in "$DATA"/tokens_*of*; do                     # an earlier run's shards must not be read with these
    [[ $(basename "$d") =~ ^tokens_[0-9]+of[0-9]+(\.log)?$ ]] && rm -rf "$d"; done
  PIDS=()
  for ((i = 0; i < N; i++)); do
    LEAN_PATH=$(lean_path) "$X/.lake/build/bin/flt_tokens" --out "$DATA/tokens_${i}of$N" "${A[@]}" --shard $i/$N $(roots) \
      > "$DATA/tokens_${i}of$N.log" 2>&1 &
    PIDS+=($!)
  done
  for p in "${PIDS[@]}"; do wait "$p" || { echo "a token shard failed: see $DATA/tokens_*of$N.log"; exit 1; }; done
fi

log graph
cd "$R/pipeline"
TOK=$(ls -d "$DATA"/tokens_*of* | grep -E '/tokens_[0-9]+of[0-9]+$' | sort -V | sed 's|$|/tokens.tsv|' | paste -sd, -)
$PY graph.py "$DATA" "$OUT/graph_fields.tsv" --fields $GFLAGS
$PY elements.py "$OUT/graph_fields.tsv" "$TOK" "$ORIGIN" "$OUT/elements.tsv" $PAIRS
if [ "$ORIGIN" = mathlib ]; then                       # §3 and the Mathlib rows of Table 5
  $PY "$R/figures/tables.py" "$OUT/graph_fields.tsv" "$OUT/elements.tsv" "$OUT/tables"
  log done; exit 0
fi
MAINS_FILE=$OUT/mains.txt
if [ "$MAINS" = oai_roots ]; then cp "$WORK/mains.txt" "$MAINS_FILE"; else echo "$MAINS" | tr , '\n' > "$MAINS_FILE"; fi
$PY ratio.py "$DATA/edges.tsv" "$OUT/graph_fields.tsv" "$OUT/elements.tsv" "$ORIGIN" "$OUT/ratio_fields.tsv"
log "copies (exact twins merged): Table 5 and Fig. 6"
$PY copies.py "$OUT/graph_fields.tsv" "$DATA/edges.tsv" "$OUT/elements.tsv" "$ORIGIN" "$OUT/copies" --main "$MAINS_FILE" $PAIRS
# a twin has the same references, depth and unwrapped length as its kept twin: keeping one of each is the merge
$PY elements.py "$OUT/graph_fields.tsv" "$TOK" "$ORIGIN" "$OUT/elements_merged.tsv" $PAIRS --keep "$OUT/copies/kept_elements.txt"
$PY "$R/figures/tables.py" "$OUT/graph_fields.tsv" "$OUT/elements_merged.tsv" "$OUT/tables_merged" --origin "$ORIGIN"
$PY ratio.py "$DATA/edges.tsv" "$OUT/graph_fields.tsv" "$OUT/elements_merged.tsv" "$ORIGIN" "$OUT/ratio_merged.tsv"
if [ -n "$PAIRS" ] && [ -n "${MATHLIB_ELEMENTS:-}" ]; then   # Fig. 6, gray: Mathlib theorems in FLT's environment
  $PY ratio.py "$DATA/edges.tsv" "$OUT/graph_fields.tsv" "$MATHLIB_ELEMENTS" mathlib "$OUT/ratio_mathlib.tsv"
fi
if [ "$CHAIN" != - ]; then                               # Figs. 7-8: chains on the graph without copies merged
  NODES=$OUT/graph_fields.tsv; RATIO=$OUT/ratio_fields.tsv; FLT=""
  if [ -n "$PAIRS" ]; then                               # FLT: chains were measured with card and proof file apart
    FLT=--flt; NODES=$OUT/graph_fields_cards.tsv; RATIO=$OUT/ratio_fields_cards.tsv
    $PY graph.py "$DATA" "$NODES" --fields $(echo $GFLAGS | sed 's/--flt-pairs//')
    $PY ratio.py "$DATA/edges.tsv" "$NODES" "$OUT/elements.tsv" "$ORIGIN" "$RATIO"
  fi
  ROOT=${CHAIN%%>*}; CITED=(); [[ $CHAIN == *">"* ]] && CITED=(--cited-by "${CHAIN#*>}" "$OUT/cited_by.tsv")
  $PY chains.py "$NODES" "$DATA/edges.tsv" "$OUT/elements.tsv" "$RATIO" "$ORIGIN" "$ROOT" "$OUT/chain.tsv" $FLT \
    --size-chain "$OUT/size_chain.tsv" ${CITED[@]+"${CITED[@]}"}
fi
log done
