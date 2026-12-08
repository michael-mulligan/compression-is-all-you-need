#!/usr/bin/env bash
# Stand-in for `lean` during the large builds (FLT, Alpöge's release, the October release): Lake asks every compile
# for C code (-c FILE), which the analysis never uses and which would need ~220 GB of disk for FLT. This wrapper
# drops "-c FILE" (leaving an empty FILE so Lake is satisfied) and deletes the "--setup FILE" JSON Lake writes for
# each compile once lean has read it. Install by scripts/run_corpus.sh as <shadow sysroot>/bin/lean, with
# REAL_LEAN set to the toolchain's lean; Lake then runs it via LEAN_SYSROOT=<shadow sysroot> LAKE_OVERRIDE_LEAN=1.
args=(); cfile=""; setup=""
while [ $# -gt 0 ]; do
  if [ "$1" = "-c" ]; then cfile="$2"; shift 2; continue; fi
  if [ "$1" = "--setup" ]; then setup="$2"; fi
  args+=("$1"); shift
done
if [ -n "$cfile" ]; then mkdir -p "$(dirname "$cfile")"; : > "$cfile"; fi
"$REAL_LEAN" "${args[@]}" &
pid=$!
trap "kill -TERM $pid 2>/dev/null" TERM INT HUP
wait $pid; rc=$?
if [ -n "$setup" ]; then rm -f "$setup"; fi
exit $rc
