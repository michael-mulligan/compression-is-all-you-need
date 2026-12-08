#!/usr/bin/env python3
"""Adapt the extractor and tokenizer (written for Lean v4.33-v4.36) to an older toolchain, in place.

Usage: patch_toolchain.py VERSION EXTRACT_DIR      e.g. patch_toolchain.py v4.13.0-rc3 extract
Only renamed or changed Lean APIs are touched; the counting rules are the same on every toolchain.
Used for the Mathlib versions of §3: Oct 2024 (v4.13.0-rc3), Oct 2025 (v4.24.0); nothing to do from v4.29 on.
"""
import sys

ver, d = sys.argv[1], sys.argv[2]
minor = int(ver.lstrip("v").split(".")[1])
files = {k: f"{d}/{p}" for k, p in (("tokens", "FltExtract/Tokens.lean"), ("collect", "FltExtract/Collect.lean"),
                                     ("main", "FltExtract/Main.lean"), ("lake", "lakefile.lean"))}
text = {k: open(p).read() for k, p in files.items()}
edits = []                                       # (minor version below which the edit applies, file, old, new)
edits += [(29, "tokens", "String.Pos.Raw", "String.Pos")]
edits += [(24, "tokens", f"(level := {lv}) ", "") for lv in (".server", ".exported", ".private")]
edits += [(14, "tokens", "def fmtMsg (m : Message) : BaseIO String := do", "def fmtMsg (m : Message) : IO String := do"),
          (14, "tokens", "Array.replicate nMods", "mkArray nMods"),
          (14, "tokens", "Array.replicate n false", "mkArray n false"),
          (14, "tokens", "(trustLevel := 1024) (loadExts := true)", "(trustLevel := 1024)"),
          (14, "tokens", "snap? := none, cancelTk? := none }", "snap? := none, cancelTk? := none, tacticCache? := none }"),
          (14, "collect", "stack.back!", "stack[stack.size - 1]!"),
          (14, "main", "(env.getModuleIdxFor? d).map (env.header.moduleNames[·]!)",
           "(env.getModuleIdxFor? d).map (fun i => env.header.moduleNames[i.toNat]!)"),
          (14, "main", "| some idx => toString env.header.moduleNames[idx]!", "| some idx => toString env.header.moduleNames[idx.toNat]!"),
          (14, "lake", "root := `FltExtract.Main\n  supportInterpreter := false", "root := `FltExtract.Main\n  supportInterpreter := true")]
for below, k, old, new in edits:
    if minor < below:
        assert old in text[k], (k, old)
        text[k] = text[k].replace(old, new)
for k, p in files.items():
    open(p, "w").write(text[k])
