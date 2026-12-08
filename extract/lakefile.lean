import Lake
open Lake DSL

/-- Dependency-graph extractor (`flt_extract`, paper §3.1) and tokenizer (`flt_tokens`, §3.2).
    Depends only on the toolchain's `Lean`; the target environment (Mathlib, FLT, ...) is loaded at run time via
    `importModules`, with `LEAN_PATH` pointing at the target workspace's build. Build with the target's toolchain. -/
package flt_extract where
  leanOptions := #[⟨`autoImplicit, false⟩]

lean_lib FltExtract where
  globs := #[.submodules `FltExtract]

@[default_target]
lean_exe flt_extract where
  root := `FltExtract.Main
  supportInterpreter := false

lean_exe flt_tokens where
  root := `FltExtract.Tokens
  supportInterpreter := true
