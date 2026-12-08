import Lean
open Lean

/-!
# sort_result — which constants are type formers or predicates (paper §3.7)

Writes one row per constant of the environment: the node id the extractor (`FltExtract/Main.lean`) gives it
(names sorted by `Name.quickCmp`, `Sort` = 0, then 1, 2, …), its name, and whether its type ends in a universe
after its leading binders (`Sort u`, `Type u`, `Prop`): structures, classes, inductive types, type synonyms such as
`Set`, and predicates such as `Function.Injective`, but not functions, instances or theorems. This is the
"definition-like elements whose resulting type is `Sort`" of the paper's §3.7.

Usage (LEAN_PATH as for flt_extract): lean --run SortResult.lean OUT_TSV ROOT_MODULE...
-/

/-- Does the type end in a universe after its leading Π-binders? -/
partial def endsInSort : Expr → Bool
  | .forallE _ _ b _ => endsInSort b
  | .mdata _ e => endsInSort e
  | .sort _ => true
  | _ => false

def main (args : List String) : IO UInt32 := do
  let out :: mods@(_ :: _) := args | IO.eprintln "usage: OUT_TSV ROOT_MODULE..."; return 1
  initSearchPath (← findSysroot)
  let env ← importModules (mods.toArray.map fun m => { module := m.toName }) {} (trustLevel := 1024)
  let names : Array Name := env.constants.fold (fun a n _ => a.push n) #[]
  let names := names.qsort (fun a b => Name.quickCmp a b == .lt)
  let h ← IO.FS.Handle.mk out .write
  h.putStrLn "id\tname\tsort_result"
  let mut k := 0
  for hi : i in [0:names.size] do
    let n := names[i]
    let some ci := env.find? n | continue
    let s := endsInSort ci.type
    if s then k := k + 1
    h.putStrLn s!"{i + 1}\t{n}\t{if s then 1 else 0}"
  IO.println s!"constants: {names.size}, ending in a universe: {k}"
  return 0
