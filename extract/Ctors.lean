/-
Every inductive type's constructors, so that `pipeline/graph.py --fields` links each structure, class or inductive
type to its constructors (paper §3.1). Guessing the type from the constructor's name would fail for `private mk ::`
constructors (`_private.<module>.0.ModuleCat.mk`) and hygienic names.

Usage (LEAN_PATH set as for the extraction): lean --run Ctors.lean OUT.tsv ROOT_MODULE ...
Writes OUT.tsv with columns induct, ctor (names printed as the extractor prints them, `toString`).
-/
import Lean
open Lean

def main (args : List String) : IO UInt32 := do
  match args with
  | out :: mods@(_ :: _) =>
    initSearchPath (← findSysroot)
    let env ← importModules (mods.toArray.map fun m => { module := m.toName }) {} (trustLevel := 1024)
    let lines := env.constants.fold (init := #[]) fun acc n ci =>
      match ci with
      | .inductInfo v => v.ctors.foldl (fun a c => a.push s!"{n}\t{c}") acc
      | _ => acc
    IO.FS.writeFile out ("induct\tctor\n" ++ "\n".intercalate lines.toList ++ "\n")
    IO.println s!"{env.header.moduleNames.size} modules; {lines.size} constructors written to {out}"
    return 0
  | _ => IO.eprintln "usage: lean --run Ctors.lean OUT.tsv ROOT_MODULE ..."; return 1
