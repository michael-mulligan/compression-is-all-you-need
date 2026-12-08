import Lean
import FltExtract.Collect
open Lean FltExtract

/-!
# flt_extract

Loads an environment (`importModules` on the given root modules, non-`module` root so every constant,
including `.olean.private` data of module-system files, is loaded) and writes the paper §3.1 dependency
graph: one node per constant plus the synthetic `Sort`, weighted edges from each constant to everything its
type ("signature") and value ("body") reference, counted with multiplicity by `collectElems`.

Usage (with `LEAN_PATH` set to the target workspace's build, e.g. via `lake env`):

  flt_extract [--out DIR] [--validate N] [--budget B] [--decl NAME]... MODULE...

  --out DIR       write nodes.tsv / edges.tsv / modules.tsv / stats.txt to DIR (default: out)
  --validate N    also check the paper's tree-walking `collectElems` against the DAG count on N constants
  --budget B      tree-node budget for the tree walk during validation (default 20,000,000)
  --decl NAME     print the signature/body counts for NAME and exit (repeatable; the `simple_lemma` test)

Counts are taken over the DAG of the expression (`collectElemsDag`), with the same multiplicities as the tree walk.
Bodies of theorems, definitions and `opaque` constants are all included.

Output formats (tab separated):
  nodes.tsv   id  name  kind  module  hasValue  numLevelParams  mutualSize  flags
              kind ∈ axiom def thm opaque quot induct ctor rec sort external
              module = module name, or `-` (synthetic / not from an imported module)
              flags = comma list of: internal, internalDetail, private, unsafe, partial, auxLemma, external
  edges.tsv   id  sigEdges  bodyEdges      where each edge list is space-separated `targetId:weight`
  modules.tsv idx  moduleName
-/

structure Opts where
  out : String := "out"
  validate : Nat := 0
  budget : Nat := 20000000
  decls : Array Name := #[]
  modules : Array Name := #[]

def parseName (s : String) : Name :=
  (Syntax.decodeNameLit ("`" ++ s)).getD (String.toName s)

partial def parseArgs : List String → Opts → Except String Opts
  | [], o => .ok o
  | "--out" :: d :: rest, o => parseArgs rest { o with out := d }
  | "--validate" :: n :: rest, o => parseArgs rest { o with validate := n.toNat! }
  | "--budget" :: n :: rest, o => parseArgs rest { o with budget := n.toNat! }
  | "--decl" :: n :: rest, o => parseArgs rest { o with decls := o.decls.push (parseName n) }
  | s :: rest, o =>
    if s.startsWith "--" then .error s!"unknown option {s}"
    else parseArgs rest { o with modules := o.modules.push (parseName s) }

def kindOf : ConstantInfo → String
  | .axiomInfo _  => "axiom"
  | .defnInfo _   => "def"
  | .thmInfo _    => "thm"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _   => "quot"
  | .inductInfo _ => "induct"
  | .ctorInfo _   => "ctor"
  | .recInfo _    => "rec"

/-- Body expression. Theorem and opaque bodies are always taken (in Lean ≥ 4.3x `ConstantInfo.value?` hides them
    unless `allowOpaque := true`; the Oct 2025 toolchain returned them by default). -/
def bodyOf (ci : ConstantInfo) : Option Expr :=
  match ci with
  | .defnInfo v   => some v.value
  | .thmInfo v    => some v.value
  | .opaqueInfo v => some v.value
  | _             => none

def mutualSize : ConstantInfo → Nat
  | .defnInfo v   => v.all.length
  | .thmInfo v    => v.all.length
  | .opaqueInfo v => v.all.length
  | .inductInfo v => v.all.length
  | _             => 1

def flagsOf (ci : ConstantInfo) : List String := Id.run do
  let n := ci.name
  let mut fs : List String := []
  if n.isInternal then fs := fs ++ ["internal"]
  if n.isInternalDetail then fs := fs ++ ["internalDetail"]
  if isPrivateName n then fs := fs ++ ["private"]
  match ci with
  | .defnInfo v =>
    if v.safety == .unsafe then fs := fs ++ ["unsafe"]
    if v.safety == .partial then fs := fs ++ ["partial"]
  | .opaqueInfo v => if v.isUnsafe then fs := fs ++ ["unsafe"]
  | .inductInfo v => if v.isUnsafe then fs := fs ++ ["unsafe"]
  | .ctorInfo v => if v.isUnsafe then fs := fs ++ ["unsafe"]
  | .recInfo v => if v.isUnsafe then fs := fs ++ ["unsafe"]
  | _ => pure ()
  if n.anyS (fun c => c.startsWith "_auxLemma") then fs := fs ++ ["auxLemma"]
  return fs

def fmtCounts (c : Counts) : String :=
  " ".intercalate <| (countsToSortedList c).map fun (n, w) => s!"{n}:{w}"

def main (args : List String) : IO UInt32 := do
  let o ← match parseArgs args {} with
    | .ok o => pure o
    | .error e => IO.eprintln e; return 1
  if o.modules.isEmpty then IO.eprintln "no root modules given"; return 1
  initSearchPath (← findSysroot)
  let t0 ← IO.monoMsNow
  IO.println s!"importing {o.modules} ..."
  let env ← importModules (o.modules.map fun m => { module := m }) {} (trustLevel := 1024)
  let t1 ← IO.monoMsNow
  let nConsts := env.constants.fold (fun k _ _ => k + 1) 0
  IO.println s!"imported: {env.header.moduleNames.size} modules, {nConsts} constants, {(t1 - t0)/1000} s"

  -- single-declaration mode
  if !o.decls.isEmpty then
    for d in o.decls do
      match env.find? d with
      | none => IO.println s!"{d}: NOT FOUND"
      | some ci =>
        let sig := collectElemsDag ci.type
        let body := (bodyOf ci).map collectElemsDag
        IO.println s!"{d} kind={kindOf ci} module={(env.getModuleIdxFor? d).map (env.header.moduleNames[·]!)}"
        IO.println s!"  sig : {fmtCounts sig}"
        IO.println s!"  body: {body.map fmtCounts |>.getD "-"}"
        let tot := body.getD {} |>.fold (fun acc k v => acc.insert k (acc.getD k 0 + v)) sig
        IO.println s!"  total: {fmtCounts tot}"
        IO.println s!"  treeSize(type)={treeSize ci.type 100000000} treeSize(body)={(bodyOf ci).map (treeSize · 100000000)}"
    return 0

  -- deterministic node numbering: sort names
  let names : Array Name := env.constants.fold (fun a n _ => a.push n) #[]
  let names := names.qsort (fun a b => Name.quickCmp a b == .lt)
  let mut ids : Std.HashMap Name Nat := {}
  ids := ids.insert sortName 0
  for h : i in [0:names.size] do
    ids := ids.insert names[i] (i + 1)
  let nNodes := names.size + 1
  IO.println s!"nodes: {nNodes} (incl. Sort)"

  IO.FS.createDirAll o.out
  let hNodes ← IO.FS.Handle.mk (o.out ++ "/nodes.tsv") .write
  let hEdges ← IO.FS.Handle.mk (o.out ++ "/edges.tsv") .write
  let hMods  ← IO.FS.Handle.mk (o.out ++ "/modules.tsv") .write
  hNodes.putStrLn "id\tname\tkind\tmodule\thasValue\tnumLevelParams\tmutualSize\tflags"
  hEdges.putStrLn "id\tsigEdges\tbodyEdges"
  for h : i in [0:env.header.moduleNames.size] do
    hMods.putStrLn s!"{i}\t{env.header.moduleNames[i]}"
  hMods.flush
  hNodes.putStrLn s!"0\tSort\tsort\t-\t0\t0\t1\t"

  -- external references (constants referenced but absent from env.constants); should stay empty
  let mut external : Std.HashMap Name Nat := {}
  let mut nextId := nNodes
  let mut totalSigW : Nat := 0
  let mut totalBodyW : Nat := 0
  let mut nEdges : Nat := 0
  let mut nWithBody : Nat := 0
  -- validation bookkeeping
  let step := if o.validate == 0 then 0 else max 1 (names.size / o.validate)
  let mut vChecked := 0; let mut vMismatch := 0; let mut vBudget := 0
  let tStart ← IO.monoMsNow
  for h : i in [0:names.size] do
    let n := names[i]
    let some ci := env.find? n | throw <| IO.userError s!"constant vanished: {n}"
    let sig := collectElemsDag ci.type
    let body? := (bodyOf ci).map collectElemsDag
    -- validation against the paper's recursive traversal
    if step > 0 && i % step == 0 && vChecked < o.validate then
      vChecked := vChecked + 1
      -- returns 0 = agree, 1 = mismatch, 2 = naive traversal exceeded the node budget
      let check (e : Expr) (dag : Counts) (verbose : Bool) : IO Nat := do
        match collectElemsFuel e {} o.budget with
        | none => return 2
        | some (naive, _) =>
          if countsEq naive dag then return 0
          if verbose then IO.eprintln s!"MISMATCH {n}\n  naive: {fmtCounts naive}\n  dag:   {fmtCounts dag}"
          return 1
      let r ← check ci.type sig (vMismatch < 5)
      if r == 1 then vMismatch := vMismatch + 1
      if r == 2 then vBudget := vBudget + 1
      if let some b := bodyOf ci then
        let r ← check b body?.get! (vMismatch < 5)
        if r == 1 then vMismatch := vMismatch + 1
        if r == 2 then vBudget := vBudget + 1
    -- serialise edges
    let mut idsNow := ids
    let enc (c : Counts) : StateT (Std.HashMap Name Nat × Std.HashMap Name Nat × Nat) Id String := do
      let mut parts : Array String := #[]
      for (k, w) in countsToSortedList c do
        let (ids, ext, next) ← get
        let tid ← match ids[k]? with
          | some t => pure t
          | none =>
            match ext[k]? with
            | some t => pure t
            | none => set (ids, ext.insert k next, next + 1); pure next
        parts := parts.push s!"{tid}:{w}"
      return " ".intercalate parts.toList
    let (sigStr, (_, ext1, next1)) := (enc sig).run (idsNow, external, nextId)
    let (bodyStr, (_, ext2, next2)) := match body? with
      | some b => (enc b).run (idsNow, ext1, next1)
      | none => ("", (idsNow, ext1, next1))
    external := ext2; nextId := next2
    totalSigW := totalSigW + sig.fold (fun a _ w => a + w) 0
    if let some b := body? then
      nWithBody := nWithBody + 1
      totalBodyW := totalBodyW + b.fold (fun a _ w => a + w) 0
      nEdges := nEdges + b.size
    nEdges := nEdges + sig.size
    let modStr := match env.getModuleIdxFor? n with
      | some idx => toString env.header.moduleNames[idx]!
      | none => "-"
    hNodes.putStrLn s!"{i+1}\t{n}\t{kindOf ci}\t{modStr}\t{if body?.isSome then 1 else 0}\t{ci.levelParams.length}\t{mutualSize ci}\t{",".intercalate (flagsOf ci)}"
    hEdges.putStrLn s!"{i+1}\t{sigStr}\t{bodyStr}"
    if (i + 1) % 50000 == 0 then
      let t ← IO.monoMsNow
      IO.println s!"  {i+1}/{names.size} constants, {(t - tStart)/1000} s"
  -- external nodes, if any
  for (k, tid) in external.toList do
    hNodes.putStrLn s!"{tid}\t{k}\texternal\t-\t0\t0\t1\texternal"
  hNodes.flush; hEdges.flush
  let tEnd ← IO.monoMsNow
  let stats := s!"modules\t{env.header.moduleNames.size}\nconstants\t{names.size}\nnodes_incl_sort\t{nNodes}\nexternal_refs\t{external.size}\nwith_body\t{nWithBody}\nedge_entries\t{nEdges}\ntotal_sig_weight\t{totalSigW}\ntotal_body_weight\t{totalBodyW}\nimport_s\t{(t1 - t0)/1000}\nextract_s\t{(tEnd - tStart)/1000}\nvalidate_checked\t{vChecked}\nvalidate_mismatch\t{vMismatch}\nvalidate_budget_exceeded\t{vBudget}\n"
  IO.FS.writeFile (o.out ++ "/stats.txt") stats
  IO.print stats
  if vMismatch > 0 then IO.eprintln "VALIDATION FAILED: tree walk != DAG count"; return 2
  return 0
