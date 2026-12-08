import Lean
open Lean

namespace FltExtract

/-- Reference counts: how many times each constant (or the synthetic `Sort`) occurs in an `Expr` tree. -/
abbrev Counts := Std.HashMap Name Nat

def sortName : Name := Name.mkSimple "Sort"

/-- Paper §3.1 `collectElems`, verbatim apart from the `Std.HashMap` namespace. Counts occurrences in the
    *tree* unfolding of the expression, so shared subterms are counted with multiplicity. -/
partial def collectElems (e : Expr) (acc : Counts := {}) : Counts :=
  match e with
  | .const declName _            => acc.insert declName (acc.getD declName 0 + 1)
  | .app fn arg                  => collectElems arg (collectElems fn acc)
  | .lam _ binderType body _     => collectElems body (collectElems binderType acc)
  | .forallE _ binderType body _ => collectElems body (collectElems binderType acc)
  | .letE _ type value body _    => collectElems body (collectElems value (collectElems type acc))
  | .mdata _ expr                => collectElems expr acc
  | .proj _ _ struct             => collectElems struct acc
  | .sort _                      => acc.insert sortName (acc.getD sortName 0 + 1)
  | _                            => acc

/-- Same as `collectElems` but gives up (returns `none`) after visiting `fuel` tree nodes.
    Used only for validation against the DAG version on large terms. -/
partial def collectElemsFuel (e : Expr) (acc : Counts) (fuel : Nat) : Option (Counts × Nat) :=
  if fuel == 0 then none else
  let fuel := fuel - 1
  match e with
  | .const declName _            => some (acc.insert declName (acc.getD declName 0 + 1), fuel)
  | .app fn arg                  => do let (a, f) ← collectElemsFuel fn acc fuel; collectElemsFuel arg a f
  | .lam _ t b _                 => do let (a, f) ← collectElemsFuel t acc fuel; collectElemsFuel b a f
  | .forallE _ t b _             => do let (a, f) ← collectElemsFuel t acc fuel; collectElemsFuel b a f
  | .letE _ t v b _              => do
      let (a, f) ← collectElemsFuel t acc fuel
      let (a, f) ← collectElemsFuel v a f
      collectElemsFuel b a f
  | .mdata _ expr                => collectElemsFuel expr acc fuel
  | .proj _ _ struct             => collectElemsFuel struct acc fuel
  | .sort _                      => some (acc.insert sortName (acc.getD sortName 0 + 1), fuel)
  | _                            => some (acc, fuel)

/-- The subexpressions that `collectElems` recurses into, in the same order. -/
@[inline] def children : Expr → Array Expr
  | .app fn arg          => #[fn, arg]
  | .lam _ t b _         => #[t, b]
  | .forallE _ t b _     => #[t, b]
  | .letE _ t v b _      => #[t, v, b]
  | .mdata _ e           => #[e]
  | .proj _ _ s          => #[s]
  | _                    => #[]

/-- DAG-aware evaluation of exactly the same quantity as `collectElems`: the multiplicity of a constant in the
    tree unfolding equals the sum, over DAG nodes carrying that constant, of the number of root-to-node paths.
    Runs in time linear in the number of *distinct* (pointer-distinct) subterms instead of the tree size.
    Pointer identity is used only to detect sharing; two structurally equal subterms at different addresses are
    simply processed twice, giving the same totals. -/
unsafe def collectElemsDagImpl (root : Expr) (acc : Counts) : Counts := Id.run do
  -- 1. iterative DFS producing a post-order over pointer-distinct nodes
  let mut post : Array Expr := #[]
  let mut visited : Std.HashSet USize := {}
  let mut stack : Array (Expr × Bool) := #[(root, false)]
  while stack.size > 0 do
    let (e, expanded) := stack.back!
    stack := stack.pop
    if expanded then
      post := post.push e
    else
      let addr := ptrAddrUnsafe e
      if visited.contains addr then continue
      visited := visited.insert addr
      stack := stack.push (e, true)
      for c in children e do
        if !visited.contains (ptrAddrUnsafe c) then
          stack := stack.push (c, false)
  -- 2. path counts in reverse post-order (every node before its children)
  let mut cnt : Std.HashMap USize Nat := ({} : Std.HashMap USize Nat).insert (ptrAddrUnsafe root) 1
  let mut acc := acc
  let mut i := post.size
  while i > 0 do
    i := i - 1
    let e := post[i]!
    let c := cnt.getD (ptrAddrUnsafe e) 0
    match e with
    | .const n _ => acc := acc.insert n (acc.getD n 0 + c)
    | .sort _    => acc := acc.insert sortName (acc.getD sortName 0 + c)
    | _ =>
      for ch in children e do
        let a := ptrAddrUnsafe ch
        cnt := cnt.insert a (cnt.getD a 0 + c)
  return acc

instance : Nonempty Counts := ⟨{}⟩

@[implemented_by collectElemsDagImpl]
opaque collectElemsDagAcc (root : Expr) (acc : Counts) : Counts

def collectElemsDag (root : Expr) (acc : Counts := {}) : Counts := collectElemsDagAcc root acc

/-- Number of nodes in the tree unfolding (for diagnostics); capped at `cap`. -/
partial def treeSize (e : Expr) (cap : Nat) (n : Nat := 0) : Nat :=
  if n ≥ cap then n else
  match e with
  | .app f a          => treeSize a cap (treeSize f cap (n+1))
  | .lam _ t b _      => treeSize b cap (treeSize t cap (n+1))
  | .forallE _ t b _  => treeSize b cap (treeSize t cap (n+1))
  | .letE _ t v b _   => treeSize b cap (treeSize v cap (treeSize t cap (n+1)))
  | .mdata _ x        => treeSize x cap (n+1)
  | .proj _ _ s       => treeSize s cap (n+1)
  | _                 => n+1

def countsEq (a b : Counts) : Bool :=
  a.size == b.size && a.fold (fun ok k v => ok && b.getD k 0 == v) true

def countsToSortedList (c : Counts) : List (Name × Nat) :=
  c.toList.toArray.qsort (fun x y => Name.quickCmp x.1 y.1 == .lt) |>.toList

end FltExtract
