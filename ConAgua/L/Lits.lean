module

public import Lean
public meta import Lean
public meta import ConAgua.L.NameTree
public import ConAgua.L.Tab

@[expose] public section

/-!
# Kernel-checked literals of computed values

Values computed by compiled code and written back as terms, with the equation checked by the kernel
once: `tab_lit% t` (a `Tab`), `bytes_lit% l` (a byte list), `nrt_lit name : p` (`Prog.nrt p`). The
helpers (`ntreeToExpr`, `thm`, `listElems`, `progElem`, `memProof`) are shared with the per-function
kernel checks (`L/WriteSetSplit.lean`'s `names_tree`/`prog_all`, the inliner's `inl_round`, the
compiler's `prog_wf` and `asm_lit`).
-/

namespace L

open Lean Elab Command Meta
open Lean.Elab.Term (TermElab elabTermEnsuringType synthesizeSyntheticMVarsNoPostponing)


meta def ntreeToExpr : NTree → Lean.Expr
  | .leaf => mkConst ``NTree.leaf
  | .node l k v r => mkApp4 (mkConst ``NTree.node) (ntreeToExpr l) (mkNatLit k) (mkNatLit v) (ntreeToExpr r)

/-- A byte list as `List.flatten [c₀, c₁, …]` of list literals of at most 256 bytes (a long list
literal is a term of linear depth, which the kernel and the compiler reject); above 512 chunks, a
balanced `++` of such. The kernel walks it about three times faster than a balanced `++` tree of
64-byte chunks (each element passes one `flatten`, not ~10 `++`s): `romIdx` of the prelude's
15 700 bytes in the checker's ROM 5 s -> 2 s, of the pin data 14 s -> 5 s. -/
meta partial def bytesToExpr (bs : Array UInt8) : Lean.Expr :=
  let ty := mkApp (mkConst ``List [0]) (mkConst ``UInt8)
  let k := 256
  let n := (bs.size + k - 1) / k
  if n ≤ 512 then
    let chunks := (List.range n).map fun i => toExpr (bs.extract (i * k) ((i + 1) * k)).toList
    mkApp2 (mkConst ``List.flatten [0]) (mkConst ``UInt8)
      (chunks.foldr (fun c acc => mkApp3 (mkConst ``List.cons [0]) ty c acc) (mkApp (mkConst ``List.nil [0]) ty))
  else
    let h := (n + 1) / 2 * k
    mkApp6 (mkConst ``HAppend.hAppend [0, 0, 0]) ty ty ty
      (mkApp2 (mkConst ``instHAppendOfAppend [0]) ty (mkApp (mkConst ``List.instAppend [0]) (mkConst ``UInt8)))
      (bytesToExpr (bs.extract 0 h)) (bytesToExpr (bs.extract h bs.size))

/-- A list of number pairs as a term. -/
meta def natPairsToExpr (l : List (Nat × Nat)) : Lean.Expr :=
  let ty := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) (mkConst ``Nat)
  l.foldr (fun (a, b) acc => mkApp3 (mkConst ``List.cons [0]) ty
    (mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Nat) (mkConst ``Nat) (mkNatLit a) (mkNatLit b)) acc)
    (mkApp (mkConst ``List.nil [0]) ty)

/-- `Tab.tbl` as a term. -/
meta def tblToExpr : Option (Nat × Nat) → Lean.Expr
  | none => mkApp (mkConst ``Option.none [0]) (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) (mkConst ``Nat))
  | some (a, c) => mkApp2 (mkConst ``Option.some [0]) (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) (mkConst ``Nat))
      (mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Nat) (mkConst ``Nat) (mkNatLit a) (mkNatLit c))

/-- A list of arrays (`Tab.arrAt`) as a term. -/
meta def arrsToExpr (l : List TieredArray) : Lean.Expr :=
  let ty := mkConst ``TieredArray
  l.foldr (fun s acc => mkApp3 (mkConst ``List.cons [0]) ty
    (mkApp2 (mkConst ``TieredArray.mk) (mkNatLit s.arr) (toExpr s.hi)) acc)
    (mkApp (mkConst ``List.nil [0]) ty)

meta def tabToExpr (t : Tab) : Lean.Expr :=
  mkAppN (mkConst ``Tab.mk) #[mkNatLit t.nb, mkNatLit t.nw, arrsToExpr t.arrAt, ntreeToExpr t.lmap,
    mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true), bytesToExpr t.rom.toArray, mkNatLit t.nres,
    mkNatLit t.ng, natPairsToExpr t.mins, tblToExpr t.tbl, mkNatLit t.rom.length,
    mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit t.rom.length)]

meta unsafe def evalNats (e : Lean.Expr) : MetaM (List Nat) :=
  evalExpr (List Nat) (mkApp (mkConst ``List [0]) (mkConst ``Nat)) e

/-- How many byte strings each function of `p` reads. -/
def progRomCounts (p : Prog) : List Nat := p.map fun x => (Stmt.roms x.2.body).length

meta unsafe def evalTab (e : Lean.Expr) : MetaM Tab := evalExpr Tab (mkConst ``Tab) e
meta unsafe def evalTree (e : Lean.Expr) : MetaM (Option NTree) :=
  evalExpr (Option NTree) (mkApp (mkConst ``Option [0]) (mkConst ``NTree)) e

/-- `tab_lit% e`: the table `e`, evaluated (by compiled code) and inserted as a literal. -/
syntax (name := tabLit) "tab_lit% " term:max : term

@[term_elab tabLit] meta unsafe def elabTabLit : TermElab := fun stx _ => do
  let `(tab_lit% $t) := stx | throwUnsupportedSyntax
  -- evaluating a large program's table recurses deeper than the default limit
  withTheReader Core.Context (fun c => { c with maxRecDepth := max c.maxRecDepth 100000 }) do
    let e ← elabTermEnsuringType t (mkConst ``Tab)
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    return tabToExpr (← evalTab e)

/-- `bytes_lit% e`: the byte list `e`, evaluated (by compiled code) and inserted as a literal
(`bytesToExpr`), for constant data the kernel would otherwise compute from its definition. -/
syntax (name := bytesLit) "bytes_lit% " term:max : term

@[term_elab bytesLit] meta unsafe def elabBytesLit : TermElab := fun stx _ => do
  let `(bytes_lit% $t) := stx | throwUnsupportedSyntax
  let ty := mkApp (mkConst ``List [0]) (mkConst ``UInt8)
  let e ← elabTermEnsuringType t ty
  synthesizeSyntheticMVarsNoPostponing
  let bs ← evalExpr (List UInt8) ty (← instantiateMVars e)
  return bytesToExpr bs.toArray

/-- A theorem declaration. -/
meta def thm (n : Name) (ty v : Lean.Expr) (_ : List Name) : Declaration :=
  .thmDecl { name := n, levelParams := [], type := ty, value := v }

meta unsafe def evalNTree (e : Lean.Expr) : MetaM NTree := evalExpr NTree (mkConst ``NTree) e

/-- `nrt_lit name : p` declares `name : NTree`, the literal of `Prog.nrt p` (the result counts of
`p`'s functions, evaluated by compiled code), and `name_eq : Prog.nrt p = name`, checked by the
kernel (once; the per-function checks of `asm_lit` then read the literal). -/
syntax (name := nrtLit) "nrt_lit " ident " : " term:max : command

@[command_elab nrtLit] meta unsafe def elabNrtLit : CommandElab := fun stx => do
  let `(nrt_lit $n:ident : $progS) := stx | throwUnsupportedSyntax
  let name := (← getCurrNamespace) ++ n.getId
  liftTermElabM <| withTheReader Core.Context (fun c => { c with maxRecDepth := max c.maxRecDepth 100000 }) do
    let pE ← elabTermEnsuringType progS (mkConst ``Prog)
    synthesizeSyntheticMVarsNoPostponing
    let pE ← instantiateMVars pE
    let lhs := mkApp (mkConst ``Prog.nrt) pE
    let t ← evalNTree lhs
    let treeTy := mkConst ``NTree
    withExporting <| addAndCompile (.defnDecl (mkDefinitionValEx name [] treeTy (ntreeToExpr t) .abbrev .safe []))
    addDecl (thm (name.appendAfter "_eq") (mkApp3 (mkConst ``Eq [1]) treeTy lhs (mkConst name))
      (mkApp2 (mkConst ``Eq.refl [1]) treeTy lhs) [])

/-- The elements of a list expression, by `whnf`. -/
meta partial def listElems (e : Lean.Expr) (acc : Array Lean.Expr := #[]) : MetaM (Array Lean.Expr) := do
  let e ← whnfD e
  if e.isAppOfArity ``List.cons 3 then listElems e.appArg! (acc.push e.appFn!.appArg!)
  else if e.isAppOfArity ``List.nil 1 then return acc
  else throwError "not a list literal (after whnf): {e}"

/-- The element `x` of a program literal: its name (a string literal) and its pair. -/
meta def progElem (i : Nat) (x : Lean.Expr) : MetaM (String × Lean.Expr × Lean.Expr) := do
  let x ← whnfD x
  unless x.isAppOfArity ``Prod.mk 4 do throwError "element {i} of the program is not a pair: {x}"
  let fE := x.appFn!.appArg!
  let .lit (.strVal f) ← whnfD fE | throwError "the name of element {i} of the program is not a literal: {fE}"
  return (f, fE, x.appArg!)

theorem map_cons_of {α β : Type} {f : α → β} {a : α} {b : β} {l : List α} {r : List β}
    (h : f a = b) (hr : l.map f = r) : (a :: l).map f = b :: r := by
  simp [h, hr]
meta register_option progWfChunk : Nat := {
  defValue := 32
  descr := "prog_wf, prog_all: functions per kernel check"
}

/-- A proof of `xs[k] ∈ [xs[0], …]` (`List.Mem.tail` `k` times, then `List.Mem.head`). -/
meta def memProof (α : Lean.Expr) (xs : Array Lean.Expr) (k : Nat) : Lean.Expr := Id.run do
  -- the tails `xs[i:]`, sharing their common parts
  let mut tails : Array Lean.Expr := #[mkApp (mkConst ``List.nil [0]) α]
  for i in (List.range xs.size).reverse do
    tails := tails.push (mkApp3 (mkConst ``List.cons [0]) α xs[i]! tails.back!)
  let tail (i : Nat) := tails[xs.size - i]!
  let mut h := mkApp3 (mkConst ``List.Mem.head [0]) α xs[k]! (tail (k + 1))
  for i in (List.range k).reverse do
    h := mkApp5 (mkConst ``List.Mem.tail [0]) α xs[k]! xs[i]! (tail (i + 1)) h
  return h

/-- `name.tree` and `name.tree_eq : progTree p = some name.tree` (the name tree as a literal,
evaluated by compiled code; the kernel check reads the names only). -/
meta unsafe def declProgTree (name : Name) (pE : Lean.Expr) : MetaM Unit := do
  let some tree ← evalTree (mkApp (mkConst ``progTree) pE)
    | throwError "prog_wf: two functions have the same name"
  let treeN := name ++ `tree
  let treeTy := mkConst ``NTree
  withExporting <| addAndCompile (.defnDecl (mkDefinitionValEx treeN [] treeTy (ntreeToExpr tree) .abbrev .safe []))
  let someTree := mkApp2 (mkConst ``Option.some [0]) treeTy (mkConst treeN)
  let optTy := mkApp (mkConst ``Option [0]) treeTy
  addDecl ((thm (name ++ `tree_eq)
    (mkApp3 (mkConst ``Eq [1]) optTy (mkApp (mkConst ``progTree) pE) someTree)
    (mkApp2 (mkConst ``Eq.refl [1]) optTy someTree) []))

/-- `prog_tree name : p`: `name.tree` and `name.tree_eq` of `prog_wf name` (`declProgTree`), in
a module of their own: they read the names only, not the table. -/
syntax (name := progTreeCmd) "prog_tree " ident " : " term:max : command

@[command_elab progTreeCmd] meta unsafe def elabProgTree : CommandElab := fun stx => do
  let `(prog_tree $n:ident : $progS) := stx | throwUnsupportedSyntax
  let name := (← getCurrNamespace) ++ n.getId
  liftTermElabM <| withTheReader Core.Context (fun c => { c with maxRecDepth := max c.maxRecDepth 100000 }) do
    let pE ← instantiateMVars (← elabTermEnsuringType progS (mkConst ``Prog))
    synthesizeSyntheticMVarsNoPostponing
    declProgTree name (← instantiateMVars pE)

end L
