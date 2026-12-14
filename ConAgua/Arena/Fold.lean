module

meta import ConAgua.L.Semantics
meta import ConAgua.Arena.Store
public import ConAgua.Arena.FoldL
import all ConAgua.Arena.FoldL
public import ConAgua.Arena.Lift
public import ConAgua.Arena.ExprViewOk
import ConAgua.Census.Attr
import ConAgua.Arena.GrindAttr
import ConAgua.L.GrindAttr
import ConAgua.L.ModelGen
import Std.Tactic.BVDecide.Normalize.BitVec
import Std.Tactic.BVDecide.Normalize.Prop
import Std.WP.Triple.SpecLemmas

@[expose] public section

/-!
# The ι hypotheses' prefix fold: the generated models (con-leche task #670)

The models of `FoldL.lean`'s functions, generated from the L text by `l_model`
(`L/ModelGen.lean`):

* `pnbW` (read-only) and its loop `pnbW.loop1`: `prefix_node_b(r, us, m, k, e)`, the spine walk
  (`expr_view_ok` through its model `evoW`);
* `foldW`, `foldAppW`, …: `fold_go` and its arms, `liftW`'s shape (`Lift.lean`) with
  `prefix_node_b` through `pnbW` in the `app` arm;
* `foldEntryW`: `fold_entry`, the walk between two `lf_clear`s.

The refinement proofs are in `FoldRefine.lean`.
-/

set_option experimental.vcgen true

open Std.WP
open scoped Lean.Order

namespace L.Arena

/-- **`prefix_node_b` is its model `pnbW`** (generated; read-only). -/
l_model prefixNodeB_spec (p : Prog) (hp : FoldProg p)
  fns [(hp.get "prefix_node_b") ↦ pnbW ro]
  specs [exprViewOk_specN p (hp.get "expr_view_ok") n]
  grind [arena_grind] fold [tierW, idxW]
  extra [evalE_tld, tld, evalE_cnt, tcntM, evalE_tierE, evalE_idxE, evalE_idxAE, evalE_idxGE, evalE_tagE]
  finish [tierW, idxW]

/-- **`fold_go` and its arms are their models** `foldW`, `foldAppW`, …, at every fuel. -/
l_model foldGo_spec (p : Prog) (hp : FoldProg p)
  fns [(hp.get "fold_go") ↦ foldW, (hp.get "fold_app") ↦ foldAppW, (hp.get "fold_lam") ↦ foldLamW,
    (hp.get "fold_forall") ↦ foldForallW, (hp.get "fold_let") ↦ foldLetW,
    (hp.get "fold_proj") ↦ foldProjW]
  specs [derBv_spec p (hp.get "der_bv") n, internBVar_spec p (hp.get "bvar_find") (hp.get "bvar_push") (hp.get "intern_bvar") n,
    memoFindG_spec lfSch p _ (hp.get "lf_find") n, memoPutG_spec lfSch p _ (hp.get "lf_put") n,
    prefixNodeB_spec p hp n,
    mkApp_spec p (hp.get "der_b") (hp.get "app_find") (hp.get "app_push") (hp.get "intern_app") (hp.get "mk_app") n,
    mkLam_spec p (hp.get "der_b") (hp.get "lam_find") (hp.get "lam_push") (hp.get "intern_lam") (hp.get "mk_lam") n,
    mkForall_spec p (hp.get "der_b") (hp.get "forall_find") (hp.get "forall_push") (hp.get "intern_forall") (hp.get "mk_forall") n,
    mkLet_spec p (hp.get "der_b") (hp.get "letE_find") (hp.get "letE_push") (hp.get "intern_letE") (hp.get "mk_let") n,
    mkProj_spec p (hp.get "der_b") (hp.get "proj_find") (hp.get "proj_push") (hp.get "intern_proj") (hp.get "mk_proj") n]
  grind [arena_grind] fold [tierW, idxW]
  extra [evalE_tld, tld, evalE_cnt, tcntM, evalE_tierE, evalE_idxE, evalE_idxAE, evalE_idxGE, evalE_tagE]
  heartbeats 1000000

/-- **`fold_entry` is its model `foldEntryW`** (generated). -/
l_model foldEntry_spec (p : Prog) (hp : FoldProg p)
  fns [(hp.get "fold_entry") ↦ foldEntryW]
  specs [memoClearG_spec lfSch p _ (hp.get "lf_clear") n, (foldGo_spec p hp n).1]
  grind [arena_grind]

end L.Arena
