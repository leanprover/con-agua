module

meta import ConAgua.L.Semantics
import ConAgua.Census.Attr
public import ConAgua.Arena.LevelNormGo
public import ConAgua.Arena.LevelZero
public import ConAgua.Arena.LevelNz
import ConAgua.Arena.GrindAttr
import ConAgua.Arena.LevelGrindAttr
import ConAgua.L.GrindAttr
import ConAgua.L.ModelGen
import ConAgua.L.VcSubst
import Std.Tactic.BVDecide.Normalize.BitVec
import Std.Tactic.BVDecide.Normalize.Prop
import Std.WP.Tactic
import Std.WP.Triple.SpecLemmas

@[expose] public section

/-!
# `leq`, `isEquiv`, `isEquivList`: the entries of the level comparison

con-leche's `Level.leq` (`l == r || flatLe (flat l) (flat r) || leqNF l r`), `Level.isEquiv`
(`l == r || flat l == flat r || isEquivNF l r`) and `Level.isEquivList` (pairwise, `false` on a
length mismatch only after the common prefix compared equal). The answers are `1`/`0`.

* `leq_nf(l, r)`: `leqNF` (two simple levels by `simple_le`, else the domination of the normal
  forms, one memo for both sides);
* `equiv_nf(l, r)`: `isEquivNF` (against `0` by `lv_always_zero`, two simple levels `0`, else the
  minimised normal forms compared as sets);
* `lv_leq_top(l, r)`: `leq`; `lv_equiv(l, r)`: `isEquiv`;
* `lv_equivs(a, n, b, k)`: `isEquivList` on two lists of level pointers, the words
  `POOL[a .. a + n)` and `POOL[b .. b + k)` (a level list's slice, `LsStore.lean`), recursive in
  the list.
-/

set_option experimental.vcgen true

open Std.WP
open scoped Lean.Order

namespace L.Arena

/-! ## The normal-form stage -/

/-- con-leche: ConLeche/Kernel/Level.lean:387-390 ConLeche.Level.leqNF -/
@[no_expose, l_impl ConLeche.Level.leqNF]
def leqNF : FunDecl := lfn (l, r) locals (c, d, a, b, mm, z) {
  c := call is_simple(l);
  d := call is_simple(r);
  if c != 0 && d != 0 { z := call simple_le(l, r); return z };
  (a, mm) := call norm_go(l, 0, 0, 0);
  (b, mm) := call norm_go(r, 0, 0, mm);
  z := call pc_all(a, b);
  return z
}

/-- con-leche: ConLeche/Kernel/Level.lean:398-406 ConLeche.Level.isEquivNF -/
@[no_expose, l_impl ConLeche.Level.isEquivNF]
def equivNF : FunDecl := lfn (l, r) locals (g, a, b, c, d, mm, z) {
  (g, a, b) := call lv_node(r);
  if g == 0 { z := call lv_always_zero(l); return z };
  c := call is_simple(l);
  d := call is_simple(r);
  if c != 0 && d != 0 { return 0 };
  (a, mm) := call norm_go(l, 0, 0, 0);
  (b, mm) := call norm_go(r, 0, 0, mm);
  a := call nf_min(a, a);
  b := call nf_min(b, b);
  z := call nf_all_in(a, b);
  if z == 0 { return 0 };
  z := call nf_all_in(b, a);
  return z
}

/-! ## `lv_leq_top(l, r)`: `leq` -/

/-- con-leche: ConLeche/Kernel/Level.lean:392-396 ConLeche.Level.leq -/
@[no_expose, l_impl ConLeche.Level.leq]
def lvLeqTop : FunDecl := lfn (l, r) locals (a, b, z) {
  z := call lv_eq(l, r);
  if z != 0 { return 1 };
  a := call flat(l);
  b := call flat(r);
  z := call fl_le(a, b);
  if z != 0 { return 1 };
  z := call leq_nf(l, r);
  return z
}

/-! ## `lv_equiv(l, r)`: `isEquiv` -/

/-- con-leche: ConLeche/Kernel/Level.lean:408-414 ConLeche.Level.isEquiv -/
@[no_expose, l_impl ConLeche.Level.isEquiv]
def lvEquiv : FunDecl := lfn (l, r) locals (a, b, z) {
  z := call lv_eq(l, r);
  if z != 0 { return 1 };
  a := call flat(l);
  b := call flat(r);
  z := call fl_beq(a, b);
  if z != 0 { return 1 };
  z := call equiv_nf(l, r);
  return z
}

/-- The functions of the level comparison, by name. -/
structure NormProg (p : Prog) : Prop where
  flat : FlatProg p
  go : NormGoProg p
  canon : NfCanonProg p
  push : p.lookup "lh_push" = some lhPush
  zero : p.lookup "lv_zero" = some lvZero
  az : p.lookup "lv_always_zero" = some lvAlwaysZero
  leqnf : p.lookup "leq_nf" = some leqNF
  equivnf : p.lookup "equiv_nf" = some equivNF

/-! ## The specs -/

/-- **`leq_nf`** (generated): `leqNFW`. -/
l_model leqNF_spec (p : Prog) (hp : NormProg p)
  fns [hp.leqnf ↦ leqNFW]
  specs [isSimple_spec p hp.flat.node hp.flat.simple n,
    simpleLe_spec p hp.flat.node hp.flat.svbase hp.flat.svk hp.flat.simplele n,
    normGo_spec p hp.go n, pcAll_spec p hp.go.ops n]
  grind [arena_grind, level_grind]

/-- **`equiv_nf`** (generated): `equivNFW`. -/
l_model equivNF_spec (p : Prog) (hp : NormProg p)
  fns [hp.equivnf ↦ equivNFW]
  specs [lvNode_spec p hp.flat.node n, lvAlwaysZero_spec p hp.flat.node hp.push hp.zero hp.az n,
    isSimple_spec p hp.flat.node hp.flat.simple n, normGo_spec p hp.go n,
    nfMin_spec p hp.canon n, nfAllIn_spec p hp.canon n]
  grind [arena_grind, level_grind] fold [lvG, lvA, lvB] gen 20 noguard ["lv_node"]

/-- **`lv_leq_top`** (generated): `leqTopW`. -/
l_model lvLeqTop_spec (p : Prog) (hp : NormProg p) (hpt : p.lookup "lv_leq_top" = some lvLeqTop)
  fns [hpt ↦ leqTopW]
  specs [lvEq_spec p hp.flat.node hp.flat.eq n, flat_spec p hp.flat n,
    flLe_spec p hp.flat.node hp.flat.eq hp.flat.anyle hp.flat.le n, leqNF_spec p hp n]
  grind [arena_grind, level_grind]

/-- **`lv_equiv`** (generated): `equivW`. -/
l_model lvEquiv_spec (p : Prog) (hp : NormProg p) (hpe : p.lookup "lv_equiv" = some lvEquiv)
  fns [hpe ↦ equivW]
  specs [lvEq_spec p hp.flat.node hp.flat.eq n, flat_spec p hp.flat n,
    flBeq_spec p hp.flat.node hp.flat.eq hp.flat.beq n, equivNF_spec p hp n]
  grind [arena_grind, level_grind]

/-! ## `lv_equivs(a, n, b, k)`: `isEquivList` -/

/-- con-leche: ConLeche/Kernel/Level.lean:416-421 ConLeche.Level.isEquivList -/
@[no_expose, l_impl ConLeche.Level.isEquivList]
def lvEquivs : FunDecl := lfn (a, n, b, k) locals (z) {
  if n == 0 || k == 0 { return u64(n == k) };
  z := call lv_equiv(POOL⦃a⦄, POOL⦃b⦄);
  if z == 0 { return 0 };
  z := call lv_equivs(a + 1, n - 1, b + 1, k - 1);
  return z
}

/-- **`lv_equivs`** (generated): `equivsW`. -/
l_model lvEquivs_spec (p : Prog) (hp : NormProg p) (hpe : p.lookup "lv_equiv" = some lvEquiv)
    (hps : p.lookup "lv_equivs" = some lvEquivs)
  fns [hps ↦ equivsW]
  specs [lvEquiv_spec p hp hpe n]
  grind [arena_grind, level_grind]

/-! ## `lvl_eq(u, v)`: the twin's `lvlEq?`, without its cache -/

/-- con-ron's `lvlEq?` (`Arena/Core.lean:129`) on two level handles: the level algorithm on a
fresh heap (the top reset to `0`). The verdict cache `lvlEqC` is `lvl_eq_c`'s, in front of this
function (`CoreLevels.lean`); this is the uncached computation (`LevelArena.lean`,
`lvlEq_refines`). -/
-- con-ron: ConRon/Arena/CoreDefs.lean:120-134 ConRon.Arena.lvlEq?
@[no_expose, l_impl ConRon.Arena.lvlEq?]
def lvlEqL : FunDecl := lfn (u, v) locals (z) {
  CTL.u64[192] := 0;
  z := call lv_equiv(u, v);
  return z
}

/-- **`lvl_eq`** (generated): `lvlEqW`, the heap reset, then `lv_equiv`. -/
l_model lvlEq_spec (p : Prog) (hp : NormProg p) (hpe : p.lookup "lv_equiv" = some lvEquiv)
    (hpl : p.lookup "lvl_eq" = some lvlEqL)
  fns [hpl ↦ lvlEqW]
  specs [lvEquiv_spec p hp hpe n]
  grind [arena_grind, level_grind]

/-! ## `lvls_eq(us, vs)`: the twin's `lvlsEq?`, without its cache -/

/-- **The model of `ls_node`**: the slice `[offset, length]` of a level-list handle, `[]` where the
L code aborts (a tag other than `0`, a closed scratch tier, an index past the count). -/
def lsNodeW (m : Mem) (h : Word) : List Word :=
  if tagW h ≠ 0 then []
  else if tierW h ≠ 0 ∧ rdW (m.arr64 CTL) 1 = 0 then []
  else if tcnt m LVLS (tierW h) ≤ idxW h then []
  else [tfld m LVLS (tierW h) (idxW h) 0, tfld m LVLS (tierW h) (idxW h) 1]

/-- con-ron: ConRon/Arena/Monad.lean:504-510 ConRon.Arena.viewLs -/
@[no_expose] def lsNode : FunDecl := lfn (h) locals (t, i) {
  if ⟦h⟧.tag != 0 { abort };
  (t, i) := node LVLS⟦h⟧;
  return (LVLS⟨t, i⟩.o, LVLS⟨t, i⟩.l)
}

theorem lsNode_spec (p : Prog) (hp : p.lookup "ls_node" = some lsNode) (n : Nat) (s₀ : St)
    (q : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "ls_node" [q]
    ⦃fun r s' => s' = s₀ ∧ r ≠ [] ∧ r = lsNodeW s₀.mem q; ⊤⦄ := by
  rw [invoke_eq _ hp]
  simp only [callFn, lsNode]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    vcgen [exec, step, evalE, evalC, evalArgs, setLoc, setLocs, ld64, evalE_tld, tld,
      evalE_cnt, tcntM, evalE_tierE, evalE_idxE, evalE_idxAE, evalE_idxGE, evalE_tagE] <;> vc_subst <;>
    grind only [lang_grind, arena_grind, level_grind, lsNodeW, tierW, idxW]

/-- con-ron's `lvlsEq?` (`Arena/Core.lean:155`) on two level-list handles: `isEquivList` on their
slices, on a fresh heap; the verdict cache `lvlsEqC` is not represented (as for `lvl_eq`). -/
-- con-ron: ConRon/Arena/CoreDefs.lean:136-151 ConRon.Arena.lvlsEq?
@[no_expose, l_impl ConRon.Arena.lvlsEq?]
def lvlsEqL : FunDecl := lfn (us, vs) locals (a, n, b, k, z) {
  (a, n) := call ls_node(us);
  (b, k) := call ls_node(vs);
  CTL.u64[192] := 0;
  z := call lv_equivs(a, n, b, k);
  return z
}

/-- **`lvls_eq`** (generated): `lvlsEqW`, the two slices (none on a handle `ls_node` aborts on),
the heap reset, `lv_equivs`. -/
l_model lvlsEq_spec (p : Prog) (hp : NormProg p) (hpe : p.lookup "lv_equiv" = some lvEquiv)
    (hps : p.lookup "lv_equivs" = some lvEquivs) (hpn : p.lookup "ls_node" = some lsNode)
    (hpl : p.lookup "lvls_eq" = some lvlsEqL)
  fns [hpl ↦ lvlsEqW]
  specs [lsNode_spec p hpn n, lvEquivs_spec p hp hpe hps n]
  grind [arena_grind, level_grind]

/-! ## The program -/

/-- The level functions, as one program. -/
def levelProg : Prog :=
  [("lv_node", lvNode), ("lh_mk", lhMk), ("lh_push", lhPush), ("lv_eq", lvEq), ("lv_nz", lvNz),
    ("lv_zero", lvZero), ("lv_always_zero", lvAlwaysZero),
    ("fl_ins", flIns), ("fl_union", flUnion), ("fl_const", flConst), ("fl_above", flAbove),
    ("fl_drop", flDrop), ("fl_prune", flPrune), ("fl_add1", flAdd1), ("fl_succ", flSucc),
    ("add_off", addOff), ("fl_to_level", flToLevel), ("fl_any_off", flAnyOff), ("fl_beq", flBeq),
    ("flat", flatL), ("fl_any_le", flAnyLe), ("fl_le", flLe), ("is_simple", isSimpleL),
    ("sv_base", svBase), ("sv_k", svK), ("simple_le", simpleLeL),
    ("lg_has", lgHas), ("lg_sub", lgSub), ("lg_sub_cons", lgSubCons),
    ("lg_add_guard", lgAddGuard), ("lg_union", lgUnion), ("lg_erase", lgErase), ("lg_eq", lgEq),
    ("nf_key_is", nfKeyIs), ("nf_ins", nfIns), ("nf_union", nfUnion), ("nf_add1", nfAdd1),
    ("nf_succ", nfSucc), ("nf_extend", nfExtend), ("cd_any_in", cdAnyIn),
    ("cd_without", cdWithout), ("cd_add", cdAdd), ("nf_conds", nfConds),
    ("nf_imax_go", nfImaxGo), ("nf_imax", nfImax), ("pc_le", pcLe), ("pc_any", pcAny),
    ("pc_all", pcAll), ("mm_find", mmFind), ("mm_put", mmPut), ("norm_go", normGo),
    ("nf_keyeq", nfKeyEq), ("nf_undom", nfUndom), ("nf_min", nfMin), ("nf_has", nfHas),
    ("nf_all_in", nfAllIn), ("leq_nf", leqNF), ("equiv_nf", equivNF),
    ("lv_leq_top", lvLeqTop), ("lv_equiv", lvEquiv), ("lv_equivs", lvEquivs),
    ("lvl_eq", lvlEqL), ("ls_node", lsNode), ("lvls_eq", lvlsEqL)]

end L.Arena
